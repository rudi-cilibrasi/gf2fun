// Build with c++ -O3 -std=c++17 seroussi_cubic_fibre_csr.cpp -lntl.
// blocks WORKDIR B writes b{B}.ptr and b{B}.col from sq.ptr and sq.col.
// finish COEFFICIENTS SNAPSHOTS prints the 241 modular contractions in target order.
#include <NTL/ZZ.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

namespace fs = std::filesystem;
namespace {
using Word = std::uint32_t;
constexpr std::size_t rows = 262144, targets = 241, limbs = 32;

// All producer files use little-endian uint32 words.
bool little_endian() {
    const Word one = 1;
    return *reinterpret_cast<const unsigned char*>(&one) == 1;
}

Word swap_bytes(Word x) {
    return (x << 24) | ((x & 0xff00u) << 8) | ((x >> 8) & 0xff00u) | (x >> 24);
}

void read_words(std::istream& input, Word* data, std::size_t count) {
    if (!input.read(reinterpret_cast<char*>(data), count*sizeof(Word)))
        throw std::runtime_error("short binary input");
    if (!little_endian()) std::transform(data, data+count, data, swap_bytes);
}

std::vector<Word> read_vector(const fs::path& path, std::size_t count) {
    if (fs::file_size(path) != count*sizeof(Word))
        throw std::runtime_error("incorrect size of " + path.string());
    std::ifstream input(path, std::ios::binary);
    std::vector<Word> values(count);
    read_words(input, values.data(), count);
    return values;
}

void write_vector(const fs::path& path, std::vector<Word>& values) {
    // The caller has finished using this vector.
    if (!little_endian()) std::transform(values.begin(), values.end(), values.begin(), swap_bytes);
    std::ofstream output(path, std::ios::binary);
    output.write(reinterpret_cast<const char*>(values.data()), values.size()*sizeof(Word));
    output.close();
    if (!output) throw std::runtime_error("could not write " + path.string());
}

void blocks(const fs::path& dir, std::size_t count) {
    const auto ptr = read_vector(dir/"sq.ptr", rows+1);
    if (ptr.front() != 0 || !std::is_sorted(ptr.begin(), ptr.end()))
        throw std::runtime_error("invalid CSR row pointers");
    const auto columns = read_vector(dir/"sq.col", ptr.back());
    std::vector<Word> block_ptr(count*rows+1);
    const auto width = rows/count;
    for (std::size_t row=0; row<rows; ++row) {
        for (Word i=ptr[row]; i<ptr[row+1]; ++i) {
            const auto column = columns[i];
            if (column >= rows) throw std::runtime_error("column outside the square matrix");
            ++block_ptr[(column/width)*rows+row+1];
        }
    }
    std::partial_sum(block_ptr.begin(), block_ptr.end(), block_ptr.begin());
    auto next = block_ptr;
    std::vector<Word> grouped(columns.size());
    for (std::size_t row=0; row<rows; ++row) {
        for (Word i=ptr[row]; i<ptr[row+1]; ++i) {
            const auto column = columns[i];
            const auto slot = (column/width)*rows+row;
            grouped[next[slot]++] = column;
        }
    }
    if (!std::equal(next.begin(), next.end()-1, block_ptr.begin()+1))
        throw std::runtime_error("incomplete blocked CSR");

    // Publish only complete files. Independent builders on the same square
    // create identical outputs and can use distinct staging directories.
    const std::string stem = "b" + std::to_string(count);
    std::random_device random;
    fs::path staging;
    do { staging = dir/("." + stem + "-" + std::to_string(random())); }
    while (!fs::create_directory(staging));
    try {
        write_vector(staging/"col", grouped);
        write_vector(staging/"ptr", block_ptr);
        fs::rename(staging/"col", dir/(stem+".col"));
        fs::rename(staging/"ptr", dir/(stem+".ptr"));
        fs::remove(staging);
    } catch (...) {
        std::error_code ignored;
        fs::remove_all(staging, ignored);
        throw;
    }
    std::cout << "Prepared " << count << " blocks with " << columns.size() << " entries.\n";
}

// Pack 32 base-2^30 digits into the little-endian bytes expected by NTL.
void unpack(NTL::ZZ& value, const Word* digits) {
    std::array<unsigned char, limbs*30/8> bytes;
    std::uint64_t pending = 0;
    unsigned bits = 0, pos = 0;
    for (std::size_t j=0; j<limbs; ++j) {
        if (digits[j] >= (Word(1)<<30)) throw std::runtime_error("invalid 30-bit limb");
        pending |= std::uint64_t(digits[j]) << bits;
        bits += 30;
        while (bits >= 8) {
            bytes[pos++] = static_cast<unsigned char>(pending);
            pending >>= 8;
            bits -= 8;
        }
    }
    NTL::ZZFromBytes(value, bytes.data(), bytes.size());
}

void finish(const fs::path& coefficients, const fs::path& snapshots) {
    // Decimal header: modulus, number of terms, then one coefficient per term.
    std::ifstream co(coefficients);
    NTL::ZZ modulus;
    std::uint64_t terms;
    if (!(co >> modulus >> terms) || modulus < 2 || NTL::NumBits(modulus) > 30*long(limbs) || !terms)
        throw std::runtime_error("invalid coefficient header");
    constexpr std::size_t frame_bytes = targets*limbs*sizeof(Word);
    const auto size = fs::file_size(snapshots);
    if (size%frame_bytes || size/frame_bytes != terms)
        throw std::runtime_error("snapshot length disagrees with the coefficient count");
    std::ifstream input(snapshots, std::ios::binary);
    std::array<Word, targets*limbs> frame;
    std::array<NTL::ZZ, targets> sums;
    NTL::ZZ coefficient, value;
    for (std::uint64_t j=0; j<terms; ++j) {
        if (!(co >> coefficient)) throw std::runtime_error("missing inverse coefficient");
        coefficient %= modulus;
        read_words(input, frame.data(), frame.size());
        for (std::size_t i=0; i<targets; ++i) {
            unpack(value, frame.data()+i*limbs);
            if (value >= modulus) throw std::runtime_error("snapshot residue exceeds its range");
            NTL::MulAddTo(sums[i], coefficient, value);
        }
    }
    if (!(co >> std::ws).eof() || input.peek() != EOF)
        throw std::runtime_error("extra coefficient or snapshot data");
    for (const auto& sum : sums) std::cout << sum % modulus << '\n';
    if (!std::cout) throw std::runtime_error("could not write target contractions");
}
}

int main(int argc, char** argv) {
    try {
        if (argc == 4 && std::string(argv[1]) == "finish") {
            finish(argv[2], argv[3]);
        } else if (argc == 4 && std::string(argv[1]) == "blocks") {
            const std::string count = argv[3];
            if (count != "8" && count != "16" && count != "32")
                throw std::invalid_argument("block count must be 8, 16 or 32");
            blocks(argv[2], std::stoul(count));
        } else {
            throw std::invalid_argument("expected blocks WORKDIR B or finish COEFFICIENTS SNAPSHOTS");
        }
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
