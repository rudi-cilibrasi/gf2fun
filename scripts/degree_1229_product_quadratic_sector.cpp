// Write the original Product denominator's final factor incidences as sorted-key records.
// Input is the generator modulus followed by rows of parent, line index and signed parent
// weight. An explicit matrix follows a zero line index. The binary output is little-endian.
#define main dyadic_command_line
#include "degree_1229_dyadic.cpp"
#undef main
#include <cstdint>
#include <fstream>

int main(int argc, char** argv) {
    try {
        if (argc != 2) throw std::invalid_argument("supply an output filename");
        ZZ model_mask;
        if (!(std::cin >> model_mask)) throw std::invalid_argument("missing generator field");
        GF2XModulus model(from_integer(model_mask));
        std::ofstream out(argv[1],std::ios::binary);
        ZZ parent;
        long index, weight;
        while (std::cin >> parent >> index >> weight) {
            GF2X polynomial = from_integer(parent);
            if (deg(polynomial) != 80) throw std::invalid_argument("wrong input degree");
            GF2E::init(polynomial);
            QuadraticTarget target(80);
            Matrix matrix;
            if (index) {
                if (find_pencil(target,index-1,1,true,matrix) != index)
                    throw std::logic_error("invalid dyadic line index");
            } else {
                for (auto& entry : matrix) {
                    ZZ value;
                    if (!(std::cin >> value)) throw std::invalid_argument("missing matrix entry");
                    entry = to_GF2E(from_integer(value));
                }
            }
            auto edges = expand(target,matrix);
            verify_field_identity(polynomial,edges,model);
            long tag;
            if (weight == -1) tag = 0;
            else if (weight == 1024) tag = 1;
            else if (weight == -1048576) tag = 2;
            else throw std::logic_error("unexpected signed parent weight");
            for (const auto& [mask, sides] : edges) {
                if (NumBits(mask) > 41 || sides[0] > 63 || sides[1] > 63)
                    throw std::logic_error("factor incidence outside the packed range");
                std::uint64_t record = (conv<std::uint64_t>(mask)<<14) |
                                       (std::uint64_t(tag)<<12) | (sides[1]<<6) | sides[0];
                unsigned char bytes[8];
                for (int i = 0; i < 8; ++i) bytes[i] = record>>(8*i);
                out.write(reinterpret_cast<char*>(bytes),8);
            }
        }
        if (!std::cin.eof() || !out) throw std::runtime_error("incomplete factor stream");
    } catch (const std::exception& error) {
        std::cerr << error.what() << '\n';
        return 1;
    }
}
