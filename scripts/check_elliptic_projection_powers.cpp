// g++ -std=c++17 -O3 -mpclmul -fopenmp check_elliptic_projection_powers.cpp -o powers
// Read pairs a, e (binary exponent), return (1+X^a)^e modulo X^(2^t+2)+X^3+1 in hex.
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <wmmintrin.h>

using Word = std::uint64_t;

std::string power(int t, int shift, const std::string& bits) {
    const int m = 1 << (t-6);  // n = 64m + 2
    std::vector<Word> a(m+1), tmp(2*m+3);
    a[0] = 1;
    for (char bit : bits) {
        for (int i = 0; i <= m; ++i) {
            auto v = _mm_cvtsi64_si128(a[i]);
            _mm_storeu_si128(reinterpret_cast<__m128i*>(&tmp[2*i]),
                             _mm_clmulepi64_si128(v, v, 0));
        }
        if (bit == '1') {
            Word carry = 0;
            for (int i = 0; i <= 2*m; ++i) {
                Word v = tmp[i];
                tmp[i] ^= (v << shift) ^ carry;
                carry = v >> (64-shift);
            }
        }
        // Split at bit n. Replace X^n by 1+X^3, then fold the at most
        // shift+2 remaining high bits. Degree <= 2n-2+shift, shift <= 32.
        Word carry = 0;
        for (int i = 0; i <= m; ++i) {
            Word v = (tmp[m+i] >> 2) | (tmp[m+i+1] << 62);
            a[i] = (i == m ? tmp[i]&3 : tmp[i]) ^ v ^ (v << 3) ^ carry;
            carry = v >> 61;
        }
        Word last = a[m] >> 2;
        a[m] &= 3;
        a[0] ^= last ^ (last << 3);
    }
    std::ostringstream result;
    result << std::hex << a[m] << std::setfill('0');
    for (int i = m-1; i >= 0; --i) result << std::setw(16) << a[i];
    return result.str();
}

int main(int argc, char** argv) {
    if (argc != 2) return 1;
    int t = std::stoi(argv[1]);
    if (t < 6 || t > 20) return 1;
    std::vector<std::string> bits;
    std::vector<int> shifts;
    int shift;
    for (std::string s; std::cin >> shift >> s;) {
        if (shift < 1 || shift > 32) return 1;
        shifts.push_back(shift);
        if (s.find_first_not_of("01") != std::string::npos) return 1;
        bits.push_back(s);
    }
    std::vector<std::string> results(bits.size());
    #pragma omp parallel for schedule(dynamic)
    for (int i = 0; i < int(bits.size()); ++i) results[i] = power(t, shifts[i], bits[i]);
    for (auto& s : results) std::cout << s << '\n';
}
