#pragma once
#include <cstdint>
#include <fstream>
#include <stdexcept>
#include <vector>

// Four little-endian words. A label omits the leading binary coefficient.
// Zero is padding (every irreducible here has constant term one).
struct Equation {
    uint32_t id;
    uint32_t labels[3];
};
static_assert(sizeof(Equation)==16);

inline std::vector<Equation> read_equations(const char* path) {
    std::ifstream input(path,std::ios::binary);
    std::vector<Equation> rows(13550405);
    if(!input.read(reinterpret_cast<char*>(rows.data()),rows.size()*sizeof(Equation))
       || input.peek()!=EOF) throw std::runtime_error("invalid equation stream");
    return rows;
}
