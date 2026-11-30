// Exact meet in the middle for the twenty cofactor-projected Seroussi scalars.
#include <NTL/GF2X.h>
#include <NTL/ZZ.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

namespace {
using namespace NTL;
using Key = std::array<unsigned char,154>;
constexpr unsigned half_size = 59049;  // 3^10

ZZ number() {
    ZZ value;
    if (!(std::cin >> value) || value < 0) throw std::runtime_error("bad input integer");
    return value;
}

GF2X binary(const ZZ& value) {
    std::vector<unsigned char> bytes(NumBytes(value));
    BytesFromZZ(bytes.data(),value,bytes.size());
    return GF2XFromBytes(bytes.data(),bytes.size());
}

Key key(const GF2X& value) {
    if (deg(value) >= 1229) throw std::runtime_error("unreduced field element");
    Key bytes{};
    BytesFromGF2X(bytes.data(),value,bytes.size());
    return bytes;
}

std::vector<GF2X> signed_half(const std::array<GF2X,20>& terms, int first,
                             const GF2XModulus& field) {
    std::vector<GF2X> values(1,GF2X(1));
    values.reserve(half_size);
    for (int j = first; j < first+10; ++j) {
        const size_t size = values.size();
        values.resize(3*size);
        const auto inverse = InvMod(terms[j],field);
        for (size_t i = 0; i < size; ++i) {
            values[size+i] = MulMod(values[i],terms[j],field);
            values[2*size+i] = MulMod(values[i],inverse,field);
        }
    }
    if (values.size() != half_size) throw std::runtime_error("incomplete half");
    return values;
}

struct Entry {
    Key value;
    unsigned code;
};

void check() {
    const GF2XModulus field(binary(number()));
    const GF2X root = binary(number()), w0 = binary(number());
    const ZZ known = number(), order = power2_ZZ(1229)-1, log_multiplier = number();
    if (deg(field) != 1229 || known < 1 || order % known != 0 ||
        !IsZero(PowerMod(root,1229,field)+PowerMod(root,15,field)+PowerMod(root,6,field)+SqrMod(root,field)+1))
        throw std::runtime_error("incorrect field, Seroussi root or index");
    const ZZ cofactor = order/known, m=10*power2_ZZ(654);
    if (log_multiplier >= cofactor || GCD(log_multiplier,cofactor) != 1)
        throw std::runtime_error("incorrect collected multiplier exponent");
    const GF2X anchor = PowerMod(w0,known,field);
    const GF2X multiplier = PowerMod(anchor,log_multiplier,field);
    std::array<GF2X,20> terms;
    std::array<ZZ,20> logs;
    for (int j = 0; j < 20; ++j) {
        logs[j] = number();
        if (logs[j] >= cofactor || GCD(logs[j],cofactor) != 1)
            throw std::runtime_error("noncanonical scalar logarithm");
        terms[j] = PowerMod(anchor,logs[j],field);
    }
    std::string extra;
    if (std::cin >> extra) throw std::runtime_error("unexpected trailing input");
    const auto left = signed_half(terms,0,field), right = signed_half(terms,10,field);
    std::vector<Entry> table;
    for (unsigned i=0; i<left.size(); ++i) table.push_back({key(left[i]),i});
    std::sort(table.begin(),table.end(),[](const Entry& a,const Entry& b){return a.value < b.value;});

    auto matches = [&](const GF2X& target) {
        std::vector<std::pair<unsigned,unsigned>> found;
        for (unsigned j=0; j<right.size(); ++j) {
            const auto v = key(MulMod(target,right[j],field));
            auto it = std::lower_bound(table.begin(),table.end(),v,
                                       [](const Entry& a,const Key& b){return a.value < b;});
            while (it != table.end() && it->value == v) {
                found.emplace_back(it->code,j);
                ++it;
            }
        }
        return found;
    };

    // Compute the positive control from its logarithm, independently of the half tables.
    const unsigned left_code=3219, right_code=14278;
    ZZ planted(0);
    for (int side=0; side<2; ++side) {
        unsigned code = side ? right_code : left_code;
        for (int j=0; j<10; ++j, code/=3) {
            const int digit = code%3;
            const int sign = (side ? -1:1)*(digit == 2 ? -1:digit);
            planted += sign*logs[10*side+j];
        }
    }
    const auto control = matches(PowerMod(anchor,planted % cofactor,field));
    if (control != std::vector<std::pair<unsigned,unsigned>>{{left_code,right_code}})
        throw std::runtime_error("signed-subproduct control failed");
    const std::array<GF2X,3> values{root,root+1,MulMod(root+1,InvMod(root,field),field)};
    const std::array<GF2X,3> offsets{GF2X(1),multiplier,InvMod(multiplier,field)};
    for (const auto& value: values) {
        const auto projected = PowerMod(value,known,field);
        for (const auto& power: {projected,PowerMod(projected,m,field)})
            for (const auto& shift: offsets)
                if (!matches(MulMod(power,shift,field)).empty())
                    throw std::runtime_error("genuine signed subproduct match");
    }
    std::cout << "18 projected targets, 3486784401 signed tuples each, zero matches; one exact control.\n";
}
}

int main() {
    check();
}
