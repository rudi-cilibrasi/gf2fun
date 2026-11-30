// Compute the original-field norms of all quartics in the real Seroussi pencil.
// --degree d accepts a bank of monic polynomials of the same degree 1 through 12.
// Packed masks occupy 8 bytes through degree 6 and 16 bytes thereafter.
// Build with C++17, -O3 -march=native -fopenmp and -lntl -lgmp.
#define main height_two_norm_pairs_main
#include "check_1229_height_two_norm_pairs.cpp"
#undef main
#include <charconv>

int main(int argc, char** argv) {
    int degree = 4;
    const bool degree_mode = argc > 2 && std::string(argv[1]) == "--degree";
    if (degree_mode) {
        const std::string d(argv[2]);
        const auto parsed = std::from_chars(d.data(), d.data()+d.size(), degree);
        if (parsed.ec!=std::errc{} || parsed.ptr!=d.data()+d.size() || degree<1 || degree>12)
            throw std::invalid_argument("expected degree 1 through 12");
        argv += 2; argc -= 2;
    }
    const bool targets = argc > 1 && std::string(argv[1]) == "--targets";
    if (targets && degree_mode) throw std::invalid_argument("select either --targets or --degree");
    if (targets) { ++argv; --argc; }
    if (argc != 4 && argc != 5) throw std::invalid_argument("expected masks, coordinates, flags and optionally exponents");
    ZZ mod, theta_bits, period_bits, generator_bits, base_bits, period_base, known, anchor;
    if (!(std::cin >> mod >> theta_bits >> period_bits >> generator_bits >> base_bits >> period_base >> known >> anchor))
        throw std::runtime_error("incomplete field parameters");
    const GF2XModulus ext(binary(mod)), field(binary(base_bits));
    const GF2X theta = binary(theta_bits), period = binary(period_bits), generator = binary(generator_bits);
    GF2X a = binary(period_base);
    if (deg(ext) != 12290 || deg(field) != n || CompMod(a,generator,ext) != period)
        throw std::runtime_error("incorrect field embedding");
    std::vector<Bits> images(n);
    for (auto& image : images) {
        image = low_bits(a);
        SqrMod(a,a,field);
    }
    const CoordinateMap coordinates(period,ext,images);
    std::ifstream input(argv[1],std::ios::binary | std::ios::ate);
    const auto bytes = input.tellg();
    const size_t width = degree<=6 ? 8 : 16;
    if (bytes<=0 || bytes%width || bytes>std::streamoff(width*(1U<<18)))
        throw std::runtime_error("invalid polynomial mask length");
    const size_t rows = static_cast<size_t>(bytes)/width;
    if (!targets && !degree_mode && rows != (1U<<18)) throw std::runtime_error("incomplete pencil");
    input.seekg(0);
    std::vector<unsigned char> masks(rows*width);
    input.read(reinterpret_cast<char*>(masks.data()), masks.size());
    if (!input || input.peek()!=EOF) throw std::runtime_error("incomplete polynomial bank");
    std::vector<std::array<unsigned short,12>> coefficients(rows);
    for (size_t i=0; i<rows; ++i) {
        const auto* row = masks.data()+i*width;
        const auto top = 10*degree;
        if ((row[top/8]>>(top%8))!=1 ||
            std::any_of(row+top/8+1,row+width,[](auto b){return b!=0;}))
            throw std::runtime_error("invalid monic polynomial bank");
        for (int h=0; h<degree; ++h) {
            const int bit = 10*h;
            const unsigned word = row[bit/8] | (unsigned(row[bit/8+1])<<8);
            coefficients[i][h] = (word>>(bit%8))&1023;
        }
    }

    // Each lookup evaluates c*X^h, including the Frobenius on c.
    std::vector<std::array<GF2X,q>> terms(degree*10);
    std::array<GF2X,10> leading;
    GF2X x(1,1), constant = theta, norm_x(1);
    for (int j=0; j<10; ++j) {
        GF2X x_power(1);
        MulMod(norm_x,norm_x,x,ext);
        for (int h=0; h<degree; ++h) {
            auto& lookup = terms[degree*j+h];
            GF2X bit_value = x_power;
            for (int b=1; b<q; b*=2) {
                for (int k=0; k<b; ++k) lookup[b+k] = lookup[k]+bit_value;
                MulMod(bit_value,bit_value,constant,ext);
            }
            MulMod(x_power,x_power,x,ext);
        }
        leading[j] = x_power;
        for (int s=0; s<n; ++s) SqrMod(x,x,ext);
        for (int s=0; s<n%10; ++s) SqrMod(constant,constant,ext);
    }
    if (x != GF2X(1,1) || constant != theta || CompMod(binary(anchor),generator,ext) != SqrMod(norm_x,ext))
        throw std::runtime_error("incorrect conjugates or anchor");

    std::vector<Bits> values(rows+1);
    values[0] = low_bits(binary(anchor));
    bool valid = true;
    #pragma omp parallel for schedule(dynamic,32) reduction(&&:valid)
    for (size_t i=0; i<rows; ++i) {
        GF2X norm(1);
        for (int j=0; j<10; ++j) {
            GF2X conjugate = leading[j];
            for (int h=0; h<degree; ++h) conjugate += terms[degree*j+h][coefficients[i][h]];
            MulMod(norm,norm,conjugate,ext);
        }
        values[i+1] = coordinates(norm);
        if (IsZero(norm)) valid=false;
        if (i%8191==0) {
            const auto recovered = GF2XFromBytes(reinterpret_cast<const unsigned char*>(values[i+1].data()),sizeof(Bits));
            if (CompMod(recovered,generator,ext)!=norm) valid=false;
        }
    }
    if (!valid) throw std::runtime_error("zero or incorrectly mapped norm");
    std::ofstream out(argv[2],std::ios::binary);
    out.write(reinterpret_cast<const char*>(values.data()+1),sizeof(Bits)*rows);
    out.close();
    if (!out) throw std::runtime_error("cannot write norm coordinates");
    order_census(values,field,known,argv[3],argc==5 ? argv[4] : nullptr);
}
