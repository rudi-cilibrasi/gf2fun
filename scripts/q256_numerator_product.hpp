// Helpers for materializing one complete numerator product in the degree-1229 field.
struct NumeratorTerm {
    uint64_t mask;
    int64_t exponent;
};

void add_point(std::vector<NumeratorTerm>& terms, const GF2E& point,
               const GF2XModulus& ambient, long weight) {
    const GF2X h = MinPolyMod(rep(point),ambient,32);
    const long degree = deg(h);
    if (degree <= 0 || 32 % degree) throw std::invalid_argument("point outside the half field");
    uint64_t mask = 0;
    for (long i=0; i <= degree; ++i)
        if (IsOne(coeff(h,i))) mask |= uint64_t(1) << i;
    terms.push_back({mask,weight*(32/degree)});
}

void source_terms(std::vector<NumeratorTerm>& terms, const Matrix& matrix,
                  const GF2E& z, const GF2XModulus& ambient, long weight) {
    GF2E generator;
    for (GF2E power_z=z; IsZero(generator); power_z*=z) {
        GF2E u=power_z, trace;
        for (int j=0; j<8; ++j) {
            trace+=u;
            u=frobenius(u,8);
        }
        if (trace!=frobenius(trace,4)) generator=trace;
    }
    std::array<GF2E,256> constants;
    GF2E power=to_GF2E(1);
    for (int j=0; j<8; ++j, power*=generator)
        for (int i=0; i<(1<<j); ++i)
            constants[(1<<j)+i]=constants[i]+power;
    const auto& [a,b,c,d]=matrix;
    for (const auto& u:constants)
        if (!IsZero(a+c*u)) add_point(terms,(b+d*u)/(a+c*u),ambient,weight);
    if (!IsZero(c)) add_point(terms,d/c,ambient,weight);
}

struct NumeratorBucket {
    GF2X product=GF2X(0,1), buffer=GF2X(0,1);
};

void check_numerator_product(std::vector<NumeratorTerm>& terms, long offset,
                             const GF2XModulus& field, const GF2X& numerator,
                             const std::set<uint64_t>& trapped, std::ostream& report,
                             const char* labels=nullptr) {
    std::ofstream output;
    if (labels) {
        output.exceptions(std::ios::failbit | std::ios::badbit);
        output.open(labels);
    }
    std::sort(terms.begin(),terms.end(),[](const auto& a,const auto& b){return a.mask<b.mask;});
    std::map<long,NumeratorBucket> buckets;
    std::map<int,long> degrees;
    long distinct=0,cancellations=0;
    for (size_t i=0; i<terms.size();) {
        const uint64_t mask=terms[i].mask;
        const size_t first=i;
        long exponent=0;
        do {exponent+=terms[i++].exponent;} while(i<terms.size() && terms[i].mask==mask);
        ++distinct;
        if (trapped.count(mask)) report<<"trap "<<mask<<" "<<exponent<<" "<<i-first<<"\n";
        if (!exponent) {++cancellations;continue;}
        if (mask==2) {offset+=exponent;continue;}
        GF2X h;
        for (long j=0; (mask>>j)!=0; ++j)
            if ((mask>>j)&1) SetCoeff(h,j);
        ++degrees[deg(h)];
        if (labels && deg(h)==32) output<<mask<<" "<<exponent<<"\n";
        auto& bucket=buckets[exponent];
        mul(bucket.buffer,bucket.buffer,h);
        if (deg(bucket.buffer)>=1152) {
            MulMod(bucket.product,bucket.product,bucket.buffer,field);
            set(bucket.buffer);
        }
    }
    GF2X lhs=PowerMod(numerator,ZZ(16777216L),field), rhs(0,1);
    if (offset>=0) rhs=PowerXMod(ZZ(offset),field);
    else MulMod(lhs,lhs,PowerXMod(ZZ(-offset),field),field);
    for (auto& [e,bucket]:buckets) {
        MulMod(bucket.product,bucket.product,bucket.buffer,field);
        if (e>0) MulMod(rhs,rhs,PowerMod(bucket.product,e,field),field);
        else MulMod(lhs,lhs,PowerMod(bucket.product,-e,field),field);
    }
    if (labels) output.close();
    if (lhs!=rhs) throw std::invalid_argument("degree-32 numerator product fails in the degree-1229 field");
    for (auto [degree,n]:degrees) report<<"degree "<<degree<<" "<<n<<"\n";
    report<<"summary "<<terms.size()<<" "<<distinct<<" "<<cancellations<<" "<<offset<<"\n";
    if (!report.flush()) throw std::runtime_error("unable to write numerator report");
}
