# Primitive binary pentanomials

Does every positive degree $n$ have a primitive polynomial over $\mathbb F_2$ with at most five terms? This is Conjecture 4.3.5 in the *Handbook of Finite Fields*. The all-degree question remains open here. A primitive polynomial is monic and irreducible, and the residue of $X$ has multiplicative order $2^n-1$. [Stephen D. Cohen, “Weights of primitive polynomials”](https://archive.ymsc.tsinghua.edu.cn/pacm_download/672/12637-dingjt-p2.pdf#page=133)

**Degree 1229 is the first gap in this repository.** Every positive degree through 1228 has a verified witness. In degree 1229 all trinomials are reducible, and 639,144 of the 639,166 irreducible pentanomials pass the four known prime-index tests. Every prime divisor of the remaining composite cofactor exceeds 3,662,455,704,519,218,646,349. Local factor exclusions show that it has at most thirteen prime factors counted with multiplicity. Every survivor has root order exceeding $2^{358.111}$, and a counterexample forces one of these primes to exclude at least 24,583 reciprocal pairs. A 14-bit index for the pairs failing each remaining prime would certify at least 106,580 primitive pairs. The needed failure-class bound remains open. [Census](data/degree-1229-pentanomial-census.csv) · [Local divisor bound](degree-1229-order-358111.tex) · [PrimeNet record](https://www.mersenne.org/report_exponent/?exp_lo=1229&swversion=1) · [Thirteen-prime calculation](results.pdf#page=430)

**In degrees $n=2^{141}+4$ and $2^{191}+4$, more than $2^{68}$ and $2^{93}$ distinct irreducible polynomials, respectively, have fewer than $4\sqrt n$ terms and the exact root order of the corresponding five-term polynomial.** Whether that order is maximal remains open. Assuming ERH, primes just above powers of two yield infinitely many degrees with a polynomial number of distinct sublinear-weight polynomials sharing a large root order. [Proof](results.pdf#page=1126) · [Unconditional count checks](scripts/check_dyadic_twisted_powers.py)

**All 639,166 irreducible degree-1,229 pentanomials have root order above $2^{348}$.** Every field element is a sum of 120 powers of any such root, or 100 for roots passing the four known tests. Sums of eight powers attain the optimal conjugate covers even for the 22 exceptions. Eleven new interval scans produced five equal fingerprints, all ruled out by field comparisons. [Proof](results.pdf#page=1170) · [Scan counts](data/degree-1229-uniform-order-348.csv) · [Verifier](scripts/check_1229_uniform_order_348.py)

**Two independent points on the modular curve $X_1(2,12)$ give 20 additional elliptic curves for the degree-1,229 cofactor.** The 60 probes found no new factor. The positive control recovered the planted 74-bit prime in stage two. [Proof](results.pdf#page=1174) · [Transcripts](data/degree-1229-mixed-modular-ecm.log.gz) · [Verifier](scripts/check_1229_mixed_modular_ecm.py)

**All 639,166 irreducible degree-1,229 pentanomials have root order greater than $2^{344}$.** In the eleven reciprocal pairs missing a known prime, the part of the root order coprime to the four known primes exceeds $2^{73}$. The 22 interval scans found one matching 64-bit fingerprint. A direct field comparison and a separate Python check ruled out equality. [Proof](results.pdf#page=1128) · [Counts](data/degree-1229-uniform-order.csv) · [Verifier](scripts/check_1229_uniform_order.py)

**More than $2^{613}$ primitive degree-1,229 polynomials have at most 339 terms and at most ten odd exponents.** A joint test reads five bits near the lowest allowed odd exponent and three near the leading term. It improves 343 to 339 while allowing one more odd position, 1,191. [Proof](results.pdf#page=1129) · [Verifier](scripts/check_1229_odd_339.py) · [Additional coefficients](data/degree-1229-odd-339.json)

**Three extensions of degree-1,229 pentanomial roots have larger certified orders.** For coefficient degrees 275, 285 and 302, the orders of the lifts exceed $2^{2078}$, $2^{2537}$ and $2^{3214}$, respectively. Balancing the exponents in each conjugacy class lets us count distinct fractions while retaining the order factors from intermediate fields. The original roots still need primitivity tests. [Proof](results.pdf#page=1130) · [Verifier](scripts/check_1229_balanced_norms.py) · [Field arithmetic](scripts/check_1229_balanced_norms.cpp)

**Degrees 4,832 and 7,370 have minimum primitive weight five.** Their unique primitive pentanomials minimizing the largest interior exponent have taps $(5,30,33)$ and $(20,21,29)$, respectively. In degree 7,370 the only irreducible trinomial pairs have order $11(2^{670}-1)$. The verifier checks all twelve irreducible pentanomials through tap 47 in these degrees, with three offline PRIMO certificates. Compile `scripts/search_low_pentanomials.cpp` and `scripts/prime_degree_trinomials.cpp` with NTL and pass both executable paths in that order to the [verifier](scripts/check_even_mers_project_orders.py). [Proof](results.pdf#page=1132) · [Order factors and taps](data/even-mers-project-orders.json)

**Every prime divisor of the remaining degree-1,229 cofactor exceeds $2^{69}$.** Six more overlapping intervals raise the lower bound to 675,272,797,510,261,798,345. It follows that all 639,144 irreducible pentanomials passing the four known prime tests have root order greater than $2^{355}$. The selective calculation needs 30 products per interval. [Proof](results.pdf#page=1133) · [Products](data/degree-1229-floor-69.json) · [Verifier](scripts/check_1229_floor_69.py)

**A restriction on $p+1$ for unknown prime factors in degree 1,229.** For every prime divisor $p\le 7{,}357{,}747{,}248{,}531{,}030{,}950{,}448$ of the cofactor, the prime factors $r$ of $p+1$ above $10^8$ with $\operatorname{ord}_r(2)>1229$ have product greater than 637,672,906,556,050, counting multiplicity. Three Williams $P+1$ searches also give this bound with cutoff $10^6$ for every $p\not\equiv1\pmod{48}$. [Proof](results.pdf#page=1134) · [Products](data/degree-1229-plus-cover.json) · [Verifier](scripts/check_1229_plus_cover.py)

**Under ERH the short-interval exponent improves from 0.94 to 0.929.** Assuming the conclusion of [OpenAI’s December 11 preprint](https://github.com/openai/math/tree/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026), every sufficiently large degree $n$ has $\gg n^{0.929}/\log n$ normalized squarefree pentanomials with an irreducible factor of degree $3n/7-O(n^{0.929})$. The same argument gives whole irreducible polynomials of weight $n^{0.4645+o(1)}$ in degrees just above powers of two. Their primitivity is open. [Proof](results.pdf#page=1135) · [Unconditional finite checks](scripts/check_short_interval_density.py)

**Nearly a quarter of the coefficients can be prescribed with six primitive images.** In every sufficiently large degree $k$, any assignment to at most $k/4-25\log_2 k$ nonleading coefficients, with constant one if specified, admits an irreducible binary polynomial whose root and all its binary fractional linear images are primitive. Separately, at least $2^{0.5437k}$ polynomials of weight at most $0.2192k$ satisfy the same primitivity condition. Both results are unconditional. [Proof](results.pdf#page=1137) · [Small-field checks](scripts/check_quarter_scattered.py)

**In every sufficiently large degree $n$, at least $2^{0.544329n}$ primitive polynomials have at most $0.219009n$ terms.** All six binary fractional linear images of each root are primitive. The same count holds within $0.219009n$ coefficient changes of every monic constant-one template. A Laurent multiplier changes the phase on one circle and lowers the Fourier bound on a second contour. [Proof](results.pdf#page=1140) · [Exact identities and interval checks](scripts/check_laurent_shell.py)

**Every prime divisor $p\le 2^{73}$ of the degree-1,229 cofactor satisfies two restrictions.** We have $p-1=2458tq$ for one of ten possible $t$ and a prime $q>274724490443556468$. Also $p+1$ is an even multiplier at most 7,450,450 times one or two primes above $10^8$, each of binary order greater than 1,229. If the cofactor has thirteen prime factors with multiplicity, this covers at least the two smallest. [Proof](results.pdf#page=1142) · [Verifier](scripts/check_1229_both_sides.py)

**In degree 1,229 the first 19 conjugates of a root can span a space with all 524,287 nonzero elements primitive.** More than $2^{1001}$ polynomials of weight at most 601 have this property. Dimension 15 already occurs at weight at most 329. In every sufficiently large prime degree $n$, dimension $(2-o(1))\log_2 n$ is attainable at weight at most $0.219009n$. The proof identifies a different irreducible factor for each independent test in a logarithm model and transfers a polynomial lower bound to the field. [General proof](results.pdf#page=1143) · [Degree 1,229](results.pdf#page=1145) · [Verifier](scripts/check_1229_linearized_sieve.py)

**A largest interior exponent of 50 suffices for a primitive pentanomial in every fully factored Cunningham degree from five, and is necessary in degrees 1,800 and 2,520.** The unique minimizing triples there are $(35,49,50)$ and $(29,47,50)$. Among the 2,379 selected degrees above one, 944 have minimum primitive weight three and 1,435 have minimum weight five. The bound cannot hold in all degrees. For every $m\ge2$ there are blocks of $m$ consecutive degrees in which every irreducible polynomial has an interior exponent greater than $m$. [Proof](results.pdf#page=1147) · [Exact indices](data/cunningham-minima.csv) · [Order factors](data/cunningham-components.txt) · [Verifier](scripts/check_cunningham_minima.py) · [Search](scripts/cunningham_minima.cpp) · [November 2026 tables](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126a.txt)

**More than $2^{656}$ primitive degree-1,229 polynomials of weight at most 295 have a root whose first seven conjugates span a space of 127 primitive nonzero elements.** In a separate family of more than $2^{650}$ polynomials, all six binary fractional linear images of every nonzero sum of the first six conjugates are primitive. The sieve now limits each divisor to nine prime factors. [Proof](results.pdf#page=1149) · [Coefficients](data/degree-1229-seven-conjugates.json) · [Exact verifier](scripts/check_1229_seven_conjugates.py)

**For every degree-1,229 pentanomial root $r$ passing the four known order tests, the longest primitive run $z,zr,zr^2,\ldots$ has exactly 36,870 terms.** More than $2^{622}$ starts attain this length with each term a sum of six powers of $r$. For the ratio $r^K$, where $K$ is the product of the four known primes, more than $2^{600}$ starts give $2^{69}$ consecutive primitive terms in the same sumset. Also, more than $2^{707}$ sums of seven powers give primitive values for every nonconstant binary rational function of height at most seven and every nonzero combination of the first twelve conjugates. The order of $r$ remains open. [Proof](results.pdf#page=1152) · [Verifier](scripts/check_1229_primitive_runs.py)

**Every root of an irreducible degree-1,229 pentanomial has order above $2^{346}$.** Eleven extended searches cover the reciprocal pairs missing a known prime. For each of the 639,166 polynomials and each root $r$, more than $2^{687}$ sums $z$ of seven powers of $r$ have a ten-dimensional span of the first ten conjugates with every nonzero member primitive. In the span of the first seven conjugates, every quotient of distinct nonzero members is primitive too. This leaves the order of $r$ itself undetermined. [Proof](results.pdf#page=1155) · [Intervals](data/degree-1229-uniform-order-extension.csv) · [Verification](scripts/check_1229_uniform_order_extension.py)

**Under ERH, almost every degree $n$ admits a squarefree pentanomial with exponent gcd one and a factor of degree within $O((\log n)^2\log\log n)$ of $3n/7$.** The number of distinct root orders divisible by seven and at most $n$ giving factor degrees within $3h$ of $3n/7$ is asymptotic to $cA h/\log n$ when $(\log n)^2=o(h)$ and $h=o(\sqrt n)$. Here $A$ is Artin’s constant and $c$ is $3/5$ if seven divides $n$, $281/410$ otherwise. These orders are too small to prove primitivity. [Proof](results.pdf#page=1157) · [Finite checks](scripts/check_short_order_density.py) · [Mean-square estimate](https://arxiv.org/abs/1602.02906)

**Both neighbors of an unknown degree-1,229 prime factor are constrained by the same three Lucas searches.** For $p\mid C$, prime factors above $10^8$ with binary order greater than 1,229 have product above 1,267,672,796,495,470 in $p+1$ through $p\le 2^{100}$ and in $p-1$ through $p\le 2^{110}$, counting multiplicity. The respective exceptions are $p\equiv 1$ and $23\pmod{48}$. At least one prime of odd multiplicity avoids both classes. [Proof](results.pdf#page=1160) · [Verifier](scripts/check_1229_neighbor_cover.py)

**Every cofactor prime $p\le 2^{75}$ has $p-1=2458tq$ for a prime $q>1,066,786,155,735,732$ of binary order above 1,229.** Twelve blocks and two more intervals extend the search range fourfold. The multiplier $t$ is at most 55 or between 3,847 and 14,407. Only 24 and 48 can give $p\equiv1\pmod{48}$. [Proof](results.pdf#page=1162) · [Products](data/degree-1229-shapes-75.json) · [Verifier](scripts/check_1229_shapes_75.py)

**There are 22 primitive multipliers such that every degree-1,229 irreducible pentanomial root gives at least 21 primitive products.** The multipliers are eleven equally spaced Frobenius conjugates and their inverses. Eleven is optimal in this family. Without inverses the sharp length is twenty. For each maximizing step, more than $2^{690}$ starting values work through $2^{39}$ shifts by powers of a fixed four-test survivor. This leaves the orders of the sparse roots themselves open. [Proof](results.pdf#page=1164) · [Packed table](data/degree-1229-conjugate-cover.bin.gz) · [Verifier](scripts/check_1229_conjugate_cover.py)

**The unknown degree-1,229 cofactor has no prime divisor through $2^{70}$.** For each root passing the four known tests, more than $2^{630}$ sums of six powers have three consecutive conjugates spanning a three-dimensional space whose seven nonzero elements are primitive. Any five prescribed nonzero offsets have more than $2^{638}$ common primitive translates by sums of five powers. [Proof](results.pdf#page=1167) · [228 evaluation products](data/degree-1229-floor-70.json) · [Verifier](scripts/check_1229_floor_70.py)

**Every prime divisor $p$ of the degree-1,229 cofactor through $2^{75}$ has $p-1=2458tq$ with $t\le55$ and $q>274724490443556468$ prime.** The product of the prime factors of $p+1$ above $2^{22}$ with binary order above 1,229 exceeds 1,102,703,131,530. This second bound holds through $2^{100}$ outside $1\bmod240$. Lowering the cutoff to one million leaves only $1\bmod960$ exceptional in that larger range. [Proof](results.pdf#page=1176) · [Products](data/degree-1229-neighbors-75.json) · [Verifier](scripts/check_1229_neighbors_75.py)

**An explicit primitive polynomial of degree 1,229 has 511 terms.** Its root is $g^{134630113}$ for the certified $q=1024$ generator. Run the [verifier](scripts/check_1229_odd_trace_scan.py) with `--record-only` to check the [coefficient mask](data/degree-1229-primitive-511.json) directly. [Proof](results.pdf#page=1180)

**The exact minimum weight for 26-bit logarithms is 517 in the certified degree-1,229 field.** For the $q=1024$ generator $g$, the minimum occurs at $g^{48,409,063}$. Allowing cyclic shifts and either sign of the exponent covers 82,472,792,232 distinct primitive elements. The minimum through 25 bits is 523. The scan reconstructs each polynomial from 1,229 odd traces. The Python checker verifies 512 witnesses and its optional C++ backend replays the exhaustive search. [Proof](results.pdf#page=1180) · [Block winners](data/degree-1229-odd-trace-scan.json.gz) · [Verifier](scripts/check_1229_odd_trace_scan.py)

**Thirty-four possible multipliers remain for cofactor primes through $2^{75}$.** In $p-1=2458tq$, the class $t\equiv1\pmod3$ now requires $t\le30$. Among 271 new curves, at least 188 have probes on both quadratic twists at some prime divisor. The 813 probes found no factor. [Proof](results.pdf#page=1182) · [Multiplier checks](scripts/check_1229_multiplier_classes.py) · [Curve checks](scripts/check_1229_modular_grid.py)

**The minimum primitive weight stays at 517 through 27-bit exponents.** For positive powers of the certified $q=1024$ generator, the first drop below 523 occurs at exponent 48,409,063. The first drop below 517 occurs at 134,630,113 and reaches 511. Including rotations and negations gives 165,452,377,362 distinct primitive elements of weight at least 517 before that second drop. [Proof](results.pdf#page=1184) · [Verifier](scripts/check_1229_first_511.py)

**Every field element in degree 1,229 is a sum of 116 powers of any irreducible pentanomial root.** For each optimal conjugate family, more than $2^{693}$ sums of eight powers start runs of 773 trillion successive pairwise covers with ratio $r^K$. A sharper growth estimate and the measured small-prime occupancies allow the longer runs. [Proof](results.pdf#page=1185) · [Verifier](scripts/check_1229_long_covers.py)

**The exact maximum for one primitive multiplier is 785,497,338 primitive products among the 785,535,014 sparse roots of degree 1,229.** Requiring every pair of multipliers to cover every root, 16 individually optimal multipliers work together. With inverse closure the sharp maximum of individually optimal multipliers is 14. Allowing higher individual losses gives 32 multipliers in 16 inverse pairs, with at least 31 primitive products per root and all pairwise quotients primitive. [Proof](results.pdf#page=1189) · [Orbit counts](data/degree-1229-cover-occupancy.bin.gz) · [Verifier](scripts/check_1229_optimal_multipliers.py)

**Six consecutive primitive multipliers suffice for every surviving sparse ratio in degree 1,229.** For each root $r$ passing all four known tests, there is a progression $z,zr,\ldots,zr^5$ such that every sparse root gives at least five primitive products. Four consecutive terms together with their inverses give at least seven primitive products out of eight. Both uniform lengths are sharp at taps $(128,466,576)$. The Seroussi and Product ratios each allow exactly seven ordinary terms. [Proof](results.pdf#page=1194) · [Starts for all 256,511 classes](data/degree-1229-progression-covers.bin.gz) · [Verifier](scripts/check_1229_progression_covers.py)

**Exactly eight reciprocal pairs reach 519 terms or fewer among all nonzero thirty-bit logarithms in the certified degree-1,229 model.** All eight pairs are primitive. For the $q=1024$ generator, the minimum remains 511 terms through exponent $2^{30}-1$. Including signs and cyclic shifts gives 1,319,628,701,696 distinct elements. The nonprimitive ones have minimum weight 549. [Proof](results.pdf#page=1197) · [Checker](scripts/check_1229_log30.py)

**Every irreducible degree-1,229 pentanomial root gives 524,288 distinct minimal polynomials up to reciprocation in each of the first thirty rounds of powering.** Each odd integer $a<2^{20}$ gives one entry $r^{a^i}$ at round $i$. A single derivative product checks separation modulo every prime of the remaining cofactor. For each such prime $p$ through $2^{75}$, the factorization $p-1=2458tq$ has $q>499830699913303522$ prime and only 22 possible multipliers $t$. If one such $p$ divides the root order, separation holds through round 499,830,699,913,303,522. [Proof](results.pdf#page=1198) · [Checker](scripts/check_1229_power_grid.py)

**Every field element in degree 1,229 is a sum of at most 113 powers of any irreducible pentanomial root.** Exactly 114 powers also suffice with repetitions. For a root of order $m$, fewer than $225\cdot 2^{1229}/m$ elements can fail at length 112. Squaring enlarges all but one nonzero Fourier orbit, and averaging over powers cancels the remaining contribution. [Proof](results.pdf#page=1200) · [Integer checks](scripts/check_1229_fourier_cancellation.py)

**A nonprimitive degree-1,229 survivor must have more than 1.14 trillion product-one subsets of at most 585 distinct conjugates.** A counterexample would force at least 24,583 reciprocal pairs to share the same subsets of Frobenius indices. The proof combines three sine sums and bounds the error using the separation of short integer ratios. [Proof](results.pdf#page=1202) · [Frequency products](data/degree-1229-mixed-frequencies.json) · [Verifier](scripts/check_1229_mixed_failure.py)

**Two criteria now apply to every irreducible binary polynomial of degree 1,229.** A root is primitive exactly when no nonempty subset of at most 585 conjugates has product one. Equivalently, no two disjoint subsets of at most 203 conjugates each, not both empty, have equal products. A nonprimitive four-test survivor must have more than $4.5\cdot10^{18}$ unordered pairs giving such collisions. Exhaustive enumeration remains impractical. [Proof](results.pdf#page=1205) · [Criteria](results.pdf#page=1208) · [Verifier](scripts/check_1229_balanced_203.py)

**All 639,166 irreducible degree-1,229 pentanomials have root order above $2^{349}$.** Every field element is a sum of at most 109 powers of any one such root. Exactly 110 powers also suffice with repetitions. At length 108 fewer than $529\cdot 2^{1229}/m$ elements can be missing for a root of order $m$. [Proof](results.pdf#page=1209) · [Search records](data/degree-1229-uniform-order-349.csv) · [Verifier](scripts/check_1229_uniform_order_349.py)

**At most $O(n^{1.661})$ normalized irreducible binary pentanomials of degree $n$ have root order at most $n^2$.** This bound uses all four distances from each endpoint. Under GRH for primitive Dirichlet characters, the count drops to $n^{1+o(1)}$ and every such normalized irreducible has order at least $n^{2-o(1)}$. Normalization means exponent gcd one and holds automatically in prime degree. The [OpenAI formalization notes](https://github.com/openai/math/blob/main/lean/docs/384.md) include this GRH statement. We retain it as an explicit hypothesis. [Proof](results.pdf#page=1210) and [finite checks](scripts/check_sparse_trace_characters.py).

**If $f^3$ has at most 19 terms, a normalized irreducible binary pentanomial $f$ of degree $n$ has root order greater than $n^{2.08}$ for all sufficiently large $n$.** This holds whenever two independent equalities occur among the 25 exponents before cancellation, including when the support contains two distinct three-term progressions. For self-reciprocal pentanomials the exponent improves to $2.201$. The proof checks all 66 patterns of two independent relations. In degree 1,229 exactly 47 reciprocal pairs have two independent relations, and all pass the four known prime tests. [Proof](results.pdf#page=1215) and [verifier](scripts/check_sparse_cube_collisions.py) with optional `--replay` for the field tests.

**In degree 1,229, delete any three conjugates. An irreducible binary polynomial is primitive exactly when all products of 202 distinct remaining conjugates are different.** Equivalently, the characteristic polynomial of the 202nd exterior power of its companion matrix is squarefree. Any nonprimitive root passing the four known tests forces more than $2.76\cdot10^{16}$ unordered collisions between disjoint 202-element sets after three deletions. The test still involves too many products for direct enumeration. [Proof](results.pdf#page=1219) · [Verifier](scripts/check_1229_balanced_202.py) · [36 modular products](data/degree-1229-balanced-202.json)

**Products of exactly 200 conjugates now suffice to test primitivity in degree 1,229, even after deleting any three conjugates.** For any irreducible binary polynomial of this degree, primitivity is equivalent to distinctness of all these products. A nonprimitive survivor of the four known tests forces more than $2.83\cdot10^{16}$ disjoint collisions after the deletions. The proof combines 139 joint moments in one polynomial inequality. This remains too large for direct enumeration. [Proof](results.pdf#page=1224) · [Integer certificate](data/degree-1229-balanced-200.json) · [Verifier](scripts/check_1229_balanced_200.py)

**Every irreducible binary polynomial of degree $n\ge3$ admits a primitivity test using $\lfloor n/4\rfloor+1$ conjugates.** It is primitive exactly when no two disjoint sets of that size have equal products. The threshold is optimal for every even degree. The proof uses cyclic binary subtraction and requires no factorization of $2^n-1$. The number of subsets is still exponential. [Proof](results.pdf#page=1228) · [Exhaustive small checks](scripts/check_quarter_exterior.py)

**In prime degrees $5\le n\le1229$ and $n\ge2^{80}$ the primitivity test needs just $\lfloor(n+1)/6\rfloor$ conjugates per side.** This works even after deleting any two conjugates. The threshold is sharp whenever $2n+1$ is prime and divides $2^n-1$, with 580 verified examples through degree 100,000. The proof also gives a test with subfield norms in large composite degrees. [Proof](results.pdf#page=1231) · [Verifier](scripts/check_prime_sixth_exterior.py)

**In every odd degree $n\ge3$, primitivity is equivalent to distinct products on subsets of $\lfloor 2n/9\rfloor+1$ conjugates.** It suffices to compare disjoint pairs. This rank is optimal in every odd multiple of three from nine onward. The same test works in even degrees after checking the index primes 3 and 5 when applicable. [Proof](results.pdf#page=1238) · [Verifier](scripts/check_odd_exterior.py)

**For every root $r$ of an irreducible degree-1,229 pentanomial, write $\operatorname{ord}(r^K)=1+2458k$ with $K$ the known prime product.** Even after dividing $k$ by its gcd with $\operatorname{lcm}(1,\ldots,48)$, the quotient exceeds 499,830,699,913,303,522. When the order of $r^K$ is prime the same bound holds with 61 in place of 48. One exponent also transfers orders simultaneously for every pair of sparse roots and every consecutive block in a chosen circular ordering of the reciprocal pairs. [Proof](results.pdf#page=1242) · [Verifier](scripts/check_1229_stripped.py) · [Full window archive](data/degree-1229-full-windows.json.gz)

**Repeated cubing gives more than $2^{261}$ pairwise disjoint copies of the entire degree-1,229 census.** Each copy has 319,583 classes up to conjugacy and inversion. The cubing period of each class equals its root's period and exceeds $2^{292}$. A primitive root would require a period above $2^{319}$. The proof also shows that for each prime $p$ dividing the unresolved cofactor, the product of factors of $p-1$ above $10^7$, counted with multiplicity, is either a prime above 156,032,892,854,052 or exceeds $2^{65}$. [Proof](results.pdf#page=1247) · [Periods](scripts/check_1229_cube_period.py) · [Orders](scripts/check_1229_large_orders.py)

**Every irreducible degree-1,229 pentanomial root $r$ gives 524,288 distinct classes in each of the first $2^{204}$ rows of $r^{a^i}$, with $a$ odd below $2^{20}$.** Classes identify conjugates and inverses. More than $2^{148}$ rows can be selected so that across all 319,583 starting classes and 524,262 retained columns, every entry is distinct, has weight at least seven and preserves the starting order. For every prime $p$ dividing the unresolved cofactor through $2^{76}$, the form $p-1=2458tq$ has just 46 possible multipliers $t$ and a prime $q>499830699913303522$. [Proof](results.pdf#page=1253) · [Verifier](scripts/check_1229_shapes_76.py)

**Two primes of the unresolved degree-1,229 cofactor suffice to force a cubing period above $2^{343}$.** The same two primes work for all roots passing the four known tests whose order contains both. If $s$ surviving reciprocal pairs have shorter periods, one of those primes must be absent from at least half of their orders. The proof establishes existence of the two primes without identifying them. [Proof](results.pdf#page=1259) · [Order checks](scripts/check_1229_common_period.py)

**Six starting points per curve cover both quadratic twists at every cofactor prime outside $1\bmod48$.** This includes all such primes through $2^{74}$. On 120 new curves the 720 searches found no factor. All nine controls recovered their planted primes in stage two. [Proof](results.pdf#page=1263) · [ECM verifier](scripts/check_1229_paired_twists.py) · [Transcripts](data/degree-1229-paired-twists.log.gz)

**More than 99.99% of reduced fractions of height at most 614 built from the logged degree-1,229 factor base are primitive.** Each distinct field value counts once. Among those passing the four known tests, more than 99.995% are primitive. The same two percentages hold at heights 600 and 605. These bounds precede any restriction on minimal polynomial weight. [Proof](results.pdf#page=1266) · [Exact counts and replay](scripts/check_1229_fraction_density.py)

**Exactly two degree-1,229 pentanomial roots have rational expressions of minimum height 600 in the certified generator.** They are reciprocals. Through height 605 every expression needs a binary irreducible factor of degree at least 158, so none of the more than $2^{743}$ primitive fractions in the logged family works. A root with taps $(9,438,470)$ has a quadratic norm expression of minimum height 302. [Proof](results.pdf#page=1271) · [Verifier](scripts/check_1229_fraction_height.py) · [Short fractions](data/degree-1229-fraction-height.json)

**Four linked degree-1,229 pentanomials now have root orders above $2^{366}$.** The bound applies to taps $(166,249,332)$ and $(332,726,1089)$, their reciprocals and all 6,029,474 products of signed conjugates from the two orbits. The full orders remain open. [Order bound](results.pdf#page=1275) · [Verifier](scripts/check_1229_order_interval_relations.py)

**Every element of the degree-1,229 field is a sum of at most 89 powers of any fixed irreducible pentanomial root**, down from 109. Exactly 82 powers suffice for all four-test survivors, 78 for the product candidate, and 76 for Seroussi’s root and the seventh-power pair. A direction bound for a Cartesian product with a translated copy on one axis also puts optimal primitive runs inside sums of six powers for every root. [Proof](results.pdf#page=1276) · [Integer checks and 171 small-field tests](scripts/check_1229_translated_directions.py)

**Four conjugates can be deleted in three patterns before the degree-1,229 product test.** Delete any affine image of $(0,1,2,4)$, $(0,1,2,5)$ or $(0,1,5,7)$. Distinctness of all 200-factor products still characterizes primitivity. The additive-closure test now needs $2^{199}-1$ odd indices for every degree-1,229 element, down from $2^{202}$ for four-test survivors. This remains impractical to enumerate. [Proof](results.pdf#page=1281) · [Sharp rotation bounds](scripts/check_1229_four_deletions.py)

**Height 21 is sharp for rational parametrizations of a degree-1,229 pentanomial root $r$ and $r^q$ with $q=256,512,1024,2048$.** Only taps $(234,644,878)$ and their reciprocal attain it, at $q=2048$. The parameter $t=r^{117}$ has the same order as $r$. Five polynomial values at $t$ of degrees 1, 2, 8, 11 and 14 give a quotient with that same order. The logarithms at this parameter remain open. [Proof and family](results.pdf#page=1285) · [Verifier](scripts/check_1229_rational_21.py) · [Six new equations](data/degree-1229-rational-21.json)

**Six irreducible degree-1,229 reciprocal pairs admit a two-product identity using just $1+T$ and $1+T+T^2$ at a common power of the root.** Allowing cancellations adds no pairs. Each pair gives two explicit elements of degree 2,458 whose orders equal the sparse root’s order times $2^{1229}+1$. The base order remains open. [Classification and counting argument](results.pdf#page=1289) · [Verifier](scripts/check_1229_dilated_products.py)

**Just 210 logged factors suffice to represent every nonzero degree-1,229 field element as a fraction of height at most 196,731.** Height 15,000 cannot cover even the primitive elements using these factors. The exact lattice reduction converts a given logarithm to a fraction. For the known 104-bit projection of the root with taps $(27,50,77)$ it produces two primitive evaluations of degrees 83,745 and 84,109. The full root logarithm remains open. [Proof](results.pdf#page=1292) · [Verifier and converter](scripts/check_1229_fraction_cover.py) · [Relation basis](data/degree-1229-fraction-cover.json.gz)

**Each of fourteen sparse roots has 32 primitive fractions matching its 104-bit logarithm after Frobenius shifts.** Their heights are at most 171, with one per root at most 153. After undoing the shifts and dividing the root by each match, at least 19 of the 32 quotients generate the full subgroup of order $(2^{1229}-1)/M$, where $M$ is the product of the three smallest known primes. The sparse root’s own order remains open. [Proof and general bound](results.pdf#page=1295) · [Verifier and residue converter](scripts/check_1229_projected_cover.py) · [448 witnesses](data/degree-1229-projected-cover.json.gz)

**Every nonzero element in degree 1,229 is a signed product of 91 distinct degree-40 irreducible evaluations.** With 99 factors every factor, every pairwise product and quotient, and all nonempty proper prefix and suffix products can be primitive simultaneously. Every sparse root passing the four known prime tests also has more than $2^{672}$ matching primitive fractions of height 600 whose residuals generate the subgroup of order $C$. These existence bounds leave the sparse root’s own order open. [Exact products](results.pdf#page=1298) · [Four-prime projection](results.pdf#page=1301) · [Rational bounds](scripts/check_1229_quadratic_products.py)

**One relative-degree-57 logarithm now suffices for each degree-1,229 sparse root.** This lowers the Product target from 58 and gives a second Seroussi equation at 57. Each new equation puts the root’s conjugate and its unknown norm in a set of 729 explicit values. Every quotient of distinct values is primitive and at least 716 members are primitive. The root itself could still be an exception. [Proof](results.pdf#page=1303) · [Witnesses](data/degree-1229-degree57.json) · [Verifier](scripts/check_1229_degree57.py) · [Search](scripts/find_1229_degree57.cpp)

**For each fixed odd $m$, all sufficiently large degrees $n=m2^a$ have primitive binary polynomials with at most $n^{0.810142}$ terms.** This improves the exponent $0.836$ for the polynomial itself. Its translate has at most $n^{0.896241}$ terms and all six binary fractional linear images of a root have distinct primitive minimal polynomials. The first bound also holds for $n=2^a s^2$ with $s$ odd and $2^a\ge64\log_2 n$. The proof counts cancellations using the lengths of runs of ones in binary exponents. [Proof](results.pdf#page=1305) · [Verifier and degree-256 examples](scripts/check_progression_primitive_compositions.py)

**More than 98.33% of parameters in the exceptional odd binomial family are excluded from primitivity.** For $M_d(Y)=Y^{2^d+1}+Y^3+1$ and $F_d=M_d(X+X^{2^d-1})$, the census through factor degree 200 covers 95.3052% of even parameters for $M_d$ and 92.6774% for $F_d$. Additional outer factors raise the first coverage to 96.6608%. At $d\equiv84\pmod{156}$, one degree-13 outer factor yields 335 distinct degree-156 factors of $F_d$. The first unresolved parameter is still 44. [Proof](results.pdf#page=1308) · [Factors](data/odd-binomial-orbits.csv) · [Verifier](scripts/check_odd_binomial_orbits.py)

**One fraction fails, three suffice in degree 1,229.** For the calibrated generator, no irreducible pentanomial root has a fraction of height at most 614 with all factor degrees at most three over $\mathbb F_{2^{20}}$. The scan tested 392,767,507 numerators, one per reciprocal pair. Every nonzero target has more than $2^{1414}$ ordered representations by three primitive fractions of height 510 splitting into cubics. Every nonconstant binary divisor of each numerator and denominator also evaluates to a primitive element. The count leaves two fractions open and does not certify the target's order. See [the proof](degree-1229-cubic-products.tex), [the scan](scripts/check_1229_fraction_height.py) and [the bounds](scripts/check_1229_cubic_products.py).

**Arithmetic progression gives a strict advantage when counting terms one power at a time.** For $h=X^d+X^j+X^2$ with $4\mid d$ and odd $2<j<d$, the progression $j=d/2+1$ gives a sum of power weights below $k^{1.620284}$ for $2^{k-o(k)}$ primitive compositions of outer degree $k$. Every other $j$ admits only $2^{o(k)}$ outer polynomials with sum below $k^{1.62293}$. The argument allows further cancellation between different powers. [Proof](results.pdf#page=1314) · [Exact checks](scripts/check_trinomial_power_gap.py)

**Twenty-three degree-57 norms per sparse root give simultaneous order tests.** For each of Product and Seroussi, take the root, its associated norms and all quotients between different signed Frobenius orbits. Of 3,335,171,712 distinct elements across the two lists, at least 3,334,930,828 are primitive. Within each list the subgroup indices of the orbits passing the known prime tests are pairwise coprime. The root itself can still be an exception. [Proof](results.pdf#page=1317) · [Records](data/degree-1229-norm-orbits.json) · [Verifier](scripts/check_1229_norm_orbits.py)

**Every field element is a sum of at most 73 powers of any irreducible degree-1,229 pentanomial root**, improving 89. Exactly 74 powers also suffice, with repetitions. The bounds are 67 for all four-test survivors, 60 for Product and 56 for Seroussi and the seventh-power pair. Adding one row to a grid proves $|4H|\ge\min(|H|^2/3,(q-1)/2)$ for a multiplicative subgroup spanning a binary field of size $q$. Maximum-length primitive runs now fit inside $5H$, and a sum of five powers can have its first 13 conjugates span a space whose nonzero elements are all primitive. [Proof](results.pdf#page=1320) · [Verifier](scripts/check_1229_extra_row.py)

**Every field element is a sum of at most 69 powers of any irreducible degree-1,229 pentanomial root.** Exactly 70 also suffice with repetitions. The bounds improve to 63 for four-test survivors, 58 for Product and 54 for Seroussi and the seventh-power pair. A repeated-root argument removes the earlier size restriction on the grid. It also proves $|4(AB)|\ge\min(|A||B|/3,(q-1)/2)$ in a binary field of size $q$ when $A$ spans the field additively and both sets have at least two elements. [Proof](results.pdf#page=1325) · [Verifier](scripts/check_1229_frobenius_grid.py)

**A nonprimitive binary element of degree 1,229 always has a relation on at most 396 nonadjacent conjugates.** Using either sign for each exponent, the product is one. Rotation fixes a positive term at index 614 and leaves at most 197 terms in positions 1 through 612 and at most 198 in positions 616 through 1,228. A nonprimitive survivor of the four known tests has more than 31 trillion such normalized relations. The lists remain too large to enumerate. [Proof](results.pdf#page=1331) · [Integer certificate](data/degree-1229-signed-windows.json) · [Verifier](scripts/check_1229_signed_windows.py)

**In every odd degree $n\ge5$, a nonprimitive binary element has a product-one relation on at most $\lfloor4n/11\rfloor$ nonadjacent conjugates, allowing inverses.** The bound is sharp in every odd multiple of eleven. A divisor formula gives the exact worst case whenever some $d\mid n$ has $2d+1$ prime with 2 of order $d$ modulo that prime. Two fixed windows suffice, with at most $\lfloor(n+1)/6\rfloor$ terms per side in every prime degree. [Proof](results.pdf#page=1333) · [Verifier](scripts/check_odd_signed_windows.py)

**In degree 1,229, comparing products of 199 conjugates with products of 200 others detects every nonprimitive element.** This works even after any three deletions. For the translate criterion the number of odd indices drops from $2^{199}-1$ to $3\cdot2^{197}-1$. The proof adds 39 mixed fifth moments and checks 144 modular products. Direct enumeration is still impractical. [Proof](results.pdf#page=1336) · [Certificate](data/degree-1229-asymmetric.json) · [Modular products](data/degree-1229-fifth-products.json) · [Verifier](scripts/check_1229_asymmetric.py)

**Products of exactly 199 conjugates suffice to test primitivity in degree 1,229.** Comparing disjoint sets still works after any three deletions. The corresponding translate test uses $2^{198}-1$ odd indices. The proof controls three correlated errors with one quadratic form. Both tests remain too large for enumeration. [Proof](results.pdf#page=1341) · [Certificate](data/degree-1229-balanced-199.json) · [Modular products](data/degree-1229-extra-frequencies.json) · [Verifier](scripts/check_1229_balanced_199.py)

**The Product root in degree 1,229 reduces to one degree-56 logarithm.** The new identity lowers the previous 57 by one and enables repeated halving. Two rounds give 1,029 degree-28 terms and then 1,058,841 degree-14 occurrences. The full field identities are verified. The remaining logarithms modulo the cofactor are unknown. [Proof](results.pdf#page=1345) · [Certificate](data/degree-1229-degree56.json) · [Verifier](scripts/check_1229_degree56.py)

**3,264 Gauss-period logarithms suffice for any of the 639,144 survivors in degree 1,229.** Reordering 436 equations saves 76 inputs. An integral flow proves that even an arbitrary choice of 3,263 inputs cannot suffice under the stated substitution rules, weights and index bound. The list specifies which logarithms to find. [Proof](results.pdf#page=1346) · [Inputs](data/degree-1229-period-flow.json) · [Flow](data/degree-1229-period-flow.bin.gz) · [Verifier](scripts/check_1229_period_flow.py)

**Every prime divisor of the remaining degree-1,229 cofactor exceeds $2^{71}$.** Thirteen new intervals raise the lower bound to 2,365,402,177,675,132,365,641. All 639,144 survivors have root order above $2^{357}$. If there are thirteen prime factors with multiplicity, at least nine are below $2^{75}$. [Proof](results.pdf#page=1347) · [426 products](data/degree-1229-floor-71.json.gz) · [Verifier](scripts/check_1229_floor_71.py)

**3,260 supplied period logarithms suffice in degree 1,229.** The new prime bound and 442 more Dickson factorizations give a test covering 7,031 masks. A flow proves optimality for its particular scalar moment and substitution rules. The logarithms themselves remain unknown. [Proof](results.pdf#page=1348) · [Inputs](data/degree-1229-period-3260.json) · [Flow](data/degree-1229-period-3260.bin.gz) · [Verifier](scripts/check_1229_period_3260.py)

**3,210 projected logarithms suffice for any of the 639,144 survivors in degree 1,229.** A character-dependent test uses polynomials whose logarithms are unknown. Combining labels by their Euclidean norm keeps the bound valid even if their cosets coincide. On the same 6,508 covered masks, the score rises from 1,213.6502 for the central vector alone to 1,227.1046, above the required 1,227. The requested logarithms have yet to be computed. [Proof](results.pdf#page=1349) · [Masks and weights](data/degree-1229-coset-moment.json) · [Verifier](scripts/check_1229_coset_moment.py)

**One degree-seven branch of the Product root now reduces to quadratics and cubics.** A Krylov calculation recovers the denominator constants for 201 pencil equations. Expanding 51,686 further halvings and combining equal terms leaves 52,804,298 relative quadratics and 502,086 relative cubics with a primitive multiplier. This verifies one branch. The remaining logarithms and the root order are open. [Proof](results.pdf#page=1351) · [Pencils](data/degree-1229-product-septic.json) · [Halvings](data/degree-1229-product-septic.bin.gz) · [Verifier](scripts/check_1229_product_septic.py)

**At least 1,017 of 1,030 signed products in a degree-14 branch are primitive.** A determinant of degree at most 77 screens septic pencils. All 1,029 septics in the first degree-14 Product branch reduce to relative degrees at most six. Leaving at most one septic in place gives 1,030 products. A single gcd shows that each unknown prime can rule out at most one. This count leaves the order of the original pentanomial root open. [Proof](results.pdf#page=1354) · [Pencils](data/degree-1229-product-fourteen.json) · [Verifier](scripts/check_1229_product_fourteen.py)

**All 210,994 quintics in the first degree-14 Product branch admit quartic pencils.** For each of the 1,030 starting products, some primitive substitution leaves at most three quintics. At least 2,047 of the 2,060 choices replacing either none or all are primitive. Partial substitutions give at least 3,627,562,467 distinct primitive field elements. Their minimal polynomials need not be sparse. [Proof](results.pdf#page=1357) · [Pencils](data/degree-1229-product-quintics.bin.gz) · [Verifier](scripts/check_1229_product_fourteen.py)

**Under ERH the short-interval exponent improves from 0.929 to 0.9207.** Assuming the conclusion of [OpenAI’s December 11 preprint](https://github.com/openai/math/tree/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026), every sufficiently large interval $(X-H,X)$ with $X^{0.9207}\le H\le X/2$ contains $\gg H/\log X$ primes $p$ with 2 primitive modulo $p$ and a prime factor of $p-1$ above $X^{0.53965}(\log X)^2$. Logarithmic weights and a sieve for two linear polynomials control the overlap of large factors. The resulting degree-$N$ pentanomials have an irreducible factor of degree $3N/7-O(N^{0.9207})$. [Proof](results.pdf#page=1360) · [Exact constants](scripts/check_short_interval_large_factor.py)

**3,206 projected Gauss-period logarithms suffice to certify any one of the 639,144 degree-1,229 survivors.** Using signed pairs of unknown factors raises the score from 1,226.3040 to 1,227.0037 with the same inputs and singleton weights. The archive specifies which logarithms are needed. Their values remain unknown. [Proof](results.pdf#page=1365) · [Inputs and weights](data/degree-1229-paired-moment.json) · [Verifier](scripts/check_1229_paired_moment.py)

**The entire degree-1,229 Product root now reduces to factors of relative degree seven and a known power of the generator.** Three rounds give 1,089,547,389 occurrences. A subfield test certifies every final degree without listing a billion factors. At least 26,223,353 products obtained by stopping some branches early are primitive. The logarithms needed to test the original root remain unknown. [Proof](results.pdf#page=1367) · [Line indices](data/degree-1229-product-lines.bin.gz) · [Verifier](scripts/check_1229_product_lines.py)

**3,204 projected Gauss-period logarithms suffice to certify primitivity for any one of the 639,144 survivors at degree 1,229.** Giving a factor and its inverse different weights yields an exact score above 1,227.3455. Six additional P−1 intervals raise the proven order of every survivor above $2^{357.78}$. The required logarithms remain unknown. [Proof](results.pdf#page=1370) · [Inputs, weights and products](data/degree-1229-directed-moment.json.gz) · [Verifier](scripts/check_1229_directed_moment.py)

**A shorter exact equation for the degree-1,229 Product root has 2,180,153,621 relative cubic occurrences.** The denominator needs only two halving rounds. Direct subfield checks certify the last 2,118,711 lines. At least 28 of 41 products from full or partial substitution are primitive, including at least five with at most 3,089 occurrences. Primitivity of the original root remains open. [Proof](results.pdf#page=1373) · [Quotient](data/degree-1229-product-shorter.json) · [Lines](data/degree-1229-product-shorter.bin.gz) · [Verifier](scripts/check_1229_product_shorter.py)

**The twisted family now satisfies $\log\operatorname{ord}(x)>2.910\sqrt n$ in every irreducible degree $n\ge 2^{141}+2$.** This applies unconditionally to the pentanomials in degrees $2^{141}+4$ and $2^{191}+4$. The proof separates cyclotomic factors and uses Frobenius to distinguish more products. The verifier checks 43,690 small examples and bounds the two finite sums by interval arithmetic. [Proof](results.pdf#page=1376) · [Verifier](scripts/check_twisted_cyclotomic_order.py)

**Signed Gauss fractions raise the unconditional lower bound on $\log\operatorname{ord}(x)$ to $3.504\sqrt n$ at $n=2^{141}+4$ and $3.769\sqrt n$ at $n=2^{191}+4$.** For every irreducible twisted polynomial $D_p$ of degree $n\ge 2^{141}+2$ the coefficient is at least $3.463$. A lattice argument using Corvaja and Zannier gives $4.184$ for sufficiently large degrees with no explicit threshold. Primitivity remains open. [Proof](results.pdf#page=1380) · [Verifier](scripts/check_gauss_partition_order.py)

**Two degree-1229 Seroussi reductions give 3,403 primitive ratios.** The 82 products and the original root at a common Frobenius power give pairwise primitive quotients. At least 69 products are primitive, including at least 23 of the 36 with at most 3,089 occurrences. One full reduction uses only relative cubics, the other includes two relative quadratics. This leaves the original root undecided. [Proof](results.pdf#page=1386) · [Verifier](scripts/check_1229_seroussi_shorter.py) · [Quotients](data/degree-1229-seroussi-shorter.json) · [Line indices](data/degree-1229-seroussi-shorter.bin.gz)

**The order threshold for almost all roots of almost all squarefree binary pentanomials increases from $n^{62/61-\epsilon}$ to $n^{36/35-\epsilon}$.** This holds in every sufficiently large degree for fixed small $\epsilon>0$ and constant term one. It also applies to the family with all factor degrees above a fixed cutoff and an odd number of factors. The proof uses two counts of shared neighbors to bound additive energy. [Proof](results.pdf#page=1388)

**Twelve Dickson sums lower the degree-1229 primitivity test to 3,203 projected logarithms.** The same inputs would suffice for any of the 639,144 survivors. The identities extend the list of covered factors from 6,936 to 6,948 and give an exact score above 1,227.1246. The logarithms remain unknown. [Proof](results.pdf#page=1395) · [Verifier](scripts/check_1229_period_images.py) · [Certificate](data/degree-1229-period-images.json.gz)

**All 639,144 four-test survivors in degree 1229 have root order above $2^{358}$.** Six more intervals raise the lower bound on every unknown prime factor to 3,477,122,494,862,130,934,129. If there are thirteen factors with multiplicity, all are below $2^{84}$. For each survivor, 3,202 projected period logarithms would suffice to prove primitivity. The logarithms remain unknown. [Proof](results.pdf#page=1397) · [Verifier](scripts/check_1229_order_358.py) · [Certificate](data/degree-1229-order-358.json.gz)

**Four sums of three Dickson polynomials reduce the degree-1229 criterion to 3,201 projected logarithms.** Remove mask 9917 from the previous input list. With the same weights, three new equations give a score just below 1,227 and the fourth takes it above 1,227.0047. The inputs remain unknown. [Proof](results.pdf#page=1399) · [Verifier](scripts/check_1229_dickson_triples.py) · [Previous input list and weights](data/degree-1229-order-358.json.gz)

**The quadratic order bound now holds through degree 2,500.** For every degree from 19 through 2,500, an irreducible binary trinomial or pentanomial with exponent gcd one has root order greater than the square of the degree. All 21,588 additional candidate orders fail the simultaneous trace test. The verifier accepts `--quick --extend-to 2500` to repeat the extension using the saved earlier survivors. [Proof](results.pdf#page=1400) · [Verifier](scripts/check_quadratic_trace_sieve.py) · [Order and trace search](scripts/check_quadratic_trace_sieve.cpp)

**Quadratic orders force weight at least 23 in degrees 73 through 3,000.** For binary irreducibles with exponent gcd one and root order at most the square of the degree, the last degrees for weights at most 3, 5, 7, 9, 15 and 21 are 9, 18, 24, 36, 60 and 72 respectively. From degree 100 through 3,000 there are ten interior terms within 138 positions of each end, with 138 attained at degree 2,340. The check covers 44,658,787 factors after the dilation and dense cases. [Proof](results.pdf#page=1401) · [Verifier](scripts/check_quadratic_end_terms.py) · [Trace calculation](scripts/check_quadratic_end_terms.cpp)

**No irreducible binary trinomial or pentanomial of odd degree through 100 million has a root that is a product from two proper subfields of coprime degrees.** A two-dimensional lattice gives the sharper scalar bound $A<2i^2$. In odd degree the exclusion holds with no upper limit on the larger degree if the smaller one is at most 10,000. For distinct odd primes $p<q$ with $p\le10^6$, the order of every such degree-$pq$ root has a prime-power divisor $M$ with $\operatorname{ord}_M(2)=pq$. [Lattice proof](results.pdf#page=1404) · [Census](results.pdf#page=1406) · [Verifier](scripts/check_scalar_diamond.py)

**In degree $2q$ for every odd prime $q$, the only irreducible binary trinomials or pentanomials lacking a full-degree prime-power component are the quadratic scalar lifts and a single reciprocal pair in degree ten.** The pair has order 93. For coprime degrees $1<s<t$ and exponent gcd one, a split outside the quadratic and quartic lifts now requires $st\le(s+1)^3$ in both parities. Through smaller degree 10,000, only the lifts and the degree-ten pair occur. [Proof](results.pdf#page=1408) · [Classification](results.pdf#page=1411) · [Verifier](scripts/check_scalar_triangles.py)

**No odd-degree irreducible binary trinomial or pentanomial has a root that splits across two proper subfields of coprime degrees.** This removes the degree cutoff. In degree $pq$ for distinct odd primes the root order must therefore contain a prime power $M$ with $\operatorname{ord}_M(2)=pq$. In all degrees with exponent gcd one, only the quadratic and quartic scalar lifts and the reciprocal pair of order 93 split. The proof combines two bounds on one lattice with an exact interval calculation. It does not settle primitivity in degree 1,229. [Proof](results.pdf#page=1413) · [Verifier](scripts/check_scalar_lattice.cpp)

**For every pair of distinct odd primes $p<q$, a degree-$pq$ irreducible binary trinomial or pentanomial has a full-degree prime in its root order exactly when some tap is not divisible by $q$.** In degrees $p^a q^b$ the analogous tap test with $q^b$ detects a prime whose binary degree is divisible by $pq$, for all pairs except possibly $(3,7)$. For that pair the test holds when $b=1$, $3^{a-1}\ge6\cdot7^b$, or the degree is at most 567. A more general criterion handles coprime factors when lifting can cross in only one direction and excludes lifting at seven. [Proof](results.pdf#page=1419) · [Row checks](scripts/check_scalar_cuts.py) · [Direct checks](scripts/check_scalar_cut_orders.cpp)

**All 639,144 four-test survivors have root order above $2^{358.111}$.** Two further intervals raise the prime bound to 3,662,455,704,519,218,646,349. If the unresolved cofactor has thirteen prime factors with multiplicity, at least nine are below $2^{74}$ and all are below $2^{83}$. The revised criterion needs 3,201 projected period logarithms, which remain unknown. [Proof](results.pdf#page=1425) · [Products and weights](data/degree-1229-order-358111.json.gz) · [Verifier](scripts/check_1229_order_358111.py)

**With 3,200 verified period logarithms, any four-test survivor in degree 1,229 has order above $2^{1157.298}$.** This is conditional. The logarithms remain unknown. If the root were still nonprimitive, its index would be a single prime between $3.66\times10^{21}$ and $3.84\times10^{21}$. Any one of 3,652 additional logarithms completes the proof. The verifier uses 13 affine identities and 3,496 additional Dickson compositions. [Proof](results.pdf#page=1426) · [Relations](data/degree-1229-period-3200.json.gz) · [Verifier](scripts/check_1229_period_3200.py)

**More than $2^{613}$ primitive degree-1,229 polynomials have at most 343 terms and at most ten odd exponents.** All their odd exponents lie between 1,193 and 1,229. This improves the previous joint bound of 359 terms. The separate 295-term result allows more odd exponents. [Proof](results.pdf#page=1124) · [Verifier](scripts/check_1229_odd_343.py) · [Integer coefficients](data/degree-1229-odd-343.json)

**In every sufficiently large degree $n$, at least $2^{0.54429n}$ primitive binary polynomials have at most $0.219019n$ terms.** The same count holds within that many coefficient changes of any monic constant-one template. Combining two distributions and permuting their positions allows the proof to bound both Fourier generating functions at the same angle. [Proof](results.pdf#page=1122) · [Interval bounds and exact checks](scripts/check_rotated_shells.py)

**A single tilted shell gives the bound $0.2192n$.** In every sufficiently large degree $n$, at least $2^{0.5437n}$ primitive binary polynomials have at most $0.2192n$ terms. The same count holds within that many coefficient changes of any monic constant-one template. Sampling a prescribed mix of ones and zeros in the middle block produces cancellation in the Fourier estimate. [Proof](results.pdf#page=1120) · [Rational bounds and identity tests](scripts/check_tilted_shell.py)

**Five terms are necessary and sufficient in degrees 174,533 and 216,317.** The primitive pentanomials have interior exponents $(73,78,95)$ and $(11,88,132)$, respectively. Shorter witnesses in degrees 130,439 and 136,883 lower the largest interior exponent from 408 to 53 and from 464 to 66. All twenty exponents on the December 13, 2026 [PrimePages Mersenne cofactor list](https://t5k.org/top20/page.php?id=49) have witnesses with interior exponents at most 132, and nineteen meet the bound 95. [Proof and table](results.pdf#page=1119) · [Verifier for all twenty](scripts/check_mersenne_cofactor_list.py)

**Eight more degrees have primitive pentanomials.** The largest interior exponent is at most 75 in each of degrees 51,487, 78,737, 86,137, 106,391, 132,929, 151,013, 157,457 and 175,631. Five terms are necessary in degree 151,013. The proofs use published ECPP results for the largest prime factors. [First four witnesses](results.pdf#page=1117) · [Second four](results.pdf#page=1118) · [Python verifier](scripts/check_large_cofactor_pentanomials.py) · [NTL verifier](scripts/check_large_cofactor_pentanomials.cpp) · [Residues and certificate identifiers](data/large-cofactor-pentanomials.json)

For five degree-1,229 candidates, including Seroussi’s and Product, three explicit elements of the original field have a product equal to $r^{3687}$, which has exactly the sparse root $r$’s order. They come from seven points on one plane quartic over the eight-element field. Each point shares a divisor class with a point whose first coordinate is certified primitive. Determining the product’s order still requires the unresolved cofactor test. [Proof](degree-1229-genus-three-pencils.tex) · [Field elements](data/degree-1229-genus-three-pencils.json) · [Order checks](scripts/check_1229_genus_three_functions.py)

For any irreducible binary trinomial or pentanomial of degree $n$, raising a root to a prime exponent $\ell\ge31$ gives an element of degree at least $6n/(\ell-1)$ whenever $\ell$ does not divide every exponent of the polynomial. Equality occurs in infinitely many degrees for $\ell=31$. [Proof and exceptional cases](sparse-prime-power-large-drops.tex)

The degree-1,229 pentanomial with taps $(14,24,275)$ has a root $r$ for which $r^{5045}=P(r)$, with $P$ primitive of degree 275. Three further candidates give primitive companions of degrees 283, 285 and 302. In each case an affine norm has exactly the sparse root’s order. An exhaustive check through exponent 65,536 shows that 275 is the least possible irreducible remainder degree greater than one in that range. [Equations and proof](degree-1229-affine-norm-companions.tex) · [Verifier](scripts/check_1229_affine_norm_companions.py)

Three degree-1,229 candidates now have explicit elements with two prescribed field norms. For taps $(8,303,1024)$, $(111,322,1024)$, and $(252,1019,1024)$, one norm is exactly the sparse root and the other is primitive in degree 1,024. Each element has order greater than $2^{7868}$. Its norm in degree 4,916 is primitive exactly when the degree-1,229 root is primitive. For the first pair of taps, the construction uses the certified primitive pentanomial $X^{1024}+X^{303}+X^{205}+X^8+1$. [Formulas and order proofs](degree-1229-linear-fraction-norms.tex) · [Verifier](scripts/check_1229_linear_fraction_norms.py)

For the Product root with taps $(27,50,77)$, a verified family contains 20,030,505 elements including a conjugate of the root itself. Of these, at least 20,029,514 are primitive. Each of 20,029,526 other specified elements generates the entire degree-1,229 multiplicative group together with that root. Its individual order remains open. [Full-field equations and count](degree-1229-product-isogeny-compression.tex) · [Endpoint equations](degree-1229-product-endpoint-equations.tex)

For the degree-1,229 pentanomial $P(X)=X^{1229}+X^{1228}+X^{260}+X^{10}+1$, the 57-term polynomial $P(X^4+X^3)$ is irreducible and is primitive exactly when $P$ is primitive. With $q=2^{1229}$ the lifted root has order $(q+1)(q^2+1)$ times the original root's order. All fourteen primes contributed by the extension are certified. The exhaustive minimum weights for rational norm pullbacks of minimum height in relative degrees two through five are 97, 69, 57, and 75. In degree 4,916 exactly two pentanomials have a root of order $q^2+1$. [Proof and polynomials](degree-1229-minimal-norm-lifts.tex) · [Verifier](scripts/check_1229_sparse_norm_lifts.py) · [Quartic factor certificates](data/degree-4916-relative-orders.json)

For the all-degree conjecture, additive composed sums with a quadratic seed and no scalar multiplier produce exactly one polynomial with at most five terms across all primitive feedback polynomials of degree at least two. It is the primitive pentanomial $X^6+X^5+X^3+X^2+1$. For feedback degree $t$, the order criterion also covers multiplication by every nonzero scalar in $\mathbb F_{2^{2^t-1}}$. [Order criterion and weight bound](primitive-composed-sum-lines.tex)

No degree-1,229 irreducible pentanomial has a root whose ninth or eleventh power also has a minimal polynomial with at most five terms. Across all degrees exactly 58 primitive pentanomials have a sparse ninth-power image. Above degree 17, every sparse eleventh-power pair from a primitive pentanomial comes from a primitive trinomial with two exponents congruent modulo 33. This gives explicit pairs in degree 42,643,801. Above degree 29, sparse thirteenth-power images of primitive pentanomials occur exactly in degrees not divisible by four from primitive trinomials with two exponents congruent modulo 65. In degree 1,229 the minimum thirteenth-power weight is 17, attained by eight inputs. [Ninth and eleventh powers](sparse-ninth-eleventh-powers.tex) · [Thirteenth powers](sparse-thirteenth-powers.tex)

Monomial substitutions in arbitrary binary elliptic isogeny graphs produce $n^{1+o(1)}$ degree-$n$ pentanomial supports. Including cancellations leaves the degree-1229 count at 5,093 reciprocal supports and 18 irreducibles. A separate classification of equalities between two rational maps gives four sparse-root points on three curves. Each curve has points with both coordinates primitive in every extension degree $n\ge5$. All three can use the same primitive first coordinate exactly when $n\ge7$. On each curve fewer than $1.39\times10^{-40}\,2^{1229}$ points can have both coordinates fail the same unresolved prime-index test. Whether any of the four specific points does so remains open. [All isogeny graphs](elliptic-isogeny-graph-cancellations.tex) · [Four points and the exceptional-set bound](five-term-paired-rational-maps.tex) · [Common primitive coordinate](primitive-coordinates-three-curves.tex)

Three degree-1,229 roots are explicit field norms from cubic extensions. For taps $(139,406,417)$ a conjugate of the whole root is a rational function of height seven in the cubic parameter. In the calibrated generator field, the logarithms of all 30 irreducible binary octics can be recovered from 44 inputs, comprising 36 of degree 16 and eight of degree 40. The two exceptional octics in the Product denominator together require just five inputs. [Cubic parameters and norms](degree-1229-three-cubic-parameters.tex) · [Joint octic equations](degree-1229-octic-joint-terminal-descent.tex) · [Explicit lifts for an octic and a degree-40 factor](degree-1229-octic-zech-fibres.tex)

For the degree-1229 candidate with taps $(163,533,1066)$ there are eight verified equations in the certified generator field, each with just two unknown prime values. Computing the cofactor logarithm of one of those products would determine the root’s exact order. An independent formula gives the root order as the order of a product involving two explicit cubic norms over $\mathbb F_{16}$. [Eight two-factor equations](degree-1229-balanced-two-place-norms.tex) · [Cubic norm formula](degree-1229-balanced-dickson-descent.tex)

Exactly 61 of the 319,583 irreducible reciprocal pairs in degree 1229 admit a separable genus-zero quadratic presentation with five Laurent terms. Each presentation gives a rational function of degree two having the sparse root’s order. For taps $(163,533,1066)$, the norm of $w+\omega$ has the order of the sparse root, and $(w+\omega)/(w+\omega+1)$ has the full norm-one order $2^{1229}+1$. Primitivity of this explicit element $w+\omega$ in degree 2458 would certify the sparse root in degree 1229. [Classification, formula and exact orders](quadratic-five-term-rational-charts.tex) · [Exhaustive verifier](scripts/check_quadratic_five_term_rational_charts.py)

One of the degree-1229 isogeny specializations supplies two powers that are abscissae of an explicit basis of the full $(2^{1229}+1)$-torsion. The same graphs give whole primitive pentanomials in degrees 44,431, 84,211, 86,243 and 110,503. A related pentanomial of degree $2^{4353}+1$ has an irreducible factor of degree $(2^{2176}-1)^2$, every root of which has multiplicative order greater than $2^{2^{2174}}$. [Isogeny classification and point orders](degree-1229-elliptic-monomial-graphs.tex) · [Whole primitive examples](elliptic-graph-primitive-examples.tex) · [Large factor and order proof](balanced-elliptic-pentanomials.tex)

Both the Product and Seroussi pentanomial roots have 37 equations apiece with one unknown prime norm per equation. For each root, at least 24 of its 37 prime norms are primitive. After normalizing the Frobenius powers, all 666 pairwise quotients have full order. One nontrivial multiplicative relation between two normalized norms from the same root would determine its cofactor logarithm or split the unresolved cofactor. Two further Product equations each leave two prime norms, of degrees $(6,1217)$ and $(448,775)$. In the Seroussi degree-11 branch the minimum under all same-degree cubic pullback relations and the calibrated cubic norms is 12,561,192 unresolved cubics. [Single-prime equations](degree-1229-sparse-quartic-prime-fractions.tex) · [Two-factor Product equations](degree-1229-signed-power-cubic-factors.tex) · [Seroussi minimum](degree-1229-seroussi-cubic-fibre-minimum.tex)

Exactly five of the 319,583 reciprocal pairs in degree 1229 have a four-term multiple of degree at most 4,096. The five identities give explicit inverse maps for a cube and a seventh power, and a rational coordinate in which a root with taps $(145,435,542)$ has the order of the quadratic value $w(w+1)$. A separate arithmetic calculation proves that an ideal of norm equal to the unresolved cofactor has class order 7,025 in an explicit degree-eight number field. [Five multiples and inverse maps](degree-1229-four-term-multiples.tex) · [Cofactor obstruction](degree-1229-twisted-quartic-class.tex)

In the degree-44 branch for Seroussi’s pentanomial, one quartic factor from each of the two degree-22 equations now has a verified logarithm and full multiplicative order. Absorbing each quartic leaves a primitive multiplier and a product of factors of degree at most nine over $\mathbb F_{1024}$. In the degree-11 branch, a separate calculation certifies 1,508 further primitive quartic norms and eliminates one of the 9,707,505 remaining quartic factors. The original root also has 11,349 residual products with pairwise coprime indices, each coprime to the root index. At least 11,335 of those residuals are primitive. The root’s own order remains open. [Two individual quartic logarithms](degree-1229-seroussi-private-quartic-calibrations.tex) · [1,508 norms and the eliminated factor](degree-1229-seroussi-quartic-sibship.tex) · [11,349 whole-root equations](degree-1229-seroussi-quartic-root-residuals.tex) · [Replays and current targets](HANDOFF.md)

For the Product pentanomial, a quartic factor in its 1,012th Frobenius conjugate and an explicit octic have a product of full order. This gives eight equations whose residual indices are pairwise coprime and have product dividing the unresolved cofactor. The same computation certifies 246 individual octic norms and two quartic norms as primitive. [Product equation and eight residuals](degree-1229-product-translation-line.tex)

Among all 319,583 reciprocal pairs of irreducible degree-1,229 pentanomials, exactly eleven admit a sum of two rational functions whose finite zeros and poles all have degree at most six. Each sum is unique. This also classifies every multiplicative relation using these factors with numerator and denominator degrees at most 1,235. [Proof, eleven supports and two checks on the original candidates](degree-1229-smooth-unit-equations.tex) · [Signed powers](data/degree-1229-smooth-unit-equations.json)

A projective line formed by the roots of the published quartics gives 268,435,968 circle equations up to coefficient conjugacy. The affine census certifies exact orders for 262,144 products, including 87,513 primitive norms of individual degree-12 places. The checker can test an irreducible place of degree 6, 8 or 12 against the whole circle family by its polynomial mask. [Construction and orders](degree-1229-seroussi-quartic-root-lines.tex) · [Membership proof](degree-1229-seroussi-quartic-root-incidence.tex) · [Lookup and verification](scripts/check_1229_seroussi_quartic_root_lines.py)

All 1,048,576 nonsingular real circles in Seroussi’s pencil have now been evaluated. Their factorizations give 878,824 individual norms and 58,661 products of two cubics with distinct logarithms, all coprime to the 943-bit cofactor. The original-field checks give exact order $2^{1229}-1$ for 937,434 of those values. Of the remaining 51, 29 have index 36,871 and 22 have index 46,703. The table can be reproduced on a CPU, and any individual mask can be looked up directly from the published pencil data. [Catalogue and exact group indices](degree-1229-seroussi-real-compact-catalogue.tex) · [Lookup and replay](scripts/check_1229_seroussi_real_compact_catalogue.py) · [Research handoff](HANDOFF.md)

A new cubic occurs directly in the factorization of the 457th Frobenius conjugate of Seroussi’s pentanomial root. Its norm and the multiplier after including the three linear factors are both primitive. The ten remaining factors and the three remaining factors at shift 643 give two product norms that together generate the whole multiplicative group. In the degree-11 branch of the same root, cubic relations remove 9,103 cubic and 411 quartic labels from the previous signed equation. The resulting 22,273,927 places and all three updated primitive multipliers are independently reproducible. [Shift 457 and the 480-quartic minimum at shift 275](degree-1229-seroussi-sextic-frontier.tex) · [Cubic relations and signed equation](degree-1229-seroussi-cubic-relation-forest.tex)

The complete degree-1,229 pencil table is on the default branch. Of its 262,144 quartic norms, **262,128 are primitive**, nine have exact index 36,871 and seven have exact index 46,703. Every cofactor logarithm is a unit. All matrix equations and all original-field powers are reproducible on a CPU. In the sparse-root equation at shift 540, 43 more cubics and seven more quartics are now certified primitive, as are the three multipliers after incorporating them. The original pentanomial still has three uncalibrated norms in its literal factorization, of degrees 44, 430 and 743. [Orders and verification](degree-1229-seroussi-all-quartic-orders.tex) · [Complete logarithms](data/degree-1229-seroussi-all-quartic-cofactor-logs.bin.gz) · [Ordered masks](data/degree-1229-seroussi-all-quartic-masks.bin.gz) · [Look up any mask](scripts/read_1229_seroussi_quartic_log.py) · [CPU verifier](scripts/check_1229_seroussi_quartic_orders.py)

A degree-11 factor in the degree-44 Seroussi branch now has an equation involving only cubic and quartic norms. Direct multiplication in the original field checks all 23,048,505 signed factors. The scalar and circle tables give logarithms for 546,887 of them. Among 9,422 newly calibrated quartics, 9,421 are primitive and one has exact index 36,871. Folding 209,715 pairs of factors related by translation reduces the remaining product to 12,576,419 cubics and 9,707,916 quartics. A further 16 individual cubic logarithms and 462 two-cubic products remove 894 cubic factors, leaving 12,575,525. A different pencil removes another quartic at a cost of 656 additional distinct cubics. The available sibling and quartic choices give more than $2.43\times10^{23}$ distinct primitive residuals in the equation for the original root. [Degree-11 reduction and reproduction commands](degree-1229-seroussi-eleven-quartics.tex) · [9,422 orders and updated sparse-root multiplier](degree-1229-seroussi-eleven-circle-logs.tex) · [Folded equation and primitive residual count](degree-1229-seroussi-eleven-siblings.tex) · [Trace-line reductions](degree-1229-seroussi-eleven-trace-lines.tex) · [Quartic reduced to cubics](degree-1229-seroussi-a4-quartic.tex)

Each of the 131 septics in that reduction has at least 513 coprime degree-five pencils. All 37,669 subsequent quintics admit a reduction to degree four, and 37 admit a degree-three pencil. The tangent test also proves that more than 99.41% of all irreducible quintics over the 1,024-element coefficient field have such a reduction in this model. [Quintic test and explicit exceptions](degree-1229-quintic-pencil-geometry.tex) · [Septic smoothness verifier](scripts/check_1229_seroussi_septic_curves.py)

In the equation for Seroussi’s root with taps $(2,6,15)$, all 13 factors of the shift-540 residual can now be replaced by factors of degree at most 59 over the same coefficient field, down from 181. After substitution the numerical multiplier in the whole-root equation is primitive. A separate pair of sparse roots has the same index and shares a verified reduction to factors of relative degree eight. [Degree-59 relation](degree-1229-seroussi-power-fractions.tex) · [Seventh-power pair](degree-1229-seventh-pair-descent.tex) · [Reductions of the degree-15 and degree-51 places](degree-1229-seroussi-odd-cubic-constants.tex)

The original Seroussi and Product roots also have equations with just one uncalibrated prime norm. In the Seroussi family, at least 106 of the 119 prime norms are primitive. In the Product family at least 81 of 94 are primitive. Each root’s own index remains undetermined. In a separate degree-15 branch, direct field powers certify another 769 individual quartic norms as primitive. [Single-prime families and verification](degree-1229-native-sparse-targets.tex) · [Degree-15 branch](degree-1229-seroussi-degree-fifteen-quartics.tex)

No odd degree above nine has a primitive binary polynomial of weight at most five obtained by a three-point substitution of relative degree greater than one from an irreducible seed of degree greater than one. Degree nine is attained by $X^9+X^7+X^5+X+1$, whose root has order 511. Above degree twelve, such a construction requires either a seed of degree two or four, or an output degree of the form $2^t+2$ or $2^t+4$. [Proof and classification](three-point-primitive-binomial-reduction.tex) · [Exact arithmetic checks](scripts/check_three_point_primitive_shapes.py)

Accounting for all factors through degree 20 excludes this construction on a set of degrees of density 85.6933%. Two surviving charts give verified primitive pentanomials in degrees 2,098 and 4,388. An infinite family also gives primitive irreducible factors of degree $60u$ for every sufficiently large $u$. [Exact degree sieve](three-point-local-degree-sieve.tex) · [Families, orders and examples](three-point-projective-seed-orders.tex)

For substitutions $X^b(1+X)^a$, fix an irreducible binary seed of degree $k\ge2$ and take $a\ne0$, $b>0$ with at least one odd exponent. Only four families give unbounded degrees at weight at most five. They use $Y^2+Y+1$ (either sign of $a$), $Y^4+Y+1$ ($a>0$) or its reciprocal ($a<0$), with $|a|$ a power of two. Every exception has degree at most $2k^4+k^2$, and a polynomial-time search lists them for each seed. In degree 1,229, every three- or five-term candidate this construction can produce from a smaller irreducible seed reduces to one of 64 polynomials up to reciprocation. All 64 are reducible. [Finiteness proof](three-point-sparse-pullback-finiteness.tex) · [Uniform bound and degree-1,229 exclusion](three-point-sparse-pullback-bound.tex) · [Single-seed verifier](scripts/check_three_point_sparse_bound.py)

Across all 74,248,039 irreducible seeds of degrees 12 through 30, exactly 51 substitutions of relative degree greater than one give weight at most five. Twenty-seven give irreducible polynomials. The only primitive one is the known elliptic pentanomial $X^{66}+X^{65}+X^{63}+X^2+1$. [Census and order checks](three-point-sparse-bounded-seed-census.tex)

One primitive constant gives primitive trinomials over the same binary extension in a growing set of Fermat degrees. For an unbounded number of binary degrees $n$ in a single family, the construction gives a weight bound of $(\log n)^{3/2+o(1)}$. In the explicit degree-eight example, the binary compositions have weights 11, 13 and 13 in degrees 24, 40 and 136. [Hypotheses and proof](compatible-fermat-primitive-compositions.tex) · [Finite verification](scripts/check_compatible_fermat_compositions.py)

Whenever 24 divides the degree, both factors over $\mathbb F_4$ of a primitive binary polynomial with at most five terms have at least six terms. The bound is attained in degree 24. For odd $a>1$ and even $0<b<4a$ coprime to $a$, the polynomial $1+X^a+X^{8a}+X^b+X^{2b}$ can be irreducible only at $b=2$ or $4a-2$. Both choices give primitive polynomials at $a=7$. The proof also covers an explicit set of degrees of density $2317/30690$, and a finite replay covers every multiple of 16 from 32 through 12,000. [Quaternary factor theorem](quaternary-factor-obstructions.tex) · [Two-tap theorem and exact factor parity](quaternary-even-lower-run.tex) · [Independent verifier](scripts/check_quaternary_factor_obstructions.py)

For a primitive composition of an even-degree binary trinomial with a binomial, only two outer trinomials and four explicit exceptions can give weight at most five. A criterion using the order modulo coefficient-field scalars can certify primitivity from irreducibility. At degree 254 exactly two taps, 17 and 110, give primitive pentanomials in the quadratic family. [Classification and order criterion](even-trinomial-binomial-lifts.tex) · [Finite checks](scripts/check_even_trinomial_binomial_lifts.py) Each primitive quadratic lift with odd inner degree greater than two yields four distinct primitive pentanomials and two of index three by scalar multiplication and reflection. [Scalar orbits and exact orders](trinomial-norm-scalar-orbits.tex)

For Seroussi’s actual root $r$, at least 36,840 of the 36,871 indexed values of $A$ give a primitive additive triple $A+rA=(1+r)A$. The construction comes from twenty factors in the root’s own norm equation. An exhaustive search found that no ratio of two subproducts of those twenty factors equals the residual in that equation after projection to the cofactor. Among powers of all sparse roots with odd exponents through 2,047, the 804,387,495,468 distinct elements stay distinct at the unresolved cofactor. The only coincidences between different input rows come from the known seventh-power pair. [Additive triples and original-field identity](degree-1229-seroussi-additive-fibres.tex) · [Signed subproduct search](degree-1229-seroussi-signed-subproducts.tex) · [Sparse power census](degree-1229-sparse-power-self.tex)

In degree 2,308 an eleven-term twisted cyclotomic polynomial and eight further powers of its root give eighteen distinct primitive polynomials including reciprocals. Assuming the estimates from [OpenAI’s primitive-root preprint](https://github.com/openai/math/tree/main/preprints/Primitive-roots-for-every-admissible-integer-base-October-4-2026), infinitely many degrees admit growing families of sparse irreducibles with a common root order at least $\exp((\pi/\sqrt{2}-o(1))\sqrt{n})$. Primitivity in this infinite family remains open. [Proof](results.pdf#page=465) · [Verifier](scripts/check_twisted_power_weights.py)

For all sufficiently large $n$, at least $2^{0.543642n}$ primitive binary polynomials have at most $0.219244364n$ terms. The proof controls the number of differences from any template in a block of coefficients to within $O(n^{1/3})$ of its target. The logarithm of the number of qualifying polynomials has the same error scale. [Proof](results.pdf#page=1060) · [Exact constants and finite checks](scripts/check_weight_localization.py)

For squarefree pentanomials of degree $n$ with exponent gcd one, the possible factor degrees above $n/3$ with root order at most $n$ have an exact classification for $n\ge260$. At $n=1229$ the maximum under that order restriction is 516. Using the analytic estimates in [OpenAI’s primitive-root preprint](https://github.com/openai/math/tree/main/preprints/Primitive-roots-for-every-admissible-integer-base-October-4-2026), the lower limit of the maximum divided by $n$ is exactly $3/7$. [Classification and proof](large-factor-every-degree.tex) · [Finite checks](scripts/check_short_order_extremum.py)

For a positive proportion of degrees, a squarefree pentanomial has one factor of degree above $n^\gamma$ and order above $n^{3/2}$ for every fixed $0<\gamma<1/6$, assuming [Bhargava’s positive-density preprint](https://hexagonmath.org/2610.00228v1). This construction uses a common prime divisor of the exponents. The examples in degrees 1,510,441 and 1,507,983 hold independently of the preprint. [Proof](simultaneous-factors-almost-every-degree.tex) · [Verifier](scripts/check_sparse_prescribed_factors.py)

A full-degree binary root of order $T$ is primitive if all translates $1+r^i$ in a specified initial range belong to its multiplicative subgroup or are zero. A range of order $T^{1/4}$ suffices in every degree. In every sufficiently large prime degree $n$, checking the odd indices through $2^{\lfloor(n+1)/6\rfloor}-1$ suffices. [Proof](results.pdf#page=911) · [Signed masks for small primes](scripts/check_sixth_root_closure.py) For a degree-1,229 candidate passing the four known prime tests, the range reduces to the $2^{202}$ odd indices through $2^{203}-1$. A missed prime gives more than $10^{14}$ equal products of conjugates with at most 203 factors per side. [Fourth-moment verifier](scripts/check_1229_balanced_closure.py) · [Manuscript](results.pdf#page=909). Membership allows any representing power of $r$. [Proof and exact finite bound](short-additive-closure-criterion.tex) · [Independent arithmetic checks](scripts/check_short_translate_criterion.py)

For every degree-1,229 pentanomial root $r$, all 8,590,131,201 products $r^i(1+r)^j$ with $i,j\ge0$ and $i+j\le131072$ are distinct. In particular a trinomial equation $t^u+t^v=1$ with both exponents at most 131,072 cannot give $r$ as either term. No such pentanomial divides a trinomial of degree at most 16,384. At the cofactor, none of the 2,975,956,896 tested mixed powers of $r$ and $1+r$ matched any of the 874,667 solved norms up to Frobenius. [Proof and full-field census](degree-1229-sparse-unit-relations.tex) · [Powers of all six projective images at the cofactor](degree-1229-projective-power-self.tex)

A direct search compared powers of every degree-1,229 pentanomial root against powers of all 874,667 solved norms at the unresolved cofactor. It found no match for any of 53,192 reduced exponent ratios, allowing both signs and all Frobenius conjugates. A match would have certified full cofactor order for the sparse root. [Tested range and proof](degree-1229-norm-power-transfers.tex) · [Reproduce the search](scripts/check_1229_norm_power_transfers.py)

Eight elliptic curves were also tested against the 943-bit cofactor. For every prime divisor, at least one of the three twists tried per curve has a subgroup of order 20. All 24 runs completed without finding a factor. The same construction recovered the known 74-bit prime in a control run. [Factoring experiment](degree-1229-quadratic-torsion-ecm.tex) · [Verifier](scripts/check_1229_quadratic_torsion_ecm.py)

A separate calculation distinguishes 8,599,526,846 signed binary exponents modulo every prime divisor of the cofactor and both larger known primes. For each sparse root passing the two small-prime tests, these exponents specify 8,599,526,846 multiples of the root, of which at least 8,599,526,831 are primitive. [Proof and reproducible factor searches](degree-1229-primewise-binomials.tex)

Across all six projective images of every irreducible degree-1,229 pentanomial root, there are 2,356,605,042 distinct values. Their projections are distinct at the composite cofactor and at each of the two larger known primes. In 319,545 of the 319,583 reciprocal pairs, all six images pass all four known prime tests. Every unmodified pentanomial root belongs to a set of 36,871 such roots in which every pairwise quotient passes all four tests. This is the largest possible size. The published table gives the two small-prime logarithms of each representative root and its translate by one. [Proof and counts](degree-1229-sparse-projective-logs.tex) · [Logarithm table](data/degree-1229-sparse-projective-digits.bin.gz) · [Verifier and CSV export](scripts/check_1229_sparse_projective_logs.py) · [Which whole projective orbits fit together](degree-1229-projective-quotient-packings.tex)

Two pentanomial roots linked by a seventh power yield 6,029,474 distinct products of conjugates and inverses, each having the same order as the first root. After multiplication by the primitive anchor, at least 6,029,163 of the products are primitive. [Proof](degree-1229-linked-sparse-generation.tex) · [Replay](scripts/check_1229_linked_sparse_generation.py)

The 943-bit cofactor calculation is complete for all 524,800 linear norms in model $(6,246)$. Original-field powers verify every logarithm. Exactly **524,779 norms are primitive**, thirteen have index 36,871 and eight have index 46,703. The 24,198,260-byte archive reconstructs the entire table on a CPU. [Download the logarithms](data/degree-1229-height-two-cofactor.h2log) · [Verification and exact-order counts](data/degree-1229-height-two-cofactor.json) · [CPU replay and CSV export](scripts/height_two_cofactor/README.md)

The cofactor logs also settle the orders of 715,828,224 reducible cubic norms and 1,072,693,248 quadratic-over-linear fractions. Exactly 715,793,424 and 1,072,641,025, respectively, are primitive. Among 349,867 irreducible cubic norms, 349,849 are primitive. None of these families matches a projected pentanomial root. [Exact orders and proof](degree-1229-height-two-complete-cofactor.tex) · [Cubic census](data/degree-1229-height-two-cubic-census.json)

For the combined 874,667 linear and irreducible cubic norms, 382,502,175,695 quotients and 382,502,182,877 products of distinct entries are primitive, counted by input pair. In each family, two conjugates of a single primitive norm suffice as multipliers. For every root of an irreducible degree-1,229 pentanomial, at least one of the two products is primitive. The original sparse roots still have unresolved order. [Full-order proof and covering counts](degree-1229-height-two-complete-cofactor.tex) · [Replay](scripts/check_1229_height_two_pair_orders.py)

For the Seroussi pentanomial with taps $(2,6,15)$, the numerator and denominator norms now have verified discrete logarithms modulo the product of the three smallest known primes. A separate system expresses the 241 leaves of its literal cubic using 262,144 unknowns and 853,641 verified circle relations. The first square system has exact rank 261,915 modulo 36,871. Replacing its 229 empty rows preserves all other equations and both right-hand sides. The repaired system has full rank 262,144 modulo 36,871. It recovers the cubic logarithm 19,876, and all 241 component logarithms agree with direct field powers. The repaired system also has full rank modulo the 943-bit cofactor. Its verified cofactor logarithms prove that the cubic and each prescribed quartic are primitive. The combined degree-44, 430 and 743 contribution now has a representation using only places of degree at most 85. [Three-place reduction](degree-1229-seroussi-large-places.tex) In the degree-44 branch, an explicit equation reduces a degree-11 factor to places of degree at most 10. The calibrated part of that equation has full order. [Degree-11 descent](degree-1229-seroussi-odd-terminal.tex) The numerator and denominator each also have single-prime norm representatives. At least nine of the 35 explicit residual prime norms are primitive. [One-prime representatives](degree-1229-seroussi-dyadic-one-place.tex) · [Three-prime certificate](degree-1229-seroussi-dyadic-primary.tex) · [Cubic equations and rank proof](degree-1229-seroussi-cubic-fibre-system.tex) · [CPU replay with `--published`](scripts/check_1229_seroussi_cubic_fibre_rank.py)

A change of coordinates gives explicit logarithm formulas for 691 further cubic norms and 350,088 distinct sextic norms. The cubic factors occur in 36 powers of the Seroussi pentanomial root and 33 powers of the Product pentanomial root. [Descent and original-field checks](degree-1229-height-two-trace-line-descent.tex) Five actual Frobenius conjugates of pentanomial roots contain four of the newly certified primitive cubic factors.

At each of the two larger known primes, all 785,535,014 pentanomial roots have distinct projections. None lies in a signed Frobenius orbit of any of the 874,667 linear and cubic norms tested. [Exact orbit and quotient counts](degree-1229-sparse-norm-prime-orbits.tex)

For the root with taps $(2,6,15)$, at least 423 of 436 explicitly specified norms are primitive. The first norm is the tenth power of the root, whose order remains open. Another model admits infinitely many irreducible pullbacks, and in every seed degree from eleven onward some sequence has primitive norms at every level. Two multiplicative translates of the set of primitive elements suffice to cover all 785,535,014 roots of the irreducible pentanomials in degree 1,229. [Pullback constructions and proofs](degree-1229-height-two-pullback-towers.tex) · [Exact two-translate cover](degree-1229-sparse-primitive-cover.tex)

For the all-degree question, if the binary expansion of a degree contains four consecutive ones, every primitive binary trinomial or pentanomial in that degree has trivial geometric projective stabilizer. The degrees covered by this condition have density one. [Proof and exhaustive small-degree checks](geometric-digit-sparse-stabilizers.tex)

For the degree-1,229 pentanomial with taps $(2,6,15)$, a power of its root is the quotient of just two prime norms in the model with a certified logarithm matrix. The two logarithms, one for degree 512 and one for degree 128 over the field of $2^{20}$ elements, determine whether the root is primitive. Two rounds of reduction are verified on each side. An alternative first step uses 263 factors per side, of which one retains the original degree. A second equation uses the known quartic logarithm and a complementary norm. In the binary generator coordinate that complement reduces to 2,058 signed factors, each of degree 320 over the binary field. [Two-prime equation and replay](degree-1229-height-two-dyadic-root.tex) · [263-factor reduction](degree-1229-height-two-q256.tex) · [Complementary norm and replay](degree-1229-height-two-seroussi-complement.tex)

The degree-1,229 height-two matrix has **full rank 524,800** modulo the 943-bit composite cofactor. This proves that the anchor norm generates the multiplicative group of order $2^{1229}-1$. The norm of a quartic factor in Seroussi’s pentanomial equation has the same full order. Its cofactor exponent is coprime to the cofactor, and direct powering verifies the other four prime components. The sparse root with taps $(2,6,15)$ and the norm of its complementary degree-1,224 factor therefore generate the group together. The individual order of the sparse root remains open. [Full-rank proof](degree-1229-cofactor-krylov-prefix.tex) · [Generator and quartic order](degree-1229-height-two-anchor-order.tex) · [Replay instructions](scripts/height_two_cofactor/README.md)

The complementary polynomial in Seroussi’s root equation factors over the 1,024-element field in degrees 1, 1, 2, 3, 44, 430 and 743. We reduced its degree-44 factor to 1,052,676 terms of degree eleven and its degree-430 factor to 1,026 distinct factors of degree 215. A separate search ruled out a cofactor expression for either the sparse root or its complement as a signed product of two independently conjugated linear norms. [Factor reductions and replay](degree-1229-height-two-complement-halves.tex)

The quartic norm belongs to an explicit set of 36,871 field elements in which every quotient of two distinct members has full order. This is the maximum possible size. A separate scan computed all 9,832 minimal polynomials from four signed products involving the quartic, the anchor, the sparse root and its complementary norm. The smallest has 543 terms and is primitive. [Quotient set](degree-1229-height-two-anchor-order.tex) · [Minimum weights and replay](degree-1229-height-two-signed-weights.tex)

Two degree-1,229 sparse-root equations now contain eight factors whose individual logarithms and full multiplicative orders have been verified. Two are factors for the root with taps $(27,50,77)$ and six are for the root with taps $(2,6,15)$. A second substitution on the first root verifies 86 more primitive factors and leaves 265,638 unresolved quadratics on its denominator side. Both root orders remain open. An independent comparison against every irreducible pentanomial rules out a projected logarithm of at most four signed binary digits for each root and its third, fifth and seventh powers. [Factor equations and replay](degree-1229-q512-prescribed-quartics.tex) · [Four-digit search and rational maps](degree-1229-power-chart-maps.tex)

The root of $X^{4098}+X^{4096}+X^3+X+1$ has order greater than $2^{2790}$. Each prime in the unresolved 411-digit cofactor exceeds 50,822,240,639,385,601, leaving at most 24 prime factors counted with multiplicity. Primitivity remains open. For the elliptic family, pairing maps related by Frobenius gives lower bounds on all four components of the root order separately. [Divisor proof](results.pdf#page=1069) · [Divisor replay](scripts/check_4098_divisor_floor.py) · [Four projections](elliptic-four-projections.tex) · [Projection checks](scripts/check_elliptic_four_projections.py)

**Fewer quartic terms in degree 1,229.** With cubic logarithms available, cubic pencils and quartic pullbacks reduce 10,496,326 quartic occurrences across the two signed Seroussi equations to 2,538,974 distinct quartic logarithms. Adding 30,668 verified relations from scalar circles and pencils of degrees four and six lowers the minimum to **2,525,436**. These minima hold under the respective identities modulo every nontrivial divisor of the unresolved cofactor. The cubic and quartic values needed for the order test remain unknown. [Proof](results.pdf#page=1104) · [Additional reductions](results.pdf#page=1106) · [Certificates](data/degree-1229-quartic-stops.txt.gz) · [Verifier](scripts/check_1229_quartic_stops.py)

**Primitive factors in degree 1,229.** In the degree-15 Seroussi equation, more than 99.99% of the $2^{682}$ choices of numerical substitutions give two primitive factors of a power of the sparse root. The root’s order remains open. Four additional cubic logarithms and ten pair reductions bring the signed support to 1,836,111 places. [Proof](results.pdf#page=1115) · [Verifier](scripts/check_1229_fifteen_density.py)

**Conditional recovery in degree 1,229.** Omit the 13,586,658 cubic logarithms in the two Seroussi lists and any 2,009 additional entries. At most 18,556,726 selected values among the remaining entries determine the full cubic table. With all outside entries supplied, even 1,004 errors still permit unique recovery. Single-variable substitutions suffice for 971 erasures, and majority votes correct 346 errors. These results hold modulo every nontrivial divisor of the unresolved cofactor. The outside table is still unknown. [Proof](results.pdf#page=1111) · [Verifier](scripts/check_1229_cubic_distance.py) · [Plane counts](data/degree-1229-cubic-distance.txt.gz)

**Full rational rank in degree 1,229.** Explicit equations have full rational rank on all 357,913,600 cubic and 274,877,644,800 quartic norm logarithms. The cubic equations have rank at least 339,341,592 modulo every prime dividing the unresolved cofactor $C$. At most $C^{1{,}340{,}655}$ cubic tables satisfy them. Including every quartic label in the two signed Seroussi lists gives at most $C^{3{,}866{,}169}$ assignments. Uniqueness modulo $C$ and the sparse root’s order remain open. [Proof](results.pdf#page=1108) · [Verifier](scripts/check_1229_cubic_dominance.py) · [Earlier incidence counts](scripts/check_1229_cubic_secants.py) · [Conditional recovery](scripts/check_1229_cubic_recovery.py)

**Degree 1229 cubic logarithms.** A two-cycle of the rational map in model $(6,246)$ partitions 357,563,733 cubic norms into 1,022 separate linear systems. The total rank is at least 225,097,698 modulo every prime dividing the unresolved cofactor. Each of the 1,048,393 cubics in Seroussi’s folded degree-15 branch has at least 109 equations that isolate it from the others in that branch. Recovery still needs outside cubic logarithms. [Proof](results.pdf#page=1099) · [Verifier](scripts/check_1229_cubic_planes.py)

**Short intervals under ERH.** Assuming the conclusion of [OpenAI’s December 11 preprint](https://github.com/openai/math/tree/main/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026), every sufficiently large degree $n$ has $\gg n^{0.94}/(\log n\log\log n)$ normalized squarefree pentanomials with a factor of degree $3n/7-O(n^{0.94})$. The same argument improves the count of primes giving the twisted cyclotomic families in Section 332.2 to $\gg X/(\log X\log\log X)$ in $(X,2X)$. Neither result establishes whole-polynomial primitivity. [Proof](results.pdf#page=1097) · [Finite checks independent of ERH](scripts/check_short_interval_artin.py)

**Two extensions of the root-order bound below.** For odd $c$, the same superquadratic bound holds whenever $b>c$ or both $a,b$ are even. For even $c$, it holds when one of $a,b,b-a$ has the same odd part as $c$, covering every equal even width. [Half-window proof](results.pdf#page=1094) · [Even-width proof](results.pdf#page=1096) · [Window checks](scripts/check_two_row_windows.py) · [Shift checks](scripts/check_two_row_even.py)

**A proof for unbounded widths.** For the normalized irreducibles $1+X^{ad}+X^{bd}+X^m(1+X^{cd})$ with fixed $0<a<b$, $0<c<b$ and $\gcd(a,b,c)=1$, the root order is at least $n^{2+\delta}$ for some $\delta>0$ in all sufficiently large degrees whenever $c$ is odd and at least one of $a,b$ is odd. The proof uses binary updates on a circle and requires no primitivity assumption on the trinomial. [Proof](results.pdf#page=1092) · [Verifier](scripts/check_two_row_circle.py)

**Superquadratic root orders for 2,791 pentanomial patterns.** For fixed $0<a<b$ and $c>0$, consider normalized irreducibles $1+X^{ad}+X^{bd}+X^m(1+X^{cd})$ of degree $n$. The root order exceeds $n^{2+\delta}$ for some $\delta>0$ in all sufficiently large degrees whenever $c$ is a power of two. Among 2,873 admissible triples of widths through 20, the same argument using coefficient cancellations covers all except the 82 with $b=c$ odd. [Proof](results.pdf#page=1089) · [Verifier](scripts/check_two_row_sections.py)

**In every degree from 19 through 2,000, every irreducible binary trinomial or pentanomial with exponent gcd one has root order greater than $n^2$.** There are 19 exceptions up to reciprocity in smaller degrees. A simultaneous trace test leaves just 70 orders to factor. [Proof and table](results.pdf#page=1087) · [Verifier](scripts/check_quadratic_trace_sieve.py) · [Saved orders](data/quadratic-trace-orders.txt)

**Every normalized irreducible pentanomial of degree $n$ has root order at least $n^{\log 5/\log(5/2)-o(1)}$, with exponent about 1.75647.** For normalized irreducible trinomials the exponent reaches $1+\log 3/\log(3/2)$, about 3.70951. Normalized means the exponents have gcd one. Even without normalization, at most $O(n^{1.791})$ irreducible pentanomials in degree $n$ have order at most $n^2$. [Proof](results.pdf#page=1083) · [Verifier](scripts/check_sparse_trace_power_gaps.py)

**The five-thirds exponent now holds in every degree.** An irreducible binary pentanomial of degree $n$ with exponent gcd one has root order $R\ge n^{5/3-o(1)}$. The proof also bounds the minimum distance of the associated binary cyclic code for any fixed polynomial weight. When $R$ is polynomially bounded in $n$, every nonzero trace word has at least $R n^{-o(1)}$ ones. [Proof](results.pdf#page=1079) · [Finite checks](scripts/check_sparse_trace_all_degrees.py)

**In prime degree $n$, every irreducible binary pentanomial has root order at least $n^{5/3-o(1)}$.** The same bound holds with exponent gcd one whenever the order has a prime divisor $\ell$ with $\operatorname{ord}_\ell(2)=n$. Independently, an exhaustive calculation proves the strict bound $R>n^{5/3}$ for every irreducible trinomial and pentanomial in all odd prime degrees through one million. [Proof](results.pdf#page=1075) · [Verifier](scripts/check_sparse_trace_mixing.py)

**Every irreducible binary pentanomial with exponent gcd one has root order at least $n^{7/5-o(1)}$.** This improves the previous exponent $4/3$ by using trace values on cosets of the powers of two. Through degree 19,306 the only such polynomials with order at most $n^{7/5}$ are $X^4+X^3+X^2+X+1$ and $X^8+X^5+X^4+X^3+1$. [Proof](results.pdf#page=1072) · [Order census](scripts/check_sparse_trace_spacing.py)

For every $W\ge1$, at most $O(n^3/W^2)$ binary pentanomials of degree $n$ with constant one have **any** irreducible factor of degree $d$ whose roots have order at most $d^{3/2}/W$. The bound holds simultaneously across factor degrees. It leaves open whether a large factor exists in a typical pentanomial. [Proof](results.pdf#page=1070) · [Verifier](scripts/check_sparse_factor_tail.py)

**The degree-262,146 elliptic pentanomial is imprimitive.** A 32,769-byte certificate gives a seventh root of its root. All seven irreducible factors of $F(Y^7)$ have at least 130,553 terms. Among primitive binary polynomials with at most five terms whose translate has exponent gcd greater than one, the only open case through degree $2^{30}+1$ is now degree 4,098. [Proof](results.pdf#page=1065) · [Seventh root](data/degree-262146-elliptic-seventh.bin) · [Verifier](scripts/check_elliptic_seventh.py)

For the irreducible elliptic pentanomials of degree $n=4^k+2$ for which $n+1$ is prime and 2 generates its multiplicative group, separate counts for the subfield norm and the norm-one projection improve the lower bound on the root order. Counting points by their exact annihilators raises the binary logarithm bound to more than 2,104 in degree 262,146 and more than 17,308,362,326,843 in degree $2^{84}+2$. Along this family the lower bound is $(4.1357-o(1))\sqrt n$. [Proof](results.pdf#page=1062) · [Verifier](scripts/check_elliptic_torsion_layers.py) A separate theorem rules out every nonidentity projective symmetry of the roots of an irreducible binary polynomial in prime-power degree $p^e$ with $p\ge5$, including degree 1,229. [Order bounds](elliptic-subfield-orders.tex) · [Projective stabilizers](geometric-affine-sparse-stabilizers.tex)

**Degrees 64,381, 84,211 and 105,269 have minimum primitive weight five.** Primitive pentanomials have interior exponents $(26,54,58)$, $(17,44,52)$ and $(20,48,62)$, respectively. In degree 84,211 the witness also yields 1,347,377 field elements for which every quotient of two distinct elements is primitive. That is the largest possible set in that field. The same proof completes a known set in degree 1,229 to its maximum of 36,871 elements by adjoining the conjugates of $w^{21}$ and their inverses, where $w$ is the certified norm generator. [Proofs, witnesses and certificate links](sparse-prime-quotient-sets.tex) · [Replay](scripts/check_sparse_prime_quotient_sets.py)

A separate factor search proves that for every cofactor prime $p<2^{73}$, the part of $p+1$ supported on primes above $2^{22}$ of binary order above 1,229 exceeds 173,187,394,380. [Factor exclusion](degree-1229-universal-pplus.tex)

For six degree-1,229 roots, a search through powers up to 306,915,609,028,624,514,345 compared 94 newly determined factor norms with an earlier catalogue of 245,974. Direct field tests ruled out all 13,752 candidate identities from the three-prime projection. Eleven residual products from the two sparse-root equations also lie outside every signed product of two conjugate norms from the combined catalogue. A separate pair of elliptic-curve searches recovered the known factors 36,871 and 10,543,179,280,661,916,121,033 directly from the full Mersenne number. Both searches gave gcd one on the remaining cofactor. [Sparse-root interval tests](degree-1229-prescribed-norm-intervals.tex) · [Elliptic-curve searches](degree-1229-cm-factor-search.tex)

A sieve in 63 number fields found 470 fully smooth relations for the degree-1,229 cofactor. Pooling all 1,575 smooth and partial relations gives 931 independent square dependencies across the compatible fields generated by radicals of two. Every resulting square gives a trivial gcd. A separate calculation bounds the order in two cubic tori and recovers the known factors 36,871 and 46,703 on control inputs. The 943-bit cofactor remains unsplit. [Smooth relations and square tests](degree-1229-snfs-prime-ideal-rows.tex) · [Cubic torus bound](degree-1229-cubic-torus.tex)

For the sparse root with interior exponents $(3,9,768)$, all 1,229 Frobenius conjugates now have verified numerator and denominator degree profiles in the height-two model. One exact equation expresses a power of the root as three factor norms times a known field element. Its remaining factors have degrees 74, 541 and 593 over the field of 1,024 elements. [Equation and census](degree-1229-weight99-fractions.tex) · [Replay](scripts/check_1229_weight99_fractions.py)

For the root with taps $(3,9,768)$, one of 24 two-factor equations now has two complete rounds of reduction. The first round gives 528 factors of relative degree 32. A second round on 256-element source lines gives 139,392 factors of relative degree 16. The earlier choice of second-round lines gives 407,880. Both signed products verify against the original root. Choosing the substitutions separately gives 77,791 distinct products, of which at least 77,774 are primitive. The order of the original root remains open. [Two-factor equations](degree-1229-weight99-mixed-places.tex) · [First 528 factors](degree-1229-weight99-q256-halving.tex) · [139,392-factor equation and verifier](degree-1229-weight99-q256-second.tex) · [407,880-factor equation](degree-1229-weight99-mixed-places-descent.tex) · [Primitive product count](degree-1229-weight99-selective-products.tex)

In the height-two model, every nonzero target is a quotient of two primitive norms of irreducible polynomials of degree 63 over the field of $2^{20}$ elements. Every target also occurs as a single prime norm of each degree from 124 onward. These existence bounds apply to the sparse roots, whose individual orders remain open. [Proof and bounds](degree-1229-height-two-prime-norms.tex)

**Degrees 136,883, 173,867 and 221,509 have minimum primitive weight five.** The respective primitive pentanomials have taps $(197,267,464)$, $(73,76,77)$ and $(13,21,74)$. For an irreducible Ore lift of degree $n=2^s-1$ from a primitive seed of degree $s$, the logarithm of the root order modulo every proper multiplicative subfield grows at least as fast as a constant times $n^{1/3}$. [Degrees 136,883 and 221,509](prime-cofactor-five-term-orders.tex) · [Degree 173,867 and its verifier](degree-173867.tex) · [General order bound and three sparse examples](ore-relative-sparse-orders.tex)

A bounded special number field sieve on the 943-bit cofactor produced 235 distinct relations across three polynomial degrees. Each relation has a unique odd large-prime valuation in its own polynomial family. The cofactor remains composite and unsplit. [Verified relations and sieve parameters](degree-1229-cofactor-snfs.tex) · [Verifier and CADO-NFS export](scripts/check_1229_cofactor_snfs.py)

For the degree-1,229 pentanomial $X^{1229}+X^{77}+X^{50}+X^{27}+1$, nine verified equations express a power of the root, or that power times the certified generator, as the product of two degree-480 irreducibles divided by a degree-320 irreducible. Fourteen verified quotients have the form $g r^{2^j}$ for the certified generator $g$. At least one of those fourteen has full order, by a bound on how many distinct primes can divide the remaining cofactor. Three verified rounds reduce the entire original root to factors of degree at most three over the field with $2^{20}$ elements. One three-round equation now separates 46 factors with verified numerical logarithms, including 44 distinct cubics, a sextic and one factor of degree 40 over the binary field. Their collected product is primitive. The order of the remaining product is unresolved. [The 46 factors and their exponents](degree-1229-product-prescribed-cubic.tex) · [Equations and field checks](degree-1229-product-cubic-frontier.tex) · [Eight individual cubic and quartic reductions](degree-1229-height-two-sparse-pencils.tex)

In a second degree-1,229 field model, pairs of translated circles give 65,520 independent equations over the full group order. Together with the earlier equations, these reduce a set of 524,800 generators to 196,624. A separate computation recovers all 524,800 logarithms modulo 36,871. A change of generator now gives logarithms of six cubic and quartic norms associated with the Gauss period and two sparse roots, modulo the same 104-bit divisor used for the sparse-root logarithms. [Change of generator and six logarithms](degree-1229-height-two-gauss-bridge.tex) · [Equations and rank certificates](degree-1229-height-two-translated-circles.tex)

The genus-zero classification for $Y^2+(1+T^d)Y+T^s+T^t$ covers every integer exponent in this five-term family. In odd degrees it gives $\Theta(n\log n)$ distinct pentanomial supports up to reciprocation, of which $\Theta(\varphi(n)\log n)$ have exponent gcd one. The same order of growth holds for squarefree supports with exponent gcd one, an odd number of factors and no factors through any fixed degree. One member is primitive in degree 4,021. [Parity proof and witness](quadratic-pentanomial-parity.tex) In degree 1,229 its monomial substitutions give 12,970 reciprocal support pairs, including **33 irreducible pairs**. Every one of the 33 passes the four known prime-index tests. The classification gives explicit rational parameters for all of them. Testing 35,651,550 rational functions through height ten in those parameters recovers only members of the original reciprocal pairs. [Proof and census](quadratic-pentanomial-curve-classification.tex) · [Field replay](scripts/check_quadratic_pentanomial_curves.py)

For mixed-parity quadratic curves in degree 1,229, genus one gives 13 irreducible reciprocal pairs and genus two gives 24. All 37 roots pass the four known prime-index tests. Five of the thirteen genus-one points generate their full elliptic groups. The corresponding sparse roots still have unresolved multiplicative order. [Elliptic point orders and Weil pairings](degree-1229-quadratic-elliptic-orders.tex) Across all 319,583 irreducible reciprocal pairs, the median of the smallest possible mixed genus is 204. All 12,690 pairs with minimum genus at most 50 pass the four prime-index tests. Two sparse roots in the earlier genus-zero census now have explicit rational power identities of heights 15 and 19 in their parameters. [Positive-genus classification](quadratic-pentanomial-positive-genus.tex) · [Minimum-genus lookup](scripts/check_1229_minimum_mixed_genus.py) · [Rational power identities](degree-1229-quadratic-parameter-relations.tex)

Allowing both exponent parities gives a complete genus-one classification with 30 irreducible degree-1,229 reciprocal pairs. Across all 319,583 irreducible pairs the median least genus drops to 162, with maximum 612. All 20,749 pairs with least genus at most 50 pass the four known prime-index tests. In every degree $n$, the median least genus among all pentanomial supports grows on the order of $n$. [Classification and bounds](quadratic-pentanomial-elliptic-classification.tex) · [Per-support lookup](scripts/check_1229_minimum_quadratic_genus.py)

The curve $y^2+y=x^3$ gives an elliptic point for every one of the 639,166 oriented irreducible degree-1,229 pentanomials. Its abscissa is the sparse root or its translate by one. For 426,102 inputs the point generates the full group of order $2^{1229}+1$. The remaining points have index 3, 2,459 or 7,377. The two largest prime factors of the group order occur in every case. [Proof and counts](degree-1229-elliptic-abscissa-orders.tex) · [Per-support verification](scripts/check_1229_elliptic_abscissa_orders.py)

For 426,275 inputs the isogeny $1-\pi$ gives an infinite tower of irreducible cubic extensions. In 1,955 cases an element at every level has iterated norm equal to the sparse root. For the pentanomial with interior exponents $(3,9,768)$, there is an explicit degree-3,687 polynomial with 99 terms. Put $V=Z^3+Z$ and take $P(Z)=V^{1229}+(V^{256}+V^3+V+1)^3$. The norm of a root of $P$ is the cube of a root of the pentanomial. The degree-1,229 root has order exceeding $2^{364.210}$, and the degree-3,687 root passes all eleven known prime-index tests and has order exceeding $2^{753.193}$. Certifying it as primitive would settle degree 1,229. [Norm towers](degree-1229-elliptic-cubic-fibres.tex) · [99-term polynomial](degree-1229-weighted-cubic-fibres.tex) · [Direct interval and lifted orders](degree-1229-weight99-circle.tex)

For 6,199 reciprocal pairs of degree-1,229 pentanomials, the small-exponent quadratic constructions give a degree-2,458 element that is primitive exactly when its sparse norm is primitive. The pair with taps $(3,9,768)$ admits a 153-term polynomial with this equivalence. [Construction and census](degree-1229-short-quadratic-lifts.tex) · [Verifier](scripts/check_1229_short_quadratic_lifts.py)

For all 1,955 irreducible cubics in the family $Z^3+Z=\beta^3$, six of the seven known relative primes occur in every lifted order, and the seventh occurs in 1,680. Five explicit formulas give a lift with all eleven known prime factors and order exceeding $2^{743}$ for every one of these sparse inputs. Its norm is the inverse of $\beta$. [Exact component counts and formulas](degree-1229-cubic-relative-orders.tex)

More than $2^{622}$ primitive degree-1,229 polynomials with at most 315 terms have a root $\beta$ for which $Z^3+Z+\beta^3$ is also primitive over the degree-1,229 field. In every sufficiently large odd degree $n$, more than $2^{0.5438n}$ polynomials have this property with at most $0.219245n$ terms. [Proof and finite bounds](primitive-cubic-trace-lines.tex) · [Arithmetic verifier](scripts/check_primitive_cubic_lines.py)

For every binary base field except $\mathbb F_4$, each prescribed nonzero $a$ occurs in a primitive cubic $X^3+aX+b$. The binary coefficient bound for simultaneous primitive cubics extends to every sufficiently large degree $n$. For even $n$, multiplying each cubic constant by an element of order equal to the largest power of three dividing $2^n-1$ gives the extension. [Even-degree construction and finite checks](even-primitive-cubic-lines.tex)

For any 169 distinct offsets $c$ in the degree-1,229 field, more than $2^{917}$ choices of $b$ make all 169 cubics $X^3+X+(b+c)^3$ primitive at once. For the 128 offsets in any seven-dimensional binary subspace, one can also prescribe the first 146 interior coefficients of the binary minimal polynomial of $b$. More than $2^{838}$ such polynomials meet every cubic test. [Simultaneous cubic theorem](simultaneous-primitive-cubic-translates.tex) · [Count verifier](scripts/check_simultaneous_primitive_cubics.py)

For each of the 639,166 irreducible pentanomials in degree 1,229, let $r$ be a root. There are more than $2^{680}$ sums $a$ of six powers of $r$ for which all 2,458 elements $a+r^{\pm 2^j}$ are primitive. For the 639,144 pentanomials that pass the four known tests, the count exceeds $2^{707}$. The order of $r$ itself is still open for these survivors. [Proof and bounds](degree-1229-primitive-additive-translates.tex) · [Verifier](scripts/check_1229_primitive_additive_translates.py)

The only irreducible binary polynomials with constant coefficient one and at most five terms that can be written as $M(D_d)$ for a Dickson polynomial with $d>1$ are $X^3+X+1$ and $X^9+X^7+X^5+X+1$. Both are primitive. [Classification](dickson-five-term-classification.tex) · [Verifier](scripts/check_dickson_five_term_classification.py)

Degrees **82,939, 86,371 and 87,691** each have minimum primitive weight five. The new pentanomials have interior exponents $(14,21,26)$, $(29,51,56)$ and $(2,27,43)$, respectively. In each field all six binary projective images of the root lie in one affine space of primitive elements. The spaces have binary dimensions 49, 64 and 48, respectively. The field-order checks use the published ECPP certificates for the three large prime divisors. [Polynomials and proof](primitive-low-tail-projective-orbits.tex) · [Field and certificate verifier](scripts/check_primitive_low_tail_orbits.py)

In degree 1,781, the pentanomial $X^{1781}+X^{889}+X^{669}+X^{446}+1$ has a root $r$ in an 18-dimensional binary affine space of **262,144 primitive elements**. This space contains both $r$ and $r+1$. The field checks also identify 548 distinct lines through $r$ over the 8,192-element subfield on which every point is primitive. [Construction and count](degree-1781-primitive-lines.tex) · [Field verifier](scripts/check_1781_primitive_lines.py)

For every sufficiently large $u$, degree $n=21u(2^{2u}+2^u+1)$ has a primitive binary polynomial with $O((\log n)^{\log_2 3})$ terms whose translate by one is also primitive. The same construction works in every fixed projective rank at least three. In degree 682 it gives the primitive pentanomial $X^{682}+X^{341}+X^2+X+1$ with a primitive translate. [Proof and finite examples](higher-rank-projective-primitive-compositions.tex) · [Order checks](scripts/check_projective_rank_primitive_compositions.py)

For each fixed odd $m$, every sufficiently large degree $n=m2^a$ has a primitive binary polynomial with at most $n^{209/250}$ terms. Its translate by one and both reciprocals satisfy the same bound. In degree 256 the construction gives four primitive polynomials with 31 or 43 terms. [Proof](dyadic-sublinear-primitive-compositions.tex) · [Exact finite-field and counting checks](scripts/check_dyadic_primitive_compositions.py)

The same $n^{0.836}$ bound holds uniformly for all sufficiently large degrees $n=2^a s^2$ with $s$ odd and $2^a\ge16\log_2 n$. Here the odd part may grow with the degree. The proof uses the full symmetric group of the cover $X^d+X^3+X^2$ in every even inner degree $d\ge4$. A finite example in degree 192 has six distinct primitive projective images. [Proof](mixed-even-primitive-compositions.tex) · [Finite-field checks](scripts/check_even_composition_monodromy.py)

For the inner trinomial $X^d+X^3+X^2$ with $d$ even, the only primitive compositions with at most five terms have degrees 8 and 32. The classification allows every binary outer polynomial. An odd-degree inner trinomial gives a primitive example in degree 78. [Classification and exceptions](even-trinomial-five-term-compositions.tex)

**For every fixed exponent $c>3/4$, a positive proportion of degrees admit a primitive binary polynomial with at most $n^c$ terms and a primitive translate by one.** The lower density exceeds 10.10% for $c=0.79$ and 50.57% for $c=0.93$. For $n/\log n$ terms it is at least $1+\log(2/3)$, or 59.45%. In every sufficiently large degree $k$, any $\lfloor k/10\rfloor$ nonleading coefficients can also be prescribed, with constant coefficient one if specified, while all six binary fractional linear images of a root are primitive. [Proof and density estimates](scattered-coefficient-primitive-compositions.tex) · [Finite-field and arithmetic checks](scripts/check_scattered_primitive_compositions.py) · [Splitting curve and degree-1,230 example](positive-density-primitive-compositions.tex)

A primitive binary trinomial or pentanomial of degree $dm$ can have a $t$-term irreducible factor over $\mathbb F_{2^d}$, with $t\le5$, only if $m\le d^{t-2}$, for every $d>1$ except $2$ and $4$. Both exceptions have counterexamples. Over $\mathbb F_{32}$ the sharp maximum binary degree is 15 for factors with at most three terms and 25 for factors with at most four. [Intermediate-field bound](dyadic-sparse-factor-norms.tex) · [Finite classification](scripts/check_f32_sparse_factor_norms.py)

For $d\ge5$, a primitive binary polynomial of degree $d^2$ with at most five terms can have a trinomial factor over $\mathbb F_{2^d}$ only if, up to reciprocation, that factor has middle coefficient one. Its norm then has the form $M(X^d+X^s)$ with $M(T)=T^d+T^s+1$, $d=2^j+1$, and $s$ a power of two. The classification and explicit factor certificates rule out the entire family below binary degree **18,014,398,777,917,441**. Every prime-power $d>4$ is excluded, including $d=1229$. [Coefficient restriction](degree-square-distinct-coefficients.tex) · [Norm argument](degree-square-trinomial-factors.tex) · [Exponent exclusions and cutoff](square-trinomial-composition-obstructions.tex)

For primitive five-term compositions $M(X^a+X^b)$ with coprime $1<a<b$ of opposite parity and odd outer degree greater than one, the binary degree must be at least **18,014,398,643,699,712**. The two possible exponent patterns have degrees $2^j(2^j+1)$ and $(2^j+1)^2$. Explicit low-degree divisors and fixed-field arguments exclude all $j\le26$. [Composition classification](mixed-binomial-primitive-compositions.tex) · [Updated cutoff and divisors](square-trinomial-composition-obstructions.tex)

For every fixed $m\ge5$ and all sufficiently large $u$, degree $n=mu(2^u-1)$ admits a primitive polynomial with $O_m((\log n)^{1+\log_2(2+\sqrt2)})$ terms. One of its roots lies in a binary affine space of $2^{u-1}$ primitive elements. This Dickson construction eventually requires more than five terms. Full-order examples in degrees 300 and 1,890 have 31 and 131 terms. [Proof](toric-dickson-primitive-compositions.tex) · [Finite examples](scripts/check_toric_dickson_compositions.py)

In degree 1,230 the pentanomial $X^{1230}+X^{572}+X^{501}+X^{71}+1$ has a root in a four-dimensional binary affine space whose sixteen elements are all primitive. In degree 1,020 a 27-term polynomial gives a 128-element primitive affine space. [Degree 1,230 verification](scripts/check_positive_density_compositions.py) · [Degree 1,020 verification](scripts/check_primitive_affine_composition.py)

The two degree-1,229 field models now have an explicit change of logarithm base modulo a 104-bit divisor of $2^{1229}-1$. This puts six actual pentanomial roots and all 245,974 quaternary norm entries on the same numerical scale modulo that divisor. Independent powering checked the change of base and all six sparse roots in both models. None of their conjugates matches a signed product of three entries from the norm table modulo this divisor, across 19,842,955,001,324,548 noncancelling combinations. [Change of base and certificate](degree-1229-quaternary-anchor-bridge.tex) · [Three-factor search](degree-1229-quaternary-two-factor-search.tex)

In degree 1,229, direct field powering gives full logarithms for all 29,144 quaternary factor norms of degrees dividing nine and all 104,968 of degrees dividing ten in model 21149. Four linear polynomials occur in both tables. Pullback and circle identities extend the combined table to **245,974 distinct norms, of which 245,963 are primitive**. Multiplying every norm by the same generator power, $a^{234060}$, gives **245,974 primitive elements**. Every multiplicative translate has at least 245,923. Products of two norms, their inverses and off-diagonal quotients give 121,000,544,578 distinct primitive elements. The table supplies full logarithms for 42 quartic and sextic factors occurring in 140 conjugate factorizations of two pentanomial roots. The orders of both roots remain open. [Full logarithms](degree-1229-complete-quartic-norms.tex) · [Sparse-root factors and equations](degree-1229-quaternary-full-fibres.tex) · [Independent proof for the generator](degree-1229-quaternary-generation.tex)

Two further degree-1,229 pentanomials, with interior taps $(5,555,964)$ and $(7,575,1030)$, each have an exact root equation with a primitive multiplier and three factors of unknown order. For each root, halving the largest factor gives an equation with 215 remaining factors. For each root the four associated residuals have primitive pairwise quotients. [Equations and verification](degree-1229-dyadic-numerator.tex)

There are at least **3,457,775,258,496,122,118 distinct primitive elements** in an explicit family of degree-1,229 field norms of rational functions. Their logarithms can be calculated from the two norm tables. None is a root of any of 29 tested pentanomials. For those polynomials all 35,641 conjugates fail a stronger test allowing numerator and denominator degrees up to 26. [Count and construction](degree-1229-quaternary-mobius-norms.tex) · [Degree-26 test](degree-1229-quaternary-norm-quotients.tex)

A search of every irreducible pentanomial in degree 1,229 ruled out representing any of its roots as a signed product of two independently conjugated norms when one of the norms is drawn from 58 specified factors and the other from all 245,974. For 25 pentanomials the same exclusion holds with both factors drawn from the entire table. With a common Frobenius shift, all 60,503,700,625 products and quotients from the full table and the identity were tested against every sparse root, with no matches. Separately, none of 8,609,090 shifted norms matched any nonidentity product or quotient of two conjugates of the same sparse root after cofactor projection. [Search scope and controls](degree-1229-quaternary-two-factor-search.tex) · [Orders of fractional linear norms](degree-1229-quaternary-mobius-norms.tex) · [Sharp bounds for small denominators](degree-1229-bounded-denominators.tex)

Both the product and Seroussi pentanomials now have a whole-root equation with two unresolved norms, of relative degrees 128 and 8 over $\mathbb F_{2^{18}}$. In the original degree-1,229 field, four independently checked expansions for each root replace these by 516 terms of relative degree 64 and 516 of relative degree 4. Of the distinct residual products obtained from all 1,229 conjugates, using both constant extensions, at least 1,100 of 1,113 for the product root and 1,086 of 1,099 for the Seroussi root are primitive. This leaves room for either original root to be exceptional. [Two-factor equations and verification](degree-1229-q512-norm-root-descent.tex) · [Residual counts](degree-1229-complete-quartic-norms.tex) · [Exact sparse-factor logarithms](degree-1229-quaternary-full-fibres.tex)

**All 52,488 binary irreducibles whose degrees divide 20 now have full numerical logarithms at the certified generator $g$ in degree 1,229.** Each equality $g^e=P(g)$ was checked in the original field. Their products and quotients give 4,132,258,499 distinct elements of full order. All 52,488 values $g^3P(g)$ also have full order. [Logarithm table and proof](degree-1229-complete-factor-base-logarithms.tex) · [Direct field verifier](scripts/check_1229_complete_factor_base_logs.py) · [Product and quotient counts](degree-1229-factor-base-pairs.tex)

**Fourteen degree-1,229 pentanomials now have exact root logarithms modulo a 104-bit divisor of the group order.** The two leading candidates have interior exponents $(27,50,77)$ and $(2,6,15)$. Three have exponents $(77,646,861)$, $(166,249,332)$ and $(332,726,1089)$. Independent logarithm searches for the last two agree with their exact seventh-power relation in the full field. The sixth, with exponents $(136,683,819)$, gives exact projected logarithms for all 69 of its two-factor quotients. Signed binary rotations prove that the last four listed candidates have root order greater than $2^{362.7409}$. Two further roots, with exponents $(29,58,400)$ and $(256,461,922)$, have verified logarithms in the same coordinates, as do their rational parameters and the Gauss period. Three more roots have taps $(613,622,1190)$, $(625,958,1104)$ and $(310,620,919)$ in the orientations used for the quadratic curves. The twelfth has taps $(26,51,615)$ and a parameter satisfying $rW(W+1)=1$. The thirteenth has taps $(221,442,504)$ and a power that is the abscissa of a generator of the full elliptic group of order $2^{1229}+1$. The fourteenth has taps $(3,9,768)$ and a partial logarithm of $3680018396181261172421577899697$. A direct interval search proves its order exceeds $2^{364.210}$. Full multiplicative order remains open for all fourteen. [Fourteenth root and circle generator](degree-1229-weight99-circle.tex) · [Thirteenth root and logarithm bridge](degree-1229-elliptic-generator-logarithms.tex) · [Twelfth root and parameter](data/degree-1229-monomial-root-logarithms.json) · [Field verifier](scripts/check_1229_monomial_root_logarithms.py) · [Three new root logarithms](data/degree-1229-quadratic-curve-logarithms.json) · [Field verifier](scripts/check_1229_quadratic_curve_logarithms.py) · [Two sparse roots and the period](degree-1229-period-cubic-logarithms.tex) For the generator and the first two roots, every nonzero relation $x^u=y^v$ in the specified embeddings requires $\max(|u|,|v|)>2^{78}$. [First two logarithms](degree-1229-three-prime-logarithms.tex) · [Three further logarithms](degree-1229-additional-three-prime-logarithms.tex) · [Elliptic root logarithm](degree-1229-elliptic-short-quotients.tex) · [Individual order bounds](degree-1229-necklace-order-bounds.tex) · [Integer relations](degree-1229-rational-logarithms.tex) · [Signed binary exponents](degree-1229-signed-logarithm-relations.tex)

Among the six specified sparse roots and the primitive generator, no nonzero integer relation has every exponent of absolute value at most **2,100,181**. Their products with exponents from 0 to 2,100,181 are already distinct after projection to the four known prime factors. [Proof](degree-1229-seven-integer-relations.tex) · [Exact lattice and search receipts](data/degree-1229-seven-integer-relations.json)

Three degree-1,229 pentanomials, including the two leading candidates and the one with taps $(77,646,861)$, have whole-root equations with three unknown factors. One round of degree halving leaves 1,031 factors for each root, and two rounds leave 1,060,899. Eliminating the first two sparse roots between pairs of equations gives the exact primitive generator powers $g^8$ and $g^{2^{116}}$. [Proof](degree-1229-three-place-quotients.tex) · [Replay](scripts/check_1229_three_place_quotients.py)

**Every irreducible pentanomial of degree 1,229 has root order greater than $2^{341}$.** A direct order test covers the eleven reciprocal pairs that miss a known prime. All nineteen candidates in the family $X^{1229}+X^{483}+X^{263}+X^c+1$ also have root order greater than $2^{356}$. [Proof](degree-1229-exception-order-relations.tex) · [Interval counts](data/degree-1229-exception-order-relations.csv) · [Field verifier](scripts/check_1229_exception_order_relations.py)

The nonidentity products and quotients of conjugates of a root, taken over all 639,166 irreducible pentanomials, give **963,851,457,262 distinct field elements**. The only overlap between different reciprocal pairs comes from the known seventh-power relation. Comparing these elements against 230 million explicitly known powers of a primitive generator found no match, even after projecting both sides onto the subgroup of order equal to the unfactored cofactor. [Orbit classification](degree-1229-conjugate-power-transfers.tex) · [Generator comparison](degree-1229-generator-trace-powers.tex) · [Replay](scripts/check_1229_conjugate_power_transfers.py)

Extending the full logarithm table through isogeny pullbacks, real projective pencils and partial circles gives **178,167 individually logged field elements**. Of these, 178,157 are primitive, six have index 36,871 and four have index 46,703. The pencil equations include 61,127 values beyond the earlier catalogues. [Full logarithms and counts](degree-1229-complete-real-secants.tex) · [Direct field verifier](scripts/check_1229_complete_real_secants.py) · [Partial-circle verifier](scripts/check_1229_partial_circles.py)

Among these values, 214 degree-50 factors occur in explicit equations for 210 factors of Seroussi’s candidate, and all 214 have verified full order. For one degree-300 factor in the candidate’s equation, combining these substitutions gives a signed product with 209 distinct numerical degree-50 factors. Together with the known denominator they give a primitive element. The remaining 5,287,821 degree-50 factors have an unknown combined logarithm. Both complete products were checked by multiplication in the original field. [Logarithm catalogue](degree-1229-real-projective-logs.tex) · [Prescribed factors](degree-1229-seroussi-prescribed-poles.tex) · [Combined equation](degree-1229-real-quintic-frontier.tex) · [Replay](scripts/check_1229_real_quintic_frontier.py)

The 210 line choices also give exact equations for **Seroussi’s whole sparse root**. Varying sixteen of them gives 65,536 equations in one checked family. Exactly 65,534 of their known multipliers have full order, and at least 65,520 of the complementary products have full order. Consequently at least 65,518 equations express a power of the sparse root as the product of two primitive elements. A separate search tested all $2^{50}$ signed subset products of fifty numerical poles against each sparse root’s projected value after its specified offset. Neither candidate matched. Their orders remain open. [Proof and whole-root equation](degree-1229-real-quintic-frontier.tex) · [Order-count verifier](scripts/check_1229_pole_subset_orders.py)

Of the 5,288,031 degree-50 factors in the ordinary product, 1,112 admit a complete reduction by a quadratic Hermitian pencil to known linear factors and 241 to 273 unresolved degree-40 factors each. The complete search found two factors attaining 241. All 1,112 known multipliers have individually verified full order. Combining these reductions with the pole choices gives more than $2^{1303}$ distinct signed expressions for the same power of the candidate. [Classification and examples](degree-1229-real-quintic-children.tex) · [Replay](scripts/check_1229_real_quintic_children.py)

**An explicit primitive polynomial of degree 1,229 now has 513 terms.** Its root is $g^{4{,}323{,}105(2^{191}+1)}$ for the certified generator $g$. The exponent is coprime to $2^{1229}-1$, and the coefficient mask was verified in the generator field. In a search of 230,000,000 distinct minimal polynomials, including 229,988,822 primitive ones, 513 was the smallest weight. The previous explicit example had 521 terms. The separate existence bound is 295 terms. [Construction](degree-1229-explicit-power-weights.tex) · [Coefficient mask](data/degree-1229-primitive-power-weights.json) · [Direct verifier](scripts/check_1229_primitive_power_weights.py)

Among 136 auxiliary factors taken from exact quotients of the two sparse roots, **at least 110 have primitive values** in the degree-1,229 field. In addition, 2,583 specified quotients of pairs of those values have individually verified full order. The orders of the two sparse roots themselves remain open. [Proof and counts](degree-1229-simultaneous-root-quotients.tex) · [Field verifier](scripts/check_1229_simultaneous_root_quotients.py)

For the root of $X^{1229}+X^{819}+X^{683}+X^{136}+1$, 28 exact equations express a conjugate as the quotient of two irreducible degree-640 polynomials evaluated at the certified generator. Among a larger set of 69 such quotients, 16–41 are primitive if the root is imprimitive and 43–69 are primitive if the root is primitive. The full numerical logarithms of the four scalar corrections give exact exponents for all normalized ratios, 1,949 of which have full order. The order of the sparse root is still open. [Proof](degree-1229-elliptic-short-quotients.tex) · [Field verifier](scripts/check_1229_elliptic_short_quotients.py)

At $q=256$ there are 31 inequivalent degree-five Frobenius models over $\mathbb F_4$ for the degree-1,229 field extension, and degree five is minimal. One gives 2,720 irreducible cubic factors whose norms reduce to linear norms. A second gives 5,228 distinct orbits of split norm-circle equations. [Model census and proof](degree-1229-q256-quintic-models.tex) · [Verifier](scripts/check_1229_q256_quintic_models.py)

In two degree-five models, the complete systems of smooth projective subline and finite-fibre equations have exact ranks **4,990 and 5,405** modulo $2^{1229}-1$. Each system has 8,230 linear-norm logarithms. Giving 3,240 logarithms in the first model or 2,825 in the second determines all the others in that model. Distinct nonsplit equations in these families share no nonlinear factor that would let them eliminate further unknowns. [Subline census](degree-1229-quintic-subline-relations.tex) · [Exact ranks](degree-1229-quintic-subline-rank.tex) · [Rank verifier](scripts/check_1229_quintic_subline_rank.py)

For the root with taps $(27,50,77)$, the first of these models gives an exact two-round reduction to 68,121 distinct norms of factors of degree 38 over the 16-bit constant field. The known numerator and pole terms are explicit. All 262 intermediate identities and the final product were checked in the original field. [Root equation](degree-1229-q256-quintic-halving.tex) · [Verifier](scripts/check_1229_q256_quintic_halving.py)

Both candidate roots now have whole-root equations over $\mathbb F_{2^{24}}$. For each root the shortest of three verified expressions uses **524 factors of relative degree 13**. Another uses 69,169 factors of relative degree at most eight, and a third uses **137,551 of relative degree at most six**. All six products were checked in the original degree-1,229 field. The numerical logarithms are still needed. [Whole-root equations](degree-1229-q256-short-quotients.tex) · [Replay](scripts/check_1229_q256_short_quotients.py)

In the model with the certified generator, the square of Seroussi’s root is a quotient of just three irreducibles of binary degrees 800, 400 and 80. Three rounds of degree halving reduce the whole expression to relative degrees at most five over $\mathbb F_{2^{20}}$. [Quotient and field identities](degree-1229-simultaneous-root-quotients.tex) · [Halving certificates](scripts/check_1229_seroussi_five_frontier.py)

For both Seroussi’s pentanomial with taps $(2,6,15)$ and the candidate with taps $(27,50,77)$, the unknown part of the root’s logarithm can now be recovered from **two degree-30 factors over $\mathbb F_{2^{20}}$** and a known constant. The two factors have also been reduced to 2,058 distinct degree-15 factors for each root. Their numerical logarithms are still needed. [Equations and proof](degree-1229-sieved-quotients.tex) · [Independent replay](scripts/check_1229_sieved_quotients.py)

The quadratic-pencil method reduces **all 2,058 degree-15 factors for each of the two candidates** to relative degree at most ten. The 4,116 factors in the two equations are distinct. Each reduction includes the coefficients of a pencil whose compact cofactor can be factored and checked independently. [Cubic reductions](degree-1229-cubic-pencil-descent.tex) · [Batch replay](scripts/check_1229_sparse_cubic_pencils.py)

For one degree-five factor in Seroussi’s equation, **156,407 unknown quadratic logarithms** suffice over $\mathbb F_{2^{20}}$. Changing the quartic line saves one factor relative to the earlier 156,408-term equation. The new count is the minimum over arbitrary linear combinations of both starting equations, all 4,995 eligible cubic equations and all 62 successful ordinary quartic lines. [Proof and signed products](degree-1229-quintic-mixed-frontier.tex) · [Verify the quartic lines and the minimum](scripts/check_1229_quintic_quartic_lines.py)

For one degree-15 Seroussi factor $P$, a pencil in which all 1,025 source members split reduces $P(g)^{1024}$ to **5,139 degree-five factors** and one known primitive multiplier. The previous equation for this same factor used 514,532. The new identity was multiplied in the original degree-1,229 field. [Trace criterion and proof](degree-1229-quadratic-source-counts.tex) · [Independent check](scripts/check_1229_split_cubic_sources.py)

More than $2^{645}$ degree-1,229 polynomials have at most 295 terms and a root $r$ for which **all 63 nonzero binary sums of $r,r^2,r^4,r^8,r^{16},r^{32}$ are primitive**. More than $2^{644}$ such polynomials also have 516 zero interior coefficients at either specified end. These are existence counts. [Proof](degree-1229-weight-295-primitive-space.tex) · [Exact sieve replay](scripts/check_1229_weight_295_primitive_space.py)

For every fixed integer $m\ge5$ and every sufficiently large $u$, the degree $n=mu(2^u+1)$ admits four distinct primitive binary polynomials with **$O((\log n)^{\log_2 3})$ terms**. They are a polynomial, its translate by one, and their reciprocals. For $m\ge13$ the four can have at most $(\log n)^{3/2+o(1)}$ terms. All four have exactly the same weight for large $u$. For odd $m$, the ratio of the original root to its translate generates the full group of relative norm one. In degree 3,900 the four primitive polynomials each have 25 terms. [Projective construction](polylogarithmic-primitive-compositions.tex) · [Sharper weight bound](scattered-coefficient-primitive-compositions.tex) · [Degree-3,900 order check](scripts/check_polylogarithmic_primitive_compositions.py)

For compositions $M(X^a+X^b)$ with positive coprime odd exponents $1<a<b$, a primitive polynomial of at most five terms and outer degree greater than one requires $M=Y^2+Y+1$ or $Y^4+Y+1$. Both occur, in degrees 26 and 52. When $a=1$ and the outer degree is odd and greater than one, only the primitive degree-nine example and one family of degrees $2^{2d}-1$ can occur. A primitive member of that family would require even $d\ge44$. [Classification](odd-binomial-primitive-compositions.tex) · [Divisor certificates](data/odd-binomial-composition-divisors.csv) · [Replay](scripts/check_odd_binomial_compositions.py)

For every sufficiently large degree $n$, more than $2^{0.5438n}$ primitive binary polynomials have at most $0.219245n$ terms and a root whose first $(1-o(1))\log_2 n$ conjugates span a space in which every nonzero element is primitive. In sufficiently large prime degree one can take $1+\lfloor\log_2(n-1)\rfloor$ conjugates. [General theorem and proof](prime-degree-sparse-primitive-images.tex)

For the two pentanomials with interior exponents $(2,6,15)$ (Seroussi) and $(27,50,77)$, **42 factor norms appearing in their conjugate factorizations are individually primitive**. Their orders were verified using 111,866 new logarithms modulo the 284-digit cofactor. Among the conjugates of these norms, 17,206 elements can be selected so that the product and quotient of every distinct pair both have full order. [Field proofs](degree-1229-quaternary-fibre-logs.tex) · [Factor certificates](data/degree-1229-quaternary-fibre-logs.json) · [Pair verifier](scripts/check_1229_quaternary_norm_pairs.py)

Deleting all factors with known logarithms from each of the 1,229 conjugate factorizations gives an exact criterion for the two sparse roots. If Seroussi's root is primitive, at least **1,216** remaining products are primitive. Otherwise between **1,086 and 1,098** are primitive. For the candidate with taps $(27,50,77)$ the corresponding intervals are **1,216–1,229** and **1,100–1,112**. When any nonempty selection of known factors may be deleted, at least 10,824 of 10,850 resulting products for Seroussi and 11,132 of 11,159 for the other candidate are primitive. The orders of both complete roots remain open. [Proof of the bounds](degree-1229-quaternary-primitive-residuals.tex) · [Complete factorization data](data/degree-1229-quaternary-residuals.json.gz) · [Verifier](scripts/check_1229_quaternary_residuals.py)

The smallest possible height of a separable rational function taking a pentanomial root to a distinct Frobenius conjugate is **205**. Exactly 25,206 of the 639,166 irreducible pentanomials attain it, always at the tenth squaring. A different identity gives a rational function of height eight with exactly the order of a root with taps $(5,6,1221)$. Its cubic Kummer curve has a geometrically simple genus-six Jacobian. None of the remaining cofactor primes divides its group order over extensions of the original field through degree $2^{32}$. [Rational functions and census](degree-1229-sparse-coordinate-heights.tex) · [Kummer curve and group orders](degree-1229-partition-jacobian.tex) · [Field verifier](scripts/check_1229_partition_jacobian.py)

All **785,535,014 roots** of the irreducible degree-1,229 pentanomials now have verified coordinates in the same field as a certified primitive generator $g$. The least degree of a binary polynomial $F$ giving any of these roots as $F(g)$ is 1,194. In a separate test for the roots with taps (2, 6, 15) and (27, 50, 77), neither projected root is a power of the projected generator with absolute exponent at most $2^{58}$, in either direction for the recorded embeddings. [Common field and interval proof](degree-1229-common-root-coordinates.tex) · [Coordinate checker](scripts/check_1229_common_roots.py) · [Interval replay](scripts/check_1229_generator_interval.py)

For the Gauss period $a$ in degree 1,229, none of the six fractional linear images of any of these roots is a power of $a$ whose exponent is a sum of up to eleven powers of two, or a sum of up to ten powers of two minus one power of two, in either case allowing overall negation. Across all degrees, the only $n>1$ where a type-II Gauss period has a full-degree image of weight at most five under a binary rational function of height at most three are 2, 3, 5, 6, 9, 11, 14, 23 and 30. Each admits a primitive example. At degree 1,229 an independent check extends through height eight. The sharp minimum over all 131,070 maps is 85. [Digit proof and census](degree-1229-gauss-digit-weights.tex) · [All-degree classification](sparse-gauss-period-rational-images.tex)

A primitive pentanomial in degree **130,439** has interior exponents **16, 88 and 408**. The full-order check uses Alan Mock’s published ECPP proof for the 39,261-digit prime factor of $2^{130439}-1$. [Proof and integer certificate source](degree-130439.tex) · [Standalone field verifier](scripts/check_130439.py)

Every one of the 43 primes $n$ through 1,228 with $2n+1$ prime satisfies the Gao–Vanstone order conjecture. Degree 1,229 is its first unverified prime in that sequence here. The period has full order in 21 further degrees, including 130,439. [Order proof and factor sources](gauss-period-sophie-germain.tex) · [Period order checker](scripts/check_gao_vanstone.py)

In degree 1,229 the trinomial with tap 133 and the pentanomial with taps 1, 9 and 27 each have a primitive degree-1,227 factor, the largest possible proper factor for either weight. The pentanomial with taps 64, 65 and 114 attains the largest possible period of any reducible constant-one binary polynomial of this degree. Its two factors are primitive of degrees 614 and 615. [Optimal proper factors](degree-1229-near-primitive.tex) · [Exact period](degree-1229-max-reducible-period.tex)

In the binary $q=256$ model, reductions to 699,252 linear norms now cover all 80 degree-16 factors and **16 of the 26 degree-48 factors** among the conjugates of Seroussi’s candidate. Three earlier factors occur at Frobenius indices 284, 736 and 665. Their verified signed products use 3,389, 2,349 and 3,123 distinct linear norms respectively. The search covered all 2,768,240,640 finite poles of 165 auxiliary values. A follow-up tested all 134 single auxiliaries and all 16 operands of eight two-auxiliary routes. That stage left 13 complete degree-48 reductions. At Frobenius indices 55 and 215, a signed product now expresses the 256th power of the target times one specified auxiliary using 1,045 and 1,301 linear norms, respectively. The resulting search identified 245 further auxiliary values across six target indices. Subsequent complete searches of eight auxiliaries at index 1,072 and 24 at index 413 leave both factors unresolved. Together those searches covered 269,504,305 split regular sources. The single new value at index 215 also yielded no complete reduction. A search among the next 212 auxiliary values gave complete signed products at all three remaining indices in that list. The products at indices 786, 948 and 1,056 use 5,201, 4,936 and 4,431 distinct norms, respectively. Together with the degree-16 factors this gives 96 of 106 reductions. The full 699,251-column matching gives the structure of the linear system. Its numerical logarithms and the candidate’s full order remain open. [Field identities](degree-1229-translated-elliptic-pencils.tex) · [Signed products](data/degree-1229-companion-closures.json) · [Remaining factors and auxiliary values](data/degree-1229-companion-fourth-frontier.json) · [Replay](scripts/check_1229_companion_closures.py) · [Degree-16 reductions](degree-1229-all-quadratic-labels.tex)

At $q=512$, two inequivalent cubic rational maps provide degree-1,229 models over the smallest possible fixed coefficient field, $\mathbb F_{512}$. Each gives 22,016 independent relations among its linear norms. One model reduces a quartic factor of the candidate with taps $(27,50,77)$ at Frobenius index 751, and the other reduces a quartic factor of Seroussi’s candidate at index 158. [Construction and exhaustive smaller-field test](degree-1229-q512-height-three.tex) · [Sparse-root identities](scripts/check_1229_height_three_models.py)

Exactly five self-reciprocal degree-2,458 pentanomials have a root of order $2^{1229}+1$, the maximum in the norm-one group. Two quadratic constructions give explicit lifts for 2,217 surviving degree-1,229 reciprocal pairs, covering 4,434 pentanomials. Each lift is primitive exactly when its original root is primitive. For $X^{1229}+X^{627}+X^2+X+1$, the lift has 97 terms. [Classification and lift formulas](degree-1229-reciprocal-lifts.tex) · [Order verifier](scripts/check_1229_reciprocal_lifts.py)

Every one of the **639,166 irreducible degree-1,229 pentanomials** now has a quadratic lift whose roots have order exactly $(2^{1229}+1)\operatorname{ord}(r)$ for the original root $r$. Four explicit monomial choices suffice. The least possible order of $z+z^{-1}$ for a generator $z$ of the norm-one group is 36,871, attained by exactly 29,496 generators. [Proof and construction](degree-1229-monomial-circle-lifts.tex) · [Field and covering tests](scripts/check_1229_monomial_circle_lifts.py)

For every root of an irreducible degree-1,229 pentanomial $r$, more than $0.221929\cdot2^{1229}$ elements $w$ of norm $r$ have order $(2^{1229}+1)\operatorname{ord}(r)$ and both $1+w$ and $w/(1+w)$ primitive. For Seroussi’s polynomial and the candidate with taps $(27,50,77)$, explicit primitive elements $1+w$ have translates of norm exactly the specified sparse root. The same three order requirements can be met at every prescribed nonzero norm in every binary degree $n\ge7$. [Degree-1,229 count and certificates](prescribed-norm-projective-orbits.tex) · [All-degree classification](prescribed-norm-projective-orbit-fields.tex)

For the degree-1,229 Gauss period $a$, 1,593 cyclotomic trace values of degree below 1,229 all generate exactly the same subgroup as $a$. Its cube has an 85-term minimal polynomial and passes all four known prime-index tests. The exact order of $a$ remains open. [Order formula and enumeration](degree-1229-cyclotomic-traces.tex)

For each of the pentanomials with interior exponents (2, 6, 15) and (27, 50, 77), its root is a product of irreducible polynomial values of degrees 256 and 512 divided by one of degree 512. Four rounds of degree halving now express both complete roots using irreducible polynomial values whose degrees divide 32. At the preceding round each root used 36,038,100 distinct degree-64 factors and a power of the coordinate. The two sets of factors were disjoint. Of these, the numerator certificates cover 68,644 per root. All remaining 71,938,912 factors have verified reductions, either directly or through one auxiliary quadratic. [Whole-root reduction](degree-1229-q256-frontier.tex) · [Independent replay](scripts/check_1229_q256_frontier.py) The degree-256 numerator factors expand into 18,496,062 distinct degree-32 labels for Seroussi and 18,458,527 for the other root. Of those labels, 296 and 272 respectively have their image in the 16-bit subfield. A prescribed affine source gives independent identities replacing every one of the 2,080 possible exceptional degree-32 labels by nonexceptional values of degrees dividing 32. Separate identities reduce 229 of them to the cubic linear base. Changing 289 reduction choices for the candidate with taps (27, 50, 77) and 314 for Seroussi gives an alternative product for each numerator that avoids all 2,080 exceptional labels before cancellation. Both products were checked in the original field. At the next level, exactly 67,111,120 binary degree-64 factors have a half-field image. Of these, 2,797,122 reduce directly through that image to factors of degrees dividing 32. A uniform proof gives a same-degree replacement avoiding the coincidence for every exceptional factor at every dyadic degree from 64 onwards. [Exact fibre counts](degree-1229-q256-fibre-counts.tex) [All 2,080 replacements](degree-1229-q256-affine-sources.tex) · [Cubic reductions](degree-1229-q256-cubic-cover.tex) · [Field identities and certificates](degree-1229-q256-dyadic.tex) · [Replay with `--third`](scripts/check_1229_q256_dyadic.py) · [Degree-32 numerator certificates](degree-1229-q256-numerator-descent.tex)

More than two-thirds of the unordered pairs of distinct degree-32 factors in each expanded numerator jointly generate the full multiplicative group. This gives at least 116,580,520,049,840 generating pairs in the numerator with taps (27, 50, 77) and 117,274,065,280,130 in Seroussi’s numerator. The order of each prescribed product remains open. [Proof](degree-1229-q256-frontier.tex) · [Exact counts](scripts/check_1229_short_norm_products.py)

The roots of Seroussi’s degree-1,229 pentanomial $X^{1229}+X^{15}+X^6+X^2+1$ have order greater than $2^{366}$. The roots of $X^{1229}+X^{77}+X^{50}+X^{27}+1$ have order greater than $2^{363}$. Full order would be $2^{1229}-1$. [Order bounds and replay](degree-1229-order-interval.tex)

For all 639,166 irreducible pentanomials, the projected roots and their third, fifth and seventh powers miss 6,033,005,592,950 distinct projected powers of a certified generator. The generator exponents are quotients with at most two signed digits on one side and three on the other. The same exponent family gives an explicit primitive polynomial with 521 terms. [Search and witness](degree-1229-signed-quotient-search.tex) · [Polynomial mask](data/degree-1229-quotient-primitive.json)

Across all degree-1,229 pentanomials, the only rational map through degree seven between different reciprocal pairs is seventh powering, up to inversion. The roots obtained by applying every separable binary rational function through degree three to one sparse representative per reciprocal pair give 47,132,100,840 distinct field elements. No binary rational map through degree five sends any of the 1,304,685 known-order references to a sparse root. [Proof](degree-1229-rational-transfers.tex) · [Reproducible comparison](scripts/check_1229_two_sided_maps.py)

The irreducible pentanomial $X^{2^{1110}+2}+X^{2^{1110}}+X^3+X+1$ has roots of order greater than $2^{2^{553}}$. The same construction gives seven further irreducible pentanomials with explicit lower bounds on root order. [Eight pentanomials and their bounds](elliptic-high-degree-pentanomials.tex)

For every fixed $1<s<62/61$ and every sufficiently large degree $n$, almost all squarefree binary pentanomials with constant one have $n-o(n)$ distinct roots of order greater than $n^s$. The result extends to every fixed weight at least five. For trinomials the exponent range reaches $94/93$. [Proof](sparse-individual-root-orders.tex) · [Exponent and subfield checks](scripts/check_sparse_order_bounds.py) · [Manuscript](results.pdf#page=448)

**A prescribed primitive factor can be forced in every sufficiently large degree.** For fixed $1<s<3/2$ and $n<2^d-1<2^d\le n^s$, every primitive binary polynomial of degree $d$ divides at least a constant times $n^3/2^d$ squarefree pentanomials of degree $n$ with exponent gcd one. Along infinitely many degrees, five-term polynomials also have $n-o(n)$ individual roots of order greater than $\exp((\log n)^A)$ for any fixed $A$. Every sufficiently large degree also has a squarefree pentanomial with an irreducible factor of degree greater than $(3/7-10^{-9})n$. This last construction can have a common divisor of its exponents. For almost all degrees the prescribed-factor exponent reaches every fixed $1<s<8/5$ with exponent gcd one and fifteen distinct pair sums. The proof gives an asymptotic count. The all-degree conjecture asks for a primitive factor of degree $n$ itself. [Prescribed factors](prescribed-primitive-factors.tex) · [Endpoint and density-one bounds](prescribed-factors-almost-every-degree.tex) · [Orders in every large degree](sparse-individual-root-orders.tex) · [Superpolynomial orders](sparse-primitive-factor-lifts.tex) · [Large irreducible factors](large-factor-every-degree.tex)

For a density-one set of exponents $k$, a squarefree pentanomial of degree $2^k-1$ has primitive factors of its largest irreducible factor degree $D$, with $D$ exceeding a constant times $k^2/b(k)$ for any prescribed function $b(k)$ tending to infinity. Along powers of two $k$, the degree $D$ grows faster than every fixed power of $k$. A fully verified example at $k=128$ has a primitive factor of degree 2,520. [Proof and construction](mersenne-trace-plane-factors.tex) · [Finite replay](scripts/check_mersenne_trace_plane_factors.py) A separate construction now works for **every sufficiently large exponent** $k$. It gives a pentanomial of degree $2^k-1$ with a primitive factor of degree at least a constant times $k^2$. For $k=1229$ there is an explicit pentanomial of degree $2^{1229}-1$ with more than $2^{896}$ roots of exact order $2^D-1$, where $D=1212(2^{91}-1)>2^{101}$. [Uniform theorem and construction](mersenne-uniform-trace-planes.tex) · [Exact finite replay](scripts/check_mersenne_uniform_trace_planes.py)

For every $m\ge3$, write $Q=2^{m-1}$ and $N=2^m-1$. The pentanomial $X^N+X^{Q+1}+X^{Q-1}+X^2+1$ has a primitive factor of degree $2m-2$ and another irreducible factor of degree at least $(m-1)(m-2)+1$. Its primitive factor has exact root order $Q^2-1$. If $m$ has at least two distinct prime divisors and is sufficiently large, a family of at least $m^2/48$ pentanomials of degree $N$ shares primitive factors of degree $2m$ and exact root order $N(N+2)$. [Proofs and explicit supports](mersenne-degree-primitive-factors.tex) · [Prime-power extensions](power-of-two-trace-obstructions.tex)

Degrees 58,199 and 63,703 each have minimum primitive weight three. There are seven primitive trinomial taps up to reciprocity in degree 58,199 and just one, 24,048, in degree 63,703. Their shortest primitive pentanomials have interior taps (15, 38, 45) and (10, 13, 24). The two published large-prime certificates are archived. [Proof and census](degree-58199-63703.tex) · [Order table](data/degrees-58199-63703-orders.json)

For every sufficiently large $N=2^{2^m}$, the five-term polynomial $X^N+X^{\sqrt{N}/256}+X^{65536}+X+1$ has primitive factors of its largest irreducible factor degree $D$. This $D$ exceeds every fixed power of $\log N$. At $N=2^{64}$ one such factor has degree 1,488. [Proof and degree bound](dyadic-primitive-factor-periods.tex) · [Exact finite check](scripts/check_dyadic_primitive_factor_periods.py)

For every sufficiently large $k$, a squarefree pentanomial of degree $2^k$ has primitive factors of degree asymptotic to $k^2$ for even $k$ and $k^2/2$ for odd $k$. In arbitrary sufficiently large degree $n$, one factor can have both degree comparable to $(\log n)^2$ and root order greater than $n^s$ for any fixed $1<s<6/5$. At root order greater than $n^{3/2}$, a factor of degree greater than $n^{1/9}$ occurs for a positive proportion of degrees. More than 93.33% of degrees have at least $n^{7/6}$ squarefree pentanomials sharing a factor of degree greater than $n^{1/180}$ and root order greater than $n^{3/2}$. The last two constructions allow a common divisor of the exponents. [Power-of-two families](power-of-two-primitive-factors.tex) · [Five-term examples with primitive translates and norms](power-of-two-primitive-norms.tex) · [Every-degree proof](simultaneous-factor-degree-order.tex) · [Positive-density proof](simultaneous-factors-almost-every-degree.tex)

**All 785,535,014 roots of irreducible degree-1229 pentanomials stay distinct after raising them to the product of the four known primes.** Each multiplicative coset of the group of that order contains at most one pentanomial root. In the smaller subgroup of order $36871\cdot46703$, each element is the projection of a product of a Seroussi root and a root passing all four known tests, with 450 to 3,687 ordered representations. [Proof](degree-1229-projection-classes.tex) · [Exact census and coverage replay](scripts/check_1229_projection_classes.py)

**Every two of 361 explicit elements generate the degree-1,229 field’s multiplicative group.** One is an octic value in the descent for the pentanomial with interior exponents 136, 683 and 819. At least 348 of the 361 elements are primitive by the local thirteen-prime bound. For each of 25 new partners $D(x)$ of the octic $P(x)$, the product $P(x)^5D(x)$ is certified primitive. The order of the pentanomial root remains open. [First 336 elements](degree-1229-bivariate-partners.tex) · [Kummer relations](degree-1229-kummer-partners.tex) · [Verifier](scripts/check_1229_kummer_partners.py)

**A 31-bit joint code would prove at least 68,075 primitive degree-1229 reciprocal pairs.** The objects to encode are two survivors whose taps are disjoint up to reflection and whose roots fail at least one common prime. The local thirteen-prime bound forces at least 3,575,674,754 such unordered pairs if every survivor fails. [Proof](results.pdf#page=441) · [Exact matrix verifier](scripts/check_1229_disjoint_failure_bound.py) · [240 mutually disjoint supports](data/degree-1229-disjoint-tap-packing.json)

**Nineteen degree-1229 candidates differ only in one tap.** They have the form $X^{1229}+X^{483}+X^{263}+X^c+1$. With the local thirteen-prime bound, if each remaining prime rules out at most one of the nineteen, at least six are primitive. Across the 60 families with more than thirteen candidates, a counterexample would require at least 112 of 6,228 specified pairs to fail a common prime. Excluding all these collisions would certify at least 109 primitive reciprocal pairs. Both graph bounds are sharp for thirteen arbitrary labels. [The 19 exponents](results.pdf#page=405) · [Graph counts](results.pdf#page=430) · [Verifier](scripts/check_1229_tap_pencils.py)

**More than $2^{653}$ primitive degree-1,229 polynomials have at most 295 terms.** More than $2^{652}$ have their first 516 interior coefficients zero, with the same count at the opposite end. The proof uses a different divisor-sieve level for each pair of coefficient weights in the Walsh expansion. Every monic, constant-one degree-1,229 template has more than $2^{653}$ primitive polynomials within 294 coefficient changes, or 293 for an even-weight template. The earlier 297-term bound gives more than $2^{649}$ polynomials with a prescribed zero block of length 520 at either end. [295-term proof](degree-1229-weight-295.tex) · [Exact verifier](scripts/check_1229_weight_295.py) · [297-term proof](degree-1229-weight-297.tex) · [Explicit 521-term witness](data/degree-1229-quotient-primitive.json)

More than $2^{616}$ primitive degree-1,229 polynomials have at most ten odd exponents, all between 1195 and 1229. More than $2^{613}$ of them also have at most 359 terms in total. For every sufficiently large $n$, more than $2^{n/2}$ primitive polynomials have at most $0.808\log_2 n$ odd exponents and at most $n/4+O(\sqrt{n\log n})$ terms in total. [Proof](sparse-odd-coefficient-ends.tex) · [Finite count](scripts/check_1229_odd_ends.py)

**A short power relation between a pentanomial root and its translate is impossible in degree 1229.** On all 639,166 irreducible pentanomials, $r^{a2^j}\ne(1+r)^b$ for $1\le |a|,b\le1229$ and every Frobenius shift $j$. For each root, the 208 reduced products $r^a(1+r)^b$ with exponents from zero through sixteen have 255,632 distinct conjugates altogether. [Proof](results.pdf#page=431) · [Exhaustive replay](scripts/check_1229_translate_orbits.py)

**Any six signed powers of two preserve the unresolved part of a degree-1229 root order when their sum is nonzero modulo $2^{1229}-1$.** The only possible common prime factors of the exponent and the group order are 36,871 and 46,703. For each irreducible pentanomial root, products of up to three conjugates allowing inverses give 2,460,032,766 distinct elements. The corresponding family for a known generator has a 535-term primitive polynomial at exponent $1-2^{164}+2^{819}$, its exact minimum weight. The inverse unit exponents also have minimum weight 535. [Proof](results.pdf#page=439) · [Gcd replay and explicit polynomial](scripts/check_1229_sparse_exponents.py)

**A nonprimitive degree-1229 survivor must have equal products of at most 206 conjugates on each side.** More than 2.6 quadrillion unordered pairs would give those equalities. The relations depend only on the missed prime, so a counterexample would force at least 24,583 surviving reciprocal pairs to share them. [Proof](results.pdf#page=391) · [Frequency certificate and checker](scripts/check_1229_collision_ranks.py)

**A nonprimitive degree-1229 survivor has more than 59 billion subsets of at most 587 conjugates whose product is one.** Every irreducible pentanomial in this degree passes the first ten subset sizes, so the smallest failing size lies between 11 and 587. The previous upper bound was 596. [Cubic moment proof](results.pdf#page=394) · [Frequency certificates and checker](scripts/check_1229_cubic_failure.py) · [Lower bound on subset size](results.pdf#page=201)

The [research note](results.pdf) gives the proofs, examples, and references. Its [LaTeX source](results.tex) is included.

## Results

- **Degree 57,131 requires five terms.** The pentanomial with taps $(2,18,35)$ is primitive and uniquely minimizes the largest interior exponent among all irreducible pentanomials of this degree. Ten more degrees, including 2,416 and 2,432, now have complete order certificates. [Degree 57,131](degree-57131.tex) · [Ten further degrees](additional-composite-degree-witnesses.tex)

- **Degree 66,981 requires five terms.** The primitive pentanomial $X^{66981}+X^{56}+X^{19}+X^{11}+1$ uniquely minimizes the largest interior exponent among all irreducible pentanomials of that degree. Six of the 98,770 triples with largest exponent at most 85 are irreducible. The seven primitive examples and their reciprocals give fourteen distinct pentanomials. [Proof](results.pdf#page=432) · [Witnesses and factorization](data/degree-66981-orders.json) · [Exhaustive verifier](scripts/check_66981_tap_span.py)

- **Degree 48,617 has exactly eight primitive trinomials and at least 28 primitive pentanomials.** The four trinomial taps up to reciprocation are 4,275, 9,095, 14,600 and 17,166. The pentanomial with taps 5, 10 and 25 is primitive. Its order certificate includes a 1,278-step elliptic and elementary primality proof for the 14,377-digit factor. [Proof](results.pdf#page=443) · [Witnesses and factorization](data/degree-48617-orders.json) · [Order verifier](scripts/check_mers_project_orders.py)

- **Given the degree $n$, two bits identify every irreducible pentanomial with root order strictly below $127n/7$, up to reciprocation.** There are at most four such classes per degree and at most three in any single subgroup of size below this threshold. Degrees 42 and 9 attain the respective bounds. At equality five classes occur in one subgroup in every degree $7\cdot127^j$. All five are imprimitive for $j\ge1$. [Sharp threshold and endpoint examples](results.pdf#page=424) · [Decoder and verifier](scripts/check_linear_order_classes.py)

- **From degree 23 on, every irreducible trinomial and pentanomial passes every prime-index test whose subgroup has size at most $300n$.** In degrees 15 through 22 exactly five subgroups have failures. The last contains just the reciprocal pair of $X^{22}+X^{11}+X^4+X^2+1$. [Proof and table](results.pdf#page=425) · [Trace and factorization verifier](scripts/check_sparse_index_groups.py)

- **Two bits identify every reciprocal pentanomial pair failing any prime-index test with subgroup size $h<341n/10$, given just the degree.** At equality six pairs fail the same test in degree ten. Up to $h\le300n$, four bits suffice if the failed prime is known and five bits suffice given just the degree. The respective maxima of ten and eighteen pairs are attained in degree twelve. [Exact counts at all seven thresholds](results.pdf#page=427) · [List and decode the failures](scripts/check_prime_index_codes.py)

- **Unit power traces determine the exact root order in odd degree for irreducibles whose exponents have gcd one.** In degree 1229 a primitive pentanomial has exactly 1,229 multipliers preserving every unit trace. A survivor failing any remaining prime has more than $10^{22}$ such multipliers, and all survivors failing the same prime share that subgroup of symmetries. [Trace separation](results.pdf#page=419) · [Order criterion](results.pdf#page=422)

- **Seven trace positions recover all four known prime-test outcomes on 454 degree-1229 supports.** The odd powers 13, 27, 29, 31, 35, 41 and 47 distinguish every one of the 1,805 passes and agree on all eleven failures. No six odd positions through 63 detect every pass in this sample. Any proposed extra unit-trace symmetry of a surviving pentanomial either yields a proper divisor of the remaining cofactor or can be ruled out for every survivor by integer arithmetic. [Proof](results.pdf#page=423) · [Finite-field verifier and multiplier check](scripts/check_1229_unit_trace_probes.py)

- **Raising a sparse irreducible root to its 41st power can divide its degree only by 1, 2, 4 or 41.** A factor-of-four drop occurs exactly for the taps $(1,7,8)\cdot31^j$ and their reciprocals in degree $20\cdot31^j$. The proof uses two consecutive elements of a small subgroup to reduce the remaining cases to fourteen orders and 1,260 irreducible factors. Exactly two factors have five terms. [Proof](results.pdf#page=417) · [Factor census](scripts/check_forty_first_power.py) · [Lean bounds](GF2Sparse/CircuitOrderBounds.lean)

- **Taking a 13th power divides a sparse root’s field degree by four for exactly one reciprocal pair in each degree $12\cdot7^j$.** Its taps are $(1,9,10)\cdot7^j$ and their reflection. Given the degree, one bit selects the oriented polynomial. Twelve possible normalized orders suffice for the all-degree proof, and an independent factorization yields 150 irreducibles, exactly two of weight five. More generally, sparse irreducibles of any fixed weight and root order at most a fixed multiple of their degree have constant-length descriptions given the degree. [General decoder](results.pdf#page=414) · [Exact classification](results.pdf#page=415) · [Verifier](scripts/check_sparse_circuit_orders.py) · [Lean bounds](GF2Sparse/CircuitOrderBounds.lean)

- **Fourteen relative logarithms among 15 of the 19 degree-1229 pencil roots would yield a primitive pentanomial or a proper factor of the 284-digit cofactor.** The roots now have verified coordinates in one field. Among 2,458 signed Frobenius shifts, at least 62 realize all 171 pairwise least common multiples of orders simultaneously. Multiplying the 19 orbits by a known generator gives at least 46,432 distinct primitive elements. The orders of the original pentanomials remain open. [Proof and logarithm criterion](results.pdf#page=411) · [Root coordinates](data/degree-1229-pencil-roots.json) · [Field and relative-log checker](scripts/check_1229_pencil_products.py)

- **One pentanomial accounts for every factor-of-seven degree drop under the 43rd power.** In degree $14\cdot3^j$ its taps are $(5,7,9)\cdot3^j$. Its root has order $129\cdot3^j$. Given the degree, the exceptional support needs zero index bits. In degree 14 it is the sole sparse irreducible missing 127, leaving 42 primitive pentanomials among the 43 that pass the two other prime tests. A four-column independence theorem gives a finite decoder for other primes as well. [Four-column theorem](results.pdf#page=408) · [Decoder and proof](results.pdf#page=409) · [Finite checks](scripts/check_sparse_power_descent.py) · [Lean order proof](GF2Sparse/FortyThirdPower.lean)

- **Nine witnesses from Tom Tkacik's 2019 table have reproducible full-order certificates here.** Five have minimum weight three. Five terms are necessary in degrees 14,093, 15,359, 17,587 and 17,603. The replay checks 72 prime-index powers and the nine archived primality certificates. [Tkacik's table](https://www.jjj.de/mathdata/minweight-primpoly-large.txt) · [Witnesses and factors](data/tkacik-orders.json) · [Proof](results.pdf#page=407)

- **Five terms are necessary and sufficient in degree 48,387.** The polynomial $X^{48387}+X^{40}+X^{31}+X^{14}+1$ has full order $2^{48387}-1$, and every trinomial of this degree is reducible. A cubic with integer coefficients proves primality of the 9,635-digit order factor $\Phi_{48387}(2)$. [Proof](results.pdf#page=403) · [Certificate](data/degree-48387-order-prime.json) · [Offline verifier](scripts/check_48387_order.py)

- **Five terms are necessary and sufficient in degree 53,381.** The polynomial $X^{53381}+X^{41819}+X^{23124}+X^{11562}+1$ has full order $2^{53381}-1$, and every trinomial in that degree is reducible. The last step verified the 1,726-record primality certificate for the 16,008-digit factor of the group order. [Certificate and proof](results.pdf#page=363) · [Offline replay](scripts/check_mers_project_orders.py)

- **One bit identifies every sparse irreducible whose eleventh power loses a factor of five in field degree.** Such polynomials occur exactly in degrees $10\cdot3^j$. Given the degree, multiply either $(1,5,9)$ or $(3,5,7)$ by $3^j$ to recover the three taps. In degree ten these are exactly the sparse irreducibles failing the order test for 31. For every safe prime $\ell=2q+1\ge23$, taking an $\ell$-th power cannot lose a factor of $q$ in field degree. The 23rd and 47th powers retain the full degree unless all exponents are divisible by 23 and 47, respectively. [Proof](results.pdf#page=399) · [Direct field checks](scripts/check_safe_prime_powers.py) · [Lean order identities](GF2Sparse/SafePrimePowers.lean)

- **Six distinct elements are linearly independent in each of the subgroups of order 36,871 and 46,703 in the degree-1229 field.** Their sums of three distinct elements give over eight trillion and sixteen trillion different field elements, respectively. For either prime $p$, in every degree $n>1$ the root of an irreducible polynomial with at most seven terms has $p$-th power of degree $n/\gcd(p,g)$, where $g$ is the gcd of the exponents. [Proof and orbit counts](results.pdf#page=401) · [NTL verifier](scripts/check_1229_prime_power_codes.cpp)

- **Degree 41,681 has exactly fourteen primitive trinomials, forming seven reciprocal pairs.** The smallest tap is 3,429. The pentanomial with interior taps 5,535, 11,070 and 36,146 also has full order $2^{41681}-1$. With degrees 41,681 and 53,381 included, the 85-degree trinomial census covers 577,649 reciprocal classes, of which 143 are irreducible and 135 primitive. [Primitive taps](data/mers-project-trinomial-census.csv) · [Factorization and certificate replay](results.pdf#page=363)

- **A 20-bit index describes every exceptional pentanomial in degree $1229m$ for any product $m>1$ of the four known primes, with arbitrary powers.** Here exceptional means that no prime in the root order has binary degree divisible by both 1229 and a prime of $m$. At $m=36{,}871\cdot46{,}703$ there are exactly 639,144 exceptions. Multiplying their three base taps by $m$ decodes them. The same count holds for the product of all four known primes, where an unrestricted tap rank takes 888 bits. Taking $m=2^{1229}-1$ makes the exceptional set correspond exactly to the primitive degree-1229 pentanomials, whose number remains open. [Proof and decoder](results.pdf#page=375) · [Lean base tests](GF2Sparse/OrderPrimePartitions.lean) · [Finite verifier](scripts/check_multiprime_supports.py)

- **Two bits identify every exceptional pentanomial in degree $5\cdot31^j$ for all $j\ge1$.** Exactly four irreducible pentanomials have no root-order prime whose binary degree is divisible by 155. Take any three of $31^j,2\cdot31^j,3\cdot31^j,4\cdot31^j$ as the interior exponents. All four have root order $31^{j+1}$. In degree 148,955 an unrestricted support rank takes 49 bits. [Proof](results.pdf#page=381) · [Verifier and expanded examples](scripts/check_five_31_tower.py)

- **For an irreducible trinomial $X^n+X^k+1$ of degree $n=p^i q^j$ with distinct odd primes $p<q$ and $i,j\ge1$, the root order contains a prime of binary degree $n$ exactly when $q$ does not divide $k$.** Both prime powers are unrestricted. For pentanomials and $p\ge5$, failure means that the root lies in the product of the maximal subfields or every tap is divisible by $q$. The remaining tower is $5\cdot31^j$ with $j\ge2$, where eight triples of tap residues can also occur in the necessary condition. [Trinomial theorem](results.pdf#page=372) · [Pentanomial theorem and 9-bit codes in degrees 15,025 and 45,025](results.pdf#page=378) · [Cyclotomic verifier](scripts/check_cyclotomic_row_isolation.py)

- **In degree $pq$ with distinct odd primes $p<q$ and $p\le10{,}000$ or $pq>(p+1)^3$, a sparse irreducible misses a full-degree prime in its root order exactly when it is $G(X^q)$.** A full-degree prime $\ell$ satisfies $\operatorname{ord}_{\ell}(2)=pq$. In degrees 45,314,459 and 57,397,987 there are exactly 639,156 and 639,154 exceptional pentanomials. Each has a 20-bit index among the exceptions given the degree, compared with 74 or 75 bits for unrestricted three-tap supports. [Theorem and proof](results.pdf#page=364) · [Exact counts and incompressibility argument](results.pdf#page=367) · [Verifier](scripts/check_kummer_sparse_orders.py)

- **An explicit 1,221-bit trace record in degree 1229 has exactly two irreducible representatives.** Both are pentanomials. One fails the 36,871 order test, leaving only the polynomial with interior taps $(136,138,604)$ as a possible primitive representative. A second, 1,219-bit record also has just two irreducibles, and both fail known tests. A modular inverse lists all monic candidates for any record with one known irreducible representative. [Proof and explicit records](results.pdf#page=360) · [Decoder and exhaustive checks](scripts/check_trace_fibres.py)

- **In degree 1229 more than 97% of all 1,200-bit power-trace records each occur for over 100,000 primitive polynomials.** All six binary projective images of each root are primitive. Among 1,180-bit records, fewer than one in 524,288 can have at most $2^{37}$ representatives. Given the trace locations, every such exception has a 1,161-bit rank. The proof works in large degrees for almost all records of up to $n-(2+\varepsilon)\log_2 n$ bits. A degree-1229 pentanomial's three taps take only 29 bits to specify, so its record can still lie in the exceptional set. [Proof and incompressibility argument](results.pdf#page=357) · [Verifier](scripts/check_trace_incompressibility.py)

- **In degree 1229 every prescription of 598 bits of initial power-trace data is realized by more than $2^{618}$ primitive polynomials.** The traces can be prescribed at any binary closed points, including zero and infinity. For every counted root $r$, both $1+r$ and $r/(1+r)$ are primitive too. Yet two pentanomials agree on the first 1,364 inverse and 1,058 positive power traces despite differing at the 36,871 order test. In all sufficiently large degrees the theorem permits nearly half the degree in prescribed bits. [Proof](results.pdf#page=353) · [Sharp sparse comparisons](results.pdf#page=356) · [Verifier](scripts/check_prescribed_root_traces.py)

- **In every sufficiently large degree, at least $2^{n/2}$ primitive polynomials have at most $\log_2 n+O(\sqrt{\log n\,\log\log n})$ odd-degree terms.** All those terms lie in the last $2\log_2 n+O(1)$ odd positions. In even degree any block of that length works. In degree 1229 more than $2^{617}$ primitive polynomials have at most eleven odd-degree terms, all between exponents 1197 and 1229. The inverse roots have their first 1196 power traces zero. [All-degree proof](results.pdf#page=344) · [Degree 1229](results.pdf#page=346) · [Verifier](scripts/check_sparse_odd_coefficients.py) · [Lean arithmetic](GF2Sparse/OddCoefficientBounds.lean)

- **A quadratic family of 8,193 degree-1229 polynomials contains at least 8,163 primitive members.** Each unknown prime can exclude at most two parameter values. The only pentanomials in the tested interval are the two starting examples, whose orders remain open. A quadratic family with 31 five-term positions passing the four known tests at distinct residues modulo each cofactor prime would settle the degree. In degree 10 the same counting argument finds one primitive member among five pentanomials, and all four exclusions occur. [Incompressibility argument](results.pdf#page=342) · [Computed examples](results.pdf#page=343) · [Lean root count](GF2Sparse/SubgroupCover.lean)

- **If a primitive binary polynomial of degree greater than one has at most five terms, the positive exponents of its translate $f(X+1)$ have gcd 1, 3 or 5.** When the gcd exceeds one, the translate is a trinomial and just three explicit families are possible. The values 3 and 5 occur in degrees 6 and 20. Through degree $2^{30}+1$ only the degree-4,098 case remains open in these families. [Seventh-power exclusion and extended classification](elliptic-seventh-obstruction.tex) [Proof and families](results.pdf#page=339) · [Verifier](scripts/check_cubic_components.py) · [Lean identities](GF2Sparse/CubicComponents.lean)

- **Exactly four irreducible trinomials or pentanomials have the form $G(X^3+X)$ or $G(X^3+X^2)$.** They are all primitive, in degrees 3, 3, 9 and 12. Including every cubic substitution adds two confirmed primitive examples, in degrees 6 and 66. Through degree $2^{30}+1$ the only unresolved case is in degree 4,098. [Classification](results.pdf#page=337) · [All cubic substitutions](results.pdf#page=340)

- **For almost every product of a fixed number of distinct odd primes, every sparse irreducible root order has a prime connecting any chosen partition of the degree factors.** For a partition $n=st$ with $s,t>1$, this prime divides neither $2^s-1$ nor $2^t-1$. Through 70,000 the property holds in exactly 20,201 of the 21,436 odd squarefree composite degrees. The other 1,235 have explicit sparse counterexamples to this order property. [Proof and exact counts](results.pdf#page=335) · [Witnesses](data/squarefree-order-prime-exceptions.csv) · [Lean dilation criterion](GF2Sparse/OrderPrimePartitions.lean)

- **For a density-one set of semiprime degrees $n$, every sparse irreducible root has a prime divisor $\ell$ of its order with $\operatorname{ord}_{\ell}(2)=n$.** Among the 14,424,896 degrees $pq\le10^8$ with distinct odd primes $p<q$, precisely 221 allow an exception. They are exactly the pairs with $q\mid2^p-1$, and each has an explicit irreducible trinomial or pentanomial demonstrating the exception. [Density proof and exact count](results.pdf#page=333) · [221 witnesses](data/semiprime-full-degree-prime-exceptions.csv) · [Verifier](scripts/check_semiprime_order_primes.py)

- **Across every degree $3q$ and $5q$ with $q$ prime and larger than the first factor, exactly four reciprocal pairs miss a full-degree prime in the root order.** One pair in degree 21 has order 49. Three pairs in degree 155 have order 961. In degree 253 all 23 exceptions have order 47,081. [Classification and proof](results.pdf#page=334) · [Exhaustive verifier](scripts/check_semiprime_order_exceptions.cpp)

- **No sparse irreducible of odd degree can have a root from two proper subfields of coprime degrees if the smaller degree is at most 1,000.** This covers every odd degree through one million. For distinct odd primes $p<q$, the root order in degree $pq$ contains a prime power of binary multiplicative degree $pq$ whenever $p\le10{,}000$ or $pq>(p+1)^3$. The second condition has no upper bound on $p$. One example has degree 1,002,402,160,679, where a prime divisor of full binary degree is forced. [Degree bound](results.pdf#page=329) · [Finite cases and example](results.pdf#page=331) · [Lean square identity](GF2Sparse/SubfieldSquare.lean)

- **The 31st power of a sparse irreducible root has degree $n/\gcd(31,g)$ outside two explicit families.** The exceptions are the degree-five irreducibles and four degree-ten pentanomials with $X$ replaced by $X^{3^i}$. In each exception the degree falls to $n/5$. [Proof and polynomials](results.pdf#page=332) · [Verifier](scripts/check_subfield_square.py)

- **The seventh power of a sparse irreducible root has degree $n/\gcd(7,g)$, with two exceptions up to reciprocation.** Here $g$ is the gcd of the polynomial's exponents. The exceptions have degrees 3 and 6 and root orders 7 and 21. As a consequence, for every prime $q>3$ and every sparse irreducible of degree $3q$, its root order contains a prime that first divides $2^d-1$ at $d=3q$. The two exceptions to this prime-divisor conclusion are $X^{21}+X^7+1$ and its reciprocal, both of root order 49. [Proof and trace calculation](results.pdf#page=327) · [Verifier](scripts/check_seventh_power_degree.py) · [Lean trace identities](GF2Sparse/SeventhPowerDegree.lean)

- **In degree 7 and every prime degree $n\ge13$, the eight powers $z^{\pm1},z^{\pm3},z^{\pm5},z^{\pm7}$ of any sparse irreducible root have distinct degree-$n$ minimal polynomials.** In all odd degrees greater than one, only four families have any collision. Their normalized degrees are 3, 5, 9 and 11. Among the first six powers the only exceptions are the two irreducible cubics with $X$ replaced by $X^{7^i}$. For example, $3\equiv5\cdot2^{5309}$ modulo 3,118,439 rules out that root order in degree 6,067. [Odd-degree theorem and exhaustive calculation](results.pdf#page=324) · [Signed exceptions](data/sparse-power-orbit-exceptions.csv) · [Independent prime-degree argument](results.pdf#page=323)

- **In every degree, the third and fifth powers of a sparse irreducible root can be conjugate up to inversion in exactly three families, counting reciprocals.** Their base degrees and root orders are $(3,7)$, $(8,17)$ and $(12,91)$. The last family includes the irreducible $X^{1092}+X^{910}+X^{819}+X^{91}+1$, of root order $8281$. [Polynomials, exponents and proof](results.pdf#page=326) · [Verifier](scripts/check_power_orbit_collisions.py)

- **For any number of terms, two different odd powers of a sparse root can be conjugate only up to an explicit degree.** Let $w$ be the weight, $g$ the exponent gcd and $L=\operatorname{lcm}(a,b)$ for distinct positive odd $a,b$. If $z^a$ is conjugate to $z^b$, the normalized degree $n/g$ is at most $L^{w-2}$. For conjugacy to $z^{-b}$ the bound is $(2L)^{w-2}$. [Proof](results.pdf#page=321) · [Lean proof of the order implications](GF2Sparse/PowerOrbitBounds.lean)

- **In every prime degree $n\ge13$, an irreducible binary polynomial with at most five terms has root order greater than $300n+1$.** The smallest order across these degrees is 8,191, attained by $X^{13}+X^5+X^2+X+1$. When $2^n-1=sP$ with $P$ prime and $s\le300n+1$, the full power of $P$ in the group order divides every such root order. [Initial sieve and small-degree exceptions](results.pdf#page=319) · [Extension to 300 and exact trace computation](results.pdf#page=425)

- **In odd degree above one, the cube of a sparse irreducible root can be conjugate to the root or its inverse in exactly one family.** The exceptions are $X^{3d}+X^d+1$ and their reciprocals for $d=7^a$, $a\ge0$. In each case the cube is conjugate to the inverse. This gives an arithmetic exclusion for subgroups of any size and rules out order 12,189,337 in degree 26,731. [Proof](results.pdf#page=320) · [Cubing verifier](scripts/check_cubing_chains.py)

- **If the exponents lie in two short arithmetic progressions of the same step, the root order has a quadratic lower bound in the degree.** For an irreducible $X^n+X^{n-a}+X^{2a}+X^a+1$ with $\gcd(a,n)=1$, the order is at least $5n^2/16$. In degrees 28,759 and 28,771 this already excludes the subgroup of order 226,160,777 and 104,726,441, respectively. [Proof for general progressions](results.pdf#page=318) · [Support verifier](scripts/check_exponent_spans.py) · [Lean proof for common exponent divisors](GF2Sparse/SparseOrderBounds.lean)

- **In every degree $n=7q^b$ with $q>7$ prime and $b\ge1$, three exponents among seven equally spaced positions force a full-degree prime power in the root order of an irreducible pentanomial.** This means that $h$ divides the root order and $n$ is the first positive integer with $2^n\equiv1\pmod h$. One can take $h$ prime unless $q=127$. When $\Phi_n(2)$ is prime, checking the two norms in degrees $n/7$ and $n/q$ settles primitivity. [Proof and sharp example](results.pdf#page=316) · [Finite verifier](scripts/check_seven_position_orders.py)

- **More than 36.2101% of degrees admit no primitive trinomial.** Irreducible trinomials are impossible in more than 36.0048% of all degrees and 48.3303% of prime degrees, measured by lower asymptotic density. For more than 30.5129% of primes $p$, every degree $p,p^3,p^5,\ldots$ has no irreducible trinomial. [Proof](results.pdf#page=435) · [Exact density replay](scripts/check_trinomial_density_extensions.py) · [Field counts through degree 34](data/trinomial-residue-counts-34.json.gz) · [Lean proof for dilations](GF2Sparse/Dilation.lean)

- **In degrees 28,759 and 28,771, every irreducible polynomial with fewer than 14,105 terms has an explicit prime of more than 8,600 digits in its root order.** The prime is $(2^{28759}-1)/226160777$ or $(2^{28771}-1)/104726441$, respectively. In either degree a single further power test decides primitivity. The weight cutoff is sharp in both. [Proof](results.pdf#page=314) · [Weight distributions](data/cyclotomic-weight-spectra.json) · [Verifier](scripts/check_cyclotomic_weights.py)

- **A primitive pentanomial in degree 33,511 is $X^{33511}+X^{32291}+X^{2440}+X^{1220}+1$.** Its root has order $2^{33511}-1$. We verified all 27 prime-index powers and the primality of every factor, including a 9,124-digit prime. The two primitive trinomials up to reciprocity have taps 1,318 and 1,920. All integer certificates are stored in the repository. [Proof](results.pdf#page=310) · [Order factorization](data/mers-project-large-orders.json) · [Primality certificates](data/mers-project-primality)

- **The census gives the minimum primitive weight in all 83 selected degrees from 3,537 through 41,521.** Forty-two admit primitive trinomials and 41 require pentanomials. In degree 35,737 the pentanomial with interior exponents 6,883, 14,427 and 21,310 attains the minimum. In degree 32,531 the minimum is attained by $X^{32531}+X^{29001}+X^{7060}+X^{3530}+1$. In degree 28,759 the two primitive trinomial taps up to reciprocity are 8,526 and 13,192. A primitive pentanomial there has interior exponents 468, 936 and 28,291. Five terms are necessary in degree 28,381, where the pentanomial with interior exponents 5,690, 11,380 and 22,691 is primitive. In degree 41,263 the three primitive trinomial taps up to reciprocity are 3,505, 8,787 and 13,968. A primitive pentanomial there has interior exponents 3,313, 6,626 and 37,950. These include degrees 25,243, 25,933 and 28,771, with interior exponents $(1330,2660,23913)$, $(4453,8906,21480)$ and $(407,814,28364)$, respectively. In degree 35,339 a primitive pentanomial is $X^{35339}+X^{33821}+X^{3036}+X^{1518}+1$. In degree 17,683 a primitive pentanomial has interior exponents 2,170, 4,340 and 15,513. In degree 17,698 both $X^{17698}+X^{511}+1$ and the pentanomial with interior exponents 783, 1,566 and 16,915 are primitive. [First 63 witnesses](data/mers-project-sparse-orders.json) · [Twenty larger witnesses](data/mers-project-large-orders.json) · [Degree 32,531 proof](results.pdf#page=347) · [Census proof](results.pdf#page=307)

- **All 530,119 trinomial reciprocal classes in the 83 selected Mers Project degrees are classified.** Exactly 136 are irreducible. Of those, 128 are primitive and eight have smaller order. In degree 41,521 all four irreducible pairs are primitive, with taps 1,866, 2,034, 4,102 and 13,716. The pentanomial with interior exponents 6,931, 13,862 and 34,590 is also primitive. Degrees 32,531 and 35,737 admit no irreducible trinomial. [Census](data/mers-project-trinomial-census.csv) · [Degree 35,737 certificate](results.pdf#page=310) · [Census proof](results.pdf#page=341) · [Degree 41,521 certificate](results.pdf#page=348)

- **Eight irreducible trinomial pairs in the census have smaller order than the field group.** In degree 29,473 the five primitive trinomial taps up to reciprocity are 1,879, 1,953, 5,404, 7,459 and 14,563. A primitive pentanomial there has interior exponents 5,476, 10,952 and 23,997. Degree 26,903 has one primitive pair with tap 7,044. In degree 4,809 the only irreducible taps are 91 and 931. Their roots have order $7(2^{687}-1)$. A primitive pentanomial has interior exponents 746, 1,119 and 3,690. [Complete tap lists](data/mers-project-trinomial-census.csv) · [Six smaller-degree exceptions](results.pdf#page=308) · [Two degree-33,511 exceptions](results.pdf#page=313)

- **In degrees 1,331, 3,993 and 6,655, 21 pentanomial pairs have root index one or greater than 182,931,247,071,233.** Three examples have interior exponents $(1,2,289)$, $(1,2,83)$ and $(1,2,1719)$, respectively. The first two primitivity checks reduce to the same 250-digit composite order in degree 1,331. The third also has a 1,427-digit composite to resolve. All 665 trinomial pairs in degree 1,331 are reducible, so a witness there requires five terms. [Order bounds and remaining tests](results.pdf#page=306) · [Polynomials and factors](data/degree-1331-order-projections.json) · [Verifier](scripts/check_1331_order_projections.py)

- **For an irreducible trinomial $X^n+X^k+1$, the degree and tap determine exactly which pairs of subfields can supply its root.** For distinct primes $p,q\mid n$, a root is a product from the subfields of degrees $n/p,n/q$ exactly when $\gcd(k,pq,2^{n/(pq)}-1)>1$. The criterion for arbitrary pairs uses only divisors of $n$. Direct powering agrees on all 2,327 pairs tested through degree 384. [Proof](results.pdf#page=301) · [Lean](GF2Sparse/SubfieldProducts.lean) · [Verifier](scripts/check_trinomial_subfield_pairs.py)

- **In every degree $n=3q^b$ with prime $q>3$, a three-term arithmetic progression in an irreducible pentanomial forces a prime-power divisor of its root order with binary multiplicative degree $n$.** The conclusion also holds in every degree $n=5q^b$ with prime $q>5$ for any three of five equally spaced positions. Outside $(p,q)=(3,7),(5,31)$ the divisor can be taken prime. The quadratic-residue code bound rules out the remaining class $q^b\equiv11\pmod{12}$. [Proof](results.pdf#page=300) · [Exact coefficient verifier](scripts/check_relative_fourier_minors.py)

- **For every fixed odd prime power $m=p^a$, all sufficiently large powers $q^b$ admit an exact subfield test.** Let $q>p$ be prime and $2q^b+1>(6m-5)^9$. An irreducible pentanomial of degree $n=mq^b$ containing three of $p$ equally spaced positions has a root in the product of the maximal subfields exactly when its exponents have a common divisor greater than one and $q\mid 2^{m/p}-1$. Every other such root has a prime power of binary multiplicative degree $n$ in its order. [Classification and example](results.pdf#page=304) · [Determinant argument](results.pdf#page=298) · [Four unrestricted columns](results.pdf#page=303)

- **In degree 17,029, the least weight of an irreducible that can miss the 5,118-digit prime in the field order is exactly 8,279.** Exactly two of the 24,598 irreducibles in the exceptional subgroup attain this weight. The minimum primitive weight is five, with witness $X^{17029}+X^{560}+X^2+X+1$. [Complete distribution and proof](results.pdf#page=296) · [Weight spectra](data/cyclotomic-weight-spectra.json) · [Order certificate](data/cyclotomic-order-witnesses.json)

- **Five terms are necessary in degrees 3,837, 5,509 and 8,371. Three suffice in degrees 5,785, 7,673, 20,591, 23,479 and 32,551.** In degree 7,673 the unique primitive trinomial up to reciprocation is $X^{7673}+X^{120}+1$. The eight primitive trinomial taps in the three highest degrees are listed in the research note. Each degree also has an explicit primitive pentanomial. [Witnesses and complete order factorizations](data/cyclotomic-order-witnesses.json) · [First five degrees](results.pdf#page=292) · [Three higher degrees](results.pdf#page=297)

- **All eight irreducible trinomial pairs in degree 3,073 pass the five known prime-index tests.** Their powers give 23 distinct pentanomial pairs with the same respective orders. Each root index is one or exceeds ten billion. For tap 1,023 a rational parametrization yields 9,145,564 split norm circles at $q=1024$. The 791-digit cofactor is composite, and full primitivity remains open. [Proof and tap list](results.pdf#page=293) · [Order verifier](scripts/check_3073_trinomials.py) · [Circle census](scripts/count_3073_circles.cpp)

- **An explicit periodic test for the same subfield obstruction also works in degrees $p^a q^b$ for every fixed $a$.** For $a=1$, every positive multiple $b$ of $\mathrm{lcm}_{3\le r\le p,\ r\text{ prime}}(r-1)$ works for all $q>p$, regardless of the size of $q^b$. [Proof](results.pdf#page=290) · [Congruence verifier](scripts/check_relative_progressions.py) · [Lean](GF2Sparse/ScalarOrderBound.lean)

- **In degrees 4,167, 6,925, 9,583 and 12,231 every irreducible pentanomial containing a three-term progression has a certified large prime in its root order.** Primitivity then reduces to testing the two maximal-subfield norms. For the explicit examples at 6,925 and 12,231 the root orders have certified divisors of 1,840 and 2,936 digits. Each remaining index is one or exceeds ten billion. The data reduce the two remaining order tests to explicit fields of degrees 1,385 and 4,077. [Proof and polynomials](results.pdf#page=288) · [Cofactors](data/relative-progression-witnesses.json) · [Verifier](scripts/check_relative_progression_witnesses.py)

- **For odd degrees with two distinct prime factors through 20,000, progression pentanomials that split into maximal subfields are classified.** Write $n=p^a q^b$ with $p<q$. An irreducible pentanomial containing a three-term progression has a split root exactly when its exponents share a divisor and $q$ divides $2^{n/(pq)}-1$. Testing the progression step and the difference of the other two exponents settles 3,235 of the 4,090 nonsquarefree degrees of this form through 100,000 directly. For all 562 nonsquarefree degrees through 10,000 the rule extends to any three of $p$ equally spaced positions. [Proof](results.pdf#page=286) · [Short triples and the two-power test](results.pdf#page=289) · [Degree sieve and census](scripts/check_relative_progressions.py)

- **Nine more degrees have certified minimum primitive weights.** Five terms are necessary in degrees 4,205, 5,325, 10,192, 17,917 and 24,853. In those degrees, $X^n+X^t+X^2+X+1$ is primitive for $t=216,1169,3159,1961,5045$, respectively. Three terms suffice in degrees 4,167, 7,135, 13,489 and 24,263, where 8,430 is the unique primitive trinomial tap up to reciprocity. Every trinomial tap up to reciprocity was checked. [Witnesses and factorizations](data/composite-order-witnesses.json) · [Proof and trinomial taps](results.pdf#page=285) · [Verifier](scripts/check_composite_orders.py)

- **Three exponents in arithmetic progression rule out every coprime-degree subfield split unless the degree is 2 modulo 4.** Every exception is $H_T(X^{3^a})$, where $T$ is an irreducible trinomial of odd degree $m$, $H_T$ is its quadratic twist, and $\gcd(3^a,m)=1$. Its exact root order is $3^{a+1}$ times the source order. This excludes all progression cases in degree 2,458. The step is arbitrary. In odd degree the same holds for $t,t+d,t+2^k d$ when $k$ is coprime to the degree. Three consecutive exponents also force a full-degree order component in every degree $p^a q^b$ for distinct odd primes, even when the two maximal subfields intersect. Explicit primitive examples include $X^{3375}+X^{491}+X^2+X+1$ and $X^{1233}+X^{43}+X^2+X+1$. [Proof](results.pdf#page=281) · [Classification for arbitrary exponent gcd](results.pdf#page=284) · [Order checks](scripts/check_progression_scalar_orders.py)

- **Three exponents inside any seven equally spaced positions exclude a coprime-degree subfield split in every odd degree.** The window grows to 23 positions when the degree is coprime to 6. More generally, for normalized support and three scaled positions $0,m,W$ whose differences are coprime to $2^n-1$, a split requires $5n<12W^3$. In odd semiprime degree these exclusions force a full-degree prime-power component. One primitive example is $X^{3415}+X^{36}+X^{27}+X^{18}+1$. [Proof of the three-position bound](results.pdf#page=283) · [Witness and gap tests](results.pdf#page=280)

- **For every prime $7\le p\le 10{,}000$ and every prime $q>p$, a sparse irreducible of degree $pq$ has a prime-power divisor of its root order with binary multiplicative degree $pq$.** The larger prime has no cutoff. An obstruction would require an additive pair in a subgroup of prime order between $3p^2/4$ and $12p^2/5$. Of the 96 candidate orders for odd $p$ through 10,000, only $7$ and $31$ allow a pair, at $p=3$ and $5$. For every larger composite partner coprime to $p$, the corresponding two-subfield product is also excluded when the support has gcd one. The theorem covers every Mersenne prime exponent $p\ge7$. [Counting proof](results.pdf#page=271) · [Exact finite test](scripts/check_scalar_order_bound.py)

- **For every coprime pair $13\le i\le1000$ and $j>i$, no root of a sparse irreducible of degree $ij$ with support of gcd one belongs to the product of those two subfields.** Checking 12,780 possible scalar orders leaves eight smaller degrees through 1,000 where a split still needs investigation, namely 2, 3, 4, 5, 6, 8, 9 and 12. When the degree is coprime to 30, descent removes the support-gcd restriction. Every coprime partition is thereby excluded through degree one million for degrees coprime to 30. A separate exhaustive check excludes every coprime split in every odd degree through 2,048, covering 6,226,592,338 possible supports. [Per-case counts](data/odd-scalar-splits-2048.csv) · [Proof and exact subgroup counts](results.pdf#page=277) · [Reproduce the calculation](scripts/check_coprime_scalar_orders.py)

- **The quadratic bound on the smaller component also holds when either subfield degree is even.** For coprime degrees $i,j>1$ and support of gcd one, a split root forces $3i^2/4\le A<12i^2/5$ on its plane side and $9i\le4j$, with the sole exception to the degree ratio at $(i,j)=(2,3)$. The exceptional pentanomials have root order 21. The same proof identifies two dyadic lifts with exact orders, including $3(2^{2047}-1)$ in degree 4,094 and $15(2^{22327}-1)$ in degree 89,308. [Proof](results.pdf#page=276) · [Lean arithmetic and outer-polynomial obstruction](GF2Sparse/ScalarOrderBound.lean)

- **The unique degree-3,415 trinomial up to reciprocal is primitive, with tap 1,272.** Its third, fifth and seventh powers give three primitive pentanomials. Across degrees 3,415, 5,403, 7,617, 12,365 and 13,045, an exhaustive test excludes all 8,650,503,360 possible split supports. Every sparse irreducible in these degrees carries a certified prime of 821, 1,084, 1,528, 2,977 and 3,141 digits, respectively. In the last four degrees the displayed pentanomials pass every known prime-index test, with one unresolved subfield cofactor in each degree. [Proof and orders](results.pdf#page=274) · [Certificates and supports](data/scalar-pair-products.json) · [Verifier](scripts/check_scalar_product_orders.py)

- **Degree 2,458 has 40 certified field generators in one quaternary projective orbit.** The other 20 elements have index three. The lightest primitive polynomial in this orbit has 1,161 terms. The pentanomial with taps 910, 971 and 1,229 passes all eight known prime tests. Its remaining index equals that of its norm in degree 1,229. [Order proof](results.pdf#page=273) · [Reproduce the field checks](scripts/check_2458_projective_orders.py)

- **Degree 22,327 has a primitive trinomial with tap 2445 and a primitive pentanomial with taps 815, 1630 and 2445.** Exactly 53 of the first 22,327 powers of a trinomial root have sparse minimal polynomial. Their odd exponent parts are 1, 3, 5 and 7. Every sparse irreducible in this degree has a 6,616-digit prime in its root order. [Proof and four primitive pentanomials](results.pdf#page=270) · [Certificates](data/semiprime-scalar-norms.json)

- **In ten semiprime degrees, a certified large prime divides every sparse irreducible root order.** The minimum primitive weight is five in degrees 1,727, 1,781, 5,053, 11,581 and 14,971, and three in 2,353, 3,817, 8,033, 10,967 and 14,263. In degree 14,971 the only possible scalar order leads to 120,050 supports. The largest relevant polynomial gcd has degree 16, excluding a required degree-1,361 factor. [Eight degrees and tap lists](results.pdf#page=268) · [Degrees 5,053 and 14,263](results.pdf#page=266) · [Norm records and primality certificate sources](data/semiprime-scalar-norms.json) · [Pair census](scripts/check_scalar_pairs.cpp)

- **Four nearby exponents restrict root orders in every degree.** If the support has gcd one, four exponents span $T$, and $4T<3s^2$ for the smallest prime $s$ dividing the degree, a root cannot be a product from two coprime proper subfields whose degrees multiply to the full degree. In degree $pq$ this forces a full-degree prime power for arbitrarily separated primes. A separate norm-one argument in degree $2kd$ forces every support exponent to be divisible by $k$. [Proofs and hypotheses](results.pdf#page=267) · [Lean lemmas](GF2Sparse/SubfieldProducts.lean)

- **Every sparse irreducible of degree $pq$ has a full-degree prime-power factor in its root order whenever $4q\le9p$.** This holds for all odd primes $p<q$. In a hypothetical product of proper subfield elements, a class pattern of $3,1,1$ makes the polynomial vanish in a proper subfield. The remaining pattern forces the smaller component order to lie between $3p^2/4$ and $pq/3$. [Proof and norm criterion](results.pdf#page=264) · [Lean tensor argument](GF2Sparse/SubfieldProducts.lean)

- **Every sparse irreducible in degrees 1,637, 3,359 and 4,243 has a large certified prime in its root order.** The conclusion holds for all six binary fractional linear images of its root at weights below 733, 1,649 and 2,029, respectively. For the root itself the exact thresholds are 737, 1,683 and 2,029. The census multiplies all exceptional factors and their translates to verify both lists. [Proof](results.pdf#page=263) · [Weight distributions](data/cyclotomic-weight-spectra.json) · [Verifier](scripts/check_cyclotomic_weights.py)

- **Thirteen additional composite degrees have certified primitive pentanomials.** In degree $16{,}129=127^2$, the only primitive trinomial taps up to reciprocity are 79 and 7,575. The minimum weight is also three in degrees 3,481 and 4,913, and five in the other ten, including 15,856. In degree 3,481 a 1,031-digit prime divides the root order of every irreducible, so primitivity reduces to a norm test in degree 59. [Lean proof of the norm criterion](GF2Sparse/PartialOrder.lean) · [Witnesses and order factorizations](data/composite-order-witnesses.json) · [ECPP archive](data/composite-order-prime-certificates.json.gz) · [Degree-16,129 certificate](data/degree-16129-primality.cert.gz) · [Proof](results.pdf#page=260)

- **For $k=141$ and $191$, the prime $2^k+5$ divides the root order of the degree-$2^k+4$ pentanomial exactly once. The exact powers of three in those orders are 9 and 243.** The conductor-prime test uses binary quadratic forms and agrees with direct powering at all 125 eligible primes through 2,053. The powers of three follow unconditionally from two certified imaginary quadratic class numbers. [Conductor-prime proof](results.pdf#page=253) · [Powers of three](results.pdf#page=257) · [Class-number verifier](scripts/check_twisted_three_class.py)

- **A ray class group gives a full-order criterion for the twisted cyclotomic family.** For a prime $p\ge5$ with $-2$ primitive modulo $p$, choose $2^j\equiv\pm3\bmod p$. A root of $D_p$ is primitive exactly when $\gcd(2^{(p-1)/2}-1,2^j-3)=1$ and Frobenius minus two maps the ordinary ray class group modulo two of $\mathbb Q(\zeta_{3p})^+$ onto itself. Individual primes can be tested in smaller subfields. A cubic field detects the factor seven in the root-order index of the degree-2,052 pentanomial. Direct powering agrees in 325 root tests and 195 Gauss period tests across 253 ray groups. [Proof](results.pdf#page=247) · [Certified computations](scripts/check_twisted_ray.py)

- **The minimum weight in degree 3,927 is three.** Of the 1,963 reciprocal pairs of trinomials, ten are irreducible and five are primitive. The smallest tap giving full order is 367. Cubing the five primitive trinomial roots gives five pentanomial pairs, and $X^{3927}+X^{113}+X^{101}+X^{12}+1$ is another primitive pentanomial. The order tests use all 29 prime divisors of $2^{3927}-1$. [Proof and exact orders](results.pdf#page=245) · [Reproduce the certificates](scripts/check_3927_thirds.py)

- **Lean certifies five-term irreducibles in degrees $2^{141}+4$ and $2^{191}+4$.** For odd $k\ge3$, the polynomial $X^{2^k+4}+X^{2^k+1}+X^{2^k}+X^5+1$ is irreducible exactly when $2^k+5$ is prime and $-2$ has full order modulo that prime. At $k=191$ the base-two logarithm of its root order is at least $137227202865029797602485611882$ by counting products of conjugates in two subgroups. The full multiplicative orders of these two roots remain open. Across $20<n\le 2^{191}+4$, just five candidates up to reciprocity remain for a primitive polynomial of weight at most five with a nonidentity binary projective symmetry of its roots. [Irreducibility proof](results.pdf#page=241) · [Order bound](results.pdf#page=255) · [Lean certificates](GF2Sparse/TwistedCyclotomic.lean) · [Reproduce the order and factor checks](scripts/check_translation_lift_orders.py)

- **Two imaginary quadratic forms test whether a twisted cyclotomic root is a cube.** For $p\equiv5\pmod8$ with two primitive modulo $p$, let $h=h(-3p)$ and let $t$ be the order of the prime above two. Three divides the root-order index exactly when $3\mid h/t$ or the lifted form of discriminant $-27p$ becomes principal after raising it to $t$. The test agrees with the real quadratic class number at all 2,399 primes congruent to five modulo eight through 100,000. In the five-term family, every odd exponent strictly between 191 and 16,541 gives a reducible polynomial. [Imaginary quadratic test](results.pdf#page=261) · [Real quadratic criterion](results.pdf#page=244) · [Excluded exponents](results.pdf#page=246) · [Verifier](scripts/check_twisted_cubic.py)

- **The minimum weight is five in ten additional prime degrees and three in seven others.** One example is $X^{4507}+X^{4313}+X^{388}+X^{194}+1$. The search checked all 35,566 reciprocal classes of trinomials in the seventeen degrees from 3467 to 5087. Exactly fifteen classes are irreducible, and all fifteen are primitive. Each of the seventeen degrees also has a certified pentanomial. [Five-term witnesses](data/complementary-prime-degrees-3467-5087.csv) · [Trinomial census](data/prime-degree-trinomial-census.csv) · [Proof](results.pdf#page=236)
- **Quadratic rational maps of optimal normal basis generators give two further degrees, 23 and 30.** The same map $(T+1)/T^2$ produces primitive pentanomials in both. Across all 24 quadratic maps, the only target degrees above one admitting a primitive polynomial with at most five terms are 2, 3, 4, 5, 6, 9, 11, 23 and 30. For any fixed rational map the paper gives a finite procedure to decide which period indices meet a prescribed term bound. [Proof](results.pdf#page=239) · [Exhaustive verifier](scripts/check_quadratic_period_images.py) · [Lean witnesses](GF2Sparse/GaussPeriodWeights.lean)
- **Optimal normal bases yield primitive polynomials with at most five terms only in degrees 2, 3, 4, 5, 6, 9 and 11 among degrees above one.** This includes all six binary fractional linear changes of a basis generator. For any five-term irreducible of prime degree $n\ge13$, writing a projective image of its root as $z+z^{-1}$ requires $z$ to have order at least $6n+1$. The proof gives a sharp coefficient bound for the full sequence of reciprocal period polynomials. [Proof](results.pdf#page=237) · [Lean weight bound](GF2Sparse/GaussPeriodWeights.lean) · [Finite classification](scripts/check_gauss_period_weights.py)
- **The minimum weight in degree 216,091 is five.** The polynomial $X^{216091}+X^{68}+X^{26}+X^{13}+1$ is primitive. A second primitive pentanomial is $X^{216091}+X^{130}+X^{10}+X^3+1$. Lucas–Lehmer and full polynomial powering certify both orders. With the earlier results, the five-term bound now holds at all of the first 33 Mersenne prime exponents, through 859,433. The last two degrees use published primitive trinomial seeds. [Witnesses](data/mersenne-exponent-prefix.json) · [Verification](scripts/check_large_circle_orders.py) · [Proof](results.pdf#page=233)
- **Powers of the 32 almost primitive trinomials tabulated by Brent and Zimmermann give five-term images only in degrees 8 and 13.** This checks every power through the source factor degree and all six binary fractional linear transformations, including at degrees 216,091, 1,257,787 and 2,976,221. A general bound shows that for a trinomial with a cofactor of degree $\delta$, the degree-$n$ factor after taking an odd power $m$ still has at least $\lceil(n+\delta)/(m\delta)\rceil$ terms. [Proof](results.pdf#page=234) · [Source cases and counts](data/almost-trinomial-power-windows.csv) · [Verifier](scripts/check_almost_trinomial_powers.py)
- **There are 242 explicit primitive pentanomials in thirteen large degrees from 110,503 to 74,207,281.** They exhaust the five-term minimal polynomials obtained by raising primitive trinomial roots to powers through the degree in those thirteen cases. One example is $X^{74207281}+X^{9999621}+X^{9411408}+X^{588213}+1$. The seven positive trinomial seeds and all 121,268 other reciprocal pairs in degrees 110,503 and 132,049 were independently checked. The larger cases use published trinomial searches. [242 witnesses](data/large-mersenne-sampled-pentanomials.csv) · [Proof](results.pdf#page=232) · [Lean transfer](GF2Sparse/LargeTrinomialSamples.lean) · [Published seed certificates](https://maths-people.anu.edu.au/brent/trinom.html)
- **A second degree-4112 family gives 4,208,864 primitive elements, and every full-degree member has at least 97 terms in its binary minimal polynomial.** These are the translates of $y^j+y^{-j}$ by the 65,536 constants. A circle or line reduces each quadratic order calculation to known logarithms. Across all 4,080 constant orbits the leading 257 binary coefficients contain at least 96 ones. [Reduction and weight proof](results.pdf#page=231) · [Census and weight checker](scripts/check_4112_trace_translates.py)
- **In degree 4112, exact order tests certify 8,392,592 primitive elements among 16,777,216 binomials in the torsion coordinate.** Of the whole family, 16,711,168 generate the component of order equal to the remaining 539-digit cofactor. The 2,048 stored logarithms also determine this component for every product or quotient of the binomials. Their binary minimal polynomials have at least seven terms whenever they are primitive. [Logarithms](data/degree-4112-binomial-logs.csv.gz) · [Power verifier](scripts/check_4112_binomials.py) · [Reconstruction](scripts/solve_4112_binomials.py)
- **The degree-4112 five-term candidate now has an explicit logarithm descent.** Its root is encoded in the same field as the certified primitive polynomial. Multiplication by a subfield element leaves its unresolved order component unchanged and gives a polynomial of relative degree 129. Fifty-one verified identities reduce the remaining logarithms to 568 factors of relative degrees two through nine. The checker exports individual factors and verifies contributed logarithms by direct powering. [Field coordinates and factorizations](data/degree-4112-subfield-descent.json) · [Direct checker](scripts/check_4112_descent.py)
- **Degree 4112 has a certified eleven-term primitive polynomial and a five-term candidate with a 2,322-bit proven order divisor.** The eleven-term polynomial is $P(X^{257}+X)$ for $P(T)=T^{16}+T^6+T^4+T+1$. Its full order follows from 129 directly verified power identities and four small-prime tests. The pentanomial $X^{4112}+X^{23}+X^{12}+X+1$ passes all 23 known prime-index tests. One scalar modulo a 539-digit cofactor would finish its certificate. Eleven terms is the exact minimum for a primitive root with projective 256th-power Frobenius over the field of 65,536 elements. [Full-order proof](results.pdf#page=227) · [Pentanomial reduction](results.pdf#page=228) · [Sharp eleven-term lower bound](projective-eleven-terms.tex) · [129 exponents](data/degree-4112-projective-logs.csv.gz) · [Five-term target](data/degree-4112-pentanomial-target.json)
- **Twenty more degrees between 3464 and 4032 have certified primitive pentanomials.** For example, $X^{4032}+X^{2955}+X^{1077}+X^{92}+1$ has order $2^{4032}-1$ at each root. Together with the earlier certificates this covers at least 2,655 of the first 10,351 positive degrees. All five additions are multiples of eight, where Swan’s theorem rules out trinomials. The twenty certificates check 869 prime-index powers. [Witnesses](data/complementary-width-cyclotomic.csv) · [Complete order factors](data/mersenne-complementary-cyclotomic.json) · [Primality certificates](data/mersenne-cyclotomic-prime-certificates.json.gz)
- **Sixty-nine additional composite degrees have certified primitive pentanomials, up to degree 10,351.** The largest is $X^{10351}+X^{9810}+X^{1082}+X^{541}+1$. The table includes 9583, 9757 and 9985. Together with earlier witnesses it covers at least 2,635 of the first 10,351 positive degrees. [Witnesses](data/complementary-width-extra.csv) · [Complete factorizations](data/mersenne-complementary-width-extra.json) · [Primality certificates](data/mersenne-complementary-width-prime-certificates.json.gz) · [Verification](results.pdf#page=225)
- **Every fixed bound on the spacing of the three interior terms eventually fails, even after rescaling by any unit modulo the degree.** In infinitely many degrees, any primitive five-term witness needs a span of at least a constant times $\sqrt{\log n}$ under every such rescaling. Every multiple of 21,853,877,362,864,135,364,080,305 excludes all complementary shapes of normalized width at most 18. [Proof](results.pdf#page=226) · [Lean factor theorem](GF2Sparse/AffineTapSpan.lean) · [Compute the exact moduli](scripts/check_affine_tap_span.py)
- **A normalized tap bound of 18 suffices for primitive pentanomials in 1,756 degrees.** This covers every degree from 5 through 1228 and every even degree from 1230 through 2292. Exactly two degrees, 1320 and 1380, need 18. Exhausting every smaller tap pair leaves just 3 and 10 irreducibles respectively, all of proper order. [Proof](results.pdf#page=224) · [First witness table](data/complementary-width-5-1228.csv) · [Even-degree table](data/complementary-width-1230-2292.csv) · [Sharpness check](scripts/check_complementary_width.py)
- **In degree 9583 a 2,406-digit prime divides the root order of every irreducible polynomial with quotient bound $K<37$.** Primitivity for this class reduces to two norm tests in degrees 259 and 1369. In degree 3415, the same argument forces an 821-digit prime and reduces the tests to degrees 5 and 683. The proof applies to arbitrary degrees with two suitable prime divisors. [General theorem](results.pdf#page=223) · [Norm certificates](data/two-subfield-norms.json) · [Norm checker](scripts/check_two_subfield_norms.py)
- **A formula in every sufficiently large degree gives five terms, an increasing factor cutoff and a nearly quadratic period.** For any $B\ge2$, put $L=\mathrm{lcm}_{1\le i\le B}(2^i-1)$. In every degree $n\ge64(L+1)$ the formula gives a squarefree pentanomial with an odd number of irreducible factors, each of degree greater than $B$, and period $H\ge1+n(n-1)/(14L+2)$. Taking $B\to\infty$ with $B=o(\sqrt{\log n})$ gives $n^{1-o(1)}$ distinct choices of period at least $n^{2-o(1)}$. Six members have certified full order, including $X^{4224}+X^8+X^3+X^2+1$. [Proof](results.pdf#page=222) · [Construct a candidate and replay the six certificates](scripts/check_uniform_period.py)
- **In every sufficiently large even degree $n$, a five-term polynomial passes the degree-16 factor sieve and has period $H\ge 1+n(n-1)/39$.** It is squarefree, has coprime exponents and has an odd number of irreducible factors. The constant 39 is sharp for the normalized tap bound used in the proof. If the candidate is irreducible in degree $2^h p^e$ with prime $p>39$ and $p\nmid 2^{2^{h-1}}+1$, its root order contains a prime of full binary degree. [Uniform construction and sharpness](results.pdf#page=220) · [Order consequence](results.pdf#page=221) · [Finite sieve](scripts/check_complementary_taps.py) · [Lean factor certificates](GF2Sparse/ReciprocalSieve.lean)
- **Three more degrees have explicit primitive pentanomials with complementary taps.** The degrees are 19,937, 21,701 and 23,209. Separate witnesses in degrees 5,234, 21,002 and 24,782 generate the entire subgroup of order $2^{n/2}+1$ after raising a root to $2^{n/2}-1$. Their remaining full-group indices divide specified cofactors. The verifier replays Lucas–Lehmer, integer primality certificates, irreducibility and the relevant order tests. [Six witnesses and proofs](results.pdf#page=219) · [Full-order supports](data/large-mersenne-complementary-taps.json) · [Relative-order certificates](data/large-quadratic-circle-orders.json) · [Verifier](scripts/check_large_circle_orders.py)
- **A 3,161-digit prime divides the root order of every irreducible trinomial and pentanomial in degree 21,002.** The prime is $(2^{10501}+1)/3$. More generally, for every prime $p>7$, the proof identifies exactly which irreducible pentanomials in degrees $2p$ and $4p$ can miss all primes of full binary degree. Every irreducible pentanomial with two interior taps summing to its degree passes this test. [Classification](results.pdf#page=217) · [Order consequence](results.pdf#page=218) · [Independent field checks](scripts/check_circle_power_degrees.py) · [Primality of the order divisor](https://arxiv.org/html/2605.18555v1#S4.SS3)
- **Logarithmic spacing suffices to pass the parity and small-factor tests in every sufficiently large even degree.** Some $X^n+X^{n-b}+X^a+X^b+1$ with even $b=O(\log n)$ has coprime exponents, an odd number of factors and no factor of degree at most 16. Along an infinite sequence of degrees, even spacing of order $\log n$ is already necessary to pass these tests through degree four. For degrees divisible by eight, a positive fraction of the candidate pairs pass through degree 16. The proof leaves irreducibility and full order open. [Proof and finite calculation](results.pdf#page=215) · [Reproduce the 49,152 cases](scripts/check_complementary_taps.py) · [Lean divisibility lemmas](GF2Sparse/ReciprocalSieve.lean)
- **The factor-parity test has an exact solution for all even complementary taps.** In degree $n$ divisible by eight, the number of reciprocal pairs with coprime exponents that pass the test is asymptotic to $\varphi(n/2)\log(n/2)$. A formula lists them directly. Of the first 286 multiples of eight, exactly 268 have a primitive member with even spacing. The other 18 all have a certified example with odd spacing. [Discriminant proof](results.pdf#page=213) · [Candidate list and count](results.pdf#page=214) · [Witnesses](data/symmetric-witnesses-multiples-of-eight-through-2288.csv) · [Census checker](scripts/check_complementary_taps.py)
- **Thirteen tap spacings suffice in 1,756 degrees, and degree 2040 needs the thirteenth.** Every degree from 5 through 1228 and every even degree from 1230 through 2292 has a certified primitive $X^n+X^{n-b}+X^a+X^b+1$ with $b\le13$. In 1,113 of the archived witnesses $b=1$. In degree 2040, all eleven irreducibles with $b\le12$ and coprime exponents have proper order, while $X^{2040}+X^{2027}+X^{13}+X^8+1$ is primitive. [Degrees 5–1228](data/symmetric-witnesses-5-1228.csv) · [Even degrees 1230–2292](data/symmetric-witnesses-1230-2292.csv) · [Exhaustive check](scripts/check_complementary_taps.py)
- **Five additional degrees have certified primitive pentanomials with complementary taps.** The degrees are 7854, 8680, 8712, 8840 and 9576. In the largest, $X^{9576}+X^{9566}+X^{4555}+X^{10}+1$ has order $2^{9576}-1$ at each root. NTL found the examples and FLINT independently checked all five full orders. The repository now covers at least 2,564 of the first 9,576 degrees. [Five witnesses](data/symmetric-witnesses-above-7560.csv) · [Order factors](data/mersenne-symmetric-above-7560.json) · [Verification](results.pdf#page=212)
- **Four fixed exponents suffice to pass the factor-parity test in every even degree $n\ge6$.** For $X^n+X^{n-2}+X^a+X^2+1$ the proof specifies exactly which odd $a$ give an odd number of irreducible factors. When $8\mid n$, only $a=n/2\pm1$ pass. Among the 1,500 multiples of eight through 12,000, this family gives primitive reciprocal pairs in exactly three degrees, 8, 112 and 1968. [All-even formula](results.pdf#page=211) · [Order checks and census](scripts/check_progression_factor_parity.py)
- **In every degree $n\ge12$ congruent to four modulo eight, all $n/2$ odd choices of $a$ make $X^n+X^{n-4}+X^a+X^4+1$ squarefree with an odd number of irreducible factors.** The general construction allows other fixed exponents and can simultaneously exclude every factor of any prescribed bounded degree on an infinite progression. Two verified primitive members have degrees 5964 and 6300. In every positive multiple of 2520, a primitive five-term binary polynomial must have at least six terms in each factor over $\mathbb F_4$. The degree-7560 example has 2,831 in each. [Parity theorem](results.pdf#page=209) · [Multiples of 2520](results.pdf#page=210) · [Verify the examples](scripts/check_progression_factor_parity.py)
- **In even degrees above 16, exactly two families can give a primitive binary polynomial and a factor over $\mathbb F_4$ both having at most five terms.** This cuts the search in each degree to a linear number of candidates. In degree 2458 only one of the 2,558 reciprocal classes is irreducible. The norm of its root down to degree 1229 has a minimal polynomial with 631 terms, ruling out this construction for a degree-1229 pentanomial. [Classification](results.pdf#page=207) · [Degree-1229 consequence](results.pdf#page=208) · [Exact enumeration](scripts/check_quaternary_norm_shapes.py)
- **In degree 1229, over 99.9% of the four-test survivors with at most 319 terms are primitive when their interior terms lie in any chosen window of 680 positions.** The bound holds for the ordinary count in each window, which has more than $2^{627}$ survivors. At a cutoff of 325 terms the failure fraction is below one in 100,000. The five-term case remains open. In every sufficiently large degree, a family with at most $0.219245n$ terms contains at least $2^{0.5438n}$ irreducibles and has primitive fraction at least $\varphi(2^n-1)/(2^n-1)-1/n^2$ among them. [Proof](results.pdf#page=197) · [Exact density bounds](scripts/check_1229_weight_density.py) · [Lean arithmetic](GF2Sparse/SelbergWeight.lean)
- **The $0.219245n$ weight bound still holds when a primitive root and its inverse must both generate normal bases.** In every sufficiently large degree, at least $2^{0.5438n}$ polynomials satisfy that weight bound with all six binary fractional linear images of a root primitive. Three specified images are normal, and all six are normal in even degree. Degree 44 is the first even degree above two where a five-term polynomial meets all six conditions of each kind. [Counting proof](results.pdf#page=193) · [Finite examples and checker](scripts/check_endpoint_normality.py)
- **In every degree congruent to 29 modulo 40, five terms cannot give an irreducible polynomial whose root and inverse both generate normal bases.** In degree 1229, exactly 1,203 irreducible pentanomials have a normal root and each passes the four known prime-index tests. Seven terms are necessary and sufficient for irreducibility with both normality properties. The example is $X^{1229}+X^{1228}+X^{12}+X^{11}+X^8+X+1$. Its full order is open. [Proof](results.pdf#page=192) · [Lean exclusion](GF2Sparse/Trinomial1229.lean) · [Independent checker](scripts/check_endpoint_normality.py)
- **Four primitive trinomials and eight primitive pentanomials in degree 2047.** The roots of $X^{2047}+X^{511}+1$ have order $2^{2047}-1$. A trace power gives $X^{2047}+X^3+1$, reciprocation gives two more trinomials, and cubes and fifth powers give eight pentanomials, including $X^{2047}+X^3+X^2+X+1$. The certificate uses 67,087 distinct polynomial logarithms. A CPU can verify the full order while leaving a 549-digit cofactor unfactored. [Proof](results.pdf#page=172) · [Twelve witnesses](data/degree-2047-sparse-witnesses.csv) · [CPU verification](#verify-degree-2047) · [Rank certificates](data/degree-2047-ore-rank.json) · [Lean algebra and arithmetic](GF2Sparse/OreCircle2047.lean)
- **The root order of an explicit five-term polynomial in degree $n=2^{84}+2$ exceeds $2^{10{,}134{,}308{,}948{,}149}$.** The polynomial is $X^n+X^{n-2}+X^3+X+1$. At degree 262,146 the same construction gives an irreducible pentanomial with root order above $2^{1387}$. Its proof encodes distinct field elements as quotients of elliptic functions of bounded degree. Across this family, whenever $4^k+3$ is prime with primitive root 2, the logarithm base two of the root order is at least $(2.7819-o(1))\sqrt n$. The exact 3-part is nine. Full order in the two displayed degrees remains open. [Counting proof](results.pdf#page=349) · [Exact integer counts](scripts/check_elliptic_quotient_counts.py) · [Lean arithmetic](GF2Sparse/EllipticPentanomial.lean) · [Fu–Li–Zuo](https://arxiv.org/abs/2611.34282)
- **The degree-4098 elliptic pentanomial passes all fourteen known prime-order tests.** Its root projects onto the full group of order $2^{2049}+1$, and its norm to degree 683 is primitive. Full order is equivalent to one explicit cubic-field element having order $(2^{1366}+2^{683}+1)/7$, a 411-digit composite. The cubic needs only arithmetic over the supplied degree-683 field. [Cubic and proof](results.pdf#page=181) · [Field polynomials and factors](data/degree-4098-elliptic-norm.json) · [Run the order checks](scripts/check_4098_elliptic_norm.py)
- **Six auxiliary degrees give a factorization-free primitivity test in every degree $n\ge24$.** Choose $d$ least with $n\le2^{d+1}+2$. For each $k$ from $2d-5$ through $2d$, retain the binary minimal polynomials of any 99.95% of the elements of $\mathbb F_{2^k}$. At any degree-$n$ element $a$, the values $P(a)$ of those polynomials generate the entire multiplicative group. Showing they are powers of a sparse root proves it primitive. With complete coverage, five auxiliary degrees suffice in odd degree and three in prime degree. [Six-degree proof](results.pdf#page=191) · [Three- and five-degree bounds](results.pdf#page=176) · [Exact checker](scripts/check_factor_field_index.py) · [Lean inequalities](GF2Sparse/FactorFieldIndex.lean)
- **Two constant fields give a linear index bound in every degree $n\ge24$.** Let $d$ be least with $n\le2^{d+1}+2$ and put $q=2^{d-1}$. For any degree-$n$ element $a$, the values $P(a)$ for irreducibles of degrees dividing $2d-2$ or $2d$ generate a subgroup of index at most $83q$. If those values are powers of a candidate root, at most six prime-index tests suffice in prime degree. In degree 1229 the list contains only 36,871. [Proof](results.pdf#page=175) · [Exact checker](scripts/check_factor_field_index.py) · [Lean arithmetic and sieve](GF2Sparse/FactorFieldIndex.lean)
- **A uniform order bound for sparse Ore lifts.** If a primitive binary seed has degree $s\ge40$, every root of its lift of degree $n=2^s-1$ has order greater than $2^{5\sqrt{n+1}}$. A three- or five-term seed gives a lift with the same number of terms. [Proof](results.pdf#page=168) · [Integer certificate](scripts/check_ore_uniform_order.py)
- **Explicit logarithms at roots of irreducible Ore lifts.** Logarithms in the seed field determine products of binary irreducibles with prescribed Frobenius annihilator. For each of two degree-2047 trinomials, Lean and direct powering verify 47 identities through factor degree 31, including 38 individual irreducibles. Counting reduced fractions through degree 1023 gives an order bound above $2^{218}$ for every primitive degree-11 seed. [Proof](results.pdf#page=167) · [Lean certificate](GF2Sparse/OreClassLogs2047.lean) · [Reproduce the logarithms and bounds](scripts/check_ore_logarithms.py)
- **Midpoint powers of primitive trinomials have an exact weight formula.** If one of $0,a,n$ is the midpoint of the other two modulo the odd part $m>1$ of the power, then for $m\le n$ the weight is two plus the $m$th term of Stern's diatomic sequence. For $m>n>7$ there are exactly two sparse images up to reciprocation. The degree-11 trinomial with tap 2 gives a primitive pentanomial at power 13, and the degree-28 trinomial with tap 3 gives one at power 31. [Proof](results.pdf#page=164) · [Lean trace and weight identities](GF2Sparse/SternPowers.lean) · [Check the finite enumeration](scripts/check_trinomial_decimations.py)
- **All powers up to the degree of a primitive trinomial are classified.** For degree $n>7$, strip powers of two from the exponent to obtain $m\le n$. The image is a trinomial for $m=1$. It has five terms precisely when $m=2^k+1$ and two source exponents agree modulo $m$, or when $m=5,7$ and the three distinct residues have a midpoint. Every other image has at least seven terms. At degree 153 all 612 root powers of the four primitive trinomials give exactly sixteen distinct primitive pentanomials. [Proof and exact count](results.pdf#page=160) · [Lean multiplicity and injectivity lemmas](GF2Sparse/TrinomialPowers.lean) · [Independent matrix check with --all-powers](scripts/check_trinomial_decimations.py)
- **In degree 153, four primitive trinomials give sixteen distinct primitive pentanomials.** More generally, in odd degree $n>11$, each divisor of $n$ of the form $2^k+1$ with $k\ge3$ gives one more distinct pentanomial per primitive trinomial, in addition to the third- and fifth-power images. Choosing several such divisors gives an explicit progression of degrees for any prescribed multiplier. [Counting theorem](results.pdf#page=158) · [Lean construction](GF2Sparse/TrinomialPowers.lean) · [Verify or explore a degree](scripts/check_trinomial_decimations.py)
- **Ten additional verified primitive pentanomials bring the total to at least 2,559 of the first 7,560 degrees.** In degree 7560, $X^{7560}+X^{121}+X^{107}+X^{14}+1$ has full order. The ten certificates use 664 distinct primes and 999 prime-index tests. [Witnesses](data/product-witnesses-4224-7560-extra.csv) · [Complete factorizations](data/mersenne-4224-7560-extra.json) · [Proof](results.pdf#page=209)
- **Every degree congruent to four modulo eight through 4580 has a verified primitive polynomial with at most five terms.** The new table gives 122 primitive pentanomials from degree 4100 through 5964, bringing the project total to at least 2,549 of the first 5,964 degrees. One example is $X^{5964}+X^{127}+X^{80}+X^{47}+1$. [Proof](results.pdf#page=199) · [122 witnesses](data/product-witnesses-4097-5964.csv) · [Full order factorizations](data/mersenne-4097-5964.json)
- **At least 2,425 of the first 4,096 degrees have a verified primitive polynomial with at most five terms.** The latest 81 degrees include every degree congruent to four modulo eight from 3460 through 4092, and degree 4096. Seroussi's $X^{4096}+X^{27}+X^{15}+X+1$ has full order and is the only irreducible pentanomial in that degree with all interior exponents at most 27. A second primitive example is $X^{4096}+X^{153}+X^{135}+X^{18}+1$. [Proof](results.pdf#page=189) · [81 product witnesses](data/product-witnesses-3457-4096.csv) · [Order factorizations](data/mersenne-3457-4096.json) · [Degree-4096 tap verifier](scripts/check_4096_small_taps.py) · [Previous 58 witnesses](data/product-witnesses-3201-3456.csv)
- **There is one family of primitive pentanomials whose roots can still have sparse seventh powers above degree 25.** Up to translation the exponents must be $0,2u,3u,4u,t$ with $7\mid u+2t$. This reduces degree 1229 to 176 supports and two irreducible sources. Across all primitive sources, three successive sparse polynomials can occur under seventh powering only through degree 10. The sharp cutoff for fifth powering is degree 13. In degrees divisible by seven above 14, even a single sparse seventh-power step is impossible for a primitive sparse source. [Proof and examples](results.pdf#page=155) · [Classify seventh powers or list one degree](scripts/check_seventh_power_supports.py)
- **Exactly 72 primitive pentanomials have a root whose fifth power still has a minimal polynomial with at most five terms.** The largest degree is 25, where the two sources are reciprocals. In every larger degree, among primitive trinomials and pentanomials only trinomials give a sparse fifth power. Their twenty-fifth powers have more than five terms. [Proof](results.pdf#page=154) · [Complete enumeration](scripts/check_fifth_power_chains.py) · [Lean certificate for degree 25](GF2Sparse/FifthImage.lean)
- **Every odd degree above seven has at least twice as many primitive pentanomials as primitive trinomials.** Cubing and fifth powering give disjoint sets. Seventh powering can add a third set, with an exact count from the source exponents modulo seven. The six primitive trinomials in degree 17 produce sixteen distinct primitive pentanomials. [Proof](results.pdf#page=152) · [Lean power formulas and a nine-term exception](GF2Sparse/TrinomialPowers.lean) · [Check the disjointness and small degrees](scripts/check_trinomial_decimations.py)
- **Four degree-1229 pentanomials have exactly the same root order.** If $r$ is a root of the polynomial with interior exponents $(166,249,332)$, then $r^7$ is a root of the one with exponents $(332,726,1089)$. These two polynomials and their reciprocals are irreducible. One verified logarithm gives their common index, which is still unknown. It also splits into six factor logarithms of degrees 5, 7, 9, 11, 19, and 21 over $\mathbb F_{2^{20}}$. Among all 639,166 irreducible pentanomials only the first and its reciprocal have a five-term seventh-power image. The same construction gives a proved primitive pair in degree 16. [Proof](results.pdf#page=151) · [Lean theorem](GF2Sparse/SeventhImage.lean) · [Degree-1229 certificate](GF2Sparse/SparseRootModels.lean) · [Census and logarithm task](scripts/check_1229_power_images.py)
- **A fixed Frobenius bidegree can cover only logarithmically many degrees through $X$.** This holds for primitive binary polynomials of every weight when their original terms are rewritten in a root coordinate and its Frobenius conjugate. For each fixed $\varepsilon>0$, the degrees permitting both variables to have degree at most $n^{1/2-\varepsilon}$ have density zero. Writing each exponent in base $2^s$ gives a side length below $2\sqrt n$ for every degree. [Proof](results.pdf#page=150) · [Lean proof of the area bound](GF2Sparse/FrobeniusBoxes.lean)
- **Exactly one reciprocal pair in degree 1229 admits an elliptic model of degree at most 20 for a root and its Frobenius power.** Among the four tested field sizes, $q=1024,2048$ both work for $X^{1229}+X^{819}+X^{683}+X^{136}+1$ and its reciprocal. The two functions have degrees 9 and 13 for $q=2048$. The same curve gives an explicit family with a proved primitive first member, $X^{77}+X^{51}+X^{43}+X^8+1$. The degree-1229 pair passes all four known prime-order tests. Seven explicit logarithms determine its remaining index. [Seven-logarithm certificate](data/degree-1229-elliptic-split-seven.json) · [Proof and classification](results.pdf#page=180) · [Reproduce the census](scripts/check_1229_frobenius_curves.py) · [Lean formulas and primitive degree 77](GF2Sparse/EllipticFrobenius.lean) · [Degree-1229 order checks](GF2Sparse/SparseRootModels.lean)
- **The rational parametrization used in degree 2047 faces a genus obstruction in degree 1229.** For all 639,166 irreducible pentanomials and $q=256,512,1024,2048$, a sparse root $r$ and $r^q$ cannot both be rational functions of one parameter of degrees at most 20 over constants of degree coprime to 1229. Exactly 75 pairs of a reciprocal representative and $q$ admit any relation in the $20$-by-$20$ square. Every resulting curve has positive genus. [Proof](results.pdf#page=177) · [Curve equations and point counts](data/degree-1229-frobenius-curves.json) · [Verifier](scripts/check_1229_frobenius_curves.py)
- **Exactly 24 degree-1229 pentanomials can fit their five terms in degree 12 in both a root coordinate and its Frobenius conjugate.** This is the smallest possible square, allowing any generator of the sparse root's subgroup. The smallest sum of the two degrees is 18. Only the pentanomial with taps $(3,410,822)$ and its reciprocal attain it. For the former, setting $z^5=r$ and $y=z^{2048}$ gives $zy^3+z^{14}y^2+z^2y+z^{15}+1=0$. The full order of $r$ remains open. [Proof](results.pdf#page=148) · [List the twelve reciprocal pairs](scripts/check_1229_frobenius_boxes.py) · [Lean identities and partial orders](GF2Sparse/SparseRootModels.lean)
- **4,856 specified logarithms would certify the degree-1229 Seroussi pentanomial.** The larger local divisor bound and a degree-18 factor in the folded identities reduce the earlier 4,944 inputs in the sparse root’s own coordinate. The verifier emits the smaller input list with `--local-floor --targets`. The checker accepts partial submissions and verifies both ordinary and projected logarithms. [Proof](results.pdf#page=148) · [Download the target masks](data/degree-1229-seroussi-direct-targets.csv) · [Verify the criterion or a submission](scripts/check_1229_direct_moment.py) · [Lean identities](GF2Sparse/Seroussi1229.lean)
- **A degree-five Frobenius map cannot act directly on a degree-1229 pentanomial root.** Across all 639,166 irreducible pentanomials, the only rational functions of degree at most five taking a root to a Frobenius conjugate are $T,T^2,T^4$. This also holds over finite constant fields of degree coprime to 1229. For the Seroussi and product pentanomials the least degree of a nonidentity separable map is exactly 205. [Proof](results.pdf#page=147) · [Reproduce the search](scripts/check_1229_sparse_frobenius.py) · [Download the support list](data/degree-1229-irreducible-supports.csv.gz)
- **Cubing can preserve sparse minimal polynomials for at most three consecutive iterates in odd degree above 11.** For a primitive root $r$, the minimal polynomials of $r,r^3,r^9$ all have at most five terms exactly when the first is a trinomial with two exponents equal modulo nine. The degree-23 trinomial $X^{23}+X^9+1$ gives weights 3, 5, 5, 7. Only twelve primitive pentanomials in all odd degrees have sparse third and ninth powers, four each in degrees 5, 7 and 11. [Proof](results.pdf#page=145) · [Reproduce the complete list](scripts/check_cubing_chains.py)
- **In every degree $n>17$ congruent to 13 or 19 modulo 24, a primitive polynomial and the minimal polynomial of its cubed root cannot both have at most five terms.** In degree 1229, all 478 five-term supports with sparse cube images are reducible. The minimum cube weight among the 639,166 irreducible pentanomials is seven, attained by 18 of them. In degree 27 there is a primitive pentanomial pair related by cubing even though all trinomials are reducible. [Proof](results.pdf#page=144) · [Verify the examples and the obstruction](scripts/check_cubed_parity.py) · [Lean certificates for degrees 27 and 1229](GF2Sparse/CubedExamples.lean)
- **Four support patterns classify pentanomials whose cubed roots still have a polynomial of at most five terms and odd weight.** For supports with exponent gcd one, the complete list outside these patterns consists of 130 exceptions, all in degrees at most 17. In odd degree, cubing a root of an irreducible polynomial preserves its multiplicative order. [Proof and patterns](results.pdf#page=143) · [Lean proof of the cube formula and primitive-order criterion](GF2Sparse/CubicImage.lean) · [Reproduce the classification or list a degree](scripts/check_cubed_supports.py)
- **A power of any polynomial tail gives an exact primitivity test.** If $k\deg H<n$, then $X^n+H(X)^k$ is primitive exactly when $X^n+H(X^k)$ is primitive and $\gcd(k,2^n-1)=1$, for $k>0$. Lean also proves the irreducibility criterion and the exact order of $H(r)$ for a primitive root $r$. This gives same-degree primitive trinomials for all 55 archived product witnesses whose taps have a power-of-two ratio. At degree 1229, proper factors are available for every one of the 933 supports of this form. [Lean proof](GF2Sparse/BinomialTail.lean) · [933 proper factors](data/degree-1229-product-ratio-factors.csv) · [Witness and factor checker](scripts/check_binomial_tails.py)
- **A polynomial and its translate cannot both have at most five terms if the degree has five or more ones in binary.** Lean proves a sharp bound for every exponent in the support and characterizes equality. Among degrees below 65,536 with at least four binary ones, only 23 and 71 admit a translated pair of irreducible pentanomials. Both pairs are primitive. At degree 1229 the smallest translate of an irreducible pentanomial has 33 terms, attained by exactly five polynomials. [Proof and examples](results.pdf#page=138) · [Lean theorem](GF2Sparse/ShiftWeight.lean) · [838 proper factors](data/four-bit-translated-pairs.csv) · [Certificate checker](scripts/check_shift_weights.py) · [Degree-1229 census](scripts/census_1229_shift_weights.cpp)
- **Twenty-eight support patterns describe every translated pair of binary trinomials and pentanomials with value one at zero and one.** Across all exponents of either polynomial at most four binary digit positions occur. The checker lists every eligible support in any requested degree, including both orientations. [Classification](results.pdf#page=140) · [Print the patterns or select a degree](scripts/check_translated_supports.py)
- **Three families of affine lines determine 107 projected logarithms in the degree-1229 field.** Direct powering certifies that all 107 values are primitive. Eight also occur in the earlier quadratic catalogue. A fifth-root-of-unity identity gives an explicit logarithm for a cubic factor over $\mathbb F_{2^{20}}$ from 207 known factors. [Exponent table](data/degree-1229-direction-logs.csv) · [Derivation and order checks](scripts/check_1229_direction_logs.py)
- **A degree-1229 pentanomial root admits no short multiplicative relation with its translate.** Among all degree-1229 elements satisfying $r^u=(1+r)^v$ with $1\le u,v\le2457$, the minimum weight of the minimal polynomial is 551. Allowing signed relations of the same height gives exactly 3,234 distinct minimal polynomials. For $1+r^a=r^m$ with $0<a<m\le2457$, the minimum is 567. [Proof](results.pdf#page=137) · [All 539 trinomial factors with their weights](data/degree-1229-short-relations.csv) · [Exhaustive NTL census](scripts/census_1229_short_relations.cpp) · [Independent FLINT checker](scripts/check_1229_short_relations.py)
- **Two more sparse roots have exact identities for their low-degree factors.** For taps $(2,4,1101)$ the value $(1+r+r^2)/(1+r)^{64}$ has exactly the root's order. For taps $(310,609,919)$ the quotient $(1+r^{609})/(1+r^{919})$ equals $r^{620}$ and also has the root's order. Both pass the four known prime-index tests. The full orders remain open. [Derivation](results.pdf#page=137) · [Partition census and verifier](scripts/check_1229_translate_products.py) · [Lean certificates](GF2Sparse/SparseRootModels.lean)
- **Two degree-1229 pentanomial roots have the same order as a product of two linear values.** The candidates with interior exponents $(256,461,922)$ and $(29,58,400)$ each have an explicit coordinate $w$ in which a power of the sparse root equals $w^2(w+1)$. If $A,B$ are the projected logarithms of $w,w+1$ to the certified primitive base and $C$ is the 943-bit cofactor, the exact index of the sparse root is $\gcd(2A+B,C)$. The two exponents remain open in each coordinate. [Proof](results.pdf#page=136) · [Export or verify a logarithm task](scripts/check_1229_rational_cubics.py) · [Lean certificates](GF2Sparse/SparseRootModels.lean)
- **A primitive norm in the degree-1229 model over $\mathbb F_4$ has a 599-term binary minimal polynomial.** Adding its coordinate to the $q=1024$ circle equations gives rank 104,968 modulo the unfactored cofactor. This proves the norm has order $2^{1229}-1$. All 104,968 projected norms in the larger table have been checked by direct powering and have exact order equal to the 943-bit cofactor. The 29,144 projections in the smaller table have that same order. [104,968 exponents](data/degree-1229-q1024-quaternary-logs.csv.gz) · [Direct verification](results.pdf#page=185) · [Rank proof](results.pdf#page=162) · [Polynomial and verification digests](data/degree-1229-q1024-quaternary-rank.json) · [209,936 scalar moments](data/degree-1229-q1024-quaternary-moments.bin.gz) · [Matrix checker](scripts/check_1229_quaternary_pencils.py)
- **Exactly 104,964 of the 104,968 quaternary norms at $q=1024$ are primitive.** Four have index 36,871. The lightest primitive minimal polynomial has 543 terms and label `0xa7ad`. At $q=512$, exactly 29,143 of 29,144 norms are primitive. The remaining norm, labelled `0x87f`, has index 46,703. The smallest primitive weight in the $q=512$ table is 549, attained only at `0x3d02`. The table gives every projected exponent to a common primitive base. [$q=1024$ order and weight census](data/degree-1229-q1024-quaternary-orders.json) · [$q=512$ census](data/degree-1229-q512-quaternary-orders.json) · [29,144 exponents](data/degree-1229-q512-quaternary-logs.csv.gz) · [Logarithm derivation](results.pdf#page=134) · [Field and embedding certificates](data/degree-1229-quaternary-models.json)
- **262,144 specified norms generate the full multiplicative group in each of the five degree-1229 models.** Their labels are the conjugate pairs with no preimage under the rational map. The checker expresses all 524,800 linear norms as explicit products of these values. The pullbacks give 262,656 independent equations over the full group order, and the 1,023 zero-center circles add independent constraints. [Proof](results.pdf#page=133) · [Leaf list and reduction exporter](scripts/check_1229_height_two_pullback.py)
- **Five degree-1229 models attain the minimum possible rational degree, two.** With $q=1024$ each has $x=u/((x^q)^2+x^q+v)$. Both sparse roots and the previously certified primitive generator have explicit embeddings. A projective pencil containing a quadratic leaves a cofactor of degree at most one. Each model supplies 698,709 or 699,392 equations for 524,800 linear-norm logarithms, including 1,023 provably independent equations. The full rank is open. [Proof and models](results.pdf#page=131) · [Five field and embedding certificates](data/degree-1229-height-two-models.json.gz) · [Model verifier](scripts/check_1229_height_two.py) · [Equation census and export](scripts/check_1229_height_two_relations.py)
- **Linear Hermitian pencils give exactly 1,214,007 quadratic logarithms by isolating one binary mask.** For 1,187,645 masks the substituted polynomial has a single irreducible quadratic. A further 26,362 have two conjugate quadratics with the same binary norm. A uniqueness theorem and a census of all projective forms prove these lists exhaustive in the certified degree-1229 model. Direct powering verifies all 1,214,007 exponents. Exactly 1,213,940 of these values are primitive, and their minimum polynomial weight is 531. [Uniqueness theorem and census](results.pdf#page=129) · [Single factors](data/degree-1229-terminal-catalogue.bin.gz) · [Conjugate pairs](data/degree-1229-terminal-conjugates.bin.gz) · [Logarithm lookup](scripts/check_1229_terminal_census.py) · [Exact order census](data/degree-1229-terminal-order-census.json)
- **Both degree-1229 pentanomial orders now reduce to logarithms of relative degree at most four over $\mathbb F_{2^{20}}$.** For each candidate the two degree-32 factors give 2,058 degree-16 factors and 2,117,682 distinct degree-eight factors. Each of these has a certified reduction to quartics or smaller factors. One product branch reaches 1,058,819 distinct terminal masks, including 45 solved quadratics. [Derivation](results.pdf#page=126) · [All degree-eight pencils](data/degree-1229-dyadic-level3.bin.gz) · [Branch verifier](scripts/check_1229_dyadic.py)
- **One logarithm now determines the exact order of either degree-1229 pentanomial.** In the certified $q=1024$ model, the remaining irreducible factor has degree 57 over $\mathbb F_{2^{20}}$ for the Seroussi polynomial, and degree 58 for the product polynomial. Every other factor has a verified logarithm. The task files contain the subgroup base, field modulus, target, coefficient and known offset needed to check an answer. [Seroussi single-factor task](data/degree-1229-seroussi-known-offset-task.json) · [Product single-factor task](data/degree-1229-product-known-offset-task.json) · [Polynomial identities](data/degree-1229-known-offset-quotients.json)
- **All 126 product-cubic quadratics resist a completely split quadratic Hermitian pencil.** For every binary $q\ge4$, a separable quadratic pencil that splits on an entire projective $\mathbb F_q$-subline pulls it back to two sublines. At $q=1024$, every other target subline gives at least 481 nonsplit quadratic fibers. The same linear equations that rule out the linear pencils then rule out the completely split quadratic pencils for all 126 targets. [Proof](results.pdf#page=125) · [Exact count](scripts/check_1229_quadratic_pencils.py) · [Lean trace obstruction](GF2Sparse/HermitianDescent.lean)
- **Each degree-1229 pentanomial has a two-logarithm task attaining the minimum degree for a direct norm quotient.** Both unknowns have degree 31 over $\mathbb F_{2^{20}}$. Each candidate also has a single degree-62 task, a pair of degree-32 tasks, and a single degree-64 task. An exhaustive check of all 1,229 conjugates proves the minimum total degree is 62 in the certified $q=1024$ model. The four representations use the same base and compute the same sparse-root index. [Norm factors for both pentanomials](data/degree-1229-q1024-norm-quotients.json) · [Minimum-degree proof](results.pdf#page=124) · [Exhaustive checker](scripts/check_1229_norm_height.py)
- **All 20 cubic factors in the two degree-1229 tasks and the Seroussi degree-seven descent now reduce to quadratics.** In the product candidate, its cubic factor reduces to 126 unknown quadratic logarithms over $\mathbb F_{2^{20}}$. The Seroussi candidate's cubic factor reduces to 534. For its degree-seven factor, contributors can choose between 44 logarithms of degree at most three, 8,996 quadratics, or two logarithms of degrees 15 and 23. Three quadratic exponents on alternative branches are now known exactly. [Proof and counts](results.pdf#page=121) · [Pencils and three exponents](data/degree-1229-hermitian-descents.json) · [8,996 quadratic tasks, compressed JSON](data/degree-1229-seroussi-d3-quadratics.json.gz)
- **Each of two degree-1229 pentanomials now reduces to eleven projected logarithms.** For $X^{1229}+X^{15}+X^6+X^2+1$, the largest factor degree over $\mathbb F_{2^{20}}$ dropped from 33 to 18. For $X^{1229}+X^{77}+X^{50}+X^{27}+1$, it dropped from 29 to 21. The task files give each factor and its coefficient. The checker verifies partial submissions and computes the exact group index when a task is complete. [Seroussi task](data/degree-1229-seroussi-descent-task.json) · [Product task](data/degree-1229-product-descent-task.json) · [Descent checker](scripts/check_1229_log_descent.py)
- **A degree-five elliptic isogeny gives 37,751 more verified logarithms.** The rational map in the $q=1024$ model comes from Frobenius squared minus the identity on $w^2+w=z^3+z$, after inverting the input coordinate. The point count predicts the irreducible fibers. Two substitutions extend the original table from 52,488 to 90,239 distinct entries. NTL checks every new exponent directly in the degree-1229 field. [37,751 exponents](data/degree-1229-isogeny-logs.csv.gz) · [Derivation](results.pdf#page=118) · [Logarithm generator](scripts/check_1229_isogeny_logs.py) · [Lean coordinate and cycle identities](GF2Sparse/QuinticIsogeny.lean)
- **Circle and trace equations supply another 600 logarithms, bringing the verified total to 90,839.** One of these gives the exponent for $T^3+T+1$ in the descent for the product candidate. Its factor with mask `0x35d5` now has 91 open logarithms of relative degree at most eight. [600 exponents](data/degree-1229-partial-circle-logs.csv) · [Reconstruction](scripts/check_1229_partial_circles.py)
- **Exactly 90,835 of the 90,839 table elements are primitive in degree 1229.** One of the other four has index 36,871, and three have index 46,703. The least number of terms in any of their minimal polynomials is 545. Degree 1229 still needs a five-term witness. [Extended order and weight census](data/degree-1229-extended-order-census.json) · [Original factor base](results.pdf#page=116) · [Census checker](scripts/check_1229_factor_base_orders.py)
- **In prime degree $n\ge67$, fewer than $(\sqrt{136}/15)n+7$ elliptic subgroup targets and at most one prime-order test certify a proposed generator.** Fewer than $(\sqrt{10}/3)n+7$ targets need no preliminary tests. A parameterized bound applies in every degree $n\ge64$. In degree 1229, the separate list of 733 elements generates the full multiplicative group. With the certified divisor bound, the translation target and any 382 other elements from the degree-19 list also generate it. Exhibiting them as powers of any one sparse root would certify it primitive. The degree-53 example takes 30 targets after trial division or 38 using only the degree. [Uniform bound and degree-1229 proof](results.pdf#page=195) · [733 field elements](data/degree-1229-elliptic-unconditional-targets.csv.gz) · [Elliptic targets and checker](scripts/check_elliptic_ray.py) · [Original all-degree criterion](results.pdf#page=117) · [Lean inequalities](GF2Sparse/EllipticRay.lean)
- **Unconditional primitivity in degree 1229 without factoring $2^{1229}-1$, and a single-scalar pentanomial reduction.** For the $q=1024$ Frobenius model $I(X)\mid h_0(X^{1024})+Xh_1(X^{1024})$ ($h_0=T^5+T^2+1$, $h_1=T^3+T$), Hermitian circle norm-projection over $\mathbb F_{2^{20}}$ yields 93,656 exact multiplicative relations (92,910 canonically unique) of exact corank one across all 52,488 binary irreducibles of degree dividing 20. Solving the full $52{,}488\times 52{,}488$ system modulo the unfactored 284-digit cofactor $C$ via AVX2 Wiedemann and FLINT Half-GCD yields all 52,488 projected discrete logarithms $(x^K)^{e_P}\equiv P(x)^K\pmod{I(X)}$, every one directly verified in $\mathbb F_{2^{1229}}$ with $\gcd(e_P,C)=1$. The character-sum bound gives $Q=1294.90>1227$ using only one trial division ($C\bmod 2459\ne0\Rightarrow J\ge 9833$, and $Q=1366.00>1227$ with the sieved wheel), unconditionally proving $I(X)$ (weight 613) and all 111 degree-$\le10$ evaluations $P(x)$ primitive of exact order $2^{1229}-1$. Certifying any of the 639,144 eligible degree-1229 pentanomials now reduces from 3,380 targets to one single scalar $e_r$ with $(r^K)^{e_r}\equiv x^K$. [52,488 verified logs](data/degree-1229-q1024-projected-logs.csv.gz) · [Certificate metadata](data/degree-1229-q1024-certificate.json) · [Direct verifier](scripts/check_1229_q1024_logs.py) · [Single-scalar checker](scripts/check_1229_single_log.py) · [Relation generator & 943-bit solver](scripts/wiedemann_943.cpp)
- **Four exterior-power tests for 100% of six infinite shifted-dyadic trinomial families (including all Mersenne and Fermat degrees).** For any shifted dyadic trinomial $X^{2^s+d}+X^a+1$, any product-one triple or quartet of reciprocal roots satisfies $K(1)=1$ immediately, reducing the quartet dynamics to a 2-variable denominator-free polynomial map with resultants as small as degree 8. This gives 100% all-$s$ squarefree trinomial fourth-test covers for every Mersenne degree $2^s-1\ge7$ using two trinomials ($a\in\{1,3\}$, period 3), every Fermat number $2^{2^k}+1\ge5$ using two trinomials ($a\in\{2,5\}$), every $2^s+2\ge6$ using two trinomials ($a\in\{1,7\}$, period 12), and every $2^s-3\ge13$, $2^s+1\ge5$, $2^s+3\ge5$, and $2^s+5\ge7$ using three trinomials each (plus all odd pullbacks $T(X^m)$). [Certificates](data/shifted-dyadic-trinomial-4test-certificates.json) · [Exact algebraic prover](scripts/check_shifted_trinomial_quartets.py) · [C++ degree-261 checker](scripts/check_trinomial_4test.cpp)
- **At least $2^{0.5438n}$ primitive binary polynomials have at most $0.219245n$ terms in every sufficiently large degree.** More generally, every monic binary polynomial with constant one is within $0.219245n$ coefficient changes of at least this many primitive polynomials. For sufficiently large $n$, the agreement can include $\lfloor0.4226n\rfloor$ prescribed interior coefficients divided in any proportion between the two ends. In degree 1229, more than $2^{622}$ primitive polynomials have at most 313 terms using only the degree. In any 720 consecutive interior positions of degree 1229, more than $2^{616}$ primitive polynomials have all their interior terms there and at most 309 terms overall. The same count holds within 308 coefficient changes of any template, with all changes in the chosen interval. [Proof for every division between the two ends](results.pdf#page=187) · [Counting theorem](results.pdf#page=183) · [Fourier estimate](results.pdf#page=98) · [Squarefree-divisor sieve](results.pdf#page=184) · [Earlier finite bounds](results.pdf#page=166) · [Exact calculation](scripts/check_primitive_weight_bound.py) · [Lean kernel check of the 309-term bound](GF2Sparse/SelbergWeight.lean) · [Earlier Lean arithmetic](GF2Sparse/FourierWeightBounds.lean) · [Shparlinski's earlier bound](https://www.mathnet.ru/eng/ppi820)
- **Lower exponents at most 80 in every degree from seven.** There is a squarefree product pentanomial with exponent gcd one, odd factor count, no inverse pair and no factor of degree at most six. Thirty fixed tap pairs cover the odd degrees above 80, and 24 cover the even degrees above 150. A direct check handles the smaller degrees. At degree 1229 the list includes the irreducible $X^{1229}+X^{64}+X^{43}+X^{21}+1$, which passes every known order projection. [Odd-degree proof and tap list](results.pdf#page=91) · [Even-degree proof and tap list](results.pdf#page=93) · [Coverage checker](scripts/check_fixed_tap_cover.py)
- **Long intervals where every bounded choice of exponents factors.** Fix a distance from the two endpoints and any desired number of factors. In arbitrarily long intervals starting at a prime, every odd-weight polynomial with constant term one supported within that distance has at least that many distinct primitive factors of prime degree. The starts can lie in any prescribed reduced residue class. At a 269-digit prime and its successor, all ten choices from the two tap lists above have two certified primitive factors each, all of degrees greater than six. [Proof](results.pdf#page=94) · [Twenty factor certificates](data/fixed-tap-primitive-factors.csv) · [Checker](scripts/check_fixed_tap_block.py)
- **The first unresolved consecutive degree is 1229.** Lean proves that $X^{1229}+X^{77}+X^{50}+X^{27}+1$ is irreducible. If $K$ is the product of the four known prime factors of $2^{1229}-1$, its root order is $Kt$ with $t>1$ dividing the remaining 284-digit cofactor. Two independent product calculations exclude every cofactor prime through 8,317,007,399,072,301,057. The root orders of all 639,166 irreducible pentanomials exceed $2^{333}$, and those of the 639,144 passing the four known tests exceed $2^{349}$. The cofactor has at most 14 prime factors counted with multiplicity. Proving that $t$ equals the cofactor for either root would extend the consecutive range through 1230, since degree 1230 already has a witness. The next gap is 1231. [Product certificate](GF2Sparse/Degree1229.lean) · [Seroussi certificate](GF2Sparse/Seroussi1229.lean) · [Independent check](scripts/check_degree_1229.py) · [Sieved divisor check](scripts/check_1229_wheel.py) · [Factorization](https://factordb.com/index.php?query=2%5E1229-1)
- **Every degree-1229 sparse irreducible has root order above $2^{330}$.** Of the 639,166 irreducible pentanomials, 639,144 have root order above $2^{345}$ and pass all four known-prime tests. All 639,166 have a root order divisible by a prime of the remaining cofactor. The eleven exceptional reciprocal pairs each miss either 36,871 or 46,703. [Proof](results.pdf#page=68) · [Counts by smallest tap](data/degree-1229-pentanomial-census.csv) · [Exceptional supports](data/degree-1229-order-exceptions.csv) · [Independent audit](scripts/check_1229_pentanomial_census.py) · [All 319,583 reciprocal representatives with order-test flags](data/degree-1229-irreducible-supports.csv.gz)
- **An exact quadratic logarithm in degree 1229.** For a root $r$ of $X^{1229}+X^{1066}+X^{533}+X^{163}+1$, take $a=(1+r^{533})^{-1}$. Then $a^2+a+1=r^{163}$ and $(a+1)/a=r^{533}$. The quadratic value generates the same subgroup as $r$, of order greater than $2^{345}$. A second pentanomial gives a quadratic equation relating a fifth root to its 256th power. A binomial multiplier cannot reduce such a direct relation to degree one. The full order of both roots remains open. [Quadratic logarithm](results.pdf#page=101) · [Frobenius equation and proof of minimality](results.pdf#page=102) · [Lean certificates](GF2Sparse/SparseRootModels.lean) · [Reproduce both searches](scripts/check_sparse_root_models.py)
- **A trinomial logarithm in degree 1229 requires a quotient with at least 25 terms.** A relation $1+r^a=r^b$ for a pentanomial root makes its polynomial divide $1+X^a+X^b$. In any degree $n$, if a pentanomial has exponent gcd one and the quotient has $h$ terms, then $27n\le 2(h+2)^3$. For quotients of at most nine terms, the largest possible degree of a primitive pentanomial divisor is 17. Lean also proves that closure of the powers and zero under addition of one characterizes primitivity. [General bound and finite counts](results.pdf#page=103) · [Lean criterion](GF2Sparse/TrinomialMultiples.lean) · [Direct enumeration](scripts/check_trinomial_multiples.cpp)
- **Generators in every prime extension degree $n\ge17$.** For any element $x$ of degree $n$, the values $B(x)$ of binary irreducibles with degree dividing $m$ generate the multiplicative group whenever $2m<n$ and $2n^2\le3\cdot2^m$. In degree 1229, any 44,919 degree-20 irreducibles suffice in every coordinate. In the published $q=1024$ coordinate, the sparse root times $x^{6655}$ factors in auxiliary degrees 7, 13, 19, and 29. [Proof](results.pdf#page=106) · [Exact generation bounds and sparse-root factors](scripts/check_1229_factor_generation.py)
- **Logarithm descent for the six open degrees through 1280.** Explicit field equations meet the hypotheses of the Granger–Kleinjung–Zumbrägel algorithm in each degree. In degree 1229, the two selected sparse roots and all ten period targets of degree at most six are explicit quotients of norms of good degree-16 values. For these targets the least degree is 16 for a quotient and 32 for a single norm to the same field. With linear inputs, the smallest possible constant fields have binary degrees 3744 and 7410, respectively. Taking the norm down to the binary target field gives a further bound in all six degrees. Every nonzero element is the norm of a good degree-16 value and can also be written as a product of at most 15 norms of linear values. [Quotient certificates](data/degree-1229-norm-quotients.json) · [Optimality proof](results.pdf#page=112) · [Lean degree bound](GF2Sparse/NormQuotients.lean) · [Smallest constant fields for linear norms](results.pdf#page=114) · [Single norm factors](data/degree-1229-norm-factors.json) · [Field models](results.pdf#page=109) · [Binary target theorem](results.pdf#page=113) · [Lean numerical bounds](GF2Sparse/NormCoverBounds.lean) · [PARI/GP checker](scripts/check_1229_forward_descent.py)
- **A quadratic Frobenius model for the first open degree.** A four-term polynomial over $\mathbb F_{1024}$ has a factor of degree 1229. Its root satisfies $t=(y^2+vy+u)/(uy)$ with $y=t^{1024}$. Both sparse roots and their common Gauss period are given explicitly in this field. All 1,023 centered norm circles have split quadratic right-hand sides. Norms of the linear and irreducible quadratic values generate the binary target group. [Field data](data/degree-1229-quadratic-frobenius.json) · [Proof](results.pdf#page=107) · [PARI/GP checker](scripts/check_1229_quadratic_model.py)
- For any one of the 639,144 surviving pentanomials, 3,340 specified logarithms in the Gauss-period coordinate would prove full order. The checked relations recover 6,660 subgroup memberships from these inputs. Removing any one more input makes this particular moment bound insufficient. The logarithms remain open. [3,340 targets](data/degree-1229-period-local.csv) · [Criterion and scope](degree-1229-period-local-floor.tex) · [Submission checker](scripts/check_period_relations.py)
- **The semiprime census covers 380,093 pairs and gives 61 exceptions to the prime conclusion.** For each pair with $q=2p+1\equiv7\pmod8$ through $q=10{,}000$, an explicit sparse irreducible has only primes of smaller degree in its root order. [Proof](results.pdf#page=67) · [Census checker](scripts/check_semiprime_gap.cpp) · [61 seeds](data/semiprime-gap-seeds.csv)
- **A forced prime in infinitely many semiprime degrees.** If $p<q$ are odd primes with $2q\le3p$, every irreducible binary trinomial or pentanomial of degree $n=pq$ has root order divisible by a prime $\ell$ with $\operatorname{ord}_\ell(2)=n$. This applies, for example, in degree 1,022,117. The proof uses a Lean-verified bound for a subgroup containing $x$ and $1+x$. [Proof](results.pdf#page=61) · [Lean subgroup bound](GF2Sparse/PlaneOrder.lean)
- **A full-degree order component in all 251 odd semiprime degrees through 1280.** For every degree $n=pq\le1280$ with distinct odd primes $p,q$, every irreducible binary polynomial of weight at most five has a root order divisible by a prime power $L$ with $\operatorname{ord}_L(2)=n$. A prime is forced in exactly 245 of those degrees. Explicit trinomials give the six exceptions. [Proof and exceptions](results.pdf#page=60) · [Reproduce the census](scripts/check_subfield_census.py)
- **Sparse roots cannot come from three independent subfields.** If $n$ is a product of three pairwise coprime degrees greater than one, a root of a degree-$n$ irreducible trinomial or pentanomial cannot be a product of elements from those three subfields. Two coprime proper subfields already give the exclusion for trinomials. [Proof](results.pdf#page=62)
- **A prime factor forced in degree 1243.** Every irreducible polynomial of weight at most five in this degree has a root order divisible by a prime $\ell$ with $\operatorname{ord}_\ell(2)=1243$. That prime belongs to the remaining cofactor of $2^{1243}-1$ and exceeds 262,340,983,306,321,921. The published candidate has root order above $2^{181}$. The support argument applies to all candidates and also forces 151 into every such order in degree 15. [Subfield calculation](scripts/check_subfield_products.py) · [Lean rank and arithmetic checks](GF2Sparse/SubfieldProducts.lean)
- **Quotients of roots give an order bound for pentanomials.** For every $n\ge4$, $X^n+X^{n-1}+X^2+X+1$ is squarefree and its quotient-ring period $h$ satisfies $3(h-1)\ge n(n-1)$. The proof bounds the number of root pairs with the same quotient for any support that splits as $X^mA(X^d)+B(X^d)$. A Frobenius orbit then restricts which subfields can contain a quotient. [Lean counting proof](GF2Sparse/TwoBlockOrder.lean) · [Independent check](scripts/check_two_block_orders.py)
- **An order bound for every irreducible pentanomial with exponent gcd one.** Its degree $n$ and root order $h$ satisfy $16h^3\ge5n^4$, strengthened to $16h^3\ge5n^4+10n^2+1$ in odd degree. The proof also gives a support-dependent test for a proposed period. It recovers the full order 63 of $X^6+X^4+X^3+X+1$ from two short intervals of exponents. [Proof](results.pdf#page=51) · [Check the bounds](scripts/check_exponent_spans.py)
- **Three-root test for odd-degree pentanomials with four exponents in arithmetic progression.** Among the irreducibles, the only exceptions are $X^{9d}+X^{6d}+X^{3d}+X^d+1$ and their reciprocals, with $d=73^j$. Their roots have exact order $73^{j+1}$. For odd-degree irreducibles of this shape with exponent gcd one, the root order is at least $n(n-1)+1$. [Proof](results.pdf#page=50) · [Lean sampling theorems](GF2Sparse/ProgressionTriples.lean) · [Independent check](scripts/check_trinomial_triples.py)
- **All exceptional irreducible trinomials for the three-root test.** Three roots multiply to one, with repetition allowed, precisely for $X^{bd}+X^d+1$ and their reciprocals with $(b,d)=(2,3^j),(3,7^j),(9,73^j)$, $j\ge0$. Lean checks the exclusion of every coprime tap above degree nine. Direct Frobenius-orbit checks reproduce all 13 exceptions through degree 192. [Classification and proof](results.pdf#page=49) · [Lean](GF2Sparse/TrinomialOrder.lean) · [Independent check](scripts/check_trinomial_triples.py)
- **A sharp trinomial order bound.** If $\gcd(n,a)=1$, the period of $X$ modulo $X^n+X^a+1$ is at least $n(n-1)+1$. For $a=1$ equality holds exactly when $n-1$ is a power of two. Every irreducible trinomial with $1<a<n-1$ and coprime exponents passes the first three root-product tests. [Proof](results.pdf#page=48) · [Lean quotient-ring bound and sharp family](GF2Sparse/TrinomialOrder.lean)
- **Subfield restrictions on trinomial orders.** For an irreducible trinomial with coprime exponents, every quotient of two distinct roots has the full degree $n$. If $n$ has at most two distinct prime divisors, the root order has a prime-power divisor $L$ with $\operatorname{ord}_L(2)=n$. In degree 15, every such root order is divisible by 151. [Proof and exterior-square factor degrees](results.pdf#page=52) · [Lean divisibility exclusion](GF2Sparse/TrinomialOrder.lean)
- **Primitive witnesses.** Lean proves the statement for every $1\le n\le672$. For every $5\le n\le672$ it verifies the shape $X^n+(X^u+1)(X^v+1)$, where $0<u<v$ and $u+v<n$. The degree-672 witness is $X^{672}+X^{11}+X^6+X^5+1$. The same exponent relation appears in the pentanomial entries of Table 4.8 of the *Handbook of Applied Cryptography*. Published minimum-weight tables cover degrees 2 through 640 with unrestricted interior exponents. [Lean degree coverage](GF2Sparse/Coverage.lean) · [Table 4.8 and its construction](https://cacr.uwaterloo.ca/hac/about/chap4.pdf#page=37) · [Minimum-weight tables](https://people.math.carleton.ca/~daniel/hff/)
- **Consecutive computational witnesses through degree 1228.** PARI/GP finds a primitive product pentanomial in every degree from 5 through 1228. FLINT independently verifies all 1,224 full orders and proves the 4,381 distinct integer factors prime. The final row gives $X^{1228}+X^{33}+X^{18}+X^{15}+1$. [Degrees 5–1206](data/product-witnesses-5-1206.csv) · [Degrees 1207–1228](data/product-witnesses-1207-1228.csv) · [Independent checker](scripts/check_product_range.py)
- **Every even degree through 2292.** For every even $6\le n\le2292$ the table gives a primitive $X^n+(1+X^u)(1+X^v)$ with $u+v\le299$. FLINT checks the 1,144 full orders using 6,794 distinct prime factors. The bound 299 is sharp in degree 2016. Of the 22,052 shorter supports in this family, 22,027 are reducible and the remaining 25 have proper root order. Degrees two and four are covered by the small Lean certificates. [All even-degree witnesses](data/even-least-span-6-2292.csv) · [Supplemental order factors](data/mersenne-even-2182-2292-extra.json) · [Sharpness check](scripts/check_even_span.py) · [Proof](results.pdf#page=55)
- **Six open degrees through 1280.** In the interval from 1230 through 1280, PARI/GP found 46 primitive product pentanomials. FLINT verified their exact orders and the 673 distinct prime factors used. Combining the intervals leaves 1229, 1231, 1237, 1243, 1249, and 1259 open in this project. In degree 1280 the interior exponents are 6, 49, and 55. [Witnesses](data/product-witnesses-1230-1280.csv) · [Complete order factorizations](data/mersenne-1230-1280-factors.json) · [Proof](results.pdf#page=54)
- **Primitive witnesses in at least 2,119 of the first 2,688 degrees.** The interval 2561–2688 adds 44 even degrees and six odd degrees. In degree 2574 the polynomial is $X^{2574}+X^5+X^4+X+1$. PARI/GP and FLINT checked all 50 orders, including 1,541 prime-index powers. [Witness table](data/product-witnesses-2561-2688.csv) · [Group factorizations](data/mersenne-2561-2688.json)
- **Primitive witnesses through degree 2560.** The interval 2417–2560 adds 57 even and seven odd degrees to the 2,005 previously covered. One example is $X^{2441}+X^{33}+X^{27}+X^6+1$. PARI/GP and FLINT independently checked all 64 orders using 1,440 distinct prime factors. Lean also proves the full order of $X^{2520}+X^{199}+X^{177}+X^{22}+1$. The three even gaps through 2416 are 2294, 2302 and 2416. [New witnesses](data/product-witnesses-2417-2560.csv) · [Degree-2520 Lean proof](GF2Sparse/Witness2520.lean) · [Their group orders](data/mersenne-2417-2560.json) · [Degrees 2293–2416](data/product-witnesses-2293-2416.csv) · [Earlier group orders](data/mersenne-2293-2416.json) · [Odd degrees through 1535](data/odd-product-witnesses-1281-1535.csv) · [Through 1791](data/odd-product-witnesses-1537-1791.csv) · [Through 2047](data/odd-product-witnesses-1793-2047.csv) · [Through 2291](data/odd-product-witnesses-2049-2291.csv) · [Checker](scripts/check_product_range.py)
- **Twelve primitive pentanomials in degree 4095.** One is $X^{4095}+X^{255}+X^3+X+1$. FLINT and PARI/GP independently check every sparse primitive degree-12 seed. Twelve lifts have full root order and the other six have exact index seven. The factor list and the elliptic-curve primality certificate for its 425-digit prime are included. Lean also verifies the six seventh-power obstructions. [Exact orders and seed list](results.pdf#page=37) · [FLINT check](scripts/check_ore_lifts.py) · [PARI/GP check](scripts/check_ore_4095.gp) · [Lean obstructions](GF2Sparse/OreNormObstructions.lean)
- **Larger primitive witnesses.** Lean certifies product pentanomials in degrees 1279, 2203, 2281, 3217, 4253, 4423, 9689 and 11213. The last is $X^{11213}+X^{153}+X^{83}+X^{70}+1$. It also certifies two published examples, Seroussi’s pentanomial $X^{9941}+X^{29}+X^{12}+X^{10}+1$ and the Kurita–Matsumoto trinomial $X^{44497}+X^{8575}+1$. The certificates check both Lucas–Lehmer primality and the polynomial power. [Packed squaring proof](GF2Sparse/PackedSquare.lean) · [Degree 11213](GF2Sparse/PackedMersenne11213.lean) · [Degree 44497](GF2Sparse/PackedMersenne44497.lean) · [Seroussi’s table](https://shiftleft.com/mirrors/www.hpl.hp.com/techreports/98/HPL-98-135.pdf) · [Published trinomial table](https://maths-people.anu.edu.au/~brent/pd/rpb199.pdf)
- **Irreducible lifts of the same weight.** Replacing each exponent $i$ by $2^i-1$ takes a primitive degree-$s$ seed to an irreducible of degree $2^s-1$. Lean proves the converse and shows that every lifted polynomial passes all root-product tests of lengths below $s$. This supplies sparse irreducibles for every $1\le s\le672$, and the seed in degree 11213 gives an irreducible pentanomial of degree $2^{11213}-1$ passing 11212 tests. The degree-44497 seed gives a trinomial passing 44496 tests. For these irreducible lifts of degree $n=2^s-1$ with $s\ge5$, the logarithm base two of the root order exceeds $\sqrt{n+1}-\tfrac12\log_2(n+1)$. In the degree-$2^{2203}-1$ example the order exceeds $2^{2^{1102}-1101}$. [Lean order bound](GF2Sparse/OreOrder.lean) · [General equivalence](GF2Sparse/OreLift.lean) · [Certified examples](GF2Sparse/OreExamples.lean)
- **Prime divisors forced into lifted orders.** Every Ore root from a primitive degree-11 seed has order divisible by a prime $q$ with $\operatorname{ord}_q(2)=2047$. The analogous result holds for degree-15 seeds with $\operatorname{ord}_q(2)=32767$. The proof separates products of conjugates and works without factoring either lifted group order. The integer lower bound from mixed seed degrees also gives $\log_2\operatorname{ord}(r)\ge \tfrac32\log_2(3)\sqrt{n+1}-O(\log n)$ for all primitive seeds, where $n$ is the lifted degree. [Divisor theorem and proof](results.pdf#page=39) · [Lean proof of the integer bound](GF2Sparse/OreOrderCounts.lean) · [Arithmetic checker](scripts/check_ore_components.py)
- **Two nonprimitive lifts in degree 2047.** The primitive seeds with interior exponents $(2,3,7)$ and $(4,8,9)$ give lifts whose root orders omit 47. Lean checks explicit 47th roots of $X$ for both. The other 44 sparse primitive seeds pass all seven known prime-factor tests. A 549-digit cofactor remains in the order calculation. [Lean exclusions](GF2Sparse/OreIndexFortySeven.lean) · [Reproduce all 46 checks](scripts/check_ore_2047.py)
- **Full-order Ore lifts.** Lean verifies the primitive trinomials $X^{511}+X^{15}+1$ and $X^{1023}+X^7+1$. Of the 83 primitive binary trinomials and pentanomials in seed degrees 2 through 10, 81 have primitive lifts. The two exceptions give irreducible degree-63 pentanomials of exact root order $(2^{63}-1)/7$. [Primitive certificates](GF2Sparse/OrePrimitiveExamples.lean) · [Both exceptions in Lean](GF2Sparse/OreIndexSeven.lean) · [Reproduce the census](scripts/check_ore_lifts.py)
- **Exact degrees of Ore-root norms.** Take a primitive degree-$s$ seed, a lifted root $r$, and a divisor $b$ of $s$. Set $m=(2^s-1)/(2^b-1)$. The norm of $r$ to the degree-$m$ field has degree exactly $m$, and its conjugates span a binary space of dimension $(s/b)^b$. When $s=2b$, adding one to the norm gives a normal basis generator. [Proof in the research note](results.pdf#page=33) · [Lean proofs of the norm algorithm and the criterion for a given expansion](GF2Sparse/OreNorms.lean)
- **A normal basis from any primitive seed.** For every nonzero binary subspace of the additive Ore roots, take the product of its nonzero elements. Distinct subspaces give distinct elements of the root's multiplicative subgroup. Summing the products for the successive spans of $r,r^2,\ldots,r^{2^{s-1}}$ gives a normal basis generator of the entire lifted field of degree $2^s-1$. [Exterior-power proof](results.pdf#page=35) · [Independent finite-field checks](scripts/check_ore_bases.py)
- **Reciprocal primitive seeds have the same lifted root order.** In seed degree $s$, every root of the reciprocal lift is a product of exactly $2^{s-1}-1$ distinct roots of the original lift. The two root sets generate the same multiplicative group. This explains why the two degree-63 exceptions occur together and proves primitivity of two further trinomials, $X^{511}+X^{31}+1$ and $X^{1023}+X^{127}+1$. [Lean reciprocity proof](GF2Sparse/OreReciprocal.lean) · [Both trinomial proofs](GF2Sparse/OreReciprocalExamples.lean) · [Proof in the note](results.pdf#page=32)
- **Exact factor degrees from seed orders.** For any constant-one seed, the largest irreducible factor degree in its Ore lift equals the multiplicative order of $X$ modulo the seed. If the seed is irreducible, every factor has that degree. The two exceptional degree-63 examples each give a second pentanomial of degree $2^{63}-1$ with exactly seven distinct irreducible factors of degree 1,317,624,576,693,539,401. [General Lean proof](GF2Sparse/OreFactors.lean) · [Exact factor counts](GF2Sparse/OreFactorExamples.lean)
- **Three-root test for dyadic taps.** For a root of $X^n+X^{2^i}+1$, membership in a product-one triple is equivalent to $(1+x)^m=x^m+1$, where $m=n-2^i$. Every irreducible such trinomial above degree nine passes the first three tests. For $n=2^i+2^b(2^{2j}-2^j+1)$ with $j$ coprime to six, the trinomial passes for all $i,b$. [Lean criterion](GF2Sparse/DyadicTap.lean) · [Lean family and degree bound](GF2Sparse/KasamiTriples.lean) · [Complete counts and proof](results.pdf#page=41)
- **Translating whole intervals of witnesses.** For arbitrarily large common shifts $T$, changing just the leading term in each checked pentanomial of degree $5\le j\le672$ gives 668 consecutive squarefree, exponent-gcd-one pentanomials. At degree $T+j$, the shortest selection of roots with product 1 has length exactly $j$. Each enlarged polynomial contains its original seed as a factor. The same theorem transfers the degree-2203 witness to arbitrarily high degrees with first failure exactly 2203. [Lean proof for all 668 tails](GF2Sparse/TranslatedInterval.lean) · [General transfer theorem](GF2Sparse/ShiftedPeriods.lean) · [Proof for simultaneous translations](results.pdf#page=30)
- **Three tests for every degree with at most three ones in binary.** For every such $n\ge4$, a squarefree binary polynomial with at most five terms has no product of one, two or three roots equal to 1. For odd $n>7$ one of the four trinomials $X^n+X^a+1$ with $a=3,4,5,7$ works. For $n\equiv2\pmod4$ above 11 the choices are $3,7,11$. Two commuting Frobenius powers reduce the infinitely many degrees to 2,628 and 171 unordered residue pairs. [Proof in the note](results.pdf#page=24) · [Reproduce the finite calculation](scripts/check_binary_degree_triples.py)
- **Three tests for signed binary degrees.** Every $n\ge4$ expressible as a sum of at most three signed powers of two has a squarefree polynomial of weight at most five passing the first three root-product tests. At every odd such degree there is a trinomial with coprime exponents. For $n=2^s-2^t-1$ with $1\le t\le s-2$, two integer gcds determine exactly which powers of two work as the inner exponent, and at least one always works. [Proof and choice of exponent](results.pdf#page=27) · [Lean choice for every $s,t$](GF2Sparse/SignedDegreeChoices.lean) · [Lean 999-one example](GF2Sparse/SignedTriples.lean) · [Reproduce the finite cases](scripts/check_binary_degree_triples.py)
- **Thirty-two consecutive degrees after every sum of two powers of two.** For $s,t\ge1$ and $1\le e\le32$, write $n=2^s+2^t+e$. Except in degree 8, some trinomial $X^n+X^a+1$ with $a\le21$ and $\gcd(n,a)=1$ passes all three root-product tests. Degree 8 has a primitive pentanomial. The finite calculation checks every residue pair for all 32 offsets. [Proof and examples](results.pdf#page=25) · [Calculation](scripts/check_binary_degree_triples.py)
- **A limit on fixed trinomial searches.** For every bound $A$, there are arbitrarily large prime degrees $n$ where *every* $X^n+X^a+1$ with $1\le a\le A$ has three distinct roots with product 1. This holds in any prescribed reduced arithmetic progression. The note extends the obstruction to any finite list of rational affine rules for $a$ and to their cubic-sampled pentanomials. [Lean proof for bounded exponents](GF2Sparse/TripleObstruction.lean) · [Proof for affine rules](results.pdf#page=26)
- **Restrictions on every primitive support in prime degrees.** Fix finitely many rational slopes and a width around each slope times the degree. In every reduced arithmetic progression there are arbitrarily large prime degrees where every polynomial supported in those bands has a proper factor. For example, in prime degree 1307 the bands within two of $0,1307/2,1307$ force a factor of degree at most five. The note also proves a growing-width bound for rational slopes and a fixed-width result for arbitrary real slopes. [Lean proof and degree-1307 example](GF2Sparse/PrimeGrid.lean) · [Proofs in the note](results.pdf#page=26)
- **Arbitrarily many tests on one sequence.** For $s=1+j!$, $n=2^s-1$ and $u=(n-1)/3$, the squarefree pentanomial $X^n+(X^u+1)^3$ has exponent gcd 1. Lean proves that for every fixed $k$, all sufficiently large members have no product-one selection of one through $k$ roots, even with repetitions. These members pass the first $k$ exterior-power tests. The proof bounds the field degrees of roots in any short product relation and then excludes those field degrees by the choice of $s$. [Lean proof for the factorial sequence](GF2Sparse/ShortProducts.lean) · [Explicit degree bound](results.pdf#page=19) · [Lean interpolation bound](GF2Sparse/FibreBound.lean)
- **Arbitrarily many tests in power-of-two degrees.** For every fixed $k$, infinitely many powers of two have squarefree, exponent-gcd-one pentanomials passing all $k$ tests. For any fixed $u<v$, a bound on the degrees of roots in a short product relation makes those relations periodic in $s$ for $X^{2^s}+(X^u+1)(X^v+1)$. Choosing $u=1$ and $v=2^t-1$ transfers the trinomial construction to five terms. [Period bound and dyadic construction](results.pdf#page=20)
- **A primitive degree-1024 witness and an exact first failure.** Lean certifies $X^{1024}+X^{85}+X^{51}+X^{34}+1$. For infinitely many $s>10$, the same four lower terms give a squarefree pentanomial of degree $2^s$ that passes ranks 1 through 1023 and fails at rank 1024. [Full-order certificate](GF2Sparse/DyadicExample1024.lean) · [Proof of the first failure](results.pdf#page=21)
- **An irreducible pentanomial of degree $2^{127}-1$ passing 126 tests.** Let $n=2^{127}-1$ and $u=(n-1)/3$. Lean checks Ore's construction for $X^n+X+1$ and proves that cubing its roots gives the irreducible pentanomial $1+X(X^u+1)^3$. The trinomial roots and zero form a 127-dimensional binary vector space. Summing products of linear functions over this space rules out every product-one selection of fewer than 127 roots, even with repetitions. Coprime polynomials evaluated at one root give a multiplicative order greater than $2^{2^{61}}$. Applying the same root-space argument to a published primitive trinomial of Brent and Zimmermann gives an explicit irreducible pentanomial of degree $2^{74,207,281}-1$ passing the first 74,207,280 tests. [Root-product and order bounds](results.pdf#page=21) · [Brent and Zimmermann, Table 1](https://maths-people.anu.edu.au/~brent/pd/rpb266.pdf) · [Lean proof of all 126 tests](GF2Sparse/AdditiveOrbit.lean) · [Lean irreducibility proofs](GF2Sparse/Linearized.lean) · [Ore's construction in Brent, Larvala and Zimmermann](https://maths-people.anu.edu.au/~brent/pd/rpb199.pdf#page=8)
- **Splitting the small-factor tests between two exponents.** For every $n\ge168$, $X^n+X^{167}+X^{105}+X^{62}+1$ is squarefree, has no factor of degree at most five, and has quotient-ring order at least $n^2/334$. For a growing cutoff $B$, the two exponents can cover all fields through degree $B$ at a largest exponent of $L_B^{1/2+o(1)}$, where $L_B=\operatorname{lcm}_{d\le B}(2^d-1)$. This exponent bound is sharp for whole-field covers. Requiring exponent gcd one forces a larger exponent for an explicit sequence of degrees. [Proofs](results.pdf#page=63) · [Lean sieve](GF2Sparse/BalancedSieve.lean) · [Compute exponents](scripts/balance_factor_sieve.py)
- **An all-degree sieve.** Fix $B$ and put $L=\operatorname{lcm}_{1\le d\le B}(2^d-1)$. For every $n>L+2$, the explicit polynomial $X^n+(X^L+1)(X^2+1)$ is squarefree and has no irreducible divisor of degree at most $B$. Allowing all three interior exponents to vary gives at least $LM^3$ distinct squarefree pentanomials with this property whenever $n>6LM$. [Explicit construction](GF2Sparse/LocalFactors.lean) · [Counting proof](GF2Sparse/Many.lean)
- **Odd factor count in every sufficiently large degree.** For each fixed cutoff $B$, at least $c_B n^2\varphi(n)$ degree-$n$ pentanomials are squarefree, avoid every factor of degree at most $B$, and have an odd number of irreducible factors. This is at least a constant times $n^3/\log\log(3n)$ in every degree covered. A positive fraction of all pentanomials pass in prime degrees and in degrees congruent to 1, 2, 4, 6 or 7 modulo eight. Their exponents have gcd one and all fifteen unordered pair sums are distinct. A reducible candidate must have a factor of degree between $B+1$ and $\lfloor n/3\rfloor$. An explicit bound $n^2/(6144L^2)$ already applies for $n>128L$, where $L$ is the least common multiple of $2^d-1$ for $1\le d\le B$. [Totient bound](results.pdf#page=75) · [Prime half-gap construction](results.pdf#page=73) · [Lean projection bound](GF2Sparse/CyclicWeight.lean) · [Constructions and factor checks](scripts/check_parity_families.py) · [Explicit bound](results.pdf#page=3) · [Primitive examples in Lean](GF2Sparse/ParityExamples.lean)
- **Four exponents in arithmetic progression.** In odd degrees $n\ge5$, cubing roots gives a bijection between primitive trinomials and primitive pentanomials containing a four-term arithmetic progression. In even degrees there are no such primitive pentanomials. The forward sampling construction goes back to Kashiwagi and Uchimura. [Lean bijection](GF2Sparse/Progressions.lean) · [Original construction](https://doi.org/10.9746/sicetr1965.18.747)
- **An exact order test by substitution.** Write $N=2^n-1$. A binary polynomial $f$ of positive degree $n$ with $f(0)=1$ is primitive exactly when $f(X^N)$ is irreducible. If $f$ is irreducible and its roots have order $h$, then $f(X^N)$ has exactly $N/h$ distinct irreducible factors, all of degree $nh$. Substitution preserves the number of terms and raises the degree to $nN$. [Lean proof](GF2Sparse/Dilation.lean) · [Butler on substitution](https://doi.org/10.1112/jlms/s1-30.4.480)
- **A norm test for five-term compositions.** Suppose $f=h^4+h+1$ with $h(0)=0$ and $\deg h=m>0$. If every prime divisor of $m$ is 3 or 5, then $f$ is irreducible exactly when $X^{(2^{4m}-1)/15}\equiv h\pmod f$. For every $m$, this congruence supplies the full 3-part and 5-part of the required order. The degree-20 pentanomial $X^{20}+X^{16}+X^5+X+1$ is primitive. In degree 184, $X^{184}+X^{46}+X^4+X+1$ passes the congruence and splits into two degree-92 factors. [Proof for any primitive outer polynomial](results.pdf#page=7) · [Lean proofs of both criteria](GF2Sparse/CompositionNorm.lean) · [Which exponent pairs give five terms](GF2Sparse/FrobeniusPairs.lean) · [Checked examples](GF2Sparse/NormExamples.lean)
- **Order bounds.** In the quotient by $X^n+(X^u+1)(X^v+1)$, the order of $X$ is at least $n^2/(2(u+v))$ for distinct positive $u,v$ with $u+v<n$. When $n$ is a power of two and $d=u+v$, the stronger bound $d^{s(s+1)/2}$ holds modulo every divisor of degree at least $s d^s$, for each positive $s$. At fixed $d$ the bound for the full quotient grows faster than every fixed power of $n$. [Quadratic bound](GF2Sparse/OrderBound.lean) · [Iterate bound](GF2Sparse/IterateOrder.lean)
- **Restrictions on the exponents.** In infinitely many degrees divisible by eight, the three interior exponents of any irreducible pentanomial must have arbitrarily large spread. Lean also proves an obstruction for exponents near a fixed rational grid. The note extends it to finite sets of real slopes and gives a quantitative bound within any prescribed residue class. [Local factors](GF2Sparse/LocalFactors.lean) · [Rational grids](GF2Sparse/Grid.lean)
- **Quadratic lifts.** If an irreducible binary polynomial of weight at most five satisfies $f(X+1)=f(X)$, its degree is 2, 4, 6, 8, or $2^u+4$ for $u\ge3$. In each of the latter degrees only two explicit families, together containing at most $2u$ candidates, survive the support and trace conditions. Primitive examples occur in degrees 2, 4, 6, 8, 12 and 20. For an irreducible outer polynomial $H$ of degree $m$ and $q=2^m$, Lean proves the exact test for $H(X^2+X)$ to be primitive. It requires $H$ to be primitive, its next-to-leading coefficient to equal 1, and $x^{q-1}$ to have order $q+1$ for a root $x$ of the lift. The last condition follows from the first two whenever $q+1$ is prime. [Support classification](results.pdf#page=9) · [Lean trace and order proof](GF2Sparse/QuadraticLift.lean)
- **A determinant test for primitivity.** For a monic degree-$n$ binary polynomial with constant term 1 and companion matrix $C$, primitivity is equivalent to $\det(I+\bigwedge^k C)=1$ for $1\le k\le\lfloor n/2\rfloor$. Each column of $\bigwedge^k C$ has at most four entries for a pentanomial. In every even degree $2m\ge4$, some irreducible polynomial passes all tests below $m$ and fails at $m$. A consequence for sparse primitive polynomials of degree greater than 8 is that a nonidentity binary Möbius symmetry of the roots forces degree $2^u+4$ and one of the quadratic-lift supports or its reciprocal. [Paper proof and matrices](results.pdf#page=11) · [Lean proof of the conjugate-product test](GF2Sparse/ConjugateProducts.lean) · [Independent finite check](scripts/check_exterior.py)
- **Factor parity and reciprocal roots together.** Fix a factor-degree cutoff $B$. In every sufficiently large degree $n$, at least $c_B\varphi(n)$ product pentanomials are squarefree, have an odd number of factors, avoid all factors through degree $B$, and have no mutually inverse roots. Their exponents have gcd one. The bound improves to $c_B n\varphi(n)$ when $n$ is 1, 2, 4, 6 or 7 modulo eight. Dropping the factor-parity condition gives the larger bound in every degree. The construction includes three irreducibles at degree 1229, with smaller taps 255, 295 and 363. [All-degree proof](results.pdf#page=77) · [Larger bound](results.pdf#page=76) · [Lean root criteria](GF2Sparse/ReciprocalSieve.lean) · [Check the discriminants and factorizations](scripts/check_joint_product_sieve.py)
- **An exact test for triples of trinomial roots.** For $T=X^n+X^a+1$ with $\gcd(n,a)=1$, let $D=n^2-na+a^2$. The roots in product-one triples form disjoint three-cycles among the roots of $\gcd(T,X^D-1)$. The only exceptions in this gcd are the two nontrivial cube roots of unity, if present. Thus one polynomial gcd detects both inverse pairs and triples. For every $Q=2^s$, the trinomial $X^{Q+3}+X^Q+1$ and its reciprocal pass all three tests. [Proof and counts](results.pdf#page=13) · [Lean root-order bound](GF2Sparse/TripleRoots.lean) · [Independent exterior-power check](scripts/check_trinomial_triples.py)
- **Five terms passing the first three tests.** For every $Q=2^s$ with $s\ge3$, the squarefree pentanomial $F_Q=X^Q+X^5+X^3+X^2+1$ has no three roots with product 1, even with repetition. Odd substitutions $F_Q(X^m)$ retain this property and give every degree divisible by eight. The examples in degrees 8 and 16 are primitive. [Proof in the note](results.pdf#page=14) · [Lean proof in every multiple of eight](GF2Sparse/DyadicTriples.lean) · [Reproduce the polynomial certificate](scripts/check_dyadic_triples.py)
- **Five terms in degrees near powers of two.** The same lower terms $X^5+X^3+X^2+1$ pass the first three tests in every degree $2^s+7$ and $2^s+9$. For eleven offsets $d$ in total, the exact criterion in degree $n=2^s+d>5$ is $n\not\equiv0,5\pmod7$. Lean verifies the full primitive order in degree $265=2^8+9$. [Proof and offsets](results.pdf#page=15) · [Degree-265 primitive witness](GF2Sparse/ShiftedExample.lean) · [Reproduce the classification](scripts/check_shifted_triples.py)
- **Four exterior powers with one gcd.** Let $D$ be the squarefree polynomial whose roots are all pair products, including squares. The first four tests pass exactly when $D$ is coprime to its reciprocal. The algorithm only needs powers of $X$ modulo the original polynomial. The dyadic five-term construction passes rank four in degrees $8,16,32,64,128,256,512,1024$. Its first failure in degrees 32, 64, 128 and 1024 is rank five. [Proof and algorithm](results.pdf#page=16) · [Lean lemma on products with repetition](GF2Sparse/RootProducts.lean) · [Lean quintic factor criterion](GF2Sparse/DyadicFactors.lean) · [Reproduce the fourth test](scripts/check_pair_products.py)
- **The fourth test is periodic in the dyadic exponent.** Every root in a product-one quartet of $F_{2^s}$ has degree at most 62,500. Consequently the fourth test depends only on $s$ modulo $\operatorname{lcm}(1,\ldots,62500)$. This gives infinite progressions of exponent-gcd-one pentanomials passing the first four tests and an infinite progression whose first failure is rank five. [Proof of periodicity](results.pdf#page=17) · [Exact finite-field calculation](scripts/check_quartic_period.py)
- **Four tests in every multiple of eight.** No four roots of $F_{2^s}=X^{2^s}+X^5+X^3+X^2+1$ have product 1, even allowing repetitions. For $s\ge3$ and odd $m$, every $F_{2^s}(X^m)$ passes the first four tests. The first failure is exactly rank five when $s\equiv0,1,2\pmod5$. Three binary resultants leave just four quartics to rule out. [Proof in the note](results.pdf#page=18) · [Exact resultant calculation](scripts/check_dyadic_quartets.py)

The Lean target for an all-degree proof is `GF2Sparse.Conjecture`. The gap is to force exact order $2^n-1$ for at least one candidate in each degree. That order implies irreducibility by exhausting all nonzero residues of the quotient. [Formal statement and order criterion](GF2Sparse/Basic.lean)

The equivalent Ore target asks for a constant-one irreducible of degree $2^s-1$ for every $s>0$, using at most five exponents of the form $2^i-1$. The Lean theorem `conjecture_iff_sparseOreIrreducible` converts a proof of this target directly into the original conjecture. [Formal equivalence](GF2Sparse/OreConjecture.lean)

## Contributing

The 20 pentanomials in the large-degree table, through degree 41,521, all have offline proofs of primitivity. NTL and FLINT independently verified all 108 factor-index powers. In degree 35,737 the two archived PRIMO chains prove the 702-digit and 9,927-digit primes. The degree-22,327 row uses the 6,616-digit prime already verified in the subfield calculation. [Large-degree table](data/mers-project-large-orders.json) · [Verifier](scripts/check_mers_project_orders.py)

Choose a degree and run the command below for the full check. It verifies the integer certificates with PARI/GP and the polynomial powers with FLINT, then reports the root order. The cache retains each downloaded chain after it passes verification. Add `--defer-largest` to reproduce the polynomial checks and all smaller prime proofs offline. Use `--powers-only` for just the factor product and polynomial powers.

```bash
uv run --no-project --with python-flint==0.9.0 python scripts/check_mers_project_orders.py \
  --table data/mers-project-large-orders.json --degree 35737
```

In degrees 25,243, 25,933, 28,381, 28,771, 32,531 and 35,339, every trinomial is reducible. A primitive witness of weight at most five in any of these degrees must therefore have five terms. The proof uses Swan's theorem and explicit divisors of degree at most eight before substitution. [Proof](results.pdf#page=310)

In degree 41,681, all seven irreducible trinomials up to reciprocation and the pentanomial with taps $(5535,11070,36146)$ are primitive. The 1,398-record certificate proves the 12,495-digit fourth factor prime, giving minimum weight three. In degree 53,381, NTL and FLINT verified the polynomial powers for the pentanomial with taps $(11562,23124,41819)$. PARI checked the 1,726-record PRIMO chain for the 16,008-digit fourth prime factor through its terminal prime. The four index tests exhaust the factorization. Swan's theorem and an explicit cubic divisor exclude every trinomial, giving minimum weight five. [Supports and order factors](data/mers-project-extension-orders.json) · [Proof and trinomial lists](results.pdf#page=363) · [Degree 41,681 certificate](https://factordb.com/cert/1100000000776586446) · [Degree 53,381 certificate](https://factordb.com/cert/1100000000888500230)

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_mers_project_orders.py \
  --table data/mers-project-extension-orders.json --degree 41681 --degree 53381
~~~

Degrees 42,991 and 44,431 both have minimum primitive weight three. Up to reciprocation, every irreducible trinomial in these degrees is primitive. The taps are 5,856, 7,942 and 18,886 in degree 42,991, and 8,848 and 14,400 in degree 44,431. The pentanomials with taps $(7480,14960,35511)$ and $(6565,13130,37866)$ are primitive as well. NTL and FLINT agree on all seven witnesses. PARI checked the archived chains for the 11,943-digit and 13,231-digit order primes. [Degree-42,991 proof](results.pdf#page=413) · [Degree-44,431 proof](results.pdf#page=416) · [Witnesses and factors](data/complementary-order-witnesses.json) · [Complete trinomial census](data/mers-project-trinomial-census.csv)

~~~bash
uv run --no-project --with python-flint==0.9.0 python scripts/check_mers_project_orders.py \
  --table data/complementary-order-witnesses.json
~~~

The degree-1229 elliptic pentanomial with interior taps $(136,683,819)$ and its reciprocal share one order. Seven projected logarithms of relative degrees $2,6,13,15,15,16,17$ determine it. The smallest input is the degree-eight binary mask `0x15f`. The other six can be expanded into smaller factors. The combined task then has 4,404 logarithms, all of relative degree at most 15. The checker exports the targets and coefficients. Add `--logs answers.csv` with columns `mask,exponent` to verify any subset. A complete set gives the exact index, and index one proves both pentanomials primitive. [Seven inputs](data/degree-1229-elliptic-split-seven.json) · [Proof](results.pdf#page=187)

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_power_images.py --split elliptic-seven
~~~

Four equations give alternatives for the degree-eight input `0x15f`. One uses five other degree-eight logarithms. A second uses one degree-eight, one degree-12 and 66 degree-16 logarithms. Two further equations each need only two logarithms, of binary degrees 84 and 473 or 117 and 377. The four lists of unknowns are disjoint. Each command exports the exact coefficients and accepts the same answer CSV. [Five- and 68-input equations](results.pdf#page=190) · [Two-input equations](results.pdf#page=205)

There is a limit to the original degree-five substitution. Even given the other six inputs for the pentanomial, the reference tables, every iteration of the substitution and all linear Hermitian equations at $q=1024$ allow every possible value for this one logarithm. The two-input equations each supply an independent constraint on that system. The logarithm itself is still open. [Proof](results.pdf#page=205) · [Reproduce the branch and rank checks](scripts/check_1229_octic_obstruction.py) · [Lean algebra](GF2Sparse/QuinticIsogeny.lean)

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_elliptic_descent.py --octic isogeny --json
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_elliptic_descent.py --octic frobenius --json
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_elliptic_descent.py --octic binary-32 --json
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_elliptic_descent.py --octic binary-128 --json
~~~

An alternative quotient uses eight logarithms of relative degrees $3,3,6,7,9,11,18,19$. Its two cubic inputs reduce to 299 quadratic logarithms. Lowering all eight gives 5,391 inputs of binary degree at most 190, each with smaller relative degree or the same relative degree and smaller binary degree than its parent. [Eight inputs](data/degree-1229-elliptic-split-eight.json) · [Pencil certificates](data/degree-1229-elliptic-pencils.json)

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_power_images.py --split elliptic-eight
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_elliptic_descent.py --eight
~~~

An independent quotient uses ten logarithms of relative degrees $7,9,11,12,13,14,17,19,19,20$. Export it with `--split elliptic`. [Ten inputs](data/degree-1229-elliptic-split.json)

The ten inputs also have a decomposition into 5,064 smaller logarithms. Every remaining factor has relative degree at most 13. To work on one of the original factors, use `--target 0x7d397`, for example. Add `--json` to export the masks and coefficients, or `--logs answers.csv` to check partial answers. [Pencil certificates](data/degree-1229-elliptic-pencils.json) · [Descent checker](scripts/check_1229_elliptic_descent.py)

~~~sh
g++ -O3 -std=c++17 scripts/degree_1229_dyadic.cpp -lntl -lgmp -o /tmp/gf2-elliptic-dyadic
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_elliptic_descent.py --lower-seven --backend /tmp/gf2-elliptic-dyadic
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_elliptic_descent.py --lower-eight --backend /tmp/gf2-elliptic-dyadic
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_elliptic_descent.py --backend /tmp/gf2-elliptic-dyadic
~~~

All 3,087 degree-130 and degree-150 factors in the seven-input expansion have a further reduction. Their new bounds over $\mathbb F_{2^{20}}$ are 12 and 14 respectively. The other factors in the expansion have relative degree at most nine. These commands check coverage and all 3,087 certificates, then export one explicit logarithm equation. [Pencil coefficients](data/degree-1229-elliptic-real-pencils.json.gz) · [Verification](scripts/check_1229_elliptic_real_pencils.py) · [Determinant search](scripts/find_1229_real_pencil.py)

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_elliptic_descent.py --lower-seven --backend /tmp/gf2-elliptic-dyadic --json > /tmp/gf2-elliptic-seven.json
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_elliptic_real_pencils.py --frontier /tmp/gf2-elliptic-seven.json --jobs 4
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_elliptic_real_pencils.py --expand 0x400412f00f4ddc3dfcdb785dea7b13943256ed
~~~

The ten-input route reaches relative degree 12 and binary degree 240. The first command reconstructs the original expansion. The second checks its 23 degree-260 halvings and all 23,667 subsequent real pencils. Use `--ten --expand MASK` to export one equation and `--logs answers.csv` to check any known exponents for it. [Complete certificate](data/degree-1229-elliptic-ten-real-pencils.json.gz)

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_elliptic_descent.py --backend /tmp/gf2-elliptic-dyadic --json > /tmp/gf2-elliptic-ten.json
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_elliptic_real_pencils.py --ten --frontier /tmp/gf2-elliptic-ten.json --backend /tmp/gf2-elliptic-dyadic --jobs 4
~~~

Four degree-1229 candidates share one discrete logarithm task. The JSON gives the binary field modulus, a base of order $C$, and the target as hexadecimal polynomial masks with bit $i$ as the coefficient of $X^i$. Find an integer $0\le e<C$ with $\mathrm{base}^e=\mathrm{target}$ in that field. Replace `--task` with `--log E` to check an answer. The checker computes the exact index of all four roots, and an index of one proves all four primitive. [Download the task](data/degree-1229-seventh-power-task.json)

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_power_images.py --task
~~~

Every irreducible degree-1229 pentanomial has also had its roots compared with 1,304,685 elements of known order. Across all signed powers with absolute exponent below 36,871, none gives a Frobenius conjugate of a reference element. Among the pentanomials themselves, the seventh-power pair above and its reciprocal are the only transfers by an odd positive power greater than one in that range. Both native and portable builds reproduce the 11,783,025,210 oriented power checks. [Proof](results.pdf#page=200) · [Trace sieve and exact checks](scripts/census_1229_power_transfers.cpp) · [Census driver](scripts/check_1229_power_transfers.py)

Allowing powers on both sides, $r^u=s^v$ for $0<|u|,|v|\le1229$, still gives only the seventh-power pair after squaring, inversion and cancellation. The union of these powers and their conjugates across the 639,144 surviving pentanomials has exactly 483,087,188,936 elements. If 1229 is a counterexample, at least 32,205,913,046 of these elements must lie in one proper subgroup. [Rational-power census](results.pdf#page=205)

~~~sh
g++ -O3 -std=c++17 -march=native -fopenmp scripts/census_1229_power_transfers.cpp -lntl -o /tmp/gf2-power-transfers
uv run --no-project --with numpy --with python-flint==0.9.0 python scripts/check_1229_power_transfers.py /tmp/gf2-power-transfers
uv run --no-project --with numpy --with python-flint==0.9.0 python scripts/check_1229_power_transfers.py /tmp/gf2-power-transfers --sparse-ratios
~~~

A verified split uses six factor logarithms, of degrees 5, 7, 9, 11, 19, and 21 over $\mathbb F_{2^{20}}$. The task file includes the base, each binary polynomial mask and its signed coefficient, the known offset, and an irreducible relative factor for each mask. Add `--logs answers.csv` to check any subset, using a CSV with columns `mask,exponent`. A complete submission gives the common index. A second six-factor split has relative degrees 9, 11, 11, 13, 20, and 20. Select it with `--split degree-20`. The earlier nine-factor certificate is available with `--split 9`. [Six tasks including a quintic](data/degree-1229-seventh-power-split-six.json) · [Six tasks through degree 20](data/degree-1229-seventh-power-degree20.json) · [Nine-factor alternative](data/degree-1229-seventh-power-split.json) · [Field identities](results.pdf#page=158)

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_power_images.py --split 6
~~~

The degree-20 split also gives a task for the common root order with **2,144 logarithms of relative degree at most eleven**. Its 2,058 degree-ten factors each have a verified split into factors of relative degree at most five. The quintic in the other six-factor split gives a choice of 275 quadratics and 149 cubics, or 76,921 quadratics. Add `--json` to export a task and `--logs answers.csv` to verify partial answers. Select a cubic by passing its binary mask to `--task`. [Factor identities](results.pdf#page=161) · [Cubic pencils](data/degree-1229-seventh-power-cubic-pencils.json) · [Degree-halving indices](data/degree-1229-seventh-power-halvings.json.gz)

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_seventh_descent.py
uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_seventh_descent.py --task quintic
uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_seventh_descent.py --task quintic --quadratics
~~~

Build the NTL checker to replay the 2,058 indices. To expand a single degree-ten factor, supply the same backend and pass its binary mask to `--task`.

~~~sh
g++ -O3 -std=c++17 scripts/degree_1229_dyadic.cpp -lntl -o /tmp/gf2-dyadic
uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_seventh_descent.py --audit-branches --backend /tmp/gf2-dyadic
~~~

The interpolated root task has 4,278 factors. Of these, 2,438 have individual certificates reducing them to relative degree at most five. The remaining larger inputs consist of 147 of degree seven, 49 of degree nine and one of degree eleven. The command below lists all 197 with their binary masks and degrees. Add `--real-pencils` to the branch audit above to replay all 2,438 certificates. [Interpolation proof](results.pdf#page=163) · [Three interpolants and the additional indices](data/degree-1229-seventh-power-real-pencils.json) · [Reproduce the odd-degree interpolants by index](scripts/find_1229_hermitian_descent.py)

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_seventh_descent.py --real-pencils --json |
  jq -r '.remaining[] | select(.relative_degree > 5 and .halving_index == null) | [.mask_hex, .relative_degree] | @tsv'
~~~

A degree-ten pencil over $\mathbb F_{2^{20}}$ eliminates the last degree-eleven input. The resulting root task has 6,278 logarithms. Applying its 2,840 indexed halvings leaves 296 logarithms of degree seven and 169 of degree nine above degree five. A contributor can export this task, verify one factor by its mask, or reconstruct the degree-ten pencil at search plane 1,864. [Proof](results.pdf#page=165) · [Pencil and halving indices](data/degree-1229-seventh-power-decic.json) · [Finder](scripts/find_1229_trace_pencil.py)

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_seventh_descent.py --decic-pencil --json
uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_seventh_descent.py --decic-pencil --audit-branches --backend /tmp/gf2-dyadic
uv run --no-project --with numpy --with python-flint==0.9.0 python scripts/find_1229_trace_pencil.py 0x151b5b924e9b7af9a64c4bc701f2cd3b7fad0fa96c74a542124af1f9 --start 1864
~~~

To reproduce the six-factor discovery, build the NTL finder and search index 6618. The three arguments after `--smooth` specify the maximum relative factor degree, the starting index, and the number of indices. Different computers can search disjoint intervals. Each output line is a quotient that the Python checker can certify on its own. [Finder](scripts/find_1229_known_offset.cpp)

~~~sh
g++ -O3 -std=c++17 -fopenmp scripts/find_1229_known_offset.cpp -lntl -o /tmp/gf2-offset
uv run --no-project --with python-flint==0.9.0 python scripts/prepare_1229_single_log.py --taps 166 249 332 |
  jq -r '.model_modulus_hex, .sparse_root_in_model_hex' |
  /tmp/gf2-offset --smooth 21 6618 1 > /tmp/gf2-split-six.json
uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_power_images.py --check-split /tmp/gf2-split-six.json
~~~

To work directly on either cubic value, choose `--v 256` or `--v 400`. The command exports the field modulus, the projected primitive base, the projected cubic and its two linear components. Submit either a single exponent with `--cubic-log` or both exponents with `--linear-logs` to verify the sparse root's exact index. [Rational coordinate checker](scripts/check_1229_rational_cubics.py)

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_rational_cubics.py --v 400
~~~

To verify either quaternary logarithm table by direct powering, compile the NTL backend and select `--q 512` or `--q 1024`. Add `--orders` to reproduce the selected table’s full order and weight census. The last command exports the task for the four seventh-power candidates using the table's primitive normalization. For the original two candidates use `--task product` or `--task seroussi`. Supply `--log E` to verify a submitted exponent and obtain the sparse root's exact index. [Model checker](scripts/check_1229_quaternary_models.py) · [Independent binary-field verification](scripts/degree_1229_quaternary_logs.cpp)

~~~sh
g++ -O3 -std=c++17 -fopenmp scripts/degree_1229_quaternary_logs.cpp -lntl -o /tmp/gf2-quaternary-logs
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_quaternary_models.py --verify-logs /tmp/gf2-quaternary-logs
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_quaternary_models.py --q 1024 --verify-logs /tmp/gf2-quaternary-logs
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_quaternary_models.py --model 21149 --task product
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_quaternary_models.py --task seventh-power --norm-base
~~~

To verify the larger system's full-rank recurrence from the archived moments, run the first command below. To verify that those moments come from the published circle equations, use the next three commands to rebuild the matrix and its sequence. The checker verifies the matrix digest. The uncompressed sequence has SHA-256 `a4def8fc75eaf20affd87f693bd5e14b6d29b2373169178b3a481dec342cd57a`. [Circle parameters](data/degree-1229-q1024-quaternary-pencils.bin.gz) · [Verification digests](data/degree-1229-q1024-quaternary-rank.json)

~~~sh
uv run --no-project --with numpy --with sympy --with python-flint==0.9.0 python scripts/check_1229_quaternary_pencils.py --q 1024 --rank
uv run --no-project --with numpy --with sympy --with python-flint==0.9.0 python scripts/check_1229_quaternary_pencils.py --q 1024 --rebuild --matrix /tmp/gf2-q1024-quaternary.bin
g++ -O3 -march=native -fopenmp scripts/wiedemann_943.cpp -o /tmp/gf2-wiedemann
/tmp/gf2-wiedemann --phase1 /tmp/gf2-q1024-quaternary.bin /tmp/gf2-q1024-quaternary.seq 12
sha256sum /tmp/gf2-q1024-quaternary.seq
~~~

To reproduce the linear system, rebuild its circle census and coefficient matrix. The solver computes the normalized exponents and checks the rank modulo the unfactored cofactor. The last command compares its output with the published table and checks every circle equation. [Pencil census and matrix builder](scripts/check_1229_quaternary_pencils.py) · [Wiedemann solver](scripts/wiedemann_943.cpp)

~~~sh
uv run --no-project --with numpy --with sympy --with python-flint==0.9.0 python scripts/check_1229_quaternary_pencils.py --rebuild --matrix /tmp/gf2-q512.bin
g++ -O3 -march=native -fopenmp scripts/wiedemann_943.cpp -o /tmp/gf2-wiedemann
/tmp/gf2-wiedemann --phase1 /tmp/gf2-q512.bin /tmp/gf2-q512.seq 12
uv run --no-project --with python-flint==0.9.0 python scripts/phase2_minpoly.py --seq /tmp/gf2-q512.seq --out /tmp/gf2-q512.poly --certify-rank
/tmp/gf2-wiedemann --phase3 /tmp/gf2-q512.bin /tmp/gf2-q512.poly /tmp/gf2-q512.sol 12
uv run --no-project --with numpy --with sympy --with python-flint==0.9.0 python scripts/check_1229_quaternary_pencils.py --solution /tmp/gf2-q512.sol --check-logs
~~~

To work in a model with a linear cofactor, export a sparse-root task over $\mathbb F_{1024}$. The task packs polynomial coefficients into ten-bit groups, starting with the constant coefficient. Find $e$ with $\mathtt{base}^e=\mathtt{target}$ modulo the relative modulus. This is the same forward exponent as in the certified binary model. The final command checks a submitted value and computes the sparse root's exact index. [Model verifier](scripts/check_1229_height_two.py) · [Model search](scripts/find_1229_height_two.cpp)

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_height_two.py --jobs 4
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_height_two.py --model 3 1019 --task product
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/prepare_1229_single_log.py --candidate product --forward-log DECIMAL
~~~

For the linear-norm system, list the split pencils in one model and export a signed equation by its ten-bit parameters. The equation's labels are twenty-bit masks for constants in $\mathbb F_{2^{20}}$, using the smaller of the two conjugate masks. Pass any label to `--linear` to export its projected field element, subgroup base and modulus. The first command independently checks the counts in all five models. [Relation checker](scripts/check_1229_height_two_relations.py)

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_height_two_relations.py --audit
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_height_two_relations.py --model 3 1019 --parameters > split-pencils.csv
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_height_two_relations.py --model 3 1019 --pencil 0 1
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_height_two.py --model 3 1019 --linear 0x2
~~~

To reduce an individual linear norm to generators, use its twenty-bit label. The coefficients in the output are full exponents modulo $2^{1229}-1$. They also apply to the projected logarithms. The example checks the identity $N(x)=N(x+\mathtt{0xc2efe})^{-2048}$ in the specified field. Use `--leaves` to list every generator. [Pullback checker](scripts/check_1229_height_two_pullback.py)

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_height_two_pullback.py --model 6 246 --reduce 0 --field-check
~~~

To check whether the linear pencil method solves a quadratic, look up its binary mask. Add the NTL backend to obtain a directly verified `mask,exponent` CSV row. Use `--task task.json` to check a contributor task or `--rebuild` to repeat the complete census. [Census checker](scripts/check_1229_terminal_census.py) · [Finite-field arithmetic and factorization](scripts/degree_1229_terminal_census.cpp)

~~~sh
g++ -O3 -std=c++17 scripts/degree_1229_terminal_census.cpp -lntl -o /tmp/gf2-terminal
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_terminal_census.py --backend /tmp/gf2-terminal --mask 0x1025e3100bf
~~~

Use `--export-all logs.csv` with the same backend to reconstruct all 1,214,007 exponents. The following commands also check every exponent, exact order and minimal-polynomial weight in the original binary field. The `--fibers` audit counts the solved quadratic fibers available to a second pencil.

~~~sh
g++ -O3 -std=c++17 -fopenmp scripts/census_1229_factor_base.cpp -lntl -o /tmp/gf2-orders
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_terminal_census.py --backend /tmp/gf2-terminal --power-backend /tmp/gf2-orders --orders
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_terminal_census.py --backend /tmp/gf2-terminal --fibers
~~~

To work on a single branch of the degree-1229 problem, export a degree-16 task with `--halve --json`, then pass any of its remaining masks to the NTL checker. It produces a smaller task with the same `mask,exponent` CSV submission format. The product branch in the example below already extends to quadratics. Adding `--census` to the sample command enumerates the linear Hermitian pencils for all 1,058,817 quadratic masks. [Degree-halving checker](scripts/check_1229_dyadic.py) · [NTL backend](scripts/degree_1229_dyadic.cpp) · [Sample branch certificates](data/degree-1229-dyadic-sample.json.gz)

~~~sh
g++ -O3 -std=c++17 scripts/degree_1229_dyadic.cpp -lntl -o /tmp/gf2-dyadic
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_log_descent.py --task product --halve --json
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_dyadic.py --backend /tmp/gf2-dyadic --candidate product
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_dyadic.py --backend /tmp/gf2-dyadic --parent 0x10012a066403a92ecc429020b41280eced2ba647f --json
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_dyadic.py --backend /tmp/gf2-dyadic --sample
~~~

Each degree-16 parent also has a compact index for every degree-eight child. Use `--candidate product --depth 3` or `--candidate seroussi --depth 3` to replay an entire candidate. The first command below checks all 1,029 degree-eight pencils under a single parent. The second reconstructs the selected pencil, multiplies out its unprojected identity in the original binary field, and exports its quartic logarithms. [All 4,235,364 indices](data/degree-1229-dyadic-level3.bin.gz)

~~~sh
parent=0x100025fa5082778e43947101d9faeb698dae872213daf86a5f4905d7971915636b233741c429cfdf7
child=0x10012a066403a92ecc429020b41280eced2ba647f
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_dyadic.py --backend /tmp/gf2-dyadic --parent "$parent" --depth 3
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_dyadic.py --backend /tmp/gf2-dyadic --parent "$parent" --child "$child" --json
~~~

To certify the Seroussi pentanomial using one logarithm, solve the single row in the degree-57 task. The product candidate has a degree-58 task in the same field. Use the binary polynomial marked `mask_hex` in `remaining` and find $e$ satisfying $(x^K)^e=P(x)^K$. The checker accepts a CSV with header `mask,exponent`, verifies the exponent by powering in the field, and computes the original sparse root's exact index. Index one certifies primitivity. [Seroussi task](data/degree-1229-seroussi-known-offset-task.json) · [Product task](data/degree-1229-product-known-offset-task.json)

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_log_descent.py --task seroussi --norm-form known-offset --json
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_log_descent.py --task seroussi --norm-form known-offset --logs my-logs.csv
~~~

To search for a smaller single-factor task, build the NTL finder. Its five arguments give the maximum binary numerator degree, maximum denominator degree, maximum relative degree of the remaining factor, starting index and number of indices. Disjoint index intervals can run on different computers. The example reproduces the Seroussi witness at index 811. For the product witness use the product input and index 77922. The final command verifies a discovery and exports it as a contributor task. [Finder](scripts/find_1229_known_offset.cpp)

~~~sh
g++ -O3 -std=c++17 -fopenmp scripts/find_1229_known_offset.cpp -lntl -o /tmp/gf2-offset
jq -r '.model_modulus_hex, .sparse_root_in_model_hex' data/degree-1229-single-log-seroussi.json | /tmp/gf2-offset 1200 40 58 811 1 > /tmp/gf2-offset.json
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_log_descent.py --task seroussi --offset-certificate /tmp/gf2-offset.json --json
~~~

For a two-person split of the degree-1229 problem, each contributor can take one irreducible from `--norm-form pair31`. Use `pair32` for two power-of-two degrees, or `single62` or `single64` for one factor. The coefficients in each JSON export convert the submitted exponents directly to the logarithm of the original pentanomial root. Completing any one form gives its exact group index. Both candidate names, `product` and `seroussi`, work in all four forms. [Irreducible factors over the constant field](data/degree-1229-q1024-norm-quotients.json) · [Proof and scope of the minimum](results.pdf#page=124)

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_log_descent.py --task product --norm-form pair31 --json
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_log_descent.py --task product --norm-form pair31 --logs my-logs.csv
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_norm_height.py
~~~

To work on one factor of a degree-1229 pentanomial, pick a row from either eleven-factor task. For its binary polynomial $P$, find $e$ with $(x^K)^e=P(x)^K$ modulo the supplied field polynomial. Each file gives $x^K$, $K$, $C$, and every remaining coefficient. The checker takes a CSV with header `mask,exponent` and any subset of the rows. The mask can be hexadecimal or decimal. It verifies each exponent, then removes that row and updates the known part of the target logarithm. [Seroussi rows](data/degree-1229-seroussi-descent-task.json) · [Product rows](data/degree-1229-product-descent-task.json)

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_log_descent.py --task seroussi --json
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_log_descent.py --task seroussi --logs my-logs.csv
~~~

For a smaller starting problem, the Seroussi factor with mask `0xd3` has a further decomposition into 44 logarithms of relative degree at most three. Run the same command with `--task seroussi-0xd3 --json` to get those rows. The product factors `0xbf` and `0x35d5` have analogous tasks called `product-0xbf` and `product-0x35d5`. Running the checker without arguments verifies all decompositions. [Norm identities](results.pdf#page=120)

To work entirely with quadratics, start with one of the 126 rows for the product factor `0x93f1`. Each row can be submitted independently with `--logs my-logs.csv` on the same task. The degree-seven Seroussi task also has a two-row version for contributors working on higher degrees. The last command below reconstructs one of the three solved exponents from known linear logarithms. [126 product rows, compressed JSON](data/degree-1229-product-93f1-quadratics.json.gz) · [534 Seroussi rows, compressed JSON](data/degree-1229-seroussi-144f-quadratics.json.gz) · [Hermitian pencil certificates](data/degree-1229-hermitian-descents.json) · [Pencil search](scripts/find_1229_hermitian_descent.py) · [Derivation](results.pdf#page=121)

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_log_descent.py --task cubic-0x93f1 --json
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_log_descent.py --task seroussi-0xd3 --expand-cubics --json
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_log_descent.py --task seroussi-0xd3-binomial --json
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_log_descent.py --task quadratic-0x17fa03989a9 --terminal-orders
~~~

The search below enumerates the determinant cubic for the product target. It finds 1,080 projective rank-two matrices, 113 of which leave only factors of degree at most two on the substitution side. Replacing the mask with `0x144f` checks the Seroussi cubic. For a quadratic mask, the same command solves the linear equations for a direct reduction to the original factor base. All 126 product rows give four independent equations, which rules out a single Hermitian circle for every one of them. Among the Seroussi rows, five verified relations give exact sums of two quadratic logarithms. For example, the task `quadratic-0x13f` expresses the octic mask `0x13f` using the single octic mask `0x1c3` and a known offset.

~~~sh
uv run --no-project --with sympy --with numpy --with python-flint==0.9.0 python scripts/find_1229_hermitian_descent.py 0x93f1
uv run --no-project --with sympy --with numpy --with python-flint==0.9.0 python scripts/find_1229_hermitian_descent.py --audit-quadratics data/degree-1229-product-93f1-quadratics.json.gz
uv run --no-project --with sympy --with numpy --with python-flint==0.9.0 python scripts/find_1229_hermitian_descent.py --audit-cubics
~~~

Two degree-1229 logarithm problems are ready to download. The product candidate has interior taps $27,50,77$, and the Seroussi candidate has $2,6,15$. Each file gives a base $b$ and target $t$ in the same certified $q=1024$ field. A solution to $b^d=t$ gives the exact index $\gcd(d,C)$ of that sparse root, where $C$ is the supplied cofactor. An index of one certifies the pentanomial. [Product candidate input](data/degree-1229-single-log-product.json) · [Seroussi candidate input](data/degree-1229-single-log-seroussi.json)

To reconstruct the product candidate input, run

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/prepare_1229_single_log.py --candidate product
~~~

Append `--forward-log DECIMAL` to check a computed $d$. Use `--reverse-log DECIMAL` for an exponent satisfying $t^e=b$. The same command accepts `--candidate seroussi` or `--taps A B C` for three increasing interior exponents. It checks irreducibility and all four known-prime order tests before printing a task.

For every sufficiently large odd $n$ and fixed cutoff $B$, there are at least $c_B n\varphi(n)$ two-odd-tap supports that pass the squarefreeness, inverse-pair and small-factor tests in both degrees $n$ and $n+2(u+v)$. Exactly one of those degrees has an odd factor count for that support. As a consequence, a positive proportion of odd degrees have at least $c_B n^2$ supports passing all four tests together. Lean verifies the cyclic coprimality test for squarefreeness. [Proof](results.pdf#page=90) · [Lean criterion](GF2Sparse/ReciprocalSieve.lean) · [Paired-degree checker](scripts/check_odd_tap_parity.py)

In odd degree $n$, a single inverse modulo $Y^{(u+v)/2}+1$ determines whether $X^n+(1+X^u)(1+X^v)$ is squarefree and, if so, the parity of its factor count when both taps are odd. If $(u+v)/2$ is odd, raising the degree by $2(u+v)$ reverses that parity. Together with the even-tap formulas, this covers every product support in odd degree. The checker agrees with direct factorization on all 21,327 two-odd-tap supports through degree 128. [Proof](results.pdf#page=88) · [Cyclic inverse checker](scripts/check_odd_tap_parity.py)

At degree 1229, 51,671 of the 376,382 product pentanomials are squarefree with an odd factor count. Of these, 25,406 also avoid inverse pairs and factors through degree five. The two-odd-tap family supplies 44,187 and 21,961 of these counts, respectively, and contains 393 of the 449 irreducibles. Independent full factorizations agree with the parity predictions on every support. [Six-degree counts](results.pdf#page=90) · [Irreducible supports](data/open-product-irreducibles.csv)

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_odd_tap_parity.py --degree 1229 --factor --joint --jobs 8
~~~

The divisor enumerator lists every odd-factor product pentanomial with an even tap in degrees congruent to 3 or 5 modulo eight. Its running time is $n^{1+o(1)}$. At degree 100,003 it finds 1,341,358 candidates among 1,875,025,000 supports. The exhaustive C++ scan produces the same sorted CSV. [Enumeration proof](results.pdf#page=87) · [Divisor enumerator](scripts/enumerate_even_tap_parity.py) · [Exhaustive comparison](scripts/check_even_tap_enumeration.cpp)

~~~sh
python3 scripts/enumerate_even_tap_parity.py 100003 --list > /tmp/gf2-divisors-100003.csv
g++ -O3 -std=c++17 -fopenmp scripts/check_even_tap_enumeration.cpp -o /tmp/gf2-even-tap-check
OMP_NUM_THREADS=8 /tmp/gf2-even-tap-check 100003 > /tmp/gf2-direct-100003.csv
cmp /tmp/gf2-divisors-100003.csv /tmp/gf2-direct-100003.csv
~~~

In odd degrees congruent to 3 or 5 modulo eight, among the $\Theta(n^2)$ product pentanomials with at least one even tap, only $n^{1+o(1)}$ have an odd number of factors. At degree 1229, parity rules exclude 274,649 of the 282,133 such supports. The remaining 7,484 contain 56 irreducibles, all of which pass the known order tests. Of the 449 irreducibles in the full product census, 393 have two odd taps. For prime degrees in these two classes, at least $c_B n\log n$ supports with an odd smaller tap pass the simultaneous sieve at each fixed cutoff $B$. [All even-tap formulas and six-degree counts](results.pdf#page=85) · [Odd smaller tap](results.pdf#page=83) · [Counting proof](results.pdf#page=82) · [Independent factorization checker](scripts/check_product_parity_sector.py)

FLINT independently factored all 282,133 degree-1229 supports in that calculation and agreed on every parity and every irreducible. The four disjoint sector values for distributing the replay across computers are `four`, `two-smaller`, `two-larger` and `both-even`. The combined replay is

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_parity_sector.py --degree 1229 --sector even-tap --factor --jobs 16
~~~

The simultaneous sieve also works with a cutoff that grows with the degree. For every fixed $0<\epsilon<1$, at least $n^{1-o(1)}$ candidates in each sufficiently large degree avoid every factor through $(1-\epsilon)\log\log n$, have odd factor count, and pass the inverse-root test. When $8\nmid n$, the cutoff can reach $\frac1{32}\sqrt{\log n/\log\log n}$. The proof uses natural logarithms. [Proof and parameters](results.pdf#page=80) · [Verify the seven classes with --gap-slices](scripts/check_joint_product_sieve.py)

For degrees divisible by eight, the simultaneous sieve has an exact factor-parity table. For $q=8$, its 63 exponent classes split into 21 with odd factor count, 21 with even count and 21 with repeated roots. Negating a squarefree class reverses its parity for every power of two $q\ge8$. The checker compares all 318 classes at $q=8,16$ with full factorizations. Lean proves the constructed examples in degrees 56 and 152 are primitive. [Parity formula](results.pdf#page=79) · [Lean certificates](GF2Sparse/ReciprocalSieve.lean) · [Reproduce with the --residues option](scripts/check_joint_product_sieve.py)

The cyclic inverse construction gives 21 certified primitive pentanomials, including $X^{2203}+X^{2117}+X^{656}+X^{168}+1$. Lean checks that example. The Python checker verifies all 21 full powers and 375 prime-index powers with `--primitive-examples`. [Witnesses](data/cyclic-parity-primitive.csv) · [Lean certificate](GF2Sparse/ParityExamples.lean) · [Verification code](scripts/check_cyclic_trinomial_parity.py)

For pentanomials with two odd exponents and all even exponents divisible by eight, a single coefficient of a cyclic polynomial inverse gives the factor parity whenever the half-gap between the odd exponents is odd. At degree 1229 this identifies 638,918 squarefree candidates with odd factor count among 1,290,708 supports with prime half-gap. The complete census finds 3,899 irreducibles in this family. All pass the five order tests, including the example with taps 88, 376 and 1155. [Discriminant proof](results.pdf#page=72) · [Parity and census checker](scripts/check_cyclic_trinomial_parity.py)

An exponent test rules out 38,390,964 pentanomials at degree 1229. If the three interior exponents are all 0 or 1 modulo four, the polynomial is reducible. More generally, a binary polynomial with constant term one supported in classes $\{0,s\}$ modulo four, with $s$ odd, is reducible in every degree congruent to 0, 3 or 5 modulo eight. [Proof](results.pdf#page=69) · [Discriminant and factorization check](scripts/check_two_residue_parity.py)

In degree 1229, every primitive witness of weight at most five must have exactly five terms. Proper factors exclude all 1,228 trinomials and, by power sampling, 1,866 pentanomial supports including every four-term arithmetic progression. The `--trinomials` option of the degree-1229 checker replays the complete exclusion. [Factor table](data/degree-1229-trinomial-factors.csv) · [Lean exclusion](GF2Sparse/Trinomial1229.lean) · [Proof](results.pdf#page=53)

Finding 16 degree-1229 survivors whose pairwise quotients each have full order after projection to the cofactor group would certify at least one primitive pentanomial. [Counting argument](results.pdf#page=197) · [Lean subgroup-cover proof](GF2Sparse/SubgroupCover.lean)

The following commands reproduce the degree-10 quadratic example and the 8,193 positions on each of the three degree-1229 sequences. The checker verifies the seed embeddings, the four known tests and the minimal-polynomial weights.

~~~sh
g++ -O3 -std=c++17 scripts/census_1229_parameter_weights.cpp -lntl -lgmp -o /tmp/gf2-parameter-weights
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_sparse_parameter_codes.py /tmp/gf2-parameter-weights
~~~

Every degree-1229 irreducible of weight below 521 has a root order divisible by a prime greater than 818,085,338,814,611,457. In the subgroup generated by the two primes below that bound, the minimum weights at orders 36,871, 46,703 and 1,721,986,313 are 605, 579 and 521. An independent check using field traces rules out weight five in all 1,401,128 conjugacy classes. [Counts and minimum witnesses](data/degree-1229-small-subgroup-weights.csv) · [Proof](results.pdf#page=65)

~~~sh
g++ -O3 -std=c++17 -fopenmp scripts/check_1229_subgroup_weights.cpp -lntl -lgmp -o /tmp/gf2-1229-weights
OMP_NUM_THREADS=16 /tmp/gf2-1229-weights
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_subgroup_traces.py
~~~

To verify the 75 Frobenius curves and repeat the scan of every degree-1229 pentanomial, run

~~~sh
c++ -O3 -std=c++17 -fopenmp scripts/census_1229_frobenius_curves.cpp -lntl -lgmp -o /tmp/gf2-frobenius-curves
uv run --no-project --with numpy --with sympy --with python-flint==0.9.0 python scripts/check_1229_frobenius_curves.py --census /tmp/gf2-frobenius-curves --jobs 6
~~~

The degree-1229 search checked 153,940,238 reciprocal pairs in 614 ranges by smallest tap. NTL tested all 31,863,827 sieve survivors directly and found zero divisors of $X^K+1$. Builds using hardware carryless multiplication and portable bit spreading agreed on every census row and every exception. Each program accepts an inclusive range or defaults to the full search. For complete output files, the Python checker's `--full-runs` option compares every row and requires all 614 ranges in each file. The commands below replay the last 15 ranges. With `--list`, the census emits every irreducible support in the range. A zero missing mask selects a candidate that passes all five order tests. [NTL power search](scripts/check_1229_known_subgroup.cpp) · [Irreducibility and order census](scripts/census_1229_pentanomials.cpp)

~~~sh
g++ -O3 -std=c++17 -fopenmp scripts/check_1229_known_subgroup.cpp -lntl -lgmp -o /tmp/gf2-known-subgroup
g++ -O3 -std=c++17 -march=native -fopenmp scripts/census_1229_pentanomials.cpp -lntl -lgmp -o /tmp/gf2-1229-census
/tmp/gf2-known-subgroup 600 614
/tmp/gf2-1229-census 600 614
/tmp/gf2-1229-census --list 600 614
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_pentanomial_census.py
~~~

The five other gaps through 1280 each have an irreducible product pentanomial with a partially certified order. The public JSON records its taps, the known prime factors, the exact remaining cofactor, and a divisor-search residue. For each candidate the checker proves that the root order includes the full known part and at least one cofactor prime above $10^{13}$. The five degrees can be investigated independently. [Open-degree candidates and cofactors](data/open-degrees-1231-1259.json) · [Checker](scripts/check_open_degrees.py)

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_open_degrees.py
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_subfield_products.py --bound-1243 --threads 4
~~~

The complete product-pentanomial search in these six degrees covers 2,304,082 supports. All 7,126 irreducibles have a root order divisible by a prime of the unresolved cofactor. Of these, 7,100 also contain every known prime power, including 449 in degree 1229. The support list gives $u,v$ for $X^n+(1+X^u)(1+X^v)$. A zero mask selects a candidate passing every test. The low bits mark failed tests for the distinct known primes in increasing order, and the next bit marks an order dividing the known part. NTL reproduces the counts or emits every support with `--list`. FLINT checks every listed polynomial independently. [Counts by degree](data/open-product-census.csv) · [All irreducible supports](data/open-product-irreducibles.csv) · [Order bounds](results.pdf#page=77)

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_open_product_census.py --parameters > /tmp/gf2-product-parameters
g++ -O3 -std=c++17 -fopenmp scripts/census_product_gaps.cpp -lntl -lgmp -o /tmp/gf2-product-census
OMP_NUM_THREADS=16 /tmp/gf2-product-census < /tmp/gf2-product-parameters
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_open_product_census.py --jobs 16
~~~

The semiprime census checks every eligible support in each degree. PARI/GP and NTL provide independent factorizations of the trinomials used in the proof. The Python checker also supports FLINT directly. To replay the census through 1280 with PARI/GP, or with the parallel NTL enumerator, run

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_subfield_census.py --through 1280 --gp gp
g++ -O3 -std=c++17 -fopenmp scripts/subfield_trinomial_factors.cpp -lntl -lgmp -o /tmp/gf2-subfield-factors
OMP_NUM_THREADS=8 uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_subfield_census.py --through 1280 --ntl /tmp/gf2-subfield-factors
~~~

All 639,166 irreducible degree-1229 pentanomials pass the first ten exterior-power tests. No product of one to ten conjugate roots equals one, even with repetitions. Within each polynomial the 23,270,993,347,436 products from subsets of at most five distinct roots, including the empty product, are all different. The integer checker enumerates 18,934,901,015 cyclic subset orbits for each of two order divisors. For a smaller-memory run, append a half-open range of residue classes to each command. The respective ranges are 0 through 16 and 0 through 20, with the upper endpoints excluded. [Ten-test proof](results.pdf#page=201) · [Full checker](scripts/check_1229_five_products.cpp) · [Lean product lemmas](GF2Sparse/RootProducts.lean) · [Earlier nine-test computation](scripts/check_1229_short_products.cpp)

~~~sh
g++ -O3 -std=c++17 -fopenmp scripts/check_1229_five_products.cpp -lgmpxx -lgmp -o /tmp/gf2-five-products
OMP_NUM_THREADS=16 /tmp/gf2-five-products 36871
OMP_NUM_THREADS=16 /tmp/gf2-five-products 46703
~~~

The upper bound on the first failing rank comes from counting the ones in binary multiples of a possible root order. The same calculation bounds the first failing ranks in degrees 1231, 1237, 1243, 1249 and 1259 by 597, 600, 603, 606 and 611 respectively, for candidates passing the known prime-index tests. To verify all six bounds and the subset counts for degree 1229, run

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_failure_ranks.py --all
uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_collision_ranks.py --frequencies
uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_cubic_failure.py --frequencies
uv run --no-project --with python-flint==0.9.0 python scripts/check_1229_joint_codes.py --field
~~~

The checker verifies the frequency exclusions modulo each cofactor and evaluates the bounds in rational arithmetic. [Frequency products](data/exterior-failure-frequency-products.json) · [Lean moment and counting bounds](GF2Sparse/FailureRanks.lean)

For a nonprimitive irreducible in even degree, the smallest nonempty subset of conjugates with product one has size exactly half the degree if and only if a power of two is minus one modulo the root index. A primitive trinomial of odd degree $m\ge3$ gives a five-term example in degree $2m$. The example $X^{4094}+X^{2050}+X^{2047}+X^6+1$ has root order $3(2^{2047}-1)$ and first fails at rank 2047. Starting from Brent and Zimmermann's degree-74,207,281 trinomial gives an irreducible pentanomial whose first failure is at rank 74,207,281. [Construction and proof](results.pdf#page=203) · [Exact checks](scripts/check_middle_rank_twists.py) · [Published trinomial](https://arxiv.org/abs/1605.09213)

The two degree-1229 candidate fields also admit a common polynomial coordinate. Let $r$ be the root of the selected candidate and $a=z+z^{-1}$ for an element $z$ of order 2459. To obtain the exact mask of $a$ in the power basis of $r$, run the command below. It checks $a\ne0$, $D_{2459}(a)=0$, and the degree-1229 period polynomial at $a$. Here $D_j(z+z^{-1})=z^j+z^{-j}$. The residues $\pm2^k$ for $0\le k<1229$ exhaust the nonzero residues modulo 2459, so $D_j(a)$ for each such residue is a known Frobenius power of $a$. Lean proves the signed Frobenius identity, the degree of every order-2459 period, and the subgroup step for an invertible coefficient. [Coordinate construction](scripts/period_coordinate.py) · [Lean proofs](GF2Sparse/GaussPeriod.lean)

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/period_coordinate.py
~~~

For a proof attempt, one open subproblem is to find a squarefree pentanomial in every sufficiently large degree that passes the first three exterior-power tests. The dyadic construction supplies four tests in every multiple of eight. The reciprocal-root sieve supplies the first two tests for all sufficiently large degrees. The third asks that no three distinct roots have product 1. Passing all ranks through half the prescribed degree on the same candidate proves it primitive. One explicit sequence of reducible pentanomials passes arbitrarily many tests. At degree 511 its polynomial has exactly seven factors of degree 73, and all factors in its degree-$2^{513}-1$ example have degree 262657. [Determinant criterion and sieve](results.pdf#page=11) · [Splitting-field obstruction](results.pdf#page=22) · [Lean factor degrees](GF2Sparse/ShortProducts.lean)

For the all-degree three-test problem it suffices to handle $p$ and $2p$ for each prime $p\ge5$. A squarefree, constant-one witness in either seed degree gives one in each odd multiple by substituting $X^m$ for $X$. Seeds 6 and 9 handle the remaining powers of three and their doubles, and the existing construction covers multiples of four. The signed-power theorem supplies some of these prime and twice-prime degrees. [Reduction and signed-degree proof](results.pdf#page=29)

The two degree-2047 trinomial lifts now have full order. Among the other sparse degree-11 seeds, two lift orders omit 47 and the remaining 42 pentanomial lifts pass all seven known prime-index tests. [Trinomial proof](results.pdf#page=172) · [Partial census of all 46 lifts](scripts/check_ore_2047.py)


For a Lean contribution, Section 28 gives an explicit normal basis in the field generated by an Ore root. The Vandermonde criterion for independence is formalized. The remaining step is to formalize the expansion of the Moore determinant that supplies its distinct nodes. [Written proof](results.pdf#page=35) · [Lean criterion](GF2Sparse/OreNorms.lean)

For work on the first unresolved degree, run the degree-1229 checker below. It prints the exact 284-digit cofactor. A factor of this integer would narrow the remaining order tests. A complete factorization, together with a nonidentity power for each remaining prime divisor, would certify the displayed pentanomial.

For the period-coordinate targets, a submission row `mask,exponent` means $B_{\rm mask}(a)=r^{\rm exponent}$ for the selected sparse root. Bit $i$ of the mask is the coefficient of $T^i$. Contributors can take disjoint rows. The checker accepts partial lists and verifies each supplied or derived exponent in the chosen field. [Download the 3,340 targets](data/degree-1229-period-local.csv) · [Earlier 3,380 targets](data/degree-1229-period-wheel.csv) · [Earlier 3,399 targets](data/degree-1229-period-compact.csv) · [Original 3,531 targets](data/degree-1229-period-targets.csv) · [Polynomial identities](data/degree-1229-period-relations.jsonl)

Contributors can also work entirely in the subgroup of order $C=(2^{1229}-1)/K$. With the `--projected` flag, a row supplies $0\le e<C$ satisfying $B_{\rm mask}(a)^K=(r^K)^e$. The four known prime factors of $K$ already divide the order of $r$, so each verified projected power proves membership in the original subgroup generated by $r$. Use one convention per invocation. Supply `--taps A B C` for any participating polynomial $X^{1229}+X^C+X^B+X^A+1$. For example, the support with interior taps 600, 609 and 615 passes all five checks. [Lean projection proof](GF2Sparse/GaussPeriod.lean) · [Submission checker](scripts/check_period_relations.py)

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_period_relations.py --local-floor --candidate seroussi --projected --logs my-projected-logs.csv
~~~

For a relation search, both candidate roots are available in two other power bases. With $q=1024$ and $y=x^q$, the field generator satisfies $x=(y^5+y^2+1)/(y^3+y)$. Norm circles and trace lines give 120 independent relations among binary polynomial values of degrees dividing 20. The $q=256$ model gives 21 relations in degrees dividing 16. The commands reconstruct the roots and export the $q=1024$ rows as pairs of polynomial masks and signed exponents. [Field moduli and sparse roots](data/degree-1229-frobenius-models.json) · [Relation parameters](data/degree-1229-circle-pivots.csv) · [Derivation and criterion for primitivity](results.pdf#page=66)

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_frobenius_models.py
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_circle_relations.py --q 1024 --relations > /tmp/gf2-circle-1024.jsonl
~~~

Allowing all centers in the auxiliary field gives 92,910 split circles up to binary conjugation. Their equations eliminate at least 4,096 of the 52,488 factor-base values modulo the full group order. The CSV contains the center, norm radius and six roots of each sextic, encoded as polynomial-basis integers. The checker computes a 10,296-bit integer determinant coprime to $2^{1229}-1$. Use `--minor 1536` for a shorter check. [Circle equations and proof](results.pdf#page=105)

~~~sh
g++ -O3 -std=c++17 scripts/enumerate_1229_translated_circles.cpp -o /tmp/gf2-translated-circles
/tmp/gf2-translated-circles --csv > /tmp/gf2-translated-circles.csv
uv run --no-project --with numpy --with sympy --with python-flint==0.9.0 python scripts/check_1229_translated_circles.py /tmp/gf2-translated-circles.csv --minor 4096
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_factor_generation.py --factors
~~~

The quadratic model uses a separate field of order $1024^{1229}$. Check the binary modulus, the constant-field embedding, and the two period-coordinate roots with PARI/GP.

~~~sh
python3 scripts/check_1229_quadratic_model.py
~~~

The forward models use a larger constant field for logarithm descent. The following command checks the six field degrees, the trap exclusions, and the norm identities for both sparse roots and all ten period targets of degree at most six. Each coefficient list starts at the constant term. Use `--quotients-only` to check the degree-16 quotients and their optimality.

~~~sh
python3 scripts/check_1229_forward_descent.py
~~~

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_period_relations.py --wheel
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_period_relations.py --wheel --candidate seroussi --logs /path/to/period-logs.csv
~~~

To regenerate all 2,345 degree-1229 rows, enumerate the smooth Dickson substitutions and factor three specified pairs of affine supports. [Dickson fibre enumeration](scripts/period_fibres.py) · [Affine support witnesses](data/degree-1229-period-supports.csv)

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/find_period_relations.py 1229 --factor-degree 16 --fibres --supports data/degree-1229-period-supports.csv > /tmp/gf2-period1229.jsonl
cmp /tmp/gf2-period1229.jsonl data/degree-1229-period-relations.jsonl
~~~

The period method has a complete degree-89 example. One supplied exponent and 214 polynomial identities recover all 71 values through degree eight and prove full order for both the Gauss period and the sparse root. The first command checks it. The second regenerates the relations. The search can also extend the degree-1229 relation file with `--seed`. [Working relation search](scripts/find_period_relations.py) · [Degree-89 certificate](data/degree-89-period-relations.jsonl)

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_period_relations.py --example-89
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/find_period_relations.py 89 --factor-degree 10 --target-degree 8 --spans 16 20 24 28 32 36 40 > /tmp/gf2-period89.jsonl
cmp /tmp/gf2-period89.jsonl data/degree-89-period-relations.jsonl
~~~

The power-basis route for Seroussi’s polynomial has a separate list of 4,993 masks evaluated at $r$. [Download the power-basis targets](data/degree-1229-seroussi-targets.csv)

Encode a monic binary polynomial by its coefficient bits. A row `mask,exponent` asserts that this polynomial equals the indicated power of $X$ in the field. The checker accepts independent partial lists, verifies each equality, and reports whether their combined degree counts force full order. To reproduce a complete smaller example and check a partial degree-1229 submission, run

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_factor_base.py 47
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/find_factor_base_logs.py 47 --taps 1 4 5 --factor-degree 8 > /tmp/gf2-logs47.csv
cmp /tmp/gf2-logs47.csv data/factor-base-47.csv
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_factor_base.py 1229 --seroussi --extended-index --logs /path/to/logs.csv
~~~

The `--extended-index` option replays both large progression products. Omitting it uses the shorter trial bound and a sufficient set of 5,678 values. The example uses Seroussi’s taps 2, 6 and 15. Omit `--seroussi` for the product pentanomial with taps 27, 50 and 77. Each list must use a single field modulus. [Published progression residues](data/degree-1229-progression-products.json)

For a computational contribution, choose a degree interval beyond the Lean-verified range and run it on your own machine. The example below certifies degrees 673 through 688 from their public CSV witnesses with Python, SymPy and FLINT. The published factorizations give the orders to test, and FLINT speeds up the search for primality certificates. Lean checks the primality proofs, the product of the supplied factors, and the polynomial orders. [Cunningham Project](https://homes.cerias.purdue.edu/~ssw/cun/) · [Pinned JSON transcription](https://github.com/postvakje/Reformatted-Cunningham-Project-tables/blob/dff2e282ff15399b16b4fb840a410aa2a37076b7/pmain422_table2-.json)

~~~sh
curl -fsSL https://raw.githubusercontent.com/postvakje/Reformatted-Cunningham-Project-tables/dff2e282ff15399b16b4fb840a410aa2a37076b7/pmain422_table2-.json -o /tmp/gf2-cunningham.json &&
  uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/make_packed_table.py 673 688 --factor-table /tmp/gf2-cunningham.json > /tmp/gf2-673-688.lean &&
  cp /tmp/gf2-673-688.lean GF2Sparse/Witnesses673To688.lean &&
  lake build GF2Sparse.Witnesses673To688 &&
  lake env leanchecker -v GF2Sparse.Witnesses673To688
~~~

A pull request can include the generated table and the corresponding interval theorem. Existing tables can be checked independently, so contributors can work on disjoint ranges. [Combining verified intervals](GF2Sparse/Coverage.lean)

## Verification

To reproduce the density bounds, run `python3 scripts/check_trinomial_density.py` with the Python standard library. It counts residue classes using fields through degree 25. Add `--through 18` for a shorter calculation that already excludes primitive trinomials from more than 35.1% of all degrees. Use `--prime-powers` to reproduce the bound for all odd powers of the same prime with fields through degree 16.

To replay the Mers Project witnesses, install PARI/GP and run the command below. Add `--degree 3987` to check one row. Each witness lists the interior exponents in increasing order. The constant and leading coefficients are one. [Mers Project factor table](https://mers.sourceforge.io/factoredM.txt) · [Seroussi's irreducible polynomial table](https://shiftleft.com/mirrors/www.hpl.hp.com/techreports/98/HPL-98-135.pdf)

```bash
uv run --no-project --with python-flint==0.9.0 python scripts/check_mers_project_orders.py
```

To repeat the trinomial enumeration and verify the exact orders of the eight exceptions, compile the NTL backend and pass its path to the verifier. Add `--degree 3537` to select the degree with four primitive pairs and one pair of index seven. For the twenty larger census rows, use `--table data/mers-project-large-orders.json` and select one or more of `17683`, `17698`, `19121`, `20521`, `20887`, `22193`, `22327`, `25243`, `25933`, `26903`, `28381`, `28759`, `28771`, `29473`, `32531`, `33511`, `35339`, `35737`, `41263` and `41521` with `--degree`. [Trinomial census](data/mers-project-trinomial-census.csv)

```bash
c++ -std=c++17 -O3 scripts/prime_degree_trinomials.cpp -lntl -lgmp -o /tmp/gf2fun-trinomials
uv run --no-project --with python-flint==0.9.0 python scripts/check_mers_project_orders.py \
  --trinomial-census /tmp/gf2fun-trinomials
```

The irreducibility census can also be replayed without supplying any integer factors. For degree 35,737, the following command reproduces the empty list of irreducible taps.

~~~sh
printf '%s\n' 35737 | /tmp/gf2fun-trinomials --irreducible-only | diff -u data/mers-project-trinomial-census-supplement.csv -
~~~

To find more candidate field orders, download the two Mers Project files and choose specific degrees or an interval. The command below reconstructs the factors in degrees 4,952 and 5,689. The search checks probable primality. The witness verifier above checks primality proofs and polynomial orders. For a missing subfield, `--supplement` accepts an existing factor table and also uses its factorizations in extension degrees. [Archive format](https://mers.sourceforge.io/mersfmt.txt) · [Factor reconstruction](scripts/mers_project_factor_candidates.py)

```bash
curl -fsSLo /tmp/gf2fun-factoredM.txt https://mers.sourceforge.io/factoredM.txt
curl -fsSLo /tmp/gf2fun-primeM.txt https://mers.sourceforge.io/primeM.txt
uv run --no-project --with python-flint==0.9.0 python scripts/mers_project_factor_candidates.py \
  /tmp/gf2fun-factoredM.txt /tmp/gf2fun-primeM.txt --degrees 4952 5689
```

To regenerate and verify every large five-term power image from the published trinomial lists, run the first command. The next commands replay the complete source classifications for degrees 110,503 and 132,049. They check a proper polynomial factor for every excluded tap, Lucas–Lehmer primality for the two group orders and the full polynomial powers for the seven positive seeds. Lean checks the degree-74,207,281 implication from the published trinomial. [Brent and collaborators’ extended factor certificates](https://maths-people.anu.edu.au/~brent/trinomlg.html)

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_large_trinomial_samples.py
for n in 110503 132049; do
  curl -fsSL "https://maths-people.anu.edu.au/~brent/ftp/trinom/i${n}.log-ext.gz" -o "/tmp/gf2fun-${n}.log-ext.gz" &&
    uv run --no-project --with python-flint==0.9.0 python scripts/check_large_trinomial_samples.py --replay "$n" --factor-log "/tmp/gf2fun-${n}.log-ext.gz" || exit 1
done
lake build GF2Sparse.LargeTrinomialSamples
lake env leanchecker -v GF2Sparse.LargeTrinomialSamples
~~~

In degree 4112, the first command checks the eleven-term primitive polynomial by direct powering and verifies the known order divisor of the five-term candidate. The descent checker verifies the subfield multiple and its factorizations. The projective solver reconstructs the original 129 exponents from the circle equations. A contributor with a candidate scalar can pass it to the first command using `--target-exponent E`.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_projective_4112.py --jobs 6 --target
uv run --no-project --with python-flint==0.9.0 python scripts/check_4112_descent.py
uv run --no-project --with python-flint==0.9.0 --with gmpy2 python scripts/solve_projective_4112.py > /tmp/gf2fun-4112-logs.csv
gzip -cd data/degree-4112-projective-logs.csv.gz | cmp - /tmp/gf2fun-4112-logs.csv
~~~

The following two commands independently verify the 2,048 binomial logarithms and reproduce the same order counts. The first checks each power directly in the binary field. The second rebuilds the table from the 129 projective logarithms.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_4112_binomials.py --jobs 8
uv run --no-project --with python-flint==0.9.0 --with gmpy2 python scripts/check_4112_binomials.py --rebuild
~~~

To verify the trace-translate census, the weight bound and a direct sample of all three quadratic reductions, run the first command below. The next command exports the 568 open factors for the five-term candidate. Each row gives a monic polynomial in ascending coefficient order, its signed multiplier and a place for its projected exponent. The 16-bit coefficients are in the binary power basis of $a$. In a copy of the JSON, fill any `exponent` with the integer $0\le e<C$ satisfying $H(y)^D=(r^D)^e$. The last command checks each supplied power and writes the remaining factors. Multiple `--logs` arguments accept contributions from different machines. Adding `--max-degree 11` to the export gives a shorter list with larger factors, and a verified exponent for an earlier factor also resolves its descendants.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_4112_trace_translates.py --sample-powers
uv run --no-project --with python-flint==0.9.0 python scripts/check_4112_descent.py --tasks /tmp/gf2fun-4112-tasks.json
uv run --no-project --with python-flint==0.9.0 python scripts/check_4112_descent.py --logs /tmp/gf2fun-4112-tasks.json --tasks /tmp/gf2fun-4112-remaining.json
~~~

To reproduce the complete order and term-count census of the 52,488 degree-1229 factor-base values, use a C++17 compiler with NTL and OpenMP. Omitting the `--census` argument and its executable checks the two minimum-weight examples and the exceptional order directly in Python.

~~~sh
g++ -std=c++17 -O3 -fopenmp scripts/census_1229_factor_base.cpp -lntl -o /tmp/gf2-factor-base-orders
OMP_NUM_THREADS=8 uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_factor_base_orders.py --census /tmp/gf2-factor-base-orders
~~~

Add `--extended` to that Python command to check all 90,839 orders and term counts. Run it with only `--extended` to check the two minimum-weight examples and the four exceptional orders with FLINT.

The same NTL executable checks all 37,751 isogeny lifts. The following commands also export their exponents and replay the Lean coordinate identities.

~~~sh
OMP_NUM_THREADS=8 uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_isogeny_logs.py --second-step --verify-powers /tmp/gf2-factor-base-orders --export /tmp/gf2-isogeny-logs.csv
OMP_NUM_THREADS=8 uv run --no-project --with numpy --with sympy --with python-flint==0.9.0 python scripts/check_1229_partial_circles.py --verify-powers /tmp/gf2-factor-base-orders --isogeny-logs /tmp/gf2-isogeny-logs.csv
lake build GF2Sparse.QuinticIsogeny && lake env leanchecker -v GF2Sparse.QuinticIsogeny
~~~

With PARI/GP on the path, the following commands reconstruct the elliptic norms and check the degree-53 logarithms and the degree-1229 targets.

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_elliptic_ray.py --degree 53
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_elliptic_ray.py --degree 1229
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_elliptic_ray.py --degree 1229 --no-order-tests
~~~

For the degree-19 curve, target 0 and any 382 of the other 386 published targets suffice. To check a submission with `--taps A B C --logs answers.csv`, use the second command and include `--with gmpy2` in the `uv run` options for the nine-window divisor check.

The last command verifies all 733 full-group targets. Add `--taps 136 683 819 --logs answers.csv` to check any submitted logarithms for the elliptic pentanomial. The CSV columns are `target,exponent`. A complete set proves full order. The pure-Python command `python3 scripts/elliptic_ray_bound.py 1229 --level 6` computes the general construction parameters for that degree and sieve level.

From the repository root, with Lean managed by elan, run

~~~sh
lake exe cache get
lake build
LEAN_NUM_THREADS=3 lake env leanchecker -v GF2Sparse
~~~

The checked-in witnesses contain the integer factorizations, their primality certificates, and the binary polynomial exponentiation checks. To reproduce the search with Python and SymPy, run

~~~sh
python3 scripts/make_witnesses.py 128 > /tmp/gf2-witnesses.lean
cmp /tmp/gf2-witnesses.lean GF2Sparse/Witnesses.lean
python3 scripts/make_witnesses.py --start 129 192 > /tmp/gf2-129-192.lean
cmp /tmp/gf2-129-192.lean GF2Sparse/Witnesses129To192.lean
python3 scripts/make_witnesses.py --start 193 256 > /tmp/gf2-193-256.lean
cmp /tmp/gf2-193-256.lean GF2Sparse/Witnesses193To256.lean
~~~

The eleven tables for degrees 257 through 432 use intervals of sixteen. To reproduce one of them with the factor table downloaded above, run

~~~sh
python3 scripts/make_witnesses.py --factor-table /tmp/gf2-cunningham.json --start 257 272 > /tmp/gf2-257-272.lean &&
  cmp /tmp/gf2-257-272.lean GF2Sparse/Witnesses257To272.lean
~~~

Lean verifies the certificates independently of the search. The root module imports all the results. [Certificate checker](GF2Sparse/Certificate.lean) · [Prime proofs and range coverage](GF2Sparse/Table.lean)

The fifteen tables for degrees 433 through 672 use packed binary squaring for the full power and each prime-factor test. To reproduce an interval, run

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/make_packed_table.py 433 448 --factor-table /tmp/gf2-cunningham.json > /tmp/gf2-433-448.lean &&
  cmp /tmp/gf2-433-448.lean GF2Sparse/Witnesses433To448.lean
~~~

To check every row in the 1230–1280 table and print the five degrees skipped by that table, run

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --available --start 1230 --end 1280 --factor-table data/mersenne-1230-1280-factors.json --verify data/product-witnesses-1230-1280.csv
~~~

For a new search, `--least-span` visits supports in increasing order of $u+v$ and breaks ties by $u$. An even `--start` with `--step 2` selects the even degrees. The `--jobs` option distributes both the PARI search and the independent FLINT verification across workers.

To verify all 1,144 even-degree rows, use the pinned Cunningham table downloaded above and the nine supplemental factorizations. Substituting `--least-span --search` for `--verify` and its CSV path regenerates the table with PARI/GP.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --factor-table /tmp/gf2-cunningham.json --factor-table data/mersenne-even-2182-2292-extra.json --start 6 --end 2292 --step 2 --jobs 8 --verify data/even-least-span-6-2292.csv
uv run --no-project --with python-flint==0.9.0 python scripts/check_even_span.py --factor-table /tmp/gf2-cunningham.json --jobs 8
~~~

The odd-degree table from 1281 through 1535 uses every odd degree with a complete factorization in the two specified files. To replay the 80 full orders, run

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --start 1281 --end 1535 --step 2 --available --factor-table /tmp/gf2-cunningham.json --factor-table data/mersenne-odd-1281-1535-extra.json --verify data/odd-product-witnesses-1281-1535.csv --jobs 4
~~~

The next seven tables include the complete factorizations needed to verify their 307 witnesses locally.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --start 1537 --end 1791 --step 2 --available --factor-table data/mersenne-odd-1537-1791.json --verify data/odd-product-witnesses-1537-1791.csv --jobs 4
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --start 1793 --end 2047 --step 2 --available --factor-table data/mersenne-odd-1793-2047.json --verify data/odd-product-witnesses-1793-2047.csv --jobs 4
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --start 2049 --end 2291 --step 2 --available --factor-table data/mersenne-odd-2049-2291.json --verify data/odd-product-witnesses-2049-2291.csv --jobs 4
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --start 2293 --end 2416 --available --factor-table data/mersenne-2293-2416.json --verify data/product-witnesses-2293-2416.csv --jobs 4
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --start 2417 --end 2560 --available --factor-table data/mersenne-2417-2560.json --verify data/product-witnesses-2417-2560.csv --jobs 4
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --start 2561 --end 2688 --available --factor-table data/mersenne-2561-2688.json --verify data/product-witnesses-2561-2688.csv --jobs 4
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --start 2689 --end 2816 --available --factor-table data/mersenne-2689-2816.json --verify data/product-witnesses-2689-2816.csv --jobs 4
~~~

The 35 witnesses from degree 3073 through 3200 can be checked from the published factorizations.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --start 3073 --end 3200 --available --factor-table data/mersenne-3073-3200.json --verify data/product-witnesses-3073-3200.csv --jobs 4
~~~

To verify the 58 witnesses from degree 3201 through 3456, the following command uses PARI/GP to check the ten largest primes against their archived elliptic-curve primality certificates. FLINT proves the other 1,467 primes and checks every polynomial order. Omitting `--prime-certificates` and its path makes FLINT prove all 1,477 primes. To reproduce the minimum spans with PARI/GP, replace `--verify` and `--prime-certificates` and their paths with `--search --least-span`.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --start 3201 --end 3456 --available --factor-table data/mersenne-3201-3456.json --verify data/product-witnesses-3201-3456.csv --prime-certificates data/mersenne-3201-3456-prime-certificates.json.gz --jobs 6
~~~

The 81 product witnesses from 3460 through 4096 use 2,426 distinct prime factors. The second command also checks the order of Seroussi’s degree-4096 polynomial and the exclusions for every other pentanomial with all interior exponents at most 27. [Proper divisors](data/degree-4096-small-tap-factors.csv.gz) · [Primality certificate for the 564-digit factor](data/mersenne-3457-4096-prime-certificates.json.gz)

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --start 3457 --end 4096 --available --factor-table data/mersenne-3457-4096.json --verify data/product-witnesses-3457-4096.csv --prime-certificates data/mersenne-3457-4096-prime-certificates.json.gz --jobs 6
uv run --no-project --with python-flint==0.9.0 python scripts/check_4096_small_taps.py
~~~

To classify the quaternary factors, run the rational enumeration. The degree checks use PARI/GP. The degree-30 example has full order, and the degree-2458 run computes the norm polynomial of its single irreducible candidate.

~~~sh
uv run --no-project --with sympy python scripts/check_quaternary_norm_shapes.py
uv run --no-project --with sympy python scripts/check_quaternary_norm_shapes.py --degree 30 --orders
uv run --no-project --with sympy python scripts/check_quaternary_norm_shapes.py --degree 2458
~~~

The progression test checks 72 factorizations over four finite fields, all 1,173 symmetric-tap discriminants and factor counts in even degrees 6 through 96, and full-order examples in degrees 3150, 5964 and 6300. It also reconstructs both degree-3780 factors of the degree-7560 witness. Add `--central` with PARI/GP installed to reproduce the 1,500-degree census and the three primitive reciprocal pairs.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_progression_factor_parity.py
~~~

The 122 witnesses in degrees 4100 through 5964 use 4,040 distinct primes. The checker proves primality, reconstructs each group order and verifies 5,611 prime-index powers. To reproduce the search in order of increasing tap span, replace `--verify` and its CSV path with `--search --least-span`.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --start 4100 --end 5964 --step 8 --available --factor-table data/mersenne-4097-5964.json --verify data/product-witnesses-4097-5964.csv --jobs 8
~~~

The ten additional degrees from 4224 through 7560 use the same verifier and an archived factor table.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --start 4224 --end 7560 --available --factor-table data/mersenne-4224-7560-extra.json --verify data/product-witnesses-4224-7560-extra.csv --jobs 8
~~~

For the five witnesses in degrees 7854 through 9576, each row gives the degree $n$ and the two exponents $b,a$ in $X^n+X^{n-b}+X^a+X^b+1$.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --start 7854 --end 9576 --available --symmetric --factor-table data/mersenne-symmetric-above-7560.json --verify data/symmetric-witnesses-above-7560.csv --jobs 4
~~~

To verify the eleven semiprime degrees, compile both NTL enumerators and run the norm and primality certificates with PARI/GP available. Add `--degree 14971` to verify just that row. Omit `--scalar-pairs` to repeat the pair census with the independent Python implementation.

~~~sh
c++ -std=c++17 -O3 scripts/prime_degree_trinomials.cpp -lntl -lgmp -o /tmp/gf2-trinomials
c++ -std=c++17 -O3 scripts/check_scalar_pairs.cpp -lntl -lgmp -o /tmp/gf2-scalar-pairs
uv run --no-project --with python-flint==0.9.0 --with sympy python scripts/check_semiprime_scalar_norms.py --trinomials /tmp/gf2-trinomials --scalar-pairs /tmp/gf2-scalar-pairs
~~~

The scalar-order sieves run with standard Python. The product census uses NTL and PARI/GP. Select a single large degree with `--degree 5403`, or omit the option to check every archived row. Use `--orders-only` for the individual witness certificates. The odd-degree sweep uses the same binary.

~~~sh
python scripts/check_scalar_order_bound.py
python scripts/check_coprime_scalar_orders.py
c++ -std=c++17 -O3 -fopenmp scripts/check_scalar_pair_products.cpp -lntl -lgmp -o /tmp/gf2-pair-products
uv run --no-project --with python-flint==0.9.0 --with sympy python scripts/check_scalar_product_orders.py --products /tmp/gf2-pair-products --trinomials /tmp/gf2-trinomials --degree 5403
python scripts/check_odd_scalar_splits.py --check-counts
python scripts/check_odd_scalar_splits.py --products /tmp/gf2-pair-products --jobs 8
uv run --no-project --with python-flint==0.9.0 --with sympy python scripts/check_progression_scalar_orders.py
lake build GF2Sparse.ScalarOrderBound
lake env leanchecker GF2Sparse.ScalarOrderBound
~~~

To reproduce the six prime-degree weight distributions, compile the enumerator with NTL and run the verifier with PARI/GP available. Add `--degree 28771` to check that spectrum and the prime-divisor bound through $2^{44}$. The degree-28,759 and degree-28,771 checks use only the small order primes and the polynomial data.

~~~sh
c++ -std=c++17 -O3 -fopenmp scripts/cyclotomic_weight_census.cpp -lntl -lgmp -o /tmp/gf2-cyclotomic-weights
uv run --no-project --with python-flint==0.9.0 python scripts/check_cyclotomic_weights.py --census /tmp/gf2-cyclotomic-weights
~~~

The prime-degree order classification uses the same executable. The signed cubing test also checks the three excluded orders above one million.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_sparse_root_orders.py --census /tmp/gf2-cyclotomic-weights
uv run --no-project --with python-flint==0.9.0 python scripts/check_cubing_chains.py --signed-orders
uv run --no-project --with python-flint==0.9.0 python scripts/check_sparse_power_orbits.py
~~~

The following checks all signed orbit collisions between powers 1, 3, 5 and 7 for normalized trinomials and pentanomials in arbitrary degree. It also checks every normalized irreducible through degree 40 by an independent order calculation. Add `--pair 3 5` to select just the third and fifth powers.

~~~sh
c++ -std=c++17 -O3 scripts/power_orbit_collisions.cpp -o /tmp/gf2-power-orbit-collisions
uv run --no-project --with python-flint==0.9.0 python scripts/check_power_orbit_collisions.py --solver /tmp/gf2-power-orbit-collisions --through 40
~~~

The same executable checks the seventh-power degree theorem. The Python verifier also tests every sparse irreducible up to reciprocity through degree 64 by direct Frobenius powering.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_seventh_power_degree.py --solver /tmp/gf2-power-orbit-collisions
~~~

To reproduce the subfield bound's finite cases, compile the NTL product test. The verifier checks all 88 partner cases in both parities, the square identities, and the exceptions to the 31st-power theorem. The first two commands below independently reconstruct the scalar orders used in the proof.

~~~sh
python3 scripts/check_coprime_scalar_orders.py --limit 1000
python3 scripts/check_scalar_order_bound.py --limit 10000
c++ -std=c++17 -O3 -fopenmp scripts/check_scalar_pair_products.cpp -lntl -lgmp -o /tmp/gf2-scalar-products
uv run --no-project --with python-flint==0.9.0 python scripts/check_subfield_square.py --products /tmp/gf2-scalar-products --through 64
uv run --no-project --with python-flint==0.9.0 python scripts/check_semiprime_order_primes.py
~~~

The NTL enumeration lists every reciprocal pair of sparse irreducibles whose root order lacks a prime of full binary degree. Five completed enumerations give 58 exceptional pairs. In degree 979 it checked all 489 trinomial and 77,714,488 pentanomial reciprocal pairs and found exactly 24 exceptions. One has root order 7,921 and the other 23 have order 182,183. [Interior taps and orders](data/semiprime-direct-exceptions.csv)

~~~sh
c++ -O3 -std=c++17 -fopenmp scripts/check_semiprime_order_exceptions.cpp -lntl -lgmp -o /tmp/gf2-order-exceptions
/tmp/gf2-order-exceptions 3 7
/tmp/gf2-order-exceptions 5 31
/tmp/gf2-order-exceptions 11 23
/tmp/gf2-order-exceptions 7 127
/tmp/gf2-order-exceptions 11 89
~~~

The following calculation checks all characteristics for the thirteen smaller primes in the two-prime degree theorem and lists the eight residual tap patterns modulo 31.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_cyclotomic_row_isolation.py
~~~

The exact two-bit count uses the lifts of those residues modulo 961. To replay all determinant tests and the eighteen expanded examples, run

~~~sh
uv run --no-project --with python-flint==0.9.0 --with sympy python scripts/check_five_31_tower.py
~~~

The simultaneous substitution theorem has an independent check in degrees 22,517 and 517,891. The same verifier recomputes the 20-bit counts for every nonempty subset of the four known degree-1229 primes.

~~~sh
uv run --no-project --with python-flint==0.9.0 --with sympy python scripts/check_multiprime_supports.py
~~~

The five-row determinant calculation proves the substitution criterion for every prime $q\ge37$. The same command checks the six exceptional semiprime degrees through 1,280, the two towers from the degree-1,229 census, all 30 exceptional reciprocal pairs at levels 5,819 and 112,903, and the trinomial tap rule through 384. It also compares all 58 archived pairs with the base-field prediction and checks their orders in the expanded fields.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_kummer_sparse_orders.py
~~~

The same binary verifies the 1,235 sparse witnesses through 70,000. The Python driver also computes the order-prime graph counts through one million.

~~~sh
python3 scripts/check_order_prime_partitions.py --ntl /tmp/gf2-order-exceptions
~~~

To exhaust the binary-digit graphs for the two cubic substitutions and to check the translated trinomial families through degree 262,145, run

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_cubic_components.py
~~~

To compare the 22 known order-test failures against the 639,144 surviving degree-1,229 pentanomials and check the primitive trace count, run

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_prescribed_root_traces.py --census
~~~

The 1,180-bit and 1,200-bit exceptional fractions and a complete two-ended trace histogram in a small field can be checked with

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_trace_incompressibility.py
~~~

To list the two degree-1229 pairs and check all 256 and 1,024 polynomials in the shorter records, run

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_trace_fibres.py
~~~

To replay the elliptic function counts in degrees 262,146 and $2^{84}+2$, run

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_elliptic_quotient_counts.py
~~~

To reproduce the order projections and subfield certificates, run

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_1331_order_projections.py --gp gp
uv run --no-project --with python-flint==0.9.0 python scripts/check_relative_fourier_minors.py
uv run --no-project --with python-flint==0.9.0 python scripts/check_seven_position_orders.py
uv run --no-project --with python-flint==0.9.0 python scripts/check_trinomial_subfield_pairs.py
lake build GF2Sparse
~~~

To check the progression census for intersecting maximal subfields, run

~~~sh
c++ -std=c++17 -O3 scripts/relative_progression_orders.cpp -lntl -lgmp -o /tmp/gf2-relative-orders
uv run --no-project --with sympy python scripts/check_relative_progressions.py --limit 20000 --checker /tmp/gf2-relative-orders --jobs 4
uv run --no-project --with sympy python scripts/check_relative_progressions.py --limit 10000 --short-triples --checker /tmp/gf2-relative-orders --jobs 4
uv run --no-project --with sympy python scripts/check_relative_progressions.py --limit 100000
uv run --no-project --with sympy python scripts/check_relative_progressions.py --family 23 101 7920
uv run --no-project --with sympy python scripts/check_relative_progressions.py --degree 12231 --checker /tmp/gf2-relative-orders
uv run --no-project --with python-flint==0.9.0 python scripts/check_relative_progression_witnesses.py
~~~

To repeat the degree-3,073 tap census and list the 23 reciprocal pairs of pentanomials, run the Python verifier. The C++ program counts the split circles of the selected auxiliary field.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_3073_trinomials.py --census --images
c++ -O3 -std=c++17 scripts/count_3073_circles.cpp -o /tmp/gf2-3073-circles
/tmp/gf2-3073-circles 1024
~~~

With PARI/GP and the NTL development libraries installed, these commands verify all orders in the additional cyclotomic table, repeat the exhaustive trinomial searches and reproduce the weight bound at degree 17,029.

~~~sh
c++ -O3 -std=c++17 scripts/prime_degree_trinomials.cpp -lntl -lgmp -o /tmp/gf2-trinomials
uv run --no-project --with python-flint==0.9.0 python scripts/check_composite_orders.py --table data/cyclotomic-order-witnesses.json --ntl /tmp/gf2-trinomials
c++ -O3 -std=c++17 scripts/cyclotomic_weight_census.cpp -lntl -lgmp -o /tmp/gf2-cyclotomic-weights
/tmp/gf2-cyclotomic-weights --prefix-bound 17029 418879343 1 2 560
~~~

The Python command verifies all 22 composite degrees in the original witness table with PARI/GP. Add `--degree 24853` to check only that degree, or `--ntl` with the path to the compiled trinomial enumerator to repeat the exhaustive tap search. The Lean command builds the general norm criterion. [Trinomial enumerator](scripts/prime_degree_trinomials.cpp)

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_composite_orders.py
lake build GF2Sparse.PartialOrder
~~~

Workers can search disjoint degree intervals for further candidates. The search removes small primes from $\Phi_n(2)$ and reports the maximal subfield degrees whose group orders supply the other factors. A probable-prime remainder still needs a primality certificate before it can support a full-order result. [Cyclotomic search](scripts/search_cyclotomic_parts.py)

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/search_cyclotomic_parts.py --start 24260 --end 24265 --jobs 4
~~~

For large trial bounds the search sieves the possible prime divisors in segments. At degree 3,837 a bound of two billion recovers 30,697 and 4,819,273 and leaves the 759-digit prime in the witness table.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/search_cyclotomic_parts.py --start 3837 --end 3837 --trial-limit 2000000000
~~~

In degree 16,129 the verifier checks the archived 514-step PRIMO certificate against the 4,789-digit factor of the group order. The same file can also be checked with `gzip -dc data/degree-16129-primality.cert.gz | vcert -q -`. [Original certificate](https://factordb.com/cert/1100000000252268434) · [Independent GMP verifier](https://github.com/danaj/Math-Prime-Util-GMP/blob/531591c6aa56c0f42450b8ca202dac56ab573b43/examples/vcert.c)

To check the twisted cyclotomic family, the first command tests the root orders and the exclusion of every odd exponent strictly between 191 and 16,541. The second compares the cubic character with certified PARI class groups and checks the order formula for the projection to the subfield of half the degree.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_translation_lift_orders.py --extended-cyclotomic
uv run --no-project --with python-flint==0.9.0 python scripts/check_twisted_cubic.py --gp gp
uv run --no-project --with python-flint==0.9.0 python scripts/check_twisted_cubic.py --gp gp --reflection-survey 100000
lake build GF2Sparse.TwistedCyclotomic
~~~

The ray class checker compares the Frobenius action on an ordinary ray class group modulo two with direct binary powering. The sample covers 253 number fields, with 325 prime-index tests for the twisted roots and 195 for the Gauss periods. At $p=2053$, a cubic field detects the factor seven in the index of the degree-2052 pentanomial.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_twisted_ray.py --case 2053 3
uv run --no-project --with python-flint==0.9.0 python scripts/check_twisted_ray.py --jobs 4
~~~

For the five-term examples in degrees $2^{141}+4$ and $2^{191}+4$, the first two commands certify the quadratic, cubic and quartic number fields that test index primes 3, 7 and 5. The third proves the exact powers of three in the two root orders without assuming the generalized Riemann hypothesis. It bounds the imaginary quadratic class numbers using signed sums with prime cutoffs $2^{21}$ and $2^{26}$, respectively, then checks a quadratic form of conductor three. The final PARI calculation gives the stronger real class-number value $h(4p)=1$ under GRH. [Field equations](results.pdf#page=250) · [Unconditional proof](results.pdf#page=257)

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_twisted_ray.py --fields 141
uv run --no-project --with python-flint==0.9.0 python scripts/check_twisted_ray.py --fields 191
uv run --no-project --with python-flint==0.9.0 python scripts/check_twisted_three_class.py
gp -fq -s 512M <<'GP'
for(i=1,2,my(k=[141,191][i]); print([k,quadclassunit(4*(2^k+5)).no]))
GP
~~~

For the explicit gcd in the full-order criterion, every possible prime divisor at $k=141$ is one modulo $2\cdot51542639524661795300074174250365699$. At $k=191$ the multiplicative order of two modulo any such prime must exceed $10^{16}$. The calculation reduces a two-dimensional lattice and checks 52 gcds to cover 710 divisors in the second case. Lean verifies both discrete logarithms and the order restriction at $k=141$. Prime factors can still enter the root-order index through the ray class group. [Proof](results.pdf#page=251) · [Lean certificate](GF2Sparse/TwistedCyclotomic.lean)

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_twisted_correction.py --jobs 4
~~~

The ray quotient also gives the exact prime-power multiplicities in the root-order index away from primes dividing the degree. For $k=141$ the only exceptional prime is 3. For $k=191$ they are 3, 19 and 87,211. Lean certifies both lists. [Index formula](results.pdf#page=252) · [Lean certificates](GF2Sparse/TwistedCyclotomic.lean)

The first command verifies both large certificates by multiplying quadratic ideal lattices with FLINT. It needs only the Python wheel. The second also checks both large cases against PARI and compares the prediction with direct binary powering for every eligible prime through 2,053. The form survey covers all 248,761 eligible primes through ten million. Exactly the 74,706 primes congruent to 23 modulo 24 divide the corresponding root-order index. [Certificate exponents](data/translation-lift-orders.json)

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_twisted_conductor.py
uv run --no-project --with python-flint==0.9.0 python scripts/check_twisted_conductor.py --small
uv run --no-project --with python-flint==0.9.0 python scripts/check_twisted_conductor.py --survey 10000000
~~~

To reproduce the optimal normal basis classification, run the finite orbit and order checks and the formal coefficient bound.

~~~sh
uv run --no-project --with sympy python scripts/check_gauss_period_weights.py
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_quadratic_period_images.py
lake build GF2Sparse.GaussPeriodWeights
~~~

The seventeen additional prime degrees from 3467 to 5087 each have a pentanomial certificate. The NTL calculation checks every trinomial up to reciprocation and prints both sets of surviving taps.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --start 3467 --end 5087 --available --symmetric --factor-table data/mersenne-prime-degrees-3467-5087.json --prime-certificates data/mersenne-prime-degrees-ecpp.json.gz --verify data/complementary-prime-degrees-3467-5087.csv --jobs 6
c++ -std=c++17 -O3 scripts/prime_degree_trinomials.cpp -lntl -lgmp -o /tmp/gf2-prime-degree-trinomials
python3 -c 'import json; d=json.load(open("data/mersenne-prime-degrees-3467-5087.json")); [print(n,len(ps),*ps) for n,ps in d.items()]' | /tmp/gf2-prime-degree-trinomials > /tmp/gf2-prime-degree-trinomials.csv
cmp /tmp/gf2-prime-degree-trinomials.csv data/prime-degree-trinomial-census.csv
~~~

The same NTL program checks all 1,963 trinomial reciprocal pairs at degree 3,927. The FLINT checker reads the factors from the table for degree 7,854 and verifies the exact orders of all ten irreducible trinomials and eleven pentanomials.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_3927_thirds.py --ntl /tmp/gf2-prime-degree-trinomials
~~~

The additional composite degrees have a self-contained factor table and compressed PARI ECPP certificates. FLINT checks every polynomial order and proves the remaining factors prime.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --start 3464 --end 4032 --available --symmetric --factor-table data/mersenne-complementary-cyclotomic.json --prime-certificates data/mersenne-cyclotomic-prime-certificates.json.gz --verify data/complementary-width-cyclotomic.csv --jobs 6
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --start 3510 --end 10351 --available --symmetric --factor-table data/mersenne-complementary-width-extra.json --prime-certificates data/mersenne-complementary-width-prime-certificates.json.gz --verify data/complementary-width-extra.csv --jobs 6
~~~

To reproduce the search in degree 10,351, compile the NTL program and feed it the complete factor list. It searches all complementary orientations in increasing normalized width. The separate norm check uses PARI/GP, FLINT and the archived certificates for degrees 3415 and 9583.

~~~sh
c++ -std=c++17 -O3 scripts/search_complementary_width.cpp -lntl -lgmp -o /tmp/gf2-search-width
python3 -c 'import json; print(*json.load(open("data/mersenne-complementary-width-extra.json"))["10351"])' | /tmp/gf2-search-width 10351 3
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_two_subfield_norms.py
~~~

The prime-order checker replays Lucas–Lehmer and the full polynomial powers for both degree-216,091 witnesses and the two published degree-86,243 pentanomials of Kumada et al. The prefix option checks one witness at each of the first 33 Mersenne prime exponents. [Original report, Table 2](https://www.math.keio.ac.jp/wp-content/uploads/2022/03/98009.pdf)

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_large_circle_orders.py --degree 86243
uv run --no-project --with python-flint==0.9.0 python scripts/check_large_circle_orders.py --degree 216091
uv run --no-project --with python-flint==0.9.0 python scripts/check_large_circle_orders.py --mersenne-prefix
uv run --no-project --with 'numpy>=2,<3' --with python-flint==0.9.0 python scripts/check_almost_trinomial_powers.py --cross-check-small
~~~

To search a Mersenne prime exponent directly, divide the largest interior exponent into intervals across machines. The optional fourth argument fixes the middle exponent. The search filters divisors through degree 16, runs NTL's irreducibility test, and prints the first matching support as `degree,low,middle,high`. These commands reproduce the second degree-216,091 witness and independently check its order.

~~~sh
c++ -std=c++17 -O3 scripts/search_low_pentanomials.cpp -lntl -o /tmp/gf2-search-low
/tmp/gf2-search-low 216091 130 130 10
uv run --no-project --with python-flint==0.9.0 python scripts/check_large_circle_orders.py --pentanomial 216091 3 10 130
~~~

On a CUDA 12 GPU, the following checks ordered tap triples in batches of eight. For prime degree $n$ and $2c-2<n$, two folds reduce each square modulo $X^n+X^c+X^b+X^a+1$. The program decides irreducibility by testing $X^{2^n}=X$. It prints a result for every input triple. At a Mersenne prime exponent an irreducible result also certifies primitivity. The self-test compares 216 GPU residues with binary long division. [GPU checker](scripts/check_low_tap_frobenius.py) · [Squaring kernel](scripts/low_tap_frobenius.cu)

~~~sh
uv run --no-project --with cupy-cuda12x==14.2.0 --with nvidia-cuda-nvrtc-cu12==12.9.86 --with nvidia-cuda-runtime-cu12==12.9.79 python scripts/check_low_tap_frobenius.py --self-test
uv run --no-project --with cupy-cuda12x==14.2.0 --with nvidia-cuda-nvrtc-cu12==12.9.86 --with nvidia-cuda-runtime-cu12==12.9.79 python scripts/check_low_tap_frobenius.py 216091 <<'TAPS'
13 26 68
3 10 130
2 3 6
TAPS
~~~

The first two triples give irreducibles. The third has the factor $X^2+X+1$.

At degree 1,257,787, all 1,280 triples in the first sample gave reducible polynomials. The list contains only the tested triples, with largest tap at most 90. Contributors can skip these triples in later searches or replay them with the command below. [Tested triples](data/degree-1257787-reducible-taps.txt)

~~~sh
uv run --no-project --with cupy-cuda12x==14.2.0 --with nvidia-cuda-nvrtc-cu12==12.9.86 --with nvidia-cuda-runtime-cu12==12.9.79 python scripts/check_low_tap_frobenius.py 1257787 < data/degree-1257787-reducible-taps.txt
~~~

The two normalized-width tables use the same factor tables and verification commands as the spacing tables below. Substitute `complementary-width-5-1228.csv` and `complementary-width-1230-2292.csv` for the corresponding `symmetric-witnesses` filenames. To check sharpness, run

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_complementary_width.py --sharpness
~~~

The ranges with $b\le13$ use the pinned Cunningham table and two small supplements. The third order check verifies the alternative witnesses in multiples of eight. The census uses PARI/GP and accepts its executable path with the --gp option.

~~~sh
curl -fsSL https://raw.githubusercontent.com/postvakje/Reformatted-Cunningham-Project-tables/dff2e282ff15399b16b4fb840a410aa2a37076b7/pmain422_table2-.json -o /tmp/gf2-cunningham.json
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --end 1228 --symmetric --factor-table /tmp/gf2-cunningham.json --factor-table data/mersenne-1207-1228-factors.json --verify data/symmetric-witnesses-5-1228.csv --jobs 4
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --start 1230 --end 2292 --step 2 --symmetric --factor-table /tmp/gf2-cunningham.json --factor-table data/mersenne-even-2182-2292-extra.json --verify data/symmetric-witnesses-1230-2292.csv --jobs 4
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --start 8 --end 2288 --step 8 --symmetric --factor-table /tmp/gf2-cunningham.json --factor-table data/mersenne-even-2182-2292-extra.json --verify data/symmetric-witnesses-multiples-of-eight-through-2288.csv --jobs 4
uv run --no-project --with python-flint==0.9.0 python scripts/check_complementary_taps.py --census
uv run --no-project --with python-flint==0.9.0 python scripts/check_complementary_taps.py --local-cutoff 16
~~~

To search another multiple of eight, export one representative per even-spacing reciprocal pair that passes factor parity and exponent coprimality. For example, the file below includes the certified degree-9576 witness.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_complementary_taps.py --candidates 9576 > /tmp/gf2-9576-candidates.csv
~~~

The following commands replay the polynomial-tail theorem, list the 55 trinomial witnesses and verify the published degree-1229 factors.

~~~sh
lake build GF2Sparse.BinomialTail
lake env leanchecker -v GF2Sparse.BinomialTail
uv run --no-project --with python-flint==0.9.0 --with sympy python scripts/check_binomial_tails.py --list --powers --factors-1229 .lake/ratio-factors.csv
cmp .lake/ratio-factors.csv data/degree-1229-product-ratio-factors.csv
~~~

Lean checks the degree-2520 witness with one theorem per prime-index power. The following commands build the certificate and independently replay its module. [Lean certificate](GF2Sparse/Witness2520.lean) · [Generator with the --separate-powers option](scripts/make_packed_table.py)

~~~sh
lake build GF2Sparse.Witness2520
lake env leanchecker -v GF2Sparse.Witness2520
~~~

To check both CSV files through degree 1228, run the first two commands. The first interval uses the pinned factor table downloaded above. The second includes its complete factorizations in the repository. The last command repeats the first search with PARI/GP.

~~~sh
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --factor-table /tmp/gf2-cunningham.json --end 1206 --verify data/product-witnesses-5-1206.csv
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --factor-table data/mersenne-1207-1228-factors.json --start 1207 --end 1228 --verify data/product-witnesses-1207-1228.csv
uv run --no-project --with python-flint==0.9.0 python scripts/check_product_range.py --factor-table /tmp/gf2-cunningham.json --end 1206 --search --jobs 4 > /tmp/gf2-product-range.csv &&
  cmp /tmp/gf2-product-range.csv data/product-witnesses-5-1206.csv
~~~

The Ore lift census and its two large full-order certificates use the same factor table.

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_ore_lifts.py --factor-table /tmp/gf2-cunningham.json
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_ore_lifts.py --factor-table /tmp/gf2-cunningham.json --lean > /tmp/gf2-ore.lean &&
  cmp /tmp/gf2-ore.lean GF2Sparse/OrePrimitiveExamples.lean
~~~

The following commands check the two sets of degree-2047 logarithms and the uniform order bound for seed degrees at least 40.

~~~sh
lake build GF2Sparse.OreClassLogs2047 GF2Sparse.OreCircle2047
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_ore_logarithms.py --bound 11 --seed 0x805 --cap 31
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_ore_logarithms.py --seed 0xa01 --cap 31
uv run --no-project --with python-flint==0.9.0 python scripts/check_ore_uniform_order.py
~~~

The roots of $X^{2047}+X^3+1$ and $X^{2047}+X^{511}+1$ can be converted in either direction by exponentiation or polynomial substitution. The trace in the degree-11 seed field supplies the exponents. [Coordinate file](data/degree-2047-ore-coordinate.json) · [Verifier](scripts/check_ore_trace_coordinate.py) · [Proof](results.pdf#page=169)

Across all 176 primitive degree-11 seeds and all 176 trace exponents, the 30,800 off-diagonal minimal polynomials have 941 to 1,121 terms. To reproduce the census with NTL, run

~~~sh
c++ -O3 -fopenmp scripts/census_2047_trace_powers.cpp -lntl -lgmp -o /tmp/gf2-ore-trace
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_ore_trace_coordinate.py --census /tmp/gf2-ore-trace --jobs 4
~~~

<a id="verify-degree-2047"></a>

**Verify degree 2047 on a CPU.** The two archives contain 14,602 and 52,488 polynomial masks with their projected logarithms. The command checks every identity by direct field powering, checks the character bound and verifies the twelve sparse witnesses. It uses NTL, GMP, a C++17 compiler and Python. [Degree-18 archive](data/degree-2047-q512-projected.bin.gz) · [Degree-20 archive](data/degree-2047-q1024-projected.bin.gz)

~~~sh
c++ -O3 -std=c++17 -fopenmp scripts/verify_2047_ore_logs.cpp -lntl -lgmp -o /tmp/gf2-ore-logs
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_2047_ore_circles.py --verify-logs /tmp/gf2-ore-logs --sparse-images --jobs 4
~~~

To reconstruct the two matrices for the degree-2047 trinomial, run

~~~sh
mkdir -p .lake/ore-2047
c++ -O3 -std=c++17 scripts/gen_2047_ore_circles.cpp -o .lake/ore-2047/circles
for q in 512 1024; do
  .lake/ore-2047/circles "$q" ".lake/ore-2047/q$q.bin"
  uv run --no-project --with numpy --with sympy --with python-flint==0.9.0 python scripts/check_2047_ore_circles.py --q "$q" --relations ".lake/ore-2047/q$q.bin"
done
~~~

After reconstructing a matrix, the following regenerates its projected logarithms. The two matrix-vector phases use a CUDA 12 GPU and resume from checkpoints. The polynomial phase uses FLINT on the CPU.

~~~sh
uv venv .lake/ore-2047/venv
uv pip install --python .lake/ore-2047/venv/bin/python numpy sympy python-flint==0.9.0 cupy-cuda12x nvidia-cuda-nvrtc-cu12 nvidia-cuda-runtime-cu12
for phase in moments polynomial recover; do
  .lake/ore-2047/venv/bin/python scripts/solve_2047_ore_circles.py "$phase" 512
done
~~~

To verify all eighteen degree-4095 orders, run either of these independent checks from the repository root. Both use the checked-in factors.

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_ore_lifts.py --seed-degree 12 --factor-table data/mersenne-4095-factors.json
gp -q -f scripts/check_ore_4095.gp
~~~

The 425-digit prime also has a CoqPrime proof. The generator converts the stored PARI certificate into 67 elliptic steps and a Pocklington proof for the terminal prime. The proof uses Coq’s standard 63-bit integer operations and specifications. With Coq 8.18 and CoqPrime installed, the following commands compile and replay the proof. [CoqPrime](https://github.com/thery/coqprime)

~~~sh
uv run --no-project --with sympy python scripts/make_ore_prime_certificate.py /tmp/ore4095-coq --jobs 8 --check
(cd /tmp/ore4095-coq && coqchk -silent -bytecode-compiler yes Ore4095Prime)
~~~

To reproduce the degree-4095 norm obstruction and cross-check both ways of computing the norm, run

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_ore_norms.py 12 4 --direct --factor-table /tmp/gf2-cunningham.json
~~~

To check a normal basis in degree 4095 or exhaust all subspaces for each primitive sparse degree-six seed, run

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_ore_bases.py 12 --factor-table /tmp/gf2-cunningham.json
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_ore_bases.py 6 --all-subspaces --factor-table /tmp/gf2-cunningham.json
~~~

To regenerate the six seventh-power certificates and replay them in the kernel, run

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/make_ore_index_witnesses.py > /tmp/gf2-ore-index.lean &&
  cmp /tmp/gf2-ore-index.lean GF2Sparse/OreNormObstructions.lean &&
  lake build GF2Sparse.OreNormObstructions && lake env leanchecker -v GF2Sparse.OreNormObstructions
~~~

The degree-44497 Lean build used about 30 GiB of peak memory on the development machine. To regenerate the certificate and replay it in the kernel, run

```sh
python3 scripts/make_packed_mersenne.py --trinomial 44497 8575 --block 256 > /tmp/gf2-44497.lean &&
  cmp /tmp/gf2-44497.lean GF2Sparse/PackedMersenne44497.lean &&
  env LEAN_NUM_THREADS=1 lake build GF2Sparse.PackedMersenne44497 &&
  env LEAN_NUM_THREADS=1 lake env leanchecker -v GF2Sparse.PackedMersenne44497
```

The first command checks the degree-1229 field arithmetic. The second replays the divisor bound from the beginning. Add `--continuation-only` to replay the 41 Newton products beyond 818,085,338,814,611,457 using four smaller Lagrange products for each. All 41 Newton residues have gcd one with the cofactor, excluding every remaining prime divisor through 8,317,007,399,072,301,057. All 164 independent Lagrange residues are archived. Pass `--check-archive` for the quick comparison of the stored residues, endpoints and gcds. [Residues](data/degree-1229-wheel-continuation.json) · [Order bounds](results.pdf#page=387)

```sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_degree_1229.py
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_1229_wheel.py --threads 4
```

The degree-1024 certificate uses 64-bit blocks of the exponent. With the same downloaded factor table, it can be regenerated and replayed with

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/make_witnesses.py --factor-table /tmp/gf2-cunningham.json --start 1024 --block-size 64 1024 > /tmp/gf2-1024.lean &&
  cmp /tmp/gf2-1024.lean GF2Sparse/DyadicExample1024.lean &&
  lake build GF2Sparse.DyadicExample1024 &&
  lake env leanchecker -v GF2Sparse.DyadicExample1024
~~~

To reproduce the 424 factor-parity checks across all eight degree classes modulo 8, run

~~~sh
python3 scripts/check_parity_sieve.py
~~~

For an exhaustive count with distinct exponent pair sums, run

~~~sh
python3 scripts/check_parity_sieve.py --sidon-count 12
~~~

In degree 12 this gives zero primitive pentanomials among the 14 such supports. Lean independently proves the obstruction. The ordinary five-term conjecture allows repeated pair sums. [Degree-12 proof](GF2Sparse/ParityExamples.lean)

To reproduce the all-exponent quartet elimination in an isolated Python environment, run

~~~sh
uv run --no-project --with sympy --with python-flint==0.9.0 python scripts/check_dyadic_quartets.py
~~~

To compare the exterior-power test with direct order checks on all 4,095 monic binary polynomials of degrees 1 through 12 with constant term 1, run

~~~sh
python3 scripts/check_exterior.py 12
~~~
