import GF2Sparse.SelbergWeight

/-! Integer and rational checks for the signed coefficient-weight bound at degree 1229. -/

namespace GF2Sparse.SignedWeight1229

private def frequency : List ℕ :=
  [101808133126899,25258413561571,6081049088867,1416285931840,317871134706,
   68414645634,14029353531,2716735113,490355574,80796147,11703889,1371565,100000]

private def overlapAt (d : ℕ) (frequency : List ℕ) (w : ℕ) : ℕ :=
  ((List.range (w+1)).map fun a =>
    Nat.fast_choose w a * ((List.range (13-max a (w-a))).map fun o =>
      Nat.fast_choose (d-w) o * frequency.getD (o+a) 0 * frequency.getD (o+w-a) 0).sum).sum

private def overlapWith := overlapAt 516

private def overlap := overlapWith frequency

private def peakAt (d : ℕ) (frequency : List ℕ) : ℕ :=
  (frequency.zipIdx.map fun (v, k) => Nat.fast_choose d k * v).sum ^ 2

private def peakWith := peakAt 516

private def peak := peakWith frequency

private def irreducibles : List ℕ := [0, 2, 1, 2, 3, 6, 9, 18, 30]

/-- The degree counts used for the bound on distinct irreducible factors. -/
theorem smallPrimeCounts : (∀ i ∈ List.range 8,
    ((List.range (i+1)).map (fun k =>
      if (k+1) ∣ i+1 then (k+1)*irreducibles.getD (k+1) 0 else 0)).sum = 2^(i+1)) ∧
    321 ≤ ((List.range 7).map fun k => (k+2)*irreducibles.getD (k+2) 0).sum := by
  decide +kernel

private def factorCap (degree : ℕ) : ℕ :=
  ((List.range 7).foldl (fun (st : ℕ × ℕ) i =>
    let d := i+2
    let used := min (st.1/d) (irreducibles.getD d 0)
    (st.1-d*used, st.2+used)) (degree, 0)).2

private def denominator : ℕ := 163 * 2^321

private def localNum (f : ℕ) : ℕ :=
  min (4*2^321) (5*160^3 * 3^(factorCap f) * 163 * 2^(321-f))

private def characterCountAt (d observed m w : ℕ) : ℕ :=
  let blocks := d/(2*m)
  let all := Nat.fast_choose d w * 2^(2*m-d-observed)
  if blocks = 0 then all else
    min all (blocks * ((List.range (w/blocks)).map (fun k => Nat.fast_choose (2*m) (k+1))).sum)

private def characterCount := characterCountAt 516

private def tailNums (free threshold : ℕ) : List ℕ :=
  (List.range (free+1)).map fun v =>
    ((SelbergWeight.krawtchoukRow free v free).zipIdx.map
      fun (val, k) => val * ((k-threshold : ℕ) : ℤ)).sum.natAbs

private def tailNumerator : ℕ :=
  let tails := tailNums 156 85
  let overlaps := (List.range 25).map overlap
  let locals := (List.range 322).map localNum
  4*2^321 * tails.head! * overlaps.head! +
    ((List.range 76).map fun i =>
      let lo := 21+4*i
      let hi := min (lo+3) 321
      let cap := ((locals.drop (lo-1)).take (hi-lo+2)).foldl max 0
      let z := 516/hi
      let coeff := ((List.range (25-z)).map fun r =>
        characterCount 20 hi (r+z) * overlaps.getD (r+z) 0).sum
      cap * coeff * ((tails.drop (156/hi)).foldl max 0)).sum

set_option maxRecDepth 30000
set_option maxHeartbeats 40000000

/-- The entire parity and Selberg weighted tail is at most 0.005025. -/
theorem signedTailArithmetic :
    10^6 * tailNumerator ≤ 5025 * denominator * overlap 0 * 2^157 := by
  decide +kernel

private def signCost70 (observed : ℕ) : ℕ :=
  ((List.range observed).map fun k => (1033+k)*2^(k/2)*(if k%2 = 0 then 70 else 99)).sum

/-- The outward bounds still leave more than the claimed number of distinct primitive polynomials. -/
theorem signedPrimitiveCountArithmetic :
    let group : ℕ := 2^1229-1
    let mass : ℚ := overlap 0 / (2^516 : ℚ)
    let gain : ℚ := 516*overlap 1 / (2*(overlap 0 : ℚ))
    let fieldCost : ℚ := 1032*(60+258+19*305) + (signCost70 20 : ℚ)/70
    let score := group*mass*(gain-60-305/20000) -
      (group.sqrt+1)*peak*fieldCost - 1229*2^1228*mass*(5025/1000000)
    group*mass*(91/100) < score ∧ (2^619 : ℚ)*1229*305*peak < score := by
  decide +kernel

private def freePrefix (free parity : ℕ) : List (ℕ × ℕ) :=
  ((List.range (free+1)).foldl (fun (rev : List (ℕ × ℕ)) k =>
    let last := rev.head!
    let count := if k % 2 = parity then Nat.fast_choose free k else 0
    (last.1 + count, last.2 + k * count) :: rev) [(0, 0)]).reverse

private def clipThreshold : ℕ := 21 * peak / 2^35

private def clippedExcessAt (d free : ℕ) (frequency : List ℕ) (base threshold parity : ℕ) : ℕ :=
  let even := freePrefix free 0
  let odd := freePrefix free 1
  ((List.range base).map fun i =>
    let row := SelbergWeight.krawtchoukRow d i 12
    let value := ((List.zipWith (fun (g : ℕ) (k : ℤ) => g*k) frequency row).sum).natAbs^2
    if value = 0 then 0 else
      let limit := min (free+1) (base-i-threshold/value)
      let totals := (if i%2 = parity then even else odd).getD limit (0, 0)
      Nat.fast_choose d i * (value*((base-i)*totals.1-totals.2)-threshold*totals.1)).sum

private def clippedExcess := clippedExcessAt 516 196

/-- Capping the score gives over nine times 2^654 polynomials for either parity. -/
theorem cappedMultiplicityArithmetic : 0 < clipThreshold ∧
    (∀ p ∈ List.range 2, 100*2^516*1229*(clippedExcess frequency 303 clipThreshold p + 9*2^654*clipThreshold) <
      91*(2^1229-1)*overlap 0) ∧ 2^658+2^196 < 2*(9*2^654) := by
  decide +kernel

private def lighter : List ℕ :=
  [80937526401525, 20205228627900, 4896663404176, 1148538982619, 259762329274,
   56380679122, 11670879365, 2284495018, 417645065, 69930827, 10357995, 1259244, 100000]

/-- The constants for the local Euler estimate through conductor degree 461. -/
theorem gradedEulerArithmetic :
    ((List.range 7).map (fun (k : ℕ) => (1 : ℚ)/(k+2 : ℕ))).sum + 461/(9*512) < 2 ∧
    (11 : ℕ)^5 < 192*4^5 ∧
    461 ≤ ((List.range 7).map fun k => (k+2)*irreducibles.getD (k+2) 0).sum := by
  decide +kernel

private def jointLocalNum (f : ℕ) : ℕ :=
  let k := factorCap f
  min (4*2^922) (min (5*230^3 * 3^k * 233 * 2^(922-f)) (192*233*2^(922+k+460-2*f)))

private def jointTailNumerator : ℕ :=
  let tails := tailNums 160 86
  let weighted := tails.zipIdx.map fun (t, v) => t * Nat.fast_choose 160 v
  let overlaps := (List.range 25).map (overlapWith lighter)
  let locals := (List.range 462).map jointLocalNum
  4*2^922 * tails.head! * overlaps.head! +
    ((List.range 111).map fun i =>
      let lo := 19+4*i
      let hi := min (lo+3) 461
      let cap := ((locals.drop (lo-1)).take (hi-lo+2)).foldl max 0
      let largest := (tails.drop (160/hi)).foldl max 0
      let total := (weighted.drop (160/hi)).sum
      let first := 516/hi
      cap * ((List.range (25-first)).map fun j =>
        let w := first+j
        let words := Nat.fast_choose 516 w * 2^(2*hi-712)
        overlaps.getD w 0 * min (characterCount 18 hi w * largest) (words * total)).sum).sum

/-- Both short codes together bound the level-230 Selberg tail. -/
theorem jointTailArithmetic : 10^6 * jointTailNumerator ≤
    5089 * (233*2^922) * overlapWith lighter 0 * 2^161 := by
  decide +kernel

/-- The signed score at cutoff 303 exceeds 0.26 times the group size and mean. -/
theorem jointScoreArithmetic :
    let n : ℕ := 2^1229-1
    let mass : ℚ := overlapWith lighter 0 / (2^516 : ℚ)
    let gain : ℚ := 516*overlapWith lighter 1 / (2*(overlapWith lighter 0 : ℚ))
    let cost : ℚ := 1032*(61+258+18*215) + (signCost70 18 : ℚ)/70
    n*mass*(26/100) < n*mass*(gain-61-215/20000) - (n.sqrt+1)*peakWith lighter*cost -
      1229*2^1228*mass*(5089/1000000) := by
  decide +kernel

/-- The positive score supplies more than 2^655 distinct 301-term polynomials across both ends. -/
theorem jointCappedArithmetic :
    let cap := 5 * peakWith lighter / 2^32
    0 < cap ∧ (∀ p ∈ List.range 2, 100*2^516*1229*(clippedExcess lighter 301 cap p +
      17*2^650*cap) < 26*(2^1229-1)*overlapWith lighter 0) ∧
      2^655+2^196 < 2*(17*2^650) := by
  decide +kernel


/-! The 299-term bound uses separate Fourier weights on the full group and its
prime-index subgroups. All quantities below are scaled integers until the final
comparison in each theorem. -/

private def frequency299 : List ℕ :=
  [9545244862007685120, 2365989149856391168, 569198569369315648,
   132497566135585136, 29730038356004148, 6399252140969411, 1312957437171020,
   254547426540128, 46041878663543, 7614369527480, 1110386466025,
   131936735765, 10000000000]

private def subgroup299 : List (ℕ × ℕ) :=
  [(54473104833,32), (40841435430,34), (38063954458,36), (65144632933,39),
   (59087830144,41), (50034522736,43), (43233950050,45), (35082214419,47),
   (56817362567,50), (43297873450,52), (64598692353,55), (45316433241,57),
   (61017688854,60), (38398607606,62), (45405718175,65), (49221438212,68),
   (49103233662,71), (42323561895,74), (66696299942,78), (36552516519,81),
   (40050052117,85)]

private def mass299 := overlapAt 520 frequency299 0
private def peak299 := peakAt 520 frequency299

private def signedNormTwice : ℕ :=
  let u := (List.range 25).map (overlapAt 520 frequency299)
  ((List.range 26).map fun k =>
    let shifted := k*u.getD (k-1) 0 + (520-k)*u.getD (k+1) 0
    Nat.fast_choose 520 k * ((shifted : ℤ)-122*u.getD k 0).natAbs).sum

private def signCost299 : ℕ :=
  ((List.range 10).map fun k => (1041+k)*2^(k/2)*(if k%2 = 0 then 70 else 99)).sum

/-- Principal score and total field character error at the new cutoff. -/
theorem field299Arithmetic :
    let g : ℕ := 2^1229-1
    let main : ℚ := -61 + 260*(overlapAt 520 frequency299 1 : ℚ)/mass299
    let err : ℚ := 2^520 * (g.sqrt+1 : ℕ) / (g : ℚ) *
      ((520*signedNormTwice : ℕ) + peak299*(signCost299 : ℚ)/70) / mass299
    431481/100000 < main ∧ err < 58994/100000 := by decide +kernel

private def subgroupCoeffs : List ℕ := subgroup299.map fun (a, e) => a * 2^(85-e)

private def subgroupDeficit : ℕ :=
  let coeffs := subgroupCoeffs
  let mass := mass299
  ((List.range 521).map fun i =>
    let row := SelbergWeight.krawtchoukRow 520 i 20
    let target := ((List.zipWith (fun (g : ℕ) (k : ℤ) => g*k) frequency299 row).sum).natAbs^2
    let fit := (mass : ℤ)*(List.zipWith (fun (g : ℕ) (k : ℤ) => g*k) coeffs row).sum
    Nat.fast_choose 520 i * (((target*2^85 : ℕ) - fit).toNat + 17*(-fit).toNat)).sum

/-- The pointwise repair covers both the deficit of the fit and its negative part. -/
theorem subgroup299Arithmetic :
    let g : ℕ := 2^1229-1
    let norm := (subgroupCoeffs.zipIdx.map fun (a,k) => Nat.fast_choose 520 k * a).sum
    let err : ℚ := 2^520*(g.sqrt+1 : ℕ)/(g : ℚ)
    let cost : ℚ := 209*((subgroupCoeffs.head! : ℚ)/20000 + 18*1040*err*norm +
      1229*2^1228*(subgroupDeficit : ℚ)/(g*2^520*mass299)) / 2^85
    cost < 31810/100000 := by decide +kernel

private def tail299Numerator : ℕ :=
  let tails := tailNums 168 90
  let weighted := tails.zipIdx.map fun (v, i) => v * Nat.fast_choose 168 i
  let overlaps := (List.range 25).map (overlapAt 520 frequency299)
  let locals := (List.range 454).map fun f =>
    let k := factorCap f
    min (4*2^906) (min (5*226^3 * 3^k * 229 * 2^(906-f)) (192*229*2^(906+k+452-2*f)))
  4*2^906*tails.head!*overlaps.head! +
    ((List.range 222).map fun i =>
      let lo := 11+2*i
      let hi := min (lo+1) 453
      let cap := ((locals.drop (lo-1)).take (hi-lo+2)).foldl max 0
      let largest := (tails.drop (168/hi)).foldl max 0
      let total := (weighted.drop (168/hi)).sum
      let first := 520/hi
      cap * ((List.range (25-first)).map fun j =>
        let w := first+j
        let words := Nat.fast_choose 520 w * 2^(2*hi-708)
        overlaps.getD w 0 * min (characterCountAt 520 10 hi w * largest) (words * total)).sum).sum

/-- The Selberg loss normalized by the field size and the weight's mean. -/
theorem tail299Arithmetic : 100000*1229*2^1228*tail299Numerator <
    333191*(2^1229-1)*(229*2^906)*mass299*2^169 := by decide +kernel

/-- The four outward bounds give score greater than .074. Capping it gives a
count exceeding nine times 2^644 at each end, including both template parities. -/
theorem count299Arithmetic :
    (74/1000 : ℚ) < (431481-58994-31810-333191)/100000 ∧
    let cap := peak299/2^29
    0 < cap ∧ (∀ p ∈ List.range 2, 1000*2^520*1229*(clippedExcessAt 520 188 frequency299 299 cap p +
      9*2^644*cap) < 74*(2^1229-1)*mass299) ∧
      2^648+2^188 < 2*(9*2^644) := by decide +kernel

end GF2Sparse.SignedWeight1229
