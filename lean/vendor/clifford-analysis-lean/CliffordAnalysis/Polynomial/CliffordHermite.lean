/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.PositionPowerDirac
public import ClassicalAnalysis.SpecialFunctions.RadialHermiteGegenbauer

/-!
# Clifford–Hermite polynomials

[DSS92, III.1.2, pp. 303–309] defines the Hermite polynomials of `ℝ^m` by
`H_{n,m}(P_k) = (−D₊)^n P_k` (1.28), where `D₊ f = e^{−x²/2} ∂(e^{x²/2} f) = (∂ − x) f` and
`P_k` is an inner spherical monogenic of degree `k`.  Here `m = n`, the Hermite index is `s`,
and the definition is the source's algebraic form `H_s(f) = (x − D)^s f` (`cliffordHermite`),
so its recurrence, Theorem 2 (ii), holds by definition (`cliffordHermite_succ`).  The
exponential form — `D₊ = D − x` and Rodrigues' formula (Theorem 1) — is proved on the smooth
layer, in `Smooth/Rodrigues.lean`.

What is proved, for `M` homogeneous monogenic of degree `k`:

* **The closed form** (`cliffordHermite_eq_hermiteSum`):
  `H_{2p}(M) = ∑_{i ≤ p} c_k(p, i) x^{2i} M` and `H_{2p+1}(M) = ∑_{i ≤ p} c_{k+1}(p, i) x^{2i+1} M`
  with `c_k(p, i) = C(p, i) ∏_{i ≤ l < p} (2l + 2k + n)` (`hermiteCoeff`).  So `H_s(M)` is a
  polynomial in `x` of degree `s` and parity `s` times `M`, with real coefficients depending on
  `k` only and leading coefficient `1` (`hermiteCoeff_self`) — the source's (1.28) and its
  `b(n, m, k) = 1` (p. 305) — and `H_{2p+1,k} = x H_{2p,k+1}`
  (`hermiteOddSum_eq_polynomialPosition`, [DSS92, III.1.2.4, Corollary (i), p. 309]).
* **The Dirac derivative** `D H_{s+1}(M) = −C(s + 1) H_s(M)`, with `C(t) = t` for even `t` and
  `t + 2k + n − 1` for odd `t` (`polynomialDirac_cliffordHermite_succ`; Remarks (2)–(3), p. 306),
  and with it **the differential equation** `D₊ D H_s = C(s) H_s` (Theorem 4, p. 305).
* **The dimension shift** `H_{s,n,k} = H_{s,n+2k,0}` (the Corollary to Theorem 1, p. 305):
  `H_s(M) = h(x) M` with `h = hermiteRadial (n + 2k) s`, the real polynomial for which
  `H_s(1) = h(x) · 1` in `ℝ^{n+2k}` (`cliffordHermite_eq_aeval_hermiteRadial`,
  `cliffordHermite_ofClifford_one`).  The source derives it from Rodrigues' formula; here it is
  read off the closed form, whose coefficients depend on `n` and `k` only through `n + 2k`.
* **The coefficients as Pochhammer symbols**,
  `c_k(p, i) = 2^{p−i} C(p, i) (n/2 + k + i)_{p−i}` (`hermiteCoeff_eq_ascPochhammer`), which is
  the coefficient of `x^{2i}` in `2^p (n/2 + k)_p ₁F₁(−p; n/2 + k; −x²/2)`.

**A sign in the source.**  [DSS92, III.1.2.4, Theorem 2 (i), p. 309] has `(−2)^p` in place of
`2^p`, which contradicts its own `b(n, m, k) = 1` and definition: at `p = 1`, `k = 0` it gives
`−x² − m`, while `(x − ∂)² 1 = x² + m` (`Examples.cliffordHermite_two_polynomialOne`).  Its
Corollary (ii) additionally writes the Laguerre argument as `x²/2` where Theorem 2 has
`−x²/2`.  The closed form here is derived from the definition, not transcribed.

Orthogonality (Theorem 3) and the norms (Theorem 6), statements about `L²(ℝ^m; e^{x²/2})`, are
proved in `Smooth/HermiteOrthogonality.lean` (`hermiteInner_cliffordHermite_eq_zero`) and
`Spherical/HermiteNorm.lean` (`hermiteInner_cliffordHermite_self_eq_smul_sphereInner`).
Completeness (Theorem 5) is `Spherical/HermiteCompleteness.lean` (`cliffordHermiteL2_isHilbertSum`).

The proof is coefficient bookkeeping: `x − D` sends `x^{2i} M` to `x^{2i+1} M + 2i x^{2i−1} M`
and `x^{2i+1} M` to `x^{2i+2} M + (2i + 2k + n) x^{2i} M` (the position-power constants of
`Polynomial/PositionPowerDirac.lean`), and the coefficients satisfy the matching Pascal-type
identities (`hermiteCoeff_succ_k`, `hermiteCoeff_succ_succ`, `hermiteCoeff_succ_zero`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open ClassicalAnalysis

open Finset

variable {n : ℕ}

/-! ### The coefficients -/

/-! ### The Hermite operator -/

/-- `x − D`, the source's `−D₊` ([DSS92, III.1.2.2, p. 304]: `D₊ = D − x`). -/
def cliffordHermiteStep (n : ℕ) : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  polynomialPositionLinearMap - polynomialDiracLinearMap

/-- The step unfolds to `x f − D f`. -/
theorem cliffordHermiteStep_apply (f : CliffordPolynomial n) :
    cliffordHermiteStep n f = polynomialPosition f - polynomialDirac f := by
  simp [cliffordHermiteStep, polynomialDiracLinearMap_apply, polynomialPosition]

/-- **The Clifford–Hermite polynomial** `H_s(f) = (x − D)^s f` ([DSS92, III.1.2.3, (1.28),
p. 304]: `H_{n,m}(P_k) = (−D₊)^n P_k`). -/
def cliffordHermite (s : ℕ) (f : CliffordPolynomial n) : CliffordPolynomial n :=
  (cliffordHermiteStep n ^ s) f

/-- `H_0(f) = f`. -/
@[simp]
theorem cliffordHermite_zero (f : CliffordPolynomial n) : cliffordHermite 0 f = f := by
  simp [cliffordHermite]

/-- **The recurrence** `H_{s+1} = (x − D) H_s` ([DSS92, III.1.2.3, Theorem 2 (ii), p. 305]). -/
theorem cliffordHermite_succ (s : ℕ) (f : CliffordPolynomial n) :
    cliffordHermite (s + 1) f =
      polynomialPosition (cliffordHermite s f) - polynomialDirac (cliffordHermite s f) := by
  rw [cliffordHermite, pow_succ', mul_apply_eq_comp, cliffordHermiteStep_apply]
  rfl

section Monogenic

variable {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
  (hmono : PolynomialMonogenic M)
include hM hmono

omit hM in
/-- `(x − D) M = x M`. -/
theorem cliffordHermiteStep_polynomialPositionPower_zero :
    cliffordHermiteStep n (polynomialPositionPower 0 M) = polynomialPositionPower 1 M := by
  rw [cliffordHermiteStep_apply, polynomialPositionPower_zero, hmono, sub_zero]
  rfl

/-- `(x − D) x^{2i+2} M = x^{2i+3} M + (2i + 2) x^{2i+1} M`. -/
theorem cliffordHermiteStep_polynomialPositionPower_even (i : ℕ) :
    cliffordHermiteStep n (polynomialPositionPower (2 * i + 2) M) =
      polynomialPositionPower (2 * i + 3) M +
        (2 * i + 2 : ℝ) • polynomialPositionPower (2 * i + 1) M := by
  rw [cliffordHermiteStep_apply, polynomialDirac_polynomialPositionPower_even hM hmono i,
    sub_neg_eq_add, ← polynomialPositionPower_succ]
  push_cast
  rfl

/-- `(x − D) x^{2i+1} M = x^{2i+2} M + (2i + 2k + n) x^{2i} M`. -/
theorem cliffordHermiteStep_polynomialPositionPower_odd (i : ℕ) :
    cliffordHermiteStep n (polynomialPositionPower (2 * i + 1) M) =
      polynomialPositionPower (2 * i + 2) M +
        hermiteFactor n k i • polynomialPositionPower (2 * i) M := by
  rw [cliffordHermiteStep_apply, polynomialDirac_polynomialPositionPower_odd hM hmono i,
    sub_neg_eq_add, ← polynomialPositionPower_succ, hermiteFactor,
    show 2 * k + n + 2 * i = 2 * i + 2 * k + n by ring]

/-- `∑_{i ≤ p} c_k(p, i) x^{2i} M`. -/
def hermiteEvenSum (n k p : ℕ) (M : CliffordPolynomial n) : CliffordPolynomial n :=
  ∑ i ∈ range (p + 1), hermiteCoeff n k p i • polynomialPositionPower (2 * i) M

/-- `∑_{i ≤ p} c_{k+1}(p, i) x^{2i+1} M`. -/
def hermiteOddSum (n k p : ℕ) (M : CliffordPolynomial n) : CliffordPolynomial n :=
  ∑ i ∈ range (p + 1), hermiteCoeff n (k + 1) p i • polynomialPositionPower (2 * i + 1) M

/-- The step from the even sum of order `p` to the odd sum of order `p`. -/
theorem cliffordHermiteStep_hermiteEvenSum (p : ℕ) :
    cliffordHermiteStep n (hermiteEvenSum n k p M) = hermiteOddSum n k p M := by
  have e1 : ∀ i : ℕ, 2 * (i + 1) = 2 * i + 2 := fun i => by ring
  have e2 : ∀ i : ℕ, 2 * (i + 1) + 1 = 2 * i + 3 := fun i => by ring
  rw [hermiteEvenSum, map_sum, sum_range_succ']
  simp only [map_smul, e1, Nat.mul_zero,
    cliffordHermiteStep_polynomialPositionPower_even hM hmono,
    cliffordHermiteStep_polynomialPositionPower_zero hmono]
  rw [hermiteOddSum]
  conv_rhs => simp only [hermiteCoeff_succ_k, add_smul, sum_add_distrib]
  rw [sum_range_succ' (fun i => hermiteCoeff n k p i • polynomialPositionPower (2 * i + 1) M),
    sum_range_succ (fun i => ((2 * i + 2) * hermiteCoeff n k p (i + 1)) • _),
    hermiteCoeff_of_lt (Nat.lt_succ_self p)]
  simp only [mul_zero, zero_smul, add_zero, e2, zero_add]
  have hsplit : ∑ i ∈ range p, hermiteCoeff n k p (i + 1) •
        (polynomialPositionPower (2 * i + 3) M +
          (2 * i + 2 : ℝ) • polynomialPositionPower (2 * i + 1) M) =
      ∑ i ∈ range p, hermiteCoeff n k p (i + 1) • polynomialPositionPower (2 * i + 3) M +
        ∑ i ∈ range p, ((2 * i + 2) * hermiteCoeff n k p (i + 1)) •
          polynomialPositionPower (2 * i + 1) M := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_add, smul_smul, mul_comm (hermiteCoeff n k p (i + 1))]
  rw [hsplit]
  abel

/-- The step from the odd sum of order `p` to the even sum of order `p + 1`. -/
theorem cliffordHermiteStep_hermiteOddSum (p : ℕ) :
    cliffordHermiteStep n (hermiteOddSum n k p M) = hermiteEvenSum n k (p + 1) M := by
  have e1 : ∀ i : ℕ, 2 * (i + 1) = 2 * i + 2 := fun i => by ring
  rw [hermiteOddSum, map_sum]
  simp only [map_smul, cliffordHermiteStep_polynomialPositionPower_odd hM hmono, smul_add,
    sum_add_distrib, smul_smul]
  rw [sum_range_succ' (fun i => (hermiteCoeff n (k + 1) p i * hermiteFactor n k i) • _)]
  rw [hermiteEvenSum,
    sum_range_succ' (fun i => hermiteCoeff n k (p + 1) i • polynomialPositionPower (2 * i) M)]
  conv_rhs => simp only [hermiteCoeff_succ_succ, hermiteCoeff_succ_zero, add_smul, sum_add_distrib]
  rw [sum_range_succ (fun i => (hermiteFactor n k (i + 1) * hermiteCoeff n (k + 1) p (i + 1)) • _),
    hermiteCoeff_of_lt (Nat.lt_succ_self p)]
  simp only [zero_mul, zero_smul, add_zero, e1, Nat.mul_zero, mul_comm (hermiteFactor n k _)]
  abel

omit hM hmono in
/-- The odd sum is `x` times the even sum of the next degree:
`H_{2p+1,k}(x) = x H_{2p,k+1}(x)` ([DSS92, III.1.2.4, Corollary (i), p. 309]). -/
theorem hermiteOddSum_eq_polynomialPosition (p : ℕ) :
    hermiteOddSum n k p M = polynomialPosition (hermiteEvenSum n (k + 1) p M) := by
  rw [hermiteOddSum, hermiteEvenSum, polynomialPosition, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, polynomialPositionPower_succ]
  rfl

/-- **The closed form of the Clifford–Hermite polynomials**: for `M` homogeneous monogenic of
degree `k`, `H_{2p}(M) = ∑_{i ≤ p} C(p, i) ∏_{i ≤ l < p} (2l + 2k + n) x^{2i} M` and
`H_{2p+1}(M) = ∑_{i ≤ p} C(p, i) ∏_{i ≤ l < p} (2l + 2k + 2 + n) x^{2i+1} M`. -/
theorem cliffordHermite_eq_hermiteSum (p : ℕ) :
    cliffordHermite (2 * p) M = hermiteEvenSum n k p M ∧
      cliffordHermite (2 * p + 1) M = hermiteOddSum n k p M := by
  induction p with
  | zero =>
      have h0 : cliffordHermite 0 M = hermiteEvenSum n k 0 M := by
        simp [hermiteEvenSum, hermiteCoeff]
      refine ⟨h0, ?_⟩
      rw [cliffordHermite_succ, ← cliffordHermiteStep_apply, h0,
        cliffordHermiteStep_hermiteEvenSum hM hmono]
  | succ p ih =>
      have he : cliffordHermite (2 * (p + 1)) M = hermiteEvenSum n k (p + 1) M := by
        rw [show 2 * (p + 1) = 2 * p + 1 + 1 by ring, cliffordHermite_succ,
          ← cliffordHermiteStep_apply, ih.2, cliffordHermiteStep_hermiteOddSum hM hmono]
      refine ⟨he, ?_⟩
      rw [cliffordHermite_succ, ← cliffordHermiteStep_apply, he,
        cliffordHermiteStep_hermiteEvenSum hM hmono]

/-- `D` on the odd sum. -/
theorem polynomialDirac_hermiteOddSum (p : ℕ) :
    polynomialDirac (hermiteOddSum n k p M) = -(hermiteFactor n k p • hermiteEvenSum n k p M) := by
  rw [← polynomialDiracLinearMap_apply, hermiteOddSum, hermiteEvenSum, map_sum, smul_sum,
    ← sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, polynomialDiracLinearMap_apply,
    polynomialDirac_polynomialPositionPower_odd hM hmono i, smul_neg, smul_smul, smul_smul,
    show ((2 * k + n + 2 * i : ℕ) : ℝ) = hermiteFactor n k i by
      rw [hermiteFactor]; congr 1; ring,
    hermiteCoeff_succ_k_mul_hermiteFactor]

/-- `D` on the even sum. -/
theorem polynomialDirac_hermiteEvenSum_succ (p : ℕ) :
    polynomialDirac (hermiteEvenSum n k (p + 1) M) =
      -((2 * p + 2 : ℝ) • hermiteOddSum n k p M) := by
  rw [← polynomialDiracLinearMap_apply, hermiteEvenSum, map_sum,
    sum_range_succ' (fun i => polynomialDiracLinearMap _), hermiteOddSum, smul_sum,
    ← sum_neg_distrib]
  have hD : polynomialDirac M = 0 := hmono
  simp only [map_smul, polynomialDiracLinearMap_apply, Nat.mul_zero, polynomialPositionPower_zero,
    hD, smul_zero, add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [show 2 * (i + 1) = 2 * i + 2 by ring, polynomialDirac_polynomialPositionPower_even hM hmono i,
    smul_neg, smul_smul, smul_smul]
  push_cast
  rw [hermiteCoeff_succ_succ_mul]

/-- **The Dirac derivative of a Clifford–Hermite polynomial**:
`D H_{s+1}(M) = −C(s + 1) H_s(M)`, with `C(t) = t` for even `t` and `t + 2k + n − 1` for odd `t`
([DSS92, III.1.2.3, Remarks (2)–(3), p. 306], with `m = n`). -/
theorem polynomialDirac_cliffordHermite_succ (s : ℕ) :
    polynomialDirac (cliffordHermite (s + 1) M) =
      -(positionPowerDiracConstant n k (s + 1) • cliffordHermite s M) := by
  rcases Nat.even_or_odd s with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [show p + p + 1 = 2 * p + 1 by ring, show p + p = 2 * p by ring,
      (cliffordHermite_eq_hermiteSum hM hmono p).2, (cliffordHermite_eq_hermiteSum hM hmono p).1,
      polynomialDirac_hermiteOddSum hM hmono]
    have hodd : ¬ Even (2 * p + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one p)
    simp only [positionPowerDiracConstant, hodd, ↓reduceIte, hermiteFactor]
    push_cast
    congr 2
    ring
  · rw [show 2 * p + 1 + 1 = 2 * (p + 1) by ring, (cliffordHermite_eq_hermiteSum hM hmono _).1,
      (cliffordHermite_eq_hermiteSum hM hmono p).2, polynomialDirac_hermiteEvenSum_succ hM hmono]
    have heven : Even (2 * (p + 1)) := even_two_mul _
    simp only [positionPowerDiracConstant, heven, ↓reduceIte]
    push_cast
    congr 2
    ring

/-- **The differential equation** `D₊ D H_s(M) = C(s) H_s(M)`, `D₊ = D − x`
([DSS92, III.1.2.3, Theorem 4, p. 305]); for `s = 0` both sides vanish, `C(0) = 0`. -/
theorem polynomialDirac_sub_polynomialPosition_cliffordHermite (s : ℕ) :
    polynomialDirac (polynomialDirac (cliffordHermite s M)) -
        polynomialPosition (polynomialDirac (cliffordHermite s M)) =
      positionPowerDiracConstant n k s • cliffordHermite s M := by
  rcases s with _ | s
  · have hD : polynomialDirac M = 0 := hmono
    simp [hD, positionPowerDiracConstant, polynomialDirac_zero, polynomialPosition]
  · rw [polynomialDirac_cliffordHermite_succ hM hmono, cliffordHermite_succ s M]
    rw [← polynomialDiracLinearMap_apply, ← polynomialDiracLinearMap_apply,
      show polynomialPosition (-(positionPowerDiracConstant n k (s + 1) • cliffordHermite s M)) =
        polynomialPositionLinearMap (-(positionPowerDiracConstant n k (s + 1) •
          cliffordHermite s M)) from rfl,
      map_neg, map_smul, map_neg, map_smul, polynomialDiracLinearMap_apply]
    change -(positionPowerDiracConstant n k (s + 1) • polynomialDirac (cliffordHermite s M)) -
        -(positionPowerDiracConstant n k (s + 1) • polynomialPosition (cliffordHermite s M)) = _
    rw [smul_sub]
    abel

/-- **The commutator `x D − D x` on a Clifford–Hermite polynomial**:
`(x D − D x) H_s(M) = (C(s + 1) − C(s)) H_s(M)` ([BDeSDeSS07, §2]: the radial `H_ℓ` are eigenfunctions
of `x∂ − ∂x` with eigenvalues `α_{2p} = m`, `α_{2p+1} = 2 − m` for `k = 0`). -/
theorem polynomialPosition_polynomialDirac_sub_cliffordHermite (s : ℕ) :
    polynomialPosition (polynomialDirac (cliffordHermite s M)) -
        polynomialDirac (polynomialPosition (cliffordHermite s M)) =
      (positionPowerDiracConstant n k (s + 1) - positionPowerDiracConstant n k s) •
        cliffordHermite s M := by
  have hX : polynomialPosition (cliffordHermite s M) =
      cliffordHermite (s + 1) M + polynomialDirac (cliffordHermite s M) := by
    rw [cliffordHermite_succ]; abel
  have hD := polynomialDirac_cliffordHermite_succ hM hmono s
  have hE := polynomialDirac_sub_polynomialPosition_cliffordHermite hM hmono s
  have hadd : ∀ a b : CliffordPolynomial n,
      polynomialDirac (a + b) = polynomialDirac a + polynomialDirac b := fun a b => by
    simpa [polynomialDiracLinearMap_apply] using (polynomialDiracLinearMap (n := n)).map_add a b
  rw [hX, hadd, hD]
  linear_combination (norm := module) (-1 : ℝ) • hE

end Monogenic

/-! ### The dimension shift `H_{s,n,k} = H_{s,n+2k,0}` -/

/-- The powers of the position operator are `polynomialPositionPower`. -/
theorem polynomialPositionLinearMap_pow_apply (j : ℕ) (f : CliffordPolynomial n) :
    ((polynomialPositionLinearMap (n := n)) ^ j) f = polynomialPositionPower j f := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, polynomialPositionPower_succ]
      rfl

/-- `h(x) f = ∑ⱼ hⱼ x^j f` for `h = ∑ᵢ cᵢ t^{eᵢ}`. -/
theorem aeval_polynomialPosition_sum (s : Finset ℕ) (c : ℕ → ℝ) (e : ℕ → ℕ)
    (f : CliffordPolynomial n) :
    Polynomial.aeval (polynomialPositionLinearMap (n := n))
        (∑ i ∈ s, Polynomial.C (c i) * Polynomial.X ^ e i) f =
      ∑ i ∈ s, c i • polynomialPositionPower (e i) f := by
  simp only [map_sum, LinearMap.sum_apply, map_mul, Polynomial.aeval_C, map_pow,
    Polynomial.aeval_X, mul_apply_eq_comp, polynomialPositionLinearMap_pow_apply,
    Module.algebraMap_end_apply]

section Monogenic

variable {k : ℕ} {M : CliffordPolynomial n} (hM : M ∈ homogeneousCliffordSubmodule n k)
  (hmono : PolynomialMonogenic M)
include hM hmono

/-- **The dimension shift** ([DSS92, III.1.2.3, Corollary to Theorem 1, p. 305]:
`H_{n,m}(P_k)(x) = [H_{n,m+2k,0}(x)]^{rest}`): for `M` homogeneous monogenic of degree `k` in
`ℝⁿ`, `H_s(M) = h(x) M` with `h` the radial Hermite polynomial of `ℝ^{n+2k}`. -/
theorem cliffordHermite_eq_aeval_hermiteRadial (s : ℕ) :
    cliffordHermite s M =
      Polynomial.aeval (polynomialPositionLinearMap (n := n)) (hermiteRadial (n + 2 * k) s) M := by
  rw [hermiteRadial, aeval_polynomialPosition_sum]
  rcases Nat.even_or_odd' s with ⟨p, rfl | rfl⟩
  · rw [(cliffordHermite_eq_hermiteSum hM hmono p).1, hermiteEvenSum,
      show 2 * p / 2 = p by omega, show 2 * p % 2 = 0 by omega]
    simp only [add_zero, hermiteCoeff_eq_hermiteCoeff_add n k]
  · rw [(cliffordHermite_eq_hermiteSum hM hmono p).2, hermiteOddSum,
      show (2 * p + 1) / 2 = p by omega, show (2 * p + 1) % 2 = 1 by omega]
    simp only [hermiteCoeff_succ_eq_hermiteCoeff_add n k]

end Monogenic

/-- **The radial polynomial is that of `H_s(1)`**: in `ℝ^N`, `H_s(1) = h(x) · 1` with
`h = hermiteRadial N s`.  With `cliffordHermite_eq_aeval_hermiteRadial` this is the source's
corollary: the polynomial attached to `P_k` in `ℝⁿ` is the one attached to `1` in `ℝ^{n+2k}`. -/
theorem cliffordHermite_ofClifford_one (N s : ℕ) :
    cliffordHermite s (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra N)) =
      Polynomial.aeval (polynomialPositionLinearMap (n := N)) (hermiteRadial N s)
        (CliffordPolynomial.ofClifford 1) := by
  simpa using cliffordHermite_eq_aeval_hermiteRadial
    (CliffordPolynomial.ofClifford_mem_degree_zero 1) (polynomialDirac_ofClifford 1) s

/-- **The radial constants** ([BDeSDeSS07, §2]): `C(2p) = 2p`, `C(2p + 1) = 2p + n` for `k = 0`. -/
theorem positionPowerDiracConstant_zero_radial (p : ℕ) :
    positionPowerDiracConstant n 0 (2 * p) = 2 * p ∧
      positionPowerDiracConstant n 0 (2 * p + 1) = 2 * p + n := by
  have hodd : ¬ Even (2 * p + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one p)
  refine ⟨?_, ?_⟩
  · simp [positionPowerDiracConstant]
  · simp only [positionPowerDiracConstant, hodd, ↓reduceIte]
    push_cast; ring

/-- **The radial `H_ℓ` are eigenfunctions of `x D − D x`** ([BDeSDeSS07, §2]): the eigenvalues are
`n` for `ℓ = 2p` and `2 − n` for `ℓ = 2p + 1`. -/
theorem polynomialPosition_polynomialDirac_sub_cliffordHermite_one (p : ℕ) :
    polynomialPosition (polynomialDirac (cliffordHermite (2 * p)
          (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra n)))) -
        polynomialDirac (polynomialPosition (cliffordHermite (2 * p) (CliffordPolynomial.ofClifford 1))) =
      (n : ℝ) • cliffordHermite (2 * p) (CliffordPolynomial.ofClifford 1) ∧
    polynomialPosition (polynomialDirac (cliffordHermite (2 * p + 1)
          (CliffordPolynomial.ofClifford (1 : EuclideanCliffordAlgebra n)))) -
        polynomialDirac (polynomialPosition (cliffordHermite (2 * p + 1)
          (CliffordPolynomial.ofClifford 1))) =
      (-(n : ℝ) + 2) • cliffordHermite (2 * p + 1) (CliffordPolynomial.ofClifford 1) := by
  have h := fun s => polynomialPosition_polynomialDirac_sub_cliffordHermite
    (CliffordPolynomial.ofClifford_mem_degree_zero (1 : EuclideanCliffordAlgebra n))
    (polynomialDirac_ofClifford 1) s
  obtain ⟨c0, c1⟩ := positionPowerDiracConstant_zero_radial (n := n) p
  obtain ⟨c2, -⟩ := positionPowerDiracConstant_zero_radial (n := n) (p + 1)
  refine ⟨?_, ?_⟩
  · rw [h, c1, c0]; congr 1; ring
  · rw [h, show 2 * p + 1 + 1 = 2 * (p + 1) by ring, c2, c1]; congr 1; push_cast; ring

end CliffordAnalysis
