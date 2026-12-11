/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import Mathlib.LinearAlgebra.Complex.Module
public import ClassicalAnalysis.PotentialTheory.HarmonicPolynomial

/-!
# The scalar harmonic Fischer decomposition

For `0 < n`, every homogeneous real polynomial of degree `d` in `n` variables
splits as

`P = ∑_{j ≤ d/2} |x|^(2j) H_{d - 2j}`,

with each `H_{d-2j}` harmonic and homogeneous of degree `d - 2j`, and the
components are unique.

The hypothesis `0 < n` is necessary for uniqueness, not decoration: at `n = 0`
the squared radius and the Laplacian are both the empty sum, so every
polynomial is harmonic and `|x|^(2j)` vanishes for `j ≥ 1`, leaving the
components above degree `0` completely undetermined.  Existence survives at
`n = 0`; uniqueness does not.  This is the classical (scalar-valued) Fischer
decomposition; the statements here are phrased entirely in terms of
`MvPolynomial (Fin n) ℝ`, `MvPolynomial.homogeneousSubmodule` and the formal
Laplacian `scalarLaplacian = ∑ i, (pderiv i)²`, with the squared radius
represented by the scalar polynomial `∑ i, X i ^ 2`.  These are, by definition, the real case of
the field-generic layer of `ClassicalAnalysis/PotentialTheory/HarmonicPolynomial.lean`
(`scalarLaplacian_eq_polyLaplacian`, `scalarRadiusSq_eq_polyRadiusSq`,
`scalarHarmonicSubmodule_eq_harmonicSubmodule`).

Existence and uniqueness of the expansion (`exists_scalarHarmonicFischer_decomposition`,
`scalarHarmonicFischer_expansion_unique`) are the real case of the generic
`ClassicalAnalysis.exists_harmonic_expansion` and `ClassicalAnalysis.harmonic_expansion_unique`.
The canonical components `scalarHarmonicFischerComponent` are explicit.  The harmonic
projection of a degree-`d` polynomial is the finite radial–Laplacian formula

`H p = ∑_{j ≤ d/2} cⱼ |x|^{2j} Δʲ p`,   `c₀ = 1`,   `c_{j+1} = −cⱼ / (2(j+1)(2(d − 2(j+1)) + n + 2j))`

(`scalarHarmonicFischerProjection`, `harmonicProjectionCoefficient`), whose coefficients cancel
the adjacent terms of `Δ(|x|^{2(j+1)} g) = |x|^{2(j+1)} Δg + 2(j+1)(n + 2k + 2j)|x|^{2j} g` for
`g ∈ P_k` (`scalarLaplacian_scalarRadiusSq_pow_succ_mul_of_isHomogeneous`), so that `H p` is
harmonic for homogeneous `p`; `p − H p` is `|x|²` times an explicit remainder, and iterating on
the remainder `d / 2 + 1` times gives the components together with the reconstruction identity
`p = ∑_{j ≤ d/2} |x|^{2j} Hⱼ p` for every polynomial `p`, a formal telescoping.  The
Clifford-valued components of `CliffordAnalysis.Polynomial.FischerHarmonic` are built by the
same formula, and on `1 ⊗ p` they are `1 ⊗ Hⱼ p`
(`CliffordAnalysis.Polynomial.ScalarFischerBridge`).

The final section shows that the harmonic submodules appearing in the
decomposition are not the zero module: `scalarHarmonicSubmodule n k ≠ ⊥` for
`k ≤ n` (with the explicit witness `scalarSquarefreeMonomial`) and, without any
bound on `k`, whenever `1 < n`.  Both are non-vanishing statements; the dimension formula
for `H_k` is `finrank_scalarHarmonic_closedForm_of_two_le` in
`ClassicalAnalysis/PolynomialFischer/HarmonicDimension.lean`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ClassicalAnalysis

/-! ### The scalar Laplacian -/

/-- The formal Laplacian `∑ i, ∂²/∂xᵢ²` on real multivariate polynomials:
`ClassicalAnalysis.polyLaplacian` over `ℝ`, reducibly, so its lemmas apply. -/
abbrev scalarLaplacian {n : ℕ} :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  ClassicalAnalysis.polyLaplacian ℝ n

/-- Applying the formal Laplacian is summing the second partial derivatives.

Not a result: `scalarLaplacian` is *defined* as `∑ i, pderiv i ∘ pderiv i`, and the proof
only pushes the application through the finite sum of linear maps
(`LinearMap.sum_apply`).  What licenses calling this operator the Laplacian of the
Clifford theory is the pair `CliffordAnalysis.polynomialLaplacian_ofMvPolynomial` and
`CliffordAnalysis.polynomialScalarPart_polynomialLaplacian`, not this lemma. -/
theorem scalarLaplacian_apply {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    scalarLaplacian p =
      ∑ i : Fin n, MvPolynomial.pderiv i (MvPolynomial.pderiv i p) :=
  ClassicalAnalysis.polyLaplacian_apply p

open MvPolynomial in
/-- The Laplacian of `xᵢ P`: `Δ(xᵢ P) = 2 ∂ᵢ P + xᵢ Δ P`. -/
theorem scalarLaplacian_X_mul (i : Fin n) (P : MvPolynomial (Fin n) ℝ) :
    scalarLaplacian (X i * P) = 2 * pderiv i P + X i * scalarLaplacian P := by
  classical
  simp only [scalarLaplacian_apply, Derivation.leibniz, smul_eq_mul, map_add, pderiv_X,
    Pi.single_apply]
  simp only [Finset.mul_sum]
  rw [show 2 * pderiv i P = ∑ j : Fin n, if i = j then 2 * pderiv i P else 0 by simp,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp; ring
  · simp [hij]

/-- A real multivariate polynomial annihilated by the formal Laplacian. -/
def ScalarHarmonic {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : Prop :=
  scalarLaplacian p = 0

/-- The squared Euclidean radius `|x|² = ∑ᵢ xᵢ²` as a real polynomial:
`ClassicalAnalysis.polyRadiusSq` over `ℝ`, reducibly. -/
abbrev scalarRadiusSq (n : ℕ) : MvPolynomial (Fin n) ℝ :=
  ClassicalAnalysis.polyRadiusSq ℝ n

/-- The real submodule of homogeneous harmonic scalar polynomials of degree `k`:
`ClassicalAnalysis.harmonicSubmodule` over `ℝ`, reducibly. -/
abbrev scalarHarmonicSubmodule (n k : ℕ) :
    Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  ClassicalAnalysis.harmonicSubmodule ℝ n k

/-- Membership unfolding: `scalarHarmonicSubmodule n k` is `harmonicSubmodule ℝ n k`, the
intersection of the degree-`k` homogeneous submodule with `ker Δ`, and `ScalarHarmonic p` is
*defined* as `scalarLaplacian p = 0`, so the proof is `mem_harmonicSubmodule`. -/
@[simp]
theorem mem_scalarHarmonicSubmodule
    {n k : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    p ∈ scalarHarmonicSubmodule n k ↔
      p.IsHomogeneous k ∧ ScalarHarmonic p :=
  ClassicalAnalysis.mem_harmonicSubmodule

/-! ### The field-generic layer at `𝕜 = ℝ` -/

/-- The scalar Laplacian is `ClassicalAnalysis.polyLaplacian` over `ℝ`. -/
theorem scalarLaplacian_eq_polyLaplacian {n : ℕ} :
    (scalarLaplacian : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ) =
      ClassicalAnalysis.polyLaplacian ℝ n :=
  rfl

/-- `|x|²` is `ClassicalAnalysis.polyRadiusSq` over `ℝ`. -/
theorem scalarRadiusSq_eq_polyRadiusSq (n : ℕ) :
    scalarRadiusSq n = ClassicalAnalysis.polyRadiusSq ℝ n :=
  rfl

/-- The harmonic pieces are `ClassicalAnalysis.harmonicSubmodule` over `ℝ`. -/
theorem scalarHarmonicSubmodule_eq_harmonicSubmodule (n k : ℕ) :
    scalarHarmonicSubmodule n k = ClassicalAnalysis.harmonicSubmodule ℝ n k :=
  rfl

/-! ### Degrees under the Laplacian -/

/-- The Laplacian kills homogeneous polynomials of degree below two. -/
theorem scalarLaplacian_eq_zero_of_isHomogeneous_lt_two
    {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) (hd : d < 2) :
    scalarLaplacian p = 0 :=
  polyLaplacian_eq_zero_of_lt_two hd hp

/-- The Laplacian lowers homogeneous degree by two. -/
theorem _root_.MvPolynomial.IsHomogeneous.scalarLaplacian
    {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) :
    (ClassicalAnalysis.scalarLaplacian p).IsHomogeneous (d - 2) :=
  isHomogeneous_polyLaplacian hp

/-- `Δᵃ` lowers homogeneous degree by `2a`. -/
theorem _root_.MvPolynomial.IsHomogeneous.scalarLaplacian_iterate
    {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) (a : ℕ) :
    (ClassicalAnalysis.scalarLaplacian^[a] p).IsHomogeneous (d - 2 * a) := by
  induction a with
  | zero => simpa using hp
  | succ a ih =>
      rw [Function.iterate_succ_apply']
      simpa [Nat.sub_sub, mul_add] using ih.scalarLaplacian

/-- `Δ^{d/2 + 1}` kills a homogeneous polynomial of degree `d`. -/
theorem scalarLaplacian_iterate_half_add_one_eq_zero
    {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) :
    scalarLaplacian^[d / 2 + 1] p = 0 := by
  rw [Function.iterate_succ_apply']
  exact scalarLaplacian_eq_zero_of_isHomogeneous_lt_two (hp.scalarLaplacian_iterate (d / 2))
    (by omega)

/-- **`Δ(|x|^{2(j+1)} g) = |x|^{2(j+1)} Δg + 2(j+1)(n + 2k + 2j)|x|^{2j} g`** for `g ∈ P_k`; for
harmonic `g` this is `ClassicalAnalysis.polyLaplacian_polyRadiusSq_pow_mul`. -/
theorem scalarLaplacian_scalarRadiusSq_pow_succ_mul_of_isHomogeneous
    {n k : ℕ} {g : MvPolynomial (Fin n) ℝ} (hg : g.IsHomogeneous k) (j : ℕ) :
    scalarLaplacian (scalarRadiusSq n ^ (j + 1) * g) =
      scalarRadiusSq n ^ (j + 1) * scalarLaplacian g +
        ((2 * (j + 1) * (n + 2 * k + 2 * j) : ℕ) : ℝ) • (scalarRadiusSq n ^ j * g) := by
  induction j with
  | zero =>
    rw [pow_one, polyLaplacian_polyRadiusSq_mul hg, pow_zero, one_mul]
    congr 3
    ring
  | succ j ih =>
    rw [pow_succ' _ (j + 1), mul_assoc,
      polyLaplacian_polyRadiusSq_mul (polyRadiusSq_pow_mul_isHomogeneous _ hg), ih, mul_add,
      mul_smul_comm, ← mul_assoc, ← pow_succ', ← mul_assoc, ← pow_succ', add_assoc, ← add_smul]
    congr 2
    push_cast
    ring

/-! ### The harmonic projection -/

/-- The radial–Laplacian coefficient attached to the `(j+1)`st correction term of the harmonic
projection of a degree-`d` homogeneous polynomial. -/
def harmonicProjectionDenominator (n d j : ℕ) : ℕ :=
  2 * (j + 1) * (2 * (d - 2 * (j + 1)) + n + 2 * j)

/-- The denominator in the harmonic-projection recurrence is positive in positive dimension. -/
theorem harmonicProjectionDenominator_pos {n : ℕ} (hn : 0 < n) (d j : ℕ) :
    0 < harmonicProjectionDenominator n d j := by
  unfold harmonicProjectionDenominator
  exact Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos j)) (by omega)

/-- Coefficients of the finite harmonic projector. They are normalized by `c₀ = 1` and
recursively chosen to cancel adjacent Laplacian terms
(`harmonicProjectionCoefficient_mul_denominator`). -/
def harmonicProjectionCoefficient (n d : ℕ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => -harmonicProjectionCoefficient n d j / (harmonicProjectionDenominator n d j : ℝ)

/-- Defining equation of `harmonicProjectionCoefficient` at `0`; true by `rfl`.  That the
coefficients do cancel adjacent Laplacian terms is `harmonicProjectionCoefficient_mul_denominator`. -/
@[simp]
theorem harmonicProjectionCoefficient_zero (n d : ℕ) : harmonicProjectionCoefficient n d 0 = 1 :=
  rfl

/-- Defining equation of `harmonicProjectionCoefficient` at a successor; true by `rfl`. -/
@[simp]
theorem harmonicProjectionCoefficient_succ (n d j : ℕ) :
    harmonicProjectionCoefficient n d (j + 1) =
      -harmonicProjectionCoefficient n d j / (harmonicProjectionDenominator n d j : ℝ) :=
  rfl

/-- The recursive projector coefficients cancel the radial correction coefficient from the
iterated Laplacian formula. -/
theorem harmonicProjectionCoefficient_mul_denominator {n : ℕ} (hn : 0 < n) (d j : ℕ) :
    harmonicProjectionCoefficient n d (j + 1) * (harmonicProjectionDenominator n d j : ℝ) =
      -harmonicProjectionCoefficient n d j := by
  have hReal : (harmonicProjectionDenominator n d j : ℝ) ≠ 0 := by
    exact_mod_cast (harmonicProjectionDenominator_pos hn d j).ne'
  rw [harmonicProjectionCoefficient_succ]
  exact div_mul_cancel₀ _ hReal

/-- **The harmonic projection** of a degree-`d` polynomial, the finite radial–Laplacian formula
`∑_{j ≤ d/2} cⱼ |x|^{2j} Δʲ p`.  For homogeneous `p` of degree `d` it is harmonic
(`scalarLaplacian_scalarHarmonicFischerProjection`) and `p` minus it is a multiple of `|x|²`
(`eq_scalarHarmonicFischerProjection_add_scalarRadiusSq_mul`). -/
def scalarHarmonicFischerProjection (n d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  ∑ j ∈ Finset.range (d / 2 + 1),
    harmonicProjectionCoefficient n d j • (scalarRadiusSq n ^ j * scalarLaplacian^[j] p)

/-- The radial remainder of the harmonic projection,
`−∑_{j < d/2} c_{j+1} |x|^{2j} Δ^{j+1} p`. -/
def scalarHarmonicFischerProjectionRemainder (n d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ :=
  -∑ j ∈ Finset.range (d / 2),
    harmonicProjectionCoefficient n d (j + 1) •
      (scalarRadiusSq n ^ j * scalarLaplacian^[j + 1] p)

/-- **`p = H p + |x|² R p`**, for every polynomial `p` and every `d`: a formal identity, the
`j = 0` term of the projection being `p`. -/
theorem eq_scalarHarmonicFischerProjection_add_scalarRadiusSq_mul
    {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    p = scalarHarmonicFischerProjection n d p +
      scalarRadiusSq n * scalarHarmonicFischerProjectionRemainder n d p := by
  rw [scalarHarmonicFischerProjection, scalarHarmonicFischerProjectionRemainder,
    Finset.sum_range_succ', mul_neg, Finset.mul_sum]
  simp only [harmonicProjectionCoefficient_zero, pow_zero, one_mul, Function.iterate_zero, id_eq,
    one_smul, mul_smul_comm, ← mul_assoc, ← pow_succ']
  abel

/-- The `j`th summand of the projection is homogeneous of degree `d` for `j ≤ d / 2`. -/
private theorem isHomogeneous_projectionTerm {n d j : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) (hj : 2 * j ≤ d) (c : ℝ) :
    (c • (scalarRadiusSq n ^ j * scalarLaplacian^[j] p)).IsHomogeneous d := by
  have h := polyRadiusSq_pow_mul_isHomogeneous (𝕜 := ℝ) j (hp.scalarLaplacian_iterate j)
  rw [Nat.sub_add_cancel hj] at h
  rw [MvPolynomial.smul_eq_C_mul]
  simpa using (MvPolynomial.isHomogeneous_C _ c).mul h

/-- The harmonic projection preserves homogeneous degree. -/
theorem _root_.MvPolynomial.IsHomogeneous.scalarHarmonicFischerProjection {n d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) : (scalarHarmonicFischerProjection n d p).IsHomogeneous d :=
  MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj =>
    isHomogeneous_projectionTerm hp (by have := Finset.mem_range.mp hj; omega) _

/-- The radial remainder of a degree-`d` homogeneous polynomial is homogeneous of degree
`d − 2`. -/
theorem _root_.MvPolynomial.IsHomogeneous.scalarHarmonicFischerProjectionRemainder {n d : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) :
    (scalarHarmonicFischerProjectionRemainder n d p).IsHomogeneous (d - 2) := by
  refine (MvPolynomial.IsHomogeneous.sum _ _ _ fun j hj => ?_).neg
  have hj' := Finset.mem_range.mp hj
  have h := isHomogeneous_projectionTerm (n := n) (d := d - 2) (j := j) hp.scalarLaplacian
    (by omega) (harmonicProjectionCoefficient n d (j + 1))
  rwa [← Function.iterate_succ_apply] at h

/-- **The harmonic projection of a homogeneous polynomial is harmonic** (`0 < n`): the
coefficients cancel adjacent terms, so `Δ` of the partial sum up to `m` is
`c_m |x|^{2m} Δ^{m+1} p`, which vanishes at `m = d / 2`. -/
theorem scalarLaplacian_scalarHarmonicFischerProjection {n d : ℕ} (hn : 0 < n)
    {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) :
    scalarLaplacian (scalarHarmonicFischerProjection n d p) = 0 := by
  have hpartial : ∀ m, 2 * m ≤ d →
      scalarLaplacian (∑ j ∈ Finset.range (m + 1),
        harmonicProjectionCoefficient n d j • (scalarRadiusSq n ^ j * scalarLaplacian^[j] p)) =
        harmonicProjectionCoefficient n d m •
          (scalarRadiusSq n ^ m * scalarLaplacian^[m + 1] p) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp
    | succ m ih =>
      intro hm
      have hg := hp.scalarLaplacian_iterate (m + 1)
      rw [Finset.sum_range_succ, map_add, ih (by omega), map_smul,
        scalarLaplacian_scalarRadiusSq_pow_succ_mul_of_isHomogeneous hg m,
        ← Function.iterate_succ_apply' scalarLaplacian (m + 1), smul_add, smul_smul]
      have hden : ((2 * (m + 1) * (n + 2 * (d - 2 * (m + 1)) + 2 * m) : ℕ) : ℝ) =
          (harmonicProjectionDenominator n d m : ℝ) := by
        rw [harmonicProjectionDenominator]
        congr 1
        ring
      rw [hden, harmonicProjectionCoefficient_mul_denominator hn, neg_smul]
      abel
  rw [scalarHarmonicFischerProjection, hpartial (d / 2) (by omega),
    scalarLaplacian_iterate_half_add_one_eq_zero hp, mul_zero, smul_zero]

/-! ### The iterated decomposition -/

/-- The remainder chain: start from `p` and repeatedly pass to the radial remainder of the
harmonic projection, in degrees `d, d − 2, d − 4, …`. -/
def scalarHarmonicFischerRemainderChain (n d : ℕ) :
    ℕ → MvPolynomial (Fin n) ℝ → MvPolynomial (Fin n) ℝ
  | 0, p => p
  | j + 1, p =>
      scalarHarmonicFischerProjectionRemainder n (d - 2 * j)
        (scalarHarmonicFischerRemainderChain n d j p)

/-- The `j`th harmonic Fischer component of a degree-`d` scalar polynomial: the harmonic
projection, in degree `d − 2j`, of the `j`th remainder of the chain.  For homogeneous `p` of
degree `d` it is harmonic of degree `d − 2j`
(`scalarHarmonicFischerComponent_mem_scalarHarmonicSubmodule`), and `p = ∑ⱼ |x|^{2j} Hⱼ p`
(`scalarHarmonicFischer_reconstruction`). -/
def scalarHarmonicFischerComponent
    (n d j : ℕ) (p : MvPolynomial (Fin n) ℝ) : MvPolynomial (Fin n) ℝ :=
  scalarHarmonicFischerProjection n (d - 2 * j) (scalarHarmonicFischerRemainderChain n d j p)

/-- Defining equation of `scalarHarmonicFischerRemainderChain` at `0`; true by `rfl`. -/
@[simp]
theorem scalarHarmonicFischerRemainderChain_zero (n d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    scalarHarmonicFischerRemainderChain n d 0 p = p :=
  rfl

/-- Defining equation of `scalarHarmonicFischerRemainderChain` at a successor; true by `rfl`. -/
@[simp]
theorem scalarHarmonicFischerRemainderChain_succ (n d j : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    scalarHarmonicFischerRemainderChain n d (j + 1) p =
      scalarHarmonicFischerProjectionRemainder n (d - 2 * j)
        (scalarHarmonicFischerRemainderChain n d j p) :=
  rfl

/-- The `j`th remainder of a degree-`d` homogeneous polynomial is homogeneous of degree
`d − 2j`, while `2j ≤ d`. -/
private theorem isHomogeneous_scalarHarmonicFischerRemainderChain {n d j : ℕ}
    {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d) (hj : 2 * j ≤ d) :
    (scalarHarmonicFischerRemainderChain n d j p).IsHomogeneous (d - 2 * j) := by
  induction j with
  | zero => simpa using hp
  | succ j ih =>
    rw [scalarHarmonicFischerRemainderChain_succ]
    have h := (ih (by omega)).scalarHarmonicFischerProjectionRemainder
    rwa [Nat.sub_sub, ← mul_add_one] at h

/-- Partial reconstruction: `p = ∑_{j < m} |x|^{2j} Hⱼ p + |x|^{2m} Rₘ p`. -/
private theorem scalarHarmonicFischer_partial_reconstruction {n d : ℕ} (m : ℕ)
    (p : MvPolynomial (Fin n) ℝ) :
    p = ∑ j ∈ Finset.range m, scalarRadiusSq n ^ j * scalarHarmonicFischerComponent n d j p +
      scalarRadiusSq n ^ m * scalarHarmonicFischerRemainderChain n d m p := by
  induction m with
  | zero => simp
  | succ m ih =>
    calc p = _ := ih
      _ = ∑ j ∈ Finset.range m, scalarRadiusSq n ^ j * scalarHarmonicFischerComponent n d j p +
          scalarRadiusSq n ^ m * (scalarHarmonicFischerProjection n (d - 2 * m)
            (scalarHarmonicFischerRemainderChain n d m p) + scalarRadiusSq n *
              scalarHarmonicFischerProjectionRemainder n (d - 2 * m)
                (scalarHarmonicFischerRemainderChain n d m p)) := by
        rw [← eq_scalarHarmonicFischerProjection_add_scalarRadiusSq_mul]
      _ = _ := by
        rw [Finset.sum_range_succ, scalarHarmonicFischerRemainderChain_succ,
          scalarHarmonicFischerComponent]
        ring

/-- After `d / 2 + 1` steps the remainder chain vanishes: the last degree is `0` or `1`, and
the remainder in such a degree is an empty sum. -/
private theorem scalarHarmonicFischerRemainderChain_terminal {n d : ℕ}
    (p : MvPolynomial (Fin n) ℝ) :
    scalarHarmonicFischerRemainderChain n d (d / 2 + 1) p = 0 := by
  rw [scalarHarmonicFischerRemainderChain_succ, scalarHarmonicFischerProjectionRemainder,
    show (d - 2 * (d / 2)) / 2 = 0 by omega]
  simp

/-- The finite reconstruction identity
`p = ∑_{j ≤ d/2} (∑ i, xᵢ²)^j * Hⱼ p`.

A purely formal telescoping identity: it holds for every `p` and every `d`, because the remainder
chain terminates after `d / 2 + 1` steps.  The analytic content — that for homogeneous `p` of
degree `d` the component `Hⱼ p` is harmonic and homogeneous of degree `d - 2j` — is
`scalarHarmonicFischerComponent_mem_scalarHarmonicSubmodule`. -/
theorem scalarHarmonicFischer_reconstruction
    {n d : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    p =
      ∑ j ∈ Finset.range (d / 2 + 1),
        scalarRadiusSq n ^ j * scalarHarmonicFischerComponent n d j p := by
  have h := scalarHarmonicFischer_partial_reconstruction (d := d) (d / 2 + 1) p
  rwa [scalarHarmonicFischerRemainderChain_terminal, mul_zero, add_zero] at h

/-- For a degree-`d` homogeneous input, the `j`th scalar Fischer component is
homogeneous of degree `d - 2j` and harmonic. -/
theorem scalarHarmonicFischerComponent_mem_scalarHarmonicSubmodule
    {n d : ℕ} (hn : 0 < n) {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) :
    ∀ j ∈ Finset.range (d / 2 + 1),
      scalarHarmonicFischerComponent n d j p ∈
        scalarHarmonicSubmodule n (d - 2 * j) := by
  intro j hj
  have hj' : 2 * j ≤ d := by have := Finset.mem_range.mp hj; omega
  have hrem := isHomogeneous_scalarHarmonicFischerRemainderChain hp hj'
  exact (mem_scalarHarmonicSubmodule _).mpr
    ⟨hrem.scalarHarmonicFischerProjection, scalarLaplacian_scalarHarmonicFischerProjection hn hrem⟩

/-- **Scalar harmonic Fischer decomposition, existence.**  Every homogeneous real
polynomial of degree `d` in `n > 0` variables is a finite sum
`∑_{j ≤ d/2} |x|^(2j) Hⱼ` with each `Hⱼ` homogeneous of degree `d - 2j` and
harmonic.  The real case of `ClassicalAnalysis.exists_harmonic_expansion`, which needs no
`0 < n`; the hypothesis is kept in the statement. -/
theorem exists_scalarHarmonicFischer_decomposition
    {n d : ℕ} (_hn : 0 < n) {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) :
    ∃ H : ℕ → MvPolynomial (Fin n) ℝ,
      (∀ j ∈ Finset.range (d / 2 + 1),
          (H j).IsHomogeneous (d - 2 * j) ∧ ScalarHarmonic (H j)) ∧
        p = ∑ j ∈ Finset.range (d / 2 + 1),
          scalarRadiusSq n ^ j * H j := by
  obtain ⟨H, hH, hsum⟩ := ClassicalAnalysis.exists_harmonic_expansion (𝕜 := ℝ)
    ((MvPolynomial.mem_homogeneousSubmodule d p).mpr hp)
  exact ⟨H, fun j hj => (mem_scalarHarmonicSubmodule _).mp (hH j hj), hsum⟩

/-- **Scalar harmonic Fischer decomposition, uniqueness.**  Two harmonic
expansions of the same degree agree term by term: the real case of
`ClassicalAnalysis.harmonic_expansion_unique`. -/
theorem scalarHarmonicFischer_expansion_unique
    {n d : ℕ} (hn : 0 < n) {H H' : ℕ → MvPolynomial (Fin n) ℝ}
    (hH : ∀ j ∈ Finset.range (d / 2 + 1),
      (H j).IsHomogeneous (d - 2 * j) ∧ ScalarHarmonic (H j))
    (hH' : ∀ j ∈ Finset.range (d / 2 + 1),
      (H' j).IsHomogeneous (d - 2 * j) ∧ ScalarHarmonic (H' j))
    (heq :
      (∑ j ∈ Finset.range (d / 2 + 1), scalarRadiusSq n ^ j * H j) =
        ∑ j ∈ Finset.range (d / 2 + 1), scalarRadiusSq n ^ j * H' j) :
    ∀ j ∈ Finset.range (d / 2 + 1), H j = H' j :=
  ClassicalAnalysis.harmonic_expansion_unique (𝕜 := ℝ) hn
    (fun j hj => (mem_scalarHarmonicSubmodule _).mpr (hH j hj))
    (fun j hj => (mem_scalarHarmonicSubmodule _).mpr (hH' j hj)) heq

/-- The canonical components are the unique harmonic Fischer coefficients. -/
theorem scalarHarmonicFischer_components_unique
    {n d : ℕ} (hn : 0 < n) {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d)
    {H : ℕ → MvPolynomial (Fin n) ℝ}
    (hH : ∀ j ∈ Finset.range (d / 2 + 1),
      (H j).IsHomogeneous (d - 2 * j) ∧ ScalarHarmonic (H j))
    (hexp : p = ∑ j ∈ Finset.range (d / 2 + 1),
      scalarRadiusSq n ^ j * H j) :
    ∀ j ∈ Finset.range (d / 2 + 1),
      H j = scalarHarmonicFischerComponent n d j p := by
  refine scalarHarmonicFischer_expansion_unique hn hH
    (fun j hj => (mem_scalarHarmonicSubmodule _).mp
      (scalarHarmonicFischerComponent_mem_scalarHarmonicSubmodule hn hp j hj)) ?_
  exact hexp.symm.trans (scalarHarmonicFischer_reconstruction p)

/-! ### The decomposition is trivial on harmonic input

The operator is a projection onto the harmonic part, so it must act as the
identity on something already harmonic.  Nothing above says so: every statement
in this section is satisfied by the assignment `H₀ = p`, `Hⱼ = 0` whenever `p`
is harmonic, which is precisely why that assignment needs to be pinned to the
canonical components rather than merely shown to be *a* solution. -/

/-- **The Fischer decomposition of a harmonic polynomial is trivial**: the
leading component is the polynomial itself and every lower component vanishes.

This is the normalization property of `scalarHarmonicFischerComponent` — it acts
as the identity on `ScalarHarmonic` polynomials.  It follows from uniqueness
applied to the assignment `H j = if j = 0 then p else 0`, which satisfies the
degree and harmonicity hypotheses trivially and reconstructs `p` because the
radius factor appears to the power `0`. -/
theorem scalarHarmonicFischerComponent_of_harmonic
    {n d : ℕ} (hn : 0 < n) {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) (hharm : ScalarHarmonic p) :
    ∀ j ∈ Finset.range (d / 2 + 1),
      scalarHarmonicFischerComponent n d j p = if j = 0 then p else 0 := by
  have hcomp :
      ∀ j ∈ Finset.range (d / 2 + 1),
        (fun k => if k = 0 then p else 0) j =
          scalarHarmonicFischerComponent n d j p := by
    refine scalarHarmonicFischer_components_unique hn hp ?_ ?_
    · intro j _
      rcases j with _ | j
      · simpa using ⟨hp, hharm⟩
      · refine ⟨?_, ?_⟩
        · simpa using MvPolynomial.isHomogeneous_zero _ _ _
        · show scalarLaplacian _ = 0
          simp
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj
        simp [hj]
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
  exact fun j hj => (hcomp j hj).symm

/-! ### The harmonic submodules are non-trivial

Everything above is consistent with `scalarHarmonicSubmodule n k = ⊥` for every
`k`, which would make the decomposition a statement about the zero module.  This
section rules that out, by two independent arguments.

The first is constructive and covers `k ≤ n`: the squarefree monomial
`x₀x₁⋯x_{k-1}` is harmonic, because a second derivative in any one variable kills
a monomial in which that variable occurs at most once.

The second covers **every** degree `k`, at the cost of needing `1 < n` and of
being non-constructive: it takes the degree-`k` Fischer component of `x₀^k` and
shows it cannot vanish, by evaluating along a complex null direction
`(1, i, 0, …, 0)` on which `∑ᵢ xᵢ²` vanishes but `x₀^k` does not.  This is the
usual reason `(x₀ + i x₁)^k` is harmonic, used here only to certify
non-vanishing.

**Which degrees are covered.**  Together the two results give
`scalarHarmonicSubmodule n k ≠ ⊥` whenever `k ≤ n` or `1 < n`.  The uncovered
cases are therefore `n = 1` with `k ≥ 2`, and `n = 0` with `k ≥ 1`.  Nothing is
missing in either: for `n = 1` the Laplacian is `d²/dx²`, so a homogeneous
harmonic polynomial of degree `k ≥ 2` in one variable really is `0`; and for
`n = 0` the only polynomials are the constants, so the homogeneous submodule of
any degree `k ≥ 1` is already `⊥` before harmonicity is imposed.  So `1 < n` in
`scalarHarmonicSubmodule_ne_bot` is necessary rather than decorative.
(The sharpness claim is formalized in `PolynomialFischer/HarmonicDimension.lean`, where the
dimension formula makes it a count: `scalarHarmonicSubmodule_one_eq_bot`,
`scalarHarmonicSubmodule_zero_eq_bot`.)

Note that this is still a *non-vanishing* statement, not a dimension theorem.
The dimension theorem `dim H_k = C(n+k−1, k) − C(n+k−3, k−2)` is
`finrank_scalarHarmonic_closedForm_of_two_le` in `PolynomialFischer/HarmonicDimension.lean`,
and the spherical harmonics it counts are in `ClassicalAnalysis/SphericalHarmonics/Harmonics.lean`; both
are downstream of this file. -/

/-- The exponent vector of the squarefree monomial `x₀x₁⋯x_{k-1}`: the indicator
of the first `k` coordinates. -/
def scalarSquarefreeExponent (n k : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if (i : ℕ) < k then 1 else 0

/-- Value of the squarefree exponent vector at a coordinate; true by `rfl`, since
`Finsupp.equivFunOnFinite.symm` only repackages the function. -/
private theorem scalarSquarefreeExponent_apply (n k : ℕ) (i : Fin n) :
    scalarSquarefreeExponent n k i = if (i : ℕ) < k then 1 else 0 :=
  rfl

private theorem scalarSquarefreeExponent_le_one (n k : ℕ) (i : Fin n) :
    scalarSquarefreeExponent n k i ≤ 1 := by
  rw [scalarSquarefreeExponent_apply]
  split <;> simp

private theorem scalarSquarefreeExponent_degree {n k : ℕ} (hk : k ≤ n) :
    (scalarSquarefreeExponent n k).degree = k := by
  rw [Finsupp.degree_eq_sum]
  simp only [scalarSquarefreeExponent_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then 1 else 0) n]
  have hfilter : {x ∈ Finset.range n | x < k} = Finset.range k := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp [hfilter]

/-- The squarefree monomial `x₀x₁⋯x_{k-1}` in `n` variables.  For `k ≤ n` this is
a nonzero harmonic polynomial, homogeneous of degree `k`. -/
def scalarSquarefreeMonomial (n k : ℕ) : MvPolynomial (Fin n) ℝ :=
  MvPolynomial.monomial (scalarSquarefreeExponent n k) 1

theorem scalarSquarefreeMonomial_ne_zero (n k : ℕ) :
    scalarSquarefreeMonomial n k ≠ 0 := by
  rw [scalarSquarefreeMonomial, Ne, MvPolynomial.monomial_eq_zero]
  exact one_ne_zero

/-- A monomial in which every variable occurs at most once is harmonic: the
second derivative in `xᵢ` either differentiates a variable that is absent, or
differentiates it twice. -/
theorem scalarHarmonic_scalarSquarefreeMonomial (n k : ℕ) :
    ScalarHarmonic (scalarSquarefreeMonomial n k) := by
  rw [ScalarHarmonic, scalarSquarefreeMonomial, scalarLaplacian_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [MvPolynomial.pderiv_monomial, MvPolynomial.pderiv_monomial,
    MvPolynomial.monomial_eq_zero]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (scalarSquarefreeExponent_le_one n k i) with h0 | h1
  · simp [h0]
  · simp [Finsupp.tsub_apply, h1]

theorem scalarSquarefreeMonomial_mem_scalarHarmonicSubmodule {n k : ℕ} (hk : k ≤ n) :
    scalarSquarefreeMonomial n k ∈ scalarHarmonicSubmodule n k :=
  (mem_scalarHarmonicSubmodule _).mpr
    ⟨MvPolynomial.isHomogeneous_monomial _ (scalarSquarefreeExponent_degree hk),
      scalarHarmonic_scalarSquarefreeMonomial n k⟩

/-- **The harmonic submodule is non-trivial in every degree at most `n`**, with an
explicit witness: the squarefree monomial `x₀x₁⋯x_{k-1}`.

This is the constructive half of the non-triviality statement; for `1 < n` the
restriction `k ≤ n` is removed by `scalarHarmonicSubmodule_ne_bot`. -/
theorem scalarHarmonicSubmodule_ne_bot_of_le {n k : ℕ} (hk : k ≤ n) :
    scalarHarmonicSubmodule n k ≠ ⊥ := fun hbot =>
  scalarSquarefreeMonomial_ne_zero n k
    (Submodule.mem_bot ℝ |>.mp
      (hbot ▸ scalarSquarefreeMonomial_mem_scalarHarmonicSubmodule hk))

/-- **The harmonic submodule is non-trivial in every degree, for `1 < n`.**  Hence
the scalar Fischer decomposition is not a statement about zero modules: each
summand `|x|^{2j} H_{d-2j}` has a nonzero space of harmonic coefficients
available to it.

The witness is the degree-`k` Fischer component of `x₀^k`.  If it vanished, then
`x₀^k` would be divisible by `∑ᵢ xᵢ²` in `MvPolynomial (Fin n) ℝ`; evaluating
both sides at the complex point `(1, i, 0, …, 0)`, where `∑ᵢ xᵢ²` vanishes and
`x₀^k` takes the value `1`, gives `1 = 0`.  Two variables are needed for such a
null direction to exist, which is exactly the hypothesis `1 < n`, and that
hypothesis cannot be dropped: see the section introduction. -/
theorem scalarHarmonicSubmodule_ne_bot {n k : ℕ} (hn : 1 < n) :
    scalarHarmonicSubmodule n k ≠ ⊥ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  -- A complex null direction for the quadratic form `∑ᵢ xᵢ²`.
  set v : Fin (m + 2) → ℂ := Fin.cons 1 (Fin.cons Complex.I fun _ => 0) with hv
  have hR : MvPolynomial.aeval v (scalarRadiusSq (m + 2)) = 0 := by
    simp only [scalarRadiusSq, ClassicalAnalysis.polyRadiusSq, map_sum, map_pow, MvPolynomial.aeval_X]
    simp [hv, Fin.sum_univ_succ, Complex.I_sq]
  set p : MvPolynomial (Fin (m + 2)) ℝ := MvPolynomial.X 0 ^ k with hp
  have hphom : p.IsHomogeneous k := MvPolynomial.isHomogeneous_X_pow _ _
  have hpval : MvPolynomial.aeval v p = 1 := by simp [hp, hv]
  set H := scalarHarmonicFischerComponent (m + 2) k 0 p with hH
  have hHmem : H ∈ scalarHarmonicSubmodule (m + 2) k := by
    have := scalarHarmonicFischerComponent_mem_scalarHarmonicSubmodule
      (n := m + 2) (d := k) (by omega) hphom 0 (by simp)
    simpa using this
  intro hbot
  have hHzero : H = 0 := by
    rw [hbot, Submodule.mem_bot] at hHmem
    exact hHmem
  -- The reconstruction of `p`, with the vanishing `j = 0` term peeled off.
  have hrec := scalarHarmonicFischer_reconstruction (n := m + 2) (d := k) p
  rw [Finset.sum_range_succ'] at hrec
  rw [pow_zero, one_mul, ← hH, hHzero, add_zero] at hrec
  -- Every surviving term carries a positive power of the null form.
  have hcontra : (1 : ℂ) = 0 :=
    calc (1 : ℂ) = MvPolynomial.aeval v p := hpval.symm
      _ = MvPolynomial.aeval v
            (∑ j ∈ Finset.range (k / 2), scalarRadiusSq (m + 2) ^ (j + 1) *
              scalarHarmonicFischerComponent (m + 2) k (j + 1) p) := by rw [← hrec]
      _ = 0 := by
            rw [map_sum]
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [map_mul, map_pow, hR, zero_pow (Nat.succ_ne_zero j), zero_mul]
  exact one_ne_zero hcontra

end ClassicalAnalysis
