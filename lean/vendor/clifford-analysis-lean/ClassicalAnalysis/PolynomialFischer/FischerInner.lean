/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.PolynomialFischer.FischerDirectSum

/-!
# The Fischer inner product on real polynomials

Every "Fischer" in this library so far names the *decomposition*, never the *form* it is named
after.  Classically the decomposition `P_d = H_d ⊕ |x|²P_{d-2}` is orthogonal for the **Fischer
inner product**

`⟨p, q⟩ = (p(∂) q)(0) = ∑_α α! · (coeff α p) · (coeff α q)`,

and that is the whole reason multiplication by `|x|²` and the Laplacian are the two halves of
one statement: they are adjoint to each other.

This file defines the form by its coefficient expansion — `PolynomialFischer/FischerOperator.lean` builds
the differential operator `p(∂)` afterwards and proves the two agree
(`coeff_zero_fischerOperator`) — and proves what the classical account needs:

* `fischerInner_self_nonneg` and `fischerInner_self_eq_zero_iff`: it is positive definite;
* `fischerInner_X_mul` and `fischerInner_scalarRadiusSq_mul`: `Xᵢ` is adjoint to `∂ᵢ`,
  hence multiplication by `|x|²` is adjoint to the Laplacian;
* `fischerInner_eq_zero_of_scalarHarmonic`: a harmonic polynomial is orthogonal to every
  multiple of `|x|²`, which is the orthogonality of the Fischer decomposition.

## Scope

**Scalar only.**  The Clifford-valued Fischer form is a different object: it is
`Cl_{0,n}`-valued, built from the reversion anti-automorphism, and its scalar part would have to
be extracted and shown positive definite before any of mathlib's inner-product API could apply.
None of that is done here, and no `InnerProductSpace` instance is installed anywhere: this file
supplies a bilinear form and the orthogonality statements that follow from adjointness, nothing
more.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ClassicalAnalysis

/-! ## The weight -/

/-- The Fischer weight of a multi-index, `α! = ∏ᵢ (αᵢ)!`. -/
def fischerWeight {n : ℕ} (α : Fin n →₀ ℕ) : ℝ :=
  α.prod fun _ k => (Nat.factorial k : ℝ)

/-- The weight is positive: every factorial is. -/
theorem fischerWeight_pos {n : ℕ} (α : Fin n →₀ ℕ) : 0 < fischerWeight α := by
  refine Finset.prod_pos fun i _ => ?_
  show (0 : ℝ) < (Nat.factorial (α i) : ℝ)
  exact_mod_cast Nat.factorial_pos (α i)

/-- The weight is nonzero. -/
theorem fischerWeight_ne_zero {n : ℕ} (α : Fin n →₀ ℕ) : fischerWeight α ≠ 0 :=
  (fischerWeight_pos α).ne'

/-- Expanding the weight as a product over any finset carrying the support. -/
theorem fischerWeight_eq_prod
    {n : ℕ} {β : Fin n →₀ ℕ} {s : Finset (Fin n)} (hβ : β.support ⊆ s) :
    fischerWeight β = ∏ j ∈ s, (Nat.factorial (β j) : ℝ) :=
  Finsupp.prod_of_support_subset β hβ _ (fun j _ => by simp)

/-- Raising one exponent by one multiplies the weight by that exponent's successor: the
combinatorial identity behind the adjointness of `Xᵢ` and `∂ᵢ`. -/
theorem fischerWeight_add_single {n : ℕ} (α : Fin n →₀ ℕ) (i : Fin n) :
    fischerWeight (α + Finsupp.single i 1) = ((α i : ℝ) + 1) * fischerWeight α := by
  classical
  have hsub₁ : (α + Finsupp.single i 1).support ⊆ insert i α.support := by
    intro j hj
    rcases Finset.mem_union.mp (Finsupp.support_add hj) with h | h
    · exact Finset.mem_insert_of_mem h
    · have hji : j = i := by simpa using Finsupp.support_single_subset h
      exact hji ▸ Finset.mem_insert_self i α.support
  have hsub₂ : α.support ⊆ insert i α.support := Finset.subset_insert _ _
  rw [fischerWeight_eq_prod hsub₁, fischerWeight_eq_prod hsub₂,
    ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self i α.support),
    ← Finset.mul_prod_erase (a := i) (f := fun j => (Nat.factorial (α j) : ℝ))
      _ (Finset.mem_insert_self i α.support), ← mul_assoc]
  congr 1
  · have hval : (α + Finsupp.single i 1 : Fin n →₀ ℕ) i = α i + 1 := by simp
    rw [hval, Nat.factorial_succ]
    push_cast
    ring
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [hji]

/-! ## The form -/

/-- The **Fischer inner product** `⟨p, q⟩ = ∑_α α! (coeff α p)(coeff α q)`, equal to the
classical `(p(∂)q)(0)`. -/
def fischerInner {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) : ℝ :=
  ∑ α ∈ p.support, fischerWeight α * p.coeff α * q.coeff α

/-- The form as a sum over any finset carrying the support of the left argument: terms outside
the support vanish. -/
theorem fischerInner_eq_sum
    {n : ℕ} {p : MvPolynomial (Fin n) ℝ} {s : Finset (Fin n →₀ ℕ)}
    (hp : p.support ⊆ s) (q : MvPolynomial (Fin n) ℝ) :
    fischerInner p q = ∑ α ∈ s, fischerWeight α * p.coeff α * q.coeff α := by
  refine Finset.sum_subset hp fun α _ hα => ?_
  rw [MvPolynomial.notMem_support_iff.mp hα]
  ring

/-- The weight is `ClassicalAnalysis.fischerFactorial`, cast to `ℝ`. -/
theorem fischerWeight_eq_fischerFactorial {n : ℕ} (α : Fin n →₀ ℕ) :
    fischerWeight α = (ClassicalAnalysis.fischerFactorial α : ℝ) := by
  simp [fischerWeight, ClassicalAnalysis.fischerFactorial, Finsupp.prod]

/-- **The real Fischer form is `ClassicalAnalysis.bilinFischer` over `ℝ`**, the real case of the
field-generic form of `ClassicalAnalysis/PotentialTheory/FischerForm.lean`; the lemmas below are read off it. -/
theorem fischerInner_eq_bilinFischer {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    fischerInner p q = ClassicalAnalysis.bilinFischer p q := by
  simp [fischerInner, ClassicalAnalysis.bilinFischer, ClassicalAnalysis.weightedFischer,
    fischerWeight_eq_fischerFactorial]

/-! ### Bilinearity, symmetry, definiteness -/

/-- The form is symmetric: both sides are the same sum over the union of the supports. -/
theorem fischerInner_comm {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    fischerInner p q = fischerInner q p := by
  rw [fischerInner_eq_bilinFischer, fischerInner_eq_bilinFischer,
    ClassicalAnalysis.bilinFischer_comm]

/-- Additivity in the left argument. -/
theorem fischerInner_add_left {n : ℕ} (p₁ p₂ q : MvPolynomial (Fin n) ℝ) :
    fischerInner (p₁ + p₂) q = fischerInner p₁ q + fischerInner p₂ q := by
  simp only [fischerInner_eq_bilinFischer, ClassicalAnalysis.bilinFischer_add_left]

/-- Additivity in the right argument. -/
theorem fischerInner_add_right {n : ℕ} (p q₁ q₂ : MvPolynomial (Fin n) ℝ) :
    fischerInner p (q₁ + q₂) = fischerInner p q₁ + fischerInner p q₂ := by
  simp only [fischerInner_eq_bilinFischer, ClassicalAnalysis.bilinFischer_add_right]

/-- The form vanishes when either argument does. -/
@[simp]
theorem fischerInner_zero_right {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    fischerInner p 0 = 0 := by
  rw [fischerInner_eq_bilinFischer, ClassicalAnalysis.bilinFischer_zero_right]

/-- The form vanishes when the left argument does; true by `rfl`, the support being empty. -/
@[simp]
theorem fischerInner_zero_left {n : ℕ} (q : MvPolynomial (Fin n) ℝ) :
    fischerInner 0 q = 0 := by
  rw [fischerInner_eq_bilinFischer, ClassicalAnalysis.bilinFischer_zero_left]

/-- The form is nonnegative on the diagonal: each term is a positive weight times a square. -/
theorem fischerInner_self_nonneg {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    0 ≤ fischerInner p p := by
  simpa [fischerInner_eq_bilinFischer, ← ClassicalAnalysis.hermFischer_eq_bilinFischer, ClassicalAnalysis.hermFischer_self_eq_ofReal] using
    ClassicalAnalysis.hermFischer_self_nonneg p

/-- **The form is positive definite.** -/
theorem fischerInner_self_eq_zero_iff {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    fischerInner p p = 0 ↔ p = 0 := by
  rw [fischerInner_eq_bilinFischer, ← ClassicalAnalysis.hermFischer_eq_bilinFischer,
    ClassicalAnalysis.hermFischer_self_eq_zero_iff]

/-! ### Adjointness -/

/-- **`Xᵢ` is adjoint to `∂ᵢ`.**  This is the identity the Fischer weights exist for: raising an
exponent on the left matches differentiating on the right, and `(α + eᵢ)! = (αᵢ+1)·α!` accounts
for the factor. -/
theorem fischerInner_mul_X
    {n : ℕ} (i : Fin n) (p q : MvPolynomial (Fin n) ℝ) :
    fischerInner (p * MvPolynomial.X i) q =
      fischerInner p (MvPolynomial.pderiv i q) := by
  rw [mul_comm, fischerInner_eq_bilinFischer, fischerInner_eq_bilinFischer]
  exact ClassicalAnalysis.weightedFischer_X_mul _ i p q

/-- Multiplication by `Xᵢ` on the other side, by commutativity. -/
theorem fischerInner_X_mul
    {n : ℕ} (i : Fin n) (p q : MvPolynomial (Fin n) ℝ) :
    fischerInner (MvPolynomial.X i * p) q =
      fischerInner p (MvPolynomial.pderiv i q) := by
  rw [fischerInner_eq_bilinFischer, fischerInner_eq_bilinFischer]
  exact ClassicalAnalysis.weightedFischer_X_mul _ i p q

/-! ### Scalar multiplication and finite sums -/

/-- Homogeneity in the left argument. -/
theorem fischerInner_smul_left
    {n : ℕ} (c : ℝ) (p q : MvPolynomial (Fin n) ℝ) :
    fischerInner (c • p) q = c * fischerInner p q := by
  simp only [fischerInner_eq_bilinFischer, ClassicalAnalysis.bilinFischer_smul_left]

/-- Homogeneity in the right argument. -/
theorem fischerInner_smul_right
    {n : ℕ} (c : ℝ) (p q : MvPolynomial (Fin n) ℝ) :
    fischerInner p (c • q) = c * fischerInner p q := by
  simp only [fischerInner_eq_bilinFischer, ClassicalAnalysis.bilinFischer_smul_right]

/-- The Fischer form as a bundled bilinear map.  Together with `fischerInner_self_eq_zero_iff`
and `fischerInner_self_nonneg` this exhibits a positive definite symmetric bilinear form; no
`InnerProductSpace` instance is installed, since the polynomial ring is not complete and none of
the results below need one. -/
def fischerInnerBilin (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ fischerInner fischerInner_add_left
    (fun c p q => by rw [smul_eq_mul]; exact fischerInner_smul_left c p q)
    fischerInner_add_right
    (fun c p q => by rw [smul_eq_mul]; exact fischerInner_smul_right c p q)

@[simp]
theorem fischerInnerBilin_apply {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    fischerInnerBilin n p q = fischerInner p q := rfl

/-- The form distributes over a finite sum in the left argument. -/
theorem fischerInner_sum_left
    {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) ℝ)
    (q : MvPolynomial (Fin n) ℝ) :
    fischerInner (∑ i ∈ s, f i) q = ∑ i ∈ s, fischerInner (f i) q := by
  simp only [fischerInner_eq_bilinFischer, ClassicalAnalysis.bilinFischer_sum_left]

/-- The form distributes over a finite sum in the right argument. -/
theorem fischerInner_sum_right
    {n : ℕ} {ι : Type*} (s : Finset ι) (p : MvPolynomial (Fin n) ℝ)
    (f : ι → MvPolynomial (Fin n) ℝ) :
    fischerInner p (∑ i ∈ s, f i) = ∑ i ∈ s, fischerInner p (f i) := by
  simp only [fischerInner_eq_bilinFischer, ClassicalAnalysis.bilinFischer_sum_right]

/-! ### Multiplication by `|x|²` is adjoint to the Laplacian -/

/-- **Multiplication by `|x|²` is adjoint to the Laplacian.**  Summing the adjointness of `Xᵢ`
and `∂ᵢ` over the `n` coordinates, applied twice in each coordinate. -/
theorem fischerInner_scalarRadiusSq_mul
    {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    fischerInner (scalarRadiusSq n * p) q = fischerInner p (scalarLaplacian q) := by
  rw [fischerInner_eq_bilinFischer, fischerInner_eq_bilinFischer,
    scalarRadiusSq_eq_polyRadiusSq, scalarLaplacian_eq_polyLaplacian]
  exact ClassicalAnalysis.bilinFischer_polyRadiusSq_mul p q

/-- **Harmonic polynomials are Fischer-orthogonal to the radial multiples.**  This is the
orthogonality the Fischer decomposition `P_d = H_d ⊕ |x|²P_{d-2}` is named for: the two summands
meet only in `0` because they are perpendicular, not merely because of a dimension count. -/
theorem fischerInner_eq_zero_of_scalarHarmonic
    {n : ℕ} {h : MvPolynomial (Fin n) ℝ} (hh : ScalarHarmonic h)
    (p : MvPolynomial (Fin n) ℝ) :
    fischerInner (scalarRadiusSq n * p) h = 0 := by
  rw [fischerInner_scalarRadiusSq_mul, show scalarLaplacian h = 0 from hh,
    fischerInner_zero_right]

/-- The same orthogonality with the arguments exchanged. -/
theorem fischerInner_scalarHarmonic_eq_zero
    {n : ℕ} {h : MvPolynomial (Fin n) ℝ} (hh : ScalarHarmonic h)
    (p : MvPolynomial (Fin n) ℝ) :
    fischerInner h (scalarRadiusSq n * p) = 0 := by
  rw [fischerInner_comm]
  exact fischerInner_eq_zero_of_scalarHarmonic hh p

/-- Every radial-harmonic piece past the harmonic one is Fischer-orthogonal to every harmonic
polynomial: the pieces `radialHarmonicPiece n d j` with `j ≥ 1` all lie inside `|x|² · P_{d-2}`.

This is orthogonality of the harmonic summand against the rest of the Fischer decomposition of
`ClassicalAnalysis.PolynomialFischer.FischerDirectSum`; pairwise orthogonality of two radial pieces with
distinct positive indices is *not* proved here. -/
theorem fischerInner_radialHarmonicPiece_eq_zero
    {n d : ℕ} {j : Fin (d / 2 + 1)} (hj : 0 < (j : ℕ))
    {f : MvPolynomial (Fin n) ℝ} (hf : f ∈ radialHarmonicPiece n d j)
    {h : MvPolynomial (Fin n) ℝ} (hh : ScalarHarmonic h) :
    fischerInner f h = 0 := by
  obtain ⟨H, -, rfl⟩ := mem_radialHarmonicPiece.mp hf
  obtain ⟨m, hm⟩ : ∃ m, (j : ℕ) = m + 1 := ⟨(j : ℕ) - 1, by omega⟩
  have hR : scalarRadiusSq n ^ (j : ℕ) * H
      = scalarRadiusSq n * (scalarRadiusSq n ^ m * H) := by
    rw [hm]; ring
  rw [hR]
  exact fischerInner_eq_zero_of_scalarHarmonic hh _

/-- The first `n` and the last `r` indices of `Fin (n + r)` are disjoint. -/
theorem castAdd_ne_natAdd {n r : ℕ} (a : Fin n) (u : Fin r) :
    Fin.castAdd r a ≠ Fin.natAdd n u := by
  simp only [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  omega

end ClassicalAnalysis
