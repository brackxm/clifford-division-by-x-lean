/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.LinearSubstitution
public import CliffordAnalysis.Euclidean.MonomialProduct
public import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup

/-!
# The `Spin` action in mathlib's sense

`Polynomial/LinearSubstitution.lean` proves that reflections and their products preserve
monogenicity, and reaches the `Spin` action of [DSS92, II.1.9.1, p. 201] through composites of
two reflections.  What it does not do is connect that to mathlib's `spinGroup`.  This file does.

For `s` with `s̄ s = 1` — which every element of `spinGroup` satisfies — and a matrix `A` whose
rows are the conjugates of the basis vectors,

`∑ᵢ Aⱼᵢ eᵢ = s eⱼ s̄`,

the action `L(s) f = s · (f ∘ A)` commutes with `D` and preserves monogenicity
(`polynomialDirac_spinSubst`, `polynomialMonogenic_spinSubst`).  Such an `A` **exists** for every
`s ∈ spinGroup` (`exists_spinMatrix`), because mathlib's
`spinGroup.conjAct_smul_ι_mem_range_ι` says conjugation keeps vectors vectors, and the
coordinates of the conjugate of `eⱼ` are the `j`-th row.

The statement is thus a `Spin (n)`-action in mathlib's sense, and not only for the products of
two reflections that `Polynomial/LinearSubstitution.lean` reaches.  Nothing here needs
Cartan–Dieudonné: the matrix comes from the conjugation, not from a factorization of `s` into
reflections.

The second half of the file makes it an action in the technical sense as well.  `ι` is injective
(`ι_euclidean_injective`, from the monomial basis), so the conjugation matrix is *determined*, not merely
chosen; `spinMatrix` names it, `spinMatrix_one` and `spinMatrix_mul` are its identity and
multiplicativity, and

`spinActionHom : spinGroup Q →* Module.End ℝ (CliffordPolynomial n)`

is the action as a monoid homomorphism, with `L(1) = id` and `L(s t) = L(s) ∘ L(t)`.  It is not
registered as a `MulAction` instance: `spinGroup Q` sits inside `Cl_{0,n}`, which already acts on
`CliffordPolynomial n` by left multiplication, and that is a *different* action; an instance
would make which one is meant depend on elaboration.

The last section proves the conjugation matrix **orthogonal** (`spinRow_orthonormal`,
`spinColumn_orthonormal`): conjugation by `s` preserves the anticommutators
`eⱼ eₖ + eₖ eⱼ = −2δⱼₖ`, and the anticommutator of two vectors is their polar form.  So `s̄ v s`
is the vector `A v` (`star_mul_ι_mul_of_spinRows`), and the action commutes with the position
operator as well (`polynomialPosition_spinActionLinear`) — with `[D, L(s)] = 0` the whole of
[DSS92, II.1.12.2, Proposition 1, p. 221] for every `s ∈ spinGroup`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-- The contraction the action needs, one row at a time: `∑ᵢ Aⱼᵢ eᵢ s = s eⱼ`, given `s̄ s = 1`
and rows `s eⱼ s̄`.  It is the whole Clifford-algebra content of `[D, L(s)] = 0`, on polynomials
and on smooth functions alike. -/
theorem sum_spinRow_smul_ι_mul {s : EuclideanCliffordAlgebra n}
    (hs : star s * s = 1) {A : Fin n → Fin n → ℝ}
    (hA : ∀ j, (∑ i, A j i •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      s * CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) * star s)
    (j : Fin n) :
    (∑ i, A j i • (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * s)) =
      s * CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) := by
  rw [show (∑ i, A j i • (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * s)) =
      (∑ i, A j i • CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) * s from by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (smul_mul_assoc _ _ _).symm,
    hA j, mul_assoc, mul_assoc, hs, mul_one]

/-- **The action of `s` commutes with the Dirac operator**, given `s̄ s = 1` and a matrix whose
rows are the conjugates `s eⱼ s̄`. -/
theorem polynomialDirac_spinSubst {s : EuclideanCliffordAlgebra n}
    (hs : star s * s = 1) {A : Fin n → Fin n → ℝ}
    (hA : ∀ j, (∑ i, A j i •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      s * CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) * star s)
    (f : CliffordPolynomial n) :
    polynomialDirac (s • cliffordLinearSubst A f) =
      s • cliffordLinearSubst A (polynomialDirac f) := by
  classical
  have hrow := sum_spinRow_smul_ι_mul hs hA
  rw [polynomialDirac_eq_sum, polynomialDirac_eq_sum]
  have hterm : ∀ i : Fin n,
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) • polynomialPartialDerivative i (s • cliffordLinearSubst A f) =
        ∑ j, A j i • ((CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * s) •
          cliffordLinearSubst A (polynomialPartialDerivative j f)) := by
    intro i
    rw [map_smul, polynomialPartialDerivative_cliffordLinearSubst, Finset.smul_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_comm s (A j i),
      smul_comm (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) (A j i), mul_smul]
  rw [Finset.sum_congr rfl fun i _ => hterm i]
  rw [show (∑ i, ∑ j, A j i • ((CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * s) •
        cliffordLinearSubst A (polynomialPartialDerivative j f))) =
      ∑ j, ∑ i, A j i • ((CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * s) •
        cliffordLinearSubst A (polynomialPartialDerivative j f)) from Finset.sum_comm,
    map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc ∑ i, A j i • ((CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * s) •
        cliffordLinearSubst A (polynomialPartialDerivative j f))
      = (∑ i, A j i • (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) * s)) •
          cliffordLinearSubst A (polynomialPartialDerivative j f) := by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun i _ => (smul_assoc _ _ _).symm
    _ = _ := by
        rw [hrow j, map_smul, mul_smul]

/-- **The action preserves monogenicity.** -/
theorem polynomialMonogenic_spinSubst {s : EuclideanCliffordAlgebra n}
    (hs : star s * s = 1) {A : Fin n → Fin n → ℝ}
    (hA : ∀ j, (∑ i, A j i •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      s * CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) * star s)
    {f : CliffordPolynomial n} (hf : PolynomialMonogenic f) :
    PolynomialMonogenic (s • cliffordLinearSubst A f) := by
  unfold PolynomialMonogenic at hf ⊢
  rw [polynomialDirac_spinSubst hs hA, hf, map_zero, smul_zero]

/-! ## Every element of `spinGroup` has such a matrix -/

/-- **The conjugation matrix exists**: for `s ∈ spinGroup`, the conjugates `s eⱼ s̄` are vectors,
and their coordinates are the rows of a matrix `A` as `polynomialDirac_spinSubst` wants.  This is
mathlib's `spinGroup.conjAct_smul_ι_mem_range_ι`, read in coordinates. -/
theorem exists_spinMatrix {s : EuclideanCliffordAlgebra n}
    (hs : s ∈ spinGroup (euclideanQuadraticForm n)) :
    ∃ A : Fin n → Fin n → ℝ, ∀ j, (∑ i, A j i •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      s * CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) * star s := by
  classical
  have hstar : star s * s = 1 := pinGroup.star_mul_self_of_mem hs.1
  have hstar' : s * star s = 1 := pinGroup.mul_star_self_of_mem hs.1
  let u : (CliffordAlgebra (euclideanQuadraticForm n))ˣ :=
    ⟨s, star s, hstar', hstar⟩
  have hu : (u : CliffordAlgebra (euclideanQuadraticForm n)) ∈
      spinGroup (euclideanQuadraticForm n) := hs
  have hmem : ∀ j : Fin n, ∃ v : Fin n → ℝ,
      CliffordAlgebra.ι (euclideanQuadraticForm n) v =
        s * CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) * star s := by
    intro j
    have h := spinGroup.conjAct_smul_ι_mem_range_ι hu (standardBasisVector j)
    rw [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct] at h
    obtain ⟨v, hv⟩ := h
    exact ⟨v, hv⟩
  refine ⟨fun j => Classical.choose (hmem j), fun j => ?_⟩
  rw [← ι_eq_sum_smul_generator]
  exact Classical.choose_spec (hmem j)

/-- **The `Spin` action preserves monogenicity**, for every `s ∈ spinGroup` and the matrix of its
conjugation: `L(s) f = s · (f ∘ A)` with `ι (A y) = s̄ ι(y) s`.  This is
[DSS92, II.1.9.1, p. 201] with `Spin` read as mathlib defines it. -/
theorem exists_polynomialMonogenic_spinAction {s : EuclideanCliffordAlgebra n}
    (hs : s ∈ spinGroup (euclideanQuadraticForm n)) :
    ∃ A : Fin n → Fin n → ℝ,
      (∀ j, (∑ i, A j i •
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) =
        s * CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) * star s) ∧
      ∀ f : CliffordPolynomial n, PolynomialMonogenic f →
        PolynomialMonogenic (s • cliffordLinearSubst A f) := by
  obtain ⟨A, hA⟩ := exists_spinMatrix hs
  exact ⟨A, hA, fun f hf =>
    polynomialMonogenic_spinSubst (pinGroup.star_mul_self_of_mem hs.1) hA hf⟩

/-! ## The reflection pairs of `Polynomial/LinearSubstitution.lean` are `Spin` elements -/

/-- A unit vector lies in `pinGroup`: it is a unit, it generates the Lipschitz group, and
`w̄ w = 1` because `w² = −1`. -/
theorem ι_mem_pinGroup {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) w ∈ pinGroup (euclideanQuadraticForm n) := by
  have hsq := ι_mul_ι_self_of_unit hw
  have hstar : star (CliffordAlgebra.ι (euclideanQuadraticForm n) w) =
      -CliffordAlgebra.ι (euclideanQuadraticForm n) w := by
    rw [CliffordAlgebra.star_def, CliffordAlgebra.involute_ι, map_neg, CliffordAlgebra.reverse_ι]
  have hone : star (CliffordAlgebra.ι (euclideanQuadraticForm n) w) *
      CliffordAlgebra.ι (euclideanQuadraticForm n) w = 1 := by
    rw [hstar, neg_mul, hsq, neg_neg]
  have hone' : CliffordAlgebra.ι (euclideanQuadraticForm n) w *
      star (CliffordAlgebra.ι (euclideanQuadraticForm n) w) = 1 := by
    rw [hstar, mul_neg, hsq, neg_neg]
  let u : (CliffordAlgebra (euclideanQuadraticForm n))ˣ :=
    ⟨CliffordAlgebra.ι (euclideanQuadraticForm n) w,
      -CliffordAlgebra.ι (euclideanQuadraticForm n) w, by rw [mul_neg, hsq, neg_neg],
      by rw [neg_mul, hsq, neg_neg]⟩
  refine ⟨⟨u, ?_, rfl⟩, hone, hone'⟩
  exact Subgroup.subset_closure ⟨w, rfl⟩

/-- **A product of two unit vectors is a `Spin` element**, and its conjugation matrix is the
product of the two reflection matrices — so the composite of two reflections of
`Polynomial/LinearSubstitution.lean` is the `Spin` action of this file. -/
theorem ι_mul_ι_mem_spinGroup {v w : Fin n → ℝ} (hv : ∑ k, v k ^ 2 = 1)
    (hw : ∑ k, w k ^ 2 = 1) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) v *
      CliffordAlgebra.ι (euclideanQuadraticForm n) w ∈ spinGroup (euclideanQuadraticForm n) :=
  ⟨Submonoid.mul_mem _ (ι_mem_pinGroup hv) (ι_mem_pinGroup hw),
    CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero _ _ _⟩

/-- The conjugation matrix of `s = v w` is `A_w A_v`, the matrix of the composite of the two
reflections. -/
theorem spinMatrix_ι_mul_ι {v w : Fin n → ℝ} (hv : ∑ k, v k ^ 2 = 1) (hw : ∑ k, w k ^ 2 = 1)
    (j : Fin n) :
    (∑ i, matrixMul (reflectionMatrix w) (reflectionMatrix v) j i •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      (CliffordAlgebra.ι (euclideanQuadraticForm n) v *
        CliffordAlgebra.ι (euclideanQuadraticForm n) w) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) *
        star (CliffordAlgebra.ι (euclideanQuadraticForm n) v *
          CliffordAlgebra.ι (euclideanQuadraticForm n) w) := by
  classical
  have hstarv : star (CliffordAlgebra.ι (euclideanQuadraticForm n) v) =
      -CliffordAlgebra.ι (euclideanQuadraticForm n) v := by
    rw [CliffordAlgebra.star_def, CliffordAlgebra.involute_ι, map_neg, CliffordAlgebra.reverse_ι]
  have hstarw : star (CliffordAlgebra.ι (euclideanQuadraticForm n) w) =
      -CliffordAlgebra.ι (euclideanQuadraticForm n) w := by
    rw [CliffordAlgebra.star_def, CliffordAlgebra.involute_ι, map_neg, CliffordAlgebra.reverse_ι]
  -- the right-hand side is `v (w eⱼ w) v`
  rw [star_mul, hstarv, hstarw, neg_mul_neg]
  -- expand the left-hand side by the two sandwiches
  rw [show (∑ i, matrixMul (reflectionMatrix w) (reflectionMatrix v) j i •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      ∑ k, reflectionMatrix w j k •
        ∑ i, reflectionMatrix v k i •
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) from by
    simp only [matrixMul, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm]
  simp only [← cliffordSandwich_standardBasisVector hv]
  rw [show (∑ k, reflectionMatrix w j k •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) v *
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector k) *
          CliffordAlgebra.ι (euclideanQuadraticForm n) v)) =
      CliffordAlgebra.ι (euclideanQuadraticForm n) v *
        (∑ k, reflectionMatrix w j k •
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector k)) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) v from by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by
      rw [mul_smul_comm, smul_mul_assoc]]
  rw [← cliffordSandwich_standardBasisVector hw]
  noncomm_ring

/-! ## The action as a monoid homomorphism -/

/-- Rows are determined by the vector they represent, since `ι` is injective. -/
theorem row_eq_of_sum_eq {A B : Fin n → Fin n → ℝ} {j : Fin n}
    (h : (∑ i, A j i • CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      ∑ i, B j i • CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) :
    A j = B j := by
  apply ι_euclidean_injective
  rw [ι_eq_sum_smul_generator, ι_eq_sum_smul_generator, h]

/-- The conjugation matrix of `s ∈ spinGroup`: its `j`-th row is the coordinate vector of
`s eⱼ s̄`.  Well defined up to nothing, `ι` being injective. -/
def spinMatrix (s : spinGroup (euclideanQuadraticForm n)) : Fin n → Fin n → ℝ :=
  Classical.choose (exists_spinMatrix s.2)

theorem spinMatrix_spec (s : spinGroup (euclideanQuadraticForm n)) (j : Fin n) :
    (∑ i, spinMatrix s j i •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      (s : EuclideanCliffordAlgebra n) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) * star s :=
  Classical.choose_spec (exists_spinMatrix s.2) j

theorem cliffordLinearSubst_idMatrix (f : CliffordPolynomial n) :
    cliffordLinearSubst (idMatrix n) f = f := by
  classical
  have hscalar : ∀ p : MvPolynomial (Fin n) ℝ, scalarLinearSubst (idMatrix n) p = p := by
    have h : scalarLinearSubst (idMatrix n) = AlgHom.id ℝ (MvPolynomial (Fin n) ℝ) := by
      apply MvPolynomial.algHom_ext
      intro j
      rw [scalarLinearSubst_X, AlgHom.id_apply, Finset.sum_eq_single j]
      · simp [idMatrix]
      · intro k _ hkj
        simp [idMatrix, Ne.symm hkj]
      · simp
    exact fun p => congrArg (fun T : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin n) ℝ => T p) h
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      change cliffordLinearSubst (idMatrix n) (CliffordPolynomial.tmul a p) = _
      rw [cliffordLinearSubst_tmul, hscalar]
  | add f g hf hg => rw [map_add (cliffordLinearSubst (idMatrix n)), hf, hg]

theorem spinMatrix_one : spinMatrix (1 : spinGroup (euclideanQuadraticForm n)) = idMatrix n := by
  classical
  funext j
  refine row_eq_of_sum_eq (B := idMatrix n) ?_
  rw [spinMatrix_spec]
  simp only [show ((1 : spinGroup (euclideanQuadraticForm n)) : EuclideanCliffordAlgebra n) = 1
    from rfl, star_one, one_mul, mul_one]
  rw [Finset.sum_eq_single j]
  · simp [idMatrix]
  · intro k _ hkj
    simp [idMatrix, Ne.symm hkj]
  · simp

theorem spinMatrix_mul (s t : spinGroup (euclideanQuadraticForm n)) :
    spinMatrix (s * t) = matrixMul (spinMatrix t) (spinMatrix s) := by
  classical
  funext j
  refine row_eq_of_sum_eq (B := matrixMul (spinMatrix t) (spinMatrix s)) ?_
  rw [spinMatrix_spec]
  have hexpand : (∑ i, matrixMul (spinMatrix t) (spinMatrix s) j i •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      ∑ k, spinMatrix t j k •
        ∑ i, spinMatrix s k i •
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) := by
    simp only [matrixMul, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  rw [hexpand]
  simp only [spinMatrix_spec]
  rw [show (∑ k, spinMatrix t j k • ((s : EuclideanCliffordAlgebra n) *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector k) * star s)) =
      (s : EuclideanCliffordAlgebra n) *
        (∑ k, spinMatrix t j k •
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector k)) * star s from by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_smul_comm, smul_mul_assoc]]
  rw [spinMatrix_spec,
    show ((s * t : spinGroup (euclideanQuadraticForm n)) : EuclideanCliffordAlgebra n) =
      (s : EuclideanCliffordAlgebra n) * t from rfl, star_mul]
  noncomm_ring

/-- The action of `s ∈ spinGroup` on Clifford polynomials, `L(s) f = s · (f ∘ A_s)`, as a
real-linear endomorphism. -/
def spinActionLinear (s : spinGroup (euclideanQuadraticForm n)) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n where
  toFun f := (s : EuclideanCliffordAlgebra n) • cliffordLinearSubst (spinMatrix s) f
  map_add' f g := by rw [map_add (cliffordLinearSubst (spinMatrix s)), smul_add]
  map_smul' r f := by
    rw [RingHom.id_apply, LinearMap.map_smul_of_tower (cliffordLinearSubst (spinMatrix s)) r f,
      smul_comm]

@[simp]
theorem spinActionLinear_apply (s : spinGroup (euclideanQuadraticForm n))
    (f : CliffordPolynomial n) :
    spinActionLinear s f =
      (s : EuclideanCliffordAlgebra n) • cliffordLinearSubst (spinMatrix s) f :=
  rfl

/-- **The `Spin` action as a monoid homomorphism** into the real-linear endomorphisms:
`L(1) = id`, `L(s t) = L(s) ∘ L(t)`. -/
def spinActionHom (n : ℕ) :
    spinGroup (euclideanQuadraticForm n) →* Module.End ℝ (CliffordPolynomial n) where
  toFun := spinActionLinear
  map_one' := by
    refine LinearMap.ext fun f => ?_
    rw [spinActionLinear_apply, spinMatrix_one, cliffordLinearSubst_idMatrix,
      show ((1 : spinGroup (euclideanQuadraticForm n)) : EuclideanCliffordAlgebra n) = 1 from rfl,
      one_smul]
    rfl
  map_mul' s t := by
    refine LinearMap.ext fun f => ?_
    have hval : spinActionLinear (s * t) f =
        ((s : EuclideanCliffordAlgebra n) * t) •
          cliffordLinearSubst (spinMatrix s) (cliffordLinearSubst (spinMatrix t) f) := by
      rw [spinActionLinear_apply, spinMatrix_mul, ← cliffordLinearSubst_comp]
      rfl
    have hcomp : spinActionLinear s (spinActionLinear t f) =
        ((s : EuclideanCliffordAlgebra n) * t) •
          cliffordLinearSubst (spinMatrix s) (cliffordLinearSubst (spinMatrix t) f) := by
      rw [spinActionLinear_apply, spinActionLinear_apply,
        LinearMap.map_smul_of_tower (cliffordLinearSubst (spinMatrix s)), mul_smul]
    rw [hval, ← hcomp]
    rfl

/-- **The action preserves monogenicity.** -/
theorem polynomialMonogenic_spinActionLinear (s : spinGroup (euclideanQuadraticForm n))
    {f : CliffordPolynomial n} (hf : PolynomialMonogenic f) :
    PolynomialMonogenic (spinActionLinear s f) :=
  polynomialMonogenic_spinSubst (pinGroup.star_mul_self_of_mem s.2.1) (spinMatrix_spec s) hf

/-! ## The conjugation matrix is orthogonal, and `[X, L(s)] = 0` -/

/-- **The rows of the conjugation matrix are orthonormal**: conjugation by `s` preserves the
anticommutators `eⱼ eₖ + eₖ eⱼ = −2δⱼₖ`, and the anticommutator of two vectors is their polar
form. -/
theorem spinRow_orthonormal {s : EuclideanCliffordAlgebra n}
    (hs : star s * s = 1) (hs' : s * star s = 1) {A : Fin n → Fin n → ℝ}
    (hA : ∀ j, (∑ i, A j i •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      s * CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) * star s)
    (j k : Fin n) :
    ∑ i, A j i * A k i = if j = k then 1 else 0 := by
  classical
  have hr : ∀ j, CliffordAlgebra.ι (euclideanQuadraticForm n) (A j) =
      s * CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) * star s :=
    fun j => by rw [ι_eq_sum_smul_generator]; exact hA j
  have hsand : ∀ a b : EuclideanCliffordAlgebra n,
      (s * a * star s) * (s * b * star s) = s * (a * b) * star s := fun a b => by
    calc (s * a * star s) * (s * b * star s) = s * a * (star s * s) * b * star s := by
          noncomm_ring
      _ = s * (a * b) * star s := by rw [hs]; noncomm_ring
  have h1 := CliffordAlgebra.ι_mul_ι_add_swap (Q := euclideanQuadraticForm n) (A j) (A k)
  have h2 := CliffordAlgebra.ι_mul_ι_add_swap (Q := euclideanQuadraticForm n)
    (standardBasisVector j) (standardBasisVector k)
  rw [hr, hr, hsand, hsand, ← add_mul, ← mul_add, h2, ← Algebra.commutes, mul_assoc, hs',
    mul_one] at h1
  have h3 := (algebraMap ℝ (EuclideanCliffordAlgebra n)).injective h1
  rw [polar_euclideanQuadraticForm_eq_sum, polar_euclideanQuadraticForm_eq_sum] at h3
  have h4 : ∑ i, standardBasisVector (n := n) j i * standardBasisVector k i =
      if j = k then 1 else 0 := by
    by_cases hjk : j = k
    · subst hjk
      rw [Finset.sum_eq_single j] <;> simp +contextual [standardBasisVector]
    · simp only [hjk, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ => by
        by_cases hij : i = j
        · subst hij; simp [standardBasisVector, Ne.symm hjk]
        · simp [standardBasisVector, Pi.single_apply, hij]
  rw [h4] at h3
  linarith

/-- **The columns are orthonormal too**: a square matrix with `A Aᵀ = 1` has `Aᵀ A = 1`. -/
theorem spinColumn_orthonormal {s : EuclideanCliffordAlgebra n}
    (hs : star s * s = 1) (hs' : s * star s = 1) {A : Fin n → Fin n → ℝ}
    (hA : ∀ j, (∑ i, A j i •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      s * CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) * star s)
    (k l : Fin n) :
    ∑ i, A i k * A i l = if k = l then 1 else 0 := by
  classical
  have hrow : Matrix.of A * (Matrix.of A).transpose = 1 := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    exact spinRow_orthonormal hs hs' hA j k
  have hTA : (Matrix.of A).transpose * Matrix.of A = 1 := mul_eq_one_comm.mp hrow
  have hcol := congrFun (congrFun hTA k) l
  simpa [Matrix.mul_apply, Matrix.one_apply] using hcol

/-- **Conjugation by `s̄` reads the columns**: `s̄ eₖ s = ∑ᵢ Aᵢₖ eᵢ`, the inverse of the row
identity, because the matrix is orthogonal. -/
theorem star_mul_generator_mul_of_spinRows {s : EuclideanCliffordAlgebra n}
    (hs : star s * s = 1) (hs' : s * star s = 1) {A : Fin n → Fin n → ℝ}
    (hA : ∀ j, (∑ i, A j i •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      s * CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) * star s)
    (k : Fin n) :
    star s * CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector k) * s =
      ∑ i, A i k • CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) := by
  classical
  set C := ∑ i, A i k • CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)
  have hC : s * C * star s =
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector k) := by
    calc s * C * star s
        = ∑ i, A i k • (s * CliffordAlgebra.ι (euclideanQuadraticForm n)
            (standardBasisVector i) * star s) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc]
      _ = ∑ i, A i k • ∑ l, A i l •
            CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector l) := by
          simp only [← hA]
      _ = ∑ l, (∑ i, A i k * A i l) •
            CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector l) := by
          simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
          exact Finset.sum_comm
      _ = _ := by
          simp only [spinColumn_orthonormal hs hs' hA, ite_smul, one_smul, zero_smul,
            Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← hC]
  calc star s * (s * C * star s) * s = (star s * s) * C * (star s * s) := by noncomm_ring
    _ = C := by rw [hs, one_mul, mul_one]

/-- The vector form: `s̄ v s = A v` for every vector `v`, with `(A v)ᵢ = ∑ₖ Aᵢₖ vₖ`. -/
theorem star_mul_ι_mul_of_spinRows {s : EuclideanCliffordAlgebra n}
    (hs : star s * s = 1) (hs' : s * star s = 1) {A : Fin n → Fin n → ℝ}
    (hA : ∀ j, (∑ i, A j i •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      s * CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) * star s)
    (v : Fin n → ℝ) :
    star s * CliffordAlgebra.ι (euclideanQuadraticForm n) v * s =
      CliffordAlgebra.ι (euclideanQuadraticForm n) (fun i => ∑ k, A i k * v k) := by
  rw [ι_eq_sum_smul_generator v, ι_eq_sum_smul_generator, Finset.mul_sum, Finset.sum_mul]
  simp only [mul_smul_comm, smul_mul_assoc, star_mul_generator_mul_of_spinRows hs hs' hA,
    Finset.smul_sum, smul_smul, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [mul_comm]

/-- **`[X, L(s)] = 0`**: the action commutes with the position operator, given `s̄ s = s s̄ = 1`
and rows `s eⱼ s̄` ([DSS92, II.1.12.2, Proposition 1 (i), p. 221]). -/
theorem polynomialPosition_spinSubst {s : EuclideanCliffordAlgebra n}
    (hs : star s * s = 1) (hs' : s * star s = 1) {A : Fin n → Fin n → ℝ}
    (hA : ∀ j, (∑ i, A j i •
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      s * CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) * star s)
    (f : CliffordPolynomial n) :
    polynomialPosition (s • cliffordLinearSubst A f) =
      s • cliffordLinearSubst A (polynomialPosition f) := by
  classical
  set g := cliffordLinearSubst A f
  rw [cliffordLinearSubst_polynomialPosition, polynomialPosition_eq_sum]
  simp only [euclideanCliffordGenerator, map_smul, ← mul_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcol : s * ∑ j, A j k •
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector j) =
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector k) * s := by
    rw [← star_mul_generator_mul_of_spinRows hs hs' hA k, ← mul_assoc, ← mul_assoc, hs',
      one_mul]
  rw [← hcol, Finset.mul_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mul_smul_comm, smul_assoc, smul_comm (s * _) (A j k)]

/-- **`[X, L(s)] = 0` for every `s ∈ spinGroup`**: with `polynomialDirac_spinSubst` this is the
whole of [DSS92, II.1.12.2, Proposition 1, p. 221] for mathlib's `Spin`. -/
theorem polynomialPosition_spinActionLinear (s : spinGroup (euclideanQuadraticForm n))
    (f : CliffordPolynomial n) :
    polynomialPosition (spinActionLinear s f) = spinActionLinear s (polynomialPosition f) :=
  polynomialPosition_spinSubst (pinGroup.star_mul_self_of_mem s.2.1)
    (pinGroup.mul_star_self_of_mem s.2.1) (spinMatrix_spec s) f

end CliffordAnalysis
