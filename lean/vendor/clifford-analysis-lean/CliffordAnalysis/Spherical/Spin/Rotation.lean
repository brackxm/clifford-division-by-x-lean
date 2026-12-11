/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.Completeness
public import CliffordAnalysis.Smooth.LinearSubstitution
public import ClassicalAnalysis.SphericalHarmonics.Rotation

/-!
# Rotation invariance of `σ`, and the orthogonal group on the spherical spaces

The orthogonal group `O(n)` — mathlib's `Matrix.orthogonalGroup (Fin n) ℝ` — acts on the unit
sphere `S^{n−1}`, preserves the surface measure `σ = sphereMeasure n` of `ClassicalAnalysis/Sphere/Polar.lean`,
and therefore acts unitarily on `L²(σ)`; on polynomials it acts by orthogonal changes of
variables, which commute with the Laplacian, so it preserves the spherical harmonics of each
degree.  The `Spin` action `L(s) f(x) = s f(s̄ x s)` of `Polynomial/SpinAction.lean` preserves
the spherical monogenics of each degree and is unitary for the sphere pairings of
`Spherical/SphereIntegral.lean`.

## Main results

The real statements — `orthogonalIsometry`, `orthogonalSphereHomeomorph`, the rotation invariance of
`σ` (`measurePreserving_orthogonalSphereHomeomorph`), `scalarLaplacian_scalarLinearSubst`,
`scalarOrthogonalActionHom` and the unitary action `sphereOrthogonalLp` on `L²(σ)` — are
`ClassicalAnalysis/SphericalHarmonics/Rotation.lean`, split from this file on 2026-12-02 (decision D26).
Here:

* `of_spinMatrix_mem_orthogonalGroup`, `orthogonalMatrix_spinOrthogonal` — the conjugation matrices
  of `Spin` are orthogonal;
* `sphereInner_comp_orthogonalSphereHomeomorph`, `sphereScalarInner_comp_orthogonalSphereHomeomorph`
  — the Clifford pairings `⟨f, g⟩_σ` and `∫ [f̄ g]₀ dσ` are invariant under simultaneous rotation;
* `polynomialLaplacian_cliffordLinearSubst`, `orthogonalActionHom`,
  `map_orthogonalAction_homogeneousHarmonicSubmodule`, `sphereRestrict_orthogonalAction` — the
  Clifford-valued counterparts of the real action on polynomials;
* `sphereSpinAction`, `sphereRestrict_spinActionLinear` — the `Spin` action on functions on the
  sphere, `L(s) F(ω) = s F(s̄ ω s)`, intertwined with the polynomial one by restriction; it
  preserves `M_k` and `x M_k` (`spinActionLinear_mem_homogeneousMonogenicSubmodule`,
  `spinActionLinear_mem_homogeneousMonogenicPositionSubmodule`) and the spherical monogenics
  (`sphereSpinAction_mem_sphericalMonogenicSubmodule`).
* `sphereInner_sphereSpinAction`, `sphereScalarInner_sphereSpinAction` — **`L(s)` is unitary for
  the sphere pairings**, `⟨L(s) f, L(s) g⟩_σ = ⟨f, g⟩_σ`, with no hypothesis on `f`, `g`.
* `sphereSpinLp` — `L(s)` on `L²(σ; Cl_{0,n})` (the coordinate model of
  `Spherical/Completeness.lean`), a continuous linear map preserving the spherical monogenics
  of each degree and their position images; unitary on `CliffordSphereL2` (`HilbertSumActions`).

## Conventions

The library's matrices are functions `Fin n → Fin n → ℝ` acting by `(A x)ⱼ = ∑ₖ Aⱼₖ xₖ`
(`scalarLinearSubst`, `linearSubstMap`); `orthogonalMatrix A` reads an element of mathlib's
`O(n)` in that convention, and `Matrix.of` goes back.  `A` acts on points by `ω ↦ A ω` and on
functions by `f ↦ f ∘ A⁻¹`, so that both are left actions.  The `Spin` action is the library's
`spinActionLinear`: `L(s) f(x) = s f(A_s x)` with `A_s x = s̄ x s` (`ι_linearSubstMap_spinMatrix`);
there is no right factor `s̄`.  `Cl_{0,n}`-valued `L²` is read, as in
`Spherical/Completeness.lean`, in the monomial coordinates with the sup norm, which is not the
norm of the pairing `∫ [f̄ g]₀ dσ`; so `sphereSpinLp` is stated continuous and invariant here;
on the Euclidean model it is unitary (`sphereSpinL2`, `Spherical/HilbertSumActions.lean`).

## References

[DSS92, II.1.11.1, pp. 208–209] defines, for `s ∈ Spin(m + 1)` and an `SO(m + 1)`-invariant
domain, the representations `H(s) f(x) = f(s̄ x s)` and `L(s) f(x) = s f(s̄ x s)` on
`L²(·; V)`, and shows them unitary by the computation
`(L(s) f, L(s) g) = ∫ (s f(s̄ x s))‾ s g(s̄ x s) dx = ∫ f(s̄ x s)‾ s̄ s g(s̄ x s) dx = (f, g)`;
the step from the first to the last line uses the invariance of the measure under
`x ↦ s̄ x s`, which is `measurePreserving_orthogonalSphereHomeomorph` here.  The second line of
that display is printed with the domain of integration `𝒞` where the domain `ℛ` of the
other lines is meant (p. 209).  The source works on `S^m ⊂ ℝ^{m+1}` (`n = m + 1` here).

## What is not here

The Casimir operators [DSS92, II.1.11] are `Spherical/Casimir.lean`, built from their generators;
the irreducibility of `O(n)` on `H_k` is `ClassicalAnalysis/SphericalHarmonics/Irreducibility.lean`, and that of `Spin(n)` on
`M_k` is not proved; `p ↦ p ∘ A⁻¹`
is not stated to preserve `M_k` (the `Spin` action does, through `s`), and the reflections, which
the library lets act by `w f(w x w)` on polynomials, are not transported to the sphere.  That `σ`
is the Hausdorff measure is not proved (`ClassicalAnalysis/Sphere/Polar.lean`); its rotation invariance comes
from `σ(E) = n · vol((0, 1) · E)` and the invariance of Lebesgue measure under linear isometries.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Pointwise Matrix
open MeasureTheory Set

open ClassicalAnalysis

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-! ## Orthogonal matrices in the library's convention -/

/-- **The conjugation matrix of `Spin` is orthogonal**: `spinMatrix s ∈ O(n)`, from
`spinRow_orthonormal`. -/
theorem of_spinMatrix_mem_orthogonalGroup (s : spinGroup (euclideanQuadraticForm n)) :
    Matrix.of (spinMatrix s) ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  of_mem_orthogonalGroup_iff.2 (spinRow_orthonormal (pinGroup.star_mul_self_of_mem s.2.1)
    (pinGroup.mul_star_self_of_mem s.2.1) (spinMatrix_spec s))

/-- The conjugation matrix of `s ∈ Spin`, as an element of `O(n)`. -/
def spinOrthogonal (s : spinGroup (euclideanQuadraticForm n)) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.of (spinMatrix s), of_spinMatrix_mem_orthogonalGroup s⟩

/-- The entries of `spinOrthogonal s` are those of `spinMatrix s`; true by `rfl`. -/
@[simp]
theorem orthogonalMatrix_spinOrthogonal (s : spinGroup (euclideanQuadraticForm n)) :
    orthogonalMatrix (spinOrthogonal s) = spinMatrix s :=
  rfl

/-! ## The orthogonal group acts isometrically on `ℝⁿ` and on the sphere -/

/-! ## Rotation invariance of the surface measure -/

/-- **The Clifford-valued sphere integral is rotation invariant**, with no hypothesis. -/
theorem sphereIntegral_comp_orthogonalSphereHomeomorph (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (F : unitSphere n → EuclideanCliffordAlgebra n) :
    sphereIntegral (fun ω => F (orthogonalSphereHomeomorph A ω)) = sphereIntegral F := by
  rw [sphereIntegral, sphereIntegral]
  exact congrArg _ (integral_comp_orthogonalSphereHomeomorph A (sphereCoordinates F))

/-- **The Clifford-valued pairing is invariant under simultaneous rotation**:
`⟨f ∘ A, g ∘ A⟩_σ = ⟨f, g⟩_σ`, with no hypothesis. -/
theorem sphereInner_comp_orthogonalSphereHomeomorph (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (f g : unitSphere n → EuclideanCliffordAlgebra n) :
    sphereInner (fun ω => f (orthogonalSphereHomeomorph A ω))
        (fun ω => g (orthogonalSphereHomeomorph A ω)) = sphereInner f g :=
  sphereIntegral_comp_orthogonalSphereHomeomorph A fun ω => cliffordConj (f ω) * g ω

/-- **The real pairing is invariant under simultaneous rotation**, with no hypothesis. -/
theorem sphereScalarInner_comp_orthogonalSphereHomeomorph (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (f g : unitSphere n → EuclideanCliffordAlgebra n) :
    sphereScalarInner (fun ω => f (orthogonalSphereHomeomorph A ω))
        (fun ω => g (orthogonalSphereHomeomorph A ω)) = sphereScalarInner f g :=
  integral_comp_orthogonalSphereHomeomorph A
    fun ω => cliffordScalarCoord n (cliffordConj (f ω) * g ω)

/-! ## Orthogonal changes of variables on polynomials -/

/-- **The Clifford Laplacian commutes with an orthogonal change of variables**:
`Δ (f ∘ A) = (Δ f) ∘ A` for `A ∈ O(n)`. -/
theorem polynomialLaplacian_cliffordLinearSubst {A : Fin n → Fin n → ℝ}
    (hA : Matrix.of A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (f : CliffordPolynomial n) :
    polynomialLaplacian (cliffordLinearSubst A f) =
      cliffordLinearSubst A (polynomialLaplacian f) := by
  have hrow := of_mem_orthogonalGroup_iff.1 hA
  rw [polynomialLaplacian_eq_sum, polynomialLaplacian_eq_sum, map_sum (cliffordLinearSubst A)]
  calc ∑ i, polynomialPartialDerivative i (polynomialPartialDerivative i
        (cliffordLinearSubst A f))
      = ∑ i, ∑ j, ∑ l, (A j i * A l i) • cliffordLinearSubst A
          (polynomialPartialDerivative l (polynomialPartialDerivative j f)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [polynomialPartialDerivative_cliffordLinearSubst, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [LinearMap.map_smul_of_tower, polynomialPartialDerivative_cliffordLinearSubst,
          Finset.smul_sum]
        exact Finset.sum_congr rfl fun l _ => smul_smul _ _ _
    _ = ∑ j, ∑ l, (∑ i, A j i * A l i) • cliffordLinearSubst A
          (polynomialPartialDerivative l (polynomialPartialDerivative j f)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_smul.symm
    _ = ∑ j, cliffordLinearSubst A
          (polynomialPartialDerivative j (polynomialPartialDerivative j f)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hrow, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]

/-- **An orthogonal change of variables preserves the Clifford-valued homogeneous harmonic
polynomials** of each degree. -/
theorem cliffordLinearSubst_mem_homogeneousHarmonicSubmodule {A : Fin n → Fin n → ℝ}
    (hA : Matrix.of A ∈ Matrix.orthogonalGroup (Fin n) ℝ) {k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousHarmonicSubmodule n k) :
    cliffordLinearSubst A f ∈ homogeneousHarmonicSubmodule n k := by
  rw [mem_homogeneousHarmonicSubmodule] at hf ⊢
  refine ⟨CliffordAnalysis.cliffordLinearSubst_mem_homogeneous A hf.1, ?_⟩
  rw [PolynomialHarmonic, polynomialLaplacian_cliffordLinearSubst hA, hf.2, map_zero]

/-! ## The action of `O(n)` on polynomials -/

/-- The action of `A ∈ O(n)` on Clifford polynomials, coefficientwise:
`(A · f)(x) = f(A⁻¹ x)`. -/
def orthogonalAction (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  (cliffordLinearSubst (orthogonalMatrix A⁻¹)).restrictScalars ℝ

/-- Unfolding the action; true by `rfl`. -/
theorem orthogonalAction_apply (A : Matrix.orthogonalGroup (Fin n) ℝ) (f : CliffordPolynomial n) :
    orthogonalAction A f = cliffordLinearSubst (orthogonalMatrix A⁻¹) f :=
  rfl

/-- **`O(n)` acts on Clifford polynomials**, as a monoid homomorphism into the real-linear
endomorphisms. -/
def orthogonalActionHom (n : ℕ) :
    Matrix.orthogonalGroup (Fin n) ℝ →* Module.End ℝ (CliffordPolynomial n) where
  toFun := orthogonalAction
  map_one' := LinearMap.ext fun f => by
    rw [orthogonalAction_apply, inv_one, orthogonalMatrix_one, cliffordLinearSubst_idMatrix]
    rfl
  map_mul' A B := LinearMap.ext fun f => by
    rw [mul_apply_eq_comp, orthogonalAction_apply, orthogonalAction_apply,
      orthogonalAction_apply, cliffordLinearSubst_comp, mul_inv_rev, orthogonalMatrix_mul]

/-- **`O(n)` acts on each space of Clifford-valued homogeneous harmonic polynomials.** -/
theorem orthogonalAction_mem_homogeneousHarmonicSubmodule (A : Matrix.orthogonalGroup (Fin n) ℝ)
    {k : ℕ} {f : CliffordPolynomial n} (hf : f ∈ homogeneousHarmonicSubmodule n k) :
    orthogonalAction A f ∈ homogeneousHarmonicSubmodule n k :=
  cliffordLinearSubst_mem_homogeneousHarmonicSubmodule (A⁻¹).2 hf

/-- The image of the Clifford-valued `H_k` under `A ∈ O(n)` is all of it. -/
theorem map_orthogonalAction_homogeneousHarmonicSubmodule (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (k : ℕ) :
    (homogeneousHarmonicSubmodule n k).map (orthogonalAction A) =
      homogeneousHarmonicSubmodule n k := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun f hf =>
    orthogonalAction_mem_homogeneousHarmonicSubmodule A hf) fun f hf => ?_
  refine ⟨orthogonalAction A⁻¹ f, orthogonalAction_mem_homogeneousHarmonicSubmodule A⁻¹ hf, ?_⟩
  have h := LinearMap.congr_fun ((orthogonalActionHom n).map_mul A A⁻¹) f
  rw [mul_inv_cancel, map_one] at h
  exact h.symm

/-! ## Restriction to the sphere intertwines the actions -/

/-- The Clifford-valued version: `(f ∘ A)|_S = f|_S ∘ A`. -/
theorem sphereRestrict_cliffordLinearSubst (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (f : CliffordPolynomial n) :
    sphereRestrict n (cliffordLinearSubst (orthogonalMatrix A) f) =
      fun ω => sphereRestrict n f (orthogonalSphereHomeomorph A ω) := by
  funext ω
  rw [sphereRestrict_apply, sphereRestrict_apply, cliffordPolynomialRealize_cliffordLinearSubst,
    euclideanSpaceEquiv_orthogonalSphereHomeomorph]

/-- `(A · f)|_S = f|_S ∘ A⁻¹`. -/
theorem sphereRestrict_orthogonalAction (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (f : CliffordPolynomial n) :
    sphereRestrict n (orthogonalAction A f) =
      fun ω => sphereRestrict n f (orthogonalSphereHomeomorph A⁻¹ ω) :=
  sphereRestrict_cliffordLinearSubst A⁻¹ f

/-- The Clifford-valued version: the restrictions of `Cl_{0,n}`-valued homogeneous harmonic
polynomials of degree `k` are carried to themselves by `F ↦ F ∘ A`. -/
theorem comp_orthogonalSphereHomeomorph_mem_map_homogeneousHarmonicSubmodule
    (A : Matrix.orthogonalGroup (Fin n) ℝ) {k : ℕ} {F : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : F ∈ (homogeneousHarmonicSubmodule n k).map (sphereRestrict n)) :
    (fun ω => F (orthogonalSphereHomeomorph A ω)) ∈
      (homogeneousHarmonicSubmodule n k).map (sphereRestrict n) := by
  obtain ⟨f, hf, rfl⟩ := hF
  exact ⟨_, cliffordLinearSubst_mem_homogeneousHarmonicSubmodule A.2 hf,
    sphereRestrict_cliffordLinearSubst A f⟩

/-! ## The unitary action on `L²(S^{n−1})` -/

/-! ## The `Spin` action on the sphere -/

/-- The `Spin` action on Clifford-valued functions on the sphere, `L(s) F (ω) = s F(s̄ ω s)`: the
sphere form of `spinActionLinear` (`sphereRestrict_spinActionLinear`), with the point
`s̄ ω s = A_s ω` (`ι_linearSubstMap_spinMatrix`). -/
def sphereSpinAction (s : spinGroup (euclideanQuadraticForm n))
    (F : unitSphere n → EuclideanCliffordAlgebra n) : unitSphere n → EuclideanCliffordAlgebra n :=
  fun ω => (s : EuclideanCliffordAlgebra n) * F (orthogonalSphereHomeomorph (spinOrthogonal s) ω)

/-- **Restriction intertwines the polynomial and the spherical `Spin` actions.** -/
theorem sphereRestrict_spinActionLinear (s : spinGroup (euclideanQuadraticForm n))
    (P : CliffordPolynomial n) :
    sphereRestrict n (spinActionLinear s P) = sphereSpinAction s (sphereRestrict n P) := by
  funext ω
  rw [sphereRestrict_apply, cliffordPolynomialRealize_spinActionLinear]
  simp only [smoothSpinAction, sphereSpinAction, sphereRestrict_apply,
    euclideanSpaceEquiv_orthogonalSphereHomeomorph, orthogonalMatrix_spinOrthogonal]

/-- **The `Spin` action preserves `M_k`**, the homogeneous monogenic polynomials of degree `k`:
it preserves homogeneity (a substitution, then a constant left factor) and monogenicity
(`polynomialMonogenic_spinActionLinear`). -/
theorem spinActionLinear_mem_homogeneousMonogenicSubmodule
    (s : spinGroup (euclideanQuadraticForm n)) {k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousMonogenicSubmodule n k) :
    spinActionLinear s f ∈ homogeneousMonogenicSubmodule n k := by
  rw [mem_homogeneousMonogenicSubmodule] at hf ⊢
  refine ⟨?_, polynomialMonogenic_spinActionLinear s hf.2⟩
  rw [spinActionLinear_apply]
  exact (homogeneousCliffordSubmodule n k).smul_mem _
    (CliffordAnalysis.cliffordLinearSubst_mem_homogeneous _ hf.1)

/-- The `Spin` action preserves the position images `x M_k`, since `[X, L(s)] = 0`
(`polynomialPosition_spinActionLinear`). -/
theorem spinActionLinear_mem_homogeneousMonogenicPositionSubmodule
    (s : spinGroup (euclideanQuadraticForm n)) {k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousMonogenicPositionSubmodule n k) :
    spinActionLinear s f ∈ homogeneousMonogenicPositionSubmodule n k := by
  obtain ⟨g, hg, rfl⟩ := hf
  exact ⟨spinActionLinear s g, spinActionLinear_mem_homogeneousMonogenicSubmodule s hg,
    polynomialPosition_spinActionLinear s g⟩

/-- **The `Spin` action preserves the spherical monogenics of each degree.** -/
theorem sphereSpinAction_mem_sphericalMonogenicSubmodule (s : spinGroup (euclideanQuadraticForm n))
    {k : ℕ} {F : unitSphere n → EuclideanCliffordAlgebra n}
    (hF : F ∈ sphericalMonogenicSubmodule n k) :
    sphereSpinAction s F ∈ sphericalMonogenicSubmodule n k := by
  obtain ⟨f, hf, rfl⟩ := hF
  exact ⟨_, spinActionLinear_mem_homogeneousMonogenicSubmodule s hf,
    sphereRestrict_spinActionLinear s f⟩

/-- The Clifford conjugation is mathlib's `star` on `Cl_{0,n}`. -/
theorem cliffordConj_eq_star (a : EuclideanCliffordAlgebra n) : cliffordConj a = star a := by
  rw [cliffordConj_apply, CliffordAlgebra.star_def]

/-- `(s a)‾ (s b) = ā b` for `s ∈ Spin`, since `s̄ s = 1`. -/
theorem cliffordConj_mul_mul_of_spin (s : spinGroup (euclideanQuadraticForm n))
    (a b : EuclideanCliffordAlgebra n) :
    cliffordConj ((s : EuclideanCliffordAlgebra n) * a) * ((s : EuclideanCliffordAlgebra n) * b) =
      cliffordConj a * b := by
  rw [cliffordConj_mul, cliffordConj_eq_star (s : EuclideanCliffordAlgebra n), mul_assoc,
    ← mul_assoc (star _), pinGroup.star_mul_self_of_mem s.2.1, one_mul]

/-- **The `Spin` action is unitary for the Clifford-valued pairing on the sphere**:
`⟨L(s) f, L(s) g⟩_σ = ⟨f, g⟩_σ` for all `f`, `g`, with no hypothesis
([DSS92, II.1.11.1, p. 209]).  The factor `s̄ s = 1` cancels, and `σ` is invariant under
`ω ↦ s̄ ω s`. -/
theorem sphereInner_sphereSpinAction (s : spinGroup (euclideanQuadraticForm n))
    (f g : unitSphere n → EuclideanCliffordAlgebra n) :
    sphereInner (sphereSpinAction s f) (sphereSpinAction s g) = sphereInner f g := by
  simp only [sphereInner, sphereSpinAction, cliffordConj_mul_mul_of_spin]
  exact sphereIntegral_comp_orthogonalSphereHomeomorph (spinOrthogonal s)
    fun ω => cliffordConj (f ω) * g ω

/-- **The `Spin` action is unitary for the real pairing on the sphere**:
`∫ [(L(s) f)‾ L(s) g]₀ dσ = ∫ [f̄ g]₀ dσ`, with no hypothesis. -/
theorem sphereScalarInner_sphereSpinAction (s : spinGroup (euclideanQuadraticForm n))
    (f g : unitSphere n → EuclideanCliffordAlgebra n) :
    sphereScalarInner (sphereSpinAction s f) (sphereSpinAction s g) = sphereScalarInner f g := by
  simp only [sphereScalarInner, sphereSpinAction, cliffordConj_mul_mul_of_spin]
  exact integral_comp_orthogonalSphereHomeomorph (spinOrthogonal s)
    fun ω => cliffordScalarCoord n (cliffordConj (f ω) * g ω)

/-! ## The `Spin` action on `L²(S^{n−1}; Cl_{0,n})` -/

/-- **The `Spin` action on `L²(σ; Cl_{0,n})`** (in the monomial coordinates of
`Spherical/Completeness.lean`), `f ↦ s f(s̄ ω s)`: a continuous linear map. -/
def sphereSpinLp (s : spinGroup (euclideanQuadraticForm n)) :
    Lp (EuclideanCliffordCoordinates n) 2 (sphereMeasure n) →L[ℝ]
      Lp (EuclideanCliffordCoordinates n) 2 (sphereMeasure n) :=
  (cliffordCoordinateMap (LinearMap.mulLeft ℝ (s : EuclideanCliffordAlgebra n))).compLpL 2
      (sphereMeasure n) ∘L
    (Lp.compMeasurePreservingₗᵢ ℝ (orthogonalSphereHomeomorph (spinOrthogonal s))
      (measurePreserving_orthogonalSphereHomeomorph (spinOrthogonal s))).toContinuousLinearMap

/-- On restrictions of polynomials, the `L²` `Spin` action is the polynomial one. -/
theorem sphereSpinLp_sphereRestrictCoordLp (s : spinGroup (euclideanQuadraticForm n))
    (P : CliffordPolynomial n) :
    sphereSpinLp s (sphereRestrictCoordLp n P) = sphereRestrictCoordLp n (spinActionLinear s P) := by
  apply Lp.ext
  have h₀ := Lp.coeFn_compMeasurePreserving (sphereRestrictCoordLp n P)
    (measurePreserving_orthogonalSphereHomeomorph (spinOrthogonal s))
  filter_upwards [ContinuousLinearMap.coeFn_compLpL (p := 2) (μ := sphereMeasure n)
      (cliffordCoordinateMap (LinearMap.mulLeft ℝ (s : EuclideanCliffordAlgebra n)))
      (Lp.compMeasurePreserving _ (measurePreserving_orthogonalSphereHomeomorph
        (spinOrthogonal s)) (sphereRestrictCoordLp n P)),
    h₀,
    (measurePreserving_orthogonalSphereHomeomorph
      (spinOrthogonal s)).quasiMeasurePreserving.ae_eq_comp (sphereRestrictCoordLp_ae_eq P),
    sphereRestrictCoordLp_ae_eq (n := n) (spinActionLinear s P)] with ω h₁ h₂ h₃ h₄
  rw [show sphereSpinLp s (sphereRestrictCoordLp n P) ω = _ from h₁, h₂, h₄,
    h₃, sphereRestrict_spinActionLinear]
  simp only [Function.comp_apply, sphereCoordinates_apply, cliffordCoordinateMap_apply,
    LinearMap.mulLeft_apply, sphereSpinAction]

/-- **The `Spin` action preserves the degree-`k` spherical monogenics in `L²(σ; Cl_{0,n})`.** -/
theorem sphereSpinLp_mem_sphericalMonogenicLp (s : spinGroup (euclideanQuadraticForm n)) {k : ℕ}
    {f : Lp (EuclideanCliffordCoordinates n) 2 (sphereMeasure n)}
    (hf : f ∈ sphericalMonogenicLp n k) : sphereSpinLp s f ∈ sphericalMonogenicLp n k := by
  obtain ⟨P, hP, rfl⟩ := hf
  exact ⟨_, spinActionLinear_mem_homogeneousMonogenicSubmodule s hP,
    (sphereSpinLp_sphereRestrictCoordLp s P).symm⟩

/-- The `Spin` action preserves the position images `ω M_k(ω)` in `L²(σ; Cl_{0,n})`. -/
theorem sphereSpinLp_mem_sphericalMonogenicPositionLp (s : spinGroup (euclideanQuadraticForm n))
    {k : ℕ} {f : Lp (EuclideanCliffordCoordinates n) 2 (sphereMeasure n)}
    (hf : f ∈ sphericalMonogenicPositionLp n k) :
    sphereSpinLp s f ∈ sphericalMonogenicPositionLp n k := by
  obtain ⟨P, hP, rfl⟩ := hf
  exact ⟨_, spinActionLinear_mem_homogeneousMonogenicPositionSubmodule s hP,
    (sphereSpinLp_sphereRestrictCoordLp s P).symm⟩

/-! ## A reflection exchanging two points of equal norm -/

end CliffordAnalysis
