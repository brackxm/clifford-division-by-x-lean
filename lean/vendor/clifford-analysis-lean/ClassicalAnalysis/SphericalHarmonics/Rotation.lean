/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module
public import ClassicalAnalysis.SphericalHarmonics.Completeness
public import ClassicalAnalysis.Sphere.LinearSubstitution

/-!
# Rotation invariance of `σ`, and the orthogonal group on the spherical harmonics

The orthogonal group `O(n)` — mathlib's `Matrix.orthogonalGroup (Fin n) ℝ` — acts on the unit
sphere `S^{n−1}`, preserves the surface measure `σ = sphereMeasure n` of `Sphere/Polar.lean`, and
therefore acts unitarily on `L²(σ)`; on polynomials it acts by orthogonal changes of variables,
which commute with the Laplacian, so it preserves the spherical harmonics of each degree.

## Main results

* `orthogonalIsometry`, `orthogonalSphereHomeomorph` — `A ∈ O(n)` as a linear isometry of
  `EuclideanSpace ℝ (Fin n)` and as a homeomorphism of `unitSphere n`, a left action
  (`orthogonalSphereHomeomorph_mul`, `_one`); in coordinates it is the substitution map
  `linearSubstMap` (`euclideanSpaceEquiv_orthogonalSphereHomeomorph`).  The reflection matrices
  are orthogonal (`of_reflectionMatrix_mem_orthogonalGroup`), and `O(n)` is transitive on each
  sphere (`exists_reflection_linearSubstMap_eq`).
* `measurePreserving_orthogonalSphereHomeomorph` — **`σ` is rotation invariant**: every
  `A ∈ O(n)` preserves it.  Hence `∫ f(A ω) dσ = ∫ f dσ` for every `f`
  (`integral_comp_orthogonalSphereHomeomorph`, no integrability hypothesis).
* `scalarLaplacian_scalarLinearSubst` — **the Laplacian commutes with orthogonal changes of
  variables**, `Δ (p ∘ A) = (Δ p) ∘ A`; substitution preserves homogeneity.
* `scalarOrthogonalActionHom` — `O(n)` acts on real polynomials by `p ↦ p ∘ A⁻¹`, as a monoid
  homomorphism into the linear endomorphisms, and maps the homogeneous harmonic polynomials `H_k`
  of each degree onto themselves (`map_scalarOrthogonalAction_scalarHarmonicSubmodule`);
  restriction to the sphere intertwines the actions (`scalarSphereRestrict_scalarOrthogonalAction`).
* `sphereOrthogonalLp` — **the unitary action on `L²(σ)`**, `f ↦ f ∘ A⁻¹`: a linear isometry, onto
  (`sphereOrthogonalLp_surjective`), preserving the inner product (`inner_sphereOrthogonalLp`), a
  left action, mapping the degree-`k` spherical harmonics `sphericalHarmonicLp n k` onto themselves
  (`map_sphereOrthogonalLp_sphericalHarmonicLp`).

The library's matrices are functions `Fin n → Fin n → ℝ` acting by `(A x)ⱼ = ∑ₖ Aⱼₖ xₖ`;
`orthogonalMatrix A` reads an element of mathlib's `O(n)` in that convention, and `Matrix.of` goes
back.  `A` acts on points by `ω ↦ A ω` and on functions by `f ↦ f ∘ A⁻¹`, so that both are left
actions.  The invariance of `σ` is the step of [DSS92, II.1.11.1, pp. 208–209] that makes the
representations there unitary.  Split out of `CliffordAnalysis/Spherical/Spin/Rotation.lean` on
2026-12-02 (decision D26); the Clifford-valued actions, the `Spin` action and its unitarity stay
there.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Pointwise Matrix
open MeasureTheory Set

namespace ClassicalAnalysis

variable {n : ℕ}

/-- `matrixMul` is mathlib's matrix product. -/
theorem of_matrixMul (A B : Fin n → Fin n → ℝ) :
    Matrix.of (matrixMul A B) = Matrix.of A * Matrix.of B := by
  ext j l
  simp [matrixMul, Matrix.mul_apply]

/-- `idMatrix` is mathlib's identity matrix. -/
theorem of_idMatrix : Matrix.of (idMatrix n) = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext j l
  simp [idMatrix, Matrix.one_apply]

/-- **Orthogonality is orthonormality of the rows**, `∑ᵢ Aⱼᵢ Aₖᵢ = δⱼₖ`: the form in which the
library proves it for the conjugation matrix of `Spin` (`spinRow_orthonormal`). -/
theorem of_mem_orthogonalGroup_iff {A : Fin n → Fin n → ℝ} :
    Matrix.of A ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔
      ∀ j k, ∑ i, A j i * A k i = if j = k then 1 else 0 := by
  rw [Matrix.mem_orthogonalGroup_iff]
  constructor
  · intro h j k
    have := congrFun (congrFun h j) k
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  · intro h
    ext j k
    simp [Matrix.mul_apply, Matrix.one_apply, h]

/-- The columns of an orthogonal matrix are orthonormal too, `∑ᵢ Aᵢⱼ Aᵢₖ = δⱼₖ`. -/
theorem sum_mul_of_of_mem_orthogonalGroup {A : Fin n → Fin n → ℝ}
    (hA : Matrix.of A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (j k : Fin n) :
    ∑ i, A i j * A i k = if j = k then 1 else 0 := by
  have hT : (Matrix.of A)ᵀ * Matrix.of A = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 hA
  have := congrFun (congrFun hT j) k
  simpa [Matrix.mul_apply, Matrix.one_apply] using this

/-- **The reflection matrices are orthogonal**: for a unit `w`, the matrix `reflectionMatrix w`
of `x ↦ x − 2⟨x, w⟩ w` (the sandwich `x ↦ w x w` of `Polynomial/LinearSubstitution.lean`) lies
in `O(n)`. -/
theorem of_reflectionMatrix_mem_orthogonalGroup {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1) :
    Matrix.of (reflectionMatrix w) ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  classical
  refine of_mem_orthogonalGroup_iff.2 fun j k => ?_
  simp only [reflectionMatrix, sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h4 : ∑ i, 2 * w j * w i * (2 * w k * w i) = 4 * w j * w k * ∑ i, w i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h4, hw]
  split_ifs with h
  · subst h; ring
  · ring

/-- The entries of `A ∈ O(n)`, as a matrix in the library's convention `Fin n → Fin n → ℝ`
(the argument of `scalarLinearSubst`, `cliffordLinearSubst` and `linearSubstMap`). -/
def orthogonalMatrix (A : Matrix.orthogonalGroup (Fin n) ℝ) : Fin n → Fin n → ℝ :=
  fun j k => (A : Matrix (Fin n) (Fin n) ℝ) j k

/-- `orthogonalMatrix` forgets nothing; true by `rfl`. -/
@[simp]
theorem of_orthogonalMatrix (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    Matrix.of (orthogonalMatrix A) = A :=
  rfl

/-- `orthogonalMatrix` turns the group law into `matrixMul`. -/
theorem orthogonalMatrix_mul (A B : Matrix.orthogonalGroup (Fin n) ℝ) :
    orthogonalMatrix (A * B) = matrixMul (orthogonalMatrix A) (orthogonalMatrix B) :=
  Matrix.of.injective (by rw [of_matrixMul]; rfl)

/-- `orthogonalMatrix 1 = idMatrix n`. -/
theorem orthogonalMatrix_one : orthogonalMatrix (1 : Matrix.orthogonalGroup (Fin n) ℝ) =
    idMatrix n :=
  Matrix.of.injective (by rw [of_idMatrix]; rfl)

/-- The reflection in `w^⊥`, for a unit `w`, as an element of `O(n)`. -/
def reflectionOrthogonal {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1) :
    Matrix.orthogonalGroup (Fin n) ℝ :=
  ⟨Matrix.of (reflectionMatrix w), of_reflectionMatrix_mem_orthogonalGroup hw⟩

/-- The entries of `reflectionOrthogonal hw` are those of `reflectionMatrix w`; true by `rfl`. -/
@[simp]
theorem orthogonalMatrix_reflectionOrthogonal {w : Fin n → ℝ} (hw : ∑ k, w k ^ 2 = 1) :
    orthogonalMatrix (reflectionOrthogonal hw) = reflectionMatrix w :=
  rfl

/-- An orthogonal matrix preserves `|x|² = ∑ᵢ xᵢ²`. -/
theorem euclideanNormSq_linearSubstMap (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (x : EuclideanPoint n) :
    euclideanNormSq (linearSubstMap (orthogonalMatrix A) x) = euclideanNormSq x := by
  have hcol := sum_mul_of_of_mem_orthogonalGroup (A := orthogonalMatrix A) A.2
  simp only [euclideanNormSq, linearSubstMap_apply, sq, Finset.sum_mul_sum]
  calc ∑ j, ∑ k, ∑ l, orthogonalMatrix A j k * x k * (orthogonalMatrix A j l * x l)
      = ∑ k, ∑ l, (∑ j, orthogonalMatrix A j k * orthogonalMatrix A j l) * (x k * x l) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ k, x k * x k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hcol, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]

/-- **An orthogonal matrix as a linear isometry of `ℝⁿ`**: `y ↦ A y` on mathlib's
`EuclideanSpace ℝ (Fin n)`, which in coordinates is the library's substitution map
`linearSubstMap`, `(A x)ⱼ = ∑ₖ Aⱼₖ xₖ` (`euclideanSpaceEquiv_orthogonalIsometry`). -/
def orthogonalIsometry (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toLinearEquiv := ((euclideanSpaceEquiv n).toLinearEquiv.trans
    (Matrix.UnitaryGroup.toLinearEquiv A)).trans (euclideanSpaceEquiv n).symm.toLinearEquiv
  norm_map' y := by
    have h : (Matrix.UnitaryGroup.toLinearEquiv A) (euclideanSpaceEquiv n y) =
        linearSubstMap (orthogonalMatrix A) (euclideanSpaceEquiv n y) := by
      funext j
      rw [linearSubstMap_apply]
      simp [Matrix.UnitaryGroup.toLinearEquiv, Matrix.UnitaryGroup.toLin', Matrix.mulVec,
        dotProduct, orthogonalMatrix]
    change ‖(euclideanSpaceEquiv n).symm
      ((Matrix.UnitaryGroup.toLinearEquiv A) (euclideanSpaceEquiv n y))‖ = ‖y‖
    rw [h, norm_euclideanSpaceEquiv_symm, euclideanNorm, euclideanNormSq_linearSubstMap,
      ← euclideanNorm, euclideanNorm_euclideanSpaceEquiv]

/-- In coordinates, `orthogonalIsometry A` is the library's substitution map `linearSubstMap A`. -/
theorem euclideanSpaceEquiv_orthogonalIsometry (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    euclideanSpaceEquiv n (orthogonalIsometry A y) =
      linearSubstMap (orthogonalMatrix A) (euclideanSpaceEquiv n y) := by
  change (euclideanSpaceEquiv n) ((euclideanSpaceEquiv n).symm
    ((Matrix.UnitaryGroup.toLinearEquiv A) (euclideanSpaceEquiv n y))) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  funext j
  rw [linearSubstMap_apply]
  simp [Matrix.UnitaryGroup.toLinearEquiv, Matrix.UnitaryGroup.toLin', Matrix.mulVec,
    dotProduct, orthogonalMatrix]

/-- `orthogonalIsometry` is multiplicative. -/
theorem orthogonalIsometry_mul (A B : Matrix.orthogonalGroup (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    orthogonalIsometry (A * B) y = orthogonalIsometry A (orthogonalIsometry B y) := by
  apply (euclideanSpaceEquiv n).injective
  rw [euclideanSpaceEquiv_orthogonalIsometry, euclideanSpaceEquiv_orthogonalIsometry,
    euclideanSpaceEquiv_orthogonalIsometry, orthogonalMatrix_mul, linearSubstMap_matrixMul]

/-- `orthogonalIsometry 1` is the identity. -/
theorem orthogonalIsometry_one (y : EuclideanSpace ℝ (Fin n)) :
    orthogonalIsometry 1 y = y := by
  apply (euclideanSpaceEquiv n).injective
  rw [euclideanSpaceEquiv_orthogonalIsometry, orthogonalMatrix_one, linearSubstMap_idMatrix]

/-- The antipodal map `ω ↦ −ω` of the sphere. -/
def sphereAntipode (n : ℕ) : unitSphere n ≃ₜ unitSphere n :=
  linearIsometrySphereHomeomorph (LinearIsometryEquiv.neg ℝ)

@[simp]
theorem coe_sphereAntipode (ω : unitSphere n) :
    (sphereAntipode n ω : EuclideanSpace ℝ (Fin n)) = -(ω : EuclideanSpace ℝ (Fin n)) :=
  rfl

/-- The action of `A ∈ O(n)` on the unit sphere `S^{n−1}`, `ω ↦ A ω`, as a homeomorphism. -/
def orthogonalSphereHomeomorph (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    unitSphere n ≃ₜ unitSphere n :=
  linearIsometrySphereHomeomorph (orthogonalIsometry A)

/-- The point `A ω`; true by `rfl`. -/
@[simp]
theorem coe_orthogonalSphereHomeomorph (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (ω : unitSphere n) :
    (orthogonalSphereHomeomorph A ω : EuclideanSpace ℝ (Fin n)) = orthogonalIsometry A ω :=
  rfl

/-- In coordinates, the rotated point is `linearSubstMap A` of the point. -/
theorem euclideanSpaceEquiv_orthogonalSphereHomeomorph (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (ω : unitSphere n) :
    euclideanSpaceEquiv n (orthogonalSphereHomeomorph A ω : EuclideanSpace ℝ (Fin n)) =
      linearSubstMap (orthogonalMatrix A) (euclideanSpaceEquiv n ω) :=
  euclideanSpaceEquiv_orthogonalIsometry A ω

/-- The action on the sphere is a left action: `(A B) ω = A (B ω)`. -/
theorem orthogonalSphereHomeomorph_mul (A B : Matrix.orthogonalGroup (Fin n) ℝ)
    (ω : unitSphere n) :
    orthogonalSphereHomeomorph (A * B) ω =
      orthogonalSphereHomeomorph A (orthogonalSphereHomeomorph B ω) :=
  Subtype.ext (orthogonalIsometry_mul A B ω.1)

/-- `1 ω = ω`. -/
theorem orthogonalSphereHomeomorph_one (ω : unitSphere n) :
    orthogonalSphereHomeomorph 1 ω = ω :=
  Subtype.ext (orthogonalIsometry_one ω.1)

/-- **The surface measure is rotation invariant**: every `A ∈ O(n)` preserves `σ`. -/
theorem measurePreserving_orthogonalSphereHomeomorph (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (orthogonalSphereHomeomorph A) (sphereMeasure n) (sphereMeasure n) :=
  measurePreserving_linearIsometrySphereHomeomorph (orthogonalIsometry A)

/-- The rotation `ω ↦ A ω` is a measurable embedding of the sphere. -/
theorem measurableEmbedding_orthogonalSphereHomeomorph (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    MeasurableEmbedding (orthogonalSphereHomeomorph A) :=
  (orthogonalSphereHomeomorph A).measurableEmbedding

/-- **Rotation invariance of the sphere integral**: `∫_{S^{n−1}} f(A ω) dσ = ∫_{S^{n−1}} f dσ`,
for every `A ∈ O(n)` and every `f` with values in a real normed space; no integrability is
needed. -/
theorem integral_comp_orthogonalSphereHomeomorph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (A : Matrix.orthogonalGroup (Fin n) ℝ) (f : unitSphere n → E) :
    ∫ ω, f (orthogonalSphereHomeomorph A ω) ∂sphereMeasure n = ∫ ω, f ω ∂sphereMeasure n :=
  (measurePreserving_orthogonalSphereHomeomorph A).integral_comp
    (measurableEmbedding_orthogonalSphereHomeomorph A) f

/-- Integrability on the sphere is rotation invariant. -/
theorem integrable_comp_orthogonalSphereHomeomorph_iff {E : Type*} [NormedAddCommGroup E]
    (A : Matrix.orthogonalGroup (Fin n) ℝ) {f : unitSphere n → E} :
    Integrable (fun ω => f (orthogonalSphereHomeomorph A ω)) (sphereMeasure n) ↔
      Integrable f (sphereMeasure n) :=
  (measurePreserving_orthogonalSphereHomeomorph A).integrable_comp_emb
    (measurableEmbedding_orthogonalSphereHomeomorph A)

/-- A substitution evaluates as the substituted point: `(p ∘ A)(y) = p(A y)`. -/
theorem eval_scalarLinearSubst (A : Fin n → Fin n → ℝ) (p : MvPolynomial (Fin n) ℝ)
    (y : EuclideanPoint n) :
    MvPolynomial.eval y (scalarLinearSubst A p) = MvPolynomial.eval (linearSubstMap A y) p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp, linearSubstMap_apply]

/-- `p ∘ 1 = p`. -/
theorem scalarLinearSubst_idMatrix (p : MvPolynomial (Fin n) ℝ) :
    scalarLinearSubst (idMatrix n) p = p := by
  have h : scalarLinearSubst (idMatrix n) = AlgHom.id ℝ (MvPolynomial (Fin n) ℝ) := by
    apply MvPolynomial.algHom_ext
    intro j
    rw [scalarLinearSubst_X, AlgHom.id_apply, Finset.sum_eq_single j]
    · simp [idMatrix]
    · intro k _ hkj
      simp [idMatrix, Ne.symm hkj]
    · simp
  rw [h, AlgHom.id_apply]

/-- **The Laplacian commutes with an orthogonal change of variables**: for `A ∈ O(n)`,
`Δ (p ∘ A) = (Δ p) ∘ A`.  The chain rule gives `∑ᵢ ∑ⱼ ∑ₗ Aⱼᵢ Aₗᵢ (∂ₗ ∂ⱼ p) ∘ A`, and the rows of
`A` are orthonormal. -/
theorem scalarLaplacian_scalarLinearSubst {A : Fin n → Fin n → ℝ}
    (hA : Matrix.of A ∈ Matrix.orthogonalGroup (Fin n) ℝ) (p : MvPolynomial (Fin n) ℝ) :
    scalarLaplacian (scalarLinearSubst A p) = scalarLinearSubst A (scalarLaplacian p) := by
  have hrow := of_mem_orthogonalGroup_iff.1 hA
  rw [scalarLaplacian_apply, scalarLaplacian_apply, map_sum (scalarLinearSubst A)]
  calc ∑ i, MvPolynomial.pderiv i (MvPolynomial.pderiv i (scalarLinearSubst A p))
      = ∑ i, ∑ j, ∑ l, MvPolynomial.C (A j i * A l i) *
          scalarLinearSubst A (MvPolynomial.pderiv l (MvPolynomial.pderiv j p)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pderiv_scalarLinearSubst, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [MvPolynomial.pderiv_C_mul, pderiv_scalarLinearSubst, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_mul MvPolynomial.C]
        ring
    _ = ∑ j, ∑ l, MvPolynomial.C (∑ i, A j i * A l i) *
          scalarLinearSubst A (MvPolynomial.pderiv l (MvPolynomial.pderiv j p)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [map_sum, Finset.sum_mul]
    _ = ∑ j, scalarLinearSubst A (MvPolynomial.pderiv j (MvPolynomial.pderiv j p)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [hrow, apply_ite MvPolynomial.C, map_one, map_zero, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- **An orthogonal change of variables preserves the homogeneous harmonic polynomials** of
each degree. -/
theorem scalarLinearSubst_mem_scalarHarmonicSubmodule {A : Fin n → Fin n → ℝ}
    (hA : Matrix.of A ∈ Matrix.orthogonalGroup (Fin n) ℝ) {k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule n k) :
    scalarLinearSubst A p ∈ scalarHarmonicSubmodule n k := by
  rw [mem_scalarHarmonicSubmodule] at hp ⊢
  refine ⟨isHomogeneous_scalarLinearSubst A hp.1, ?_⟩
  rw [ScalarHarmonic, scalarLaplacian_scalarLinearSubst hA, hp.2, map_zero]

/-- The action of `A ∈ O(n)` on real polynomials, `(A · p)(x) = p(A⁻¹ x)`. -/
def scalarOrthogonalAction (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  (scalarLinearSubst (orthogonalMatrix A⁻¹)).toLinearMap

/-- Unfolding the action; true by `rfl`. -/
theorem scalarOrthogonalAction_apply (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    scalarOrthogonalAction A p = scalarLinearSubst (orthogonalMatrix A⁻¹) p :=
  rfl

/-- **`O(n)` acts on real polynomials**, as a monoid homomorphism into the linear
endomorphisms: `1 · p = p` and `(A B) · p = A · (B · p)`. -/
def scalarOrthogonalActionHom (n : ℕ) :
    Matrix.orthogonalGroup (Fin n) ℝ →* Module.End ℝ (MvPolynomial (Fin n) ℝ) where
  toFun := scalarOrthogonalAction
  map_one' := LinearMap.ext fun p => by
    rw [scalarOrthogonalAction_apply, inv_one, orthogonalMatrix_one, scalarLinearSubst_idMatrix]
    rfl
  map_mul' A B := LinearMap.ext fun p => by
    rw [mul_apply_eq_comp, scalarOrthogonalAction_apply, scalarOrthogonalAction_apply,
      scalarOrthogonalAction_apply, scalarLinearSubst_comp, mul_inv_rev, orthogonalMatrix_mul]

/-- **`O(n)` acts on each space of homogeneous harmonic polynomials.** -/
theorem scalarOrthogonalAction_mem_scalarHarmonicSubmodule
    (A : Matrix.orthogonalGroup (Fin n) ℝ) {k : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p ∈ scalarHarmonicSubmodule n k) :
    scalarOrthogonalAction A p ∈ scalarHarmonicSubmodule n k :=
  scalarLinearSubst_mem_scalarHarmonicSubmodule (A⁻¹).2 hp

/-- The image of `H_k` under `A ∈ O(n)` is all of `H_k`. -/
theorem map_scalarOrthogonalAction_scalarHarmonicSubmodule
    (A : Matrix.orthogonalGroup (Fin n) ℝ) (k : ℕ) :
    (scalarHarmonicSubmodule n k).map (scalarOrthogonalAction A) = scalarHarmonicSubmodule n k := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun p hp =>
    scalarOrthogonalAction_mem_scalarHarmonicSubmodule A hp) fun p hp => ?_
  refine ⟨scalarOrthogonalAction A⁻¹ p,
    scalarOrthogonalAction_mem_scalarHarmonicSubmodule A⁻¹ hp, ?_⟩
  have h := LinearMap.congr_fun ((scalarOrthogonalActionHom n).map_mul A A⁻¹) p
  rw [mul_inv_cancel, map_one] at h
  exact h.symm

/-- **Restriction commutes with the change of variables**: `(p ∘ A)|_S = p|_S ∘ A`. -/
theorem scalarSphereRestrict_scalarLinearSubst (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    scalarSphereRestrict n (scalarLinearSubst (orthogonalMatrix A) p) =
      fun ω => scalarSphereRestrict n p (orthogonalSphereHomeomorph A ω) := by
  funext ω
  rw [scalarSphereRestrict_apply, scalarSphereRestrict_apply, eval_scalarLinearSubst,
    euclideanSpaceEquiv_orthogonalSphereHomeomorph]

/-- `(A · p)|_S = p|_S ∘ A⁻¹`. -/
theorem scalarSphereRestrict_scalarOrthogonalAction (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    scalarSphereRestrict n (scalarOrthogonalAction A p) =
      fun ω => scalarSphereRestrict n p (orthogonalSphereHomeomorph A⁻¹ ω) :=
  scalarSphereRestrict_scalarLinearSubst A⁻¹ p

/-- **`O(n)` acts on the spherical harmonics of each degree**: if `F ∈ H_k(S^{n−1})`, then
`F ∘ A ∈ H_k(S^{n−1})`. -/
theorem comp_orthogonalSphereHomeomorph_mem_sphericalHarmonicSubmodule
    (A : Matrix.orthogonalGroup (Fin n) ℝ) {k : ℕ} {F : unitSphere n → ℝ}
    (hF : F ∈ sphericalHarmonicSubmodule n k) :
    (fun ω => F (orthogonalSphereHomeomorph A ω)) ∈ sphericalHarmonicSubmodule n k := by
  obtain ⟨p, hp, rfl⟩ := hF
  exact ⟨_, scalarLinearSubst_mem_scalarHarmonicSubmodule A.2 hp,
    scalarSphereRestrict_scalarLinearSubst A p⟩

/-- **The action of `A ∈ O(n)` on `L²(σ)`**, `f ↦ f ∘ A⁻¹`: a linear isometry, because `σ` is
rotation invariant (mathlib's `Lp.compMeasurePreservingₗᵢ`). -/
def sphereOrthogonalLp (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    Lp ℝ 2 (sphereMeasure n) →ₗᵢ[ℝ] Lp ℝ 2 (sphereMeasure n) :=
  Lp.compMeasurePreservingₗᵢ ℝ (orthogonalSphereHomeomorph A⁻¹)
    (measurePreserving_orthogonalSphereHomeomorph A⁻¹)

/-- The class `A · f` is represented by `f ∘ A⁻¹`. -/
theorem sphereOrthogonalLp_ae_eq (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (f : Lp ℝ 2 (sphereMeasure n)) :
    sphereOrthogonalLp A f =ᵐ[sphereMeasure n] fun ω => f (orthogonalSphereHomeomorph A⁻¹ ω) :=
  Lp.coeFn_compMeasurePreserving f _

/-- `1 · f = f` on `L²(σ)`. -/
theorem sphereOrthogonalLp_one (f : Lp ℝ 2 (sphereMeasure n)) : sphereOrthogonalLp 1 f = f := by
  apply Lp.ext
  filter_upwards [sphereOrthogonalLp_ae_eq 1 f] with ω h
  rw [h, inv_one, orthogonalSphereHomeomorph_one]

/-- `(A B) · f = A · (B · f)` on `L²(σ)`. -/
theorem sphereOrthogonalLp_mul (A B : Matrix.orthogonalGroup (Fin n) ℝ)
    (f : Lp ℝ 2 (sphereMeasure n)) :
    sphereOrthogonalLp (A * B) f = sphereOrthogonalLp A (sphereOrthogonalLp B f) := by
  apply Lp.ext
  filter_upwards [sphereOrthogonalLp_ae_eq (A * B) f,
    sphereOrthogonalLp_ae_eq A (sphereOrthogonalLp B f),
    (measurePreserving_orthogonalSphereHomeomorph A⁻¹).quasiMeasurePreserving.ae_eq_comp
      (sphereOrthogonalLp_ae_eq B f)] with ω h₁ h₂ h₃
  simp only [Function.comp_apply] at h₃
  rw [h₁, h₂, h₃, mul_inv_rev,
    orthogonalSphereHomeomorph_mul]

/-- The action on `L²(σ)` is onto, hence **unitary**. -/
theorem sphereOrthogonalLp_surjective (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    Function.Surjective (sphereOrthogonalLp A) := fun f =>
  ⟨sphereOrthogonalLp A⁻¹ f, by rw [← sphereOrthogonalLp_mul, mul_inv_cancel,
    sphereOrthogonalLp_one]⟩

/-- **The action preserves the inner product of `L²(σ)`**:
`⟨A · f, A · g⟩ = ⟨f, g⟩`. -/
theorem inner_sphereOrthogonalLp (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (f g : Lp ℝ 2 (sphereMeasure n)) :
    inner ℝ (sphereOrthogonalLp A f) (sphereOrthogonalLp A g) = inner ℝ f g :=
  (sphereOrthogonalLp A).inner_map_map f g

/-- On restrictions of polynomials, the `L²` action is the polynomial one:
`A · (p|_S) = (A · p)|_S`. -/
theorem sphereOrthogonalLp_sphereRestrictLp (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (p : MvPolynomial (Fin n) ℝ) :
    sphereOrthogonalLp A (sphereRestrictLp n p) = sphereRestrictLp n (scalarOrthogonalAction A p) := by
  apply Lp.ext
  filter_upwards [sphereOrthogonalLp_ae_eq A (sphereRestrictLp n p),
    (measurePreserving_orthogonalSphereHomeomorph A⁻¹).quasiMeasurePreserving.ae_eq_comp
      (sphereRestrictLp_ae_eq p),
    sphereRestrictLp_ae_eq (n := n) (scalarOrthogonalAction A p)] with ω h₁ h₂ h₃
  simp only [Function.comp_apply] at h₂
  rw [h₁, h₃, h₂,
    scalarSphereRestrict_scalarOrthogonalAction]

/-- **`O(n)` preserves the degree-`k` spherical harmonics in `L²(σ)`.** -/
theorem sphereOrthogonalLp_mem_sphericalHarmonicLp (A : Matrix.orthogonalGroup (Fin n) ℝ)
    {k : ℕ} {f : Lp ℝ 2 (sphereMeasure n)} (hf : f ∈ sphericalHarmonicLp n k) :
    sphereOrthogonalLp A f ∈ sphericalHarmonicLp n k := by
  obtain ⟨p, hp, rfl⟩ := hf
  exact ⟨_, scalarOrthogonalAction_mem_scalarHarmonicSubmodule A hp,
    (sphereOrthogonalLp_sphereRestrictLp A p).symm⟩

/-- The image of the degree-`k` spherical harmonics in `L²(σ)` under `A ∈ O(n)` is all of
them. -/
theorem map_sphereOrthogonalLp_sphericalHarmonicLp (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (k : ℕ) :
    (sphericalHarmonicLp n k).map (sphereOrthogonalLp A).toLinearMap = sphericalHarmonicLp n k := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun f hf =>
    sphereOrthogonalLp_mem_sphericalHarmonicLp A hf) fun f hf => ?_
  refine ⟨sphereOrthogonalLp A⁻¹ f, sphereOrthogonalLp_mem_sphericalHarmonicLp A⁻¹ hf, ?_⟩
  change sphereOrthogonalLp A (sphereOrthogonalLp A⁻¹ f) = f
  rw [← sphereOrthogonalLp_mul, mul_inv_cancel, sphereOrthogonalLp_one]

/-- **`O(n)` preserves the closed subspace spanned by the degree-`k` spherical harmonics** in
`L²(σ)`: the action is continuous. -/
theorem sphereOrthogonalLp_mem_topologicalClosure_sphericalHarmonicLp
    (A : Matrix.orthogonalGroup (Fin n) ℝ) {k : ℕ} {f : Lp ℝ 2 (sphereMeasure n)}
    (hf : f ∈ (sphericalHarmonicLp n k).topologicalClosure) :
    sphereOrthogonalLp A f ∈ (sphericalHarmonicLp n k).topologicalClosure := by
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hf ⊢
  exact map_mem_closure (sphereOrthogonalLp A).continuous hf fun g hg =>
    sphereOrthogonalLp_mem_sphericalHarmonicLp A hg

/-- **A reflection maps `x` to any `y` of the same norm**: for `∑ₖ xₖ² = ∑ₖ yₖ²` there is
`A ∈ O(n)` with `A x = y` that fixes every `z` with `∑ₖ zₖ (xₖ − yₖ) = 0` — the reflection in
`(x − y)^⊥`, or the identity if `x = y`.  Every `n`.  This is the one construction behind the
transitivity of `O(n)` on spheres (`Sphere/AxialDomain.lean`) and its two-point homogeneity on
`S^{n−1}` (`ClassicalAnalysis/SphericalHarmonics/Zonal.lean`). -/
theorem exists_reflection_linearSubstMap_eq {x y : EuclideanPoint n}
    (hxy : ∑ k, x k ^ 2 = ∑ k, y k ^ 2) :
    ∃ A : Matrix.orthogonalGroup (Fin n) ℝ, linearSubstMap (orthogonalMatrix A) x = y ∧
      ∀ z : EuclideanPoint n, ∑ k, z k * (x k - y k) = 0 →
        linearSubstMap (orthogonalMatrix A) z = z := by
  by_cases hxy' : x = y
  · exact ⟨1, by rw [orthogonalMatrix_one, linearSubstMap_idMatrix, hxy'],
      fun z _ => by rw [orthogonalMatrix_one, linearSubstMap_idMatrix]⟩
  set d : EuclideanPoint n := x - y with hd
  set N : ℝ := ∑ k, d k ^ 2 with hN
  have hNpos : 0 < N := by
    rcases (Finset.sum_nonneg fun k _ => sq_nonneg (d k)).lt_or_eq with h | h
    · exact h
    · exfalso
      refine hxy' (funext fun k => ?_)
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg (d k)).1 h.symm k
        (Finset.mem_univ k)
      have : x k - y k = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hk
      exact sub_eq_zero.1 this
  set w : Fin n → ℝ := fun k => d k / Real.sqrt N with hw
  have hww : ∀ j k, w j * w k = d j * d k / N := fun j k => by
    rw [hw, div_mul_div_comm, Real.mul_self_sqrt hNpos.le]
  have hunit : ∑ k, w k ^ 2 = 1 := by
    simp only [sq, hww, ← Finset.sum_div]
    rw [div_eq_one_iff_eq hNpos.ne', hN]
    exact Finset.sum_congr rfl fun k _ => (sq (d k)).symm
  have key : 2 * ∑ k, d k * x k = N := by
    have : N - 2 * ∑ k, d k * x k = ∑ k, y k ^ 2 - ∑ k, x k ^ 2 := by
      simp only [hN, hd, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hxy, sub_self, sub_eq_zero] at this
    exact this.symm
  have hmul : ∀ (v : EuclideanPoint n) (j : Fin n),
      ∑ k, 2 * w j * w k * v k = d j * (2 * ∑ k, d k * v k) / N := fun v j => by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc 2, mul_comm 2, mul_assoc, hww]
    ring
  refine ⟨reflectionOrthogonal hunit, ?_, fun z hz => ?_⟩
  · funext j
    rw [linearSubstMap_apply, orthogonalMatrix_reflectionOrthogonal]
    simp only [reflectionMatrix, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hmul, key, mul_div_assoc, div_self hNpos.ne', mul_one, hd, Pi.sub_apply]
    ring
  · funext j
    rw [linearSubstMap_apply, orthogonalMatrix_reflectionOrthogonal]
    simp only [reflectionMatrix, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hz' : ∑ k, d k * z k = 0 := by
      rw [← hz]
      exact Finset.sum_congr rfl fun k _ => by rw [hd, Pi.sub_apply]; ring
    rw [hmul, hz', mul_zero, mul_zero, zero_div, sub_zero]

end ClassicalAnalysis
