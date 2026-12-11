/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.Sphere.EuclideanPoint
public import ClassicalAnalysis.Calculus.CoordinatePolynomial
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The unit sphere `S^{n−1}` and homogeneous polynomials on it

The coordinate model `EuclideanPoint n` carries the supremum norm, so its metric spheres are
cubes; the round sphere is taken in mathlib's inner-product model `EuclideanSpace ℝ (Fin n)` and
read in coordinates through `euclideanSpaceEquiv`.

## Main results

* `euclideanSpaceEquiv` — the identification of `EuclideanSpace ℝ (Fin n)` with the coordinate
  model `EuclideanPoint n`, the identity on underlying functions.
* `unitSphere`, `mem_unitSphere_iff`, `sum_sq_of_mem_unitSphere` — the sphere and its defining
  equation `∑ᵢ uᵢ² = 1`, also read as `|x|² = 1` in the coordinate model;
  `unitSphere_zero_isEmpty` — `S^{−1} = ∅`.
* `exists_smul_mem_unitSphere` — every point is a nonnegative multiple of a point of the sphere.
* `mvPolynomial_eq_zero_of_eval_eq_zero_on_unitSphere` — for `0 < n`, a homogeneous real
  polynomial vanishing on `S^{n−1}` is the zero polynomial.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ClassicalAnalysis

/-! ## The two models of Euclidean space -/

/-- The canonical identification of mathlib's Euclidean inner product space with the coordinate
model `EuclideanPoint n`. -/
def euclideanSpaceEquiv (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanPoint n :=
  PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ

/-- The identification of the two models sends `EuclideanSpace.single` to `Pi.single`.
True by `rfl` — `euclideanSpaceEquiv` is `PiLp.continuousLinearEquiv`, the identity on
underlying functions — so this lemma is bookkeeping and carries no metric information.
The statement that does carry it is `euclideanSpaceEquiv_basisFun` (`Smooth/Laplacian.lean` of
`CliffordAnalysis`). -/
@[simp]
theorem euclideanSpaceEquiv_single {n : ℕ} (i : Fin n) (a : ℝ) :
    euclideanSpaceEquiv n (EuclideanSpace.single i a) = Pi.single i a :=
  rfl

/-- Reading a Euclidean point through the identification of the two models does not change its
coordinates; `euclideanSpaceEquiv` is the identity on underlying functions. -/
@[simp]
theorem euclideanSpaceEquiv_apply_coord
    {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    euclideanSpaceEquiv n u i = u i :=
  rfl

/-- `|√2 x|²/2 = |x|²`. -/
theorem euclideanNormSq_sqrt_two_smul_ofLp {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    euclideanNormSq ((√2 : ℝ) • WithLp.ofLp x) / 2 = ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, euclideanNormSq]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt zero_le_two, ← Finset.mul_sum,
    Real.norm_eq_abs, sq_abs]
  ring

/-! ## The unit sphere -/

/-- A homogeneous polynomial of degree `d` scales by `c ^ d` under scaling of the evaluation
point; `eval_smul_of_isHomogeneous` on `EuclideanPoint n`. -/
theorem mvPolynomial_eval_smul_of_isHomogeneous
    {n d : ℕ} {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d)
    (c : ℝ) (x : EuclideanPoint n) :
    MvPolynomial.eval (c • x) p = c ^ d * MvPolynomial.eval x p :=
  eval_smul_of_isHomogeneous hp c x

/-- The unit sphere `S^{n-1} ⊆ ℝ^n`, taken in mathlib's Euclidean inner-product model.  The
coordinate model `EuclideanPoint n` carries the supremum norm, so its unit sphere is a cube and
is *not* the intended object; see the module docstring. -/
abbrev unitSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

/-- Membership in the unit sphere is the norm condition; true by `rfl` up to mathlib's
`mem_sphere_zero_iff_norm`, which is what `Metric.sphere` unfolds to. -/
theorem mem_unitSphere_iff {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} :
    u ∈ unitSphere n ↔ ‖u‖ = 1 :=
  mem_sphere_zero_iff_norm

theorem norm_coe_unitSphere {n : ℕ} (ω : unitSphere n) : ‖(ω : EuclideanSpace ℝ (Fin n))‖ = 1 :=
  mem_unitSphere_iff.1 ω.2

/-- The defining equation of the sphere, read in coordinates: a point of `S^{n-1}` has
coordinate squares summing to one. -/
theorem sum_sq_of_mem_unitSphere
    {n : ℕ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ unitSphere n) :
    ∑ i : Fin n, u i ^ 2 = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq u
  rw [mem_unitSphere_iff.mp hu] at h
  simpa using h.symm

/-- A point of the sphere has `|x|² = 1`, in the coordinate model. -/
theorem euclideanNormSq_euclideanSpaceEquiv {n : ℕ} (u : unitSphere n) :
    euclideanNormSq (euclideanSpaceEquiv n u.1) = 1 := by
  simpa [euclideanNormSq, euclideanSpaceEquiv] using sum_sq_of_mem_unitSphere u.2

/-- `|rω|² = r²` on the unit sphere. -/
theorem euclideanNormSq_smul_euclideanSpaceEquiv {n : ℕ} (r : ℝ) (u : unitSphere n) :
    euclideanNormSq (r • euclideanSpaceEquiv n u) = r ^ 2 := by
  rw [euclideanNormSq_smul, euclideanNormSq_euclideanSpaceEquiv, mul_one]

/-- The unit sphere of `ℝ^n` is nonempty exactly because there is a coordinate direction to
point in; this is where `0 < n` enters every statement below. -/
theorem unitSphere_nonempty {n : ℕ} (hn : 0 < n) : (unitSphere n).Nonempty := by
  refine ⟨EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ), ?_⟩
  rw [mem_unitSphere_iff]
  simp

/-- `S^{−1} ⊆ ℝ⁰` is empty: the only point of `ℝ⁰` has norm `0`. -/
instance unitSphere_zero_isEmpty : IsEmpty (unitSphere 0) :=
  ⟨fun u => by
    have h := mem_unitSphere_iff.mp u.2
    rw [EuclideanSpace.norm_eq] at h
    simp at h⟩

/-- Polar decomposition of a Euclidean point: every point is a nonnegative multiple of a point
of the unit sphere.  The origin is covered by the zero multiple, which is why the sphere has to
be nonempty. -/
theorem exists_smul_mem_unitSphere
    {n : ℕ} (hn : 0 < n) (y : EuclideanSpace ℝ (Fin n)) :
    ∃ r : ℝ, ∃ u ∈ unitSphere n, y = r • u := by
  rcases eq_or_ne y 0 with rfl | hy
  · obtain ⟨u, hu⟩ := unitSphere_nonempty hn
    exact ⟨0, u, hu, by simp⟩
  · have hy' : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    refine ⟨‖y‖, ‖y‖⁻¹ • y, ?_, ?_⟩
    · rw [mem_unitSphere_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy']
    · rw [smul_smul, mul_inv_cancel₀ hy', one_smul]

/-- **A homogeneous polynomial vanishing on the unit sphere vanishes identically.**  The sphere
meets every ray through the origin, and homogeneity propagates the value along the ray.  Stated
for `0 < n` because `S^{-1} = ∅`. -/
theorem mvPolynomial_eq_zero_of_eval_eq_zero_on_unitSphere
    {n d : ℕ} (hn : 0 < n) {p : MvPolynomial (Fin n) ℝ} (hp : p.IsHomogeneous d)
    (h : ∀ u ∈ unitSphere n, MvPolynomial.eval (euclideanSpaceEquiv n u) p = 0) :
    p = 0 := by
  apply MvPolynomial.funext
  intro x
  obtain ⟨r, u, hu, hru⟩ := exists_smul_mem_unitSphere hn ((euclideanSpaceEquiv n).symm x)
  have hx : x = r • euclideanSpaceEquiv n u := by
    have hcongr := congrArg (fun z => euclideanSpaceEquiv n z) hru
    simpa using hcongr
  rw [hx, mvPolynomial_eval_smul_of_isHomogeneous hp, h u hu]
  simp

end ClassicalAnalysis
