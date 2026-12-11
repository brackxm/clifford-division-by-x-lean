/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module
public import ClassicalAnalysis.SphericalHarmonics.Harmonics
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Completeness of the spherical harmonics on `S^{n−1}`

The spherical harmonics of `SphericalHarmonics/Harmonics.lean` are defined degree by degree, as
restrictions of homogeneous harmonic polynomials.  Taken over all degrees they are **complete**:
their span is dense, uniformly in the continuous functions on the sphere and in `L²(σ)` for the
surface measure `σ = sphereMeasure n` of `Sphere/Polar.lean`.

## Main results

* `sphereRestrictAlgHom_range_topologicalClosure`, `denseRange_sphereRestrictAlgHom` —
  **Stone–Weierstrass on the sphere**: restrictions of real polynomials are dense in
  `C(S^{n−1}, ℝ)`; the coordinate functions separate points.
* `exists_harmonic_scalarSphereRestrict_eq` — every real polynomial `p` agrees on `S^{n−1}` with
  a sum of homogeneous harmonic polynomials of degrees `≤ deg p`, by the scalar Fischer
  decomposition `p_d = ∑ⱼ |x|^{2j} H_{d−2j}` and `|x|² = 1` on the sphere; as functions,
  `scalarSphereRestrict_mem_iSup_sphericalHarmonicSubmodule`.
* `iSup_sphericalHarmonicContinuous_topologicalClosure`,
  `exists_sphericalHarmonicSpan_abs_sub_lt` — the spherical harmonics are uniformly dense in
  `C(S^{n−1}, ℝ)`.
* `iSup_sphericalHarmonicLp_topologicalClosure` — **completeness in `L²(S^{n−1})`**: the span
  of the spherical harmonics `sphericalHarmonicLp n k` of all degrees is dense in `Lp ℝ 2 σ`
  (continuous functions are dense, `denseRange_toLp_sphereMeasure`); each `H_k` is
  finite-dimensional, and `sphericalHarmonicProjection n k` is the orthogonal projection `S(k)` onto
  it ([DSS92, II.1.3, p. 164]).

None of the density theorems has a hypothesis on `n`: for `n = 0` the sphere is empty and each
statement is trivially true.  Completeness of the spherical harmonics in `L²(S^m)` is recalled in
[BDS82, Notes to Chapter 4, p. 239] and [DSS92, II.1.3, p. 164].  Split out of
`CliffordAnalysis/Spherical/Completeness.lean` (with the finiteness of `H_k` from
`Spherical/Orthogonality.lean` and `S(k)` from `Spherical/HilbertSum.lean`) on 2026-12-02
(decision D26); the Clifford-valued completeness, the spherical monogenics, stays there.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace ClassicalAnalysis

variable {n : ℕ}

/-- The `i`-th coordinate function `ω ↦ ωᵢ` on the sphere, as a continuous map. -/
def sphereCoordinate (i : Fin n) : C(unitSphere n, ℝ) :=
  ⟨fun u => euclideanSpaceEquiv n u.1 i,
    (continuous_apply i).comp ((euclideanSpaceEquiv n).continuous.comp continuous_subtype_val)⟩

/-- Value of a coordinate function; true by `rfl`. -/
@[simp]
theorem sphereCoordinate_apply (i : Fin n) (u : unitSphere n) :
    sphereCoordinate i u = euclideanSpaceEquiv n u.1 i :=
  rfl

/-- Restriction of real polynomials to the sphere, as an algebra homomorphism into
`C(S^{n−1}, ℝ)`: the evaluation of polynomials at the coordinate functions. -/
def sphereRestrictAlgHom (n : ℕ) : MvPolynomial (Fin n) ℝ →ₐ[ℝ] C(unitSphere n, ℝ) :=
  MvPolynomial.aeval sphereCoordinate

/-- The continuous restriction is the restriction `scalarSphereRestrict` of
`ClassicalAnalysis/SphericalHarmonics/Harmonics.lean`. -/
@[simp]
theorem sphereRestrictAlgHom_apply (p : MvPolynomial (Fin n) ℝ) (u : unitSphere n) :
    sphereRestrictAlgHom n p u = scalarSphereRestrict n p u := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [sphereRestrictAlgHom]
  | add p q hp hq => simp only [map_add, ContinuousMap.add_apply, Pi.add_apply, hp, hq]
  | mul_X p i hp =>
      simp only [map_mul, ContinuousMap.mul_apply, hp]
      simp [sphereRestrictAlgHom]

/-- The coordinate functions separate the points of the sphere. -/
theorem sphereRestrictAlgHom_range_separatesPoints :
    (sphereRestrictAlgHom n).range.SeparatesPoints :=
  aeval_range_separatesPoints _ fun _ _ h => Subtype.ext ((euclideanSpaceEquiv n).injective
    (funext fun i => congrFun h i))

/-- **Stone–Weierstrass on the sphere.**  Restrictions of real polynomials are dense in
`C(S^{n−1}, ℝ)` with the sup norm.  No hypothesis on `n`: for `n = 0` the sphere is empty and
`C(∅, ℝ)` is a point. -/
theorem sphereRestrictAlgHom_range_topologicalClosure :
    (sphereRestrictAlgHom n).range.topologicalClosure = ⊤ :=
  aeval_range_topologicalClosure_eq_top _ fun _ _ h => Subtype.ext
    ((euclideanSpaceEquiv n).injective (funext fun i => congrFun h i))

/-- Restrictions of real polynomials are dense in `C(S^{n−1}, ℝ)`, as a `DenseRange`. -/
theorem denseRange_sphereRestrictAlgHom : DenseRange (sphereRestrictAlgHom n) :=
  denseRange_aeval_of_injective _ fun _ _ h => Subtype.ext
    ((euclideanSpaceEquiv n).injective (funext fun i => congrFun h i))

/-- On the sphere `|x|^{2j} p = p`. -/
theorem scalarSphereRestrict_scalarRadiusSq_pow_mul (j : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    scalarSphereRestrict n (scalarRadiusSq n ^ j * p) = scalarSphereRestrict n p := by
  funext u
  simp [scalarRadiusSq, ClassicalAnalysis.polyRadiusSq, sum_sq_of_mem_unitSphere u.2]

/-- **Every real polynomial agrees on the sphere with a harmonic polynomial of no larger
degree**: for `p` of total degree at most `d` there is a sum `q` of homogeneous harmonic
polynomials of degrees `≤ d` with `q|_S = p|_S`.  Each homogeneous component of `p` is
`∑ⱼ |x|^{2j} Hⱼ` (the Fischer decomposition `exists_scalarHarmonicFischer_decomposition`) and
`|x|² = 1` on the sphere.  No hypothesis on `n`: for `n = 0` the sphere is empty. -/
theorem exists_harmonic_scalarSphereRestrict_eq (p : MvPolynomial (Fin n) ℝ) :
    ∃ q ∈ ⨆ (k : ℕ) (_ : k ≤ p.totalDegree), scalarHarmonicSubmodule n k,
      scalarSphereRestrict n q = scalarSphereRestrict n p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, zero_mem _, Subsingleton.elim _ _⟩
  choose H hH hsum using fun d =>
    exists_scalarHarmonicFischer_decomposition hn
      (MvPolynomial.homogeneousComponent_isHomogeneous d p)
  refine ⟨∑ d ∈ Finset.range (p.totalDegree + 1), ∑ j ∈ Finset.range (d / 2 + 1), H d j,
    Submodule.sum_mem _ fun d hd => Submodule.sum_mem _ fun j hj => ?_, ?_⟩
  · have hd' : d ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    exact Submodule.mem_iSup_of_mem (d - 2 * j) (Submodule.mem_iSup_of_mem (by omega)
      ((mem_scalarHarmonicSubmodule _).mpr (hH d j hj)))
  · conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent p]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hsum d, map_sum]
    exact Finset.sum_congr rfl fun j _ =>
      (scalarSphereRestrict_scalarRadiusSq_pow_mul j (H d j)).symm

/-- The **span of the spherical harmonics**: finite sums of spherical harmonics of arbitrary
degrees, as functions on the sphere. -/
def sphericalHarmonicSpan (n : ℕ) : Submodule ℝ (unitSphere n → ℝ) :=
  ⨆ k, sphericalHarmonicSubmodule n k

/-- **The restriction of every real polynomial is a finite sum of spherical harmonics**, of
degrees at most its total degree. -/
theorem scalarSphereRestrict_mem_iSup_sphericalHarmonicSubmodule (p : MvPolynomial (Fin n) ℝ) :
    scalarSphereRestrict n p ∈
      ⨆ (k : ℕ) (_ : k ≤ p.totalDegree), sphericalHarmonicSubmodule n k := by
  obtain ⟨q, hq, hqp⟩ := exists_harmonic_scalarSphereRestrict_eq p
  rw [← hqp]
  have hmap : (⨆ (k : ℕ) (_ : k ≤ p.totalDegree), scalarHarmonicSubmodule n k).map
      (scalarSphereRestrict n) =
        ⨆ (k : ℕ) (_ : k ≤ p.totalDegree), sphericalHarmonicSubmodule n k := by
    simp only [Submodule.map_iSup, sphericalHarmonicSubmodule]
  rw [← hmap]
  exact Submodule.mem_map_of_mem hq

/-- The restriction of every real polynomial lies in the span of the spherical harmonics. -/
theorem scalarSphereRestrict_mem_sphericalHarmonicSpan (p : MvPolynomial (Fin n) ℝ) :
    scalarSphereRestrict n p ∈ sphericalHarmonicSpan n :=
  (iSup_le fun k => iSup_le fun _ => le_iSup (sphericalHarmonicSubmodule n ·) k :
    (⨆ (k : ℕ) (_ : k ≤ p.totalDegree), sphericalHarmonicSubmodule n k) ≤
      sphericalHarmonicSpan n)
    (scalarSphereRestrict_mem_iSup_sphericalHarmonicSubmodule p)

/-- The degree-`k` spherical harmonics as continuous functions: the image of the homogeneous
harmonic polynomials of degree `k` in `C(S^{n−1}, ℝ)`. -/
def sphericalHarmonicContinuous (n k : ℕ) : Submodule ℝ C(unitSphere n, ℝ) :=
  (scalarHarmonicSubmodule n k).map (sphereRestrictAlgHom n).toLinearMap

/-- The span of the continuous spherical harmonics is the image of the span of the homogeneous
harmonic polynomials, and it contains the restriction of every polynomial. -/
theorem range_sphereRestrictAlgHom_subset_iSup_sphericalHarmonicContinuous :
    Set.range (sphereRestrictAlgHom n) ⊆
      ((⨆ k, sphericalHarmonicContinuous n k : Submodule ℝ C(unitSphere n, ℝ)) :
        Set C(unitSphere n, ℝ)) := by
  rintro _ ⟨p, rfl⟩
  obtain ⟨q, hq, hqp⟩ := exists_harmonic_scalarSphereRestrict_eq p
  have hq' : q ∈ ⨆ k, scalarHarmonicSubmodule n k :=
    (iSup_le fun k => iSup_le fun _ => le_iSup (scalarHarmonicSubmodule n ·) k :
      (⨆ (k : ℕ) (_ : k ≤ p.totalDegree), scalarHarmonicSubmodule n k) ≤
        ⨆ k, scalarHarmonicSubmodule n k) hq
  have heq : sphereRestrictAlgHom n q = sphereRestrictAlgHom n p := by
    ext u
    simp only [sphereRestrictAlgHom_apply, hqp]
  rw [SetLike.mem_coe, ← heq]
  unfold sphericalHarmonicContinuous
  rw [← Submodule.map_iSup]
  exact Submodule.mem_map_of_mem (f := (sphereRestrictAlgHom n).toLinearMap) hq'

/-- **The spherical harmonics are dense in `C(S^{n−1}, ℝ)`**: finite sums of spherical
harmonics approximate every continuous function on the sphere uniformly.  No hypothesis on
`n`. -/
theorem iSup_sphericalHarmonicContinuous_topologicalClosure :
    (⨆ k, sphericalHarmonicContinuous n k).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top]
  exact denseRange_sphereRestrictAlgHom.mono
    range_sphereRestrictAlgHom_subset_iSup_sphericalHarmonicContinuous

/-- **Uniform approximation by spherical harmonics**, pointwise form: every continuous function
on `S^{n−1}` is within `ε` everywhere of a finite sum of spherical harmonics. -/
theorem exists_sphericalHarmonicSpan_abs_sub_lt (f : C(unitSphere n, ℝ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g ∈ sphericalHarmonicSpan n, ∀ u, |f u - g u| < ε := by
  have hdense := denseRange_sphereRestrictAlgHom (n := n)
  obtain ⟨p, hp⟩ := Metric.denseRange_iff.mp hdense f ε hε
  refine ⟨scalarSphereRestrict n p, scalarSphereRestrict_mem_sphericalHarmonicSpan p,
    fun u => ?_⟩
  have h := (ContinuousMap.dist_apply_le_dist u (f := f) (g := sphereRestrictAlgHom n p)).trans_lt
    hp
  rwa [Real.dist_eq, sphereRestrictAlgHom_apply] at h

/-- Continuous functions are dense in `L²(σ)`: `σ` is a finite measure on a compact metric
space, hence weakly regular, and mathlib's `ContinuousMap.toLp_denseRange` applies. -/
theorem denseRange_toLp_sphereMeasure (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    DenseRange (ContinuousMap.toLp (E := E) 2 (sphereMeasure n) ℝ) :=
  ContinuousMap.toLp_denseRange E (sphereMeasure n) ℝ ENNReal.ofNat_ne_top

/-- A dense submodule of `C(S^{n−1}, E)` has dense image in `Lᵖ(σ; E)` for every `1 ≤ p < ∞`:
continuous functions are dense there (`ContinuousMap.toLp_denseRange`). -/
theorem topologicalClosure_map_toLp_eq_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Submodule ℝ C(unitSphere n, E)}
    (hW : W.topologicalClosure = ⊤) :
    (W.map (ContinuousMap.toLp (E := E) p (sphereMeasure n) ℝ).toLinearMap).topologicalClosure =
      ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top] at hW ⊢
  rw [Submodule.map_coe]
  exact (ContinuousMap.toLp_denseRange E (sphereMeasure n) ℝ hp).dense_image
    (ContinuousMap.toLp (E := E) p (sphereMeasure n) ℝ).continuous hW

/-- Restriction of real polynomials to the sphere, as classes in `L²(σ)`. -/
def sphereRestrictLp (n : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] Lp ℝ 2 (sphereMeasure n) :=
  (ContinuousMap.toLp (E := ℝ) 2 (sphereMeasure n) ℝ).toLinearMap ∘ₗ
    (sphereRestrictAlgHom n).toLinearMap

/-- The class of `sphereRestrictLp p` is represented by the restriction of `p`. -/
theorem sphereRestrictLp_ae_eq (p : MvPolynomial (Fin n) ℝ) :
    sphereRestrictLp n p =ᵐ[sphereMeasure n] scalarSphereRestrict n p := by
  refine (ContinuousMap.coeFn_toLp (E := ℝ) (𝕜 := ℝ) (sphereMeasure n) _).trans ?_
  exact Filter.Eventually.of_forall fun u => sphereRestrictAlgHom_apply p u

/-- The degree-`k` spherical harmonics as a subspace of `L²(σ)`. -/
def sphericalHarmonicLp (n k : ℕ) : Submodule ℝ (Lp ℝ 2 (sphereMeasure n)) :=
  (scalarHarmonicSubmodule n k).map (sphereRestrictLp n)

/-- **Completeness of the spherical harmonics in `L²(S^{n−1})`**: the (algebraic) span of the
spherical harmonics of all degrees is dense in `L²(σ)`.  No hypothesis on `n`. -/
theorem iSup_sphericalHarmonicLp_topologicalClosure :
    (⨆ k, sphericalHarmonicLp n k).topologicalClosure = ⊤ := by
  have h := topologicalClosure_map_toLp_eq_top (p := 2) ENNReal.ofNat_ne_top
    (iSup_sphericalHarmonicContinuous_topologicalClosure (n := n))
  rw [Submodule.map_iSup] at h
  convert h using 3
  unfold sphericalHarmonicLp sphericalHarmonicContinuous sphereRestrictLp
  funext k
  exact Submodule.map_comp (sphereRestrictAlgHom n).toLinearMap
    (ContinuousMap.toLp (E := ℝ) 2 (sphereMeasure n) ℝ).toLinearMap _

/-- The degree-`k` spherical harmonics in `L²(σ)` are finite-dimensional. -/
instance sphericalHarmonicLp.instFiniteDimensional (k : ℕ) :
    FiniteDimensional ℝ (sphericalHarmonicLp n k) :=
  Module.Finite.map _ _

/-- The **orthogonal projection `S(k)` of `L²(σ)` onto the spherical harmonics of degree `k`**
([DSS92, II.1.3, p. 164]); `H_k` is finite-dimensional, hence closed. -/
def sphericalHarmonicProjection (n k : ℕ) :
    Lp ℝ 2 (sphereMeasure n) →L[ℝ] Lp ℝ 2 (sphereMeasure n) :=
  (sphericalHarmonicLp n k).starProjection

/-- `S(k) f` is a spherical harmonic of degree `k`. -/
theorem sphericalHarmonicProjection_mem (k : ℕ) (f : Lp ℝ 2 (sphereMeasure n)) :
    sphericalHarmonicProjection n k f ∈ sphericalHarmonicLp n k :=
  Submodule.starProjection_apply_mem _ f

end ClassicalAnalysis
