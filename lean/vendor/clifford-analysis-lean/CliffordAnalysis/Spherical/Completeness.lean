/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Spherical.SphereIntegral
public import CliffordAnalysis.Polynomial.HomogeneousComponent
public import ClassicalAnalysis.SphericalHarmonics.Completeness

/-!
# Completeness of spherical harmonics and spherical monogenics on `S^{n−1}`

The spherical harmonics and spherical monogenics of `ClassicalAnalysis/SphericalHarmonics/Harmonics.lean` and
`Spherical/Restriction.lean` are defined degree by degree, as restrictions of homogeneous
polynomials.  This file proves that, taken over all degrees, they are **complete**: their
(algebraic) span is dense, uniformly in the continuous functions on the sphere and in
`L²(σ)` for the surface measure `σ = sphereMeasure n` of `ClassicalAnalysis/Sphere/Polar.lean`.

## Main results

The real statements — Stone–Weierstrass on the sphere, the density of the spherical harmonics in
`C(S^{n−1}, ℝ)` and in `L²(σ)` (`iSup_sphericalHarmonicLp_topologicalClosure`) — are
`ClassicalAnalysis/SphericalHarmonics/Completeness.lean`, split from this file on 2026-12-02
(decision D26).  Here:

* `exists_harmonic_sphereRestrict_eq`, `sphereRestrict_mem_sphericalMonogenicSpan` — the
  Clifford-valued versions: every Clifford polynomial agrees on the sphere with a harmonic one,
  and, since `H_k = M_k ⊕ x M_{k−1}` (`homogeneousHarmonicSubmodule_eq_sup_monogenic_position`),
  its restriction is a finite sum of spherical monogenics `M_k(ω)` and position images
  `ω M_k(ω)` (`spherePosition`, `sphericalMonogenicPositionSubmodule`).
* `denseRange_sphereRestrictCoord`,
  `iSup_cliffordSphericalHarmonicContinuous_topologicalClosure`,
  `iSup_sphericalMonogenicContinuous_topologicalClosure` — Clifford-valued restrictions of
  polynomials, of harmonic polynomials, and of monogenics `M_k` together with `x M_k` are
  uniformly dense in `C(S^{n−1}, Cl_{0,n})`.
* `iSup_sphericalMonogenicLp_topologicalClosure` — **completeness of the spherical monogenics
  in `L²(S^{n−1}; Cl_{0,n})`**: the span of the `M_k` and the `ω M_k`, over all `k`, is dense.

`Cl_{0,n}` carries no norm in this library, so, as in `Spherical/SphereIntegral.lean`, the
Clifford-valued statements are made in the monomial coordinates
(`EuclideanCliffordCoordinates n = Finset (Fin n) → ℝ`, sup norm), where uniform and `L²`
approximation are coordinatewise.  Summing `M_k ⊔ x M_k` over all `k` is the same span as the
classical `M_k ⊕ x M_{k−1}`, indexed so that no degree `−1` occurs.

## Hypotheses

None of the density theorems has a hypothesis on `n`.  For `n = 0` the sphere `S^{−1}` is empty
(`unitSphere_zero_isEmpty`), every function space on it is a point, and each statement is
trivially true; the Fischer decompositions, which need `0 < n`, are used only after that case
is split off.  For `n = 1` the sphere is the two points `±1`, and the theorems hold as stated
(there both function spaces are two-dimensional, spanned by the restrictions of `1` and `x₁`).

## References

Completeness of the spherical harmonics in `L²(S^m)` is recalled, without proof, in
[BDS82, Notes to Chapter 4, p. 239], and taken from the literature in [DSS92, II.1.3, p. 164],
where it yields the expansion of `L²(S^m; V)` into spherical monogenics,
[DSS92, II, Theorem 1.3.4, p. 165], through `H(k; V) = M⁺(k; V) ⊕ M⁻(k − 1; V)`
[DSS92, II, Theorem 1.3.2 (iv), p. 162].  The source works in `ℝ^{m+1}`, and its second summand
consists of restrictions of *outer* spherical monogenics [DSS92, II, (1.2), p. 161]; here the
second summand is the position image `x M_{k−1}` of the polynomial Fischer decomposition
`homogeneousHarmonicSubmodule_eq_sup_monogenic_position`; `Spherical/HilbertSum.lean` identifies
it with the restrictions of the outer spherical monogenics for `n ≥ 2`.

## What is not here

No orthogonality here: that spherical harmonics (or monogenics) of different degrees are
`σ`-orthogonal is `Spherical/Orthogonality.lean`, which with the density proved here makes the
real `L²(σ)` the Hilbert sum `⨁̂ H_k` (`sphericalHarmonicLp_isHilbertSum`); no projection `S(k)`
is constructed here.  The projections, Parseval, uniqueness of expansions, the Clifford-valued
Hilbert sum and the `Lᵖ` density (`1 ≤ p < ∞`) are `Spherical/HilbertSum.lean`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-! ## Stone–Weierstrass: polynomials are dense in `C(S^{n−1}, ℝ)` -/

/-! ## Every polynomial agrees on the sphere with a harmonic polynomial -/

/-! ## Density of spherical harmonics in `C(S^{n−1}, ℝ)` -/

/-! ## Density in `L²(σ)` -/

/-! ## Clifford-valued polynomials agree on the sphere with harmonic ones -/

/-- On the sphere `|x|² P = P`, for Clifford-valued `P`. -/
theorem sphereRestrict_polynomialRadiusSq (P : CliffordPolynomial n) :
    sphereRestrict n (polynomialRadiusSq P) = sphereRestrict n P := by
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
      change sphereRestrict n (polynomialRadiusSq (CliffordPolynomial.tmul a p)) =
        sphereRestrict n (CliffordPolynomial.tmul a p)
      rw [polynomialRadiusSq_tmul]
      funext u
      simp [sum_sq_of_mem_unitSphere u.2]
  | add P Q hP hQ =>
      have h : polynomialRadiusSq (P + Q) =
          polynomialRadiusSq P + polynomialRadiusSq Q :=
        map_add polynomialRadiusSqLinearMap P Q
      rw [h, map_add, map_add, hP, hQ]

/-- On the sphere `|x|^{2j} P = P`. -/
theorem sphereRestrict_polynomialRadiusPower (j : ℕ) (P : CliffordPolynomial n) :
    sphereRestrict n (polynomialRadiusPower j P) = sphereRestrict n P := by
  induction j with
  | zero => rfl
  | succ j ih => rw [polynomialRadiusPower_succ, sphereRestrict_polynomialRadiusSq, ih]

/-- **Every Clifford polynomial agrees on the sphere with a harmonic one**: a finite sum of
homogeneous harmonic Clifford polynomials.  The Clifford analogue of
`exists_harmonic_scalarSphereRestrict_eq`, from the harmonic Fischer decomposition
`homogeneousHarmonicFischer_reconstruction` of each homogeneous component. -/
theorem exists_harmonic_sphereRestrict_eq (P : CliffordPolynomial n) :
    ∃ Q ∈ ⨆ k, homogeneousHarmonicSubmodule n k, sphereRestrict n Q = sphereRestrict n P := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, zero_mem _, Subsingleton.elim _ _⟩
  obtain ⟨N, hN⟩ := exists_sum_cliffordHomogeneousComponent P
  refine ⟨∑ d ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (d / 2 + 1),
      homogeneousHarmonicFischerComponent n d j (cliffordHomogeneousComponent d P),
    Submodule.sum_mem _ fun d _ => Submodule.sum_mem _ fun j hj =>
      Submodule.mem_iSup_of_mem (d - 2 * j)
        (homogeneousHarmonicFischer_reconstruction_components hn
          (cliffordHomogeneousComponent_mem d P) j hj), ?_⟩
  conv_rhs => rw [← hN N le_rfl]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  conv_rhs => rw [homogeneousHarmonicFischer_reconstruction (d := d)
    (cliffordHomogeneousComponent d P)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => (sphereRestrict_polynomialRadiusPower j _).symm

/-- **`H_k = M_k ⊕ x M_{k−1}`, summed over `k`**: every homogeneous harmonic Clifford
polynomial lies in the span of the monogenic pieces `M_j` and their position images `x M_j`
(`homogeneousHarmonicSubmodule_eq_sup_monogenic_position`; in degree `0`, `H_0 = M_0`). -/
theorem homogeneousHarmonicSubmodule_le_iSup_monogenic_sup_position (hn : 0 < n) (k : ℕ) :
    homogeneousHarmonicSubmodule n k ≤
      ⨆ j, (homogeneousMonogenicSubmodule n j ⊔ homogeneousMonogenicPositionSubmodule n j) := by
  set F : ℕ → Submodule ℝ (CliffordPolynomial n) := fun j =>
    homogeneousMonogenicSubmodule n j ⊔ homogeneousMonogenicPositionSubmodule n j
  cases k with
  | zero =>
      intro f hf
      exact Submodule.mem_iSup_of_mem (p := F) 0 (Submodule.mem_sup_left
        (mem_homogeneousMonogenicSubmodule_zero ((mem_homogeneousHarmonicSubmodule f).mp hf).1))
  | succ k =>
      rw [homogeneousHarmonicSubmodule_eq_sup_monogenic_position hn]
      exact sup_le (le_sup_left.trans (le_iSup F (k + 1))) (le_sup_right.trans (le_iSup F k))

/-! ## Spherical monogenics and their position images, as functions on the sphere -/

/-- Multiplication by the position vector `ω` on Clifford-valued functions on the sphere:
`(x F)(ω) = ω F(ω)`, with `ω` read in `Cl_{0,n}` through `ι`. -/
def spherePosition (n : ℕ) :
    (unitSphere n → EuclideanCliffordAlgebra n) →ₗ[ℝ]
      (unitSphere n → EuclideanCliffordAlgebra n) where
  toFun F := fun u =>
    CliffordAlgebra.ι (euclideanQuadraticForm n) (euclideanSpaceEquiv n u.1) * F u
  map_add' F G := by funext u; simp [mul_add]
  map_smul' c F := by funext u; simp

/-- Restriction carries the polynomial position operator to multiplication by `ω`. -/
theorem sphereRestrict_polynomialPosition (P : CliffordPolynomial n) :
    sphereRestrict n (polynomialPosition P) = spherePosition n (sphereRestrict n P) := by
  funext u
  simp [spherePosition, cliffordPolynomialRealize_polynomialPosition, smoothPosition]

/-- The position images `ω M_k(ω)` of the degree-`k` spherical monogenics. -/
def sphericalMonogenicPositionSubmodule (n k : ℕ) :
    Submodule ℝ (unitSphere n → EuclideanCliffordAlgebra n) :=
  (sphericalMonogenicSubmodule n k).map (spherePosition n)

/-- The position images of the spherical monogenics are the restrictions of the polynomials
`x M_k`. -/
theorem homogeneousMonogenicPositionSubmodule_map_sphereRestrict (k : ℕ) :
    (homogeneousMonogenicPositionSubmodule n k).map (sphereRestrict n) =
      sphericalMonogenicPositionSubmodule n k := by
  have h : sphereRestrict n ∘ₗ polynomialPositionLinearMap =
      spherePosition n ∘ₗ sphereRestrict n :=
    LinearMap.ext sphereRestrict_polynomialPosition
  rw [homogeneousMonogenicPositionSubmodule, sphericalMonogenicPositionSubmodule,
    sphericalMonogenicSubmodule, ← Submodule.map_comp, ← Submodule.map_comp, h]

/-- The **span of the spherical monogenics and their position images**: finite sums of
functions `M_k(ω)` and `ω M_k(ω)` on the sphere. -/
def sphericalMonogenicSpan (n : ℕ) :
    Submodule ℝ (unitSphere n → EuclideanCliffordAlgebra n) :=
  ⨆ k, (sphericalMonogenicSubmodule n k ⊔ sphericalMonogenicPositionSubmodule n k)

/-- **The restriction of every Clifford polynomial is a finite sum of spherical monogenics
`M_k` and position images `ω M_k`.**  No hypothesis on `n`. -/
theorem sphereRestrict_mem_sphericalMonogenicSpan (P : CliffordPolynomial n) :
    sphereRestrict n P ∈ sphericalMonogenicSpan n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Subsingleton.elim (sphereRestrict 0 P) 0]; exact zero_mem _
  obtain ⟨Q, hQ, hQP⟩ := exists_harmonic_sphereRestrict_eq P
  have hQ' := (iSup_le (homogeneousHarmonicSubmodule_le_iSup_monogenic_sup_position hn)) hQ
  rw [← hQP]
  have hmap := Submodule.mem_map_of_mem (f := sphereRestrict n) hQ'
  rw [Submodule.map_iSup] at hmap
  simp only [Submodule.map_sup, homogeneousMonogenicPositionSubmodule_map_sphereRestrict] at hmap
  exact hmap

/-! ## Density of spherical monogenics in `C(S^{n−1}, Cl_{0,n})` and `L²(σ; Cl_{0,n})`

`Cl_{0,n}` carries no norm in this library, so, as in `Spherical/SphereIntegral.lean`, a
Clifford-valued function on the sphere is read through its coordinates in the monomial basis
(`sphereCoordinates`), with values in `EuclideanCliffordCoordinates n = Finset (Fin n) → ℝ`.
Uniform approximation is then coordinatewise, and `L²(σ; Cl_{0,n})` is
`Lp (EuclideanCliffordCoordinates n) 2 σ`. -/

/-- The coordinates of the basis element `e_S` are the indicator of `S`. -/
theorem euclideanCliffordCoordinateEquiv_euclideanCliffordBasis (S : Finset (Fin n)) :
    euclideanCliffordCoordinateEquiv n (euclideanCliffordBasis n S) = Pi.single S 1 := by
  classical
  ext T
  simp [euclideanCliffordCoordinateEquiv, Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- Restriction of Clifford polynomials to the sphere, as continuous coordinate functions. -/
def sphereRestrictCoord (n : ℕ) :
    CliffordPolynomial n →ₗ[ℝ] C(unitSphere n, EuclideanCliffordCoordinates n) where
  toFun P :=
    ⟨sphereCoordinates (sphereRestrict n P), continuous_sphereCoordinates_sphereRestrict P⟩
  map_add' P Q := ContinuousMap.ext fun u => by simp
  map_smul' c P := ContinuousMap.ext fun u => by simp

/-- Value of the continuous restriction; true by `rfl`. -/
@[simp]
theorem sphereRestrictCoord_apply (P : CliffordPolynomial n) (u : unitSphere n) :
    sphereRestrictCoord n P u = sphereCoordinates (sphereRestrict n P) u :=
  rfl

/-- The Clifford polynomial `∑_S e_S p_S` has coordinate functions `p_S` on the sphere. -/
theorem sphereRestrictCoord_sum_tmul (p : Finset (Fin n) → MvPolynomial (Fin n) ℝ)
    (u : unitSphere n) (T : Finset (Fin n)) :
    sphereRestrictCoord n (∑ S, CliffordPolynomial.tmul (euclideanCliffordBasis n S) (p S)) u T =
      scalarSphereRestrict n (p T) u := by
  classical
  rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply, Finset.sum_apply]
  simp only [sphereRestrictCoord_apply, sphereCoordinates_apply, sphereRestrict_apply,
    euclideanCliffordCoordinateEquiv_realize_tmul,
    euclideanCliffordCoordinateEquiv_euclideanCliffordBasis, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    scalarSphereRestrict_apply]

/-- **Stone–Weierstrass for Clifford-valued functions**: restrictions of Clifford polynomials
are dense in `C(S^{n−1}, Cl_{0,n})`, coordinatewise from `denseRange_sphereRestrictAlgHom`. -/
theorem denseRange_sphereRestrictCoord : DenseRange (sphereRestrictCoord n) := by
  rw [Metric.denseRange_iff]
  intro f ε hε
  have hcoord : ∀ S : Finset (Fin n), ∃ p : MvPolynomial (Fin n) ℝ,
      dist (⟨fun u => f u S, (continuous_apply S).comp f.continuous⟩ : C(unitSphere n, ℝ))
        (sphereRestrictAlgHom n p) < ε / 2 := fun S =>
    Metric.denseRange_iff.mp denseRange_sphereRestrictAlgHom _ _ (half_pos hε)
  choose p hp using hcoord
  refine ⟨∑ S, CliffordPolynomial.tmul (euclideanCliffordBasis n S) (p S), ?_⟩
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [ContinuousMap.dist_le (half_pos hε).le]
  intro u
  rw [dist_pi_le_iff (half_pos hε).le]
  intro T
  have h := (ContinuousMap.dist_apply_le_dist u).trans (hp T).le
  rwa [sphereRestrictCoord_sum_tmul, ← sphereRestrictAlgHom_apply]

/-- The degree-`k` Clifford-valued spherical harmonics, as continuous coordinate functions. -/
def cliffordSphericalHarmonicContinuous (n k : ℕ) :
    Submodule ℝ C(unitSphere n, EuclideanCliffordCoordinates n) :=
  (homogeneousHarmonicSubmodule n k).map (sphereRestrictCoord n)

/-- The degree-`k` spherical monogenics, as continuous coordinate functions. -/
def sphericalMonogenicContinuous (n k : ℕ) :
    Submodule ℝ C(unitSphere n, EuclideanCliffordCoordinates n) :=
  (homogeneousMonogenicSubmodule n k).map (sphereRestrictCoord n)

/-- The position images `ω M_k(ω)` of the degree-`k` spherical monogenics, as continuous
coordinate functions. -/
def sphericalMonogenicPositionContinuous (n k : ℕ) :
    Submodule ℝ C(unitSphere n, EuclideanCliffordCoordinates n) :=
  (homogeneousMonogenicPositionSubmodule n k).map (sphereRestrictCoord n)

/-- Two Clifford polynomials with the same restriction have the same continuous restriction. -/
theorem sphereRestrictCoord_eq_of_sphereRestrict_eq {P Q : CliffordPolynomial n}
    (h : sphereRestrict n P = sphereRestrict n Q) :
    sphereRestrictCoord n P = sphereRestrictCoord n Q :=
  ContinuousMap.ext fun u => by simp [h]

/-- **The Clifford-valued spherical harmonics are dense in `C(S^{n−1}, Cl_{0,n})`.**  No
hypothesis on `n`. -/
theorem iSup_cliffordSphericalHarmonicContinuous_topologicalClosure :
    (⨆ k, cliffordSphericalHarmonicContinuous n k).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top]
  refine denseRange_sphereRestrictCoord.mono ?_
  rintro _ ⟨P, rfl⟩
  obtain ⟨Q, hQ, hQP⟩ := exists_harmonic_sphereRestrict_eq P
  rw [SetLike.mem_coe, ← sphereRestrictCoord_eq_of_sphereRestrict_eq hQP]
  unfold cliffordSphericalHarmonicContinuous
  rw [← Submodule.map_iSup]
  exact Submodule.mem_map_of_mem hQ

/-- **Completeness of the spherical monogenics in `C(S^{n−1}, Cl_{0,n})`**: finite sums of
spherical monogenics `M_k` and their position images `ω M_k` are uniformly dense in the
continuous Clifford-valued functions on the sphere.  No hypothesis on `n`. -/
theorem iSup_sphericalMonogenicContinuous_topologicalClosure :
    (⨆ k, (sphericalMonogenicContinuous n k ⊔
      sphericalMonogenicPositionContinuous n k)).topologicalClosure = ⊤ := by
  rw [← Submodule.dense_iff_topologicalClosure_eq_top]
  refine denseRange_sphereRestrictCoord.mono ?_
  rintro _ ⟨P, rfl⟩
  rw [SetLike.mem_coe]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show sphereRestrictCoord 0 P = 0 from ContinuousMap.ext fun u => isEmptyElim u]
    exact zero_mem _
  obtain ⟨Q, hQ, hQP⟩ := exists_harmonic_sphereRestrict_eq P
  have hQ' := (iSup_le (homogeneousHarmonicSubmodule_le_iSup_monogenic_sup_position hn)) hQ
  rw [← sphereRestrictCoord_eq_of_sphereRestrict_eq hQP]
  unfold sphericalMonogenicContinuous sphericalMonogenicPositionContinuous
  simp only [← Submodule.map_sup, ← Submodule.map_iSup]
  exact Submodule.mem_map_of_mem hQ'

/-- Restriction of Clifford polynomials to the sphere, as classes in `L²(σ; Cl_{0,n})` (in the
monomial coordinates). -/
def sphereRestrictCoordLp (n : ℕ) :
    CliffordPolynomial n →ₗ[ℝ] Lp (EuclideanCliffordCoordinates n) 2 (sphereMeasure n) :=
  (ContinuousMap.toLp (E := EuclideanCliffordCoordinates n) 2 (sphereMeasure n) ℝ).toLinearMap
    ∘ₗ sphereRestrictCoord n

/-- The class of `sphereRestrictCoordLp P` is represented by the coordinates of the restriction
of `P`. -/
theorem sphereRestrictCoordLp_ae_eq (P : CliffordPolynomial n) :
    sphereRestrictCoordLp n P =ᵐ[sphereMeasure n] sphereCoordinates (sphereRestrict n P) :=
  ContinuousMap.coeFn_toLp (E := EuclideanCliffordCoordinates n) (𝕜 := ℝ) (sphereMeasure n) _

/-- The degree-`k` spherical monogenics in `L²(σ; Cl_{0,n})`. -/
def sphericalMonogenicLp (n k : ℕ) :
    Submodule ℝ (Lp (EuclideanCliffordCoordinates n) 2 (sphereMeasure n)) :=
  (homogeneousMonogenicSubmodule n k).map (sphereRestrictCoordLp n)

/-- The position images `ω M_k(ω)` of the degree-`k` spherical monogenics in
`L²(σ; Cl_{0,n})`. -/
def sphericalMonogenicPositionLp (n k : ℕ) :
    Submodule ℝ (Lp (EuclideanCliffordCoordinates n) 2 (sphereMeasure n)) :=
  (homogeneousMonogenicPositionSubmodule n k).map (sphereRestrictCoordLp n)

/-- **Completeness of the spherical monogenics in `L²(S^{n−1}; Cl_{0,n})`**: the (algebraic)
span of the spherical monogenics `M_k` and their position images `ω M_k`, over all degrees
`k`, is dense in `L²(σ; Cl_{0,n})`.  No hypothesis on `n`. -/
theorem iSup_sphericalMonogenicLp_topologicalClosure :
    (⨆ k, (sphericalMonogenicLp n k ⊔ sphericalMonogenicPositionLp n k)).topologicalClosure =
      ⊤ := by
  have h := topologicalClosure_map_toLp_eq_top (p := 2) ENNReal.ofNat_ne_top
    (iSup_sphericalMonogenicContinuous_topologicalClosure (n := n))
  simp only [Submodule.map_iSup, Submodule.map_sup, sphericalMonogenicContinuous,
    sphericalMonogenicPositionContinuous, ← Submodule.map_comp] at h
  exact h

end CliffordAnalysis
