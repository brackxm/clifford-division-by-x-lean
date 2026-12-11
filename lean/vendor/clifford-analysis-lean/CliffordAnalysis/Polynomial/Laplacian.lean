/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.RadiusSq

/-!
# The polynomial Laplacian and the radial commutation identity

The Laplacian is packaged as a Clifford-linear map, and commuted through one and
two position operators on a homogeneous piece.  The resulting identity
`Δ(|x|² f) = |x|² Δf + 2(2k + n) f` is the engine of the harmonic projection.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- The polynomial Laplacian as a Clifford-linear map. -/
def polynomialLaplacianLinearMap {n : ℕ} :
    CliffordPolynomial n →ₗ[EuclideanCliffordAlgebra n] CliffordPolynomial n :=
  ∑ i, (polynomialPartialDerivative i).comp (polynomialPartialDerivative i)

/-- The bundled and unbundled polynomial Laplacians agree.  Definitional: both are
`∑ i, ∂ᵢ ∂ᵢ`, and the proof only unfolds `polynomialLaplacianLinearMap` and applies
`polynomialLaplacian_eq_sum`, which is itself `rfl`.  A coercion lemma. -/
@[simp]
theorem polynomialLaplacianLinearMap_apply
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialLaplacianLinearMap f = polynomialLaplacian f := by
  classical
  simp [polynomialLaplacianLinearMap, polynomialLaplacian_eq_sum]

/-- The polynomial Laplacian is additive. -/
theorem polynomialLaplacian_add
    {n : ℕ} (f g : CliffordPolynomial n) :
    polynomialLaplacian (f + g) =
      polynomialLaplacian f + polynomialLaplacian g := by
  simpa only [polynomialLaplacianLinearMap_apply] using
    (polynomialLaplacianLinearMap (n := n)).map_add f g

/-- The polynomial Laplacian commutes with real scalar multiplication. -/
theorem polynomialLaplacian_real_smul
    {n : ℕ} (c : ℝ) (f : CliffordPolynomial n) :
    polynomialLaplacian (c • f) = c • polynomialLaplacian f := by
  calc
    polynomialLaplacian (c • f) =
        polynomialLaplacianLinearMap (c • f) := by
          exact (polynomialLaplacianLinearMap_apply (c • f)).symm
    _ = c • polynomialLaplacianLinearMap f :=
      ((polynomialLaplacianLinearMap (n := n)).restrictScalars ℝ).map_smul c f
    _ = c • polynomialLaplacian f := by
      rw [polynomialLaplacianLinearMap_apply]

/-- On a homogeneous polynomial, commuting one Dirac operator through two
position operators leaves the universal correction term `-2 X f`. -/
private theorem polynomialDirac_polynomialPosition_sq_of_homogeneous
    {n k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialDirac (polynomialPosition (polynomialPosition f)) =
      polynomialPosition (polynomialPosition (polynomialDirac f)) -
        (2 : ℕ) • polynomialPosition f := by
  have hInner :=
    polynomialDirac_polynomialPosition_anticomm_homogeneous hf
  have hInnerSolved :
      polynomialDirac (polynomialPosition f) =
        -((2 * k + n) • f) - polynomialPosition (polynomialDirac f) := by
    rw [← hInner]
    abel
  have hPositionInner :
      polynomialPosition (polynomialDirac (polynomialPosition f)) =
        -((2 * k + n) • polynomialPosition f) -
          polynomialPosition (polynomialPosition (polynomialDirac f)) := by
    calc
      polynomialPosition (polynomialDirac (polynomialPosition f)) =
          polynomialPosition
            (-((2 * k + n) • f) - polynomialPosition (polynomialDirac f)) := by
              rw [hInnerSolved]
      _ = -((2 * k + n) • polynomialPosition f) -
          polynomialPosition (polynomialPosition (polynomialDirac f)) := by
            change
              polynomialPositionLinearMap
                  (-((2 * k + n) • f) -
                    polynomialPositionLinearMap (polynomialDirac f)) =
                -((2 * k + n) • polynomialPositionLinearMap f) -
                  polynomialPositionLinearMap
                    (polynomialPositionLinearMap (polynomialDirac f))
            rw [map_sub, map_neg, map_nsmul]
  have hOuter :=
    polynomialDirac_polynomialPosition_anticomm_homogeneous
      (polynomialPosition_mem_homogeneous hf)
  have hCoefficient :
      2 * (k + 1) + n = (2 * k + n) + 2 := by
    omega
  rw [hPositionInner, hCoefficient] at hOuter
  have hAdd :
      ((2 * k + n) + 2) • polynomialPosition f =
        (2 * k + n) • polynomialPosition f +
          (2 : ℕ) • polynomialPosition f := by
    exact add_nsmul (polynomialPosition f) (2 * k + n) 2
  rw [hAdd] at hOuter
  change
    polynomialDirac (polynomialPosition (polynomialPosition f)) +
        (-((2 * k + n) • polynomialPosition f) -
          polynomialPosition (polynomialPosition (polynomialDirac f))) =
      -((2 * k + n) • polynomialPosition f +
        (2 : ℕ) • polynomialPosition f) at hOuter
  calc
    polynomialDirac (polynomialPosition (polynomialPosition f)) =
        polynomialDirac (polynomialPosition (polynomialPosition f)) +
            (-((2 * k + n) • polynomialPosition f) -
              polynomialPosition (polynomialPosition (polynomialDirac f))) +
          (2 * k + n) • polynomialPosition f +
          polynomialPosition (polynomialPosition (polynomialDirac f)) := by
            abel
    _ = -((2 * k + n) • polynomialPosition f +
            (2 : ℕ) • polynomialPosition f) +
          (2 * k + n) • polynomialPosition f +
          polynomialPosition (polynomialPosition (polynomialDirac f)) := by
            rw [hOuter]
    _ = polynomialPosition (polynomialPosition (polynomialDirac f)) -
          (2 : ℕ) • polynomialPosition f := by
            abel

/-- The square of the Dirac operator commuted through two position operators. -/
private theorem polynomialDirac_sq_polynomialPosition_sq_of_homogeneous
    {n k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialDirac
        (polynomialDirac (polynomialPosition (polynomialPosition f))) =
      polynomialPosition
          (polynomialPosition (polynomialDirac (polynomialDirac f))) +
        (2 : ℕ) • ((2 * k + n) • f) := by
  have hFirst := polynomialDirac_polynomialPosition_sq_of_homogeneous hf
  have hMapped :=
    congrArg (polynomialDirac (n := n)) hFirst
  have hMapped' :
      polynomialDirac
          (polynomialDirac (polynomialPosition (polynomialPosition f))) =
        polynomialDirac
            (polynomialPosition (polynomialPosition (polynomialDirac f))) -
          (2 : ℕ) • polynomialDirac (polynomialPosition f) := by
    calc
      polynomialDirac
          (polynomialDirac (polynomialPosition (polynomialPosition f))) =
          polynomialDirac
            (polynomialPosition (polynomialPosition (polynomialDirac f)) -
              (2 : ℕ) • polynomialPosition f) := hMapped
      _ = polynomialDirac
            (polynomialPosition (polynomialPosition (polynomialDirac f))) -
          (2 : ℕ) • polynomialDirac (polynomialPosition f) := by
            calc
              polynomialDirac
                  (polynomialPosition (polynomialPosition (polynomialDirac f)) -
                    (2 : ℕ) • polynomialPosition f) =
                polynomialDiracLinearMap
                  (polynomialPosition (polynomialPosition (polynomialDirac f)) -
                    (2 : ℕ) • polynomialPosition f) := by
                      exact (polynomialDiracLinearMap_apply _).symm
              _ = polynomialDiracLinearMap
                    (polynomialPosition (polynomialPosition (polynomialDirac f))) -
                  polynomialDiracLinearMap
                    ((2 : ℕ) • polynomialPosition f) := by
                      rw [map_sub]
              _ = polynomialDirac
                    (polynomialPosition (polynomialPosition (polynomialDirac f))) -
                  (2 : ℕ) • polynomialDirac (polynomialPosition f) := by
                      rw [map_nsmul, polynomialDiracLinearMap_apply,
                        polynomialDiracLinearMap_apply]
  have hfDirac :=
    polynomialDirac_mem_homogeneous (k := k) hf
  have hFirstDirac :=
    polynomialDirac_polynomialPosition_sq_of_homogeneous hfDirac
  have hInner :=
    polynomialDirac_polynomialPosition_anticomm_homogeneous hf
  have hInnerSolved :
      polynomialDirac (polynomialPosition f) =
        -((2 * k + n) • f) - polynomialPosition (polynomialDirac f) := by
    rw [← hInner]
    abel
  rw [hMapped', hFirstDirac, hInnerSolved]
  abel

/-- The radial Laplacian identity on a degree-`k` homogeneous polynomial:
`Δ (|x|² f) = |x|² Δ f + 2 (2k+n) f`. -/
theorem polynomialLaplacian_radiusSq_of_homogeneous
    {n k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialLaplacian (polynomialRadiusSq f) =
      polynomialRadiusSq (polynomialLaplacian f) +
        (2 : ℕ) • ((2 * k + n) • f) := by
  have hsq :=
    polynomialDirac_sq_polynomialPosition_sq_of_homogeneous hf
  rw [polynomialDirac_sq (polynomialPosition (polynomialPosition f)),
      polynomialDirac_sq f] at hsq
  have hPositionNeg :
      polynomialPosition
          (polynomialPosition (-polynomialLaplacian f)) =
        -polynomialPosition
          (polynomialPosition (polynomialLaplacian f)) := by
    change
      polynomialPositionLinearMap
          (polynomialPositionLinearMap (-polynomialLaplacian f)) =
        -polynomialPositionLinearMap
          (polynomialPositionLinearMap (polynomialLaplacian f))
    rw [map_neg, map_neg]
  rw [hPositionNeg] at hsq
  calc
    polynomialLaplacian (polynomialRadiusSq f) =
        -polynomialLaplacian
          (polynomialPosition (polynomialPosition f)) := by
            rw [polynomialRadiusSq_apply]
            calc
              polynomialLaplacian
                  (-polynomialPosition (polynomialPosition f)) =
                polynomialLaplacianLinearMap
                  (-polynomialPosition (polynomialPosition f)) := by
                    exact (polynomialLaplacianLinearMap_apply _).symm
              _ = -polynomialLaplacianLinearMap
                    (polynomialPosition (polynomialPosition f)) := by
                      rw [map_neg]
              _ = -polynomialLaplacian
                    (polynomialPosition (polynomialPosition f)) := by
                      rw [polynomialLaplacianLinearMap_apply]
    _ = -polynomialPosition
          (polynomialPosition (polynomialLaplacian f)) +
        (2 : ℕ) • ((2 * k + n) • f) := hsq
    _ = polynomialRadiusSq (polynomialLaplacian f) +
        (2 : ℕ) • ((2 * k + n) • f) := by
          rw [polynomialRadiusSq_apply]

end CliffordAnalysis
