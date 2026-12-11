/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module
public import ClassicalAnalysis.Sphere.EuclideanPoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pi

/-!
# The coefficients `xⱼ |x|⁻ⁿ` of the Cauchy kernel

The scalar coefficients `φⱼ(x) = xⱼ |x|⁻ⁿ` of the Cauchy kernel `E(x) = ∑ⱼ xⱼ |x|⁻ⁿ eⱼ`
(`cauchyKernelCoeff`), and their derivatives along the coordinate lines off the origin: writing
`ρ = ∑ xᵢ²`, `∂ᵢ (xⱼ ρ^a) = δᵢⱼ ρ^a + 2a xᵢ xⱼ ρ^(a−1)` (`hasDerivAt_coord_mul_rpow_update`), at
`a = −n/2` for `φⱼ` (`hasDerivAt_cauchyKernelCoeff_update`); the coordinate line through `x` in
direction `i` has velocity `eᵢ` (`hasDerivAt_update_apply`).  `EuclideanPoint n` carries the sup
norm, so `|x|` is written through `euclideanNormSq x`.  Split out of
`CliffordAnalysis/Smooth/CauchyKernel.lean` on 2026-12-02 (decision D26), where the kernel and its
monogenicity stay.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff

namespace ClassicalAnalysis

variable {n : ℕ}

/-- The scalar coefficient `xⱼ |x|⁻ⁿ` of the Cauchy kernel. -/
def cauchyKernelCoeff (n : ℕ) (j : Fin n) (x : EuclideanPoint n) : ℝ :=
  x j * euclideanNormSq x ^ (-(n : ℝ) / 2)

/-- The coordinate line through `x` in direction `i`, at parameter `x i`, has velocity `eᵢ`,
coordinatewise. -/
theorem hasDerivAt_update_apply (x : EuclideanPoint n) (i k : Fin n) :
    HasDerivAt (fun t : ℝ => Function.update x i t k) (standardBasisVector i k) (x i) :=
  hasDerivAt_pi.mp (hasDerivAt_update x i (x i)) k

/-- `∂ᵢ (yⱼ ρ^a) = δᵢⱼ ρ^a + 2a xᵢ xⱼ ρ^(a−1)` along the coordinate line through `x ≠ 0`,
`ρ = |y|²`. -/
theorem hasDerivAt_coord_mul_rpow_update {x : EuclideanPoint n} (hx : x ≠ 0) (a : ℝ)
    (i j : Fin n) :
    HasDerivAt (fun t : ℝ => Function.update x i t j * euclideanNormSq (Function.update x i t) ^ a)
      (standardBasisVector i j * euclideanNormSq x ^ a +
        x j * (2 * x i * a * euclideanNormSq x ^ (a - 1))) (x i) := by
  have hρ := (hasDerivAt_euclideanNormSq_update x i).rpow_const (p := a)
    (Or.inl (by rw [Function.update_eq_self]; exact euclideanNormSq_ne_zero hx))
  have h := (hasDerivAt_update_apply x i j).mul hρ
  simp only [Function.update_eq_self] at h
  exact h

/-- `∂ᵢ φⱼ = δᵢⱼ ρ^a + 2a xᵢ xⱼ ρ^(a−1)` along the coordinate line, `a = −n/2`. -/
theorem hasDerivAt_cauchyKernelCoeff_update {x : EuclideanPoint n} (hx : x ≠ 0) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => cauchyKernelCoeff n j (Function.update x i t))
      (standardBasisVector i j * euclideanNormSq x ^ (-(n : ℝ) / 2) +
        x j * (2 * x i * (-(n : ℝ) / 2) * euclideanNormSq x ^ (-(n : ℝ) / 2 - 1))) (x i) :=
  hasDerivAt_coord_mul_rpow_update hx _ i j

end ClassicalAnalysis
