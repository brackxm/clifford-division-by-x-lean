/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.TemperedRadialFamilies
public import DivisionByX.Kernel.PointMultiplication
import DivisionByX.Powers.NullSolutions
import DivisionByX.Tempered.FourierReading

/-!
# The Fourier reading for powers

* `eq_polynomial_of_diracD_iterate_eq_zero`, `eq_polynomial_of_lapD_iterate_eq_zero` — with
  Theorem 6.1, a tempered `U` with `∂ⁿU = 0` (`ΔⁿU = 0`) is a polynomial
  `∑_β (2πi)^{|β|} y^β c_β` with `∂_ξⁿP = 0` (`Δ_ξⁿP = 0`) for `P = ∑_β ξ^β c_β`, through the
  Fourier reading `vecMulD_iterate_eq_zero_iff_diracD_iterate_fourierD` of
  `DivisionByX.Tempered.FourierReading`.
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis

variable {m : ℕ}

/-- **A tempered `U` with `∂ⁿU = 0` is a polynomial** `∑_β (2πi)^{|β|} y^β c_β` with
`∂_ξⁿP = 0` (`m ≥ 1`). -/
theorem eq_polynomial_of_diracD_iterate_eq_zero (hm : 0 < m) (n : ℕ) {U : CliffordDist m}
    (hU : IsTemperedD U) (hd : diracD^[n] U = 0) :
    ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
      (∀ β ∉ s, c β = 0) ∧ diracXiCoeff^[n] c = 0 ∧
        U = ∑ β ∈ s, (2 * Real.pi * Complex.I) ^ (∑ j, β j) •
          rmulD (c β) (coordMulPowD β (oneD m)) :=
  eq_polynomial_of_pointD_kernel
    (fun _ hS => vecMulD_iterate_eq_zero_iff_diracD_iterate_fourierD hS n)
    (fun _ hS => (vecMulD_iterate_eq_zero_iff hm n hS).1) hU hd

/-- **A tempered `U` with `ΔⁿU = 0` is a polynomial** `∑_β (2πi)^{|β|} y^β c_β` with
`Δ_ξⁿP = 0` (`m ≥ 1`). -/
theorem eq_polynomial_of_lapD_iterate_eq_zero (hm : 0 < m) (n : ℕ) {U : CliffordDist m}
    (hU : IsTemperedD U) (hd : lapD^[n] U = 0) :
    ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
      (∀ β ∉ s, c β = 0) ∧ lapXiCoeff^[n] c = 0 ∧
        U = ∑ β ∈ s, (2 * Real.pi * Complex.I) ^ (∑ j, β j) •
          rmulD (c β) (coordMulPowD β (oneD m)) :=
  eq_polynomial_of_pointD_kernel
    (fun _ hS => normSqMulD_iterate_eq_zero_iff_lapD_iterate_fourierD hS n)
    (fun _ hS => (normSqMulD_iterate_eq_zero_iff hm n hS).1) hU hd

end DivisionByX
