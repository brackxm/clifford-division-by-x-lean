/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.TemperedRadialFamilies
import CliffordAnalysis.Distribution.SignumFourierTransform

/-!
# [Bra24b, Proposition 3], corrected

* `signumFourierD_image_radialDerivD` — `G` maps the tempered members of `∂_rT` onto the
  `ξF[S]` with `S` a tempered solution of `xS = ET` (`ξF[S]` is `(F[S])^∨`);
* `signumFourierD_vee_add_kerVecMulWitness` — the member coming from `S + e₁∂₂δ + e₂∂₁δ` is
  `ξF[S] + 2πi ξ(e₁y₂ + e₂y₁)`.
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis ClassicalAnalysis

variable {m : ℕ}

/-- **`G[∂_rT]`, exactly**: the signumFourier transforms of the tempered members of the class
`∂_rT = [x⁻¹ET]^∨` are the `(F[S])^∨ = ξF[S]` for the tempered solutions `S` of `xS = ET`. -/
theorem signumFourierD_image_radialDerivD (T : CliffordDist m) :
    signumFourierD '' {R ∈ radialDerivD T | IsTemperedS R} =
      (fun S => vee (fourierD S)) '' {S ∈ divX (eulerD T) | IsTemperedD S} := by
  ext U
  constructor
  · rintro ⟨R, ⟨⟨S, hS, rfl⟩, hRt⟩, rfl⟩
    exact ⟨S, ⟨hS, by simpa [IsTemperedS, wedge_vee] using hRt⟩, (signumFourierD_vee S).symm⟩
  · rintro ⟨S, ⟨hS, hSt⟩, rfl⟩
    exact ⟨vee S, ⟨⟨S, hS, rfl⟩, isTemperedS_vee hSt⟩, signumFourierD_vee S⟩

/-- **The image of `S + e_i∂_jδ + e_j∂_iδ`**: for tempered `S`,
`G[(S + e_i∂_jδ + e_j∂_iδ)^∨] = ξF[S] + 2πi ξ(e_i y_j + e_j y_i)`. -/
theorem signumFourierD_vee_add_kerVecMulWitness {S : CliffordDist m} (hS : IsTemperedD S)
    (i j : Fin m) :
    signumFourierD (vee (S + kerVecMulWitness i j)) =
      vee (fourierD S) + (2 * Real.pi * Complex.I) •
        vee (lmulD (cliffordE i) (coordMulD j (oneD m)) +
          lmulD (cliffordE j) (coordMulD i (oneD m))) := by
  have hj := isTemperedD_deltaD.coordDerivD (m := m) j
  have hi := isTemperedD_deltaD.coordDerivD (m := m) i
  rw [signumFourierD_vee, fourierD_add hS (isTemperedD_kerVecMulWitness i j), kerVecMulWitness,
    fourierD_add (hj.lmulD _) (hi.lmulD _), fourierD_lmulD hj, fourierD_lmulD hi,
    fourierD_coordDerivD isTemperedD_deltaD, fourierD_coordDerivD isTemperedD_deltaD,
    fourierD_deltaD, map_add, map_smul, map_smul, ← smul_add, ← map_smul vee, ← map_add]

end DivisionByX
