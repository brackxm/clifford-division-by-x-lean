/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.PointSupportClasses
import DivisionByX.Kernel.HomogeneousPoint
import DivisionByX.Kernel.PredicateClosure
import DivisionByX.Powers.PowerSymmetryConditions
import DivisionByX.Signum.FirstOrder
import DivisionByX.Signum.ReversionNonvanishing
import DivisionByX.Sources.Poles
import DivisionByX.Tempered.FamilyContinuity

/-!
# The operators `d_kd_j` (Proposition 8.3)

`d_kd_jT`, the library's `dCoordD2`, collects the members of `d_kR`, `R ∈ d_jT`.

* `add_mem_dCoordD2_of_vecMulD_eq_zero` — with `R`, every `R + N`, `N` a null-solution of `x`,
  lies in `d_kd_jT`;
* `mem_dCoordD2_distT`, `dCoordD2_distT_homogeneous`, `not_subsingleton_dCoordD2_distT` —
  `d_kd_jT_λ` has a member `R''` for every `λ` and all `k`, `j`, built with no division at a pole;
  at `λ = 1 − m − 2l` it is homogeneous, and the full class is not unique there;
* `mem_dCoordD2_distU`, `dCoordD2_distU_homogeneous`, `not_subsingleton_dCoordD2_distU` — the
  same for `d_kd_jU_λ`, with `R‴`, at `λ = −m − 2l`;
* `gammaD_lmulD_sub_rmulD_distU_ne_zero`, `not_exists_signumRadial_mem_divX_lmulD_mixed`,
  `not_exists_signumRadial_mem_divX_lmulD_dCoord` — the symmetric reading gives `d_kd_jT_λ` no
  value for any `λ`, as `Γ(eₖ(−U_{λ−1}eⱼ + S)) ≠ 0` for every scalar `S` (for `k ≠ j` through
  `ΓS`, `Γ(xₖT) = xₖΓT − x(eₖT) − xₖT` (`gammaD_coordMulD`) and the scalar
  `Γ²S − (m − 2)ΓS = −Δ*S`).
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis

variable {m : ℕ}

/-- **`Γ(eⱼ(−U_λeⱼ + S)) ≠ 0`** for every `λ` and scalar `S` (`m ≥ 2`). As
`eⱼU_λeⱼ = U_λ − 2eⱼxⱼT_{λ−1}`, the argument is `−U_λ + eⱼS'` with `S' = S + 2xⱼT_{λ−1}` scalar; if
`Γ` vanished on it, `ΓS' = −(m − 1)U_λeⱼ`, which `gammaD_ne_neg_smul_rmulD_distU` excludes. -/
private theorem gammaD_lmulD_sub_rmulD_distU_ne_zero (hm : 2 ≤ m) (j : Fin m) (s : ℂ)
    {S : CliffordDist m} (hS : IsScalarD S) :
    gammaD (lmulD (cliffordE j) (-rmulD (cliffordE j) (distU m s) + S)) ≠ 0 := by
  intro h0
  set U := distU m s
  set X := coordMulD j (distT m (s - 1))
  have hX : IsScalarD X := (isScalarD_distT _).coordMulD j
  set S' := S + (2 : ℂ) • X
  have hS' : IsScalarD S' := hS.add (hX.smul 2)
  have hR : lmulD (cliffordE j) (-rmulD (cliffordE j) U + S) = -U + rmulD (cliffordE j) S' := by
    rw [map_add, map_neg, lmulD_rmulD, lmulD_cliffordE_distU j s, map_sub, map_neg,
      rmulD_cliffordE_rmulD_cliffordE, hS.lmulD_eq, map_smul,
      ← hX.lmulD_eq, map_add, map_smul, hX.lmulD_eq]
    abel
  rw [hR, map_add, map_neg, gammaD_distU, gammaD_rmulD] at h0
  have hA : gammaD S' = -((m : ℂ) - 1) • rmulD (cliffordE j) U := by
    have := congrArg (rmulD (cliffordE j)) h0
    rw [map_add, map_neg, map_smul, rmulD_cliffordE_rmulD_cliffordE, map_zero] at this
    linear_combination (norm := module) -this
  exact gammaD_ne_neg_smul_rmulD_distU hm j s hS' hA

/-- `Γ(xₖT) = xₖΓT − x(eₖT) − xₖT`. -/
private theorem gammaD_coordMulD (k : Fin m) (T : CliffordDist m) :
    gammaD (coordMulD k T) =
      coordMulD k (gammaD T) - vecMulD (lmulD (cliffordE k) T) - coordMulD k T := by
  rw [gammaD_eq, gammaD_eq, eq_add_of_sub_eq (coordMulD_diracD k T).symm, eulerD_coordMulD, map_add,
    vecMulD_coordMulD,
    map_sub, map_neg]
  abel

/-- **`Γ(eₖ(−U_λeⱼ + S)) ≠ 0` for `k ≠ j`**, every `λ` and scalar `S` (`m ≥ 2`), so `xA =
eₖ(−U_λeⱼ + S)` has no signum-radial solution. With `X = xₖT_{λ−1}`, `ΓX = −U_λeₖ − X`, and
`Γ(eₖ(−U_λeⱼ + S)) = 0` would give, after right multiplication by `eₖ`,
`ΓS = (m − 3)U_λeⱼ − 2Xeⱼeₖ`; then `Γ²S − (m − 2)ΓS = −Δ*S`, scalar, is
`(m − 1)(U_λeⱼ + 2Xeⱼeₖ)`. Reversion of this scalar gives `U_λ = xⱼT_{λ−1}eⱼ + 2Xeₖ`, and
`eₖU_λ + U_λeₖ = −2X` then forces `X = 0`, against `xₖT_{λ−1} ≠ 0`. -/
private theorem not_exists_signumRadial_mem_divX_lmulD_mixed {k j : Fin m} (hkj : k ≠ j)
    (s : ℂ) {S : CliffordDist m} (hS : IsScalarD S) :
    ¬ ∃ A ∈ divX (lmulD (cliffordE k) (-rmulD (cliffordE j) (distU m s) + S)),
      IsSignumRadialD A := by
  have hm : 2 ≤ m := by
    rcases k with ⟨a, ha⟩; rcases j with ⟨b, hb⟩; simp [Fin.ext_iff] at hkj; omega
  rintro ⟨A, hA, hs⟩
  have h0 := gammaD_lmulD_eq_zero_of_signumRadial_mem_divX hA hs
  have hk := lmulD_add_rmulD_distU (m := m) k s
  have hj := lmulD_add_rmulD_distU (m := m) j s
  set U := distU m s
  set X := coordMulD k (distT m (s - 1))
  set Y := coordMulD j (distT m (s - 1))
  have hX : IsScalarD X := (isScalarD_distT _).coordMulD k
  have hY : IsScalarD Y := (isScalarD_distT _).coordMulD j
  have hU : vecMulD (distT m (s - 1)) = U := by rw [vecMulD_distT, sub_add_cancel]
  have hGX : gammaD X = -rmulD (cliffordE k) U - X := by
    rw [gammaD_coordMulD, gammaD_eq_zero_of_isRadialD (isRadialD_distT _), map_zero,
      (isScalarD_distT _).lmulD_eq, vecMulD_rmulD, hU, zero_sub]
  have ekj : cliffordE k * cliffordE j = -(cliffordE j * cliffordE k) :=
    cliffordE_mul_comm_of_ne hkj
  have ekjk : cliffordE j * cliffordE k * cliffordE k = -cliffordE j := by
    rw [mul_assoc, cliffordE_mul_self, mul_neg_one]
  have ekjk' : cliffordE k * cliffordE j * cliffordE k = cliffordE j := by
    rw [ekj, neg_mul, mul_assoc, cliffordE_mul_self, mul_neg_one, neg_neg]
  have ejkj : cliffordE j * cliffordE k * cliffordE j = cliffordE k := by
    rw [mul_assoc, ekj, mul_neg, ← mul_assoc, cliffordE_mul_self, neg_one_mul, neg_neg]
  -- `e_kR = U e_ke_j + 2Xe_j + Se_k`
  have hkR : lmulD (cliffordE k) (-rmulD (cliffordE j) U + S) =
      -rmulD (cliffordE j * cliffordE k) U + (2 : ℂ) • rmulD (cliffordE j) X +
        rmulD (cliffordE k) S := by
    rw [map_add, map_neg, lmulD_rmulD, lmulD_cliffordE_distU k s, map_sub, map_neg, map_smul,
      rmulD_rmulD, hS.lmulD_eq, ekj, rmulD_neg]
    module
  rw [hkR, map_add, map_add, map_neg, map_smul, gammaD_rmulD, gammaD_rmulD, gammaD_rmulD,
    gammaD_distU, show distU m s = U from rfl] at h0
  -- right multiplication by `e_k`
  have hQ : gammaD S = ((m : ℂ) - 1) • rmulD (cliffordE j) U +
      (2 : ℂ) • rmulD (cliffordE j * cliffordE k) (gammaD X) := by
    have := congrArg (rmulD (cliffordE k)) h0
    simp only [map_add, map_neg, map_smul, rmulD_rmulD, map_zero] at this
    simp only [ekjk, cliffordE_mul_self, rmulD_neg, rmulD_one] at this
    linear_combination (norm := module) -this
  rw [hGX] at hQ
  simp only [map_sub, map_neg, rmulD_rmulD, ← mul_assoc, ekjk'] at hQ
  -- `ΓS = (m − 3)Ueⱼ − 2X eⱼeₖ`; then `Γ²S − (m − 2)ΓS = (m − 1)(Ueⱼ + 2X eⱼeₖ)`
  have hGQ : gammaD (gammaD S) - ((m : ℂ) - 2) • gammaD S =
      ((m : ℂ) - 1) • (rmulD (cliffordE j) U + (2 : ℂ) • rmulD (cliffordE j * cliffordE k) X) := by
    rw [hQ]
    have hGU : gammaD U = ((m : ℂ) - 1) • U := gammaD_distU _
    simp only [map_add, map_sub, map_neg, map_smul, gammaD_rmulD, hGU, hGX, rmulD_rmulD,
      ← mul_assoc, ekjk']
    module
  have hm1 : (m : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (show m ≠ 1 by omega))
  have hZ : IsScalarD (rmulD (cliffordE j) U + (2 : ℂ) • rmulD (cliffordE j * cliffordE k) X) := by
    have := (IsScalarD.gammaD_gammaD_sub hS).smul ((m : ℂ) - 1)⁻¹
    rwa [hGQ, smul_smul, inv_mul_cancel₀ hm1, one_smul] at this
  -- reversion fixes the scalar `Z`
  have hRU : revD U = U := revD_distU _
  have hrev := hZ.revD_eq
  simp only [map_add, map_smul, revD_rmulD, reverse_cliffordE, hRU, hX.revD_eq,
    CliffordAlgebra.reverse.map_mul, hX.lmulD_eq, ekj, rmulD_neg] at hrev
  -- so `U = Yeⱼ + 2Xeₖ`
  have hU2 : U = rmulD (cliffordE j) Y + (2 : ℂ) • rmulD (cliffordE k) X := by
    have := congrArg (rmulD (cliffordE j)) hrev
    rw [show lmulD (cliffordE j) U = -rmulD (cliffordE j) U - (2 : ℂ) • Y by
      linear_combination (norm := module) hj] at this
    simp only [map_add, map_sub, map_neg, map_smul, rmulD_rmulD, cliffordE_mul_self, ejkj,
      rmulD_neg, rmulD_one] at this
    linear_combination (norm := module) (1 / 2 : ℂ) • this
  -- and `eₖU + Ueₖ = −2X` gives `X = 0`
  have hX0 : X = 0 := by
    rw [hU2] at hk
    simp only [map_add, map_smul, lmulD_rmulD, hY.lmulD_eq, hX.lmulD_eq, rmulD_rmulD,
      cliffordE_mul_self, rmulD_neg, rmulD_one, ekj] at hk
    linear_combination (norm := module) (-1 / 2 : ℂ) • hk
  exact coordMulD_distT_ne_zero k (s - 1) hX0

/-- **`d_kd_jT_λ` has no symmetric value**, for all `k`, `j` and every `λ` (`m ≥ 2`): the
symmetric value of `d_jT_λ` is `R = −U_{λ−1}eⱼ + S` with `S = −xⱼT_{λ−2} + ∂ⱼT_λ` scalar, and
`xA = eₖR` has no signum-radial solution (`gammaD_lmulD_sub_rmulD_distU_ne_zero` for `k = j`,
`not_exists_signumRadial_mem_divX_lmulD_mixed` for `k ≠ j`). -/
theorem not_exists_signumRadial_mem_divX_lmulD_dCoord (hm : 2 ≤ m) (k j : Fin m) (s : ℂ) :
    ¬ ∃ A ∈ divX (lmulD (cliffordE k) (-rmulD (cliffordE j) (distU m (s - 1)) -
        coordMulD j (distT m (s - 2)) + coordDerivD j (distT m s))),
      IsSignumRadialD A := by
  have hS : IsScalarD (-coordMulD j (distT m (s - 2)) + coordDerivD j (distT m s)) :=
    (((isScalarD_distT _).coordMulD j).smul (-1)).add ((isScalarD_distT _).coordDerivD j) |>
      fun h => by rwa [neg_one_smul] at h
  rw [show -rmulD (cliffordE j) (distU m (s - 1)) - coordMulD j (distT m (s - 2)) +
      coordDerivD j (distT m s) = -rmulD (cliffordE j) (distU m (s - 1)) +
      (-coordMulD j (distT m (s - 2)) + coordDerivD j (distT m s)) by
        abel]
  rcases eq_or_ne k j with rfl | hkj
  · rintro ⟨A, hA, hs⟩
    exact gammaD_lmulD_sub_rmulD_distU_ne_zero hm k (s - 1) hS
      (gammaD_lmulD_eq_zero_of_signumRadial_mem_divX hA hs)
  · exact not_exists_signumRadial_mem_divX_lmulD_mixed hkj (s - 1) hS

/-- `R''`, the member of `d_kd_jT_σ` (`mem_dCoordD2_distT`). -/
local notation "R₂ᵀ" κ:max ι:max σ:max => ((rmulD (cliffordE κ * cliffordE ι) (distT m (σ - 2)) -
        vecMulD (lmulD (cliffordE ι) ((2 : ℂ) • coordMulD κ (distT m (σ - 4)))) -
        vecMulD (lmulD (cliffordE κ) (coordDerivD ι (distT m (σ - 2)) +
          coordMulD ι (distT m (σ - 4))))) -
        coordMulD κ (-rmulD (cliffordE ι) (distU m (σ - 3)) +
          (coordDerivD ι (distT m (σ - 2)) + coordMulD ι (distT m (σ - 4)))) +
        coordDerivD κ (-rmulD (cliffordE ι) (distU m (σ - 1)) - coordMulD ι (distT m (σ - 2)) +
          coordDerivD ι (distT m σ)))

/-- `R‴`, the member of `d_kd_jU_σ` (`mem_dCoordD2_distU`). -/
local notation "R₂ᵁ" κ:max ι:max σ:max => (rmulD (cliffordE κ * cliffordE ι) (distU m (σ - 2)) +
          coordMulD ι (-lmulD (cliffordE κ) (distT m (σ - 3)) +
            (2 : ℂ) • coordMulD κ (distU m (σ - 4))) +
          coordDerivD ι (-lmulD (cliffordE κ) (distT m (σ - 1)) +
            (2 : ℂ) • coordMulD κ (distU m (σ - 2))) +
          rmulD (cliffordE ι * cliffordE κ) (distU m (σ - 2)) +
          (2 : ℂ) • coordMulD κ (-lmulD (cliffordE ι) (distT m (σ - 3)) +
            (2 : ℂ) • coordMulD ι (distU m (σ - 4)))) -
        coordMulD κ (-rmulD (cliffordE ι) (distT m (σ - 3)) + coordDerivD ι (distU m (σ - 2)) +
          (3 : ℂ) • coordMulD ι (distU m (σ - 4))) +
        coordDerivD κ (-rmulD (cliffordE ι) (distT m (σ - 1)) + coordMulD ι (distU m (σ - 2)) +
          coordDerivD ι (distU m σ))

/-- **A member of `d_kd_jT_λ`**, for every `λ` and all `k`, `j` (`m ≥ 1`), built without
dividing at a pole. With `R = −U_{λ−1}eⱼ − xⱼT_{λ−2} + ∂ⱼT_λ ∈ d_jT_λ`,
`e_kR = U_{λ−1}e_keⱼ + eⱼ(2x_kT_{λ−2}) + e_kS`, `S = −xⱼT_{λ−2} + ∂ⱼT_λ`, so
`A = T_{λ−2}e_keⱼ − x(eⱼ·2x_kT_{λ−4}) − x(e_kΘ)` solves `xA = e_kR` and
`B = −U_{λ−3}eⱼ + Θ` solves `r²B = R`, `Θ = ∂ⱼT_{λ−2} + xⱼT_{λ−4}`
(`r²∂ⱼT = ∂ⱼ(r²T) − 2xⱼT`). -/
theorem mem_dCoordD2_distT (k j : Fin m) (s : ℂ) :
    R₂ᵀ k j s ∈ dCoordD2 k j (distT m s) := by
  have hm : 0 < m := j.pos
  obtain ⟨A, hA, -, -, B, hB, -, -, hR⟩ := distT_mem_dCoordD_symmetric j s
  have hT2 : normSqMulD (distT m (s - 4)) = distT m (s - 2) := by
    rw [normSqMulD_distT]; congr 1; ring
  have hT0 : normSqMulD (distT m (s - 2)) = distT m s := by
    rw [normSqMulD_distT]; congr 1; ring
  have hXk : IsScalarD (coordMulD k (distT m (s - 2))) := (isScalarD_distT _).coordMulD k
  refine ⟨_, ⟨A, hA, B, hB, hR⟩, (rmulD (cliffordE k * cliffordE j) (distT m (s - 2)) -
      vecMulD (lmulD (cliffordE j) ((2 : ℂ) • coordMulD k (distT m (s - 4)))) -
      vecMulD (lmulD (cliffordE k) (coordDerivD j (distT m (s - 2)) +
        coordMulD j (distT m (s - 4))))), ?_, (-rmulD (cliffordE j) (distU m (s - 3)) +
        (coordDerivD j (distT m (s - 2)) + coordMulD j (distT m (s - 4)))), ?_, rfl⟩
  · rw [mem_divX, map_sub, map_sub, vecMulD_rmulD, vecMulD_vecMulD, vecMulD_vecMulD,
      sub_neg_eq_add, sub_neg_eq_add, ← lmulD_normSqMulD, ← lmulD_normSqMulD,
      show vecMulD (distT m (s - 2)) = distU m (s - 1) by rw [vecMulD_distT]; congr 1; ring]
    simp only [map_add, map_smul, normSqMulD_coordDerivD, normSqMulD_coordMulD, hT2, hT0]
    have hkR : lmulD (cliffordE k) (-rmulD (cliffordE j) (distU m (s - 1))) =
        rmulD (cliffordE k * cliffordE j) (distU m (s - 1)) +
          (2 : ℂ) • lmulD (cliffordE j) (coordMulD k (distT m (s - 2))) := by
      rw [map_neg, lmulD_rmulD, lmulD_cliffordE_distU k (s - 1), show s - 1 - 1 = s - 2 by ring,
        map_sub, map_neg, map_smul, rmulD_rmulD, hXk.lmulD_eq]
      module
    simp only [map_sub, map_smul, hkR]
    module
  · rw [mem_divNormSq]
    simp only [map_add, map_neg, normSqMulD_rmulD, normSqMulD_distU, normSqMulD_coordDerivD,
      normSqMulD_coordMulD, hT2, hT0]
    rw [show s - 3 + 2 = s - 1 by ring]
    module

private theorem add_mem_dCoordD2_of_vecMulD_eq_zero {k j : Fin m} {T R' N : CliffordDist m}
    (hR : R' ∈ dCoordD2 k j T) (hN : vecMulD N = 0) : R' + N ∈ dCoordD2 k j T := by
  obtain ⟨R, hR, hR'⟩ := hR
  exact ⟨R, hR, add_mem_dCoordD_of_vecMulD_eq_zero hR' hN⟩

/-- **`R''` at `λ = 1 − m − 2l`** (`m ≥ 1`): the member of `mem_dCoordD2_distT` is continuous and
homogeneous of degree `λ − 2`, none of `T_λ`, `T_{λ−2}`, `T_{λ−4}`, `U_{λ−1}`, `U_{λ−3}` being at
a pole. -/
theorem dCoordD2_distT_homogeneous (k j : Fin m) (l : ℕ) :
    let s : ℂ := 1 - m - 2 * l
    let R := R₂ᵀ k j s
    R ∈ dCoordD2 k j (distT m s) ∧ IsContinuousD R ∧ IsHomogeneousD (-(m : ℂ) - 2 * l - 1) R := by
  have hm : 0 < m := j.pos
  intro s R
  have hT (t : ℂ) (a : ℤ) (h : t = s - 2 * a) := eulerD_distT_of_odd (m := m) (s := t)
    ⟨l + a - 1, by rw [h]; simp only [s]; push_cast; ring⟩
  have hU (t : ℂ) (a : ℤ) (h : t = s - 1 - 2 * a) := eulerD_distU_of_even (m := m) (s := t)
    ⟨l + a, by rw [h]; simp only [s]; push_cast; ring⟩
  have hT0 := hT s 0 (by simp)
  have hT2 := hT (s - 2) 1 (by push_cast; ring)
  have hT4 := hT (s - 4) 2 (by push_cast; ring)
  have hU1 := hU (s - 1) 0 (by simp)
  have hU3 := hU (s - 3) 1 (by push_cast; ring)
  have hTc := fun t => isContinuousD_distT hm (m := m) t
  have hUc := fun t => isContinuousD_distU hm (m := m) t
  refine ⟨mem_dCoordD2_distT k j s, ?_, ?_⟩
  · exact ((((hTc (s - 2)).rmulD (cliffordE k * cliffordE j)).sub
      (((((hTc (s - 4)).coordMulD k).smul (2 : ℂ)).lmulD (cliffordE j)).vecMulD)).sub
      (((((hTc (s - 2)).coordDerivD j).add ((hTc (s - 4)).coordMulD j)).lmulD
        (cliffordE k)).vecMulD)).sub
      ((((hUc (s - 3)).rmulD (cliffordE j)).neg.add (((hTc (s - 2)).coordDerivD j).add
        ((hTc (s - 4)).coordMulD j))).coordMulD k) |>.add
      ((((((hUc (s - 1)).rmulD (cliffordE j)).neg.sub ((hTc (s - 2)).coordMulD j)).add
        ((hTc s).coordDerivD j)).coordDerivD k))
  · rw [show -(m : ℂ) - 2 * l - 1 = s - 2 by simp only [s]; ring]
    simp only [R, IsHomogeneousD, map_add, map_sub, map_neg, map_smul, eulerD_vecMulD,
      eulerD_lmulD, eulerD_rmulD, eulerD_coordMulD, eulerD_coordDerivD, hT0, hT2, hT4, hU1, hU3]
    module

/-- **[Bra24a, §9], [Bra25, §9] for `d_kd_j` on the full class** (`m ≥ 2`): at every
`λ = 1 − m − 2l`, `d_kd_jT_λ` has two continuous members homogeneous of degree `λ − 2`, the member
of `mem_dCoordD2_distT` and the same plus `W^{2l+1}δ`. -/
theorem not_subsingleton_dCoordD2_distT (hm : 2 ≤ m) (k j : Fin m) (l : ℕ) :
    ¬ {R ∈ dCoordD2 k j (distT m (1 - m - 2 * l)) | IsContinuousD R ∧
        IsHomogeneousD (-(m : ℂ) - 2 * l - 1) R}.Subsingleton := by
  obtain ⟨h0, hc, hh⟩ := dCoordD2_distT_homogeneous (m := m) k j l
  exact not_subsingleton_of_add_vecMulD_eq_zero hm
    (fun _ _ => add_mem_dCoordD2_of_vecMulD_eq_zero) (2 * l + 1) (by push_cast; ring) h0 hc hh

/-- **A member of `d_kd_jU_λ`**, for every `λ` and all `k`, `j`, built without dividing at a
pole. With `R' = −T_{λ−1}eⱼ + xⱼU_{λ−2} + ∂ⱼU_λ ∈ d_jU_λ` and `Y^k_μ = −e_kT_{μ−1} + 2x_kU_{μ−2}`
(`xY^k_μ = e_kU_μ`), `A = U_{λ−2}(e_keⱼ + eⱼe_k) + xⱼY^k_{λ−2} + ∂ⱼY^k_λ + 2x_kY^j_{λ−2}` solves
`xA = e_kR'` (`x∂ⱼ = ∂ⱼx − eⱼ`) and `B = −T_{λ−3}eⱼ + ∂ⱼU_{λ−2} + 3xⱼU_{λ−4}` solves `r²B = R'`. -/
theorem mem_dCoordD2_distU (k j : Fin m) (s : ℂ) :
    R₂ᵁ k j s ∈ dCoordD2 k j (distU m s) := by
  refine ⟨_, distU_mem_dCoordD j s, _, ?_, _, ?_, rfl⟩
  · have hk2 := vecMulD_lmulD_distU_quot (m := m) k (s - 2)
    have hk0 := vecMulD_lmulD_distU_quot (m := m) k s
    have hj2 := vecMulD_lmulD_distU_quot (m := m) j (s - 2)
    rw [show s - 2 - 1 = s - 3 by ring, show s - 2 - 2 = s - 4 by ring] at hk2 hj2
    have hU : vecMulD (distU m (s - 2)) = -distT m (s - 1) := by
      rw [vecMulD_distU]; congr 2; ring
    have e1 := congrArg (coordMulD j) hk2
    have e2 := congrArg (coordDerivD j) hk0
    have e3 := congrArg (coordMulD k) hj2
    rw [mem_divX]
    simp only [map_add, map_neg, map_smul, vecMulD_rmulD, vecMulD_coordMulD,
      vecMulD_coordDerivD, hU, lmulD_rmulD, lmulD_coordMulD, lmulD_coordDerivD,
      rmulD_rmulD, (isScalarD_distT (m := m) (s - 1)).lmulD_eq,
      (isScalarD_distT (m := m) (s - 3)).lmulD_eq] at e1 e2 e3 ⊢
    linear_combination (norm := module) e1 + e2 + (2 : ℂ) • e3
  · rw [mem_divNormSq]
    simp only [map_add, map_neg, map_smul, normSqMulD_rmulD, normSqMulD_distT, normSqMulD_distU,
      normSqMulD_coordDerivD, normSqMulD_coordMulD]
    rw [show s - 3 + 2 = s - 1 by ring, show s - 2 + 2 = s by ring, show s - 4 + 2 = s - 2 by ring]
    module

/-- **`R‴` at `λ = −m − 2l`** (`m ≥ 1`): the member of `mem_dCoordD2_distU` is continuous and
homogeneous of degree `λ − 2`, none of `T_{λ−1}`, `T_{λ−3}`, `U_λ`, `U_{λ−2}`, `U_{λ−4}` being at
a pole. -/
theorem dCoordD2_distU_homogeneous (k j : Fin m) (l : ℕ) :
    let s : ℂ := -(m : ℂ) - 2 * l
    let R := R₂ᵁ k j s
    R ∈ dCoordD2 k j (distU m s) ∧ IsContinuousD R ∧ IsHomogeneousD (-(m : ℂ) - 2 * l - 2) R := by
  have hm : 0 < m := j.pos
  intro s R
  have hT (t : ℂ) (a : ℤ) (h : t = s - 1 - 2 * a) := eulerD_distT_of_odd (m := m) (s := t)
    ⟨l + a, by rw [h]; simp only [s]; push_cast; ring⟩
  have hU (t : ℂ) (a : ℤ) (h : t = s - 2 * a) := eulerD_distU_of_even (m := m) (s := t)
    ⟨l + a, by rw [h]; simp only [s]; push_cast; ring⟩
  have hT1 := hT (s - 1) 0 (by simp)
  have hT3 := hT (s - 3) 1 (by push_cast; ring)
  have hU0 := hU s 0 (by simp)
  have hU2 := hU (s - 2) 1 (by push_cast; ring)
  have hU4 := hU (s - 4) 2 (by push_cast; ring)
  have hTc := fun t => isContinuousD_distT hm (m := m) t
  have hUc := fun t => isContinuousD_distU hm (m := m) t
  refine ⟨mem_dCoordD2_distU k j s, ?_, ?_⟩
  · refine ((((((hUc _).rmulD _).add (((hTc _).lmulD _).neg.add (((hUc _).coordMulD k).smul _)
      |>.coordMulD j)).add ((((hTc _).lmulD _).neg.add (((hUc _).coordMulD k).smul _)).coordDerivD
      j)).add ((hUc _).rmulD _)).add (((((hTc _).lmulD _).neg.add (((hUc _).coordMulD j).smul
      _)).coordMulD k).smul _)).sub ?_ |>.add ?_
    · exact ((((hTc _).rmulD _).neg.add ((hUc _).coordDerivD j)).add
        (((hUc _).coordMulD j).smul _)).coordMulD k
    · exact ((((hTc _).rmulD _).neg.add ((hUc _).coordMulD j)).add
        ((hUc _).coordDerivD j)).coordDerivD k
  · rw [show -(m : ℂ) - 2 * l - 2 = s - 2 by simp only [s]]
    simp only [R, IsHomogeneousD, map_add, map_sub, map_neg, map_smul, eulerD_lmulD, eulerD_rmulD,
      eulerD_coordMulD, eulerD_coordDerivD, hT1, hT3, hU0, hU2, hU4]
    module

/-- **[Bra24a, §9], [Bra25, §9] for `d_kd_j` on `U_λ`, full class** (`m ≥ 2`): at every
`λ = −m − 2l`, `d_kd_jU_λ` has two continuous members homogeneous of degree `λ − 2`, the member of
`mem_dCoordD2_distU` and the same plus `W^{2l+2}δ`. -/
theorem not_subsingleton_dCoordD2_distU (hm : 2 ≤ m) (k j : Fin m) (l : ℕ) :
    ¬ {R ∈ dCoordD2 k j (distU m (-(m : ℂ) - 2 * l)) | IsContinuousD R ∧
        IsHomogeneousD (-(m : ℂ) - 2 * l - 2) R}.Subsingleton := by
  obtain ⟨h0, hc, hh⟩ := dCoordD2_distU_homogeneous (m := m) k j l
  exact not_subsingleton_of_add_vecMulD_eq_zero hm
    (fun _ _ => add_mem_dCoordD2_of_vecMulD_eq_zero) (2 * l + 2) (by push_cast; ring) h0 hc hh

end DivisionByX
