/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.PointSupportClasses
import DivisionByX.Kernel.HomogeneousPoint
import DivisionByX.Tempered.FamilyContinuity

/-!
# The symmetric null-solutions and the symmetric solutions of the families (Lemma 7.2)

* `exists_eq_rmulD_deltaD_of_vecMulD_eq_zero_of_eulerD` — a continuous null-solution of `x`
  homogeneous of degree `−m` is some `δc`;
* `vecMulD_eq_zero_and_isRadialD_iff`, `normSqMulD_eq_zero_and_isRadialD_iff` — the radial
  null-solutions of `x` and (`m ≥ 2`) of `r²` are the `δc`, without a homogeneity hypothesis;
* `normSqMulD_eq_zero_and_isSignumRadialD_iff` — the signum-radial null-solutions of `r²`
  (`m ≥ 2`) are the `∂δc`;
* `symmetric_solutions_eq_of_kernel`, `radial_mem_divX_distU`, `radial_mem_divNormSq_distT`,
  `signumRadial_mem_divNormSq_distU` — so for every `λ` the radial solutions of `xS = U_λ` are the
  `T_{λ−1} + δc`, and (`m ≥ 2`) those of `r²S = T_λ` the `T_{λ−2} + δc` and the signum-radial
  solutions of `r²S = U_λ` the `U_{λ−2} + ∂δc`;
* `coordMulD_diracDeltaPow_one_ne_zero` — `xⱼ∂δ ≠ 0`;
* `zStarD_distT_and_lapBeltramiD_distU` — `Z*T_λ = −(m − 1)T_λ`, `Δ*U_λ = −(m − 1)U_λ`.
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis

variable {m : ℕ}

/-- A continuous null-solution of `x` homogeneous of degree `−m` is some `δc`: it is one of `r²`
(`CliffordAnalysis.eq_rmulD_deltaD_of_normSqMulD_eq_zero_of_eulerD`). -/
private theorem exists_eq_rmulD_deltaD_of_vecMulD_eq_zero_of_eulerD {D : CliffordDist m}
    (hc : IsContinuousD D) (hx : vecMulD D = 0) (hE : eulerD D = -(m : ℂ) • D) :
    ∃ c : ComplexClifford m, D = rmulD c (deltaD m) :=
  ⟨_, eq_rmulD_deltaD_of_normSqMulD_eq_zero_of_eulerD hc
    (normSqMulD_eq_zero_of_vecMulD_eq_zero hx) hE⟩

/-- **The radial null-solutions of `x` are the `δc`**: a radial null-solution of `x` is
homogeneous of degree `−m` (`eulerD_eq_of_isRadialD_of_vecMulD_eq_zero`), hence some `δc`. -/
theorem vecMulD_eq_zero_and_isRadialD_iff {D : CliffordDist m}
    (hc : IsContinuousD D) :
    (vecMulD D = 0 ∧ IsRadialD D) ↔ ∃ c : ComplexClifford m, D = rmulD c (deltaD m) := by
  constructor
  · rintro ⟨hx, hR⟩
    exact exists_eq_rmulD_deltaD_of_vecMulD_eq_zero_of_eulerD hc hx
      (eulerD_eq_of_isRadialD_of_vecMulD_eq_zero hR hx)
  · rintro ⟨c, rfl⟩
    exact ⟨by rw [vecMulD_rmulD, vecMulD_deltaD, map_zero], isRadialD_rmulD_deltaD c⟩

/-- **The symmetric solutions are one plus the symmetric null-solutions**: for a property `P`
closed under sums and differences whose continuous null-solutions of `L` are the `G c`, the
continuous `P`-solutions of `LS = T` are the `S₀ + G c`, for one of them `S₀`. -/
private theorem symmetric_solutions_eq_of_kernel {L : CliffordDist m →ₗ[ℂ] CliffordDist m}
    {P : CliffordDist m → Prop} {G : ComplexClifford m → CliffordDist m}
    (hsub : ∀ A B, P A → P B → P (A - B)) (hadd : ∀ A B, P A → P B → P (A + B))
    (hker : ∀ D, IsContinuousD D → (L D = 0 ∧ P D ↔ ∃ c, D = G c))
    (hG : ∀ c, IsContinuousD (G c)) {T S₀ : CliffordDist m} (h₀ : L S₀ = T)
    (hc₀ : IsContinuousD S₀) (hP₀ : P S₀) :
    {S | L S = T ∧ IsContinuousD S ∧ P S} = {S | ∃ c, S = S₀ + G c} := by
  ext S
  constructor
  · rintro ⟨hS, hc, hP⟩
    obtain ⟨c, hD⟩ := (hker _ (hc.sub hc₀)).1
      ⟨by rw [map_sub, hS, h₀, sub_self], hsub _ _ hP hP₀⟩
    exact ⟨c, by rw [← hD]; abel⟩
  · rintro ⟨c, rfl⟩
    obtain ⟨hx, hP⟩ := (hker _ (hG c)).2 ⟨c, rfl⟩
    exact ⟨by rw [map_add, h₀, hx, add_zero], hc₀.add (hG c), hadd _ _ hP₀ hP⟩

/-- **The radial solutions of `xS = U_λ` are the `T_{λ−1} + δc`** (`m ≥ 1`), for every `λ`. -/
theorem radial_mem_divX_distU (hm : 0 < m) (s : ℂ) :
    {S ∈ divX (distU m s) | IsContinuousD S ∧ IsRadialD S} =
      {S | ∃ c : ComplexClifford m, S = distT m (s - 1) + rmulD c (deltaD m)} :=
  symmetric_solutions_eq_of_kernel (fun _ _ hA hB => hA.sub hB)
    (fun _ _ hA hB j k => by rw [map_add, hA j k, hB j k, add_zero])
    (fun _ hD => vecMulD_eq_zero_and_isRadialD_iff hD) (fun c => isContinuousD_deltaD.rmulD c)
    (by rw [vecMulD_distT, sub_add_cancel]) (isContinuousD_distT hm _) (isRadialD_distT _)

/-- **The radial null-solutions of `r²` are the `δc`** (`m ≥ 2`): with `r²D = 0` and `ΓD = 0`,
`Δ(r²D) = r²ΔD + 4ED + 2mD` and `r²ΔD = E²D + (m − 2)ED + Δ*D` give `(E + 2)(E + m)D = 0`, which
on `D = P(∇)δ` multiplies `c_β` by `(2 − m − |β|)(−|β|)`. -/
theorem normSqMulD_eq_zero_and_isRadialD_iff (hm : 2 ≤ m) {D : CliffordDist m}
    (hc : IsContinuousD D) :
    (normSqMulD D = 0 ∧ IsRadialD D) ↔ ∃ c : ComplexClifford m, D = rmulD c (deltaD m) := by
  constructor
  · rintro ⟨hr, hR⟩
    have hΓ := gammaD_eq_zero_of_isRadialD hR
    have h1 := lapD_normSqMulD D
    rw [hr, map_zero, normSqMulD_lapD, lapBeltramiD_apply, hΓ, map_zero, smul_zero,
      sub_zero, add_zero] at h1
    obtain ⟨s, c, hcs, -, rfl⟩ := (normSqMulD_eq_zero_iff hc).1 hr
    have key : eulerD (eulerD (pointD s c) - (-(m : ℂ)) • pointD s c) -
        (-2 : ℂ) • (eulerD (pointD s c) - (-(m : ℂ)) • pointD s c) = 0 := by
      rw [map_sub, map_smul]
      linear_combination (norm := module) -h1
    rw [eulerD_sub_smul_pointD, eulerD_sub_smul_pointD,
      pointD_eq_zero_iff (fun β hβ => by simp [hcs β hβ])] at key
    refine ⟨_, eq_rmulD_deltaD_of_normSqMulD_eq_zero_of_eulerD hc hr
      ((eulerD_pointD_eq_smul_iff hcs _).2 fun β hβ => ?_)⟩
    have hk := congrFun key β
    simp only [smul_smul, Pi.zero_apply, smul_eq_zero] at hk
    rcases mul_eq_zero.1 (hk.resolve_right hβ) with h | h
    · have : ((m + ∑ j, β j : ℕ) : ℂ) = 2 := by push_cast; linear_combination -h
      have := Nat.cast_inj.1 (this.trans (by norm_num : (2 : ℂ) = ((2 : ℕ) : ℂ)))
      have : ((∑ j, β j : ℕ) : ℂ) = 0 := by rw [show ∑ j, β j = 0 by omega, Nat.cast_zero]
      push_cast at this
      linear_combination this
    · linear_combination -h
  · rintro ⟨c, rfl⟩
    exact ⟨by rw [normSqMulD_rmulD, normSqMulD_deltaD, map_zero], isRadialD_rmulD_deltaD c⟩

/-- **The radial solutions of `r²S = T_λ` are the `T_{λ−2} + δc`** (`m ≥ 2`). -/
theorem radial_mem_divNormSq_distT (hm : 2 ≤ m) (s : ℂ) :
    {S ∈ divNormSq (distT m s) | IsContinuousD S ∧ IsRadialD S} =
      {S | ∃ c : ComplexClifford m, S = distT m (s - 2) + rmulD c (deltaD m)} :=
  symmetric_solutions_eq_of_kernel (fun _ _ hA hB => hA.sub hB)
    (fun _ _ hA hB j k => by rw [map_add, hA j k, hB j k, add_zero])
    (fun _ hD => normSqMulD_eq_zero_and_isRadialD_iff hm hD)
    (fun c => isContinuousD_deltaD.rmulD c) (by rw [normSqMulD_distT, sub_add_cancel])
    (isContinuousD_distT (by omega) _) (isRadialD_distT _)

/-- **`xⱼ∂δ ≠ 0`** (`xⱼ∂δ = −eⱼδ`, `CliffordAnalysis.coordMulD_diracDeltaPow_one`): the components
`−xⱼ` separate `U_{λ−2}` from `U_{λ−2} + ∂δ`. -/
theorem coordMulD_diracDeltaPow_one_ne_zero (j : Fin m) :
    coordMulD j (diracDeltaPow m 1) ≠ 0 := by
  rw [coordMulD_diracDeltaPow_one, neg_ne_zero]
  exact fun h => deltaD_ne_zero (eq_zero_of_lmulD_cliffordE_eq_zero h)

/-- **The signum-radial null-solutions of `r²` are the `∂δc`** (`m ≥ 2`): with `r²D = 0` and
`ΓD = (m − 1)D`, the identities of `normSqMulD_eq_zero_and_isRadialD_iff` give
`(E + 1)(E + m + 1)D = 0`, so `ED = −(m + 1)D`; then `∂(xD) = −ED + ΓD − mD = mD`, and `xD` is a
null-solution of `x` homogeneous of degree `−m`, some `δa`. -/
theorem normSqMulD_eq_zero_and_isSignumRadialD_iff (hm : 2 ≤ m) {D : CliffordDist m}
    (hc : IsContinuousD D) :
    (normSqMulD D = 0 ∧ IsSignumRadialD D) ↔
      ∃ a : ComplexClifford m, D = rmulD a (diracDeltaPow m 1) := by
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  constructor
  · rintro ⟨hr, hΓ⟩
    have hE : eulerD D = (-(m : ℂ) - 1) • D := by
      have h1 := lapD_normSqMulD D
      rw [hr, map_zero, normSqMulD_lapD, lapBeltramiD_apply, hΓ, map_smul, hΓ] at h1
      obtain ⟨s, c, hcs, -, rfl⟩ := (normSqMulD_eq_zero_iff hc).1 hr
      have key : eulerD (eulerD (pointD s c) - (-(m : ℂ) - 1) • pointD s c) -
          (-1 : ℂ) • (eulerD (pointD s c) - (-(m : ℂ) - 1) • pointD s c) = 0 := by
        rw [map_sub, map_smul]
        linear_combination (norm := module) -h1
      rw [eulerD_sub_smul_pointD, eulerD_sub_smul_pointD,
        pointD_eq_zero_iff (fun β hβ => by simp [hcs β hβ])] at key
      refine (eulerD_pointD_eq_smul_iff hcs _).2 fun β hβ => ?_
      have hk := congrFun key β
      simp only [smul_smul, Pi.zero_apply, smul_eq_zero] at hk
      rcases mul_eq_zero.1 (hk.resolve_right hβ) with h | h
      · exfalso
        have : ((m + ∑ j, β j : ℕ) : ℂ) = 1 := by push_cast; linear_combination -h
        have := Nat.cast_inj.1 (this.trans Nat.cast_one.symm)
        omega
      · linear_combination -h
    have hx : vecMulD (vecMulD D) = 0 := by rw [vecMulD_vecMulD, hr, neg_zero]
    have hxE : eulerD (vecMulD D) = -(m : ℂ) • vecMulD D := by
      rw [eulerD_vecMulD, hE, map_smul]; module
    obtain ⟨a, ha⟩ := exists_eq_rmulD_deltaD_of_vecMulD_eq_zero_of_eulerD hc.vecMulD hx hxE
    have hD : diracD (vecMulD D) = (m : ℂ) • D := by
      rw [diracD_vecMulD, hE, hΓ]; module
    refine ⟨(1 / (m : ℂ)) • a, ?_⟩
    rw [ha, diracD_rmulD] at hD
    have : D = (1 / (m : ℂ)) • rmulD a (diracDeltaPow m 1) := by
      rw [diracDeltaPow_succ, diracDeltaPow_zero, hD, smul_smul,
        one_div_mul_cancel hm0, one_smul]
    rw [this]
    ext φ; simp
  · rintro ⟨a, rfl⟩
    refine ⟨by rw [normSqMulD_rmulD, normSqMulD_diracDeltaPow_one, map_zero], ?_⟩
    rw [IsSignumRadialD, gammaD_rmulD, isSignumRadialD_diracDeltaPow_one, map_smul]

/-- **The signum-radial solutions of `r²S = U_λ` are the `U_{λ−2} + ∂δc`** (`m ≥ 2`). -/
theorem signumRadial_mem_divNormSq_distU (hm : 2 ≤ m) (s : ℂ) :
    {S ∈ divNormSq (distU m s) | IsContinuousD S ∧ IsSignumRadialD S} =
      {S | ∃ c : ComplexClifford m, S = distU m (s - 2) + rmulD c (diracDeltaPow m 1)} :=
  symmetric_solutions_eq_of_kernel (fun _ _ hA hB => hA.sub hB)
    (fun _ _ hA hB => by rw [IsSignumRadialD, map_add, hA, hB, smul_add])
    (fun _ hD => normSqMulD_eq_zero_and_isSignumRadialD_iff hm hD)
    (fun c => (isContinuousD_diracDeltaPow 1).rmulD c) (by rw [normSqMulD_distU, sub_add_cancel])
    (isContinuousD_distU (by omega) _) (gammaD_distU _)

/-- **`Z*T_λ = −(m − 1)T_λ` and `Δ*U_λ = −(m − 1)U_λ`**, for every `λ`: so
`[r⁻²Z*T_λ] = −(m − 1)[r⁻²T_λ]` and `[r⁻²Δ*U_λ] = −(m − 1)[r⁻²U_λ]`. -/
theorem zStarD_distT_and_lapBeltramiD_distU (s : ℂ) :
    zStarD (distT m s) = -((m : ℂ) - 1) • distT m s ∧
      lapBeltramiD (distU m s) = -((m : ℂ) - 1) • distU m s := by
  refine ⟨by rw [zStarD_apply, gammaD_distT, map_zero]; module, ?_⟩
  rw [lapBeltramiD_apply, gammaD_distU, map_smul, gammaD_distU, smul_smul]
  module

end DivisionByX
