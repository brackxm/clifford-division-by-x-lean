/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.RadialFamiliesSignum
import DivisionByX.Powers.NullSolutions
import DivisionByX.Powers.PowerSymmetryConditions

/-!
# Homogeneity of `T_λ`, `U_λ` and of the radial derivatives at the poles (§7.3)

* `eulerD_distT_of_odd`, `eulerD_distU_of_even` — `T_t` is homogeneous of degree `t` at the odd
  offsets `t = −m − (2a + 1)`, `U_t` at the even offsets `t = −m − 2a`;
* `not_isHomogeneousD_add_of_defect`, `not_isHomogeneousD_of_defect`, `pole_defect_ne_zero`,
  `not_isHomogeneousD_distT_add`, `not_isHomogeneousD_distU_add` — where `T_{λ−1}`, `T_{λ−2}` or
  `U_{λ−2}` is at a pole, none of the symmetric solutions is homogeneous of the degree the sources
  assign;
* `not_isHomogeneousD_of_mem_radial_distT_distU_pole`, `add_deltaD_mem_divNormSq_divX` — at the
  poles of `T_λ`, no member of `∂_r²T_λ` or `r⁻¹∂_rT_λ` is homogeneous of the stated degree, nor at
  those of `U_λ` one of `∂_r²U_λ`, `r⁻¹∂_rU_λ`, `ω∂_rU_λ` or `∂_rU_λ`, and the symmetric members
  come with every `S + δc`, respectively `S + ∂δc` (`x`, `r²` raise the degree by one, two:
  `not_isHomogeneousD_of_mem_divX`, `not_isHomogeneousD_of_mem_divNormSq`).
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis

variable {m : ℕ}

/-- **`T_t` is homogeneous of degree `t` at the odd offsets `t = −m − (2a + 1)`**, `a ∈ ℤ`. -/
theorem eulerD_distT_of_odd {s : ℂ} (hs : ∃ a : ℤ, s = -(m : ℂ) - (2 * a + 1)) :
    eulerD (distT m s) = s • distT m s := by
  obtain ⟨a, rfl⟩ := hs
  refine eulerD_distT fun l h => ?_
  have : ((2 * a + 1 : ℤ) : ℂ) = ((2 * l : ℤ) : ℂ) := by push_cast; linear_combination -h
  have := Int.cast_injective this
  omega

/-- **`U_t` is homogeneous of degree `t` at the even offsets `t = −m − 2a`**, `a ∈ ℤ`. -/
theorem eulerD_distU_of_even {s : ℂ} (hs : ∃ a : ℤ, s = -(m : ℂ) - 2 * a) :
    eulerD (distU m s) = s • distU m s := by
  obtain ⟨a, rfl⟩ := hs
  refine eulerD_distU fun l h => ?_
  have : ((2 * a : ℤ) : ℂ) = ((2 * l - 1 : ℤ) : ℂ) := by push_cast; linear_combination -h
  have := Int.cast_injective this
  omega

/-- **A defect at the pole survives any homogeneous correction**: if `EA = μA + κP` with `P`
homogeneous of degree `μ` and `κP ≠ 0`, then no `A + D`, `D` homogeneous, is homogeneous of degree
`μ`. -/
theorem not_isHomogeneousD_add_of_defect {μ ν κ : ℂ} {A P D : CliffordDist m}
    (hA : eulerD A = μ • A + κ • P) (hP : eulerD P = μ • P) (hD : eulerD D = ν • D)
    (hκ : κ ≠ 0) (hP0 : P ≠ 0) : ¬ IsHomogeneousD μ (A + D) := by
  intro h
  rw [IsHomogeneousD, map_add, hA, hD] at h
  have e1 : κ • P + (ν - μ) • D = 0 := by linear_combination (norm := module) h
  have e2 := congrArg eulerD e1
  rw [map_add, map_smul, map_smul, hP, hD, map_zero] at e2
  have e3 : ((ν - μ) * (ν - μ)) • D = 0 := by linear_combination (norm := module) e2 - μ • e1
  have hκP : κ • P = 0 := by
    rcases eq_or_ne (ν - μ) 0 with h0 | h0
    · simpa [h0] using e1
    · rw [(smul_eq_zero.1 e3).resolve_left (mul_ne_zero h0 h0), smul_zero, add_zero] at e1
      exact e1
  exact (smul_eq_zero.1 hκP).elim hκ hP0

theorem pole_defect_ne_zero (hm : 0 < m) (l : ℕ) :
    (((-1) ^ l * (m + 2 * l) * ClassicalAnalysis.sphereArea m / cmlCoeff m l : ℝ) : ℂ) ≠ 0 ∧
      (((-1) ^ (l + 1) * ClassicalAnalysis.sphereArea m / cmlCoeff m l : ℝ) : ℂ) ≠ 0 := by
  have := ClassicalAnalysis.sphereArea_pos hm
  have := cmlCoeff_pos hm l
  constructor <;> rw [Ne, Complex.ofReal_eq_zero] <;>
    refine div_ne_zero ?_ (by positivity)
  · exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)) (by positivity)
  · exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)

/-- **`T_{−m−2l} + δc` is not homogeneous of degree `−m − 2l`** (`m ≥ 1`):
`(E + m + 2l)T_{−m−2l}` is a nonzero multiple of `∂^{2l}δ`, of degree `−m − 2l`. -/
theorem not_isHomogeneousD_distT_add (hm : 0 < m) (l : ℕ) (c : ComplexClifford m) :
    ¬ IsHomogeneousD (-(m : ℂ) - 2 * l) (distT m (-(m : ℂ) - 2 * l) + rmulD c (deltaD m)) := by
  have hT := eulerD_distT_exceptional (m := m) hm l
  rw [show -((m : ℂ) + 2 * l) = -(m : ℂ) - 2 * l by ring] at hT
  refine not_isHomogeneousD_add_of_defect hT ?_ (eulerD_rmulD_deltaD c)
    (pole_defect_ne_zero hm l).1 (diracDeltaPow_ne_zero hm _)
  rw [eulerD_diracDeltaPow]; congr 1; push_cast; ring

/-- **`U_{1−m−2l} + ∂δc` is not homogeneous of degree `1 − m − 2l` for `l ≥ 1`** (`m ≥ 1`):
`(E + m + 2l − 1)U_{1−m−2l}` is a nonzero multiple of `∂^{2l−1}δ`. -/
theorem not_isHomogeneousD_distU_add (hm : 0 < m) (l : ℕ) (c : ComplexClifford m) :
    ¬ IsHomogeneousD (1 - m - 2 * ((l : ℂ) + 1))
      (distU m (1 - m - 2 * (l + 1)) + rmulD c (diracDeltaPow m 1)) := by
  rw [show 1 - (m : ℂ) - 2 * ((l : ℂ) + 1) = -(m : ℂ) - 2 * l - 1 by ring]
  have hU := eulerD_distU_exceptional (m := m) hm l
  rw [show -((m : ℂ) + 2 * l + 1) = -(m : ℂ) - 2 * l - 1 by ring] at hU
  refine not_isHomogeneousD_add_of_defect (ν := -(m : ℂ) - 1) hU ?_ ?_
    (pole_defect_ne_zero hm l).2 (diracDeltaPow_ne_zero hm _)
  · rw [eulerD_diracDeltaPow]; congr 1; push_cast; ring
  · rw [eulerD_rmulD, eulerD_diracDeltaPow, map_smul]; congr 1; push_cast; ring

/-- A distribution with a nonzero defect `cP` is not homogeneous. -/
private theorem not_isHomogeneousD_of_defect {μ c : ℂ} {A P : CliffordDist m}
    (hA : eulerD A = μ • A + c • P) (hc : c ≠ 0) (hP : P ≠ 0) : ¬ IsHomogeneousD μ A := by
  intro h
  rw [IsHomogeneousD] at h
  have : c • P = 0 := by rw [h] at hA; linear_combination (norm := module) -hA
  exact (smul_eq_zero.1 this).elim hc hP

/-- **`r²` raises the degree by two**: no member of `[r⁻²A]` is homogeneous of degree `μ − 2` when
`A` is not homogeneous of degree `μ`. -/
private theorem not_isHomogeneousD_of_mem_divNormSq {μ : ℂ} {A S : CliffordDist m}
    (hA : ¬ IsHomogeneousD μ A) (hS : S ∈ divNormSq A) : ¬ IsHomogeneousD (μ - 2) S := by
  intro h
  have := h.normSqMulD_iterate 1
  simp only [Function.iterate_one, Nat.cast_one, mul_one, sub_add_cancel] at this
  rw [mem_divNormSq.1 hS] at this
  exact hA this

/-- **`x` raises the degree by one**. -/
private theorem not_isHomogeneousD_of_mem_divX {μ : ℂ} {A S : CliffordDist m}
    (hA : ¬ IsHomogeneousD μ A) (hS : S ∈ divX A) : ¬ IsHomogeneousD (μ - 1) S := by
  intro h
  have := h.vecMulD_iterate 1
  simp only [Function.iterate_one, Nat.cast_one, sub_add_cancel] at this
  rw [mem_divX.1 hS] at this
  exact hA this

/-- **The radial operators at the poles** (`m ≥ 1`): at `λ = −m − 2l` no member of `∂_r²T_λ` or
`r⁻¹∂_rT_λ` is homogeneous of degree `λ − 2`, and at `λ = −1 − m − 2l` no member of `∂_r²U_λ` or
`r⁻¹∂_rU_λ` is homogeneous of degree `λ − 2`, and no member of `ω∂_rU_λ = [x⁻¹(−EU_λ)]`, nor of
`[x⁻¹EU_λ]` (whose `∨`-images form `∂_rU_λ`), of degree `λ − 1`: `ET_λ`, `E(E − 1)T_λ`, `EU_λ`,
`E(E − 1)U_λ` carry the defect of `T_λ`, `U_λ` at the pole. -/
theorem not_isHomogeneousD_of_mem_radial_distT_distU_pole (hm : 0 < m) (l : ℕ) :
    (∀ S ∈ radialSecondD (distT m (-(m : ℂ) - 2 * l)),
      ¬ IsHomogeneousD (-(m : ℂ) - 2 * l - 2) S) ∧
    (∀ S ∈ radialFirstOverRD (distT m (-(m : ℂ) - 2 * l)),
      ¬ IsHomogeneousD (-(m : ℂ) - 2 * l - 2) S) ∧
    (∀ S ∈ radialSecondD (distU m (-(m : ℂ) - 2 * l - 1)),
      ¬ IsHomogeneousD (-(m : ℂ) - 2 * l - 1 - 2) S) ∧
    (∀ S ∈ radialFirstOverRD (distU m (-(m : ℂ) - 2 * l - 1)),
      ¬ IsHomogeneousD (-(m : ℂ) - 2 * l - 1 - 2) S) ∧
    (∀ S ∈ radialDiracD (distU m (-(m : ℂ) - 2 * l - 1)),
      ¬ IsHomogeneousD (-(m : ℂ) - 2 * l - 1 - 1) S) ∧
    (∀ S ∈ divX (eulerD (distU m (-(m : ℂ) - 2 * l - 1))),
      ¬ IsHomogeneousD (-(m : ℂ) - 2 * l - 1 - 1) S) := by
  obtain ⟨hκ, hκ'⟩ := pole_defect_ne_zero hm l
  set sT : ℂ := -(m : ℂ) - 2 * l
  set sU : ℂ := -(m : ℂ) - 2 * l - 1
  have hre : ∀ c : ℝ, 0 ≤ c → sT - c ≠ 0 := fun c hc h => by
    have := congrArg Complex.re h
    simp only [sT, Complex.sub_re, Complex.neg_re, Complex.natCast_re, Complex.mul_re,
      Complex.ofReal_re, Complex.zero_re] at this
    norm_num at this
    have : (0 : ℝ) < m := by exact_mod_cast hm
    nlinarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have h0 : sT ≠ 0 := by simpa using hre 0 le_rfl
  have h1 : sT - 1 ≠ 0 := by simpa using hre 1 zero_le_one
  have h1' : sU ≠ 0 := by simpa [sU, sT] using hre 1 zero_le_one
  have h2' : sU - 1 ≠ 0 := by
    have := hre 2 zero_le_two; push_cast at this
    rwa [show sT - 2 = sU - 1 by simp only [sU, sT]; ring] at this
  have hT := eulerD_distT_exceptional (m := m) hm l
  rw [show -((m : ℂ) + 2 * l) = sT by simp only [sT]; ring] at hT
  have hU := eulerD_distU_exceptional (m := m) hm l
  rw [show -((m : ℂ) + 2 * l + 1) = sU by simp only [sU]; ring] at hU
  set P := diracDeltaPow m (2 * l)
  set P' := diracDeltaPow m (2 * l + 1)
  have hP : eulerD P = sT • P := by
    rw [eulerD_diracDeltaPow]; simp only [sT]; push_cast; congr 1; ring
  have hP' : eulerD P' = sU • P' := by
    rw [eulerD_diracDeltaPow]; simp only [sU]; push_cast; congr 1; ring
  set κ := (((-1) ^ l * (m + 2 * l) * ClassicalAnalysis.sphereArea m / cmlCoeff m l : ℝ) : ℂ)
  set κ' := (((-1) ^ (l + 1) * ClassicalAnalysis.sphereArea m / cmlCoeff m l : ℝ) : ℂ)
  set T := distT m sT
  set U := distU m sU
  have hPn : P ≠ 0 := diracDeltaPow_ne_zero hm _
  have hPn' : P' ≠ 0 := diracDeltaPow_ne_zero hm _
  have nT1 : ¬ IsHomogeneousD sT (eulerD T) :=
    not_isHomogeneousD_of_defect (c := κ * sT) (P := P) (by
      rw [hT]; simp only [map_add, map_smul, hT, hP]; module) (mul_ne_zero hκ h0) hPn
  have nT2 : ¬ IsHomogeneousD sT (eulerD (eulerD T) - eulerD T) :=
    not_isHomogeneousD_of_defect (c := κ * sT * (sT - 1)) (P := P) (by
      rw [hT]; simp only [map_add, map_sub, map_smul, hT, hP]; module)
      (mul_ne_zero (mul_ne_zero hκ h0) h1) hPn
  have nU1 : ¬ IsHomogeneousD sU (eulerD U) :=
    not_isHomogeneousD_of_defect (c := κ' * sU) (P := P') (by
      rw [hU]; simp only [map_add, map_smul, hU, hP']; module) (mul_ne_zero hκ' h1') hPn'
  have nU1' : ¬ IsHomogeneousD sU (-eulerD U) :=
    not_isHomogeneousD_of_defect (c := -(κ' * sU)) (P := P') (by
      rw [hU]; simp only [map_add, map_neg, map_smul, hU, hP']; module)
      (neg_ne_zero.2 (mul_ne_zero hκ' h1')) hPn'
  have nU2 : ¬ IsHomogeneousD sU (eulerD (eulerD U) - eulerD U) :=
    not_isHomogeneousD_of_defect (c := κ' * sU * (sU - 1)) (P := P') (by
      rw [hU]; simp only [map_add, map_sub, map_smul, hU, hP']; module)
      (mul_ne_zero (mul_ne_zero hκ' h1') h2') hPn'
  exact ⟨fun S hS => not_isHomogeneousD_of_mem_divNormSq nT2 hS,
    fun S hS => not_isHomogeneousD_of_mem_divNormSq nT1 hS,
    fun S hS => not_isHomogeneousD_of_mem_divNormSq nU2 hS,
    fun S hS => not_isHomogeneousD_of_mem_divNormSq nU1 hS,
    fun S hS => not_isHomogeneousD_of_mem_divX nU1' hS,
    fun S hS => not_isHomogeneousD_of_mem_divX nU1 hS⟩

/-- **The symmetric members at the poles are not unique**: with `S`, every `S + δc` lies in
`[r⁻²A]` and `[x⁻¹A]`, and every `S + ∂δc` in `[r⁻²A]`. -/
theorem add_deltaD_mem_divNormSq_divX (A S : CliffordDist m) (c : ComplexClifford m) :
    (S ∈ divNormSq A → S + rmulD c (deltaD m) ∈ divNormSq A ∧
      S + rmulD c (diracDeltaPow m 1) ∈ divNormSq A) ∧
    (S ∈ divX A → S + rmulD c (deltaD m) ∈ divX A) := by
  refine ⟨fun hS => ⟨?_, ?_⟩, fun hS => ?_⟩
  · rw [mem_divNormSq, map_add, normSqMulD_rmulD, normSqMulD_deltaD, map_zero, add_zero]
    exact hS
  · rw [mem_divNormSq, map_add, normSqMulD_rmulD, normSqMulD_diracDeltaPow_one, map_zero,
      add_zero]
    exact hS
  · rw [mem_divX, map_add, vecMulD_rmulD, vecMulD_deltaD, map_zero, add_zero]
    exact hS

end DivisionByX
