/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import DivisionByX.Kernel.HomogeneousPoint
import DivisionByX.Sources.PrintedClaims

/-!
# The printed operator uniqueness refuted at `δ`, among continuous members

[Bra24a, §6 (ii), (iii)] claim that for `T` homogeneous of degree `k ≠ −m + 1` (resp.
`k ≠ −m + 1, −m + 2`) the actions of the operators defined by a division by `x` (resp. `r²`)
are uniquely determined. At `T = δ`, homogeneous of degree `−m`, each of these classes has two
distinct continuous members homogeneous of degree `−m − 1` (resp. `−m − 2`) (`i ≠ j`,
`N₀ = eᵢ∂ⱼδ + eⱼ∂ᵢδ`). The classes are of the first kind, `[x⁻¹(cδ)]` or `[r⁻²(cδ)]` for a
constant `c` (`divX_smul_deltaD_members`, `divNormSq_smul_deltaD_members` in
`DivisionByX.Sources.PrintedClaims`: `a∂δ`, `a∂δ + N₀` solve `xS = amδ`; `a∂²δ`,
`a∂²δ + ∂ᵢ∂ⱼδ` solve `r²S = −2maδ`), among them `Dδ = [x⁻¹(−E + Γ − (m − 1))δ]`, a translate of
`[x⁻¹(−2E − (m − 1))δ]`, or their images under `∨` (`∂_rδ`, `r⁻¹δ`); `Zδ` is not of the first
kind, but contains `R + N` for every member `R` and every null-solution `N` of `x`:

* §6 (ii): `radialDiracD_deltaD_members` (`(ω∂_r)δ`: `∂δ`, `∂δ + N₀`),
  `angularDiracD_deltaD_members` (`(r⁻¹∂_ω)δ`: `0`, `N₀`), `signumDiracD_deltaD_members` (`Dδ`:
  `(1/m)∂δ`, `(1/m)∂δ + N₀`), `angularDiracPartnerD_deltaD_members`
  (`(−r⁻¹∂_ω + (m − 1)r⁻¹ω)δ`: `−((m − 1)/m)∂δ`, `… + N₀`), and the signum-valued
  `radialDerivD_deltaD_members` (`∂_rδ`: `(−∂δ)^∨`, `(−∂δ + N₀)^∨`), `radialDivD_deltaD_members`
  (`r⁻¹δ`: `((1/m)∂δ)^∨`, `((1/m)∂δ + N₀)^∨`), with continuity read off `ˢU^∧` and homogeneity
  `IsHomogeneousS`;
* §6 (iii): `radialSecondD_deltaD_members` (`∂_r²δ`: `−((m + 1)/2)∂²δ`),
  `radialFirstOverRD_deltaD_members` (`r⁻¹∂_rδ`: `(1/2)∂²δ`), `lapBeltramiOverR2D_deltaD_members`
  (`r⁻²Δ*δ`: `0`, `∂ᵢ∂ⱼδ`), `zStarOverR2D_deltaD_members` (`r⁻²Z*δ`: `((m − 1)/2m)∂²δ`), each
  also `+ ∂ᵢ∂ⱼδ`; `signumLapD_deltaD_members` (`Zδ`: `((m + 1)/2m)Δδ` and
  `((m + 1)/2m)Δδ + N₂`), with `N₂ = W²δ eᵢ = eᵢ(∂ᵢ² − ∂ⱼ²)δ − 2eⱼ∂ᵢ∂ⱼδ`
  (`kerVecMulWitnessTwo`, `W = fueterStepD i j`) a continuous null-solution of `x` homogeneous of
  degree `−m − 2`.
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis ClassicalAnalysis

variable {m : ℕ}

/-! ## [Bra24a, §6 (ii)]: the operators defined by a division by `x` -/

/-- **`(ω∂_r)δ = [−x⁻¹Eδ]`**: `∂δ` and `∂δ + N₀`. -/
theorem radialDiracD_deltaD_members {i j : Fin m} (hij : i ≠ j) :
    diracDeltaPow m 1 ∈
        {S ∈ radialDiracD (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      diracDeltaPow m 1 + kerVecMulWitness i j ∈
        {S ∈ radialDiracD (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      diracDeltaPow m 1 ≠ diracDeltaPow m 1 + kerVecMulWitness i j := by
  have h : -eulerD (deltaD m) = ((1 : ℂ) * m) • deltaD m := by
    rw [eulerD_deltaD, one_mul, neg_smul, neg_neg]
  rw [radialDiracD, h]
  simpa only [one_smul] using divX_smul_deltaD_members 1 hij

/-- **`(r⁻¹∂_ω)δ = [−x⁻¹Γδ]`**: `0` and `N₀`. -/
theorem angularDiracD_deltaD_members {i j : Fin m} (hij : i ≠ j) :
    (0 : CliffordDist m) ∈
        {S ∈ angularDiracD (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      kerVecMulWitness i j ∈
        {S ∈ angularDiracD (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      (0 : CliffordDist m) ≠ kerVecMulWitness i j := by
  have h : -gammaD (deltaD m) = ((0 : ℂ) * m) • deltaD m := by
    rw [gammaD_deltaD, neg_zero, zero_mul, zero_smul]
  rw [angularDiracD, h]
  simpa only [zero_smul, zero_add] using divX_smul_deltaD_members 0 hij

/-- **`Dδ = [x⁻¹(−E + Γ − (m − 1))δ]`**: `(1/m)∂δ` and `(1/m)∂δ + N₀`. -/
theorem signumDiracD_deltaD_members {i j : Fin m} (hij : i ≠ j) :
    (1 / (m : ℂ)) • diracDeltaPow m 1 ∈
        {S ∈ signumDiracD (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      (1 / (m : ℂ)) • diracDeltaPow m 1 + kerVecMulWitness i j ∈
        {S ∈ signumDiracD (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      (1 / (m : ℂ)) • diracDeltaPow m 1 ≠ (1 / (m : ℂ)) • diracDeltaPow m 1 +
        kerVecMulWitness i j := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  have h : -eulerD (deltaD m) + gammaD (deltaD m) - ((m : ℂ) - 1) • deltaD m =
      ((1 / (m : ℂ)) * m) • deltaD m := by
    rw [eulerD_deltaD, gammaD_deltaD, one_div_mul_cancel hm0]; module
  rw [signumDiracD, h]
  exact divX_smul_deltaD_members _ hij

/-- **`(−r⁻¹∂_ω + (m − 1)r⁻¹ω)δ = [x⁻¹(Γ − (m − 1))δ]`**: `−((m − 1)/m)∂δ` and
`−((m − 1)/m)∂δ + N₀`. -/
theorem angularDiracPartnerD_deltaD_members {i j : Fin m} (hij : i ≠ j) :
    (-((m : ℂ) - 1) / m) • diracDeltaPow m 1 ∈ {S ∈ angularDiracPartnerD (deltaD m) |
        IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      (-((m : ℂ) - 1) / m) • diracDeltaPow m 1 + kerVecMulWitness i j ∈
        {S ∈ angularDiracPartnerD (deltaD m) |
          IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      (-((m : ℂ) - 1) / m) • diracDeltaPow m 1 ≠ (-((m : ℂ) - 1) / m) • diracDeltaPow m 1 +
        kerVecMulWitness i j := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  have h : gammaD (deltaD m) - ((m : ℂ) - 1) • deltaD m =
      ((-((m : ℂ) - 1) / m) * m) • deltaD m := by
    rw [gammaD_deltaD, div_mul_cancel₀ _ hm0]; module
  rw [angularDiracPartnerD, h]
  exact divX_smul_deltaD_members _ hij

/-- **`∂_rδ = [x⁻¹Eδ]^∨`, signum-valued**: `(−∂δ)^∨` and `(−∂δ + N₀)^∨`, continuity and
homogeneity read off `ˢU^∧`. -/
theorem radialDerivD_deltaD_members {i j : Fin m} (hij : i ≠ j) :
    vee (-diracDeltaPow m 1) ∈ {R ∈ radialDerivD (deltaD m) |
        IsContinuousD (wedge R) ∧ IsHomogeneousS (-(m : ℂ) - 1) R} ∧
      vee (-diracDeltaPow m 1 + kerVecMulWitness i j) ∈ {R ∈ radialDerivD (deltaD m) |
        IsContinuousD (wedge R) ∧ IsHomogeneousS (-(m : ℂ) - 1) R} ∧
      vee (-diracDeltaPow m 1) ≠ vee (-diracDeltaPow m 1 + kerVecMulWitness i j) := by
  have h : eulerD (deltaD m) = ((-1 : ℂ) * m) • deltaD m := by
    rw [eulerD_deltaD, neg_one_mul]
  obtain ⟨hA, hB, hne⟩ := divX_smul_deltaD_members (-1) hij
  rw [neg_one_smul, ← h] at hA hB
  rw [neg_one_smul] at hne
  refine ⟨⟨⟨_, hA.1, rfl⟩, by simpa [isHomogeneousS_iff] using hA.2⟩,
    ⟨⟨_, hB.1, rfl⟩, by simpa [isHomogeneousS_iff] using hB.2⟩, fun e => hne (vee_injective e)⟩

/-- **`r⁻¹δ = [x⁻¹δ]^∨`, signum-valued**: `((1/m)∂δ)^∨` and `((1/m)∂δ + N₀)^∨`, continuity and
homogeneity read off `ˢU^∧`. -/
theorem radialDivD_deltaD_members {i j : Fin m} (hij : i ≠ j) :
    vee ((1 / (m : ℂ)) • diracDeltaPow m 1) ∈ {R ∈ radialDivD (deltaD m) |
        IsContinuousD (wedge R) ∧ IsHomogeneousS (-(m : ℂ) - 1) R} ∧
      vee ((1 / (m : ℂ)) • diracDeltaPow m 1 + kerVecMulWitness i j) ∈
        {R ∈ radialDivD (deltaD m) |
          IsContinuousD (wedge R) ∧ IsHomogeneousS (-(m : ℂ) - 1) R} ∧
      vee ((1 / (m : ℂ)) • diracDeltaPow m 1) ≠
        vee ((1 / (m : ℂ)) • diracDeltaPow m 1 + kerVecMulWitness i j) := by
  obtain ⟨-, -, hA, hB, hne⟩ := divX_deltaD_members hij
  refine ⟨⟨⟨_, hA.1, rfl⟩, by simpa [isHomogeneousS_iff] using hA.2⟩,
    ⟨⟨_, hB.1, rfl⟩, by simpa [isHomogeneousS_iff] using hB.2⟩, fun e => hne (vee_injective e)⟩

/-! ## [Bra24a, §6 (iii)]: the operators defined by a division by `r²` -/

/-- **`∂_r²δ = [r⁻²E(E − 1)δ]`**: `−((m + 1)/2)∂²δ` and `−((m + 1)/2)∂²δ + ∂ᵢ∂ⱼδ`. -/
theorem radialSecondD_deltaD_members {i j : Fin m} (hij : i ≠ j) :
    (-((m : ℂ) + 1) / 2) • diracDeltaPow m 2 ∈ {S ∈ radialSecondD (deltaD m) |
        IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      (-((m : ℂ) + 1) / 2) • diracDeltaPow m 2 + coordDerivD i (coordDerivD j (deltaD m)) ∈
        {S ∈ radialSecondD (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      (-((m : ℂ) + 1) / 2) • diracDeltaPow m 2 ≠
        (-((m : ℂ) + 1) / 2) • diracDeltaPow m 2 + coordDerivD i (coordDerivD j (deltaD m)) := by
  have h : eulerD (eulerD (deltaD m)) - eulerD (deltaD m) =
      (-(2 * (m : ℂ)) * (-((m : ℂ) + 1) / 2)) • deltaD m := by
    rw [eulerD_deltaD, map_smul, eulerD_deltaD, smul_smul, ← sub_smul]; congr 1; ring
  rw [radialSecondD, h]
  exact divNormSq_smul_deltaD_members _ hij

/-- **`r⁻¹∂_rδ = [r⁻²Eδ]`**: `(1/2)∂²δ` and `(1/2)∂²δ + ∂ᵢ∂ⱼδ`. -/
theorem radialFirstOverRD_deltaD_members {i j : Fin m} (hij : i ≠ j) :
    (1 / 2 : ℂ) • diracDeltaPow m 2 ∈ {S ∈ radialFirstOverRD (deltaD m) |
        IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      (1 / 2 : ℂ) • diracDeltaPow m 2 + coordDerivD i (coordDerivD j (deltaD m)) ∈
        {S ∈ radialFirstOverRD (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      (1 / 2 : ℂ) • diracDeltaPow m 2 ≠
        (1 / 2 : ℂ) • diracDeltaPow m 2 + coordDerivD i (coordDerivD j (deltaD m)) := by
  have h : eulerD (deltaD m) = (-(2 * (m : ℂ)) * (1 / 2)) • deltaD m := by
    rw [eulerD_deltaD]; congr 1; ring
  rw [radialFirstOverRD, h]
  exact divNormSq_smul_deltaD_members _ hij

/-- **`r⁻²Δ*δ = [r⁻²Δ*δ]`, `Δ*δ = 0`**: `0` and `∂ᵢ∂ⱼδ`. -/
theorem lapBeltramiOverR2D_deltaD_members {i j : Fin m} (hij : i ≠ j) :
    (0 : CliffordDist m) ∈ {S ∈ lapBeltramiOverR2D (deltaD m) |
        IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      coordDerivD i (coordDerivD j (deltaD m)) ∈ {S ∈ lapBeltramiOverR2D (deltaD m) |
        IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      (0 : CliffordDist m) ≠ coordDerivD i (coordDerivD j (deltaD m)) := by
  have h : lapBeltramiD (deltaD m) = (-(2 * (m : ℂ)) * 0) • deltaD m := by
    rw [lapBeltramiD_deltaD, mul_zero, zero_smul]
  rw [lapBeltramiOverR2D, h]
  simpa only [zero_smul, zero_add] using divNormSq_smul_deltaD_members 0 hij

/-- **`r⁻²Z*δ`, `Z*δ = −(m − 1)δ`**: `((m − 1)/2m)∂²δ` and `((m − 1)/2m)∂²δ + ∂ᵢ∂ⱼδ`. -/
theorem zStarOverR2D_deltaD_members {i j : Fin m} (hij : i ≠ j) :
    (((m : ℂ) - 1) / (2 * m)) • diracDeltaPow m 2 ∈ {S ∈ zStarOverR2D (deltaD m) |
        IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      (((m : ℂ) - 1) / (2 * m)) • diracDeltaPow m 2 + coordDerivD i (coordDerivD j (deltaD m)) ∈
        {S ∈ zStarOverR2D (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      (((m : ℂ) - 1) / (2 * m)) • diracDeltaPow m 2 ≠
        (((m : ℂ) - 1) / (2 * m)) • diracDeltaPow m 2 +
          coordDerivD i (coordDerivD j (deltaD m)) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  have h : zStarD (deltaD m) = (-(2 * (m : ℂ)) * (((m : ℂ) - 1) / (2 * m))) • deltaD m := by
    rw [zStarD_apply, gammaD_deltaD, map_zero, neg_zero, smul_zero, add_zero, zero_sub]
    rw [show -(2 * (m : ℂ)) * (((m : ℂ) - 1) / (2 * m)) = -((m : ℂ) - 1) by field_simp]
    rw [neg_smul]
  rw [zStarOverR2D, h]
  exact divNormSq_smul_deltaD_members _ hij

/-- **`N₂ = W²δ eᵢ`** with `W = ∂ᵢ + (∂ⱼ·)eⱼeᵢ` (`fueterStepD i j`, Example 3.4), that is
`N₂ = eᵢ(∂ᵢ² − ∂ⱼ²)δ − 2eⱼ∂ᵢ∂ⱼδ`: a null-solution of `x` homogeneous of degree `−m − 2`, nonzero
for `i ≠ j`. -/
noncomputable def kerVecMulWitnessTwo (i j : Fin m) : CliffordDist m :=
  rmulD (cliffordE i) ((fueterStepD i j ^ 2) (deltaD m))

private theorem vecMulD_kerVecMulWitnessTwo (i j : Fin m) : vecMulD
    (kerVecMulWitnessTwo i j) = 0 := by
  rw [kerVecMulWitnessTwo, vecMulD_rmulD, vecMulD_fueterStepD_pow_deltaD, map_zero]

private theorem isContinuousD_kerVecMulWitnessTwo (i j : Fin m) :
    IsContinuousD (kerVecMulWitnessTwo i j) :=
  (isContinuousD_deltaD.fueterStepD_pow i j 2).rmulD _

private theorem isHomogeneousD_kerVecMulWitnessTwo (i j : Fin m) :
    IsHomogeneousD (-(m : ℂ) - 2) (kerVecMulWitnessTwo i j) := by
  rw [IsHomogeneousD, kerVecMulWitnessTwo, eulerD_rmulD, eulerD_fueterStepD_pow_deltaD, map_smul]
  congr 1
  push_cast
  ring

private theorem kerVecMulWitnessTwo_ne_zero {i j : Fin m} (hij : i ≠ j) :
    kerVecMulWitnessTwo i j ≠ 0 := fun h =>
  fueterStepD_pow_deltaD_ne_zero i j hij 2 (eq_zero_of_rmulD_cliffordE_eq_zero h)

/-- **`Zδ = −D(Dδ)`**: `((m + 1)/2m)Δδ` and `((m + 1)/2m)Δδ + N₂`,
`N₂ = W²δ eᵢ = eᵢ(∂ᵢ² − ∂ⱼ²)δ − 2eⱼ∂ᵢ∂ⱼδ`. -/
theorem signumLapD_deltaD_members {i j : Fin m} (hij : i ≠ j) :
    (((m : ℂ) + 1) / (2 * m)) • lapD (deltaD m) ∈ {R ∈ signumLapD (deltaD m) |
        IsContinuousD R ∧ IsHomogeneousD (-(m : ℂ) - 2) R} ∧
      (((m : ℂ) + 1) / (2 * m)) • lapD (deltaD m) + kerVecMulWitnessTwo i j ∈
        {R ∈ signumLapD (deltaD m) | IsContinuousD R ∧ IsHomogeneousD (-(m : ℂ) - 2) R} ∧
      (((m : ℂ) + 1) / (2 * m)) • lapD (deltaD m) ≠
        (((m : ℂ) + 1) / (2 * m)) • lapD (deltaD m) + kerVecMulWitnessTwo i j := by
  have hm : 0 < m := i.pos
  have hR := smul_lapD_deltaD_mem_signumLapD hm
  have hA : (((m : ℂ) + 1) / (2 * m)) • lapD (deltaD m) ∈ {R ∈ signumLapD (deltaD m) |
      IsContinuousD R ∧ IsHomogeneousD (-(m : ℂ) - 2) R} :=
    ⟨hR, isContinuousD_deltaD.lapD.smul _, isHomogeneousD_lapD_deltaD.smul _⟩
  refine ⟨hA, ⟨?_, hA.2.1.add (isContinuousD_kerVecMulWitnessTwo i j), ?_⟩,
    fun h => kerVecMulWitnessTwo_ne_zero hij (by simpa using h.symm)⟩
  · obtain ⟨S, hS, hS'⟩ := hR
    refine ⟨S, hS, ?_⟩
    change vecMulD _ = _ at hS' ⊢
    rw [neg_add, map_add, hS', map_neg, vecMulD_kerVecMulWitnessTwo, neg_zero, add_zero]
  · rw [IsHomogeneousD, map_add, hA.2.2, isHomogeneousD_kerVecMulWitnessTwo, smul_add]

end DivisionByX
