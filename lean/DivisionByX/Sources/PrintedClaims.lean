/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.PointSupportClasses
import CliffordAnalysis.Distribution.RadialDerivativeDeltaAgreement

/-!
# The printed claims refuted by continuous distributions

The library refutes the printed lemma and uniqueness statements on the classes of *all* linear
solutions. In the sources distributions are continuous, and without continuity every `T` has
linear solutions of `xS = T` (`divX_nonempty`), so non-uniqueness says little. Here the
refutations are restated on the continuous solutions, with the witnesses of the library's proofs,
each shown continuous:

* `exists_isContinuousD_vecMulD_eq_zero_ne_deltaD` — `e₁∂₂δ + e₂∂₁δ`, a continuous null-solution
  of `x` that is no `δc` ([Bra18, Lemma 2], [Bra24a, Lemma 1], [Bra24c, Lemma 1], [Bra25, Lemma 1]);
* `divX_smul_deltaD_members`, `divNormSq_smul_deltaD_members` — `a∂δ`, `a∂δ + eᵢ∂ⱼδ + eⱼ∂ᵢδ`
  (`i ≠ j`) solve `xS = amδ`, and `a∂²δ`, `a∂²δ + ∂ᵢ∂ⱼδ` solve `r²S = −2maδ`, all continuous and
  homogeneous of degree `−m − 1`, resp. `−m − 2` (`xᵢxⱼ∂ᵢ∂ⱼδ = δ`,
  `coordMulD_coordMulD_coordDerivD_coordDerivD_deltaD`, tells the last two apart);
* `divX_deltaD_members` — `(1/m)∂δ` and `(1/m)∂δ + eᵢ∂ⱼδ + eⱼ∂ᵢδ` (`i ≠ j`) are distinct
  continuous solutions of `xS = δ` homogeneous of degree `−m − 1`; `δ` has degree `−m ≠ −m + 1`
  ([Bra18, Example 2], [Bra24a, §6 (ii)], [Bra24c, §15 (ii)], [Bra25, §6 (ii)]);
* `divNormSq_deltaD_members` — `−(1/2m)∂²δ` and `−(1/2m)∂²δ + ∂ᵢ∂ⱼδ` are distinct
  continuous solutions of `r²S = δ` homogeneous of degree `−m − 2`; `−m ≠ −m + 1, −m + 2`
  ([Bra18, Remark 3], [Bra24a, §6 (iii)], [Bra24c, §15 (iii)], [Bra25, §6 (iii)]);
* `mem_divNormSq_deltaD_coordMulD_coordMulD` — `xᵢxⱼ` maps these two to `0` and `δ`, so
  `xⱼxₖ r⁻²δ = 0` ([Bra24a, Lemma 3 (vi)], [Bra25, Lemma 2 (vi)]) holds only for the first.

The same refutation for the operators of [Bra24a, §6 (ii), (iii)] defined by these divisions
(`ω∂_r`, `r⁻¹∂_ω`, `D`, `−r⁻¹∂_ω + (m − 1)r⁻¹ω`, `∂_r`, `r⁻¹`, `∂_r²`, `r⁻¹∂_r`, `r⁻²Δ*`,
`r⁻²Z*`, `Z`) is in `DivisionByX.Sources.PrintedOperators`.
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis ClassicalAnalysis

variable {m : ℕ}

private theorem isContinuousD_kerVecMulWitness (i j : Fin m) : IsContinuousD
    (kerVecMulWitness i j) :=
  ((isContinuousD_deltaD.coordDerivD j).lmulD _).add ((isContinuousD_deltaD.coordDerivD i).lmulD _)

/-- **The printed lemma fails for `m ≥ 2`, by a continuous distribution**. -/
theorem exists_isContinuousD_vecMulD_eq_zero_ne_deltaD (hm : 2 ≤ m) :
    ∃ S : CliffordDist m, IsContinuousD S ∧ vecMulD S = 0 ∧
      ∀ c : ComplexClifford m, S ≠ rmulD c (deltaD m) :=
  ⟨_, isContinuousD_kerVecMulWitness _ _, vecMulD_kerVecMulWitness (by simp [Fin.ext_iff]),
    kerVecMulWitness_ne_rmulD_deltaD hm⟩

/-! ## The two generic families -/

/-- `xᵢxⱼ∂ᵢ∂ⱼδ = δ` (`i ≠ j`). -/
theorem coordMulD_coordMulD_coordDerivD_coordDerivD_deltaD {i j : Fin m} (hij : i ≠ j) :
    coordMulD i (coordMulD j (coordDerivD i (coordDerivD j (deltaD m)))) = deltaD m := by
  simp only [coordMulD_coordDerivD_coordDerivD_deltaD, Ne.symm hij, ↓reduceIte,
    sub_zero, map_neg, coordMulD_coordDerivD_deltaD, neg_neg]

/-- **`[x⁻¹(amδ)]` at degree `−m − 1`**: `a∂δ` and `a∂δ + eᵢ∂ⱼδ + eⱼ∂ᵢδ` (`i ≠ j`) are distinct
continuous solutions of `xS = amδ`, both homogeneous of degree `−m − 1`. -/
theorem divX_smul_deltaD_members (a : ℂ) {i j : Fin m} (hij : i ≠ j) :
    a • diracDeltaPow m 1 ∈
        {S ∈ divX ((a * m) • deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      a • diracDeltaPow m 1 + kerVecMulWitness i j ∈
        {S ∈ divX ((a * m) • deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      a • diracDeltaPow m 1 ≠ a • diracDeltaPow m 1 + kerVecMulWitness i j := by
  have hA : a • diracDeltaPow m 1 ∈
      {S ∈ divX ((a * m) • deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} :=
    ⟨by rw [mem_divX, map_smul, vecMulD_diracDeltaPow_one, smul_smul],
      (isContinuousD_diracDeltaPow 1).smul _,
      by simpa using (isHomogeneousD_diracDeltaPow (m := m) 1).smul a⟩
  refine ⟨hA, ⟨?_, hA.2.1.add (isContinuousD_kerVecMulWitness i j), ?_⟩,
    fun h => kerVecMulWitness_ne_zero hij (by simpa using h.symm)⟩
  · rw [mem_divX, map_add, hA.1, vecMulD_kerVecMulWitness hij, add_zero]
  · rw [IsHomogeneousD, map_add, hA.2.2, eulerD_kerVecMulWitness, smul_add]; congr 1; congr 1
    ring

/-- **`[r⁻²(−2maδ)]` at degree `−m − 2`**: `a∂²δ` and `a∂²δ + ∂ᵢ∂ⱼδ` (`i ≠ j`) are distinct
continuous solutions of `r²S = −2maδ`, both homogeneous of degree `−m − 2`. -/
theorem divNormSq_smul_deltaD_members (a : ℂ) {i j : Fin m} (hij : i ≠ j) :
    a • diracDeltaPow m 2 ∈ {S ∈ divNormSq ((-(2 * (m : ℂ)) * a) • deltaD m) |
        IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      a • diracDeltaPow m 2 + coordDerivD i (coordDerivD j (deltaD m)) ∈
        {S ∈ divNormSq ((-(2 * (m : ℂ)) * a) • deltaD m) |
          IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      a • diracDeltaPow m 2 ≠ a • diracDeltaPow m 2 + coordDerivD i (coordDerivD j (deltaD m)) := by
  have hA : a • diracDeltaPow m 2 ∈ {S ∈ divNormSq ((-(2 * (m : ℂ)) * a) • deltaD m) |
      IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} :=
    ⟨by rw [mem_divNormSq, map_smul, normSqMulD_diracDeltaPow_two, smul_smul, mul_comm],
      (isContinuousD_diracDeltaPow 2).smul _,
      by simpa using (isHomogeneousD_diracDeltaPow (m := m) 2).smul a⟩
  refine ⟨hA, ⟨?_, hA.2.1.add ((isContinuousD_deltaD.coordDerivD j).coordDerivD i), ?_⟩,
    fun h => deltaD_ne_zero (m := m) ?_⟩
  · rw [mem_divNormSq, map_add, hA.1, normSqMulD_coordDerivD_coordDerivD_deltaD hij, add_zero]
  · rw [IsHomogeneousD, map_add, hA.2.2, eulerD_coordDerivD_coordDerivD_deltaD, smul_add]
    congr 2; ring
  · rw [← coordMulD_coordMulD_coordDerivD_coordDerivD_deltaD hij,
      show coordDerivD i (coordDerivD j (deltaD m)) = 0 by simpa using h.symm,
      map_zero, map_zero]

/-! ## `T = δ` -/

/-- **Uniqueness of `x⁻¹` as printed fails at `T = δ`, among continuous solutions**: for `i ≠ j`,
`(1/m)∂δ` and `(1/m)∂δ + eᵢ∂ⱼδ + eⱼ∂ᵢδ` are distinct continuous solutions of `xS = δ`, both
homogeneous of degree `−m − 1`, while `δ` is homogeneous of degree `−m ≠ −m + 1`. -/
theorem divX_deltaD_members {i j : Fin m} (hij : i ≠ j) :
    IsHomogeneousD (-(m : ℂ)) (deltaD m) ∧ -(m : ℂ) ≠ -(m : ℂ) + 1 ∧
      (1 / (m : ℂ)) • diracDeltaPow m 1 ∈
        {S ∈ divX (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      (1 / (m : ℂ)) • diracDeltaPow m 1 + kerVecMulWitness i j ∈
        {S ∈ divX (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      (1 / (m : ℂ)) • diracDeltaPow m 1 ≠
        (1 / (m : ℂ)) • diracDeltaPow m 1 + kerVecMulWitness i j := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  obtain ⟨hA, hB, hne⟩ := divX_smul_deltaD_members (1 / (m : ℂ)) hij
  rw [one_div_mul_cancel hm0, one_smul] at hA hB
  exact ⟨by rw [IsHomogeneousD, eulerD_deltaD], fun h => by
    have : (0 : ℂ) = 1 := by linear_combination h
    exact zero_ne_one this, hA, hB, hne⟩

/-- **`r⁻²δ` is not determined by homogeneity, and `xᵢxⱼr⁻²δ` depends on the member** (`i ≠ j`):
`−(1/2m)∂²δ = (1/2m)Δδ` and `−(1/2m)∂²δ + ∂ᵢ∂ⱼδ` are continuous solutions of `r²S = δ`, both
homogeneous of degree `−m − 2`; the first is radial, and `xᵢxⱼ` maps the first to `0` and the
second to `δ`.
This refutes the homogeneity argument of [Bra24a, Lemma 3 (iv)] and [Bra25, Lemma 2 (iv)], and
makes their (vi), `xⱼxₖ r⁻²δ = 0`, member-dependent. -/
theorem mem_divNormSq_deltaD_coordMulD_coordMulD {i j : Fin m} (hij : i ≠ j) :
    -(1 / (2 * (m : ℂ))) • diracDeltaPow m 2 ∈
        {S ∈ divNormSq (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      -(1 / (2 * (m : ℂ))) • diracDeltaPow m 2 + coordDerivD i (coordDerivD j (deltaD m)) ∈
        {S ∈ divNormSq (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      IsRadialD (-(1 / (2 * (m : ℂ))) • diracDeltaPow m 2) ∧
      coordMulD i (coordMulD j (-(1 / (2 * (m : ℂ))) • diracDeltaPow m 2)) = 0 ∧
      coordMulD i (coordMulD j
        (-(1 / (2 * (m : ℂ))) • diracDeltaPow m 2 + coordDerivD i (coordDerivD j (deltaD m)))) =
        deltaD m := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.pos.ne'
  obtain ⟨hA, hB, -⟩ := divNormSq_smul_deltaD_members (-(1 / (2 * (m : ℂ)))) hij
  rw [show -(2 * (m : ℂ)) * -(1 / (2 * m)) = 1 by field_simp, one_smul] at hA hB
  have hA0 : coordMulD i (coordMulD j (-(1 / (2 * (m : ℂ))) • diracDeltaPow m 2)) = 0 := by
    rw [show (2 : ℕ) = 2 * 1 from rfl, diracDeltaPow_two_mul]
    simp [lapD_apply, map_sum, coordMulD_coordDerivD_coordDerivD_deltaD,
      coordMulD_coordDerivD_deltaD, hij]
  refine ⟨hA, hB, ?_, hA0, by
    rw [map_add, map_add, hA0, coordMulD_coordMulD_coordDerivD_coordDerivD_deltaD hij, zero_add]⟩
  intro a b
  have h := isRadialD_lapD_iterate_deltaD (m := m) 1 a b
  rw [Function.iterate_one] at h
  rw [show (2 : ℕ) = 2 * 1 from rfl, diracDeltaPow_two_mul, map_smul, map_smul, pow_one,
    Function.iterate_one, h, smul_zero, smul_zero]

/-- **Uniqueness of `r⁻²` as printed fails at `T = δ`, among continuous solutions**: for `i ≠ j`,
`−(1/2m)∂²δ` and `−(1/2m)∂²δ + ∂ᵢ∂ⱼδ` are distinct continuous solutions of `r²S = δ`, both
homogeneous of degree `−m − 2`, while `δ` is homogeneous of degree `−m ≠ −m + 1, −m + 2`. -/
theorem divNormSq_deltaD_members {i j : Fin m} (hij : i ≠ j) :
    IsHomogeneousD (-(m : ℂ)) (deltaD m) ∧ -(m : ℂ) ≠ -(m : ℂ) + 1 ∧ -(m : ℂ) ≠ -(m : ℂ) + 2 ∧
      -(1 / (2 * (m : ℂ))) • diracDeltaPow m 2 ∈
        {S ∈ divNormSq (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      -(1 / (2 * (m : ℂ))) • diracDeltaPow m 2 + coordDerivD i (coordDerivD j (deltaD m)) ∈
        {S ∈ divNormSq (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      -(1 / (2 * (m : ℂ))) • diracDeltaPow m 2 ≠
        -(1 / (2 * (m : ℂ))) • diracDeltaPow m 2 + coordDerivD i (coordDerivD j (deltaD m)) := by
  obtain ⟨h₁, h₂, -, hx₁, hx₂⟩ := mem_divNormSq_deltaD_coordMulD_coordMulD hij
  refine ⟨by rw [IsHomogeneousD, eulerD_deltaD], fun h => by
    have : (0 : ℂ) = 1 := by linear_combination h
    exact zero_ne_one this, fun h => by
    have : (0 : ℂ) = 2 := by linear_combination h
    exact two_ne_zero this.symm, h₁, h₂, fun h => deltaD_ne_zero (by rw [← hx₂, ← h, hx₁])⟩

end DivisionByX
