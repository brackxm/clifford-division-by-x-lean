/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import DivisionByX.Tempered.LocalEstimate
import DivisionByX.Tempered.CutoffTemperate
import DivisionByX.Tempered.SchwartzHahnBanach

/-!
# Division of a tempered distribution by `r²`

Every tempered distribution `A` on `ℝ^m` (`m ≥ 1`) is `r²B` for a tempered `B`:
`⟨B, r²ψ⟩ = ⟨A, ψ⟩`. Write `ψ = χψ + ((1 − χ)/r²)(r²ψ)`;
`|⟨A, χψ⟩|` is bounded by Schwartz seminorms of `r²ψ` (`exists_bound_chiE`,
`DivisionByX.Tempered.LocalEstimate`), and `|⟨A, ((1 − χ)/r²) g⟩|` by Schwartz seminorms of
`g`, since `(1 − χ)/r²` has temperate growth (`hasTemperateGrowth_gCut`,
`DivisionByX.Tempered.CutoffTemperate`); Hahn–Banach (`exists_temperedDistribution_comp_eq`,
`DivisionByX.Tempered.SchwartzHahnBanach`) extends `r²ψ ↦ ⟨A, ψ⟩`.

* `exists_temperedDistribution_nsq_eq` — division by `r²` in `𝓢′`;
* `eq_chiE_add_gCut`, `originBump_add_gCut_mul_rSq` — the splitting `ψ = χψ + ((1 − χ)/r²)(r²ψ)`.
-/

@[expose] public section

noncomputable section

open scoped Distributions SchwartzMap ContDiff

namespace DivisionByX

open ClassicalAnalysis

variable {m : ℕ}

private theorem originBump_add_gCut_mul_rSq (y : EuclideanPoint m) :
    originBump m y + gCut y * rSq y = 1 := by
  by_cases hy : y = 0
  · subst hy; simp [originBump_zero, gCut, rSq]
  · have hq : ∑ k, y k * y k ≠ 0 := fun h0 => hy ((sum_mul_self_eq_zero_iff y).1 h0)
    rw [gCut, rSq, div_mul_cancel₀ _ hq]
    ring

/-- `ψ = χψ + ((1 − χ)/r²)(r²ψ)`. -/
private theorem eq_chiE_add_gCut (ψ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    ψ = SchwartzMap.smulLeftCLM ℂ chiE ψ +
      SchwartzMap.smulLeftCLM ℂ
        (fun x : EuclideanSpace ℝ (Fin m) => ((gCut (euclideanSpaceEquiv m x) : ℝ) : ℂ))
        (nsq ψ) := by
  ext x
  simp only [_root_.add_apply, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_chiE,
    SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_gCut, nsq_apply, smul_eq_mul, chiE]
  have h := originBump_add_gCut_mul_rSq (euclideanSpaceEquiv m x)
  rw [rSq_eq_norm_sq, ContinuousLinearEquiv.symm_apply_apply] at h
  have h' : ((originBump m (euclideanSpaceEquiv m x) : ℝ) : ℂ) +
      ((gCut (euclideanSpaceEquiv m x) : ℝ) : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast h
  linear_combination (-(ψ x)) * h'

/-- **Division by `r²` in `𝓢′`** (`m ≥ 1`): for every tempered `A` there is a tempered `B`
with `⟨B, r²ψ⟩ = ⟨A, ψ⟩` for every Schwartz `ψ`. -/
theorem exists_temperedDistribution_nsq_eq (hm : 0 < m)
    (A : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)) :
    ∃ B : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ), ∀ ψ, B (nsq ψ) = A ψ := by
  set gMul := SchwartzMap.smulLeftCLM ℂ
    (fun x : EuclideanSpace ℝ (Fin m) => ((gCut (euclideanSpaceEquiv m x) : ℝ) : ℂ))
  obtain ⟨M, C₁, hC₁, h₁⟩ := exists_bound_chiE hm A
  set p := schwartzSeminormFamily ℂ (EuclideanSpace ℝ (Fin m)) ℂ
  let q : Seminorm ℂ 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
    (normSeminorm ℂ ℂ).comp ((A : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) →ₗ[ℂ] ℂ) ∘ₗ gMul.toLinearMap)
  have hq : Continuous q := continuous_norm.comp ((map_continuous A).comp gMul.continuous)
  obtain ⟨s, C₂, -, h₂⟩ := Seminorm.bound_of_continuous
    (schwartz_withSeminorms ℂ (EuclideanSpace ℝ (Fin m)) ℂ) q hq
  set s' := s ∪ (Finset.range (M + 1)).image (fun i => ((0 : ℕ), i))
  apply exists_temperedDistribution_comp_eq nsq A
  refine ⟨s', C₁ * (M + 1) + C₂, fun ψ => ?_⟩
  set P := s'.sup p
  have hsum : ∑ i ∈ Finset.range (M + 1), SchwartzMap.seminorm ℂ 0 i (nsq ψ) ≤
      (M + 1) * P (nsq ψ) := by
    have hle : ∀ i ∈ Finset.range (M + 1), SchwartzMap.seminorm ℂ 0 i (nsq ψ) ≤ P (nsq ψ) :=
      fun i hi => by
        have hmem : ((0 : ℕ), i) ∈ s' := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
        exact Seminorm.le_finset_sup_apply (p := p) (x := nsq ψ) hmem
    calc _ ≤ ∑ _i ∈ Finset.range (M + 1), P (nsq ψ) := Finset.sum_le_sum hle
      _ = (M + 1) * P (nsq ψ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hs : (s.sup p) (nsq ψ) ≤ P (nsq ψ) :=
    Seminorm.le_def.1 (Finset.sup_mono (f := p) (Finset.subset_union_left)) (nsq ψ)
  have hgb : ‖A (gMul (nsq ψ))‖ ≤ C₂ * P (nsq ψ) := by
    have := h₂ (nsq ψ)
    simp only [q, Seminorm.comp_apply, coe_normSeminorm, LinearMap.coe_comp,
      ContinuousLinearMap.coe_coe, Function.comp_apply, _root_.smul_apply, NNReal.smul_def,
      smul_eq_mul] at this
    exact this.trans (by gcongr)
  have hP : 0 ≤ P (nsq ψ) := apply_nonneg _ _
  calc ‖A ψ‖ = ‖A (SchwartzMap.smulLeftCLM ℂ chiE ψ) + A (gMul (nsq ψ))‖ := by
        rw [← map_add, ← eq_chiE_add_gCut]
    _ ≤ ‖A (SchwartzMap.smulLeftCLM ℂ chiE ψ)‖ + ‖A (gMul (nsq ψ))‖ := norm_add_le _ _
    _ ≤ C₁ * ((M + 1) * P (nsq ψ)) + C₂ * P (nsq ψ) :=
        add_le_add ((h₁ ψ).trans (by gcongr)) hgb
    _ = (C₁ * (M + 1) + C₂) * P (nsq ψ) := by ring

end DivisionByX

end
