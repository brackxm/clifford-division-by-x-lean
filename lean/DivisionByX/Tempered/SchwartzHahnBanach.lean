/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Tactic.TypeStar

/-!
# Division of tempered distributions by Hahn–Banach

If `f : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ)` and `A : 𝓢'(E, ℂ)` satisfy `‖A ψ‖ ≤ C · p (f ψ)` for a finite
supremum `p` of Schwartz seminorms, then there is `B : 𝓢'(E, ℂ)` with `B ∘ f = A`: the functional
`f ψ ↦ A ψ` on the range of `f` is well defined and dominated by `C · p`, so it extends by the
Hahn–Banach theorem to a functional on `𝓢(E, ℂ)` that is still dominated by `C · p`, hence
continuous (`exists_temperedDistribution_comp_eq`).
-/

@[expose] public section

namespace DivisionByX

open SchwartzMap NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Hahn–Banach division.** If `A ψ` is bounded by a continuous Schwartz seminorm of `f ψ`,
then `A` factors through `f`: there is a tempered distribution `B` with `B (f ψ) = A ψ`. -/
theorem exists_temperedDistribution_comp_eq (f : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ)) (A : 𝓢'(E, ℂ))
    (h : ∃ (s : Finset (ℕ × ℕ)) (C : ℝ),
      ∀ ψ, ‖A ψ‖ ≤ C * (s.sup (schwartzSeminormFamily ℂ E ℂ)) (f ψ)) :
    ∃ B : 𝓢'(E, ℂ), ∀ ψ, B (f ψ) = A ψ := by
  obtain ⟨s, C, hC⟩ := h
  set q := s.sup (schwartzSeminormFamily ℂ E ℂ)
  let C' : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  let p : Seminorm ℂ 𝓢(E, ℂ) := C' • q
  have hp (ψ : 𝓢(E, ℂ)) : ‖A ψ‖ ≤ p (f ψ) :=
    (hC ψ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (apply_nonneg _ _))
  let Aₗ : 𝓢(E, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := A, map_add' := map_add A, map_smul' := map_smul A }
  let fₗ : 𝓢(E, ℂ) →ₗ[ℂ] 𝓢(E, ℂ) := f
  have hK : LinearMap.ker fₗ ≤ LinearMap.ker Aₗ := by
    intro ψ hψ
    have h0 : f ψ = 0 := hψ
    have := hp ψ
    rw [h0, map_zero] at this
    exact norm_le_zero_iff.mp this
  let L : Module.Dual ℂ (LinearMap.range fₗ) :=
    ((LinearMap.ker fₗ).liftQ Aₗ hK).comp fₗ.quotKerEquivRange.symm.toLinearMap
  have hL (ψ : 𝓢(E, ℂ)) : L ⟨f ψ, LinearMap.mem_range_self fₗ ψ⟩ = A ψ := by
    simp only [L, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [show (⟨f ψ, LinearMap.mem_range_self fₗ ψ⟩ : LinearMap.range fₗ) =
      ⟨fₗ ψ, LinearMap.mem_range_self fₗ ψ⟩ from rfl,
      LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  obtain ⟨g, hg, hgp⟩ := Module.Dual.exists_extension_of_le_seminorm (p := p)
    (LinearMap.range fₗ) L (by
      rintro ⟨_, ψ, rfl⟩
      exact (congrArg norm (hL ψ)).le.trans (hp ψ))
  have hcont : Continuous g :=
    (schwartz_withSeminorms ℂ E ℂ).continuous_normedSpace_rng ℂ g
      ⟨s, C', fun ψ => hgp ψ⟩
  refine ⟨ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(E, ℂ) ℂ
    ⟨g, hcont⟩, fun ψ => ?_⟩
  rw [← hL]
  exact hg ⟨f ψ, LinearMap.mem_range_self fₗ ψ⟩

end DivisionByX

end
