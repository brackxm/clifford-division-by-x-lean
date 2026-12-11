/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.NormSqDivision
import Mathlib.Analysis.Complex.OperatorNorm
import DivisionByX.Tempered.TemperedContinuous

/-!
# The local estimate for tempered distributions

For a tempered distribution `A`, `|⟨A, χψ⟩|` (`χ` the bump about the origin) is bounded by
finitely many Schwartz seminorms of `r²ψ`: the real and imaginary parts of `ψ`, cut off by a
bump `χ₂ = 1` on the ball of radius 3, are real test functions, and the library's estimate
`exists_bumpMul_bound_normSq` for continuous real distributions applies to the real and imaginary
parts of `A`.

* `exists_bound_chiE` — the local estimate;
* `chiE`, `nsq`, `partTest`, `partDist` — the bump `χ` and `r²` on complex Schwartz functions, and
  the real test functions and real distributions the estimate is applied to;
* `chiE_mul_eq`, `norm_iteratedFDeriv_partTest_le` — `χψ` through its real and imaginary parts,
  and the derivative bound the library's estimate needs.
-/

@[expose] public section

noncomputable section

open scoped Distributions SchwartzMap ContDiff

namespace DivisionByX

open ClassicalAnalysis Metric

variable {m : ℕ}

/-- The bump `χ` about the origin, as a complex function on `EuclideanSpace ℝ (Fin m)`. -/
def chiE (x : EuclideanSpace ℝ (Fin m)) : ℂ := ((originBump m (euclideanSpaceEquiv m x) : ℝ) : ℂ)

theorem hasTemperateGrowth_chiE : (chiE (m := m)).HasTemperateGrowth := by
  refine HasCompactSupport.hasTemperateGrowth ?_ ?_
  · exact ((originBump m).hasCompactSupport.comp_homeomorph
      (euclideanSpaceEquiv m).toHomeomorph).comp_left Complex.ofReal_zero
  · exact Complex.ofRealCLM.contDiff.comp ((originBump m).contDiff.comp
      (euclideanSpaceEquiv m).contDiff)

/-- `r² = ‖x‖²`, as a complex function. -/
def nsqFun (x : EuclideanSpace ℝ (Fin m)) : ℂ := ((‖x‖ ^ 2 : ℝ) : ℂ)

private theorem hasTemperateGrowth_nsqFun : (nsqFun (m := m)).HasTemperateGrowth :=
  Complex.ofRealCLM.hasTemperateGrowth.comp (Function.hasTemperateGrowth_norm_sq _)

/-- Multiplication by `r²` on complex Schwartz functions. -/
def nsq : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ nsqFun

theorem nsq_apply (ψ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (x : EuclideanSpace ℝ (Fin m)) :
    nsq ψ x = ((‖x‖ ^ 2 : ℝ) : ℂ) * ψ x := by
  rw [nsq, SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_nsqFun]; rfl

/-- The bump `χ₂`, equal to `1` on the closed ball of radius 3. -/
private def bump3 : ContDiffBump (0 : EuclideanPoint m) := ⟨3, 4, by norm_num, by norm_num⟩

/-- `χ₂ · g(ψ ∘ L⁻¹)` as a real test function, for a real-linear part `g : ℂ →L[ℝ] ℝ`. -/
private def partTest (g : ℂ →L[ℝ] ℝ)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) : 𝓓(euclideanOpens m, ℝ) :=
  ⟨fun y => bump3 y * g (ψ ((euclideanSpaceEquiv m).symm y)),
    (bump3 (m := m)).contDiff.mul (g.contDiff.comp ((ψ.smooth ⊤).comp
      (euclideanSpaceEquiv m).symm.contDiff)),
    (bump3 (m := m)).hasCompactSupport.mul_right, by simp⟩

private theorem partTest_apply (g : ℂ →L[ℝ] ℝ) (ψ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ))
    (y : EuclideanPoint m) :
    partTest g ψ y = bump3 y * g (ψ ((euclideanSpaceEquiv m).symm y)) := rfl

theorem rSq_eq_norm_sq (y : EuclideanPoint m) :
    rSq y = ‖(euclideanSpaceEquiv m).symm y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, rSq]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [euclideanSpaceEquiv, Real.norm_eq_abs, sq]

/-- **The derivative hypothesis of the local estimate**: on the closed ball of radius 2 the
derivatives of `r²·(χ₂ g(ψ))` are those of `g(r²ψ)`, bounded by Schwartz seminorms of `r²ψ`. -/
private theorem norm_iteratedFDeriv_partTest_le (g : ℂ →L[ℝ] ℝ) (hg : ‖g‖ ≤ 1)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) {i : ℕ} {y : EuclideanPoint m}
    (hy : y ∈ closedBall (0 : EuclideanPoint m) 2) :
    ‖iteratedFDeriv ℝ i (testNormSqMul m (partTest g ψ)) y‖ ≤
      (1 + ‖((euclideanSpaceEquiv m).symm : EuclideanPoint m →L[ℝ] EuclideanSpace ℝ (Fin m))‖) ^ i *
        SchwartzMap.seminorm ℂ 0 i (nsq ψ) := by
  set L : EuclideanPoint m →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    ((euclideanSpaceEquiv m).symm : EuclideanPoint m →L[ℝ] EuclideanSpace ℝ (Fin m))
  have hloc : ⇑(testNormSqMul m (partTest g ψ)) =ᶠ[nhds y] (g ∘ ⇑(nsq ψ) ∘ L) := by
    have hb : ball (0 : EuclideanPoint m) 3 ∈ nhds y :=
      isOpen_ball.mem_nhds (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hy) (by norm_num)))
    filter_upwards [hb] with y' hy'
    rw [coe_testNormSqMul]
    simp only [normSqMul, Function.comp_apply, partTest_apply, nsq_apply]
    rw [(bump3 (m := m)).one_of_mem_closedBall (mem_closedBall.2 (le_of_lt (mem_ball.1 hy'))),
      one_mul]
    have hr : (∑ k, y' k * y' k) = ‖L y'‖ ^ 2 := rSq_eq_norm_sq y'
    rw [show ((‖L y'‖ ^ 2 : ℝ) : ℂ) * ψ (L y') = (‖L y'‖ ^ 2 : ℝ) • ψ (L y') by
      rw [Complex.real_smul], map_smul, smul_eq_mul, ← hr, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by simp only [L, ContinuousLinearEquiv.coe_coe]; ring
  rw [(hloc.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds]
  have hsm : ContDiff ℝ ∞ (⇑(nsq ψ) ∘ L) := ((nsq ψ).smooth ⊤).comp L.contDiff
  calc ‖iteratedFDeriv ℝ i (g ∘ ⇑(nsq ψ) ∘ L) y‖
      ≤ ‖g‖ * ‖iteratedFDeriv ℝ i (⇑(nsq ψ) ∘ L) y‖ :=
        g.norm_iteratedFDeriv_comp_left hsm.contDiffAt (by exact_mod_cast le_top)
    _ ≤ 1 * ‖iteratedFDeriv ℝ i (⇑(nsq ψ) ∘ L) y‖ := by gcongr
    _ = ‖(iteratedFDeriv ℝ i (nsq ψ) (L y)).compContinuousLinearMap fun _ => L‖ := by
        rw [one_mul, L.iteratedFDeriv_comp_right ((nsq ψ).smooth ⊤) y
          (by exact_mod_cast le_top)]
    _ ≤ ‖iteratedFDeriv ℝ i (nsq ψ) (L y)‖ * ∏ _ : Fin i, ‖L‖ :=
        ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
    _ ≤ SchwartzMap.seminorm ℂ 0 i (nsq ψ) * (1 + ‖L‖) ^ i := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        gcongr
        · exact SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ _ _ _
        · linarith
    _ = _ := mul_comm _ _

/-- A real-linear part of a tempered distribution, restricted to real test functions:
`φ ↦ p ⟨A, φ⟩`. -/
private def partDist (p : ℂ →L[ℝ] ℝ) (A : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)) :
    𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ :=
  p.toLinearMap ∘ₗ
    ((A : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) →ₗ[ℂ] ℂ).restrictScalars ℝ) ∘ₗ testSchwartzLM

private theorem chiE_mul_eq (ψ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    SchwartzMap.smulLeftCLM ℂ chiE ψ =
      testSchwartz (bumpMul m (partTest Complex.reCLM ψ)).contDiff
          (bumpMul m (partTest Complex.reCLM ψ)).hasCompactSupport +
        Complex.I • testSchwartz (bumpMul m (partTest Complex.imCLM ψ)).contDiff
          (bumpMul m (partTest Complex.imCLM ψ)).hasCompactSupport := by
  ext x
  by_cases h : originBump m (euclideanSpaceEquiv m x) = 0
  · simp [SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_chiE, testSchwartz_apply,
      coe_bumpMul, chiE, h]
  · have hb : euclideanSpaceEquiv m x ∈ closedBall (0 : EuclideanPoint m) 3 := by
      have := (originBump m).support_eq ▸ (Function.mem_support.2 h)
      exact mem_closedBall.2 (le_of_lt (lt_trans (mem_ball.1 this) (by norm_num [originBump])))
    have h3 := (bump3 (m := m)).one_of_mem_closedBall hb
    simp only [SchwartzMap.smulLeftCLM_apply_apply hasTemperateGrowth_chiE, _root_.add_apply,
      _root_.smul_apply, testSchwartz_apply, coe_bumpMul, partTest_apply,
      ContinuousLinearEquiv.symm_apply_apply, h3, one_mul, chiE, Complex.reCLM_apply,
      Complex.imCLM_apply]
    apply Complex.ext <;>
      simp only [smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.ofReal_mul, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, zero_mul,
        mul_zero, one_mul, sub_zero, add_zero, zero_add, sub_self] <;>
      ring

/-- **The local estimate**: for a tempered `A`, `‖⟨A, χψ⟩‖` is bounded by finitely many
Schwartz seminorms of `r²ψ`. -/
theorem exists_bound_chiE (hm : 0 < m) (A : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ)) :
    ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ),
      ‖A (SchwartzMap.smulLeftCLM ℂ chiE ψ)‖ ≤
        C * ∑ i ∈ Finset.range (M + 1), SchwartzMap.seminorm ℂ 0 i (nsq ψ) := by
  have hA : Continuous fun φ : 𝓓(euclideanOpens m, ℝ) =>
      A (testSchwartz φ.contDiff φ.hasCompactSupport) :=
    (map_continuous A).comp continuous_testSchwartz
  have hcont : ∀ p : ℂ →L[ℝ] ℝ, Continuous (partDist p A) := fun p => p.continuous.comp hA
  obtain ⟨M₁, C₁, hC₁, h₁⟩ := exists_bumpMul_bound_normSq hm _ (hcont Complex.reCLM)
  obtain ⟨M₂, C₂, hC₂, h₂⟩ := exists_bumpMul_bound_normSq hm _ (hcont Complex.imCLM)
  set M := max M₁ M₂
  set K : ℝ := (1 + ‖((euclideanSpaceEquiv m).symm :
    EuclideanPoint m →L[ℝ] EuclideanSpace ℝ (Fin m))‖) ^ M
  have hK : 1 ≤ K := one_le_pow₀ (by linarith [norm_nonneg ((euclideanSpaceEquiv m).symm :
    EuclideanPoint m →L[ℝ] EuclideanSpace ℝ (Fin m))])
  refine ⟨M, 2 * (C₁ + C₂) * K, by positivity, fun ψ => ?_⟩
  set S := ∑ i ∈ Finset.range (M + 1), SchwartzMap.seminorm ℂ 0 i (nsq ψ)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => apply_nonneg _ _
  have hder : ∀ (g : ℂ →L[ℝ] ℝ), ‖g‖ ≤ 1 → ∀ i ≤ M, ∀ y ∈ closedBall (0 : EuclideanPoint m) 2,
      ‖iteratedFDeriv ℝ i (testNormSqMul m (partTest g ψ)) y‖ ≤ K * S := by
    intro g hg i hi y hy
    refine (norm_iteratedFDeriv_partTest_le g hg ψ hy).trans ?_
    have h1 : (1 : ℝ) ≤ 1 + ‖((euclideanSpaceEquiv m).symm :
        EuclideanPoint m →L[ℝ] EuclideanSpace ℝ (Fin m))‖ := by
      linarith [norm_nonneg ((euclideanSpaceEquiv m).symm :
        EuclideanPoint m →L[ℝ] EuclideanSpace ℝ (Fin m))]
    exact mul_le_mul (pow_le_pow_right₀ h1 hi)
      (Finset.single_le_sum (f := fun i => SchwartzMap.seminorm ℂ 0 i (nsq ψ))
        (fun i _ => apply_nonneg _ _) (Finset.mem_range.2 (by omega)))
      (apply_nonneg _ _) (by positivity)
  have hre : ‖Complex.reCLM‖ ≤ 1 := by rw [Complex.reCLM_norm]
  have him : ‖Complex.imCLM‖ ≤ 1 := by rw [Complex.imCLM_norm]
  have hpart : ∀ (g : ℂ →L[ℝ] ℝ), ‖g‖ ≤ 1 →
      ‖A (testSchwartz (bumpMul m (partTest g ψ)).contDiff
        (bumpMul m (partTest g ψ)).hasCompactSupport)‖ ≤ (C₁ + C₂) * (K * S) := by
    intro g hg
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have e1 := h₁ (partTest g ψ) (K * S) (by positivity)
      fun i hi y hy => hder g hg i (le_trans hi (le_max_left _ _)) y hy
    have e2 := h₂ (partTest g ψ) (K * S) (by positivity)
      fun i hi y hy => hder g hg i (le_trans hi (le_max_right _ _)) y hy
    change |Complex.reCLM (A (testSchwartz (bumpMul m (partTest g ψ)).contDiff
      (bumpMul m (partTest g ψ)).hasCompactSupport))| ≤ _ at e1
    change |Complex.imCLM (A (testSchwartz (bumpMul m (partTest g ψ)).contDiff
      (bumpMul m (partTest g ψ)).hasCompactSupport))| ≤ _ at e2
    simp only [Complex.reCLM_apply, Complex.imCLM_apply] at e1 e2
    nlinarith
  rw [chiE_mul_eq, map_add, map_smul, smul_eq_mul]
  calc _ ≤ ‖A (testSchwartz (bumpMul m (partTest Complex.reCLM ψ)).contDiff
          (bumpMul m (partTest Complex.reCLM ψ)).hasCompactSupport)‖ +
        ‖A (testSchwartz (bumpMul m (partTest Complex.imCLM ψ)).contDiff
          (bumpMul m (partTest Complex.imCLM ψ)).hasCompactSupport)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ (C₁ + C₂) * (K * S) + (C₁ + C₂) * (K * S) := add_le_add (hpart _ hre) (hpart _ him)
    _ = 2 * (C₁ + C₂) * K * S := by ring

end DivisionByX

end
