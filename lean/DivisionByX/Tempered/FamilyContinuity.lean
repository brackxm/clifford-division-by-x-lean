/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.PointSupportClasses
import CliffordAnalysis.Distribution.RadialDerivativeDeltaAgreement
import CliffordAnalysis.Distribution.TemperedRadialFamilies
import DivisionByX.Tempered.TemperedContinuous

/-!
# `T_λ` and `U_λ` are continuous for every `λ ∈ ℂ`

Off the exceptional values `λ ∉ {−m, −m − 2, …}` (resp. `{−m − 1, −m − 3, …}`) `T_λ` (resp.
`U_λ`) is tempered, hence continuous. At the exceptional values everything reduces to `T_{−m}`:
[Bra24a, (9)] `∂T_{−m−2l} = −(m + 2l)U_{−m−2l−1} + c ∂^{2l+1}δ` gives `U_{−m−2l−1}` from
`T_{−m−2l}`, and [Bra24a, (10)] `∂U_{−m−2l−1} = (2l + 2)T_{−m−2l−2} + c' ∂^{2l+2}δ` gives
`T_{−m−2l−2}` from `U_{−m−2l−1}`. For `T_{−m}`, `⟨T_{−m}, φ⟩ = ⟨Fp r₊^{−1}, Σ⁰[φ]⟩` is the
pseudofunction
`∫₀¹ (Σ⁰[φ](r) − Σ⁰[φ](0))/r dr + ∫₁^∞ Σ⁰[φ](r)/r dr`, bounded on `𝓓_K` by
`σ(S)‖L‖ N_{K,1}(φ) + σ(S)(R − 1) N_{K,0}(φ)` (mean value theorem on the rays).

* `continuous_pseudofunctionOneLM`, `isContinuousD_distT_neg` — `T_{−m}`, through the estimate
  `abs_pseudofunction_one_sphereIntegralRadial_le`;
* `isContinuousD_distT_distU_exceptional` — the exceptional `T_{−m−2l}`, `U_{−m−2l−1}`;
* `CliffordAnalysis.isContinuousD_distT`, `CliffordAnalysis.isContinuousD_distU` — every `λ`.
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis ClassicalAnalysis TopologicalSpace Set MeasureTheory
open scoped Distributions ContDiff

variable {m : ℕ}

/-- The spherical mean of a test function supported in `K` moves by at most
`σ(S) ‖L‖ N_{K,1}(θ) t` from its value at `0`. -/
private theorem abs_sphereIntegralRadial_sub_zero_le {K : Compacts (EuclideanPoint m)}
    (θ : 𝓓_{K}(EuclideanPoint m, ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    |sphereIntegralRadial m θ t - sphereIntegralRadial m θ 0| ≤
      (sphereMeasure m).real univ * (‖(euclideanSpaceEquiv m).toContinuousLinearMap‖ *
        N[ℝ]_{K, 1} θ) * t := by
  set L := (euclideanSpaceEquiv m).toContinuousLinearMap
  have hθ : ContDiff ℝ ∞ (θ : EuclideanPoint m → ℝ) := θ.contDiff
  have hD : ∀ z, ‖fderiv ℝ (θ : EuclideanPoint m → ℝ) z‖ ≤ N[ℝ]_{K, 1} θ := fun z => by
    rw [← norm_iteratedFDeriv_one]
    exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ
  have hpt : ∀ w : unitSphere m, |θ (t • euclideanSpaceEquiv m w) - θ 0| ≤
      ‖L‖ * N[ℝ]_{K, 1} θ * t := fun w => by
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ)
      (f := (θ : EuclideanPoint m → ℝ)) (fun z _ => (hθ.differentiable (by simp)).differentiableAt)
      (fun z _ => hD z) convex_univ (mem_univ 0) (mem_univ (t • euclideanSpaceEquiv m w))
    rw [Real.norm_eq_abs, sub_zero] at h
    refine h.trans ?_
    have hw : ‖(w : EuclideanSpace ℝ (Fin m))‖ = 1 := by
      simp
    have : ‖t • euclideanSpaceEquiv m w‖ ≤ t * ‖L‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht]
      gcongr
      calc ‖euclideanSpaceEquiv m w‖ = ‖L w‖ := rfl
        _ ≤ ‖L‖ * ‖(w : EuclideanSpace ℝ (Fin m))‖ := L.le_opNorm _
        _ = ‖L‖ := by rw [hw, mul_one]
    calc N[ℝ]_{K, 1} θ * ‖t • euclideanSpaceEquiv m w‖
        ≤ N[ℝ]_{K, 1} θ * (t * ‖L‖) := by gcongr
      _ = ‖L‖ * N[ℝ]_{K, 1} θ * t := by ring
  have hint : Integrable (fun w : unitSphere m => θ (t • euclideanSpaceEquiv m w))
      (sphereMeasure m) :=
    integrable_sphereMeasure_of_continuous (hθ.continuous.comp
      (by fun_prop : Continuous fun w : unitSphere m => t • euclideanSpaceEquiv m (w : _)))
  have heq : sphereIntegralRadial m θ t - sphereIntegralRadial m θ 0 =
      ∫ w, (θ (t • euclideanSpaceEquiv m w) - θ 0) ∂sphereMeasure m := by
    rw [integral_sub hint (integrable_const _), sphereIntegralRadial_zero, integral_const,
      sphereIntegralRadial, smul_eq_mul]
  rw [heq, ← Real.norm_eq_abs]
  calc _ ≤ ‖L‖ * N[ℝ]_{K, 1} θ * t * (sphereMeasure m).real univ :=
        norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs]; exact hpt w)
    _ = _ := by ring

/-- The spherical mean of a test function supported in `K` is bounded by `σ(S) N_{K,0}(θ)`. -/
private theorem abs_sphereIntegralRadial_le {K : Compacts (EuclideanPoint m)}
    (θ : 𝓓_{K}(EuclideanPoint m, ℝ)) (t : ℝ) :
    |sphereIntegralRadial m θ t| ≤ (sphereMeasure m).real univ * N[ℝ]_{K, 0} θ := by
  rw [sphereIntegralRadial, ← Real.norm_eq_abs, mul_comm]
  exact norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall fun w =>
    ContDiffMapSupportedIn.norm_apply_le_seminorm (n := ⊤) ℝ)

/-- **The estimate for `⟨Fp r₊^{−1}, Σ⁰[θ]⟩`** on `𝓓_K`, `K` inside `|x| < R`, `R ≥ 1`. -/
private theorem abs_pseudofunction_one_sphereIntegralRadial_le {K : Compacts (EuclideanPoint m)}
    (θ : 𝓓_{K}(EuclideanPoint m, ℝ)) {R : ℝ} (hR : 1 ≤ R)
    (hK : ∀ x, R ≤ euclideanNorm x → θ x = 0) :
    |pseudofunction 1 (sphereIntegralRadial m θ)| ≤
      (sphereMeasure m).real univ * (‖(euclideanSpaceEquiv m).toContinuousLinearMap‖ *
        N[ℝ]_{K, 1} θ) + (sphereMeasure m).real univ * N[ℝ]_{K, 0} θ * (R - 1) := by
  set g := sphereIntegralRadial m θ
  set A := (sphereMeasure m).real univ
  set B := ‖(euclideanSpaceEquiv m).toContinuousLinearMap‖ * N[ℝ]_{K, 1} θ
  have hA : 0 ≤ A := measureReal_nonneg
  rw [pseudofunction]
  simp only [Nat.cast_one, Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero,
    Real.rpow_neg_one]
  have htay : ∀ x, taylorAtZero g 1 x = g 0 := fun x => by simp [taylorAtZero]
  simp only [htay]
  have h1 : ‖∫ x in Ioc (0 : ℝ) 1, x⁻¹ * (g x - g 0)‖ ≤
      A * B * (volume (Ioc (0 : ℝ) 1)).toReal := by
    refine norm_setIntegral_le_of_norm_le_const (by simp) fun x hx => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hx.1]
    have := abs_sphereIntegralRadial_sub_zero_le θ hx.1.le
    rw [inv_mul_le_iff₀ hx.1]
    linarith
  have h2 : ‖∫ x in Ioi (1 : ℝ), x⁻¹ * g x‖ ≤ A * N[ℝ]_{K, 0} θ *
      (volume (Ioc (1 : ℝ) R)).toReal := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      fun x hx => ?_]
    · refine norm_setIntegral_le_of_norm_le_const (by simp) fun x hx => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos (zero_lt_one.trans hx.1)]
      have hx1 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx.1.le
      have := abs_sphereIntegralRadial_le θ x
      have h0 : 0 ≤ |g x| := abs_nonneg _
      nlinarith
    · have hxR : R ≤ |x| := by
        have : ¬ x ≤ R := fun h => hx.2 ⟨hx.1, h⟩
        rw [abs_of_pos (zero_lt_one.trans (mem_Ioi.1 hx.1))]
        linarith
      rw [show g x = 0 from sphereIntegralRadial_eq_zero_of_le hK hxR, mul_zero]
  rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)] at h1
  rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)] at h2
  rw [← Real.norm_eq_abs]
  refine (norm_add_le _ _).trans ?_
  linarith

private theorem tFunctional_neg_apply (φ : 𝓓(euclideanOpens m, ℝ)) :
    tFunctional m (-(m : ℂ)) φ = ((pseudofunction 1 (sphereIntegralRadial m φ) : ℝ) : ℂ) := by
  rw [tFunctional_apply, radialFamilyT, show -(m : ℂ) + m - 1 = -((1 : ℕ) : ℂ) by push_cast; ring,
    finitePartComplex_of_pole ⟨1, one_pos, rfl⟩,
    show (-((1 : ℕ) : ℂ)).re = -((1 : ℕ) : ℝ) by simp, finitePartPow_neg_natCast one_pos]

/-- `φ ↦ ⟨Fp r₊^{−1}, Σ⁰[φ]⟩` as a real linear map. -/
private noncomputable def pseudofunctionOneLM : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ :=
  Complex.reLm ∘ₗ tFunctional m (-(m : ℂ))

private theorem pseudofunctionOneLM_apply (φ : 𝓓(euclideanOpens m, ℝ)) :
    pseudofunctionOneLM φ = pseudofunction 1 (sphereIntegralRadial m φ) := by
  rw [pseudofunctionOneLM, LinearMap.comp_apply, tFunctional_neg_apply]
  rfl

private theorem continuous_pseudofunctionOneLM :
    Continuous (pseudofunctionOneLM (m := m)) := by
  refine (TestFunction.continuous_iff_continuous_comp (pseudofunctionOneLM (m := m))).2
    fun K hK => ?_
  obtain ⟨R₀, hR₀⟩ := K.isCompact.bddAbove_image continuous_euclideanNorm.continuousOn
  set R := |R₀| + 1
  have hR : 1 ≤ R := by have := abs_nonneg R₀; linarith
  set A := (sphereMeasure m).real univ
  set Lnorm := ‖(euclideanSpaceEquiv m).toContinuousLinearMap‖
  have hA : 0 ≤ A := measureReal_nonneg
  set p := ContDiffMapSupportedIn.seminorm ℝ (EuclideanPoint m) ℝ ⊤ K
  set C : ℝ := A * Lnorm + A * (R - 1)
  refine WithSeminorms.continuous_real_rng
    (ContDiffMapSupportedIn.withSeminorms ℝ (EuclideanPoint m) ℝ ⊤ K)
    (pseudofunctionOneLM ∘ₗ (TestFunction.ofSupportedInCLM ℝ hK).toLinearMap)
    ⟨{0, 1}, C.toNNReal, fun θ => ?_⟩
  have hK' : ∀ x, R ≤ euclideanNorm x → θ x = 0 := fun x hx => by
    refine θ.zero_on_compl fun hxK => ?_
    have := hR₀ ⟨x, hxK, rfl⟩
    have := le_abs_self R₀
    linarith
  have h0 : p 0 θ ≤ (({0, 1} : Finset ℕ).sup p) θ :=
    Seminorm.le_finset_sup_apply (by simp)
  have h1 : p 1 θ ≤ (({0, 1} : Finset ℕ).sup p) θ :=
    Seminorm.le_finset_sup_apply (by simp)
  have hp0 : 0 ≤ p 0 θ := apply_nonneg _ _
  have hp1 : 0 ≤ p 1 θ := apply_nonneg _ _
  have hL : 0 ≤ Lnorm := norm_nonneg _
  have hb := abs_pseudofunction_one_sphereIntegralRadial_le θ hR hK'
  have hC : 0 ≤ C := by
    have : 0 ≤ R - 1 := by linarith
    positivity
  have hfun : ((pseudofunctionOneLM ∘ₗ (TestFunction.ofSupportedInCLM ℝ hK).toLinearMap) θ) =
      pseudofunction 1 (sphereIntegralRadial m θ) := by
    rw [LinearMap.comp_apply, pseudofunctionOneLM_apply]; rfl
  rw [hfun, smul_apply, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hC]
  refine (le_abs_self _).trans (hb.trans ?_)
  have hR1 : 0 ≤ R - 1 := by linarith
  calc A * (Lnorm * p 1 θ) + A * p 0 θ * (R - 1)
      ≤ A * (Lnorm * (({0, 1} : Finset ℕ).sup p) θ) +
          A * (({0, 1} : Finset ℕ).sup p) θ * (R - 1) := by
        gcongr
    _ = C * (({0, 1} : Finset ℕ).sup p) θ := by ring

/-- **`T_{−m}` is a continuous distribution**. -/
private theorem isContinuousD_distT_neg : IsContinuousD (distT m (-(m : ℂ))) := fun ℓ => by
  have hc : Continuous fun φ : 𝓓(euclideanOpens m, ℝ) =>
      ((pseudofunctionOneLM φ : ℝ) : ℂ) * ℓ 1 :=
    (Complex.continuous_ofReal.comp continuous_pseudofunctionOneLM).mul continuous_const
  refine hc.congr fun φ => ?_
  rw [distT_apply, map_smul, smul_eq_mul, pseudofunctionOneLM_apply, ← tFunctional_neg_apply,
    tFunctional_apply]

private theorem isContinuousD_of_smul {A : CliffordDist m} {c : ℂ} (hc : c ≠ 0)
    (hA : IsContinuousD (c • A)) : IsContinuousD A := by
  have := hA.smul c⁻¹
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- **The exceptional `T_{−m−2l}` and `U_{−m−2l−1}` are continuous**, by induction on `l` from
`T_{−m}` through [Bra24a, (9)] and [Bra24a, (10)]. -/
private theorem isContinuousD_distT_distU_exceptional (hm : 0 < m) (l : ℕ) :
    IsContinuousD (distT m (-(m : ℂ) - 2 * l)) ∧
      IsContinuousD (distU m (-(m : ℂ) - 2 * l - 1)) := by
  have hU : ∀ l : ℕ, IsContinuousD (distT m (-(m : ℂ) - 2 * l)) →
      IsContinuousD (distU m (-(m : ℂ) - 2 * l - 1)) := fun l hT => by
    have hne : -((m : ℂ) + 2 * l) ≠ 0 := by
      rw [neg_ne_zero]; norm_cast; omega
    refine isContinuousD_of_smul hne ?_
    have h := diracD_distT_exceptional hm l
    rw [eq_comm, ← eq_sub_iff_add_eq] at h
    rw [h]
    exact hT.diracD.sub ((isContinuousD_diracDeltaPow _).smul _)
  induction l with
  | zero =>
    have hT : IsContinuousD (distT m (-(m : ℂ) - 2 * ((0 : ℕ) : ℂ))) := by
      simpa using isContinuousD_distT_neg (m := m)
    exact ⟨hT, hU 0 hT⟩
  | succ l ih =>
    have hT : IsContinuousD (distT m (-(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ))) := by
      have hne : (2 * (l : ℂ) + 2) ≠ 0 := by norm_cast
      refine isContinuousD_of_smul hne ?_
      have h := diracD_distU_exceptional hm l
      rw [eq_comm, ← eq_sub_iff_add_eq] at h
      rw [show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) = -(m : ℂ) - 2 * l - 2 by push_cast; ring, h]
      exact ih.2.diracD.sub ((isContinuousD_diracDeltaPow _).smul _)
    exact ⟨hT, hU _ hT⟩

/-- **`T_λ` is a continuous distribution for every `λ ∈ ℂ`**: tempered off `{−m, −m − 2, …}`,
and the finite-part distributions there. -/
theorem _root_.CliffordAnalysis.isContinuousD_distT (hm : 0 < m) (s : ℂ) :
    IsContinuousD (distT m s) := by
  by_cases hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l
  · exact (isTemperedD_distT hm hs).isContinuousD
  · push Not at hs
    obtain ⟨l, rfl⟩ := hs
    exact (isContinuousD_distT_distU_exceptional hm l).1

/-- **`U_λ` is a continuous distribution for every `λ ∈ ℂ`**: tempered off
`{−m − 1, −m − 3, …}`, and the finite-part distributions there. -/
theorem _root_.CliffordAnalysis.isContinuousD_distU (hm : 0 < m) (s : ℂ) :
    IsContinuousD (distU m s) := by
  by_cases hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l - 1
  · exact (isTemperedD_distU hm hs).isContinuousD
  · push Not at hs
    obtain ⟨l, rfl⟩ := hs
    exact (isContinuousD_distT_distU_exceptional hm l).2

end DivisionByX
