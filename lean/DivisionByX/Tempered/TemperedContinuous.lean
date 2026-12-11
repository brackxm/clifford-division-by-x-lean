/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.PointSupportClasses

/-!
# Test functions embed continuously into the Schwartz space

The map `φ ↦ testSchwartz φ` from real test functions on `ℝ^m` to complex Schwartz functions is
real linear and continuous: on each `𝓓_K` the Schwartz seminorm `(k, n)` of the image is at most
`R^k ‖L‖^n N_{K,n}(φ)`, with `L` the identification `EuclideanSpace ℝ (Fin m) ≃ EuclideanPoint m`
and `R` a bound of `|L⁻¹ y|` on `K` (`seminorm_testSchwartz_le`, `continuous_testSchwartz`).
Hence every tempered Clifford distribution is continuous (`isContinuousD_restrictT`,
`IsTemperedD.isContinuousD`).
-/

@[expose] public section

noncomputable section

open TopologicalSpace
open scoped Distributions SchwartzMap ContDiff

namespace DivisionByX

open ClassicalAnalysis CliffordAnalysis

variable {m : ℕ}

/-- `φ ↦ testSchwartz φ`, as a real linear map. -/
def testSchwartzLM : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] 𝓢(EuclideanSpace ℝ (Fin m), ℂ) where
  toFun φ := testSchwartz φ.contDiff φ.hasCompactSupport
  map_add' φ ψ := testSchwartz_add φ ψ
  map_smul' c φ := by
    rw [testSchwartz_smul, RingHom.id_apply, Complex.coe_smul]

/-- The Schwartz seminorm `(k, n)` of `testSchwartz φ` for `φ` supported in `K`. -/
private theorem seminorm_testSchwartz_le {K : Compacts (EuclideanPoint m)} {R : ℝ} (hR : 0 ≤ R)
    (hRK : ∀ y ∈ K, ‖(euclideanSpaceEquiv m).symm y‖ ≤ R) (k n : ℕ)
    (θ : 𝓓_{K}(EuclideanPoint m, ℝ)) :
    SchwartzMap.seminorm ℝ k n
        (testSchwartzLM (TestFunction.ofSupportedIn (Ω := euclideanOpens m)
          (Set.subset_univ _) θ)) ≤
      R ^ k * ‖(euclideanSpaceEquiv m).toContinuousLinearMap‖ ^ n * N[ℝ]_{K, n} θ := by
  set L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanPoint m :=
    (euclideanSpaceEquiv m).toContinuousLinearMap
  have hN : 0 ≤ N[ℝ]_{K, n} θ := apply_nonneg _ _
  refine SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) fun x => ?_
  have hfun : ⇑(testSchwartzLM (TestFunction.ofSupportedIn (Ω := euclideanOpens m)
      (Set.subset_univ _) θ)) = Complex.ofRealLI ∘ ((θ : EuclideanPoint m → ℝ) ∘ L) := rfl
  have hθ : ContDiff ℝ ∞ (θ : EuclideanPoint m → ℝ) := θ.contDiff
  rw [hfun, Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      ((hθ.comp L.contDiff).contDiffAt) (mod_cast le_top),
    L.iteratedFDeriv_comp_right hθ x (mod_cast le_top)]
  by_cases hx : L x ∈ K
  · have hxR : ‖x‖ ≤ R := by
      have := hRK _ hx
      simpa [L] using this
    calc ‖x‖ ^ k * ‖(iteratedFDeriv ℝ n (θ : EuclideanPoint m → ℝ) (L x)).compContinuousLinearMap
          fun _ => L‖
        ≤ R ^ k * (‖iteratedFDeriv ℝ n (θ : EuclideanPoint m → ℝ) (L x)‖ * ‖L‖ ^ n) := by
          gcongr
          refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
          simp
      _ ≤ R ^ k * (N[ℝ]_{K, n} θ * ‖L‖ ^ n) := by
          gcongr
          exact ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ
      _ = R ^ k * ‖L‖ ^ n * N[ℝ]_{K, n} θ := by ring
  · rw [θ.iteratedFDeriv_zero_on_compl hx]
    have h0 : ContinuousMultilinearMap.compContinuousLinearMap
        (0 : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanPoint m) ℝ) (fun _ => L) =
          0 := by
      ext; simp
    rw [Pi.zero_apply, h0, norm_zero, mul_zero]
    positivity

/-- **The embedding of real test functions into complex Schwartz functions is continuous.** -/
theorem continuous_testSchwartz :
    Continuous fun φ : 𝓓(euclideanOpens m, ℝ) => testSchwartz φ.contDiff φ.hasCompactSupport := by
  refine (TestFunction.continuous_iff_continuous_comp (testSchwartzLM (m := m))).2 fun K hK => ?_
  obtain ⟨R, hR, hRK⟩ := ((K.isCompact.image
    (euclideanSpaceEquiv m).symm.continuous).isBounded).exists_pos_norm_le
  have hRK' : ∀ y ∈ K, ‖(euclideanSpaceEquiv m).symm y‖ ≤ R := fun y hy =>
    hRK _ ⟨y, hy, rfl⟩
  exact WithSeminorms.continuous_of_isBounded
    (ContDiffMapSupportedIn.withSeminorms ℝ (EuclideanPoint m) ℝ ⊤ K)
    (schwartz_withSeminorms ℝ (EuclideanSpace ℝ (Fin m)) ℂ)
    (testSchwartzLM ∘ₗ (TestFunction.ofSupportedInCLM ℝ hK).toLinearMap)
    (Seminorm.IsBounded.of_real fun kn => ⟨{kn.2}, _, fun θ => by
      rw [Finset.sup_singleton]; exact seminorm_testSchwartz_le hR.le hRK' kn.1 kn.2 θ⟩)

/-- **The restriction of a tempered Clifford distribution is continuous.** -/
private theorem isContinuousD_restrictT (A : CliffordTempered m) : IsContinuousD (restrictT A) :=
  fun ℓ => ((A ℓ).continuous.comp continuous_testSchwartz).congr fun φ =>
    (dual_restrictT_apply A ℓ φ).symm

/-- **Tempered Clifford distributions are continuous.** -/
theorem _root_.CliffordAnalysis.IsTemperedD.isContinuousD {T : CliffordDist m}
    (hT : IsTemperedD T) : IsContinuousD T := by
  obtain ⟨A, rfl⟩ := hT
  exact isContinuousD_restrictT A

end DivisionByX

end
