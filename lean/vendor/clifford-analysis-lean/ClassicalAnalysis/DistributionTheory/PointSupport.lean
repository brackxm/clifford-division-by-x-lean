/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Distribution.Support
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Distributions supported at a point

The structure theorem for distributions supported at a point [Sch66, III §10, Théorème XXXV,
p. 100]: a
distribution on an open set `Ω` of a finite-dimensional real space, with values in a normed space
`F` and supported in `{x₀}`, is a finite linear combination of derivatives of `δ_{x₀}`.  Mathlib
has the support `dsupport` and the vanishing `IsVanishingOn` of a distribution
(`Mathlib/Analysis/Distribution/Support.lean`), not this theorem.

* `exists_norm_iteratedFDeriv_le_of_flat` — **Taylor's estimate at a flat point**: if
  `Dᵏf(x₀) = 0` for `k ≤ N`, then `‖Dʲf(x)‖ ≤ B‖x − x₀‖^{N+1−j}` near `x₀` for `j ≤ N + 1`
  (downward induction by the mean value inequality);
* `isVanishingOn_compl_dsupport` — **localization** [Sch66, I §3, Théorème IV, pp. 27–28]: a linear
  functional on the test functions vanishes off its support (a smooth partition of unity
  subordinate to the open sets on which it vanishes);
  `isVanishingOn_compl_singleton_of_dsupport_subset`;
* `exists_order_of_isVanishingOn` — **finite order at the point**: a continuous linear functional
  vanishing off `x₀` annihilates, for some `N`, every test function with `Dᵏφ(x₀) = 0` for `k ≤ N`.
  Continuity on `𝓓_K`, `K` a closed ball about `x₀`, bounds `‖Tψ‖` by the seminorms of order `≤ N`
  (`Seminorm.bound_of_continuous`); `T φ = T(χ_ε φ)` for the cut-off `χ_ε = χ((· − x₀)/ε)`, and
  Leibniz with the flat estimate gives `‖Dʲ(χ_εφ)‖ = O(ε)` for `j ≤ N`;
* `exists_eq_sum_iteratedFDeriv_of_isVanishingOn`,
  `distribution_eq_sum_iteratedFDeriv_of_dsupport_subset` — **the structure theorem**:
  `Tφ = ∑_{k ≤ N} ∑_α Dᵏφ(x₀)(b_{α₁}, …, b_{α_k}) c_{k,α}` along a basis `b`, with coefficients in
  `F` (`T` vanishes on the kernel of the jet map `φ ↦ (Dᵏφ(x₀)(b_α))_{k ≤ N, α}`, so factors
  through its finite-dimensional range);
* `iteratedFDeriv_euler_self`, `testEulerAt` — the Euler operator `Eφ(x) = Dφ(x)(x − x₀)` on test
  functions, and `Dᵏ(Ef)(x₀) = k Dᵏf(x₀)` (symmetry of the second derivative);
* `eq_zero_of_isVanishingOn_of_testEulerAt`, `eq_zero_of_isVanishingOn_of_testEulerAt'` —
  **homogeneous distributions supported at a point**: if `T(Eφ) = cTφ` (scalars `c` in any normed
  field acting on `F`), then `T` sees only `Dʲφ(x₀)` for the `j ∈ ℕ` with `c = j`, and `T = 0` when
  `c ∉ ℕ` (apply `∏_{j ≤ N, j ≠ c}(E − j)`, which flattens every test function to order `N`).

On `ℝ^m` with `x₀ = 0` and `⟨ET, φ⟩ = −⟨T, mφ + Eφ⟩`, the last says that a distribution supported
at the origin and homogeneous of degree `μ` vanishes unless `μ ∈ {−m, −m − 1, …}`, and is `δc` for
`μ = −m` (`CliffordAnalysis/Distribution/PointSupportClasses.lean` applies it to [Bra24a, §6]).

The proof is Schwartz's second one [Sch66, III §10, p. 100], through Théorème XXVIII (III §8,
p. 93: a distribution of order `≤ m` with compact support `K` annihilates the `φ` whose derivatives
of order `≤ m` vanish on `K`, by cut-offs converging to `0` with their derivatives of order `≤ m`),
here for `K = {x₀}` and with the order read off the continuity on a ball; the Taylor expansion
(III, 10; 2) is replaced by the factorization through the jet map.  A one-variable, tempered,
complex-valued version, `complexTemperedDistribution_eq_sum_diracDerivative`, is proved in the
Apache-2.0 repository `riemann-masullo` (github.com/mccorvie/riemann-masullo,
`RiemannMasullo/Ch05_ThetaZSpaces/Sec3a.lean`); nothing is ported from it.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric TopologicalSpace
open scoped Distributions ContDiff Manifold

namespace ClassicalAnalysis

section Flat

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Taylor's estimate for a flat function**: if `Dᵏf(x₀) = 0` for `k ≤ N`, then on a closed
ball about `x₀`, `‖Dʲf(x)‖ ≤ B‖x − x₀‖^{N+1−j}` for `j ≤ N + 1`. -/
theorem exists_norm_iteratedFDeriv_le_of_flat [ProperSpace E] {f : E → F} (hf : ContDiff ℝ ∞ f)
    {x₀ : E} {N : ℕ} (h0 : ∀ k ≤ N, iteratedFDeriv ℝ k f x₀ = 0) (r : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ j ≤ N + 1, ∀ x ∈ closedBall x₀ r,
      ‖iteratedFDeriv ℝ j f x‖ ≤ B * ‖x - x₀‖ ^ (N + 1 - j) := by
  have key : ∀ i ≤ N + 1, ∃ B, 0 ≤ B ∧ ∀ x ∈ closedBall x₀ r,
      ‖iteratedFDeriv ℝ (N + 1 - i) f x‖ ≤ B * ‖x - x₀‖ ^ i := by
    intro i
    induction i with
    | zero =>
      intro _
      obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
        (hf.continuous_iteratedFDeriv (by exact_mod_cast le_top)).continuousOn
      exact ⟨max B 0, le_max_right _ _, fun x hx => by
        rw [Nat.sub_zero, pow_zero, mul_one]; exact (hB x hx).trans (le_max_left _ _)⟩
    | succ i ih =>
      intro hi
      obtain ⟨B, hB0, hB⟩ := ih (by omega)
      refine ⟨B, hB0, fun x hx => ?_⟩
      have hj1 : N + 1 - i = N - i + 1 := by omega
      have hj : N + 1 - (i + 1) = N - i := by omega
      rw [hj]
      set g := iteratedFDeriv ℝ (N - i) f
      have hg0 : g x₀ = 0 := h0 (N - i) (by omega)
      have hdiff : ∀ y, DifferentiableAt ℝ g y := fun y =>
        (hf.differentiable_iteratedFDeriv (m := N - i)
          (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top _))) y
      have hxr : ‖x - x₀‖ ≤ r := mem_closedBall_iff_norm.1 hx
      have hbound : ∀ y ∈ closedBall x₀ ‖x - x₀‖, ‖fderiv ℝ g y‖ ≤ B * ‖x - x₀‖ ^ i := by
        intro y hy
        rw [norm_fderiv_iteratedFDeriv]
        have hyx : ‖y - x₀‖ ≤ ‖x - x₀‖ := mem_closedBall_iff_norm.1 hy
        have hyr : y ∈ closedBall x₀ r := mem_closedBall_iff_norm.2 (hyx.trans hxr)
        calc ‖iteratedFDeriv ℝ (N - i + 1) f y‖ ≤ B * ‖y - x₀‖ ^ i := by
              rw [← hj1]; exact hB y hyr
          _ ≤ B * ‖x - x₀‖ ^ i :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyx _) hB0
      have hmvt := (convex_closedBall x₀ ‖x - x₀‖).norm_image_sub_le_of_norm_fderiv_le
        (fun y _ => hdiff y) hbound (mem_closedBall_self (norm_nonneg _))
        (mem_closedBall_iff_norm.2 le_rfl)
      rw [hg0, sub_zero] at hmvt
      calc ‖g x‖ ≤ B * ‖x - x₀‖ ^ i * ‖x - x₀‖ := hmvt
        _ = B * ‖x - x₀‖ ^ (i + 1) := by ring
  choose! B hB0 hB using key
  refine ⟨∑ i ∈ Finset.range (N + 2), B i, Finset.sum_nonneg fun i hi => hB0 i
    (by simp at hi; omega), fun j hj x hx => ?_⟩
  have h := hB (N + 1 - j) (by omega) x hx
  rw [show N + 1 - (N + 1 - j) = j by omega] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (norm_nonneg _) _))
  exact Finset.single_le_sum (f := B) (fun i hi => hB0 i (by simp at hi; omega))
    (by simp; omega)

end Flat

section Localization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E} {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Localization** [Sch66, I §3, Théorème IV, pp. 27–28]: a linear functional on the test
functions
vanishes on the complement of its support, by a smooth partition of unity subordinate to the
open sets on which it vanishes. -/
theorem isVanishingOn_compl_dsupport (T : 𝓓(Ω, ℝ) →ₗ[ℝ] V) :
    Distribution.IsVanishingOn T (Distribution.dsupport T)ᶜ := by
  classical
  intro φ hφ
  let ι := {U : Set E // Distribution.IsVanishingOn T U ∧ IsOpen U}
  have hcover : tsupport φ ⊆ ⋃ U : ι, U.1 := by
    intro x hx
    have := hφ hx
    rw [Distribution.dsupport_compl_eq] at this
    obtain ⟨U, ⟨hU, hUo⟩, hxU⟩ := this
    exact Set.mem_iUnion.2 ⟨⟨U, hU, hUo⟩, hxU⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) (isClosed_tsupport φ)
    (fun U : ι => U.1) (fun U => U.2.2) hcover
  have hfin := ρ.locallyFinite.finite_nonempty_inter_compact φ.hasCompactSupport.isCompact
  have hρs : ∀ i, ContDiff ℝ ∞ (ρ i) := fun i => contMDiff_iff_contDiff.1 (ρ i).contMDiff
  let ψ : ι → 𝓓(Ω, ℝ) := fun i =>
    ⟨fun x => ρ i x * φ x, (hρs i).mul φ.contDiff, φ.hasCompactSupport.mul_left,
      tsupport_mul_subset_right.trans φ.tsupport_subset⟩
  have hsum : φ = ∑ i ∈ hfin.toFinset, ψ i := by
    ext x
    simp only [FunLike.coe_sum, Finset.sum_apply]
    change φ x = ∑ i ∈ hfin.toFinset, ρ i x * φ x
    rw [← Finset.sum_mul]
    by_cases hx : x ∈ tsupport φ
    · have h1 : ∑ i ∈ hfin.toFinset, ρ i x = 1 := by
        rw [← ρ.sum_eq_one hx]
        refine (finsum_eq_sum_of_support_subset (fun i => ρ i x) ?_).symm
        intro i hi
        exact (Set.Finite.mem_toFinset hfin).2 ⟨x, hi, hx⟩
      rw [h1, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun i _ => (i : ι).2.1 (ψ i) ?_
  exact tsupport_mul_subset_left.trans (hρ i)

/-- A functional supported in `{x₀}` vanishes on the test functions supported away from `x₀`. -/
theorem isVanishingOn_compl_singleton_of_dsupport_subset (T : 𝓓(Ω, ℝ) →ₗ[ℝ] V) {x₀ : E}
    (h : Distribution.dsupport T ⊆ {x₀}) : Distribution.IsVanishingOn T {x₀}ᶜ :=
  (isVanishingOn_compl_dsupport T).mono (Set.compl_subset_compl.2 h)

end Localization

section Annihilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A continuous linear functional vanishing off `x₀` has finite order there**: there is `N`
such that it annihilates every test function whose derivatives of order `≤ N` vanish at `x₀`. -/
theorem exists_order_of_isVanishingOn (T : 𝓓(Ω, ℝ) →ₗ[ℝ] F) (hT : Continuous T) {x₀ : E}
    (hv : Distribution.IsVanishingOn T {x₀}ᶜ) :
    ∃ N : ℕ, ∀ φ : 𝓓(Ω, ℝ), (∀ k ≤ N, iteratedFDeriv ℝ k φ x₀ = 0) → T φ = 0 := by
  by_cases hx₀ : x₀ ∉ (Ω : Set E)
  · refine ⟨0, fun φ _ => hv φ ?_⟩
    intro y hy hyx
    exact hx₀ (hyx ▸ φ.tsupport_subset hy)
  push Not at hx₀
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1 Ω.isOpen x₀ hx₀
  set ρ := ε₀ / 2 with hρdef
  have hρ : 0 < ρ := half_pos hε₀
  have hKΩ : closedBall x₀ ρ ⊆ Ω := (closedBall_subset_ball (half_lt_self hε₀)).trans hball
  let K : Compacts E := ⟨closedBall x₀ ρ, isCompact_closedBall x₀ ρ⟩
  have hK : (K : Set E) ⊆ Ω := hKΩ
  let T' : 𝓓_{K}(E, ℝ) →ₗ[ℝ] F := T ∘ₗ (TestFunction.ofSupportedInCLM ℝ hK).toLinearMap
  let q : Seminorm ℝ 𝓓_{K}(E, ℝ) := (normSeminorm ℝ F).comp T'
  have hq : Continuous q :=
    continuous_norm.comp (hT.comp (TestFunction.continuous_ofSupportedIn hK))
  obtain ⟨s, C, -, hqC⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K) q hq
  refine ⟨s.sup id, fun φ hφ => ?_⟩
  set N := s.sup id
  obtain ⟨B, hB0, hB⟩ := exists_norm_iteratedFDeriv_le_of_flat φ.contDiff hφ ρ
  -- the cut-off
  let χ : ContDiffBump (0 : E) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hM : ∀ i : ℕ, ∃ M, ∀ y, ‖iteratedFDeriv ℝ i χ y‖ ≤ M := fun i =>
    (χ.contDiff.continuous_iteratedFDeriv (m := i)
      (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (χ.hasCompactSupport.iteratedFDeriv i)
  choose M hM using hM
  set Mt := ∑ i ∈ Finset.range (N + 1), |M i|
  have hMt0 : 0 ≤ Mt := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hMt : ∀ i ≤ N, ∀ y, ‖iteratedFDeriv ℝ i χ y‖ ≤ Mt := fun i hi y =>
    (hM i y).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |M i|)
      (fun j _ => abs_nonneg _) (Finset.mem_range.2 (by omega))))
  set A := 2 ^ N * (Mt * B)
  have hA0 : 0 ≤ A := mul_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg hMt0 hB0)
  have hmain : ∀ ε : ℝ, 0 < ε → ε ≤ ρ → ε ≤ 1 → ‖T φ‖ ≤ C * (A * ε) := by
    intro ε hε hερ hε1
    set χε : E → ℝ := fun x => χ (ε⁻¹ • (x - x₀)) with hχεdef
    have hχε : ContDiff ℝ ∞ χε :=
      χ.contDiff.comp ((contDiff_id.sub contDiff_const).const_smul ε⁻¹)
    have hχε_deriv : ∀ i x, iteratedFDeriv ℝ i χε x =
        (ε⁻¹) ^ i • iteratedFDeriv ℝ i χ (ε⁻¹ • (x - x₀)) := by
      intro i x
      have h1 := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := fun z => χ (ε⁻¹ • z)) i x₀ x
      rw [iteratedFDeriv_comp_const_smul ε⁻¹ χ.contDiff] at h1
      exact h1
    set ψ : E → ℝ := fun x => χε x * φ x with hψdef
    have hψ : ContDiff ℝ ∞ ψ := hχε.mul φ.contDiff
    have hψsupp : Function.support ψ ⊆ K := by
      intro x hx
      have hχx : χε x ≠ 0 := left_ne_zero_of_mul hx
      have hmem : ε⁻¹ • (x - x₀) ∈ Function.support χ := hχx
      rw [χ.support_eq] at hmem
      have h1 : ‖ε⁻¹ • (x - x₀)‖ < 1 := by simpa using hmem
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε, inv_mul_lt_iff₀ hε, mul_one] at h1
      exact mem_closedBall_iff_norm.2 (h1.le.trans hερ)
    let ψK : 𝓓_{K}(E, ℝ) := ContDiffMapSupportedIn.of_support_subset hψ hψsupp
    have hTφ : T φ = T' ψK := by
      have hzero : T (φ - TestFunction.ofSupportedIn hK ψK) = 0 := by
        refine hv _ ?_
        rw [Set.subset_compl_singleton_iff, notMem_tsupport_iff_eventuallyEq]
        filter_upwards [ball_mem_nhds x₀ (half_pos hε)] with x hx
        have h1 : ε⁻¹ • (x - x₀) ∈ closedBall (0 : E) χ.rIn := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
          rw [mem_ball_iff_norm] at hx
          change ε⁻¹ * ‖x - x₀‖ ≤ 1 / 2
          rw [inv_mul_le_iff₀ hε]; linarith
        have h2 : χε x = 1 := χ.one_of_mem_closedBall h1
        change φ x - χε x * φ x = 0
        rw [h2, one_mul, sub_self]
      rw [map_sub, sub_eq_zero] at hzero
      exact hzero
    have hderiv : ∀ k ≤ N, ∀ x, ‖iteratedFDeriv ℝ k ψ x‖ ≤ A * ε := by
      intro k hk x
      refine (norm_iteratedFDeriv_mul_le hχε φ.contDiff x (n := k)
        (by exact_mod_cast le_top)).trans ?_
      have hterm : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i χε x‖ *
          ‖iteratedFDeriv ℝ (k - i) φ x‖ ≤ (k.choose i : ℝ) * (Mt * B * ε) := by
        intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        by_cases hx : ‖x - x₀‖ ≤ ε
        · have h1 : ‖iteratedFDeriv ℝ i χε x‖ ≤ (ε⁻¹) ^ i * Mt := by
            rw [hχε_deriv, norm_smul, norm_pow, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
            exact mul_le_mul_of_nonneg_left (hMt i (by omega) _) (by positivity)
          have h2 : ‖iteratedFDeriv ℝ (k - i) φ x‖ ≤ B * ε ^ (N + 1 - (k - i)) :=
            (hB (k - i) (by omega) x (mem_closedBall_iff_norm.2 (hx.trans hερ))).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx _) hB0)
          calc ‖iteratedFDeriv ℝ i χε x‖ * ‖iteratedFDeriv ℝ (k - i) φ x‖
              ≤ ((ε⁻¹) ^ i * Mt) * (B * ε ^ (N + 1 - (k - i))) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ = Mt * B * ε ^ (N + 1 - k) := by
                have hεi : (ε⁻¹) ^ i * ε ^ i = 1 := by
                  rw [← mul_pow, inv_mul_cancel₀ hε.ne', one_pow]
                rw [show N + 1 - (k - i) = (N + 1 - k) + i by omega, pow_add]
                linear_combination (Mt * B * ε ^ (N + 1 - k)) * hεi
            _ ≤ Mt * B * ε := mul_le_mul_of_nonneg_left
                (pow_le_of_le_one hε.le hε1 (by omega)) (mul_nonneg hMt0 hB0)
        · push Not at hx
          have h0 : iteratedFDeriv ℝ i χε x = 0 := by
            rw [hχε_deriv]
            have hnot : ε⁻¹ • (x - x₀) ∉ tsupport χ := by
              rw [χ.tsupport_eq, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv,
                abs_of_pos hε, not_le]
              change 1 < ε⁻¹ * ‖x - x₀‖
              rw [lt_inv_mul_iff₀ hε, mul_one]; exact hx
            have : iteratedFDeriv ℝ i χ (ε⁻¹ • (x - x₀)) = 0 :=
              Function.notMem_support.1 fun h => hnot (support_iteratedFDeriv_subset i h)
            rw [this, smul_zero]
          rw [h0, norm_zero, zero_mul]
          exact mul_nonneg (mul_nonneg hMt0 hB0) hε.le
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      calc ((2 ^ k : ℕ) : ℝ) * (Mt * B * ε) ≤ 2 ^ N * (Mt * B * ε) := by
            push_cast
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk)
              (by positivity)
        _ = A * ε := by ring
    have hsup : (s.sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) ψK ≤ A * ε := by
      refine Seminorm.finset_sup_apply_le (by positivity) fun k hk => ?_
      rw [ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (by positivity)]
      intro x _
      exact hderiv k (Finset.le_sup (f := id) hk) x
    calc ‖T φ‖ = q ψK := by rw [hTφ]; rfl
      _ ≤ (C • s.sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K)) ψK := hqC ψK
      _ ≤ C * (A * ε) := by
          rw [smul_apply, NNReal.smul_def, smul_eq_mul]
          exact mul_le_mul_of_nonneg_left hsup C.2
  -- let `ε → 0⁺`
  have hlim : Tendsto (fun ε : ℝ => (C : ℝ) * (A * ε)) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => (C : ℝ) * (A * ε)) (𝓝 0) (𝓝 ((C : ℝ) * (A * 0))) :=
      (continuous_const.mul (continuous_const.mul continuous_id)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖T φ‖ ≤ (C : ℝ) * (A * ε) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_min hρ one_pos)] with ε hε
    exact hmain ε hε.1 (hε.2.le.trans (min_le_left _ _)) (hε.2.le.trans (min_le_right _ _))
  exact norm_le_zero_iff.1 (ge_of_tendsto hlim hev)

/-- **The structure of a distribution supported at a point** [Sch66, III §10, Théorème XXXV]: a
continuous linear functional vanishing off `x₀` is a finite linear combination of derivatives at
`x₀`, `Tφ = ∑_{k ≤ N} ∑_α ∂^α φ(x₀) c_{k,α}`, with `∂^α φ(x₀) = Dᵏφ(x₀)(b_{α₁}, …, b_{α_k})` along a
basis `b` of `E` and coefficients in `F`. -/
theorem exists_eq_sum_iteratedFDeriv_of_isVanishingOn {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (T : 𝓓(Ω, ℝ) →ₗ[ℝ] F) (hT : Continuous T) {x₀ : E}
    (hv : Distribution.IsVanishingOn T {x₀}ᶜ) :
    ∃ (N : ℕ) (c : (k : Fin (N + 1)) → (Fin k → ι) → F), ∀ φ : 𝓓(Ω, ℝ),
      T φ = ∑ k : Fin (N + 1), ∑ α : Fin k → ι,
        iteratedFDeriv ℝ k φ x₀ (fun i => b (α i)) • c k α := by
  classical
  obtain ⟨N, hN⟩ := exists_order_of_isVanishingOn T hT hv
  let σ := Σ k : Fin (N + 1), (Fin k → ι)
  have hadd : ∀ (k : ℕ) (φ ψ : 𝓓(Ω, ℝ)), iteratedFDeriv ℝ k (⇑φ + ⇑ψ) x₀ =
      iteratedFDeriv ℝ k φ x₀ + iteratedFDeriv ℝ k ψ x₀ := fun k φ ψ =>
    iteratedFDeriv_add_apply (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt
      (ψ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt
  have hsmul : ∀ (k : ℕ) (a : ℝ) (φ : 𝓓(Ω, ℝ)), iteratedFDeriv ℝ k (a • ⇑φ) x₀ =
      a • iteratedFDeriv ℝ k φ x₀ := fun k a φ =>
    iteratedFDeriv_const_smul_apply (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt
  let J : 𝓓(Ω, ℝ) →ₗ[ℝ] (σ → ℝ) :=
    { toFun := fun φ p => iteratedFDeriv ℝ p.1 φ x₀ (fun i => b (p.2 i))
      map_add' := fun φ ψ => by
        funext p
        simp only [Pi.add_apply]
        rw [show ⇑(φ + ψ) = ⇑φ + ⇑ψ from rfl, hadd]; rfl
      map_smul' := fun a φ => by
        funext p
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        rw [show ⇑(a • φ) = a • ⇑φ from rfl, hsmul]; rfl }
  have hker : LinearMap.ker J ≤ LinearMap.ker T := by
    intro φ hφ
    rw [LinearMap.mem_ker] at hφ ⊢
    refine hN φ fun k hk => ?_
    apply ContinuousMultilinearMap.toMultilinearMap_injective
    refine Module.Basis.ext_multilinear (fun _ => b) fun α => ?_
    have := congrFun hφ ⟨⟨k, Nat.lt_succ_of_le hk⟩, α⟩
    simpa [J] using this
  let g : LinearMap.range J →ₗ[ℝ] F :=
    (LinearMap.ker J).liftQ T hker ∘ₗ J.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L, hL⟩ := LinearMap.exists_extend g
  have hTL : ∀ φ, T φ = L (J φ) := fun φ => by
    have h1 := congrArg (fun f => f ⟨J φ, LinearMap.mem_range_self J φ⟩) hL
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1
    rw [h1]
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  refine ⟨N, fun k α => L (fun j => if (⟨k, α⟩ : σ) = j then 1 else 0), fun φ => ?_⟩
  rw [hTL, LinearMap.pi_apply_eq_sum_univ L (J φ), Fintype.sum_sigma]
  rfl

/-- **The structure theorem for distributions supported at a point** [Sch66, III §10,
Théorème XXXV, p. 100]:
a vector-valued distribution `T ∈ 𝓓'(Ω, F)` with `supp T ⊆ {x₀}` is a finite linear combination
of derivatives at `x₀`, `Tφ = ∑_{k ≤ N} ∑_α ∂^αφ(x₀) c_{k,α}`,
`∂^αφ(x₀) = Dᵏφ(x₀)(b_{α₁}, …, b_{α_k})`
along a basis `b` of `E`. -/
theorem distribution_eq_sum_iteratedFDeriv_of_dsupport_subset {ι : Type*} [Fintype ι]
    (b : Module.Basis ι ℝ E) (T : 𝓓'(Ω, F)) {x₀ : E} (h : Distribution.dsupport T ⊆ {x₀}) :
    ∃ (N : ℕ) (c : (k : Fin (N + 1)) → (Fin k → ι) → F), ∀ φ : 𝓓(Ω, ℝ),
      T φ = ∑ k : Fin (N + 1), ∑ α : Fin k → ι,
        iteratedFDeriv ℝ k φ x₀ (fun i => b (α i)) • c k α :=
  exists_eq_sum_iteratedFDeriv_of_isVanishingOn b (T : 𝓓(Ω, ℝ) →ₗ[ℝ] F) T.continuous
    (isVanishingOn_compl_singleton_of_dsupport_subset (T : 𝓓(Ω, ℝ) →ₗ[ℝ] F) h)

end Annihilation

section Euler

universe u

/-- **The Euler operator raises the jet degree**: for `Ef(x) = Df(x)(x − x₀)`,
`Dᵏ(Ef)(x₀) = k Dᵏf(x₀)`. -/
theorem iteratedFDeriv_euler_self {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} (hf : ContDiff ℝ ∞ f) (x₀ : E) (k : ℕ) :
    iteratedFDeriv ℝ k (fun x => fderiv ℝ f x (x - x₀)) x₀ =
      (k : ℝ) • iteratedFDeriv ℝ k f x₀ := by
  induction k generalizing F with
  | zero =>
    ext v
    simp
  | succ k ih =>
    have hf1 : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right le_rfl
    have hderiv : (fun y => fderiv ℝ (fun x => fderiv ℝ f x (x - x₀)) y) =
        (fun x => fderiv ℝ (fderiv ℝ f) x (x - x₀)) + fderiv ℝ f := by
      funext y
      have h1 : HasFDerivAt (fun x => fderiv ℝ f x (x - x₀))
          ((fderiv ℝ f y).comp (ContinuousLinearMap.id ℝ E) +
            (fderiv ℝ (fderiv ℝ f) y).flip (y - x₀)) y :=
        ((hf1.differentiable (by simp) y).hasFDerivAt).clm_apply
          ((hasFDerivAt_id y).sub_const x₀)
      rw [h1.fderiv]
      ext h
      have hsymm := (hf.contDiffAt (x := y)).isSymmSndFDerivAt (by simp) h (y - x₀)
      simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.flip_apply, Pi.add_apply]
      rw [hsymm, add_comm]
      rfl
    have hE1 : ContDiff ℝ ∞ (fun x => fderiv ℝ (fderiv ℝ f) x (x - x₀)) :=
      (hf1.fderiv_right le_rfl).clm_apply (contDiff_id.sub contDiff_const)
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
    simp only [Function.comp_apply]
    rw [hderiv, iteratedFDeriv_add_apply (hE1.of_le (by exact_mod_cast le_top)).contDiffAt
      (hf1.of_le (by exact_mod_cast le_top)).contDiffAt, ih hf1, map_add, map_smul]
    push_cast
    rw [add_smul, one_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}

/-- **The Euler operator about `x₀` on test functions**, `φ ↦ Dφ(x)(x − x₀)`. -/
def testEulerAt (x₀ : E) : 𝓓(Ω, ℝ) →ₗ[ℝ] 𝓓(Ω, ℝ) where
  toFun φ :=
    ⟨fun x => fderiv ℝ φ x (x - x₀),
      (φ.contDiff.fderiv_right le_rfl).clm_apply (contDiff_id.sub contDiff_const),
      (φ.hasCompactSupport.fderiv (𝕜 := ℝ)).mono fun x hx h => hx (by simp [h]),
      (closure_mono (Function.support_subset_iff'.2 fun x hx => by
          simp [Function.notMem_support.1 hx])).trans
        ((tsupport_fderiv_subset ℝ).trans φ.tsupport_subset)⟩
  map_add' φ ψ := by
    ext x
    change fderiv ℝ (⇑φ + ⇑ψ) x (x - x₀) = fderiv ℝ φ x (x - x₀) + fderiv ℝ ψ x (x - x₀)
    rw [fderiv_add (φ.contDiff.differentiable (by simp) x) (ψ.contDiff.differentiable (by simp) x)]
    rfl
  map_smul' a φ := by
    ext x
    change fderiv ℝ (a • ⇑φ) x (x - x₀) = a * fderiv ℝ φ x (x - x₀)
    rw [fderiv_const_smul (φ.contDiff.differentiable (by simp) x)]
    rfl

@[simp] theorem testEulerAt_apply (x₀ : E) (φ : 𝓓(Ω, ℝ)) (x : E) :
    testEulerAt x₀ φ x = fderiv ℝ φ x (x - x₀) := rfl

end Euler

section Homogeneous

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Ω : Opens E} {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]

/-- **A homogeneous distribution supported at a point sees only one derivative there**: if
`T` vanishes off `x₀` and `T(Eφ) = c Tφ` for the Euler operator `E` about `x₀`, then `Tφ = 0`
whenever `Dʲφ(x₀) = 0` for the (at most one) `j ∈ ℕ` with `c = j`. -/
theorem eq_zero_of_isVanishingOn_of_testEulerAt (T : 𝓓(Ω, ℝ) →ₗ[ℝ] F) (hT : Continuous T)
    {x₀ : E} (hv : Distribution.IsVanishingOn T {x₀}ᶜ) {c : 𝕜}
    (hE : ∀ φ, T (testEulerAt x₀ φ) = c • T φ) (φ : 𝓓(Ω, ℝ))
    (hφ : ∀ j : ℕ, c = j → iteratedFDeriv ℝ j φ x₀ = 0) : T φ = 0 := by
  classical
  obtain ⟨N, hN⟩ := exists_order_of_isVanishingOn T hT hv
  let Q : ℕ → 𝓓(Ω, ℝ) →ₗ[ℝ] 𝓓(Ω, ℝ) := fun n => Nat.rec LinearMap.id
    (fun n Qn => if c ≠ n then (testEulerAt x₀ - (n : ℝ) • LinearMap.id) ∘ₗ Qn else Qn) n
  have hQ0 : Q 0 = LinearMap.id := rfl
  have hQs : ∀ n, Q (n + 1) =
      if c ≠ n then (testEulerAt x₀ - (n : ℝ) • LinearMap.id) ∘ₗ Q n else Q n := fun n => rfl
  set S : ℕ → Finset ℕ := fun n => (Finset.range n).filter fun j => c ≠ j
  have hS : ∀ n, S (n + 1) = if c ≠ n then insert n (S n) else S n := fun n => by
    simp only [S, Finset.range_add_one, Finset.filter_insert]
  have hnotin : ∀ n, n ∉ S n := fun n => by simp [S]
  have hTQ : ∀ n ψ, T (Q n ψ) = (∏ j ∈ S n, (c - j)) • T ψ := by
    intro n
    induction n with
    | zero => intro ψ; simp [hQ0, S]
    | succ n ih =>
      intro ψ
      rw [hQs, hS]
      split_ifs with hc
      · rw [Finset.prod_insert (hnotin n), mul_smul, ← ih ψ, LinearMap.comp_apply,
          LinearMap.sub_apply, map_sub, hE, LinearMap.smul_apply, LinearMap.id_apply, map_smul,
          sub_smul]
        simp only [Nat.cast_smul_eq_nsmul]
      · exact ih ψ
  have hDQ : ∀ n k (ψ : 𝓓(Ω, ℝ)), iteratedFDeriv ℝ k (Q n ψ) x₀ =
      (∏ j ∈ S n, ((k : ℝ) - j)) • iteratedFDeriv ℝ k ψ x₀ := by
    intro n
    induction n with
    | zero => intro k ψ; simp [hQ0, S]
    | succ n ih =>
      intro k ψ
      rw [hQs, hS]
      split_ifs with hc
      · rw [Finset.prod_insert (hnotin n), mul_smul, ← ih k ψ, LinearMap.comp_apply]
        set ψ' := Q n ψ
        have hcoe : ⇑((testEulerAt x₀ - (n : ℝ) • LinearMap.id : 𝓓(Ω, ℝ) →ₗ[ℝ] 𝓓(Ω, ℝ)) ψ') =
            (fun x => fderiv ℝ ψ' x (x - x₀)) - fun y => (n : ℝ) • ψ' y := rfl
        have hE1 : ContDiff ℝ ∞ (fun x => fderiv ℝ ψ' x (x - x₀)) := (testEulerAt x₀ ψ').contDiff
        rw [hcoe, iteratedFDeriv_sub_apply (hE1.of_le (by exact_mod_cast le_top)).contDiffAt
          ((ψ'.contDiff.const_smul (n : ℝ)).of_le (by exact_mod_cast le_top)).contDiffAt,
          iteratedFDeriv_const_smul_apply'
            (ψ'.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt,
          iteratedFDeriv_euler_self ψ'.contDiff, sub_smul]
      · exact ih k ψ
  have hflat : ∀ k ≤ N, iteratedFDeriv ℝ k (Q (N + 1) φ) x₀ = 0 := by
    intro k hk
    refine (hDQ (N + 1) k φ).trans ?_
    by_cases hck : c = k
    · rw [hφ k hck, smul_zero]
    · have hmem : k ∈ S (N + 1) := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hck⟩
      rw [Finset.prod_eq_zero hmem (by simp), zero_smul]
  have h0 := (hTQ (N + 1) φ).symm.trans (hN _ hflat)
  refine (smul_eq_zero.1 h0).resolve_left (Finset.prod_ne_zero_iff.2 fun j hj => ?_)
  exact sub_ne_zero.2 (Finset.mem_filter.1 hj).2

/-- **A distribution supported at a point and homogeneous of a degree outside the admissible
ones vanishes**: if `T(Eφ) = c Tφ` with `c ∉ ℕ`, then `T = 0`. -/
theorem eq_zero_of_isVanishingOn_of_testEulerAt' (T : 𝓓(Ω, ℝ) →ₗ[ℝ] F) (hT : Continuous T)
    {x₀ : E} (hv : Distribution.IsVanishingOn T {x₀}ᶜ) {c : 𝕜}
    (hE : ∀ φ, T (testEulerAt x₀ φ) = c • T φ) (hc : ∀ j : ℕ, c ≠ j) : T = 0 :=
  LinearMap.ext fun φ => eq_zero_of_isVanishingOn_of_testEulerAt T hT hv hE φ
    fun j hj => absurd hj (hc j)

end Homogeneous

end ClassicalAnalysis
