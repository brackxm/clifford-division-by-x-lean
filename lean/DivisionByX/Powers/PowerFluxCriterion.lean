/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import DivisionByX.Tempered.CutoffTemperate
import DivisionByX.Powers.PowerSolutions
import DivisionByX.Powers.PowerMomentObstruction
import DivisionByX.Powers.NullSolutions
public import CliffordAnalysis.Distribution.DeltaMultiplication
public import CliffordAnalysis.Distribution.PointSupportClasses

/-!
# The test of Proposition 6.3 on `T` alone (Corollary 6.4)

Let `χ` be the bump of the moments. Since `Eχ` vanishes on the unit ball, `Eχ = r^{2n}ψₙ` with
`ψₙ = Eχ/r^{2n}` a test function (`fluxTestPow`, `iterate_testNormSqMul_fluxTestPow`). With
`S₀` a continuous solution, `−m − |β| = ν` and `E x^β = x^β E + |β| x^β`,
`x^β(E − ν)S₀ = (E + m)(x^β S₀)`, and `⟨(E + m)Y, χ⟩ = −⟨Y, Eχ⟩ = −⟨r^{2n}Y, ψₙ⟩`
(`momentD_eulerD_sub_smul_eq_flux`). For `r^{2n}S₀ = T` this is `−⟨x^β T, ψₙ⟩`; for `xⁿS₀ = T`,
`r^{2n} = (−1)ⁿx^{2n}` gives `−(−1)ⁿ⟨x^β xⁿT, ψₙ⟩`. So at `k = n − m − j₀` a homogeneous `x⁻ⁿT`
exists iff `⟨x^β xⁿT, ψₙ⟩ = 0` for `|β| = j₀` (`exists_homogeneous_vecMulD_iterate_iff_flux`),
and at `k = 2n − m − j₀` a homogeneous `r^{−2n}T` iff `⟨x^β T, ψₙ⟩ = 0`
(`exists_homogeneous_normSqMulD_iterate_iff_flux`). The case `n = 1` is Corollary 5.7
(`DivisionByX.Existence.FluxCriterion`). As in [Hor83, Theorem 3.2.3], `−Eχ` is normalized by
`∫₀^∞ −(Eχ)(ty) dt/t = 1` for `y ≠ 0` (`integral_neg_testEulerAt_originBump`).

The test does not depend on the cutoff. For `χ'` equal to `1` near the origin and `r^{2n}ψ' = Eχ'`,
`χ − χ' = r^{2n}φ` with `φ` a test function (`exists_iterate_testNormSqMul_eq`), and for `u`
homogeneous of degree `2n − m` and `r^{2n}S = u`, `⟨u, ψ − ψ'⟩ = ⟨S, E(χ − χ')⟩ =
−⟨r^{2n}(E + m)S, φ⟩ = −⟨(E + m − 2n)u, φ⟩ = 0` (`apply_eq_of_iterate_testNormSqMul_eq_testEulerAt`,
`apply_eq_fluxTestPow_of_cutoff`). With `x^β` raising the degree by `|β|`
(`IsHomogeneousD.coordMulPowD`), `x^β xⁿT` and `x^β T` have degree `2n − m`
(`coordMulPowD_vecMulD_iterate_apply_eq_of_cutoff`, `coordMulPowD_apply_eq_of_cutoff`), so the
tests hold with `ψ'` in place of `ψₙ` (`exists_homogeneous_vecMulD_iterate_iff_flux_of_cutoff`,
`exists_homogeneous_normSqMulD_iterate_iff_flux_of_cutoff`).
-/

@[expose] public section

open scoped Distributions ContDiff Topology

namespace DivisionByX

open CliffordAnalysis ClassicalAnalysis Metric MeasureTheory Set Filter Topology

variable {m : ℕ}

/-! ## The test functions `Eχ/r^{2n}` -/

/-- `Dχ` vanishes on the open unit ball, where `χ = 1`. -/
theorem fderiv_originBump_eq_zero {y : EuclideanPoint m} (hy : ‖y‖ < 1) :
    fderiv ℝ (⇑(originBumpTest m)) y = 0 := by
  have hev : (⇑(originBumpTest m)) =ᶠ[nhds y] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)] with z hz
    exact (originBump m).one_of_mem_closedBall (ball_subset_closedBall hz)
  rw [hev.fderiv_eq, fderiv_const_apply]

/-- `Eχ = Dχ(y)·y` vanishes on the open unit ball, where `χ = 1`. -/
theorem testEulerAt_originBump_eq_zero {y : EuclideanPoint m} (hy : ‖y‖ < 1) :
    testEulerAt 0 (originBumpTest m) y = 0 := by
  rw [testEulerAt_apply, fderiv_originBump_eq_zero hy, zero_apply]

/-- **`−Eχ` is normalized as in [Hor83, Theorem 3.2.3]**: for `y ≠ 0`,
`∫₀^∞ −(Eχ)(ty) dt/t = 1`, as `(Eχ)(ty)/t = d/dt χ(ty)`, `χ(0) = 1` and `χ(ty) = 0` for
large `t`. -/
theorem integral_neg_testEulerAt_originBump {y : EuclideanPoint m} (hy : y ≠ 0) :
    ∫ t in Ioi (0 : ℝ), -(testEulerAt 0 (originBumpTest m) (t • y)) / t = 1 := by
  set χ : EuclideanPoint m → ℝ := ⇑(originBumpTest m)
  have hχ : ContDiff ℝ ∞ χ := (originBumpTest m).contDiff
  have hd : Differentiable ℝ χ := hχ.differentiable (by simp)
  have he : IsClosedEmbedding fun t : ℝ => t • y := isClosedEmbedding_smul_left hy
  set f : ℝ → ℝ := fun t => χ (t • y)
  set f' : ℝ → ℝ := fun t => fderiv ℝ χ (t • y) y
  have hf' : ∀ t, HasDerivAt f (f' t) t := fun t => by
    have := (hd (t • y)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const y)
    rw [one_smul] at this
    exact this
  have heq : EqOn (fun t => -(testEulerAt 0 (originBumpTest m) (t • y)) / t) (fun t => -f' t)
      (Ioi 0) := by
    intro t ht
    simp only [testEulerAt_apply, sub_zero, map_smul, smul_eq_mul, f', χ]
    field_simp [(mem_Ioi.1 ht).ne']
  have hcs : HasCompactSupport f' := by
    have h1 : HasCompactSupport ((fderiv ℝ χ) ∘ fun t : ℝ => t • y) :=
      ((originBumpTest m).hasCompactSupport.fderiv (𝕜 := ℝ)).comp_isClosedEmbedding he
    exact h1.mono fun t ht h => ht (by
      simp only [f', Function.comp_apply] at h ⊢; rw [h]; rfl)
  have hcont : Continuous f' :=
    ((hχ.continuous_fderiv (by simp)).comp (continuous_id.smul continuous_const)).clm_apply
      continuous_const
  have hlim : Tendsto f atTop (𝓝 0) :=
    (((originBumpTest m).hasCompactSupport.comp_isClosedEmbedding he).is_zero_at_infty).mono_left
      atTop_le_cocompact
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_neg,
    integral_Ioi_of_hasDerivAt_of_tendsto (hf' 0).continuousAt.continuousWithinAt
      (fun t _ => hf' t) (hcont.integrable_of_hasCompactSupport hcs).integrableOn hlim]
  simp [f, χ, originBumpTest_zero]

variable (m) in
/-- **The flux test functions** `ψₙ = Eχ/r^{2n}` (`Eχ = 0` where the auxiliary bump is nonzero). -/
noncomputable def fluxTestPow (n : ℕ) : 𝓓(euclideanOpens m, ℝ) :=
  ⟨fun y => testEulerAt 0 (originBumpTest m) y * (rSq y + innerBump m y)⁻¹ ^ n,
    (testEulerAt 0 (originBumpTest m)).contDiff.mul
      (hasTemperateGrowth_inv_rSq_add_innerBump.1.pow n),
    (testEulerAt 0 (originBumpTest m)).hasCompactSupport.mul_right, by simp⟩

theorem fluxTestPow_apply (n : ℕ) (y : EuclideanPoint m) :
    fluxTestPow m n y = testEulerAt 0 (originBumpTest m) y * (rSq y + innerBump m y)⁻¹ ^ n :=
  rfl

private theorem fluxTestPow_zero : fluxTestPow m 0 = testEulerAt 0 (originBumpTest m) := by
  ext y
  rw [fluxTestPow_apply, pow_zero, mul_one]

/-- **`r²ψₙ₊₁ = ψₙ`**. -/
private theorem testNormSqMul_fluxTestPow_succ (n : ℕ) :
    testNormSqMul m (fluxTestPow m (n + 1)) = fluxTestPow m n := by
  ext y
  rw [coe_testNormSqMul_eq]
  simp only [fluxTestPow_apply]
  by_cases hy : ‖y‖ < 1
  · rw [testEulerAt_originBump_eq_zero hy, zero_mul, zero_mul, mul_zero]
  · have h0 := innerBump_eq_zero hy
    have hr : rSq y ≠ 0 := by
      have := half_lt_rSq_add_innerBump (m := m) y
      rw [h0, add_zero] at this; linarith
    rw [h0, add_zero, pow_succ]
    field_simp

/-- **`r^{2n}ψₙ = Eχ`**. -/
theorem iterate_testNormSqMul_fluxTestPow (n : ℕ) :
    (⇑(testNormSqMul m))^[n] (fluxTestPow m n) = testEulerAt 0 (originBumpTest m) := by
  induction n with
  | zero => exact fluxTestPow_zero
  | succ n ih => rw [Function.iterate_succ_apply, testNormSqMul_fluxTestPow_succ, ih]

/-! ## The moments as fluxes -/

/-- `E` along a list of coordinate powers: `E(x^β T) = x^β(ET) + |β| x^β T`. -/
private theorem eulerD_listProd_coordMulD_pow (β : Fin m → ℕ) (L : List (Fin m))
    (T : CliffordDist m) :
    eulerD ((L.map fun j => coordMulD j ^ β j).prod T) =
      (L.map fun j => coordMulD j ^ β j).prod (eulerD T) +
        ((L.map β).sum : ℂ) • (L.map fun j => coordMulD j ^ β j).prod T := by
  induction L generalizing T with
  | nil => simp
  | cons a L ih =>
    have hpow : ∀ (n : ℕ) (U : CliffordDist m), eulerD ((coordMulD a ^ n) U) =
        (coordMulD a ^ n) (eulerD U) + (n : ℂ) • (coordMulD a ^ n) U := by
      intro n
      induction n with
      | zero => intro U; simp
      | succ n ihn =>
        intro U
        rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, eulerD_coordMulD, ihn, map_add,
          map_smul]
        push_cast
        module
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, List.sum_cons]
    rw [hpow, ih, map_add, map_smul]
    push_cast
    module

/-- **`E x^β = x^β E + |β| x^β`**. -/
private theorem eulerD_coordMulPowD (β : Fin m → ℕ) (T : CliffordDist m) :
    eulerD (coordMulPowD β T) =
      coordMulPowD β (eulerD T) + (∑ j, (β j : ℂ)) • coordMulPowD β T := by
  rw [coordMulPowD, eulerD_listProd_coordMulD_pow, Fin.sum_univ_def, Nat.cast_list_sum,
    List.map_map]
  rfl

/-- `r²x^β = x^β r²`. -/
private theorem normSqMulD_coordMulPowD (β : Fin m → ℕ) (S : CliffordDist m) :
    normSqMulD (coordMulPowD β S) = coordMulPowD β (normSqMulD S) := by
  rw [normSqMulD_apply, normSqMulD_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc := (commute_coordMulD_coordMulPowD j β).eq
  change (coordMulD j * coordMulD j * coordMulPowD β) S =
    (coordMulPowD β * (coordMulD j * coordMulD j)) S
  rw [mul_assoc, hc, ← mul_assoc, hc, mul_assoc]

/-- `r^{2n}x^β = x^β r^{2n}`. -/
private theorem normSqMulD_iterate_coordMulPowD (n : ℕ) (β : Fin m → ℕ) (S : CliffordDist m) :
    normSqMulD^[n] (coordMulPowD β S) = coordMulPowD β (normSqMulD^[n] S) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, normSqMulD_coordMulPowD, Function.iterate_succ_apply']

/-- `⟨r^{2n}S, φ⟩ = ⟨S, r^{2n}φ⟩`. -/
private theorem normSqMulD_iterate_apply_test (n : ℕ) (S : CliffordDist m)
    (φ : 𝓓(euclideanOpens m, ℝ)) :
    normSqMulD^[n] S φ = S ((⇑(testNormSqMul m))^[n] φ) := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', normSqMulD_apply_test, ih, Function.iterate_succ_apply]

/-- **The moment as a flux**: for `−m − |β| = ν`,
`mom_β((E − ν)S) = −⟨x^β r^{2n}S, Eχ/r^{2n}⟩`. -/
private theorem momentD_eulerD_sub_smul_eq_flux (n : ℕ) (β : Fin m → ℕ) (S : CliffordDist m) {ν : ℂ}
    (hν : -(m : ℂ) - ∑ j, (β j : ℂ) = ν) :
    momentD β (eulerD S - ν • S) = -coordMulPowD β (normSqMulD^[n] S) (fluxTestPow m n) := by
  set Y := coordMulPowD β S
  have hY : coordMulPowD β (eulerD S - ν • S) = eulerD Y + (m : ℂ) • Y := by
    rw [map_sub, map_smul, show coordMulPowD β (eulerD S) =
        eulerD Y - (∑ j, (β j : ℂ)) • Y by rw [eulerD_coordMulPowD]; abel, ← hν]
    module
  rw [momentD, hY, LinearMap.add_apply, eulerD_apply_test, LinearMap.smul_apply, map_add,
    LinearMap.map_smul, ← Complex.coe_smul, Complex.ofReal_natCast,
    ← iterate_testNormSqMul_fluxTestPow n, ← normSqMulD_iterate_apply_test,
    ← normSqMulD_iterate_coordMulPowD]
  module

/-! ## The tests -/

/-- The degree condition `−m − |β| = ν` of Proposition 6.3 reads `|β| = j₀` when
`ν = −m − j₀`. -/
private theorem forall_degree_iff {j₀ : ℕ} {ν : ℂ} (hν : ν = -(m : ℂ) - j₀)
    {P Q : (Fin m → ℕ) → Prop} (h : ∀ β, -(m : ℂ) - ∑ j, (β j : ℂ) = ν → (P β ↔ Q β)) :
    (∀ β : Fin m → ℕ, -(m : ℂ) - ∑ j, (β j : ℂ) = ν → P β) ↔
      ∀ β : Fin m → ℕ, ∑ j, β j = j₀ → Q β := by
  have e : ∀ β : Fin m → ℕ, -(m : ℂ) - ∑ j, (β j : ℂ) = ν ↔ ∑ j, β j = j₀ := fun β => by
    rw [hν]
    constructor
    · intro hβ
      have h1 : ((∑ j, β j : ℕ) : ℂ) = j₀ := by push_cast; linear_combination -hβ
      exact_mod_cast h1
    · intro hβ
      rw [← hβ]
      push_cast
      ring
  exact ⟨fun H β hβ => (h β ((e β).2 hβ)).1 (H β ((e β).2 hβ)),
    fun H β hβ => (h β hβ).2 (H β ((e β).1 hβ))⟩

/-- **Corollary 6.4, `xⁿ`** (`m ≥ 1`): for `T` continuous and homogeneous of degree
`k = n − m − j₀`, `xⁿS = T` has a continuous solution homogeneous of degree `k − n` iff
`⟨x^β xⁿT, Eχ/r^{2n}⟩ = 0` for every `|β| = j₀`. -/
theorem exists_homogeneous_vecMulD_iterate_iff_flux (hm : 0 < m) (n j₀ : ℕ)
    {T : CliffordDist m} (hTc : IsContinuousD T) (hT : IsHomogeneousD (n - m - j₀) T) :
    (∃ S, vecMulD^[n] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (n - m - j₀ - n) S) ↔
      ∀ β : Fin m → ℕ, ∑ j, β j = j₀ →
        coordMulPowD β (vecMulD^[n] T) (fluxTestPow m n) = 0 := by
  obtain ⟨S₀, hc₀, h₀⟩ := exists_isContinuousD_vecMulD_iterate_eq hm n hTc
  rw [exists_homogeneous_vecMulD_iterate_iff hm n h₀ hc₀ hT]
  have hr : normSqMulD^[n] S₀ = ((-1 : ℂ) ^ n) • vecMulD^[n] T := by
    rw [normSqMulD_iterate_eq, two_mul, Function.iterate_add_apply, h₀]
  exact forall_degree_iff (by ring) fun β hβ => by
    rw [momentD_eulerD_sub_smul_eq_flux n β S₀ hβ, hr, map_smul, LinearMap.smul_apply,
      neg_eq_zero, smul_eq_zero, or_iff_right (pow_ne_zero n (by norm_num))]

/-- **Corollary 6.4, `r^{2n}`** (`m ≥ 1`): for `T` continuous and homogeneous of degree
`k = 2n − m − j₀`, `r^{2n}S = T` has a continuous solution homogeneous of degree `k − 2n` iff
`⟨x^β T, Eχ/r^{2n}⟩ = 0` for every `|β| = j₀`. -/
theorem exists_homogeneous_normSqMulD_iterate_iff_flux (hm : 0 < m) (n j₀ : ℕ)
    {T : CliffordDist m} (hTc : IsContinuousD T) (hT : IsHomogeneousD (2 * n - m - j₀) T) :
    (∃ S, normSqMulD^[n] S = T ∧ IsContinuousD S ∧
        IsHomogeneousD (2 * n - m - j₀ - 2 * n) S) ↔
      ∀ β : Fin m → ℕ, ∑ j, β j = j₀ → coordMulPowD β T (fluxTestPow m n) = 0 := by
  obtain ⟨S₀, hc₀, h₀⟩ := exists_isContinuousD_normSqMulD_iterate_eq hm n hTc
  rw [exists_homogeneous_normSqMulD_iterate_iff hm n h₀ hc₀ hT]
  exact forall_degree_iff (by ring) fun β hβ => by
    rw [momentD_eulerD_sub_smul_eq_flux n β S₀ hβ, h₀, neg_eq_zero]

/-! ## Any cutoff -/

/-- `r^{2n}φ = rSq^n φ` pointwise. -/
private theorem coe_iterate_testNormSqMul (n : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    ⇑((⇑(testNormSqMul m))^[n] φ) = fun y => rSq y ^ n * φ y := by
  induction n with
  | zero => funext y; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', coe_testNormSqMul_eq, ih]
    funext y
    ring

/-- **`φ/r^{2n}` is a test function** when `φ` vanishes near the origin: `φ = r^{2n}φ'` with
`φ' = φ(r² + b)^{−n}`, `b` a bump inside the ball where `φ = 0`. -/
private theorem exists_iterate_testNormSqMul_eq (n : ℕ) {φ : 𝓓(euclideanOpens m, ℝ)} {δ : ℝ}
    (hδ : 0 < δ) (hφ : ∀ y : EuclideanPoint m, ‖y‖ < δ → φ y = 0) :
    ∃ φ' : 𝓓(euclideanOpens m, ℝ), (⇑(testNormSqMul m))^[n] φ' = φ := by
  let b : ContDiffBump (0 : EuclideanPoint m) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hsq : ∀ y : EuclideanPoint m, 0 ≤ rSq y := fun y =>
    Finset.sum_nonneg fun k _ => mul_self_nonneg (y k)
  have hpos : ∀ y : EuclideanPoint m, 0 < rSq y + b y := by
    intro y
    by_cases hy : ‖y‖ ≤ δ / 4
    · rw [b.one_of_mem_closedBall (by simpa [b] using hy)]
      linarith [hsq y]
    · have : 0 < rSq y :=
        (pow_pos (by linarith [not_le.1 hy]) 2).trans_le (norm_sq_le_rSq y)
      linarith [b.nonneg (x := y)]
  have hr : ContDiff ℝ ∞ (rSq (m := m)) := contDiff_normSq_sum
  have hg : ContDiff ℝ ∞ fun y : EuclideanPoint m => (rSq y + b y)⁻¹ :=
    (hr.add b.contDiff).inv fun y => (hpos y).ne'
  refine ⟨⟨fun y => φ y * (rSq y + b y)⁻¹ ^ n, φ.contDiff.mul (hg.pow n),
    φ.hasCompactSupport.mul_right, by simp⟩, ?_⟩
  ext y
  rw [coe_iterate_testNormSqMul]
  change rSq y ^ n * (φ y * (rSq y + b y)⁻¹ ^ n) = φ y
  by_cases hy : ‖y‖ < δ
  · rw [hφ y hy]
    ring
  · have hb : b y = 0 := b.zero_of_le_dist (by
      change δ / 2 ≤ dist y 0
      rw [dist_zero_right]
      linarith [not_lt.1 hy])
    have h0 := hpos y
    rw [hb, add_zero] at h0 ⊢
    rw [inv_pow, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero n h0.ne'), mul_one]

/-- **`x^β` raises the degree by `|β|`**. -/
private theorem _root_.CliffordAnalysis.IsHomogeneousD.coordMulPowD {ν : ℂ} {S : CliffordDist m}
    (hS : IsHomogeneousD ν S) (β : Fin m → ℕ) :
    IsHomogeneousD (ν + ∑ j, (β j : ℂ)) (coordMulPowD β S) := by
  rw [IsHomogeneousD, eulerD_coordMulPowD, show eulerD S = ν • S from hS, map_smul, add_smul]

/-- **The pairing does not see the cutoff** (`m ≥ 1`): for `u` homogeneous of degree `2n − m`
and test functions with `r^{2n}ψᵢ = Eχᵢ`, `χ₁ = χ₂` near the origin, `⟨u, ψ₁⟩ = ⟨u, ψ₂⟩`. With
`r^{2n}S = u` and `χ₁ − χ₂ = r^{2n}φ` (`exists_iterate_testNormSqMul_eq`),
`⟨u, ψ₁ − ψ₂⟩ = ⟨S, E(χ₁ − χ₂)⟩ = −⟨r^{2n}(E + m)S, φ⟩`, and `r^{2n}(E + m)S = (E + m − 2n)u = 0`.
-/
private theorem apply_eq_of_iterate_testNormSqMul_eq_testEulerAt (hm : 0 < m) (n : ℕ)
    {u : CliffordDist m} (hu : IsHomogeneousD (2 * n - m) u)
    {χ₁ χ₂ ψ₁ ψ₂ : 𝓓(euclideanOpens m, ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (hχ : ∀ y : EuclideanPoint m, ‖y‖ < δ → χ₁ y = χ₂ y)
    (h₁ : (⇑(testNormSqMul m))^[n] ψ₁ = testEulerAt 0 χ₁)
    (h₂ : (⇑(testNormSqMul m))^[n] ψ₂ = testEulerAt 0 χ₂) : u ψ₁ = u ψ₂ := by
  obtain ⟨S, -, hS⟩ := exists_iterate_eq_of_forall_exists (P := fun _ => True)
    (fun T _ => (exists_normSqMulD_eq hm T).imp fun _ h => ⟨trivial, h⟩) n (T := u) trivial
  obtain ⟨φ, hφ⟩ := exists_iterate_testNormSqMul_eq n (φ := χ₁ - χ₂) hδ
    fun y hy => by simp [hχ y hy]
  have hV : normSqMulD^[n] (eulerD S + (m : ℂ) • S) = 0 := by
    rw [iterate_map_add, normSqMulD_iterate_eulerD, linearMap_iterate_smul, hS,
      show eulerD u = _ from hu]
    module
  have h := LinearMap.congr_fun hV φ
  rw [normSqMulD_iterate_apply_test, hφ, LinearMap.zero_apply, LinearMap.add_apply,
    eulerD_apply_test, LinearMap.smul_apply, map_add, LinearMap.map_smul, ← Complex.coe_smul,
    Complex.ofReal_natCast] at h
  rw [← sub_eq_zero, ← map_sub, ← hS, normSqMulD_iterate_apply_test, iterate_map_sub, h₁, h₂,
    ← map_sub (testEulerAt 0)]
  linear_combination (norm := module) -h

/-- **Any cutoff gives the same pairing** (`m ≥ 1`): if `χ = 1` near the origin and
`r^{2n}ψ = Eχ`, then `⟨u, ψ⟩ = ⟨u, Eχ₀/r^{2n}⟩` for the bump `χ₀` of the moments and every `u`
homogeneous of degree `2n − m`. -/
private theorem apply_eq_fluxTestPow_of_cutoff (hm : 0 < m) (n : ℕ) {u : CliffordDist m}
    (hu : IsHomogeneousD (2 * n - m) u) {χ ψ : 𝓓(euclideanOpens m, ℝ)} {ε : ℝ} (hε : 0 < ε)
    (hχ : ∀ y : EuclideanPoint m, ‖y‖ < ε → χ y = 1)
    (hψ : ∀ y, rSq y ^ n * ψ y = testEulerAt 0 χ y) : u ψ = u (fluxTestPow m n) :=
  apply_eq_of_iterate_testNormSqMul_eq_testEulerAt hm n hu (lt_min hε one_pos)
    (fun y hy => by
      rw [hχ y (lt_of_lt_of_le hy (min_le_left _ _))]
      exact ((originBump m).one_of_mem_closedBall
        (mem_closedBall_zero_iff.2 (lt_of_lt_of_le hy (min_le_right _ _)).le)).symm)
    (by ext y; rw [coe_iterate_testNormSqMul]; exact hψ y) (iterate_testNormSqMul_fluxTestPow n)

/-- **Corollary 6.4 does not depend on the cutoff, `xⁿ`** (`m ≥ 1`): for `T` homogeneous of
degree `n − m − j₀`, `|β| = j₀`, `χ = 1` near the origin and `r^{2n}ψ = Eχ`,
`⟨x^β xⁿT, ψ⟩ = ⟨x^β xⁿT, ψₙ⟩`. -/
theorem coordMulPowD_vecMulD_iterate_apply_eq_of_cutoff (hm : 0 < m) {n j₀ : ℕ}
    {T : CliffordDist m} (hT : IsHomogeneousD (n - m - j₀) T) {β : Fin m → ℕ}
    (hβ : ∑ j, β j = j₀) {χ ψ : 𝓓(euclideanOpens m, ℝ)} {ε : ℝ} (hε : 0 < ε)
    (hχ : ∀ y : EuclideanPoint m, ‖y‖ < ε → χ y = 1)
    (hψ : ∀ y, rSq y ^ n * ψ y = testEulerAt 0 χ y) :
    coordMulPowD β (vecMulD^[n] T) ψ = coordMulPowD β (vecMulD^[n] T) (fluxTestPow m n) := by
  have h := (hT.vecMulD_iterate n).coordMulPowD β
  rw [← Nat.cast_sum, hβ] at h
  exact apply_eq_fluxTestPow_of_cutoff hm n (by convert h using 2; ring) hε hχ hψ

/-- **Corollary 6.4 does not depend on the cutoff, `r^{2n}`** (`m ≥ 1`): for `T` homogeneous of
degree `2n − m − j₀`, `|β| = j₀`, `χ = 1` near the origin and `r^{2n}ψ = Eχ`,
`⟨x^β T, ψ⟩ = ⟨x^β T, ψₙ⟩`. -/
theorem coordMulPowD_apply_eq_of_cutoff (hm : 0 < m) {n j₀ : ℕ} {T : CliffordDist m}
    (hT : IsHomogeneousD (2 * n - m - j₀) T) {β : Fin m → ℕ} (hβ : ∑ j, β j = j₀)
    {χ ψ : 𝓓(euclideanOpens m, ℝ)} {ε : ℝ} (hε : 0 < ε)
    (hχ : ∀ y : EuclideanPoint m, ‖y‖ < ε → χ y = 1)
    (hψ : ∀ y, rSq y ^ n * ψ y = testEulerAt 0 χ y) :
    coordMulPowD β T ψ = coordMulPowD β T (fluxTestPow m n) := by
  have h := hT.coordMulPowD β
  rw [← Nat.cast_sum, hβ] at h
  exact apply_eq_fluxTestPow_of_cutoff hm n (by convert h using 2; ring) hε hχ hψ

/-- **Corollary 6.4 with any cutoff, `xⁿ`** (`m ≥ 1`): for `T` continuous and homogeneous of
degree `k = n − m − j₀`, `χ = 1` near the origin and `ψ = Eχ/r^{2n}`, `xⁿS = T` has a continuous
solution homogeneous of degree `k − n` iff `⟨x^β xⁿT, ψ⟩ = 0` for every `|β| = j₀`. -/
theorem exists_homogeneous_vecMulD_iterate_iff_flux_of_cutoff (hm : 0 < m) (n j₀ : ℕ)
    {T : CliffordDist m} (hTc : IsContinuousD T) (hT : IsHomogeneousD (n - m - j₀) T)
    {χ ψ : 𝓓(euclideanOpens m, ℝ)} {ε : ℝ} (hε : 0 < ε)
    (hχ : ∀ y : EuclideanPoint m, ‖y‖ < ε → χ y = 1)
    (hψ : ∀ y, rSq y ^ n * ψ y = testEulerAt 0 χ y) :
    (∃ S, vecMulD^[n] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (n - m - j₀ - n) S) ↔
      ∀ β : Fin m → ℕ, ∑ j, β j = j₀ → coordMulPowD β (vecMulD^[n] T) ψ = 0 := by
  rw [exists_homogeneous_vecMulD_iterate_iff_flux hm n j₀ hTc hT]
  exact forall₂_congr fun β hβ => by
    rw [coordMulPowD_vecMulD_iterate_apply_eq_of_cutoff hm hT hβ hε hχ hψ]

/-- **Corollary 6.4 with any cutoff, `r^{2n}`** (`m ≥ 1`): for `T` continuous and homogeneous of
degree `k = 2n − m − j₀`, `χ = 1` near the origin and `ψ = Eχ/r^{2n}`, `r^{2n}S = T` has a
continuous solution homogeneous of degree `k − 2n` iff `⟨x^β T, ψ⟩ = 0` for every `|β| = j₀`. -/
theorem exists_homogeneous_normSqMulD_iterate_iff_flux_of_cutoff (hm : 0 < m) (n j₀ : ℕ)
    {T : CliffordDist m} (hTc : IsContinuousD T) (hT : IsHomogeneousD (2 * n - m - j₀) T)
    {χ ψ : 𝓓(euclideanOpens m, ℝ)} {ε : ℝ} (hε : 0 < ε)
    (hχ : ∀ y : EuclideanPoint m, ‖y‖ < ε → χ y = 1)
    (hψ : ∀ y, rSq y ^ n * ψ y = testEulerAt 0 χ y) :
    (∃ S, normSqMulD^[n] S = T ∧ IsContinuousD S ∧
        IsHomogeneousD (2 * n - m - j₀ - 2 * n) S) ↔
      ∀ β : Fin m → ℕ, ∑ j, β j = j₀ → coordMulPowD β T ψ = 0 := by
  rw [exists_homogeneous_normSqMulD_iterate_iff_flux hm n j₀ hTc hT]
  exact forall₂_congr fun β hβ => by
    rw [coordMulPowD_apply_eq_of_cutoff hm hT hβ hε hχ hψ]

end DivisionByX
