/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.FinitePartHolomorphic
public import ClassicalAnalysis.DistributionTheory.MonomialPseudofunction
public import ClassicalAnalysis.Calculus.ElementaryAnalysis
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The continuation of `x₊^μ` at a removable singularity

[BDeS04b, §3]: at the points where the Taylor coefficient of the test function vanishes, the poles of
the continuation `F_N(s) = mellin R_N s + ∑_{k≤N} c_k/(s + k)` of
`ClassicalAnalysis/DistributionTheory/HalfLinePowerResidues.lean` are removable, and the value there is the finite
part with the Taylor polynomial subtracted on `(0, 1]` only, which is the monomial pseudofunction
(`ClassicalAnalysis/DistributionTheory/MonomialPseudofunction.lean`). This is what makes the limits defining
`T*_{−m−2l−1}` and `U*_{−m−2l}` of [BDeS04b, §3] "exactly the monomial pseudofunctions".

* `continuousAt_halfLinePowerCont_of_coeff_eq_zero` — `F_N` is continuous at `s = −k`, `k < N`,
  when `c_k = 0`;
* `tendsto_halfLinePowerCont_sub` — at a pole `s = −k`, `k < N`, `F_N(s) − c_k/(s + k) → F_N(−k)`:
  the value of `F_N` at `−k`, its term `c_k/0` dropped, is the constant Laurent coefficient;
* `ofReal_finitePartTrunc_eq_halfLinePowerCont` — for real `g`, smooth with compact support, and
  real `μ` with `μ + N + 1 > −1`, `F_N(μ + 1)` is the real finite part
  `∫₀¹ x^μ(g − ∑_{j≤N} c_j xʲ) + ∫₁^∞ x^μ g + ∑_{j≤N} c_j/(μ + j + 1)` (a vanishing denominator
  dropping its term).
* `tendsto_finitePartCont_sub_finitePartPow` — the same in the variable `μ`: the constant Laurent
  coefficient of `⟨Fp x₊^μ, g⟩` at `μ = −n − 1` is the pseudofunction `⟨Fp x₊^{−n−1}, g⟩`;
  `eq_mul_pseudofunction_of_removable` — a function continuous at `s₀` that is `c(s)⟨Fp x₊^{s+a}, G⟩`
  near `s₀` takes the pseudofunction value at a removable pole;
* `isBigO_rpow_of_hasCompactSupport`, `finitePartGammaCont_ofReal` — for real `φ`, smooth with
  compact support, the hypotheses of `ClassicalAnalysis/DistributionTheory/FinitePartHolomorphic.lean` hold and
  `⟨x₊^μ/Γ(μ + 1), φ⟩` is entire, with its values; `eqOn_compl_of_eqOn_real_Ioo` — the identity
  theorem from a real interval off a countable set.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Asymptotics MeasureTheory
open scoped ContDiff

namespace ClassicalAnalysis

/-- **The continuation is continuous at a removable singularity**: if the Taylor coefficient
`c_k` of `φ` vanishes, `k < N`, then `F_N` is continuous at `s = −k`. -/
theorem continuousAt_halfLinePowerCont_of_coeff_eq_zero {φ : ℝ → ℂ} {N : ℕ}
    (hφ : ContDiff ℝ N φ) (hφ_top : ∀ a : ℝ, φ =O[atTop] (· ^ (-a))) {k : ℕ} (hk : k < N)
    (h0 : halfLineTaylorCoeff φ k = 0) :
    ContinuousAt (halfLinePowerCont φ N) (-(k : ℂ)) := by
  have hmel := (differentiableAt_mellin_halfLineRemainder hφ hφ_top (s := -(k : ℂ))
    (by
      simp only [Complex.neg_re, Complex.natCast_re]
      have : (k : ℝ) < N := by exact_mod_cast hk
      linarith)).continuousAt
  refine hmel.add (tendsto_finsetSum _ fun j _ => ?_)
  rcases eq_or_ne j k with rfl | hjk
  · simp only [h0, zero_div]
    exact tendsto_const_nhds
  · refine continuousAt_const.div (continuousAt_id.add continuousAt_const) ?_
    intro h
    apply hjk
    have : (j : ℂ) = k := by linear_combination h
    exact_mod_cast this

/-- **The constant Laurent coefficient at a pole**: for `k < N`,
`F_N(s) − c_k/(s + k) → F_N(−k)` as `s → −k`, the value `F_N(−k)` dropping the term `c_k/0`. -/
theorem tendsto_halfLinePowerCont_sub {φ : ℝ → ℂ} {N : ℕ}
    (hφ : ContDiff ℝ N φ) (hφ_top : ∀ a : ℝ, φ =O[atTop] (· ^ (-a))) {k : ℕ} (hk : k < N) :
    Tendsto (fun s => halfLinePowerCont φ N s - halfLineTaylorCoeff φ k / (s + k))
      (𝓝[≠] (-(k : ℂ))) (𝓝 (halfLinePowerCont φ N (-(k : ℂ)))) := by
  set G : ℂ → ℂ := fun s => mellin (halfLineRemainder φ N) s +
    ∑ j ∈ Finset.range (N + 1), if j = k then 0 else halfLineTaylorCoeff φ j / (s + j) with hGdef
  have hG : ContinuousAt G (-(k : ℂ)) := by
    refine (differentiableAt_mellin_halfLineRemainder hφ hφ_top (s := -(k : ℂ)) ?_).continuousAt.add
      (tendsto_finsetSum _ fun j _ => ?_)
    · simp only [Complex.neg_re, Complex.natCast_re]
      have : (k : ℝ) < N := by exact_mod_cast hk
      linarith
    · split_ifs with hjk
      · exact tendsto_const_nhds
      · refine continuousAt_const.div (continuousAt_id.add continuousAt_const) ?_
        intro h
        apply hjk
        have : (j : ℂ) = k := by linear_combination h
        exact_mod_cast this
  have hkmem : k ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
  have hval : G (-(k : ℂ)) = halfLinePowerCont φ N (-(k : ℂ)) := by
    simp only [hGdef, halfLinePowerCont]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hjk
    · subst hjk; simp
    · rfl
  rw [← hval]
  refine (hG.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  simp only [hGdef, halfLinePowerCont]
  rw [add_sub_assoc, ← Finset.sum_erase_add _ _ hkmem, ← Finset.sum_erase_add _ _ hkmem,
    ite_eq_left rfl, add_zero, add_sub_cancel_right]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [ite_eq_right (Finset.ne_of_mem_erase hj)]

/-- **The continuation at a real point is the finite part with the Taylor polynomial subtracted
on `(0, 1]`**: for `g` real, smooth with compact support, and `μ + N + 1 > −1`,
`F_N(μ + 1) = ∫₀¹ x^μ(g − ∑_{j≤N} c_j xʲ) + ∫₁^∞ x^μ g + ∑_{j≤N} c_j/(μ + j + 1)`. -/
theorem ofReal_finitePartTrunc_eq_halfLinePowerCont {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) {N : ℕ} {μ : ℝ} (h : -1 < μ + (N + 1 : ℕ)) :
    ((finitePartTrunc (N + 1) μ g : ℝ) : ℂ) =
      halfLinePowerCont (fun x => (g x : ℂ)) N (μ + 1) := by
  set c : ℕ → ℝ := fun k => iteratedDeriv k g 0 / (k.factorial : ℝ) with hcdef
  have hcoef : ∀ k, halfLineTaylorCoeff (fun x => (g x : ℂ)) k = (c k : ℂ) := fun k => by
    rw [halfLineTaylorCoeff, iteratedDeriv_ofReal_comp hg, hcdef]
    push_cast
    rfl
  have hTc : ∀ t, taylorAtZero g (N + 1) t = ∑ k ∈ Finset.range (N + 1), c k * t ^ k := fun t => rfl
  set r : ℝ → ℝ := fun t => g t - indicator (Ioc 0 1)
    (fun t => ∑ k ∈ Finset.range (N + 1), c k * t ^ k) t with hr
  have hR : ∀ t, halfLineRemainder (fun x => (g x : ℂ)) N t = (r t : ℂ) := fun t => by
    simp only [halfLineRemainder, halfLineMonomial, hcoef, hr]
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · simp [indicator_of_mem ht]
    · simp [indicator_of_notMem ht]
  have hmellin : mellin (halfLineRemainder (fun x => (g x : ℂ)) N) ((μ : ℂ) + 1) =
      ((∫ t in Ioi (0 : ℝ), t ^ μ * r t : ℝ) : ℂ) := by
    rw [mellin, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [hR, add_sub_cancel_right, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_cpow (le_of_lt ht)]
  have hsum : ∑ k ∈ Finset.range (N + 1), halfLineTaylorCoeff (fun x => (g x : ℂ)) k /
      ((μ : ℂ) + 1 + k) = ((∑ k ∈ Finset.range (N + 1), c k / (μ + k + 1) : ℝ) : ℂ) := by
    push_cast
    simp only [hcoef]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring_nf
  rw [halfLinePowerCont, hmellin, hsum, ← Complex.ofReal_add, Complex.ofReal_inj, finitePartTrunc]
  congr 1
  have h1 : IntegrableOn (fun t => t ^ μ * (g t - taylorAtZero g (N + 1) t)) (Ioc 0 1) :=
    integrableOn_Ioc_finitePartTrunc hg h
  have h2 : IntegrableOn (fun t => t ^ μ * g t) (Ioi 1) :=
    integrableOn_Ioi_one_rpow_mul hg.continuous hc μ
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi (h1.congr_fun (fun t ht => ?_) measurableSet_Ioc)
    (h2.congr_fun (fun t ht => ?_) measurableSet_Ioi)]
  · congr 1
    · refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      simp only [hr, indicator_of_mem ht, hTc]
    · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [hr, indicator_of_notMem (fun h : t ∈ Ioc (0 : ℝ) 1 => absurd h.2 (not_le.2 ht)),
        sub_zero]
  · simp only [hr, indicator_of_mem ht, hTc]
  · simp only [hr, indicator_of_notMem (fun h : t ∈ Ioc (0 : ℝ) 1 => absurd h.2 (not_le.2 ht)),
      sub_zero]

/-! ## Real test functions: decay, the entire function, the values at the poles -/

/-- A compactly supported function decays faster than every power at `+∞`. -/
theorem isBigO_rpow_of_hasCompactSupport {g : ℝ → ℂ} (hc : HasCompactSupport g) (a : ℝ) :
    g =O[atTop] (· ^ (-a)) := by
  obtain ⟨R, -, hR⟩ := exists_eq_zero_of_lt_of_hasCompactSupport
    (hc.comp_left (g := Complex.re) Complex.zero_re)
  obtain ⟨R', -, hR'⟩ := exists_eq_zero_of_lt_of_hasCompactSupport
    (hc.comp_left (g := Complex.im) Complex.zero_im)
  refine (Asymptotics.isBigO_zero (· ^ (-a) : ℝ → ℝ) atTop).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (max R R')] with x hx
  exact (Complex.ext (by simpa using hR x ((le_max_left _ _).trans_lt hx))
    (by simpa using hR' x ((le_max_right _ _).trans_lt hx))).symm

/-- **[BDS04, §1]: `⟨x₊^μ/Γ(μ + 1), φ⟩` is an entire function**, `(∫₀^∞ x^μφ)/Γ(μ + 1)` for
`Re μ > −1`, `⟨Fp x₊^μ, φ⟩/Γ(μ + 1)` off the poles, and `⟨δ⁽ⁿ⁾, φ⟩ = (−1)ⁿφ⁽ⁿ⁾(0)` at
`μ = −n − 1`. -/
theorem finitePartGammaCont_ofReal {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    Differentiable ℂ (finitePartGammaCont fun x => (φ x : ℂ)) ∧
      (∀ μ : ℂ, -1 < μ.re → finitePartGammaCont (fun x => (φ x : ℂ)) μ =
        (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ μ * (φ t : ℂ)) / Complex.Gamma (μ + 1)) ∧
      (∀ μ : ℂ, (∀ n : ℕ, μ ≠ -(n : ℂ) - 1) → finitePartGammaCont (fun x => (φ x : ℂ)) μ =
        finitePartCont (fun x => (φ x : ℂ)) μ / Complex.Gamma (μ + 1)) ∧
      ∀ n : ℕ, finitePartGammaCont (fun x => (φ x : ℂ)) (-(n : ℂ) - 1) =
        (-1) ^ n * ((iteratedDeriv n φ 0 : ℝ) : ℂ) := by
  have hφc : ContDiff ℝ ∞ (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hdec := isBigO_rpow_of_hasCompactSupport (hc.comp_left Complex.ofReal_zero)
  refine ⟨differentiable_finitePartGammaCont hφc hdec,
    fun μ hμ => finitePartGammaCont_eq_integral hφc hdec hμ, fun μ hμ => ?_, fun n => ?_⟩
  · have hpole : ∀ m : ℕ, μ + 1 ≠ -m := fun m h => hμ m (by linear_combination h)
    rw [finitePartCont, mul_div_cancel_left₀ _ (Complex.Gamma_ne_zero hpole)]
  · rw [finitePartGammaCont_neg_natCast_sub_one hφc hdec, iteratedDeriv_ofReal_comp hφ]

/-- **The identity theorem from a real interval, on the complement of a countable set**: two
functions analytic off a countable set `P ⊆ ℂ`, equal on a real interval off `P`, are equal off `P`. -/
theorem eqOn_compl_of_eqOn_real_Ioo {P : Set ℂ} (hP : Set.Countable P) {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f Pᶜ) (hg : AnalyticOnNhd ℂ g Pᶜ) {a b : ℝ} (hab : a < b)
    (hsub : ∀ x : ℝ, a < x → x < b → (x : ℂ) ∉ P) (h : ∀ x : ℝ, a < x → x < b → f x = g x) :
    EqOn f g Pᶜ := by
  have hU : IsPreconnected Pᶜ :=
    (Set.Countable.isConnected_compl_of_one_lt_rank (by simp) hP).isPreconnected
  set c : ℝ := (a + b) / 2 with hc
  have hev : ∀ᶠ x : ℝ in 𝓝[≠] c, f x = g x := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show a < c by linarith)
      (show c < b by linarith))] with x hx using h x hx.1 hx.2
  have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] c) (𝓝[≠] (c : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun x hx => by
      simpa using hx
  exact hf.eqOn_of_preconnected_of_frequently_eq hg hU (hsub c (by linarith) (by linarith))
    (ht.frequently hev.frequently)

/-- **The value at a removable singularity is the monomial pseudofunction**: if `F` and `c` are
continuous at `s₀`, `F(s) = c(s) ⟨Fp x₊^{s+a}, G⟩` near `s₀` off the poles, `s₀ + a = −k − 1` and
`G^{(k)}(0) = 0` (`G` real, smooth with compact support), then
`F(s₀) = c(s₀) ⟨Fp x₊^{−k−1}, G⟩`, the pseudofunction. -/
theorem eq_mul_pseudofunction_of_removable {F c : ℂ → ℂ} {s₀ a : ℂ} (hF : ContinuousAt F s₀)
    (hc : ContinuousAt c s₀) {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    {k : ℕ} (hk : iteratedDeriv k G 0 = 0) (hs₀ : s₀ + a = -(k : ℂ) - 1)
    (hev : ∀ᶠ s in 𝓝[≠] s₀, (∀ n : ℕ, s + a + 1 ≠ -(n : ℂ)) ∧
      F s = c s * finitePartCont (fun x => (G x : ℂ)) (s + a)) :
    F s₀ = c s₀ * ((pseudofunction (k + 1) G : ℝ) : ℂ) := by
  have hGc' : ContDiff ℝ ∞ (fun x => (G x : ℂ)) := Complex.ofRealCLM.contDiff.comp hG
  have hdec := isBigO_rpow_of_hasCompactSupport (hGc.comp_left Complex.ofReal_zero)
  have hcoef : halfLineTaylorCoeff (fun x => (G x : ℂ)) k = 0 := by
    rw [halfLineTaylorCoeff, iteratedDeriv_ofReal_comp hG, hk]; simp
  have hH : ContinuousAt (halfLinePowerCont (fun x => (G x : ℂ)) (k + 1)) (-(k : ℂ)) :=
    continuousAt_halfLinePowerCont_of_coeff_eq_zero (hGc'.of_le (by exact_mod_cast le_top)) hdec
      (Nat.lt_succ_self k) hcoef
  have hH' : ContinuousAt (fun s => halfLinePowerCont (fun x => (G x : ℂ)) (k + 1) (s + a + 1))
      s₀ := by
    have hcomp : ContinuousAt (fun s : ℂ => s + a + 1) s₀ := by fun_prop
    have heq : s₀ + a + 1 = -(k : ℂ) := by rw [hs₀]; ring
    rw [← heq] at hH
    exact ContinuousAt.comp (g := halfLinePowerCont (fun x => (G x : ℂ)) (k + 1))
      (f := fun s : ℂ => s + a + 1) (x := s₀) hH hcomp
  have hre : ∀ᶠ s in 𝓝 s₀, -((k + 1 : ℕ) : ℝ) - 1 < (s + a).re := by
    have hcont : ContinuousAt (fun s : ℂ => (s + a).re) s₀ := by fun_prop
    have h0 : (s₀ + a).re = -(k : ℝ) - 1 := by rw [hs₀]; simp
    exact hcont.eventually (lt_mem_nhds (by
      show -((k + 1 : ℕ) : ℝ) - 1 < (s₀ + a).re
      rw [h0]; push_cast; linarith))
  have h1 : Tendsto F (𝓝[≠] s₀) (𝓝 (F s₀)) := hF.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun s => c s * halfLinePowerCont (fun x => (G x : ℂ)) (k + 1) (s + a + 1))
      (𝓝[≠] s₀) (𝓝 (c s₀ * halfLinePowerCont (fun x => (G x : ℂ)) (k + 1) (s₀ + a + 1))) :=
    (hc.mul hH').tendsto.mono_left nhdsWithin_le_nhds
  have h3 := tendsto_nhds_unique h1 (h2.congr' (by
    filter_upwards [hev, nhdsWithin_le_nhds hre] with s hs hsre
    rw [hs.2, finitePartCont_eq_halfLinePowerCont hGc' hdec hsre (fun n h => hs.1 n h)]))
  rw [h3, show s₀ + a + 1 = ((-(k + 1 : ℕ) : ℝ) : ℂ) + 1 by rw [hs₀]; push_cast; ring,
    ← ofReal_finitePartTrunc_eq_halfLinePowerCont hG hGc (by push_cast; linarith),
    ← finitePartPow_eq_finitePartTrunc hG hGc (by push_cast; linarith),
    show ((-(k + 1 : ℕ) : ℝ)) = -((k + 1 : ℕ) : ℝ) by push_cast; ring,
    finitePartPow_neg_natCast (Nat.succ_pos k)]

/-- **The constant Laurent coefficient of `Fp x₊^μ` at the pole `μ = −n − 1` is the monomial
pseudofunction** [BDS04, §1]: `⟨Fp x₊^μ, g⟩ − g⁽ⁿ⁾(0)/n!/(μ + n + 1) → ⟨Fp x₊^{−n−1}, g⟩`, for `g`
real, smooth with compact support. -/
theorem tendsto_finitePartCont_sub_finitePartPow {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (n : ℕ) :
    Tendsto (fun μ : ℂ => finitePartCont (fun x => (g x : ℂ)) μ -
        ((iteratedDeriv n g 0 / (n.factorial : ℝ) : ℝ) : ℂ) / (μ + n + 1))
      (𝓝[≠] (-(n : ℂ) - 1)) (𝓝 ((finitePartPow (-((n + 1 : ℕ) : ℝ)) g : ℝ) : ℂ)) := by
  have hφc : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
  have hcc : HasCompactSupport (fun x => (g x : ℂ)) := hc.comp_left Complex.ofReal_zero
  have hdec := isBigO_rpow_of_hasCompactSupport hcc
  have h := tendsto_halfLinePowerCont_sub (N := n + 1) (hφc.of_le (by exact_mod_cast le_top)) hdec
    (k := n) (by omega)
  have hshift := tendsto_add_const_nhdsNE 1 (-(n : ℂ) - 1)
  rw [show -(n : ℂ) - 1 + 1 = -(n : ℂ) by ring] at hshift
  have hval : halfLinePowerCont (fun x => (g x : ℂ)) (n + 1) (-(n : ℂ)) =
      ((finitePartPow (-((n + 1 : ℕ) : ℝ)) g : ℝ) : ℂ) := by
    rw [finitePartPow_eq_finitePartTrunc hg hc (N := n + 1 + 1) (by push_cast; linarith),
      ofReal_finitePartTrunc_eq_halfLinePowerCont hg hc (N := n + 1) (by push_cast; linarith)]
    congr 1
    push_cast
    ring
  rw [← hval]
  refine (h.comp hshift).congr' ?_
  have hball : Metric.ball (-(n : ℂ) - 1) (1 / 2) ∈ 𝓝[≠] (-(n : ℂ) - 1) :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by norm_num))
  filter_upwards [hball, self_mem_nhdsWithin] with μ hμb hμ
  have hpole : ∀ j : ℕ, μ + 1 ≠ -j := fun j hj => by
    have hd : dist μ (-(n : ℂ) - 1) = ‖((n : ℂ) - j)‖ := by
      rw [dist_eq_norm]; congr 1; linear_combination hj
    have hlt : ‖((n : ℂ) - j)‖ < 1 / 2 := hd ▸ Metric.mem_ball.1 hμb
    have hkm : (n : ℂ) - j = (((n : ℤ) - j : ℤ) : ℂ) := by push_cast; ring
    rw [hkm, Complex.norm_intCast] at hlt
    have hint : ((n : ℤ) - j) = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ |(((n : ℤ) - j : ℤ) : ℝ)| := by
        exact_mod_cast Int.one_le_abs hne
      linarith
    have hmk : j = n := by omega
    subst hmk
    exact hμ (by simp only [mem_singleton_iff]; linear_combination hj)
  have hre : -((n + 1 : ℕ) : ℝ) - 1 < μ.re := by
    have h1 := Metric.mem_ball.1 hμb
    rw [dist_eq_norm] at h1
    have h2 := Complex.abs_re_le_norm (μ - (-(n : ℂ) - 1))
    simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re, Complex.one_re] at h2
    have := neg_abs_le (μ.re - (-(n : ℝ) - 1))
    push_cast
    linarith
  simp only [Function.comp_apply]
  rw [finitePartCont_eq_halfLinePowerCont hφc hdec hre hpole, halfLineTaylorCoeff,
    iteratedDeriv_ofReal_comp hg]
  push_cast
  ring_nf

end ClassicalAnalysis
