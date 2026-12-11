/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.NormalizedRadial.Distributions
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Meromorphic.Basic

/-!
# `T_λ` and `U_λ` for complex `λ`

[Bra24a, Definition 1; Appendices 1–2]. For every `λ ∈ ℂ` and a real test function `φ`,

`⟨T_λ, φ⟩ = a_m ⟨Fp r₊^{λ+m−1}, Σ⁰[φ]⟩`,  `⟨U_λ, φ⟩ = a_m ⟨Fp r₊^{λ+m−1}, Σ¹[φ]⟩`,

with `Fp r₊^μ` the continuation of `⟨r₊^μ, ·⟩` off `μ = −1, −2, …` and the monomial
pseudofunction at `μ = −n` [BDS04, §1]. Here:

* `finitePartComplex` — `⟨Fp x₊^μ, g⟩` for complex `μ` and real `g`: the monomial pseudofunction
  (`finitePartPow`) at `μ = −n`, `n ≥ 1`, and the continuation `finitePartCont` elsewhere;
  `finitePartComplex_ofReal` — on the real axis it is `finitePartPow`, so the finite part of the
  strips and the pseudofunctions; `analyticAt_finitePartComplex` — holomorphic off `{−1, −2, …}`;
* `finitePartComplex_mul_id` — **the multiplication rule** `x Fp x₊^μ = Fp x₊^{μ+1}` for every
  `μ ∈ ℂ` [Bra24a, Lemma 4]; `finitePartComplex_add`, `finitePartComplex_const_mul`,
  `finitePartComplex_finsetSum` — linearity;
* `radialFamilyT`, `radialFamilyU` — `⟨T_λ, φ⟩` and `⟨U_λ, φ⟩ⱼ` for complex `λ`, equal to the
  library's real `T_s`, `U_s` off their genuine poles and to the pseudofunctions there
  (`radialFamilyT_ofReal`, `radialFamilyU_ofReal`);
* `radialFamilyT_coordMul`, `sum_radialFamilyU_coordMul`, `radialFamilyU_coordMul_comm` — **`xT_λ =
  U_{λ+1}`, `xU_λ = −T_{λ+1}`** for every `λ ∈ ℂ`, in coordinates: `⟨T_λ, xⱼφ⟩ = ⟨U_{λ+1}, φ⟩ⱼ`,
  `∑ⱼ ⟨U_λ, xⱼφ⟩ⱼ = ⟨T_{λ+1}, φ⟩` and `⟨U_λ, xⱼφ⟩ₖ = ⟨U_λ, xₖφ⟩ⱼ`;
* `neg_radialFamilyT_coordDeriv`, `sum_radialFamilyU_coordDeriv`, `radialFamilyU_coordDeriv_comm`
  — **`∂T_λ = λU_{λ−1}` and `∂U_λ = −(λ + m − 1)T_{λ−1}`** off the exceptional values, for complex
  `λ`, by the identity theorem from the real axis (`ClassicalAnalysis/RadialDistribution/FinitePartRadialPseudofunction.lean`),
  and `neg_radialFamilyT_coordDeriv_exceptional`, `sum_radialFamilyU_coordDeriv_exceptional`,
  `sum_radialFamilyU_coordDeriv_one_sub` their exceptional forms.

[Bra24a, Appendix 1] for complex exponents: `x Fp x₊^μ = Fp x₊^{μ+1}` (`finitePartComplex_id_mul`,
Lemma 4), `−⟨Fp x₊^μ, g′⟩ = μ⟨Fp x₊^{μ−1}, g⟩` and its exceptional cases
(`neg_finitePartComplex_deriv`, `neg_finitePartComplex_zero_deriv`,
`neg_finitePartComplex_neg_natCast_deriv`, Lemma 5), `⟨Fp x₊^{μ−k}, x^k h⟩ = ⟨Fp x₊^μ, h⟩`
(`finitePartComplex_sub_natCast_pow_mul`, Lemma 6), the limit forms
`finitePartComplex_ofReal_eq_tendsto` ((116)) and `pseudofunction_tendsto`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ClassicalAnalysis

variable {m : ℕ}

/-! ## `Fp x₊^μ` for complex `μ` -/

/-- **`⟨Fp x₊^μ, g⟩` for complex `μ`** [Bra24a, Appendix 1, (116)]: the continuation of
`∫₀^∞ x^μ g` off `μ = −1, −2, …`, and the monomial pseudofunction at `μ = −n`, `n ≥ 1`. -/
def finitePartComplex (μ : ℂ) (g : ℝ → ℝ) : ℂ := by
  classical
  exact if ∃ n : ℕ, 0 < n ∧ μ = -(n : ℂ) then ((finitePartPow μ.re g : ℝ) : ℂ)
    else finitePartCont (fun x => (g x : ℂ)) μ

theorem finitePartComplex_of_pole {μ : ℂ} (h : ∃ n : ℕ, 0 < n ∧ μ = -(n : ℂ)) (g : ℝ → ℝ) :
    finitePartComplex μ g = ((finitePartPow μ.re g : ℝ) : ℂ) := by
  simp only [finitePartComplex, h, ↓reduceIte]

theorem finitePartComplex_of_not_pole {μ : ℂ} (h : ∀ n : ℕ, 0 < n → μ ≠ -(n : ℂ)) (g : ℝ → ℝ) :
    finitePartComplex μ g = finitePartCont (fun x => (g x : ℂ)) μ := by
  have hn : ¬ ∃ n : ℕ, 0 < n ∧ μ = -(n : ℂ) := by rintro ⟨n, hn, h'⟩; exact h n hn h'
  simp only [finitePartComplex, hn, ↓reduceIte]

variable {g : ℝ → ℝ}

/-- **On the real axis `finitePartComplex` is `finitePartPow`**: the finite part of the strip
`−n − 1 < μ < −n`, the integral for `μ > −1`, and the pseudofunction at `μ = −n`. -/
theorem finitePartComplex_ofReal (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (μ : ℝ) :
    finitePartComplex μ g = ((finitePartPow μ g : ℝ) : ℂ) := by
  by_cases h : ∃ n : ℕ, 0 < n ∧ (μ : ℂ) = -(n : ℂ)
  · rw [finitePartComplex_of_pole h, Complex.ofReal_re]
  · push Not at h
    have h' : ∀ n : ℕ, 0 < n → μ ≠ -(n : ℝ) := fun n hn he => h n hn (by rw [he]; push_cast; ring)
    rw [finitePartComplex_of_not_pole h, finitePartPow_of_ne h']
    by_cases hμ : -1 < μ
    · rw [Nat.floor_eq_zero.2 (by linarith)]
      exact (finitePartCont_ofReal hg hc).2.2.2.1 0 μ (by simpa using hμ) (Or.inl rfl)
    · push Not at hμ
      have hN := Nat.floor_le (show (0 : ℝ) ≤ -μ by linarith)
      have hN' := Nat.lt_floor_add_one (-μ)
      have hne : (⌊-μ⌋₊ : ℝ) ≠ -μ := fun he => by
        have hpos : 0 < ⌊-μ⌋₊ := by
          by_contra h0; push Not at h0
          rw [Nat.le_zero.1 h0] at he; simp at he; linarith
        exact h' ⌊-μ⌋₊ hpos (by linarith)
      exact (finitePartCont_ofReal hg hc).2.2.2.1 ⌊-μ⌋₊ μ (by linarith)
        (Or.inr (by have := lt_of_le_of_ne hN hne; linarith))

/-- The poles `{−1, −2, …}` form a closed set. -/
theorem isClosed_negNatPoles : IsClosed {μ : ℂ | ∃ n : ℕ, 0 < n ∧ μ = -(n : ℂ)} := by
  have hZ : IsClosed (Set.range (Int.cast : ℤ → ℂ)) := Complex.isClosed_range_intCast
  have hset : {μ : ℂ | ∃ n : ℕ, 0 < n ∧ μ = -(n : ℂ)} =
      Set.range (Int.cast : ℤ → ℂ) ∩ {μ | μ.re ≤ -1} := by
    ext μ
    constructor
    · rintro ⟨n, hn, rfl⟩
      refine ⟨⟨-(n : ℤ), by push_cast; ring⟩, ?_⟩
      show (-(n : ℂ)).re ≤ -1
      simp only [Complex.neg_re, Complex.natCast_re]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    · rintro ⟨⟨k, rfl⟩, hk⟩
      change ((k : ℂ)).re ≤ -1 at hk
      simp only [Complex.intCast_re] at hk
      have hk' : k ≤ -1 := by exact_mod_cast hk
      refine ⟨(-k).toNat, by omega, ?_⟩
      have : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      have h3 : (((-k).toNat : ℕ) : ℂ) = ((-k : ℤ) : ℂ) := by exact_mod_cast this
      rw [h3]; push_cast; ring
  rw [hset]
  exact hZ.inter (isClosed_le Complex.continuous_re continuous_const)

/-- Off the poles, `finitePartComplex` is the continuation near `μ`. -/
theorem finitePartComplex_eventuallyEq {μ : ℂ} (h : ∀ n : ℕ, 0 < n → μ ≠ -(n : ℂ)) (g : ℝ → ℝ) :
    (fun ν => finitePartComplex ν g) =ᶠ[𝓝 μ] finitePartCont (fun x => (g x : ℂ)) := by
  have hmem : {μ : ℂ | ∃ n : ℕ, 0 < n ∧ μ = -(n : ℂ)}ᶜ ∈ 𝓝 μ :=
    isClosed_negNatPoles.isOpen_compl.mem_nhds (by rintro ⟨n, hn, he⟩; exact h n hn he)
  filter_upwards [hmem] with ν hν
  exact finitePartComplex_of_not_pole (fun n hn he => hν ⟨n, hn, he⟩) g

/-- **`Fp x₊^μ` is holomorphic off `μ = −1, −2, …`**. -/
theorem analyticAt_finitePartComplex (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {μ : ℂ}
    (h : ∀ n : ℕ, 0 < n → μ ≠ -(n : ℂ)) : AnalyticAt ℂ (fun ν => finitePartComplex ν g) μ := by
  have hgc : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
  have hdec := isBigO_rpow_of_hasCompactSupport (hc.comp_left Complex.ofReal_zero)
  refine (analyticAt_finitePartCont hgc hdec
    fun n hn => h (n + 1) n.succ_pos (by rw [hn]; push_cast; ring)).congr
    (finitePartComplex_eventuallyEq h g).symm

/-- Near a pole `μ = −n − 1`, off the pole itself, `μ` is not a pole. -/
theorem eventually_not_negNatPole (n : ℕ) :
    ∀ᶠ μ in 𝓝[≠] (-(n : ℂ) - 1), ∀ k : ℕ, 0 < k → μ ≠ -(k : ℂ) := by
  have h := eventually_ne_neg_sub_natCast (m := 1) n
  rw [show -((1 : ℕ) : ℂ) - n = -(n : ℂ) - 1 by push_cast; ring] at h
  filter_upwards [h] with μ hμ k hk he
  exact hμ (k - 1) (by rw [he, Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring)

/-- **The residues of `Fp x₊^μ`** [Bra24a, Appendix 2], for real `g`, smooth with compact support:
`(μ + n + 1)⟨Fp x₊^μ, g⟩ → g⁽ⁿ⁾(0)/n!` as `μ → −n − 1`, i.e.
`Res_{μ=−n−1} Fp x₊^μ = (−1)ⁿ/n! δ⁽ⁿ⁾`. -/
theorem tendsto_mul_finitePartComplex (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (n : ℕ) :
    Tendsto (fun μ => (μ + n + 1) * finitePartComplex μ g) (𝓝[≠] (-(n : ℂ) - 1))
      (𝓝 ((iteratedDeriv n g 0 / n.factorial : ℝ) : ℂ)) := by
  have hgc : ContDiff ℝ ∞ (fun x => (g x : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
  have h := tendsto_mul_finitePartCont hgc
    (isBigO_rpow_of_hasCompactSupport (hc.comp_left Complex.ofReal_zero)) n
  rw [halfLineTaylorCoeff, iteratedDeriv_ofReal_comp hg] at h
  rw [Complex.ofReal_div, Complex.ofReal_natCast]
  refine h.congr' ?_
  filter_upwards [eventually_not_negNatPole n] with μ hμ
  rw [finitePartComplex_of_not_pole hμ]

/-- **A removable singularity of `Fp x₊^μ`** [Bra24a, §8, p. 23; Appendix 2]: if `g⁽ⁿ⁾(0) = 0`,
`μ ↦ ⟨Fp x₊^μ, g⟩` is continuous at `μ = −n − 1`, the limit being its value there, the monomial
pseudofunction. -/
theorem continuousAt_finitePartComplex_of_removable (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) {n : ℕ} (h0 : iteratedDeriv n g 0 = 0) :
    ContinuousAt (fun μ => finitePartComplex μ g) (-(n : ℂ) - 1) := by
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
  have h := tendsto_finitePartCont_sub_finitePartPow hg hc n
  simp only [h0, zero_div, Complex.ofReal_zero, sub_zero] at h
  rw [finitePartComplex_of_pole ⟨n + 1, n.succ_pos, by push_cast; ring⟩,
    show (-(n : ℂ) - 1).re = -((n + 1 : ℕ) : ℝ) by simp; ring]
  refine h.congr' ?_
  filter_upwards [eventually_not_negNatPole n] with μ hμ
  rw [finitePartComplex_of_not_pole hμ]

/-- **`Fp x₊^μ` is meromorphic in `μ ∈ ℂ`** [Bra24a, Appendix 2]: holomorphic off `{−1, −2, …}`
and `(μ + n + 1)²⟨Fp x₊^μ, g⟩` holomorphic at `μ = −n − 1`. -/
theorem meromorphicAt_finitePartComplex (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (μ : ℂ) : MeromorphicAt (fun ν => finitePartComplex ν g) μ := by
  by_cases h : ∃ n : ℕ, 0 < n ∧ μ = -(n : ℂ)
  · obtain ⟨n, hn, rfl⟩ := h
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [show -(((k + 1 : ℕ)) : ℂ) = -(k : ℂ) - 1 by push_cast; ring]
    refine ⟨2, Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_⟩
    · filter_upwards [eventually_not_negNatPole k] with ν hν
      exact ((differentiableAt_id.sub_const _).pow 2).smul
        (analyticAt_finitePartComplex hg hc hν).differentiableAt
    · rw [← continuousWithinAt_compl_self, ContinuousWithinAt, sub_self,
        zero_pow two_ne_zero, zero_smul]
      have h1 : Tendsto (fun ν : ℂ => ν - (-(k : ℂ) - 1)) (𝓝[≠] (-(k : ℂ) - 1)) (𝓝 0) := by
        have hc : Continuous fun ν : ℂ => ν - (-(k : ℂ) - 1) := by fun_prop
        simpa using (hc.tendsto (-(k : ℂ) - 1)).mono_left nhdsWithin_le_nhds
      have h2 := h1.mul (tendsto_mul_finitePartComplex hg hc k)
      rw [zero_mul] at h2
      refine h2.congr fun ν => ?_
      rw [smul_eq_mul]
      ring
  · exact (analyticAt_finitePartComplex hg hc fun n hn he => h ⟨n, hn, he⟩).meromorphicAt

/-- `μ + c` with `c` an integer is a pole only when `μ` is an integer. -/
theorem not_pole_of_notMem_intRange {μ : ℂ} (hμ : μ ∉ Set.range (Int.cast : ℤ → ℂ)) (c : ℤ) :
    ∀ n : ℕ, 0 < n → μ + c ≠ -(n : ℂ) := fun n _ he =>
  hμ ⟨-n - c, by push_cast; linear_combination -he⟩

/-- **The identity theorem from the real axis**: two functions analytic off the integers and equal
at the real non-integers are equal off the integers. -/
theorem eqOn_of_real_of_notMem_intRange {f h : ℂ → ℂ}
    (hf : ∀ z ∉ Set.range (Int.cast : ℤ → ℂ), AnalyticAt ℂ f z)
    (hh : ∀ z ∉ Set.range (Int.cast : ℤ → ℂ), AnalyticAt ℂ h z)
    (hreal : ∀ x : ℝ, (x : ℂ) ∉ Set.range (Int.cast : ℤ → ℂ) → f x = h x) {z : ℂ}
    (hz : z ∉ Set.range (Int.cast : ℤ → ℂ)) : f z = h z := by
  have hnot : ∀ x : ℝ, (1 / 4 : ℝ) < x → x < 3 / 4 → (x : ℂ) ∉ Set.range (Int.cast : ℤ → ℂ) :=
    fun x h1 h2 ⟨k, hk⟩ => by
      have hk' : (k : ℝ) = x := by exact_mod_cast hk
      rcases lt_or_ge k 1 with hk1 | hk1
      · have : k ≤ 0 := by omega
        have : (k : ℝ) ≤ 0 := by exact_mod_cast this
        linarith
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        linarith
  exact eqOn_compl_of_eqOn_real_Ioo (Set.countable_range _) (fun z hz => hf z hz)
    (fun z hz => hh z hz) (by norm_num) hnot (fun x h1 h2 => hreal x (hnot x h1 h2)) hz

/-- **The multiplication rule** [Bra24a, Lemma 4]: `x Fp x₊^μ = Fp x₊^{μ+1}` for every `μ ∈ ℂ`,
`⟨Fp x₊^μ, xg⟩ = ⟨Fp x₊^{μ+1}, g⟩`. -/
theorem finitePartComplex_mul_id (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (μ : ℂ) :
    finitePartComplex μ (fun x => x * g x) = finitePartComplex (μ + 1) g := by
  have hxg : ContDiff ℝ ∞ (fun x : ℝ => x * g x) := contDiff_id.mul hg
  by_cases hμ : μ ∈ Set.range (Int.cast : ℤ → ℂ)
  · obtain ⟨k, rfl⟩ := hμ
    rw [show ((k : ℂ)) = ((k : ℝ) : ℂ) by push_cast; ring,
      show ((k : ℝ) : ℂ) + 1 = (((k : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
      finitePartComplex_ofReal hxg hc.mul_left, finitePartComplex_ofReal hg hc,
      finitePartPow_mul_id hg hc]
  · refine eqOn_of_real_of_notMem_intRange (f := fun ν => finitePartComplex ν (fun x => x * g x))
      (h := fun ν => finitePartComplex (ν + 1) g) (fun z hz => ?_) (fun z hz => ?_)
      (fun x hx => ?_) hμ
    · exact analyticAt_finitePartComplex hxg hc.mul_left (by
        simpa using not_pole_of_notMem_intRange hz 0)
    · exact (analyticAt_finitePartComplex hg hc (by
        simpa using not_pole_of_notMem_intRange hz 1)).comp (by fun_prop)
    · rw [show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; ring,
        finitePartComplex_ofReal hxg hc.mul_left, finitePartComplex_ofReal hg hc,
        finitePartPow_mul_id hg hc]

/-- Linearity: `⟨Fp x₊^μ, g₁ + g₂⟩ = ⟨Fp x₊^μ, g₁⟩ + ⟨Fp x₊^μ, g₂⟩`. -/
theorem finitePartComplex_add {g₁ g₂ : ℝ → ℝ} (h₁ : ContDiff ℝ ∞ g₁) (c₁ : HasCompactSupport g₁)
    (h₂ : ContDiff ℝ ∞ g₂) (c₂ : HasCompactSupport g₂) (μ : ℂ) :
    finitePartComplex μ (fun x => g₁ x + g₂ x) =
      finitePartComplex μ g₁ + finitePartComplex μ g₂ := by
  have h₁₂ : ContDiff ℝ ∞ (fun x => g₁ x + g₂ x) := h₁.add h₂
  have c₁₂ : HasCompactSupport (fun x => g₁ x + g₂ x) := c₁.add c₂
  by_cases hμ : μ ∈ Set.range (Int.cast : ℤ → ℂ)
  · obtain ⟨k, rfl⟩ := hμ
    rw [show ((k : ℂ)) = ((k : ℝ) : ℂ) by push_cast; ring, finitePartComplex_ofReal h₁₂ c₁₂,
      finitePartComplex_ofReal h₁ c₁, finitePartComplex_ofReal h₂ c₂,
      finitePartPow_add h₁ c₁ h₂ c₂]
    push_cast; ring
  · refine eqOn_of_real_of_notMem_intRange
      (f := fun ν => finitePartComplex ν (fun x => g₁ x + g₂ x))
      (h := fun ν => finitePartComplex ν g₁ + finitePartComplex ν g₂) (fun z hz => ?_)
      (fun z hz => ?_) (fun x hx => ?_) hμ
    · exact analyticAt_finitePartComplex h₁₂ c₁₂ (by simpa using not_pole_of_notMem_intRange hz 0)
    · have h0 := not_pole_of_notMem_intRange hz 0
      simp only [Int.cast_zero, add_zero] at h0
      exact (analyticAt_finitePartComplex h₁ c₁ h0).add (analyticAt_finitePartComplex h₂ c₂ h0)
    · rw [finitePartComplex_ofReal h₁₂ c₁₂, finitePartComplex_ofReal h₁ c₁,
        finitePartComplex_ofReal h₂ c₂, finitePartPow_add h₁ c₁ h₂ c₂]
      push_cast; ring

/-- Linearity: `⟨Fp x₊^μ, c g⟩ = c ⟨Fp x₊^μ, g⟩`. -/
theorem finitePartComplex_const_mul (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (c : ℝ)
    (μ : ℂ) : finitePartComplex μ (fun x => c * g x) = c * finitePartComplex μ g := by
  have hcg : ContDiff ℝ ∞ (fun x => c * g x) := contDiff_const.mul hg
  have hcc : HasCompactSupport (fun x => c * g x) := hc.mul_left
  by_cases hμ : μ ∈ Set.range (Int.cast : ℤ → ℂ)
  · obtain ⟨k, rfl⟩ := hμ
    rw [show ((k : ℂ)) = ((k : ℝ) : ℂ) by push_cast; ring, finitePartComplex_ofReal hcg hcc,
      finitePartComplex_ofReal hg hc, finitePartPow_const_mul hg hc]
    push_cast; ring
  · refine eqOn_of_real_of_notMem_intRange (f := fun ν => finitePartComplex ν (fun x => c * g x))
      (h := fun ν => (c : ℂ) * finitePartComplex ν g) (fun z hz => ?_) (fun z hz => ?_)
      (fun x hx => ?_) hμ
    · exact analyticAt_finitePartComplex hcg hcc (by simpa using not_pole_of_notMem_intRange hz 0)
    · exact analyticAt_const.mul (analyticAt_finitePartComplex hg hc (by
        simpa using not_pole_of_notMem_intRange hz 0))
    · rw [finitePartComplex_ofReal hcg hcc, finitePartComplex_ofReal hg hc,
        finitePartPow_const_mul hg hc]
      push_cast; ring

/-- Linearity over a finite sum. -/
theorem finitePartComplex_finsetSum {ι : Type*} (s : Finset ι) {G : ι → ℝ → ℝ}
    (hG : ∀ i, ContDiff ℝ ∞ (G i)) (hGc : ∀ i, HasCompactSupport (G i)) (μ : ℂ) :
    finitePartComplex μ (fun x => ∑ i ∈ s, G i x) = ∑ i ∈ s, finitePartComplex μ (G i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := finitePartComplex_const_mul (g := fun _ => (0 : ℝ)) contDiff_const
      HasCompactSupport.zero 0 μ
    simpa using this
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [finitePartComplex_add (hG a) (hGc a) (ContDiff.sum fun i _ => hG i)
      (hasCompactSupport_finsetSum s fun i _ => hGc i), ih]

/-! ## The spherical means against `xⱼ` -/

variable {φ : EuclideanPoint m → ℝ}

/-- `a_mΣ⁰[xⱼφ](r) = r a_mΣ¹ⱼ[φ](r)`. -/
theorem sphereIntegralRadial_coordMul (j : Fin m) (r : ℝ) :
    sphereIntegralRadial m (fun x => x j * φ x) r = r * sphereIntegralRadialCoord m j φ r := by
  rw [sphereIntegralRadial, sphereIntegralRadialCoord, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [Pi.smul_apply, euclideanSpaceEquiv_apply_coord, smul_eq_mul]
  ring

/-- `∑ⱼ a_mΣ¹ⱼ[xⱼφ](r) = r a_mΣ⁰[φ](r)`. -/
theorem sum_sphereIntegralRadialCoord_coordMul (hφ : Continuous φ) (r : ℝ) :
    ∑ j, sphereIntegralRadialCoord m j (fun x => x j * φ x) r = r * sphereIntegralRadial m φ r := by
  simp only [sphereIntegralRadialCoord, sphereIntegralRadial]
  rw [← integral_finsetSum _ fun j _ => integrable_sphereMeasure_of_continuous (by fun_prop),
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [Pi.smul_apply, euclideanSpaceEquiv_apply_coord, smul_eq_mul]
  have := sum_sq_coord_unitSphere w
  calc ∑ j, (w : EuclideanSpace ℝ (Fin m)) j * (r * (w : EuclideanSpace ℝ (Fin m)) j *
        φ (r • euclideanSpaceEquiv m w))
      = (∑ j, (w : EuclideanSpace ℝ (Fin m)) j ^ 2) * (r * φ (r • euclideanSpaceEquiv m w)) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by rw [this, one_mul]

/-- `a_mΣ¹ₖ[xⱼφ] = a_mΣ¹ⱼ[xₖφ]`. -/
theorem sphereIntegralRadialCoord_coordMul_comm (j k : Fin m) (r : ℝ) :
    sphereIntegralRadialCoord m k (fun x => x j * φ x) r =
      sphereIntegralRadialCoord m j (fun x => x k * φ x) r := by
  simp only [sphereIntegralRadialCoord]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [Pi.smul_apply, euclideanSpaceEquiv_apply_coord, smul_eq_mul]
  ring

/-! ## `T_λ` and `U_λ` for complex `λ` -/

variable (m) in
/-- **`⟨T_λ, φ⟩ = a_m ⟨Fp r₊^{λ+m−1}, Σ⁰[φ]⟩` for `λ ∈ ℂ`** [Bra24a, Definition 1]. -/
def radialFamilyT (s : ℂ) (φ : EuclideanPoint m → ℝ) : ℂ :=
  finitePartComplex (s + m - 1) (sphereIntegralRadial m φ)

variable (m) in
/-- **The coordinates `⟨U_λ, φ⟩ⱼ = a_m ⟨Fp r₊^{λ+m−1}, Σ¹ⱼ[φ]⟩` for `λ ∈ ℂ`**
[Bra24a, Definition 1]. -/
def radialFamilyU (j : Fin m) (s : ℂ) (φ : EuclideanPoint m → ℝ) : ℂ :=
  finitePartComplex (s + m - 1) (sphereIntegralRadialCoord m j φ)

/-- `U_s` is `⟨Fp r₊^{s+m−1}, a_mΣ¹ⱼ[φ]⟩` in the sense of `finitePartPow`, off `s = −m − 2l − 1`. -/
theorem radialFinitePartCoord_eq_finitePartPow (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (j : Fin m) {s : ℝ} (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * l - 1) :
    radialFinitePartCoord m j s φ =
      finitePartPow (s + m - 1) (sphereIntegralRadialCoord m j φ) := by
  by_cases h : ∃ n : ℕ, 0 < n ∧ s + m - 1 = -(n : ℝ)
  · obtain ⟨n, hn, hsn⟩ := h
    rcases Nat.even_or_odd n with ⟨l, rfl⟩ | ⟨l, rfl⟩
    · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
      exact absurd (by push_cast at hsn; linarith) (hs l')
    · rw [hsn, finitePartPow_neg_natCast hn,
        radialFinitePartCoord_eq_pseudofunction hφ hcs j (l := l) (by rw [hsn])]
  · push Not at h
    rw [finitePartPow_of_ne h, radialFinitePartCoord, finitePartIndex_eq_floor]

theorem ofReal_add_natCast_sub_one (s : ℝ) : (s : ℂ) + m - 1 = ((s + m - 1 : ℝ) : ℂ) := by
  push_cast; ring

/-- **On the real axis**, off the poles `s = −m − 2l`, `T_s` is the library's `radialFinitePart`. -/
theorem radialFamilyT_ofReal (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * l) : radialFamilyT m s φ = radialFinitePart m s φ := by
  rw [radialFamilyT, ofReal_add_natCast_sub_one, finitePartComplex_ofReal
    (contDiff_sphereIntegralRadial hφ) (hasCompactSupport_sphereIntegralRadial hcs),
    radialFinitePart_eq_finitePartPow hφ hcs hs]

/-- **On the real axis**, off the poles `s = −m − 2l − 1`, `U_s` is the library's
`radialFinitePartCoord`. -/
theorem radialFamilyU_ofReal (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * l - 1) :
    radialFamilyU m j s φ = radialFinitePartCoord m j s φ := by
  rw [radialFamilyU, ofReal_add_natCast_sub_one, finitePartComplex_ofReal
    (contDiff_sphereIntegralRadialCoord hφ j) (hasCompactSupport_sphereIntegralRadialCoord hcs j),
    radialFinitePartCoord_eq_finitePartPow hφ hcs j hs]

/-- At its poles `s = −m − 2l`, `T_s` is the monomial pseudofunction `Fp r₊^{−2l−1}`. -/
theorem radialFamilyT_pole (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (l : ℕ) :
    radialFamilyT m (-(m : ℂ) - 2 * l) φ =
      pseudofunction (2 * l + 1) (sphereIntegralRadial m φ) := by
  rw [radialFamilyT, show -(m : ℂ) - 2 * l + m - 1 = ((-((2 * l + 1 : ℕ) : ℝ) : ℝ) : ℂ) by
    push_cast; ring, finitePartComplex_ofReal (contDiff_sphereIntegralRadial hφ)
    (hasCompactSupport_sphereIntegralRadial hcs), finitePartPow_neg_natCast (by omega)]

/-- At its poles `s = −m − 2l − 1`, `U_s` is the monomial pseudofunction `Fp r₊^{−2l−2}`. -/
theorem radialFamilyU_pole (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) (l : ℕ) :
    radialFamilyU m j (-(m : ℂ) - 2 * l - 1) φ =
      pseudofunction (2 * l + 2) (sphereIntegralRadialCoord m j φ) := by
  rw [radialFamilyU, show -(m : ℂ) - 2 * l - 1 + m - 1 = ((-((2 * l + 2 : ℕ) : ℝ) : ℝ) : ℂ) by
    push_cast; ring, finitePartComplex_ofReal (contDiff_sphereIntegralRadialCoord hφ j)
    (hasCompactSupport_sphereIntegralRadialCoord hcs j), finitePartPow_neg_natCast (by omega)]

theorem analyticAt_radialFamilyT (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (c : ℤ) {z : ℂ}
    (hz : z ∉ Set.range (Int.cast : ℤ → ℂ)) :
    AnalyticAt ℂ (fun s => radialFamilyT m (s + c) φ) z := by
  have h := not_pole_of_notMem_intRange hz (c + m - 1)
  have hf : AnalyticAt ℂ (fun s : ℂ => s + c + m - 1) z := by fun_prop
  exact (analyticAt_finitePartComplex (contDiff_sphereIntegralRadial hφ)
    (hasCompactSupport_sphereIntegralRadial hcs) (μ := z + c + m - 1) fun n hn he =>
      h n hn (by rw [← he]; push_cast; ring)).comp (f := fun s : ℂ => s + c + m - 1) hf

theorem analyticAt_radialFamilyU (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m)
    (c : ℤ) {z : ℂ} (hz : z ∉ Set.range (Int.cast : ℤ → ℂ)) :
    AnalyticAt ℂ (fun s => radialFamilyU m j (s + c) φ) z := by
  have h := not_pole_of_notMem_intRange hz (c + m - 1)
  have hf : AnalyticAt ℂ (fun s : ℂ => s + c + m - 1) z := by fun_prop
  exact (analyticAt_finitePartComplex (contDiff_sphereIntegralRadialCoord hφ j)
    (hasCompactSupport_sphereIntegralRadialCoord hcs j) (μ := z + c + m - 1) fun n hn he =>
      h n hn (by rw [← he]; push_cast; ring)).comp (f := fun s : ℂ => s + c + m - 1) hf

/-! ## `xT_λ = U_{λ+1}` and `xU_λ = −T_{λ+1}` -/

/-- **`xⱼT_λ = U_{λ+1,j}`** for every `λ ∈ ℂ`: `⟨T_λ, xⱼφ⟩ = ⟨U_{λ+1}, φ⟩ⱼ`. -/
theorem radialFamilyT_coordMul (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m)
    (s : ℂ) : radialFamilyT m s (fun x => x j * φ x) = radialFamilyU m j (s + 1) φ := by
  rw [radialFamilyT, radialFamilyU, funext (sphereIntegralRadial_coordMul (φ := φ) j),
    finitePartComplex_mul_id (contDiff_sphereIntegralRadialCoord hφ j)
      (hasCompactSupport_sphereIntegralRadialCoord hcs j)]
  ring_nf

/-- **The scalar part of `xU_λ = −T_{λ+1}`** for every `λ ∈ ℂ`: `∑ⱼ ⟨U_λ, xⱼφ⟩ⱼ = ⟨T_{λ+1}, φ⟩`. -/
theorem sum_radialFamilyU_coordMul (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (s : ℂ) :
    ∑ j, radialFamilyU m j s (fun x => x j * φ x) = radialFamilyT m (s + 1) φ := by
  have hxφ : ∀ j : Fin m, ContDiff ℝ ∞ (fun x : EuclideanPoint m => x j * φ x) := fun j =>
    (contDiff_apply ℝ (fun _ : Fin m => ℝ) j).mul hφ
  simp only [radialFamilyU]
  rw [← finitePartComplex_finsetSum _ (fun j => contDiff_sphereIntegralRadialCoord (hxφ j) j)
      (fun j => hasCompactSupport_sphereIntegralRadialCoord hcs.mul_left j),
    funext (sum_sphereIntegralRadialCoord_coordMul hφ.continuous), radialFamilyT,
    finitePartComplex_mul_id (contDiff_sphereIntegralRadial hφ)
      (hasCompactSupport_sphereIntegralRadial hcs)]
  ring_nf

/-- **The bivector part of `xU_λ = −T_{λ+1}` vanishes**: `⟨U_λ, xⱼφ⟩ₖ = ⟨U_λ, xₖφ⟩ⱼ`. -/
theorem radialFamilyU_coordMul_comm (j k : Fin m) (s : ℂ) :
    radialFamilyU m k s (fun x => x j * φ x) = radialFamilyU m j s (fun x => x k * φ x) := by
  rw [radialFamilyU, radialFamilyU, funext (sphereIntegralRadialCoord_coordMul_comm (φ := φ) j k)]

/-! ## `∂T_λ = λU_{λ−1}` and `∂U_λ = −(λ + m − 1)T_{λ−1}` -/

theorem ofReal_ne_of_notMem_intRange {x : ℝ} (hx : (x : ℂ) ∉ Set.range (Int.cast : ℤ → ℂ))
    (c : ℤ) : x ≠ c := fun he => hx ⟨c, by rw [he]; push_cast; rfl⟩

/-- **`∂ⱼT_λ = λU_{λ−1,j}`** for `λ ∈ ℂ ∖ {−m, −m − 2, …}` [Bra24a, (7)]:
`−⟨T_λ, ∂ⱼφ⟩ = λ⟨U_{λ−1}, φ⟩ⱼ`. -/
theorem neg_radialFamilyT_coordDeriv (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m)
    {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) :
    -radialFamilyT m s (coordDeriv j φ) = s * radialFamilyU m j (s - 1) φ := by
  have hdφ := contDiff_coordDeriv hφ j
  have hdc := hasCompactSupport_coordDeriv hcs j
  have key : ∀ x : ℝ, (∀ l : ℕ, x ≠ -(m : ℝ) - 2 * l) →
      -radialFamilyT m x (coordDeriv j φ) = x * radialFamilyU m j (x - 1) φ := fun x hk => by
    rw [radialFamilyT_ofReal hdφ hdc hk,
      show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring,
      radialFamilyU_ofReal hφ hcs j (fun l he => hk l (by linarith)),
      ← Complex.ofReal_neg, neg_radialFinitePart_coordDeriv_of_ne hφ hcs j hk]
    push_cast; ring
  by_cases hz : s ∈ Set.range (Int.cast : ℤ → ℂ)
  · obtain ⟨k, rfl⟩ := hz
    have hk : ∀ l : ℕ, (k : ℝ) ≠ -(m : ℝ) - 2 * l := fun l he =>
      hs l (by rw [show ((k : ℂ)) = ((k : ℝ) : ℂ) by push_cast; ring, he]; push_cast; ring)
    have := key k hk
    push_cast at this
    exact this
  · refine eqOn_of_real_of_notMem_intRange (f := fun z => -radialFamilyT m z (coordDeriv j φ))
      (h := fun z => z * radialFamilyU m j (z - 1) φ) (fun z hz => ?_) (fun z hz => ?_)
      (fun x hx => key x fun l he => ofReal_ne_of_notMem_intRange hx (-(m : ℤ) - 2 * l)
        (by rw [he]; push_cast; ring)) hz
    · have := (analyticAt_radialFamilyT hdφ hdc 0 hz).neg
      simp only [Int.cast_zero, add_zero] at this
      exact this
    · have := analyticAt_radialFamilyU hφ hcs j (-1) hz
      simp only [Int.cast_neg, Int.cast_one] at this
      exact analyticAt_id.mul (by simpa [sub_eq_add_neg] using this)

/-- **The scalar part of `∂U_λ = −(λ + m − 1)T_{λ−1}`** for `λ ∈ ℂ ∖ {−m + 1, −m − 1, …}`
[Bra24a, (8)]: `∑ⱼ ⟨U_λ, ∂ⱼφ⟩ⱼ = −(λ + m − 1)⟨T_{λ−1}, φ⟩`. -/
theorem sum_radialFamilyU_coordDeriv (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) {s : ℂ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) :
    ∑ j, radialFamilyU m j s (coordDeriv j φ) = -((s + m - 1) * radialFamilyT m (s - 1) φ) := by
  have hdφ := fun j => contDiff_coordDeriv hφ j
  have hdc := fun j => hasCompactSupport_coordDeriv hcs j
  have key : ∀ x : ℝ, (∀ l : ℕ, x ≠ -(m : ℝ) - 2 * l + 1) →
      ∑ j, radialFamilyU m j x (coordDeriv j φ) = -((x + m - 1) * radialFamilyT m (x - 1) φ) :=
    fun x hk => by
      rw [Finset.sum_congr rfl fun j _ => radialFamilyU_ofReal (hdφ j) (hdc j) j
          (fun l he => hk (l + 1) (by rw [he]; push_cast; ring)),
        show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring,
        radialFamilyT_ofReal hφ hcs (fun l he => hk l (by linarith)),
        ← Complex.ofReal_sum, sum_radialFinitePartCoord_coordDeriv_of_ne hφ hcs hk]
      push_cast; ring
  by_cases hz : s ∈ Set.range (Int.cast : ℤ → ℂ)
  · obtain ⟨k, rfl⟩ := hz
    have hk : ∀ l : ℕ, (k : ℝ) ≠ -(m : ℝ) - 2 * l + 1 := fun l he =>
      hs l (by rw [show ((k : ℂ)) = ((k : ℝ) : ℂ) by push_cast; ring, he]; push_cast; ring)
    have := key k hk
    push_cast at this
    exact this
  · refine eqOn_of_real_of_notMem_intRange (f := fun z => ∑ j, radialFamilyU m j z (coordDeriv j φ))
      (h := fun z => -((z + m - 1) * radialFamilyT m (z - 1) φ)) (fun z hz => ?_) (fun z hz => ?_)
      (fun x hx => key x fun l he => ofReal_ne_of_notMem_intRange hx (-(m : ℤ) - 2 * l + 1)
        (by rw [he]; push_cast; ring)) hz
    · have := fun j => analyticAt_radialFamilyU (hdφ j) (hdc j) j 0 hz
      simp only [Int.cast_zero, add_zero] at this
      exact Finset.analyticAt_fun_sum _ fun j _ => this j
    · have := analyticAt_radialFamilyT hφ hcs (-1) hz
      simp only [Int.cast_neg, Int.cast_one] at this
      exact ((by fun_prop : AnalyticAt ℂ (fun z : ℂ => z + m - 1) z).mul
        (by simpa [sub_eq_add_neg] using this)).neg

/-- **The bivector part of `∂U_λ` vanishes** for every `λ ∈ ℂ`: `⟨U_λ, ∂ⱼφ⟩ₖ = ⟨U_λ, ∂ₖφ⟩ⱼ`. -/
theorem radialFamilyU_coordDeriv_comm (hφ : ContDiff ℝ ∞ φ) (j k : Fin m) (s : ℂ) :
    radialFamilyU m k s (coordDeriv j φ) = radialFamilyU m j s (coordDeriv k φ) := by
  rw [radialFamilyU, radialFamilyU, funext (sphereIntegralRadialCoord_coordDeriv_comm hφ j k)]

/-- **[Bra24a, (9)], in coordinates**: `∂ⱼT_{−m−2l} = −(m + 2l)U_{−m−2l−1,j} +
(−1)^{l+1} 2(l + 1)C̃(l + 1)⟨∂^{2l+1}δ, φ⟩ⱼ`, `⟨∂^{2l+1}δ, φ⟩ⱼ = −(−1)ˡ∂ⱼΔˡφ(0)`. -/
theorem neg_radialFamilyT_coordDeriv_exceptional (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (j : Fin m) (l : ℕ) :
    -radialFamilyT m (-(m : ℂ) - 2 * l) (coordDeriv j φ) =
      -((m : ℂ) + 2 * l) * radialFamilyU m j (-(m : ℂ) - 2 * l - 1) φ +
        (((-1) ^ (l + 1) * (2 * ((l : ℝ) + 1)) * radialResidueCoeff m (l + 1) *
          (-(-1) ^ l * coordDeriv j (hessianTrace^[l] φ) 0) : ℝ) : ℂ) := by
  rw [radialFamilyT_pole (contDiff_coordDeriv hφ j) (hasCompactSupport_coordDeriv hcs j),
    radialFamilyU_pole hφ hcs j, ← Complex.ofReal_neg,
    neg_pseudofunction_coordDeriv_exceptional hm hφ hcs j l]
  push_cast; ring

/-- **[Bra24a, (10)] for `l ≥ 1`, the scalar part, in coordinates**:
`∑ⱼ ⟨U_{−m−2l−1}, ∂ⱼφ⟩ⱼ = (2l + 2)⟨T_{−m−2l−2}, φ⟩ − C̃(l + 1)Δ^{l+1}φ(0)`. -/
theorem sum_radialFamilyU_coordDeriv_exceptional (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (l : ℕ) :
    ∑ j, radialFamilyU m j (-(m : ℂ) - 2 * l - 1) (coordDeriv j φ) =
      (2 * (l : ℂ) + 2) * radialFamilyT m (-(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ)) φ -
        ((radialResidueCoeff m (l + 1) * (hessianTrace^[l + 1] φ) 0 : ℝ) : ℂ) := by
  rw [Finset.sum_congr rfl fun j _ => radialFamilyU_pole (contDiff_coordDeriv hφ j)
      (hasCompactSupport_coordDeriv hcs j) j l,
    radialFamilyT_pole hφ hcs, ← Complex.ofReal_sum,
    sum_pseudofunction_coordDeriv_exceptional hm hφ hcs l]
  push_cast; ring_nf

/-- **[Bra24a, (12)], in coordinates**: the scalar part of `∂U_{−m+1} = −a_mδ`,
`∑ⱼ ⟨U_{1−m}, ∂ⱼφ⟩ⱼ = −a_mφ(0)`. -/
theorem sum_radialFamilyU_coordDeriv_one_sub (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    ∑ j, radialFamilyU m j (1 - m) (coordDeriv j φ) =
      -(((sphereMeasure m).real univ * φ 0 : ℝ) : ℂ) := by
  have h1 : ((1 - m : ℝ) : ℂ) = 1 - m := by push_cast; ring
  rw [← h1, Finset.sum_congr rfl fun j _ => radialFamilyU_ofReal (contDiff_coordDeriv hφ j)
      (hasCompactSupport_coordDeriv hcs j) j (fun l he => by
        have : (0 : ℝ) ≤ l := l.cast_nonneg
        linarith),
    ← Complex.ofReal_sum, sum_radialFinitePartCoord_coordDeriv_one_sub hφ hcs, Complex.ofReal_neg]

/-! ## The rules of [Bra24a, Appendix 1] for complex exponents -/

section Appendix1

variable {g : ℝ → ℝ}

/-- **[Bra24a, Lemma 4]**: `x Fp x₊^μ = Fp x₊^{μ+1}` for every `μ ∈ ℂ` (the source's three bullets:
`μ ∉ {−1, −2, …}`, `x Fp x₊^{−1} = Fp x₊⁰ = Y`, `x Fp x₊^{−n} = Fp x₊^{−n+1}`), and
`⟨Fp x₊⁰, g⟩ = lim_{ε→0+} ∫_ε^∞ g = ⟨Y, g⟩`. -/
theorem finitePartComplex_id_mul (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (∀ μ : ℂ, finitePartComplex μ (fun x => x * g x) = finitePartComplex (μ + 1) g) ∧
      finitePartComplex (-1 + 1) g = ((finitePartPow 0 g : ℝ) : ℂ) ∧
      Tendsto (fun ε : ℝ => ∫ x in Ioi ε, x ^ (0 : ℝ) * g x) (𝓝[>] 0)
        (𝓝 (finitePartPow 0 g)) := by
  refine ⟨finitePartComplex_mul_id hg hc, ?_, ?_⟩
  · rw [neg_add_cancel, show (0 : ℂ) = ((0 : ℝ) : ℂ) by push_cast; rfl,
      finitePartComplex_ofReal hg hc]
  · rw [finitePartPow_eq_finitePart hg hc (n := 0) (by norm_num) (Or.inl rfl)]
    have := tendsto_finitePart_of_le hg hc (n := 0) (μ := 0) (by norm_num) (Or.inl rfl)
    simpa using this

/-- **[Bra24a, Lemma 5]**: `(d/dx) Fp x₊^μ = μ Fp x₊^{μ−1}`, `−⟨Fp x₊^μ, g′⟩ = μ⟨Fp x₊^{μ−1}, g⟩`,
for complex `μ ∉ {0, −1, −2, …}`; from the real rule `neg_finitePartPow_deriv_of_ne` by the identity
theorem. -/
theorem neg_finitePartComplex_deriv (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {μ : ℂ}
    (hμ : ∀ n : ℕ, μ ≠ -(n : ℂ)) :
    -finitePartComplex μ (deriv g) = μ * finitePartComplex (μ - 1) g := by
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have hc' : HasCompactSupport (deriv g) := hc.deriv
  have hreal : ∀ x : ℝ, (∀ n : ℕ, x ≠ -(n : ℝ)) →
      -finitePartComplex x (deriv g) = x * finitePartComplex (x - 1) g := fun x hx => by
    rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring, finitePartComplex_ofReal hg' hc',
      finitePartComplex_ofReal hg hc, ← Complex.ofReal_neg,
      neg_finitePartPow_deriv_of_ne hg hc hx]
    push_cast; ring
  by_cases hZ : μ ∈ Set.range (Int.cast : ℤ → ℂ)
  · obtain ⟨k, rfl⟩ := hZ
    have := hreal k (fun n h => hμ n (by exact_mod_cast h))
    simpa using this
  · refine eqOn_of_real_of_notMem_intRange (f := fun ν => -finitePartComplex ν (deriv g))
      (h := fun ν => ν * finitePartComplex (ν - 1) g) (fun z hz => ?_) (fun z hz => ?_)
      (fun x hx => hreal x fun n h => hx ⟨-n, by rw [h]; push_cast; ring⟩) hZ
    · exact (analyticAt_finitePartComplex hg' hc' (by
        simpa using not_pole_of_notMem_intRange hz 0)).neg
    · exact analyticAt_id.mul ((analyticAt_finitePartComplex hg hc (by
        simpa [sub_eq_add_neg] using not_pole_of_notMem_intRange hz (-1))).comp (by fun_prop))

/-- **[Bra24a, Lemma 5]**: `(d/dx) Fp x₊⁰ = δ`, `−⟨Fp x₊⁰, g′⟩ = g(0)`. -/
theorem neg_finitePartComplex_zero_deriv (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    -finitePartComplex 0 (deriv g) = g 0 := by
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by push_cast; rfl, finitePartComplex_ofReal hg' hc.deriv,
    ← Complex.ofReal_neg, neg_finitePartPow_deriv hg hc (N := 0) (by norm_num)]
  simp

/-- **[Bra24a, Lemma 5]**: `(d/dx) Fp x₊^{−n} = −n Fp x₊^{−n−1} + (−1)ⁿ/n! δ^{(n)}`, `n ≥ 1`:
`−⟨Fp x₊^{−n}, g′⟩ = −n⟨Fp x₊^{−n−1}, g⟩ + (−1)ⁿ/n! ⟨δ^{(n)}, g⟩`,
`⟨δ^{(n)}, g⟩ = (−1)ⁿg^{(n)}(0)` (true for `n = 0` as well). -/
theorem neg_finitePartComplex_neg_natCast_deriv (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (n : ℕ) :
    -finitePartComplex (-(n : ℂ)) (deriv g) = -(n : ℂ) * finitePartComplex (-(n : ℂ) - 1) g +
      (((-1) ^ n / (n.factorial : ℝ) * ((-1) ^ n * iteratedDeriv n g 0) : ℝ) : ℂ) := by
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  rw [show -(n : ℂ) = ((-(n : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    show ((-(n : ℝ) : ℝ) : ℂ) - 1 = ((-(n : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
    finitePartComplex_ofReal hg' hc.deriv, finitePartComplex_ofReal hg hc, ← Complex.ofReal_neg,
    neg_finitePartPow_deriv hg hc (N := n) (by linarith),
    Finset.sum_eq_single n (fun i _ hi => by
      have : -(n : ℝ) + i ≠ 0 := fun h => hi (by exact_mod_cast (by linarith : (i : ℝ) = n))
      rw [div_self this, sub_self, mul_zero]) (by simp)]
  have h2 : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  simp only [neg_add_cancel, div_zero, sub_zero, mul_one]
  push_cast
  have h2c : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by exact_mod_cast h2
  linear_combination (-((iteratedDeriv n g 0 : ℝ) : ℂ) / (n.factorial : ℂ)) * h2c

/-- **[Bra24a, Lemma 6]**: `⟨Fp x₊^μ, φ/x^k⟩ = ⟨Fp x₊^{μ−k}, φ⟩` when `φ = x^k h` (which is the
case when `φ(0) = ⋯ = φ^{(k)}(0) = 0`), for every `μ ∈ ℂ`: `⟨Fp x₊^{μ−k}, x^k h⟩ = ⟨Fp x₊^μ, h⟩`. -/
theorem finitePartComplex_sub_natCast_pow_mul (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (μ : ℂ)
    (k : ℕ) : finitePartComplex (μ - k) (fun x => x ^ k * g x) = finitePartComplex μ g := by
  induction k generalizing μ with
  | zero => simp
  | succ k ih =>
    have hk : ContDiff ℝ ∞ (fun x : ℝ => x ^ k * g x) := (contDiff_id.pow k).mul hg
    have hkc : HasCompactSupport (fun x : ℝ => x ^ k * g x) := hc.mul_left
    rw [show (fun x : ℝ => x ^ (k + 1) * g x) = fun x => x * (x ^ k * g x) by
        funext x; ring, finitePartComplex_mul_id hk hkc,
      show μ - ((k + 1 : ℕ) : ℂ) + 1 = μ - k by push_cast; ring, ih]

/-- **[Bra24a, (116)]**: for `−n − 1 < μ < −n`, `⟨Fp x₊^μ, φ⟩ = lim_{ε→0+} (∫_ε^∞ x^μφ +
Σ_{j<n} φ^{(j)}(0)/j! ε^{μ+j+1}/(μ + j + 1))`, for real `μ`. -/
theorem finitePartComplex_ofReal_eq_tendsto (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {n : ℕ} {μ : ℝ}
    (h1 : -(n : ℝ) - 1 < μ) (h2 : μ < -(n : ℝ)) :
    finitePartComplex μ g = ((finitePartPow μ g : ℝ) : ℂ) ∧
      Tendsto (fun ε : ℝ => (∫ x in Ioi ε, x ^ μ * g x) + ∑ j ∈ Finset.range n,
        iteratedDeriv j g 0 / (j.factorial : ℝ) * (ε ^ (μ + j + 1) / (μ + j + 1)))
        (𝓝[>] 0) (𝓝 (finitePartPow μ g)) := by
  refine ⟨finitePartComplex_ofReal hg hc μ, ?_⟩
  rw [finitePartPow_eq_finitePart hg hc h1 (Or.inr h2)]
  exact tendsto_finitePart_of_le hg hc h1 (Or.inr (Or.inl h2))

/-- **[Bra24a, Appendix 1]**, the monomial pseudofunction: for `n ≥ 1`,
`⟨Fp x₊^{−n}, φ⟩ = lim_{ε→0+} (∫_ε^∞ x^{−n}φ + Σ_{j<n−1} φ^{(j)}(0)/j! ε^{j−n+1}/(j − n + 1) +
φ^{(n−1)}(0)/(n − 1)! ln ε)`. -/
theorem pseudofunction_tendsto (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) {n : ℕ}
    (hn : 1 ≤ n) :
    finitePartComplex (-(n : ℂ)) g = ((pseudofunction n g : ℝ) : ℂ) ∧
      Tendsto (fun ε : ℝ => (∫ x in Ioi ε, x ^ (-(n : ℝ)) * g x) + ∑ j ∈ Finset.range (n - 1),
        iteratedDeriv j g 0 / (j.factorial : ℝ) * (ε ^ ((j : ℝ) - n + 1) / ((j : ℝ) - n + 1)) +
        iteratedDeriv (n - 1) g 0 / ((n - 1).factorial : ℝ) * Real.log ε)
        (𝓝[>] 0) (𝓝 (pseudofunction n g)) := by
  refine ⟨?_, tendsto_pseudofunction hg hc hn⟩
  rw [show -(n : ℂ) = ((-(n : ℝ) : ℝ) : ℂ) by push_cast; rfl, finitePartComplex_ofReal hg hc,
    finitePartPow_neg_natCast (by omega)]

end Appendix1

end ClassicalAnalysis
