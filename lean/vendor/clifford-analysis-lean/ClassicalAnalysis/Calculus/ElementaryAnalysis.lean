/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Elementary facts of real and complex analysis

* `lineDeriv_lineDeriv_comm` — Schwarz's theorem for line derivatives of a smooth function.
* `real_inner_euclideanSpace_eq_sum`, `exists_continuous_eqOn_Icc` — the inner product of `ℝⁿ` in
  coordinates, and the continuous extension of a function continuous on `[−1, 1]`.
* `hasSum_pow_div_factorial_exp` — `∑ⱼ xʲ/j! = eˣ`; `starConvex_ball_zero` — a ball about `0` is
  star-shaped about `0`.
* `hasSum_smul_tsum_fiber` — regrouping an absolutely convergent series by a degree.
* `eq_of_hasDerivAt_of_tendsto_filter` — two functions on `(0, ∞)` with the same derivative and
  the same limit along a filter living in `(0, ∞)` (such as `𝓝[>] 0` or `atTop`) are equal.
* `tendsto_mul_left_nhdsGT_zero`, `finrank_pos_real`, `tendsto_add_const_nhdsNE`,
  `two_cpow_ne_zero`, `pi_cpow_ne_zero` — small facts used across the Fourier modules.
* `exp_pi_mul_I_intCast`, `hasDerivAt_cexp_pi_mul_I` — `e^{iπn} = (−1)ⁿ` and its relatives;
  `tendsto_mul_of_hasDerivAt_of_eq_zero` — a simple zero cancels a simple pole;
  `ne_of_intCast_ne`, `ne_neg_natCast_sub_two_mul` and their relatives — complex numbers off the
  exceptional sequences `−m − 2l`, `−m − 2l − 1` of the normalized distributions.
* `succ_sq_le_four_pow`, `succ_le_factorial`, `choose_le_mul_succ_pow`, `exp_quarter_sub_one_le`,
  `sqrt_two_mul_two_rpow`, `hasSum_mul_pow_div_factorial`, `exists_bound_Icc`,
  `filter_not_even_eq_filter_odd` — elementary bounds and identities used by the Clifford modules.

Clifford-free; stated so that they can be offered to mathlib as they stand.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

open Filter Topology in
/-- `ε ↦ aε` maps `𝓝[>] 0` to itself for `a > 0`. -/
theorem tendsto_mul_left_nhdsGT_zero {a : ℝ} (ha : 0 < a) :
    Tendsto (fun ε : ℝ => a * ε) (𝓝[>] 0) (𝓝[>] 0) := by
  simpa only [comap_mulLeft_nhdsGT_zero ha] using
    (tendsto_comap : Tendsto (fun ε : ℝ => a * ε) (comap (a * ·) (𝓝[>] 0)) (𝓝[>] 0))

/-! ## Coordinates and extensions -/

/-- The real inner product of `ℝⁿ` in coordinates. -/
theorem real_inner_euclideanSpace_eq_sum {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

open Set in
/-- A function continuous on `[−1, 1]` agrees there with a continuous function on `ℝ`. -/
theorem exists_continuous_eqOn_Icc {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-1) 1)) :
    ∃ F' : ℝ → ℝ, Continuous F' ∧ EqOn F F' (Icc (-1) 1) :=
  ⟨IccExtend (by norm_num : (-1 : ℝ) ≤ 1) ((Icc (-1 : ℝ) 1).domRestrict F),
    hF.domRestrict.comp continuous_projIcc, fun t ht => by rw [IccExtend_of_mem _ _ ht]; rfl⟩

/-- `∑ⱼ xʲ/j! = eˣ`. -/
theorem hasSum_pow_div_factorial_exp (x : ℝ) :
    HasSum (fun j => x ^ j / j.factorial) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

/-- A ball about `0` is star-shaped about `0`. -/
theorem starConvex_ball_zero {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ}
    (hR : 0 < R) : StarConvex ℝ 0 (Metric.ball (0 : E) R) :=
  (convex_ball 0 R).starConvex (Metric.mem_ball_self hR)

/-! ## Line derivatives -/

open scoped ContDiff in
/-- **Schwarz for line derivatives**: `∂_w ∂_v h = ∂_v ∂_w h` for `h` smooth. -/
theorem lineDeriv_lineDeriv_comm {D E : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : D → E} (hh : ContDiff ℝ ∞ h) (v w x : D) :
    lineDeriv ℝ (fun y => lineDeriv ℝ h y v) x w =
      lineDeriv ℝ (fun y => lineDeriv ℝ h y w) x v := by
  have hd : Differentiable ℝ h := hh.differentiable (by simp)
  have hdd : Differentiable ℝ (fderiv ℝ h) :=
    (hh.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have e1 : ∀ u, (fun y => lineDeriv ℝ h y u) = fun y => fderiv ℝ h y u := fun u =>
    funext fun y => (hd y).lineDeriv_eq_fderiv
  rw [e1, e1]
  have hfd : ∀ u u' : D,
      lineDeriv ℝ (fun y => fderiv ℝ h y u) x u' = fderiv ℝ (fderiv ℝ h) x u' u := fun u u' => by
    have hdu : DifferentiableAt ℝ (fun y => fderiv ℝ h y u) x :=
      (hdd x).clm_apply (differentiableAt_const u)
    rw [hdu.lineDeriv_eq_fderiv, fderiv_clm_apply (hdd x) (differentiableAt_const u)]
    simp
  rw [hfd, hfd]
  exact (hh.contDiffAt.isSymmSndFDerivAt (by simp)) w v

/-! ## Small facts on real dimensions, punctured neighbourhoods and complex powers -/

theorem finrank_pos_real {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    [Nontrivial V] : (0 : ℝ) < Module.finrank ℝ V := by
  exact_mod_cast Module.finrank_pos

open Filter Topology in
/-- The shift `z ↦ z + c` maps punctured neighbourhoods to punctured neighbourhoods. -/
theorem tendsto_add_const_nhdsNE (c z₀ : ℂ) :
    Tendsto (fun z => z + c) (𝓝[≠] z₀) (𝓝[≠] (z₀ + c)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    ((continuous_id.add continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz h
  exact hz (by simpa using h)

theorem two_cpow_ne_zero (a : ℂ) : (2 : ℂ) ^ a ≠ 0 :=
  Complex.cpow_ne_zero_iff.2 (Or.inl two_ne_zero)

theorem pi_cpow_ne_zero (a : ℂ) : (Real.pi : ℂ) ^ a ≠ 0 :=
  Complex.cpow_ne_zero_iff.2 (Or.inl (by exact_mod_cast Real.pi_ne_zero))

/-- `|ln x| ≤ 2x^{−1/2} + x` for `x ≥ 0`. -/
theorem abs_log_le_two_mul_rpow_add (x : ℝ) (hx : 0 ≤ x) :
    |Real.log x| ≤ 2 * x ^ (-(1 / 2 : ℝ)) + x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  rcases le_or_gt x 1 with h1 | h1
  · have h := Real.abs_log_mul_self_rpow_lt x (1 / 2) hx h1 (by norm_num)
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _)] at h
    have hp : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
    rw [Real.rpow_neg hx.le]
    have : |Real.log x| < 2 * (x ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← div_eq_mul_inv, lt_div_iff₀ hp]
      norm_num at h
      linarith
    linarith
  · have h0 : 0 ≤ Real.log x := Real.log_nonneg h1.le
    have h2 : Real.log x ≤ x - 1 := Real.log_le_sub_one_of_pos hx
    rw [abs_of_nonneg h0]
    have : 0 ≤ 2 * x ^ (-(1 / 2 : ℝ)) := by positivity
    linarith

/-! ## Regrouping an absolutely convergent series -/

/-- **Regrouping by a degree**: an absolutely summable family `w(deg i) gᵢ`, whose fibres
`∑_{deg i = b} gᵢ` converge absolutely, sums to `∑_b w(b) ∑_{deg i = b} gᵢ`, again absolutely. -/
theorem hasSum_smul_tsum_fiber {ι β E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (deg : ι → β) (g : ι → E) (w : β → ℝ)
    (hfib : ∀ b, Summable fun i : {i // deg i = b} => ‖g i‖)
    (hs : Summable fun i => ‖w (deg i) • g i‖) :
    HasSum (fun b => w b • ∑' i : {i // deg i = b}, g i) (∑' i, w (deg i) • g i) ∧
      Summable fun b => ‖w b • ∑' i : {i // deg i = b}, g i‖ := by
  have hsum : Summable fun i => w (deg i) • g i := hs.of_norm
  have hterm : ∀ b (c : {i // deg i = b}), w (deg c.1) • g c.1 = w b • g c.1 := fun b c => by
    rw [c.2]
  have hfibsum : ∀ b, HasSum (fun c : {i // deg i = b} =>
      (fun i => w (deg i) • g i) (Equiv.sigmaFiberEquiv deg ⟨b, c⟩))
      (w b • ∑' i : {i // deg i = b}, g i) := fun b => by
    simp only [Equiv.sigmaFiberEquiv_apply, hterm]
    exact ((hfib b).of_norm.hasSum).const_smul (w b)
  have hs' : Summable fun q : Σ b, {i // deg i = b} =>
      ‖(fun i => w (deg i) • g i) (Equiv.sigmaFiberEquiv deg q)‖ :=
    (Equiv.sigmaFiberEquiv deg).summable_iff.2 hs
  refine ⟨((Equiv.sigmaFiberEquiv deg).hasSum_iff.2 hsum.hasSum).sigma hfibsum, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun b => ?_)
    ((summable_sigma_of_nonneg fun _ => norm_nonneg _).1 hs').2
  rw [← (hfibsum b).tsum_eq]
  exact norm_tsum_le_tsum_norm ((summable_sigma_of_nonneg fun _ => norm_nonneg _).1 hs' |>.1 b)

/-! ## Uniqueness of a primitive with a prescribed limit -/

open Filter Topology Set in
/-- **Two primitives with the same limit agree**: two functions with the same derivative on
`(0, ∞)` and the same limit along a filter `l ≠ ⊥` living in `(0, ∞)` (`𝓝[>] 0`, `atTop`) are equal
on `(0, ∞)`. -/
theorem eq_of_hasDerivAt_of_tendsto_filter {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ℝ} [l.NeBot] (hl : ∀ᶠ s in l, 0 < s) {f g f' : ℝ → F} {c : F}
    (hf : ∀ t, 0 < t → HasDerivAt f (f' t) t) (hg : ∀ t, 0 < t → HasDerivAt g (f' t) t)
    (hfl : Tendsto f l (𝓝 c)) (hgl : Tendsto g l (𝓝 c)) {t : ℝ} (ht : 0 < t) : f t = g t := by
  have hd : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt (fun s => f s - g s) 0 s := fun s hs => by
    have h := (hf s hs).sub (hg s hs)
    rwa [sub_self] at h
  have hc : ∀ s ∈ Ioi (0 : ℝ), f s - g s = f t - g t := fun s hs =>
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hd s hs).deriv) hs ht
  have hlim : Tendsto (fun s => f s - g s) l (𝓝 (f t - g t)) :=
    tendsto_const_nhds.congr' (hl.mono fun s hs => (hc s hs).symm)
  have h0 := tendsto_nhds_unique hlim (by simpa using hfl.sub hgl)
  exact sub_eq_zero.1 h0

/-! ## Signs: `(−1)^{−n}`, `(−1)^{n±1}`, `(−1)ⁿ(−1)ⁿ` for `n ∈ ℤ` in a division ring -/

section Signs

variable {α : Type*} [DivisionRing α]

/-- `(−1)^{−n} = (−1)ⁿ`. -/
theorem neg_one_zpow_neg (n : ℤ) : (-1 : α) ^ (-n) = (-1) ^ n := by
  rw [zpow_neg, ← inv_zpow, inv_neg_one]

/-- `(−1)^{n+1} = −(−1)ⁿ`. -/
theorem neg_one_zpow_add_one (n : ℤ) : (-1 : α) ^ (n + 1) = -(-1) ^ n := by
  rw [zpow_add_one₀ (neg_ne_zero.2 one_ne_zero), mul_neg_one]

/-- `(−1)^{n−1} = −(−1)ⁿ`. -/
theorem neg_one_zpow_sub_one (n : ℤ) : (-1 : α) ^ (n - 1) = -(-1) ^ n := by
  rw [zpow_sub_one₀ (neg_ne_zero.2 one_ne_zero), inv_neg_one, mul_neg_one]

/-- `(−1)ⁿ(−1)ⁿ = 1`. -/
theorem neg_one_zpow_mul_self (n : ℤ) : (-1 : α) ^ n * (-1) ^ n = 1 := by
  rcases Int.even_or_odd n with h | h
  · rw [h.neg_one_zpow, mul_one]
  · rw [h.neg_one_zpow, mul_neg_one, neg_neg]

end Signs

section ComplexFacts

open Filter Topology

/-! ## Complex exponentials and a removable pole -/

/-- `exp(iπn) = (−1)ⁿ` for `n ∈ ℤ`. -/
theorem exp_pi_mul_I_intCast (n : ℤ) :
    Complex.exp (Real.pi * Complex.I * n) = (-1) ^ n := by
  rw [mul_comm, Complex.exp_int_mul, Complex.exp_pi_mul_I]

/-- `exp(iπ(λ − 1)) = −exp(iπλ)`. -/
theorem exp_pi_mul_I_sub_one (s : ℂ) :
    Complex.exp (Real.pi * Complex.I * (s - 1)) = -Complex.exp (Real.pi * Complex.I * s) := by
  rw [mul_sub, mul_one, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]

theorem exp_pi_mul_I_of_odd {n : ℤ} (hn : Odd n) {s : ℂ} (hs : s = n) :
    Complex.exp (Real.pi * Complex.I * s) = -1 := by
  rw [hs, exp_pi_mul_I_intCast, hn.neg_one_zpow]

theorem exp_pi_mul_I_of_even {n : ℤ} (hn : Even n) {s : ℂ} (hs : s = n) :
    Complex.exp (Real.pi * Complex.I * s) = 1 := by
  rw [hs, exp_pi_mul_I_intCast, hn.neg_one_zpow]

theorem hasDerivAt_cexp_pi_mul_I (z : ℂ) :
    HasDerivAt (fun s : ℂ => Complex.exp (Real.pi * Complex.I * s))
      (Complex.exp (Real.pi * Complex.I * z) * (Real.pi * Complex.I)) z := by
  simpa using ((hasDerivAt_id z).const_mul ((Real.pi : ℂ) * Complex.I)).cexp

/-- A simple zero cancels a simple pole: if `c(z₀) = 0`, `c'(z₀) = c'` and `(z − z₀)F(z) → R` as
`z → z₀`, then `c(z)F(z) → c'R`. -/
theorem tendsto_mul_of_hasDerivAt_of_eq_zero {c F : ℂ → ℂ} {z₀ c' R : ℂ}
    (hc : HasDerivAt c c' z₀) (h0 : c z₀ = 0)
    (hF : Tendsto (fun z => (z - z₀) * F z) (𝓝[≠] z₀) (𝓝 R)) :
    Tendsto (fun z => c z * F z) (𝓝[≠] z₀) (𝓝 (c' * R)) := by
  refine ((hasDerivAt_iff_tendsto_slope.1 hc).mul hF).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z - z₀ ≠ 0 := sub_ne_zero.2 hz
  rw [slope_def_field, h0, sub_zero]
  field_simp

/-! ## Exceptional values: complex numbers off the sequences `−m − 2l`, `−m − 2l − 1` -/

/-- Two complex numbers that are the casts of distinct integers are distinct. -/
theorem ne_of_intCast_ne {a b : ℤ} (h : a ≠ b) {x y : ℂ} (hx : (a : ℂ) = x)
    (hy : (b : ℂ) = y) : x ≠ y := by
  rintro rfl
  exact h (Int.cast_injective (hx.trans hy.symm))

theorem natCast_ne_two_mul_add_one_neg {m : ℕ} (l : ℕ) : -(m : ℂ) ≠ 2 * l + 1 := fun h => by
  have := congrArg Complex.re h
  simp at this
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m), (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]

theorem zero_ne_neg_sub {m : ℕ} (hm : 0 < m) (l : ℕ) : (0 : ℂ) ≠ -(m : ℂ) - 2 * l := fun h => by
  have := congrArg Complex.re h
  simp at this
  have : (0 : ℝ) < m := by exact_mod_cast hm
  linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]

/-- `s ≠ −m − 2l` for `Re s > −m`. -/
theorem ne_neg_natCast_sub_two_mul {m : ℕ} {s : ℂ} (h : -(m : ℝ) < s.re) (l : ℕ) :
    s ≠ -(m : ℂ) - 2 * l := fun e => by
  have := congrArg Complex.re e
  simp at this
  linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]

/-- `s ≠ −m − 2l − 1` for `Re s > −m − 1`. -/
theorem ne_neg_natCast_sub_two_mul_sub_one {m : ℕ} {s : ℂ} (h : -(m : ℝ) - 1 < s.re) (l : ℕ) :
    s ≠ -(m : ℂ) - 2 * l - 1 := fun e => by
  have := congrArg Complex.re e
  simp at this
  linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]

/-- `−m ≠ −m − 2l + 1`. -/
theorem neg_natCast_ne_sub_two_mul_add_one {m : ℕ} (l : ℕ) : -(m : ℂ) ≠ -(m : ℂ) - 2 * l + 1 := fun h => by
  have h2 : ((2 * l : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by push_cast; linear_combination h
  have := Nat.cast_injective h2
  omega

/-- `−m − 1 ≠ −m − 2l`. -/
theorem neg_natCast_sub_one_ne_sub_two_mul {m : ℕ} (l : ℕ) : -(m : ℂ) - 1 ≠ -(m : ℂ) - 2 * l := fun h => by
  have h2 : ((2 * l : ℕ) : ℂ) = ((1 : ℕ) : ℂ) := by push_cast; linear_combination h
  have := Nat.cast_injective h2
  omega

theorem half_ne_neg_natCast {s : ℂ} {a : ℂ} (hs : ∀ l : ℕ, s ≠ -a - 2 * l) (n : ℕ) :
    (s + a) / 2 ≠ -n := fun h => hs n (by linear_combination 2 * h)

/-- `c ≠ −m − 2l + d` for all `l`, from the real parts: `c` and `d` real, `c − d + m` not a
nonnegative even integer. -/
theorem ne_neg_sub_two_mul_add_of_re {m : ℕ} {c d : ℂ} (h : ∀ l : ℕ, c.re ≠ -(m : ℝ) - 2 * l + d.re) :
    ∀ l : ℕ, c ≠ -(m : ℂ) - 2 * l + d := fun l he => h l (by
  have := congrArg Complex.re he
  simpa using this)

theorem two_sub_ne_exceptional {m : ℕ} (l : ℕ) : (2 : ℂ) - m ≠ -(m : ℂ) - 2 * l := fun he => by
  have := congrArg Complex.re he
  simp at this
  have : (0 : ℝ) ≤ l := l.cast_nonneg
  linarith

/-- The derivative of a real function read in `ℂ` is the real derivative read in `ℂ`. -/
theorem fderiv_ofReal_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}
    {q : E} (hf : DifferentiableAt ℝ f q) (v : E) : fderiv ℝ (fun q => (f q : ℂ)) q v = (fderiv ℝ f q v : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp q hf.hasFDerivAt
  rw [show (fun q => (f q : ℂ)) = Complex.ofRealCLM ∘ f from rfl, h.fderiv]
  rfl

end ComplexFacts

/-! ## Elementary bounds -/

/-- `(k + 1)² ≤ 4^k`. -/
theorem succ_sq_le_four_pow (k : ℕ) : ((k : ℝ) + 1) ^ 2 ≤ 4 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ (4 : ℝ)]
    have h : ((k : ℝ) + 1 + 1) ^ 2 ≤ 4 * ((k : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith

/-- `k + 1 ≤ k!` for `k ≥ 3`. -/
theorem succ_le_factorial {k : ℕ} (hk : 3 ≤ k) : ((k : ℝ) + 1) ≤ k.factorial := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 : (2 : ℝ) ≤ j.factorial := by
    have := Nat.self_le_factorial j
    exact_mod_cast (show 2 ≤ j.factorial by omega)
  rw [Nat.factorial_succ]
  push_cast
  have : (2 : ℝ) ≤ j := by exact_mod_cast (show 2 ≤ j by omega)
  nlinarith

/-- A continuous function is bounded on `[0, 1]`. -/
theorem exists_bound_Icc {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∃ B : ℝ, ∀ s ∈ Set.Icc (0 : ℝ) 1, φ s ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn
  exact ⟨B, fun s hs => (le_abs_self _).trans (hB s hs)⟩

/-- `(n + k − 1).choose k ≤ (n (k + 1))^n` for `n ≥ 1`. -/
theorem choose_le_mul_succ_pow {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    ((n + k - 1).choose k : ℝ) ≤ ((n : ℝ) * ((k : ℝ) + 1)) ^ n := by
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
  rw [show j + 1 + k - 1 = j + k by omega, ← Nat.choose_symm_add]
  have h1 : ((j + k).choose j : ℝ) ≤ ((j + k : ℕ) : ℝ) ^ j := by
    exact_mod_cast Nat.choose_le_pow _ _
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h2 : ((j + k : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) := by push_cast; nlinarith
  have h3 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) := by push_cast; nlinarith
  calc ((j + k).choose j : ℝ) ≤ ((j + k : ℕ) : ℝ) ^ j := h1
    _ ≤ (((j + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) ^ j := pow_le_pow_left₀ (by positivity) h2 j
    _ ≤ (((j + 1 : ℕ) : ℝ) * ((k : ℝ) + 1)) ^ (j + 1) := pow_le_pow_right₀ h3 (by omega)

/-- `e^{1/4} − 1 ≤ 1/2`. -/
theorem exp_quarter_sub_one_le : Real.exp (1 / 4) - 1 ≤ 1 / 2 := by
  have h := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 4) (by norm_num) (by norm_num)
  norm_num at h
  linarith

/-- `√2 · 2^s = 2^{s + 1/2}`. -/
theorem sqrt_two_mul_two_rpow (s : ℝ) : √2 * (2 : ℝ) ^ s = 2 ^ (s + 1 / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_add two_pos, add_comm]

/-- `∑_k D (1 + s) (cs)^k/k! = D (1 + s) e^{cs}`. -/
theorem hasSum_mul_pow_div_factorial (D s c : ℝ) :
    HasSum (fun k : ℕ => D * (1 + s) * ((c * s) ^ k / k.factorial))
      (D * (1 + s) * Real.exp (c * s)) := by
  have h : HasSum (fun k : ℕ => (c * s) ^ k / k.factorial) (Real.exp (c * s)) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial _).hasSum
  exact h.mul_left _

/-- The odd numbers below `p` are those that are not even. -/
theorem filter_not_even_eq_filter_odd (p : ℕ) :
    (Finset.range p).filter (fun l => ¬ Even l) = (Finset.range p).filter Odd :=
  Finset.filter_congr fun _ _ => Nat.not_even_iff_odd

open Filter Topology Set in
/-- A function of `r > 0` with a limit at `0` and continuous on `(0, ∞)` is bounded on `(0, L]`. -/
theorem exists_abs_le_of_tendsto_nhdsGT {φ : ℝ → ℝ} {ℓ : ℝ} (hφ : Tendsto φ (𝓝[>] 0) (𝓝 ℓ))
    (hc : ContinuousOn φ (Ioi 0)) (L : ℝ) : ∃ C, ∀ r ∈ Ioc 0 L, |φ r| ≤ C := by
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), |φ r| < |ℓ| + 1 :=
    (continuous_abs.tendsto ℓ |>.comp hφ).eventually (gt_mem_nhds (by linarith))
  obtain ⟨δ, hδ, hδs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset.1 hev)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := δ / 2) (b := L)).exists_bound_of_continuousOn
    (hc.mono fun r hr => show (0 : ℝ) < r by have := hr.1; simp only [mem_Ioi] at hδ; linarith)
  refine ⟨max (|ℓ| + 1) M, fun r hr => ?_⟩
  by_cases hrδ : r < δ
  · exact (hδs ⟨hr.1, hrδ⟩).le.trans (le_max_left _ _)
  · have h := hM r ⟨by simp only [mem_Ioi] at hδ; linarith [not_lt.1 hrδ], hr.2⟩
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_right _ _)

end ClassicalAnalysis
