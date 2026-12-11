/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.NormalizedRadial.Convolution

/-!
# The constants of the normalized radial kernels

The normalizing factor `N(s) = π^{(s+m)/2}/Γ((s + m)/2)` of `T*_s` (`radialNormalizer`,
`ClassicalAnalysis/NormalizedRadial/Fourier.lean`) on `ℝ^m`, and the two families of constants
built from it that the convolution and Cauchy-kernel theories of [BDKD05bb] carry:

* `radialNormalizer_euclideanSpace`, `radialNormalizer_two_mul_add_one`,
  `pi_rpow_div_Gamma_eq_radialNormalizer`, `radialNormalizer_two_sub`,
  `gamma_div_pi_mul_radialNormalizer` — `N(s)` on `ℝ^m` and its values at `2p + 1` and `2 − m`;
  `eventually_radialNormalizer_ne_zero` — off a zero of `N`, `N` does not vanish nearby;
* `convConstPow` — **`c_{m,q}(α, β)`** [BDKD05bb, (3.30)], the constant of
  `T*_α ∗ T*_β P_q(∂)`, with `convConstPow_zero` (`c_{m,0} = c_m`, `convConst` of
  `ClassicalAnalysis/NormalizedRadial/Convolution.lean`), `convConstPow_hilbertT` (the constant of
  (5.5)), `convConstPow_mul_radialNormalizer` and `Gamma_convConstPow_ne_zero`;
* `cauchyConst` — **`a_{n,p} = (−1)ᵖ/2ᵖ · 2π^{n/2}/Γ(n/2 + p)`** [BDKD05bb, (5.7)], `a_{n,0}` the
  area of `S^{n−1}`, with `cauchyConst_ne_zero`, `two_div_cauchyConst_mul_radialNormalizer`,
  `inv_cauchyConst_mul_pi_rpow_div_Gamma`, `cauchyConst_div_cauchyConst`
  (`a_{m+1}/a_{m+1,p} = (−2)ᵖ((m + 1)/2)_p`), `neg_two_div_cauchyConst_even`,
  `neg_two_div_cauchyConst_odd` (the constants of the corrected (5.37)), and the plane and space
  values `cauchyConst_two`, `cauchyConst_three` [BDKD06c];
* `cpow_norm_mul_sq` — `|ξ|^a|ξ|² = |ξ|^{a+2}` off `0`.

Clifford-free.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology Module Real

namespace ClassicalAnalysis

variable {m : ℕ}

/-! ## The normalizing factor on `ℝ^m` -/

theorem radialNormalizer_euclideanSpace (s : ℂ) :
    radialNormalizer (EuclideanSpace ℝ (Fin m)) s =
      (Real.pi : ℂ) ^ ((s + m) / 2) * (Complex.Gamma ((s + m) / 2))⁻¹ := by
  simp [radialNormalizer]

/-- `π^{(m+1)/2+p}/Γ((m+1)/2 + p)` as a real number. -/
theorem radialNormalizer_two_mul_add_one (p : ℕ) :
    radialNormalizer (EuclideanSpace ℝ (Fin m)) (2 * p + 1) =
      ((Real.pi ^ p * Real.pi ^ (((m : ℝ) + 1) / 2) / Real.Gamma (((m : ℝ) + 1) / 2 + p) : ℝ) :
        ℂ) := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [radialNormalizer, finrank_euclideanSpace_fin,
    show (2 * (p : ℂ) + 1 + m) / 2 = (((((m : ℝ) + 1) / 2 + p : ℝ)) : ℂ) by push_cast; ring,
    Complex.Gamma_ofReal, ← Complex.ofReal_cpow hπ.le, Real.rpow_add hπ, Real.rpow_natCast]
  push_cast
  ring

/-- `π^{(m+1)/2+p}/Γ((m+1)/2+p) = N(2p + 1)`. -/
theorem pi_rpow_div_Gamma_eq_radialNormalizer (p : ℕ) :
    ((π ^ (((m : ℝ) + 1) / 2 + p) / Real.Gamma (((m : ℝ) + 1) / 2 + p) : ℝ) : ℂ) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (2 * p + 1) := by
  rw [radialNormalizer_two_mul_add_one, Real.rpow_add pi_pos, Real.rpow_natCast, mul_comm (π ^ _)]

theorem radialNormalizer_two_sub :
    radialNormalizer (EuclideanSpace ℝ (Fin m)) (2 - m) = Real.pi := by
  rw [radialNormalizer_euclideanSpace, show (2 - (m : ℂ) + m) / 2 = 1 by ring, Complex.cpow_one,
    Complex.Gamma_one, inv_one, mul_one]

/-- Near a zero `z₀ + c + m = 0` of the normalizing factor, it does not vanish elsewhere. -/
theorem eventually_radialNormalizer_ne_zero {c z₀ : ℂ} (h : z₀ + c + m = 0) :
    ∀ᶠ z in 𝓝[≠] z₀, radialNormalizer (EuclideanSpace ℝ (Fin m)) (z + c) ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ one_pos)] with
    z hne hb
  rw [radialNormalizer_euclideanSpace]
  have hz : z - z₀ ≠ 0 := sub_ne_zero.2 hne
  have hlt : ‖z - z₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hb
  refine mul_ne_zero ((Complex.cpow_ne_zero_iff_of_exponent_ne_zero fun h0 => hz ?_).2
    (by exact_mod_cast Real.pi_ne_zero)) (inv_ne_zero (Complex.Gamma_ne_zero fun k hk => ?_))
  · linear_combination 2 * h0 - h
  · have e : z - z₀ = -2 * (k : ℂ) := by linear_combination 2 * hk - h
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact hz (by simpa using e)
    · rw [e, norm_mul, norm_neg, Complex.norm_natCast] at hlt
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      norm_num at hlt
      linarith

/-- `Γ(a/2)/π^{a/2} · π^{(a+m)/2}/Γ((a + m)/2) = π^{m/2}Γ(a/2)/Γ((m + a)/2)`. -/
theorem gamma_div_pi_mul_radialNormalizer (a : ℝ) :
    ((Real.Gamma (a / 2) / π ^ (a / 2) : ℝ) : ℂ) * radialNormalizer (EuclideanSpace ℝ (Fin m)) (a : ℂ) =
      ((π ^ ((m : ℝ) / 2) * Real.Gamma (a / 2) / Real.Gamma (((m : ℝ) + a) / 2) : ℝ) : ℂ) := by
  rw [radialNormalizer_ofReal, finrank_euclideanSpace_fin, ← Complex.ofReal_mul]
  congr 1
  rw [show (a + m) / 2 = a / 2 + (m : ℝ) / 2 by ring, Real.rpow_add pi_pos, add_comm (a / 2)]
  have : π ^ (a / 2) ≠ 0 := (Real.rpow_pos_of_pos pi_pos _).ne'
  field_simp

/-! ## [BDKD05bb, (3.30)]: the constants `c_{m,q}` of the convolutions -/

variable (m) in
/-- **`c_{m,q}(α, β) = (−1)^q/2^q π^{m/2} Γ(−(α + β + m)/2 − q)/(Γ(−α/2)Γ(−β/2))`**
[BDKD05bb, (3.30)], `c_{m,0} = c_m`. -/
def convConstPow (q : ℕ) (α β : ℂ) : ℂ :=
  (-1) ^ q / 2 ^ q * (Real.pi : ℂ) ^ ((m : ℂ) / 2) * Complex.Gamma (-(α + β + m) / 2 - q) *
    (Complex.Gamma (-α / 2))⁻¹ * (Complex.Gamma (-β / 2))⁻¹

/-- **`c_{m,0} = c_m`** [BDKD05bb, (3.30)]. -/
theorem convConstPow_zero (α β : ℂ) :
    convConstPow m 0 α β = convConst (EuclideanSpace ℝ (Fin m)) α β := by
  simp [convConstPow, convConst]

/-- **The constant of [BDKD05bb, (5.5)]**: `(Γ(p/2)/π^{p/2})² c_{m,p}(−m − p, −m − p) =
(−1)ᵖ/2ᵖ π^{m/2} Γ(m/2)/Γ(p) [Γ(p/2)/Γ((m + p)/2)]² · Γ(p)/πᵖ`, `p ≥ 1`. -/
theorem convConstPow_hilbertT {p : ℕ} (hp : 1 ≤ p) :
    Complex.Gamma ((p : ℂ) / 2) / (Real.pi : ℂ) ^ ((p : ℂ) / 2) *
        (Complex.Gamma ((p : ℂ) / 2) / (Real.pi : ℂ) ^ ((p : ℂ) / 2)) *
        convConstPow m p (-m - p) (-m - p) =
      (-1) ^ p / 2 ^ p * (Real.pi : ℂ) ^ ((m : ℂ) / 2) * Complex.Gamma ((m : ℂ) / 2) /
          Complex.Gamma p * (Complex.Gamma ((p : ℂ) / 2) / Complex.Gamma (((m : ℂ) + p) / 2)) ^ 2 *
        (Complex.Gamma p / (Real.pi : ℂ) ^ p) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hGp : Complex.Gamma (p : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; omega)
  have hGm : Complex.Gamma (((m : ℂ) + p) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; positivity)
  have hpp : (Real.pi : ℂ) ^ ((p : ℂ) / 2) * (Real.pi : ℂ) ^ ((p : ℂ) / 2) = (Real.pi : ℂ) ^ p := by
    rw [← Complex.cpow_add _ _ hπ, show (p : ℂ) / 2 + p / 2 = (p : ℕ) by ring,
      Complex.cpow_natCast]
  have hpp0 : (Real.pi : ℂ) ^ ((p : ℂ) / 2) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  rw [convConstPow, show -(-(m : ℂ) - p + (-m - p) + m) / 2 - p = (m : ℂ) / 2 by ring,
    show -(-(m : ℂ) - p) / 2 = ((m : ℂ) + p) / 2 by ring]
  field_simp
  rw [← hpp]
  ring

/-- `c_{m,q}(α, β)(2πi)^q N(−α−β−2m−2q) = (−i)^q N(−α−m) N(−β−m)`, `Γ(−(α + β + m)/2 − q) ≠ 0`. -/
theorem convConstPow_mul_radialNormalizer (q : ℕ) {α β : ℂ}
    (hz : Complex.Gamma (-(α + β + m) / 2 - q) ≠ 0) :
    convConstPow m q α β * (2 * Real.pi * Complex.I) ^ q *
        radialNormalizer (EuclideanSpace ℝ (Fin m)) (-(α + β + m + 2 * q) - m) =
      (-Complex.I) ^ q * radialNormalizer (EuclideanSpace ℝ (Fin m)) (-α - m) *
        radialNormalizer (EuclideanSpace ℝ (Fin m)) (-β - m) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h := radialNormalizer_neg_sub (V := EuclideanSpace ℝ (Fin m))
  simp only [finrank_euclideanSpace_fin] at h
  rw [h, h, h, convConstPow, show -(α + β + m + 2 * q) / 2 = -(α + β + m) / 2 - q by ring]
  have e : (Real.pi : ℂ) ^ (-α / 2) * (Real.pi : ℂ) ^ (-β / 2) =
      (Real.pi : ℂ) ^ ((m : ℂ) / 2) * (Real.pi : ℂ) ^ (-(α + β + m) / 2 - q) *
        (Real.pi : ℂ) ^ q := by
    rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ hπ, ← Complex.cpow_add _ _ hπ,
      ← Complex.cpow_add _ _ hπ]
    congr 1; ring
  have h2 : (2 : ℂ) ^ q ≠ 0 := pow_ne_zero _ two_ne_zero
  rw [show (-Complex.I) ^ q = (-1) ^ q * Complex.I ^ q by rw [← mul_pow]; ring,
    show (2 * (Real.pi : ℂ) * Complex.I) ^ q = 2 ^ q * (Real.pi : ℂ) ^ q * Complex.I ^ q by
      rw [mul_pow, mul_pow]]
  calc _ = (-1) ^ q * Complex.I ^ q * ((Real.pi : ℂ) ^ ((m : ℂ) / 2) *
        (Real.pi : ℂ) ^ (-(α + β + m) / 2 - q) * (Real.pi : ℂ) ^ q) *
        (Complex.Gamma (-α / 2))⁻¹ * (Complex.Gamma (-β / 2))⁻¹ *
        (Complex.Gamma (-(α + β + m) / 2 - q) * (Complex.Gamma (-(α + β + m) / 2 - q))⁻¹) *
          (2 ^ q * (2 ^ q)⁻¹) := by ring
    _ = _ := by rw [← e, mul_inv_cancel₀ hz, mul_inv_cancel₀ h2]; ring

/-- `Γ(−(α + β + m)/2 − q) ≠ 0` off `α + β = −m − 2q + 2l`. -/
theorem Gamma_convConstPow_ne_zero {q : ℕ} {α β : ℂ}
    (h : ∀ l : ℕ, α + β ≠ -m - 2 * q + 2 * l) : Complex.Gamma (-(α + β + m) / 2 - q) ≠ 0 :=
  Complex.Gamma_ne_zero fun l hl => h l (by linear_combination (-2) * hl)

/-! ## [BDKD05bb, (5.7)]: the constants `a_{n,p}` of the Cauchy kernels -/

/-- **`a_{n,p} = (−1)ᵖ/2ᵖ · 2π^{n/2}/Γ(n/2 + p)`** [BDKD05bb, (5.7)], `a_{n,0} = a_n` the area of
`S^{n−1}`; the paper's `a_{m+1,p}` at `n = m + 1` and its `a_{m,p}` of (5.16) at `n = m`. -/
def cauchyConst (n p : ℕ) : ℝ :=
  (-1) ^ p / 2 ^ p * (2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma (n / 2 + p))

theorem cauchyConst_zero (n : ℕ) :
    cauchyConst n 0 = 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma (n / 2) := by
  simp [cauchyConst]

theorem cauchyConst_ne_zero {n : ℕ} (hn : 0 < n) (p : ℕ) : cauchyConst n p ≠ 0 := by
  have hG : 0 < Real.Gamma (n / 2 + p) := Real.Gamma_pos_of_pos (by positivity)
  unfold cauchyConst
  have : (0 : ℝ) < 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma (n / 2 + p) := by
    have := Real.pi_pos; positivity
  exact mul_ne_zero (div_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num)))
    this.ne'

/-- `(2/a_{m+1,p}) π^{(m+1)/2+p}/Γ((m+1)/2 + p) = (−2)ᵖπᵖ`. -/
theorem two_div_cauchyConst_mul_radialNormalizer (p : ℕ) :
    (2 / (cauchyConst (m + 1) p : ℂ)) *
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (2 * p + 1) = (-2) ^ p * (Real.pi : ℂ) ^ p := by
  rw [radialNormalizer_two_mul_add_one]
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have hG : 0 < Real.Gamma (((m : ℝ) + 1) / 2 + p) := Real.Gamma_pos_of_pos (by positivity)
  have hR : 0 < Real.pi ^ (((m : ℝ) + 1) / 2) := Real.rpow_pos_of_pos hπ _
  have h1 : ((-1 : ℝ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; norm_num
  have key : 2 / cauchyConst (m + 1) p * (Real.pi ^ p * Real.pi ^ (((m : ℝ) + 1) / 2) /
      Real.Gamma (((m : ℝ) + 1) / 2 + p)) = (-2) ^ p * Real.pi ^ p := by
    unfold cauchyConst
    push_cast
    rw [show (-2 : ℝ) ^ p = (-1) ^ p * 2 ^ p by rw [← mul_pow]; norm_num]
    field_simp
    linear_combination (-1 : ℝ) * h1
  exact_mod_cast key

/-- `(2/a_{m+1}) π^{(m+1)/2}/Γ((m+1)/2) = 1`. -/
theorem two_div_cauchyConst_zero_mul_radialNormalizer :
    (2 / (cauchyConst (m + 1) 0 : ℂ)) * radialNormalizer (EuclideanSpace ℝ (Fin m)) 1 = 1 := by
  have h := two_div_cauchyConst_mul_radialNormalizer (m := m) 0
  simpa using h

/-- `a_{m+1}/a_{m+1,p} = (−2)ᵖ((m + 1)/2)_p`. -/
theorem cauchyConst_div_cauchyConst (p : ℕ) :
    (cauchyConst (m + 1) 0 : ℂ) / cauchyConst (m + 1) p =
      (-2) ^ p * pochC (((m : ℂ) + 1) / 2) p := by
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  have h0 : (0 : ℝ) < ((m : ℝ) + 1) / 2 := by positivity
  have hpoch := pochC_ofReal_eq_Gamma_div h0 p
  push_cast at hpoch
  rw [hpoch]
  have hG0 : 0 < Real.Gamma (((m : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos h0
  have hGp : 0 < Real.Gamma (((m : ℝ) + 1) / 2 + p) := Real.Gamma_pos_of_pos (by positivity)
  have hR : 0 < Real.pi ^ (((m : ℝ) + 1) / 2) := Real.rpow_pos_of_pos hπ _
  have h1 : ((-1 : ℝ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; norm_num
  have key : cauchyConst (m + 1) 0 / cauchyConst (m + 1) p =
      (-2) ^ p * (Real.Gamma (((m : ℝ) + 1) / 2 + p) / Real.Gamma (((m : ℝ) + 1) / 2)) := by
    unfold cauchyConst
    push_cast
    simp only [pow_zero, div_one, one_mul, add_zero]
    rw [show (-2 : ℝ) ^ p = (-1) ^ p * 2 ^ p by rw [← mul_pow]; norm_num]
    field_simp
    linear_combination (-1 : ℝ) * h1
  have := congrArg (fun x : ℝ => (x : ℂ)) key
  push_cast at this ⊢
  exact this

/-- `(1/a_{m+1,p}) (−i)ᵖ π^{(m+1)/2+p}/Γ((m+1)/2+p) = ½(2πi)ᵖ`. -/
theorem inv_cauchyConst_mul_pi_rpow_div_Gamma (p : ℕ) :
    ((cauchyConst (m + 1) p)⁻¹ : ℂ) * ((-Complex.I) ^ p *
      ((π ^ (((m : ℝ) + 1) / 2 + p) / Real.Gamma (((m : ℝ) + 1) / 2 + p) : ℝ) : ℂ)) =
      1 / 2 * (2 * π * Complex.I) ^ p := by
  have h := two_div_cauchyConst_mul_radialNormalizer (m := m) p
  rw [pi_rpow_div_Gamma_eq_radialNormalizer]
  have hpow : (2 * (π : ℂ) * Complex.I) ^ p = (-Complex.I) ^ p * ((-2) ^ p * (π : ℂ) ^ p) := by
    rw [← mul_pow, ← mul_pow]; ring_nf
  rw [hpow, ← h]
  ring

/-- The constant of the corrected (5.37) for odd `p = 2j + 1`. -/
theorem neg_two_div_cauchyConst_odd (m j : ℕ) :
    -(2 / cauchyConst (m + 1) (2 * j + 1)) =
      -(Real.Gamma (((m : ℝ) + ((2 * j + 1 : ℕ) : ℝ)) / 2) /
          (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (((2 * j + 1 : ℕ) : ℝ) / 2))) *
        (Real.Gamma (((2 * j + 1 : ℕ) : ℝ) / 2) / Real.pi ^ (((2 * j + 1 : ℕ) : ℝ) / 2)) *
        ((-(m : ℝ) - ((2 * j + 1 : ℕ) : ℝ)) * ∏ i ∈ Finset.range j,
          (-(2 * Real.pi) * (-(m : ℝ) - ((2 * j + 1 : ℕ) : ℝ) - 2 - 2 * (i : ℝ)))) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  set z : ℝ := ((m : ℝ) + ((2 * j + 1 : ℕ) : ℝ)) / 2 with hz
  have hz0 : 0 < z := by rw [hz]; positivity
  have hprod : ∏ i ∈ Finset.range j,
      (-(2 * Real.pi) * (-(m : ℝ) - ((2 * j + 1 : ℕ) : ℝ) - 2 - 2 * (i : ℝ))) =
      (4 * Real.pi) ^ j * ∏ i ∈ Finset.range j, ((z + 1) + i) := by
    rw [show (4 * Real.pi) ^ j = ∏ _i ∈ Finset.range j, (4 * Real.pi) by simp,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [hz]; push_cast; ring
  have hG := Gamma_mul_prod_range (z := z + 1) (by positivity) j
  rw [Real.Gamma_add_one hz0.ne'] at hG
  have hw : z + 1 + j = ((m + 1 : ℕ) : ℝ) / 2 + ((2 * j + 1 : ℕ) : ℝ) := by
    rw [hz]; push_cast; ring
  rw [hw] at hG
  have hpow : Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ (((2 * j + 1 : ℕ) : ℝ) / 2) =
      Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2) * Real.pi ^ j := by
    rw [← Real.rpow_add hπ, ← Real.rpow_natCast, ← Real.rpow_add hπ]
    congr 1; push_cast; ring
  have hm2 : -(m : ℝ) - ((2 * j + 1 : ℕ) : ℝ) = -2 * z := by rw [hz]; ring
  have ha : cauchyConst (m + 1) (2 * j + 1) = -Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2) /
      (4 ^ j * Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + ((2 * j + 1 : ℕ) : ℝ))) := by
    have h1 : ((-1 : ℝ)) ^ (2 * j + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    have h2 : (2 : ℝ) ^ (2 * j + 1) = 2 * 4 ^ j := by rw [pow_succ, pow_mul]; norm_num; ring
    have hG0 : 0 < Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + ((2 * j + 1 : ℕ) : ℝ)) :=
      Real.Gamma_pos_of_pos (by positivity)
    unfold cauchyConst
    rw [h1, h2]
    field_simp
  rw [hprod, hm2, ha]
  set Gw := Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + ((2 * j + 1 : ℕ) : ℝ))
  set Gz := Real.Gamma z
  set Gh := Real.Gamma (((2 * j + 1 : ℕ) : ℝ) / 2)
  set A := Real.pi ^ ((m : ℝ) / 2)
  set B := Real.pi ^ (((2 * j + 1 : ℕ) : ℝ) / 2)
  set C := Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2)
  set Q := ∏ i ∈ Finset.range j, ((z + 1) + i)
  have hGh : 0 < Gh := Real.Gamma_pos_of_pos (by positivity)
  have hA : 0 < A := Real.rpow_pos_of_pos hπ _
  have hB : 0 < B := Real.rpow_pos_of_pos hπ _
  have hC : 0 < C := Real.rpow_pos_of_pos hπ _
  have hGw : 0 < Gw := Real.Gamma_pos_of_pos (by positivity)
  rw [mul_pow]
  field_simp
  linear_combination (-(A * B)) * hG + (z * Gz * Q) * hpow

/-- The constant of the corrected (5.37) for even `p = 2j`. -/
theorem neg_two_div_cauchyConst_even (m j : ℕ) :
    -(2 / cauchyConst (m + 1) (2 * j)) =
      -(Real.Gamma (((m : ℝ) + ((2 * j : ℕ) : ℝ) + 1) / 2) /
          (Real.pi ^ ((m : ℝ) / 2) * Real.Gamma ((((2 * j : ℕ) : ℝ) + 1) / 2))) *
        (Real.Gamma ((((2 * j : ℕ) : ℝ) + 1) / 2) / Real.pi ^ ((((2 * j : ℕ) : ℝ) + 1) / 2)) *
        ∏ i ∈ Finset.range j,
          (-(2 * Real.pi) * (-(m : ℝ) - ((2 * j : ℕ) : ℝ) - 1 - 2 * (i : ℝ))) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  set z : ℝ := ((m : ℝ) + ((2 * j : ℕ) : ℝ) + 1) / 2 with hz
  have hz0 : 0 < z := by rw [hz]; positivity
  have hprod : ∏ i ∈ Finset.range j,
      (-(2 * Real.pi) * (-(m : ℝ) - ((2 * j : ℕ) : ℝ) - 1 - 2 * (i : ℝ))) =
      (4 * Real.pi) ^ j * ∏ i ∈ Finset.range j, (z + i) := by
    rw [show (4 * Real.pi) ^ j = ∏ _i ∈ Finset.range j, (4 * Real.pi) by simp,
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [hz]; push_cast; ring
  have hG := Gamma_mul_prod_range hz0 j
  have hw : z + j = ((m + 1 : ℕ) : ℝ) / 2 + ((2 * j : ℕ) : ℝ) := by
    rw [hz]; push_cast; ring
  rw [hw] at hG
  have hpow : Real.pi ^ ((m : ℝ) / 2) * Real.pi ^ ((((2 * j : ℕ) : ℝ) + 1) / 2) =
      Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2) * Real.pi ^ j := by
    rw [← Real.rpow_add hπ, ← Real.rpow_natCast, ← Real.rpow_add hπ]
    congr 1; push_cast; ring
  have ha : cauchyConst (m + 1) (2 * j) = Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2) /
      (4 ^ j * Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + ((2 * j : ℕ) : ℝ)) / 2) := by
    have h1 : ((-1 : ℝ)) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
    have h2 : (2 : ℝ) ^ (2 * j) = 4 ^ j := by rw [pow_mul]; norm_num
    have hG0 : 0 < Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + ((2 * j : ℕ) : ℝ)) :=
      Real.Gamma_pos_of_pos (by positivity)
    unfold cauchyConst
    rw [h1, h2]
    field_simp
  rw [hprod, ha]
  set Gw := Real.Gamma (((m + 1 : ℕ) : ℝ) / 2 + ((2 * j : ℕ) : ℝ))
  set Gz := Real.Gamma z
  set Gh := Real.Gamma ((((2 * j : ℕ) : ℝ) + 1) / 2)
  set A := Real.pi ^ ((m : ℝ) / 2)
  set B := Real.pi ^ ((((2 * j : ℕ) : ℝ) + 1) / 2)
  set C := Real.pi ^ (((m + 1 : ℕ) : ℝ) / 2)
  set Q := ∏ i ∈ Finset.range j, (z + i)
  have hGh : 0 < Gh := Real.Gamma_pos_of_pos (by positivity)
  have hA : 0 < A := Real.rpow_pos_of_pos hπ _
  have hB : 0 < B := Real.rpow_pos_of_pos hπ _
  have hC : 0 < C := Real.rpow_pos_of_pos hπ _
  have hGw : 0 < Gw := Real.Gamma_pos_of_pos (by positivity)
  rw [mul_pow]
  field_simp
  linear_combination (A * B) * hG - (Gz * Q) * hpow

/-- **`a_{3,p} = (−1)ᵖ4π/(2p + 1)!!`** [BDKD06c, (5.6)]. -/
theorem cauchyConst_three (p : ℕ) :
    cauchyConst 3 p = (-1) ^ p * (4 * Real.pi) / ((2 * p + 1).doubleFactorial : ℝ) := by
  rw [cauchyConst, show ((3 : ℕ) : ℝ) / 2 + p = p + 1 + 1 / 2 by norm_num; ring,
    Real.Gamma_nat_add_one_add_half, show ((3 : ℕ) : ℝ) / 2 = 1 + 1 / 2 by norm_num,
    Real.rpow_add Real.pi_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hs : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have hd : (0 : ℝ) < ((2 * p + 1).doubleFactorial : ℝ) := by
    exact_mod_cast Nat.doubleFactorial_pos _
  field_simp
  ring

/-- **`a_{2,p} = (−1)ᵖπ/(2^{p−1}p!)`** [BDKD06c, §5.2]. -/
theorem cauchyConst_two (p : ℕ) :
    cauchyConst 2 p = (-1) ^ p * Real.pi / ((2 : ℝ) ^ ((p : ℤ) - 1) * p.factorial) := by
  rw [cauchyConst, show ((2 : ℕ) : ℝ) / 2 + p = (p : ℝ) + 1 by norm_num; ring,
    Real.Gamma_nat_eq_factorial,
    show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one, zpow_sub₀ (two_ne_zero' ℝ), zpow_natCast,
    zpow_one]
  have hf : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  field_simp

/-! ## Powers of the norm -/

/-- `|ξ|^{a}|ξ|² = |ξ|^{a+2}` off `0`. -/
theorem cpow_norm_mul_sq {ξ : EuclideanSpace ℝ (Fin m)} (hξ : ξ ≠ 0) (a : ℂ) :
    (‖ξ‖ : ℂ) ^ a * (‖ξ‖ : ℂ) ^ 2 = (‖ξ‖ : ℂ) ^ (a + 2) := by
  have hn : (‖ξ‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hξ
  rw [Complex.cpow_add _ _ hn, show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]

/-! ## `N(1 − m)` and `cT*_s`, `cU*_s` as functions on `ℝᵐ` -/

section FunctionForms

open MeasureTheory

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-- `N(1 − m) = π^{1/2}/Γ(1/2) = 1` on `ℝᵐ`. -/
theorem radialNormalizer_one_sub : radialNormalizer 𝔼 (1 - (m : ℂ)) = 1 := by
  rw [show (1 : ℂ) - m = ((1 - (m : ℝ) : ℝ) : ℂ) by push_cast; ring, radialNormalizer_ofReal,
    finrank_euclideanSpace_fin, show (1 - (m : ℝ) + m) / 2 = 1 / 2 by ring, Real.Gamma_one_half_eq,
    ← Real.sqrt_eq_rpow, div_self (Real.sqrt_pos.2 pi_pos).ne', Complex.ofReal_one]

/-- `c T*_s` is the function `g` if `c N(s)|x|^s = g(x)` off the origin, `Re s > −m`. -/
theorem isFunctionDist_smul_tStar (hm : 0 < m) {c s : ℝ} (hs : -(m : ℝ) < s) {g : 𝔼 → ℂ}
    (hg : ∀ x : 𝔼, x ≠ 0 → (c : ℂ) * (radialNormalizer 𝔼 s * (‖x‖ : ℂ) ^ (s : ℂ)) = g x) :
    IsFunctionDist ((c : ℂ) • tStar 𝔼 s) g := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  refine ((isFunctionDist_tStar (V := 𝔼) (s := s) (by simpa using hs)).smul _).congr_ae ?_
  filter_upwards [Measure.ae_ne volume 0] with x hx using hg x hx

/-- `c U*_s` is the function `g` if `c N(s + 1)|x|^s xⱼ/|x| = g(x)` off the origin. -/
theorem isFunctionDist_smul_uStar (hm : 0 < m) {c s : ℝ} (hs : -(m : ℝ) < s) (j : Fin m)
    {g : 𝔼 → ℂ} (hg : ∀ x : 𝔼, x ≠ 0 → (c : ℂ) * (radialNormalizer 𝔼 (s + 1) *
      ((‖x‖ : ℂ) ^ (s : ℂ) * ((x j / ‖x‖ : ℝ) : ℂ))) = g x) :
    IsFunctionDist ((c : ℂ) • uStar 𝔼 (EuclideanSpace.single j 1) s) g := by
  have : Nontrivial 𝔼 := Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  refine ((isFunctionDist_uStar (V := 𝔼) (EuclideanSpace.single j 1) (s := s)
    (by simpa using hs)).smul _).congr_ae ?_
  filter_upwards [Measure.ae_ne volume 0] with x hx
  rw [← hg x hx, EuclideanSpace.inner_single_right]
  simp

end FunctionForms

end ClassicalAnalysis
