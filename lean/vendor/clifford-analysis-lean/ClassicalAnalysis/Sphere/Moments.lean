/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.Sphere.Polar
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Gaussian moments and the moments of the sphere

For a multi-index `α` and the surface measure `σ = sphereMeasure n` of `Sphere/Polar.lean`,

`∫_{S^{n−1}} ω^α dσ = 2 ∏ᵢ Γ((αᵢ + 1)/2) / Γ((|α| + n)/2)`  if every `αᵢ` is even, `0` otherwise.

The Gaussian integral `∫_{ℝⁿ} x^α e^{−|x|²/2} dx` is computed twice: by Fubini it is a product
of one-variable moments `∫_ℝ t^a e^{−t²/2} dt` (zero for odd `a`, `2^{(a+1)/2} Γ((a+1)/2)` for
even `a`), and by polar coordinates it is `2^{(n+|α|)/2−1} Γ((n+|α|)/2)` times the sphere
integral (`integral_gaussian_smul_homogeneous`).  The library's Gaussian `e^{−|x|²/2}` is used
throughout; the powers of `2` cancel, and the result is the one usually derived with
`e^{−|x|²}`.

## Main results

* `integrable_pow_mul_exp_neg_sq_div_two`, `integrable_prod_pow_mul_gaussian`,
  `integrable_eval_mul_gaussian` — `t^k e^{−t²/2}`, `x^α e^{−|x|²/2}` and `p(x) e^{−|x|²/2}`
  (`p` a real polynomial) are integrable, the Gaussian being the product of its one-variable
  factors (`gaussian_eq_prod`); `integral_gaussian_eq` — `∫ e^{−|x|²/2} dx = (2π)^{n/2}`.
* `integral_pow_mul_exp_neg_sq_div_two_of_odd`, `integral_pow_mul_exp_neg_sq_div_two_of_even` —
  the one-variable Gaussian moments; `integral_prod_pow_mul_gaussian` — their product is the
  Gaussian integral of a monomial on `ℝⁿ`.
* `integral_unitSphere_prod_pow` — **the moments of the sphere**, for every `n` (at `n = 0` the
  sphere is empty and mathlib's `Γ(0) = 0`).
* `gaussianRadialFactor` — `2^{m/2−1} Γ(m/2) = ∫₀^∞ r^{m−1} e^{−r²/2} dr`, the factor by which a
  Gaussian integral of a homogeneous function is a sphere integral.
* `continuous_eval_smul_euclideanSpaceEquiv`, `eval_zero_eq_zero_of_isHomogeneous` — polynomials
  on spheres of any radius, and at the origin.

The mean-value property and Pizzetti's formula, which read these moments on spherical harmonics,
are `Spherical/Moments.lean` of `CliffordAnalysis`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory Set

namespace ClassicalAnalysis

variable {n : ℕ}

/-! ## Polynomials times the Gaussian are integrable -/

/-- `t^k e^{−t²/2}` is integrable on `ℝ`. -/
theorem integrable_pow_mul_exp_neg_sq_div_two (k : ℕ) :
    Integrable fun t : ℝ => t ^ k * Real.exp (-t ^ 2 / 2) := by
  have hk : (-1 : ℝ) < k := by
    have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
    linarith
  refine (integrable_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) hk).congr
    (Filter.Eventually.of_forall fun t => ?_)
  simp only [Real.rpow_natCast]
  congr 2
  ring

/-- The Gaussian is the product of its one-variable factors. -/
theorem gaussian_eq_prod (x : EuclideanPoint n) :
    gaussian x = ∏ i, Real.exp (-x i ^ 2 / 2) := by
  rw [gaussian, euclideanNormSq, ← Real.exp_sum]
  congr 1
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A monomial times the Gaussian is integrable on `ℝⁿ`. -/
theorem integrable_prod_pow_mul_gaussian (α : Fin n → ℕ) :
    Integrable fun x : EuclideanPoint n => (∏ i, x i ^ α i) * gaussian x := by
  have h := Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure ℝ))
    (f := fun i (t : ℝ) => t ^ α i * Real.exp (-t ^ 2 / 2))
    (fun i => integrable_pow_mul_exp_neg_sq_div_two (α i))
  rw [← volume_pi] at h
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [gaussian_eq_prod, ← Finset.prod_mul_distrib]

/-- **A polynomial times the Gaussian is integrable on `ℝⁿ`.** -/
theorem integrable_eval_mul_gaussian (p : MvPolynomial (Fin n) ℝ) :
    Integrable fun x : EuclideanPoint n => MvPolynomial.eval x p * gaussian x := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
      refine ((integrable_prod_pow_mul_gaussian u).const_mul a).congr
        (Filter.Eventually.of_forall fun x => ?_)
      simp only [MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun i => pow_zero (x i))]
      ring
  | add p q hp hq =>
      refine (hp.add hq).congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.add_apply, map_add, add_mul]

/-- The Gaussian integrates to `(2π)^{n/2}`. -/
theorem integral_gaussian_eq : ∫ x : EuclideanPoint n, gaussian x = Real.sqrt (2 * Real.pi) ^ n := by
  simp_rw [gaussian_eq_prod]
  rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ => Real.exp (-t ^ 2 / 2)), Fintype.card_fin]
  congr 1
  have h := integral_gaussian (1 / 2)
  rw [show Real.pi / (1 / 2) = 2 * Real.pi by ring] at h
  rw [← h]
  congr 1
  funext t
  congr 1
  ring

/-! ## One-variable Gaussian moments -/

/-- **Odd Gaussian moments vanish**: `∫_ℝ t^a e^{−t²/2} dt = 0` for odd `a`, the integrand
being odd. -/
theorem integral_pow_mul_exp_neg_sq_div_two_of_odd {a : ℕ} (ha : Odd a) :
    ∫ t : ℝ, t ^ a * Real.exp (-t ^ 2 / 2) = 0 := by
  have h := integral_neg_eq_self (fun t : ℝ => t ^ a * Real.exp (-t ^ 2 / 2)) volume
  simp only [ha.neg_pow, neg_sq, neg_mul, integral_neg] at h
  linarith

/-- **Even Gaussian moments**: `∫_ℝ t^a e^{−t²/2} dt = 2^{(a+1)/2} Γ((a+1)/2)` for even `a`,
twice the half-line moment `integral_Ioi_pow_mul_exp_neg_sq_div_two`. -/
theorem integral_pow_mul_exp_neg_sq_div_two_of_even {a : ℕ} (ha : Even a) :
    ∫ t : ℝ, t ^ a * Real.exp (-t ^ 2 / 2) =
      2 ^ (((a : ℝ) + 1) / 2) * Real.Gamma (((a : ℝ) + 1) / 2) := by
  have h := integral_comp_abs (f := fun t : ℝ => t ^ a * Real.exp (-t ^ 2 / 2))
  simp only [ha.pow_abs, sq_abs] at h
  rw [h, integral_Ioi_pow_mul_exp_neg_sq_div_two, Real.rpow_sub (by norm_num), Real.rpow_one]
  ring

/-! ## Gaussian moments on `ℝⁿ` -/

/-- **Gaussian integrals of monomials factor**:
`∫_{ℝⁿ} x^α e^{−|x|²/2} dx = ∏ᵢ ∫_ℝ t^{αᵢ} e^{−t²/2} dt` (Fubini). -/
theorem integral_prod_pow_mul_gaussian (α : Fin n → ℕ) :
    ∫ x : EuclideanPoint n, (∏ i, x i ^ α i) * gaussian x =
      ∏ i, ∫ t : ℝ, t ^ α i * Real.exp (-t ^ 2 / 2) := by
  simp_rw [gaussian_eq_prod, ← Finset.prod_mul_distrib]
  exact integral_fintype_prod_volume_eq_prod (fun i (t : ℝ) => t ^ α i * Real.exp (-t ^ 2 / 2))

/-! ## Moments of the sphere -/

/-- A monomial `x^α` is homogeneous of degree `|α|` along rays. -/
theorem prod_pow_smul (α : Fin n → ℕ) (r : ℝ) (x : EuclideanPoint n) :
    ∏ i, (r • x) i ^ α i = r ^ (∑ i, α i) * ∏ i, x i ^ α i := by
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, mul_pow]

/-- **The moments of the sphere.**  For a multi-index `α`,

`∫_{S^{n−1}} ω^α dσ(ω) = 2 ∏ᵢ Γ((αᵢ + 1)/2) / Γ((|α| + n)/2)`  if every `αᵢ` is even,

and `0` otherwise.  The Gaussian integral of `x^α` is a product of one-variable moments
(`integral_prod_pow_mul_gaussian`), and also `2^{(n+|α|)/2−1} Γ((n+|α|)/2)` times the sphere
integral (`integral_gaussian_smul_homogeneous`).  True for every `n`: at `n = 0` the sphere is
empty and `Γ(0) = 0` in mathlib. -/
theorem integral_unitSphere_prod_pow (α : Fin n → ℕ) :
    ∫ ω, ∏ i, euclideanSpaceEquiv n ω i ^ α i ∂sphereMeasure n =
      if ∀ i, Even (α i) then
        2 * (∏ i, Real.Gamma (((α i : ℝ) + 1) / 2)) /
          Real.Gamma ((((∑ i, α i : ℕ) : ℝ) + n) / 2)
      else 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Measure.eq_zero_of_isEmpty (sphereMeasure 0)]
  set k := ∑ i, α i
  have hkey := integral_gaussian_smul_homogeneous hn (fun x : EuclideanPoint n => ∏ i, x i ^ α i)
    k (fun ω r _ => by simp only [prod_pow_smul, smul_eq_mul]; rfl)
  simp only [smul_eq_mul] at hkey
  rw [show (fun x : EuclideanPoint n => gaussian x * ∏ i, x i ^ α i) =
      fun x => (∏ i, x i ^ α i) * gaussian x from funext fun x => mul_comm _ _,
    integral_prod_pow_mul_gaussian] at hkey
  set I := ∫ ω, ∏ i, euclideanSpaceEquiv n ω i ^ α i ∂sphereMeasure n
  have hC : 0 < 2 ^ (((n : ℝ) + k) / 2 - 1) * Real.Gamma (((n : ℝ) + k) / 2) :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by positivity))
  split_ifs with hα
  · rw [Finset.prod_congr rfl fun i _ => integral_pow_mul_exp_neg_sq_div_two_of_even (hα i),
      Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (by norm_num)] at hkey
    have hsum : ∑ i, ((α i : ℝ) + 1) / 2 = ((n : ℝ) + k) / 2 := by
      rw [← Finset.sum_div, Finset.sum_add_distrib]
      simp [k, add_comm]
    rw [hsum] at hkey
    have hΓ : Real.Gamma (((n : ℝ) + k) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have h2 : (2 : ℝ) ^ (((n : ℝ) + k) / 2) = 2 ^ (((n : ℝ) + k) / 2 - 1) * 2 := by
      rw [Real.rpow_sub (by norm_num), Real.rpow_one, div_mul_cancel₀ _ (by norm_num)]
    have h2' : (0 : ℝ) < 2 ^ (((n : ℝ) + k) / 2 - 1) := Real.rpow_pos_of_pos (by norm_num) _
    rw [add_comm (k : ℝ)]
    rw [h2] at hkey
    field_simp
    nlinarith [hkey]
  · push Not at hα
    obtain ⟨i, hi⟩ := hα
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (integral_pow_mul_exp_neg_sq_div_two_of_odd hi)] at hkey
    exact (mul_eq_zero.1 hkey.symm).resolve_left hC.ne'

/-- The radial Gaussian factor `2^{m/2−1} Γ(m/2) = ∫₀^∞ r^{m−1} e^{−r²/2} dr`, which appears
when a Gaussian integral of a function homogeneous of total degree `m − n` is reduced to the
sphere. -/
def gaussianRadialFactor (m : ℕ) : ℝ :=
  2 ^ ((m : ℝ) / 2 - 1) * Real.Gamma ((m : ℝ) / 2)

/-- The radial factor is positive for `0 < m`. -/
theorem gaussianRadialFactor_pos {m : ℕ} (hm : 0 < m) : 0 < gaussianRadialFactor m :=
  mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by positivity))

/-! ## Polynomials on spheres and at the origin -/

/-- Restrictions of real polynomials, read at any radius, are continuous on the sphere. -/
theorem continuous_eval_smul_euclideanSpaceEquiv (r : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    Continuous fun ω : unitSphere n => MvPolynomial.eval (r • euclideanSpaceEquiv n ω) p :=
  (MvPolynomial.continuous_eval p).comp
    (((euclideanSpaceEquiv n).continuous.comp continuous_subtype_val).const_smul r)

/-- A homogeneous polynomial of positive degree vanishes at the origin. -/
theorem eval_zero_eq_zero_of_isHomogeneous {d : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : p.IsHomogeneous d) (hd : d ≠ 0) : MvPolynomial.eval 0 p = 0 := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]
  by_contra h
  exact hd (by simpa using (hp h).symm)

end ClassicalAnalysis
