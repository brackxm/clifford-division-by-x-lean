/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.FinitePartRadialDirac
public import ClassicalAnalysis.RadialDistribution.RadialDelta

/-!
# The Taylor coefficients of the coordinate spherical means

For `φ` smooth on `ℝᵐ`, the coordinate spherical mean `Σ¹ⱼ[φ](r) = ∫_{S^{m−1}} ωⱼ φ(rω) dσ(ω)`
(`sphereIntegralRadialCoord`) is odd in `r`, its even derivatives vanish at `0`, and its odd ones
are `{∂_r^{2l+1} Σ¹ⱼ[φ]}_{r=0} = a_m ∂ⱼΔˡφ(0)/C(l + 1)`, `C(l) = 2^{2l} l!/(2l)! · Γ(m/2 + l)/Γ(m/2)`
[BDKS05, Proposition 3.3 (ii) at `p = 0`]: the companion of the even mean `Σ⁰[φ]`
(`iteratedDeriv_two_mul_sphereIntegralRadial_zero_eq_div`).

## The argument

* `Σ¹ⱼ[φ](−r) = −Σ¹ⱼ[φ](r)` by `ω ↦ −ω`, which preserves `σ`; hence the even derivatives at `0`
  vanish (`iteratedDeriv_comp_neg`).
* `r Σ⁰[∂ⱼφ] = r ∂_r Σ¹ⱼ[φ] + (m − 1) Σ¹ⱼ[φ]` for `r > 0` (`mul_sphereIntegralRadial_coordDeriv`)
  extends to every `r` by the parities, and `2l + 1` derivatives at `0` (Leibniz,
  `(r h)^{(n+1)}(0) = (n + 1) h^{(n)}(0)`) give `(m + 2l) ∂_r^{2l+1}Σ¹ⱼ[φ](0) = (2l + 1)
  ∂_r^{2l}Σ⁰[∂ⱼφ](0)`; the even coefficients of `Σ⁰` and `C(l + 1) = C(l)(m + 2l)/(2l + 1)` finish.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace ClassicalAnalysis

variable {m : ℕ} {φ : EuclideanPoint m → ℝ}

/-- **`Σ¹ⱼ[φ]` is odd**: `Σ¹ⱼ[φ](−r) = −Σ¹ⱼ[φ](r)`. -/
theorem sphereIntegralRadialCoord_neg (j : Fin m) (φ : EuclideanPoint m → ℝ) (r : ℝ) :
    sphereIntegralRadialCoord m j φ (-r) = -sphereIntegralRadialCoord m j φ r := by
  have h := integral_comp_linearIsometrySphereHomeomorph (n := m) (LinearIsometryEquiv.neg ℝ)
    (fun w : unitSphere m => (w : EuclideanSpace ℝ (Fin m)) j * φ (r • euclideanSpaceEquiv m w))
  simp only [coe_linearIsometrySphereHomeomorph, LinearIsometryEquiv.coe_neg,
    map_neg, smul_neg] at h
  rw [sphereIntegralRadialCoord, sphereIntegralRadialCoord, ← h, ← integral_neg]
  congr 1
  funext w
  simp [neg_smul]

/-- **The even derivatives of `Σ¹ⱼ[φ]` vanish at `0`.** -/
theorem iteratedDeriv_sphereIntegralRadialCoord_zero_of_even (j : Fin m) (φ : EuclideanPoint m → ℝ)
    {k : ℕ} (hk : Even k) : iteratedDeriv k (sphereIntegralRadialCoord m j φ) 0 = 0 := by
  have h := iteratedDeriv_comp_neg k (sphereIntegralRadialCoord m j φ) 0
  have hodd : (fun x => sphereIntegralRadialCoord m j φ (-x)) =
      fun x => -sphereIntegralRadialCoord m j φ x := funext (sphereIntegralRadialCoord_neg j φ)
  rw [hodd, iteratedDeriv_fun_neg, neg_zero, hk.neg_one_pow, one_smul] at h
  linarith

/-- **`r Σ⁰[∂ⱼφ] = r ∂_r Σ¹ⱼ[φ] + (m − 1) Σ¹ⱼ[φ]` for every `r`.** -/
theorem mul_sphereIntegralRadial_coordDeriv_of_real (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (j : Fin m) (r : ℝ) :
    r * sphereIntegralRadial m (coordDeriv j φ) r =
      r * deriv (sphereIntegralRadialCoord m j φ) r +
        ((m : ℝ) - 1) * sphereIntegralRadialCoord m j φ r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h := mul_sphereIntegralRadial_coordDeriv hm hφ j (neg_pos.mpr hr)
    have hd : deriv (sphereIntegralRadialCoord m j φ) (-r) =
        deriv (sphereIntegralRadialCoord m j φ) r := by
      have e := deriv_comp_neg (f := sphereIntegralRadialCoord m j φ) (x := r)
      rw [show (fun x => sphereIntegralRadialCoord m j φ (-x)) =
        fun x => -sphereIntegralRadialCoord m j φ x from funext (sphereIntegralRadialCoord_neg j φ),
        deriv.fun_neg] at e
      linarith
    rw [sphereIntegralRadial_neg, hd, sphereIntegralRadialCoord_neg] at h
    linarith
  · have h0 : sphereIntegralRadialCoord m j φ 0 = 0 := by
      have := sphereIntegralRadialCoord_neg j φ 0
      rw [neg_zero] at this
      linarith
    simp [h0]
  · exact mul_sphereIntegralRadial_coordDeriv hm hφ j hr

/-- **The odd derivatives of `Σ¹ⱼ[φ]` at `0`** [BDKS05, Proposition 3.3 (ii) at `p = 0`]:
`{∂_r^{2l+1} Σ¹ⱼ[φ]}_{r=0} = a_m ∂ⱼΔˡφ(0)/C(l + 1)`, for `a_m Σ¹ⱼ`. -/
theorem iteratedDeriv_two_mul_add_one_sphereIntegralRadialCoord_zero_eq_div (hm : 0 < m)
    (hφ : ContDiff ℝ ∞ φ) (j : Fin m) (l : ℕ) :
    iteratedDeriv (2 * l + 1) (sphereIntegralRadialCoord m j φ) 0 =
      (sphereMeasure m).real univ * coordDeriv j (hessianTrace^[l] φ) 0 /
        (2 ^ (2 * (l + 1)) * (l + 1).factorial / (2 * (l + 1)).factorial *
          (Real.Gamma (m / 2 + (l + 1)) / Real.Gamma (m / 2))) := by
  set f := sphereIntegralRadialCoord m j φ
  set g := sphereIntegralRadial m (coordDeriv j φ)
  have hf : ContDiff ℝ ∞ f := contDiff_sphereIntegralRadialCoord hφ j
  have hφj : ContDiff ℝ ∞ (coordDeriv j φ) := contDiff_coordDeriv hφ j
  have hg : ContDiff ℝ ∞ g := contDiff_sphereIntegralRadial hφj
  have hdf : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  -- `r g = r f′ + (m − 1) f`, differentiated `2l + 1` times at `0`
  have hid : (fun r => r * g r) =
      (fun r => r * deriv f r) + fun r => ((m : ℝ) - 1) * f r :=
    funext (mul_sphereIntegralRadial_coordDeriv_of_real hm hφ j)
  have key := congrArg (fun F => iteratedDeriv (2 * l + 1) F 0) hid
  rw [ClassicalAnalysis.iteratedDeriv_succ_id_mul_at_zero hg,
    iteratedDeriv_add (f := fun r => r * deriv f r) (g := fun r => ((m : ℝ) - 1) * f r)
      ((contDiff_id.mul hdf).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      ((contDiff_const.mul hf).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),
    ClassicalAnalysis.iteratedDeriv_succ_id_mul_at_zero hdf, iteratedDeriv_const_mul_field,
    ← iteratedDeriv_succ'] at key
  -- `(m + 2l) f^{(2l+1)}(0) = (2l + 1) g^{(2l)}(0)`, and the even coefficients of `Σ⁰[∂ⱼφ]`
  rw [iteratedDeriv_two_mul_sphereIntegralRadial_zero_eq_div hm hφj l,
    ← coordDeriv_hessianTrace_iterate hφ j l] at key
  have hm' : (0 : ℝ) < m / 2 := div_pos (by exact_mod_cast hm) two_pos
  have hΓ : Real.Gamma (m / 2 + (l + 1)) = (m / 2 + l) * Real.Gamma (m / 2 + l) := by
    rw [← add_assoc, Real.Gamma_add_one (by positivity)]
  have hg0 : Real.Gamma (m / 2) ≠ 0 := (Real.Gamma_pos_of_pos hm').ne'
  have hgl : Real.Gamma (m / 2 + l) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hfac : ((2 * (l + 1)).factorial : ℝ) = (2 * l + 2) * (2 * l + 1) * (2 * l).factorial := by
    rw [show 2 * (l + 1) = (2 * l + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  rw [hΓ, hfac, Nat.factorial_succ, show 2 * (l + 1) = 2 * l + 2 by ring, pow_add]
  push_cast at key ⊢
  have hfl : ((2 * l).factorial : ℝ) ≠ 0 := by positivity
  have hl : ((l.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  have hml : (m : ℝ) + 2 * l ≠ 0 := by positivity
  field_simp at key ⊢
  linear_combination -key

/-- **[BDKS05, Proposition 3.3 (ii)] at `p = 0`**, all three parts. -/
theorem sphereIntegralRadialCoord_odd_taylor (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (j : Fin m) :
    (∀ r, sphereIntegralRadialCoord m j φ (-r) = -sphereIntegralRadialCoord m j φ r) ∧
      (∀ k : ℕ, Even k → iteratedDeriv k (sphereIntegralRadialCoord m j φ) 0 = 0) ∧
      ∀ l : ℕ, iteratedDeriv (2 * l + 1) (sphereIntegralRadialCoord m j φ) 0 =
        (sphereMeasure m).real univ * coordDeriv j (hessianTrace^[l] φ) 0 /
          (2 ^ (2 * (l + 1)) * (l + 1).factorial / (2 * (l + 1)).factorial *
            (Real.Gamma (m / 2 + (l + 1)) / Real.Gamma (m / 2))) :=
  ⟨sphereIntegralRadialCoord_neg j φ,
    fun _ hk => iteratedDeriv_sphereIntegralRadialCoord_zero_of_even j φ hk,
    iteratedDeriv_two_mul_add_one_sphereIntegralRadialCoord_zero_eq_div hm hφ j⟩

end ClassicalAnalysis
