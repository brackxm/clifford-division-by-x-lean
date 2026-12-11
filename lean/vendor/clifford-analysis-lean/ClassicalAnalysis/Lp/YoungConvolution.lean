/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Young's convolution inequality

For `f, g ≥ 0` on a commutative group with an invariant measure, `1 ≤ p, q ≤ r` and
`1/p + 1/q = 1 + 1/r`, `∫ (∫ f(y) g(x − y) dy)^r dx ≤ ‖f‖_p^r ‖g‖_q^r`
(`lintegral_convolution_rpow_le`), in `lintegral` form.

## The argument

`f(y) g(x − y) = (f(y)ᵖ g(x − y)^q)^{1/r} (g(x − y)^q)^{1/q − 1/r} (f(y)ᵖ)^{1/p − 1/r}`, so Hölder's
inequality for three factors (`ENNReal.lintegral_prod_norm_pow_le`) and the invariance of `∫ g(x − y)`
bound the inner integral by `(∫ fᵖ g(x − ·)^q)^{1/r} ‖g‖_q^{q(1/q − 1/r)} ‖f‖_p^{p(1/p − 1/r)}`; raising
to `r` and integrating in `x` with Tonelli gives the claim.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace ClassicalAnalysis

variable {G : Type*} [MeasurableSpace G] [AddCommGroup G] [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsAddRightInvariant] [μ.IsNegInvariant]

/-- **Young's convolution inequality**, `1/p + 1/q = 1 + 1/r`, `1 ≤ p, q ≤ r`:
`∫ (∫ f(y) g(x − y) dy)^r dx ≤ (‖f‖_p ‖g‖_q)^r` for `f, g ≥ 0`. -/
theorem lintegral_convolution_rpow_le {f g : G → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hg : AEMeasurable g μ) {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpr : p ≤ r) (hqr : q ≤ r)
    (hpqr : 1 / p + 1 / q = 1 + 1 / r) :
    ∫⁻ x, (∫⁻ y, f y * g (x - y) ∂μ) ^ r ∂μ ≤
      (∫⁻ y, f y ^ p ∂μ) ^ (r / p) * (∫⁻ y, g y ^ q ∂μ) ^ (r / q) := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hr0 : 0 < r := by linarith
  set A := ∫⁻ y, f y ^ p ∂μ
  set B := ∫⁻ y, g y ^ q ∂μ
  -- the exponents
  set a := 1 / r
  set b := 1 / q - 1 / r
  set c := 1 / p - 1 / r
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by
    simp only [b]; rw [sub_nonneg]; exact one_div_le_one_div_of_le hq0 hqr
  have hc : 0 ≤ c := by
    simp only [c]; rw [sub_nonneg]; exact one_div_le_one_div_of_le hp0 hpr
  have habc : a + b + c = 1 := by simp only [a, b, c]; linarith
  -- pointwise: three-factor Hölder
  have hpt : ∀ x, ∫⁻ y, f y * g (x - y) ∂μ ≤
      (∫⁻ y, f y ^ p * g (x - y) ^ q ∂μ) ^ a * B ^ b * A ^ c := by
    intro x
    have hgx : AEMeasurable (fun y => g (x - y)) μ :=
      hg.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left μ x)
    set F : Fin 3 → G → ℝ≥0∞ := ![fun y => f y ^ p * g (x - y) ^ q, fun y => g (x - y) ^ q,
      fun y => f y ^ p]
    set e : Fin 3 → ℝ := ![a, b, c]
    have hF : ∀ i ∈ (Finset.univ : Finset (Fin 3)), AEMeasurable (F i) μ := by
      intro i _
      fin_cases i
      · exact (hf.pow_const p).mul (hgx.pow_const q)
      · exact hgx.pow_const q
      · exact hf.pow_const p
    have he : ∑ i ∈ (Finset.univ : Finset (Fin 3)), e i = 1 := by
      simp [e, Fin.sum_univ_three, habc]
    have he0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ e i := by
      intro i _; fin_cases i <;> simp [e, ha, hb, hc]
    have h := ENNReal.lintegral_prod_norm_pow_le Finset.univ hF he he0
    simp only [Fin.prod_univ_three, F, e, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
    rw [lintegral_sub_left_eq_self (fun z => g z ^ q) x] at h
    refine le_trans (le_of_eq (lintegral_congr fun y => ?_)) h
    -- `f g = (fᵖ gᵠ)^{1/r} (gᵠ)^{1/q − 1/r} (fᵖ)^{1/p − 1/r}`
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    have e1 : f y = f y ^ (p * a) * f y ^ (p * c) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
      have : p * a + p * c = 1 := by simp only [a, c]; field_simp; ring
      rw [this, ENNReal.rpow_one]
    have e2 : g (x - y) = g (x - y) ^ (q * a) * g (x - y) ^ (q * b) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
      have : q * a + q * b = 1 := by simp only [a, b]; field_simp; ring
      rw [this, ENNReal.rpow_one]
    conv_lhs => rw [e1, e2]
    ring
  -- integrate: Tonelli and translation invariance
  have hF : AEMeasurable (Function.uncurry fun x y => f y ^ p * g (x - y) ^ q) (μ.prod μ) := by
    have h1 : AEMeasurable (fun z : G × G => f z.2 ^ p) (μ.prod μ) :=
      (hf.pow_const p).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have h2 : AEMeasurable (fun z : G × G => g (z.1 - z.2) ^ q) (μ.prod μ) :=
      (hg.pow_const q).comp_quasiMeasurePreserving (quasiMeasurePreserving_sub μ μ)
    exact h1.mul h2
  set K := B ^ (b * r) * A ^ (c * r)
  have har : a * r = 1 := by simp only [a]; field_simp
  calc ∫⁻ x, (∫⁻ y, f y * g (x - y) ∂μ) ^ r ∂μ
      ≤ ∫⁻ x, ((∫⁻ y, f y ^ p * g (x - y) ^ q ∂μ) ^ a * B ^ b * A ^ c) ^ r ∂μ :=
        lintegral_mono fun x => ENNReal.rpow_le_rpow (hpt x) hr0.le
    _ = ∫⁻ x, (∫⁻ y, f y ^ p * g (x - y) ^ q ∂μ) * K ∂μ := by
        refine lintegral_congr fun x => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ENNReal.mul_rpow_of_nonneg _ _ hr0.le,
          ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, har, ENNReal.rpow_one,
          mul_assoc]
    _ = (∫⁻ x, ∫⁻ y, f y ^ p * g (x - y) ^ q ∂μ ∂μ) * K :=
        lintegral_mul_const'' _ hF.lintegral_prod_right'
    _ = (∫⁻ y, ∫⁻ x, f y ^ p * g (x - y) ^ q ∂μ ∂μ) * K := by rw [lintegral_lintegral_swap hF]
    _ = (∫⁻ y, f y ^ p * B ∂μ) * K := by
        congr 1
        refine lintegral_congr fun y => ?_
        have hm : AEMeasurable (fun x => g (x - y) ^ q) μ :=
          (hg.pow_const q).comp_quasiMeasurePreserving
            (measurePreserving_sub_right μ y).quasiMeasurePreserving
        rw [lintegral_const_mul'' _ hm, lintegral_sub_right_eq_self (fun z => g z ^ q) y]
    _ = A * B * K := by rw [lintegral_mul_const'' _ (hf.pow_const p)]
    _ = A ^ (r / p) * B ^ (r / q) := by
        have hcr : c * r + 1 = r / p := by simp only [c]; field_simp; ring
        have hbr : b * r + 1 = r / q := by simp only [b]; field_simp; ring
        rw [← hcr, ← hbr, ENNReal.rpow_add_of_nonneg _ _ (by positivity) zero_le_one,
          ENNReal.rpow_add_of_nonneg _ _ (by positivity) zero_le_one, ENNReal.rpow_one,
          ENNReal.rpow_one]
        simp only [K]
        ring

end ClassicalAnalysis
