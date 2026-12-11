/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.Plancherel
public import ClassicalAnalysis.Calculus.ElementaryAnalysis

/-!
# The unitary Fourier transform `(2π)^{−d/2} ∫ e^{−i⟨x, y⟩} f(x) dx`

mathlib's Fourier transform is `𝓕 f(ξ) = ∫ e^{−2πi⟨x, ξ⟩} f(x) dx`.  The transform with the kernel
`e^{−i⟨x, y⟩}` and the factor `(2π)^{−d/2}`, `d = dim V`, is its conjugate by the dilation
`S f(x) = f(√(2π) x)`: `F = S⁻¹ 𝓕 S`.  On a finite-dimensional real inner product space `V`, for
functions with values in a complete complex normed space `E`:

* `schwartzDilation` — `f ↦ f(c ·)`, `c ≠ 0`, a linear equivalence of `𝓢(V, E)`;
* `unitaryFourier`, `unitaryFourier_apply` — **`F` on `𝓢(V, E)`**, with
  `F f(y) = (2π)^{−d/2} ∫ e^{−i⟨x, y⟩} f(x) dx`;
* `unitaryFourier_lineDerivOp`, `unitaryFourier_smulLeftCLM_inner` — `F[∂_v f] = i⟨y, v⟩ F[f]` and
  `F[⟨x, v⟩ f] = i ∂_v F[f]`;
* `unitaryFourier_postcompCLM` — `F` commutes with a continuous complex-linear map of the values;
* `unitaryFourier_unitaryFourier_apply` — `F² f(x) = f(−x)`;
* `unitaryFourier_dilation_apply` — `F[f(a ·)](y) = a^{−d} F[f](y/a)`, `a > 0`;
* `unitaryFourier_comp_linearIsometryEquiv` — `F` commutes with the linear isometries of `V`;
  `isRadial_unitaryFourier` — hence `F` of a radial function (`IsRadial`) is radial;
* `integral_norm_sq_unitaryFourier`, `unitaryFourierL2`, `unitaryFourierL2_toLp` — Plancherel's
  theorem and **`F` on `L²(V; E)`**, the unitary extension, for `E` a complex Hilbert space;
  `unitaryDilationL2_unitaryFourierL2`, `unitaryFourierL2_eq_fourier` — it is mathlib's
  `Lp.fourierTransformₗᵢ` conjugated by the unitary dilation by `√(2π)`;
* `dilationL2`, `dilationL2_toLp`, `unitaryFourierL2_dilationL2` — `f ↦ f(a ·)` on `L²` and
  `F[f(a ·)] = a^{−d} F[f](· /a)` there;
* `unitaryFourierDist` — `F` on tempered distributions, `⟨F T, φ⟩ = ⟨T, F φ⟩`, with
  `F δ = (2π)^{−d/2}` and `F 1 = (2π)^{d/2} δ` (`unitaryFourierDist_delta`, `unitaryFourierDist_one`).

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory FourierTransform SchwartzMap Module Real
open scoped ComplexInnerProductSpace RealInnerProductSpace ContDiff
open LineDeriv

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-! ## Dilations of Schwartz functions -/

variable (V) in
/-- The dilation `x ↦ c x`, `c ≠ 0`, as a continuous linear equivalence. -/
def dilationCLE (c : ℝ) (hc : c ≠ 0) : V ≃L[ℝ] V :=
  (LinearEquiv.smulOfNeZero ℝ V c hc).toContinuousLinearEquiv

@[simp]
theorem dilationCLE_apply (c : ℝ) (hc : c ≠ 0) (x : V) : dilationCLE V c hc x = c • x := rfl

variable (V E) in
/-- **The dilation** `f ↦ f(c ·)`, `c ≠ 0`, of `𝓢(V, E)`, a linear equivalence with inverse
`f ↦ f(c⁻¹ ·)`. -/
def schwartzDilation (c : ℝ) (hc : c ≠ 0) : 𝓢(V, E) ≃ₗ[ℂ] 𝓢(V, E) where
  toFun f := compCLMOfContinuousLinearEquiv ℂ (dilationCLE V c hc) f
  invFun f := compCLMOfContinuousLinearEquiv ℂ (dilationCLE V c⁻¹ (inv_ne_zero hc)) f
  map_add' f g := map_add _ f g
  map_smul' a f := map_smul _ a f
  left_inv f := by ext x; simp [smul_smul, inv_mul_cancel₀ hc]
  right_inv f := by ext x; simp [smul_smul, mul_inv_cancel₀ hc]

@[simp]
theorem schwartzDilation_apply (c : ℝ) (hc : c ≠ 0) (f : 𝓢(V, E)) (x : V) :
    schwartzDilation V E c hc f x = f (c • x) := rfl

@[simp]
theorem schwartzDilation_symm_apply (c : ℝ) (hc : c ≠ 0) (f : 𝓢(V, E)) (x : V) :
    (schwartzDilation V E c hc).symm f x = f (c⁻¹ • x) := rfl

theorem schwartzDilation_lineDerivOp (c : ℝ) (hc : c ≠ 0) (f : 𝓢(V, E)) (v : V) :
    schwartzDilation V E c hc (∂_{v} f) = ((c⁻¹ : ℝ) : ℂ) • ∂_{v} (schwartzDilation V E c hc f) := by
  have h : ∂_{v} (schwartzDilation V E c hc f) = schwartzDilation V E c hc (∂_{c • v} f) :=
    lineDerivOp_compCLMOfContinuousLinearEquiv (𝕜 := ℂ) v (dilationCLE V c hc) f
  rw [h, lineDerivOp_left_smul]
  ext x
  simp only [smul_apply, schwartzDilation_apply, ← Complex.coe_smul, smul_smul]
  push_cast
  rw [inv_mul_cancel₀ (by exact_mod_cast hc), one_smul]

/-! ## Directional derivatives and coordinates on Schwartz functions -/

section Weyl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

omit [FiniteDimensional ℝ V] in
/-- The Leibniz rule `∂_v(⟨x, u⟩φ) = ⟨x, u⟩∂_vφ + ⟨u, v⟩φ` on Schwartz functions. -/
theorem lineDerivOp_smulLeftCLM_inner (u v : V) (φ : 𝓢(V, F)) :
    ∂_{v} (smulLeftCLM F (fun x : V => ((⟪x, u⟫ : ℝ) : ℂ)) φ) =
      smulLeftCLM F (fun x : V => ((⟪x, u⟫ : ℝ) : ℂ)) (∂_{v} φ) + (⟪u, v⟫ : ℂ) • φ := by
  have hu : (fun y : V => ((⟪y, u⟫ : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  ext x
  have hfun : ⇑(smulLeftCLM F (fun x : V => ((⟪x, u⟫ : ℝ) : ℂ)) φ) =
      fun x => ((⟪x, u⟫ : ℝ) : ℂ) • φ x := funext (smulLeftCLM_apply_apply hu φ)
  have hg : HasFDerivAt (fun x : V => ((⟪x, u⟫ : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (innerSL ℝ u)) x := by
    have := (Complex.ofRealCLM.comp (innerSL ℝ u)).hasFDerivAt (x := x)
    convert this using 1
    funext y
    simp [real_inner_comm]
  have hd : HasFDerivAt (fun y : V => ((⟪y, u⟫ : ℝ) : ℂ) • φ y) _ x :=
    hg.smul φ.differentiableAt.hasFDerivAt
  rw [lineDerivOp_apply_eq_fderiv, hfun, hd.fderiv]
  simp only [add_apply, smul_apply, smulLeftCLM_apply_apply hu,
    lineDerivOp_apply_eq_fderiv]
  simp [real_inner_comm, add_comm]

omit [FiniteDimensional ℝ V] in
/-- Multiplications by `⟨x, u⟩` and `⟨x, v⟩` commute. -/
theorem smulLeftCLM_inner_comm (u v : V) (φ : 𝓢(V, F)) :
    smulLeftCLM F (fun x : V => ((⟪x, u⟫ : ℝ) : ℂ))
        (smulLeftCLM F (fun x : V => ((⟪x, v⟫ : ℝ) : ℂ)) φ) =
      smulLeftCLM F (fun x : V => ((⟪x, v⟫ : ℝ) : ℂ))
        (smulLeftCLM F (fun x : V => ((⟪x, u⟫ : ℝ) : ℂ)) φ) := by
  rw [smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop),
    smulLeftCLM_smulLeftCLM_apply (by fun_prop) (by fun_prop), mul_comm]

omit [FiniteDimensional ℝ V] in
/-- **Directional derivatives of Schwartz functions commute**. -/
theorem lineDerivOp_lineDerivOp_comm_schwartz (u v : V) (φ : 𝓢(V, F)) :
    ∂_{u} (∂_{v} φ) = ∂_{v} (∂_{u} φ) := by
  ext x
  have h : ∀ (w : V) (ψ : 𝓢(V, F)), ⇑(∂_{w} ψ : 𝓢(V, F)) = fun y => lineDeriv ℝ ψ y w :=
    fun w ψ => funext fun y => lineDerivOp_apply w ψ y
  rw [lineDerivOp_apply, h, lineDerivOp_apply, h]
  exact lineDeriv_lineDeriv_comm (φ.smooth ⊤) v u x

omit [FiniteDimensional ℝ V] in
/-- A directional derivative commutes with a continuous linear map of the values. -/
theorem lineDerivOp_postcompCLM {𝕜 G G' : Type*} [RCLike 𝕜] [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedSpace 𝕜 G] [NormedAddCommGroup G'] [NormedSpace ℝ G']
    [NormedSpace 𝕜 G'] [IsScalarTower ℝ 𝕜 G] [IsScalarTower ℝ 𝕜 G']
    (L : G →L[𝕜] G') (v : V) (φ : 𝓢(V, G)) :
    ∂_{v} (postcompCLM L φ) = postcompCLM L (∂_{v} φ) := by
  ext x
  rw [lineDerivOp_apply_eq_fderiv, postcompCLM_apply, lineDerivOp_apply_eq_fderiv]
  have h : ⇑(postcompCLM L φ) = L ∘ φ := funext fun y => postcompCLM_apply L φ y
  have hL := (L.restrictScalars ℝ).hasFDerivAt.comp x (φ.hasFDerivAt x)
  rw [h, show ⇑L ∘ ⇑φ = ⇑(L.restrictScalars ℝ) ∘ ⇑φ from rfl, hL.fderiv]
  rfl

section Inner

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The complex inner product of `H` as a real-bilinear continuous map. -/
def innerRealCLM : H →L[ℝ] H →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun u v => inner ℂ u v) (fun u u' v => inner_add_left u u' v)
      (fun r u v => by rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_left]; simp)
      (fun u v v' => inner_add_right u v v')
      (fun r u v => by rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]; simp))
    1 fun u v => by simpa using norm_inner_le_norm (𝕜 := ℂ) u v

variable {H}

/-- **Integration by parts**: `∫ ⟪f, ∂_v g⟫ = −∫ ⟪∂_v f, g⟫` for Schwartz functions with values in a
complex inner product space. -/
theorem integral_inner_lineDerivOp_right [MeasurableSpace V] [BorelSpace V]
    (f g : 𝓢(V, H)) (v : V) :
    ∫ x, inner ℂ (f x) (∂_{v} g x) = -∫ x, inner ℂ (∂_{v} f x) (g x) :=
  integral_bilinear_lineDerivOp_right_eq_neg_left f g (innerRealCLM H) v

end Inner

/-- `∫ ∂_v ψ = 0` for a Schwartz function `ψ`: `𝓕[∂_v ψ](0) = 2πi ⟨0, v⟩ 𝓕[ψ](0)`. -/
theorem integral_lineDerivOp_eq_zero [MeasurableSpace V] [BorelSpace V] (ψ : 𝓢(V, ℂ)) (v : V) :
    ∫ x, ∂_{v} ψ x = 0 := by
  have hv : (inner ℝ · v : V → ℝ).HasTemperateGrowth := by fun_prop
  have h := congrArg (fun g : 𝓢(V, ℂ) => g 0) (fourier_lineDerivOp_eq ψ v)
  simp only [smul_apply, smulLeftCLM_apply_apply hv, inner_zero_left, zero_smul, smul_zero] at h
  rw [SchwartzMap.fourier_coe, Real.fourier_eq] at h
  simpa using h

end Weyl

theorem sqrt_two_pi_pos : 0 < √(2 * π) := Real.sqrt_pos.2 (by positivity)

theorem sqrt_two_pi_ne_zero : √(2 * π) ≠ 0 := sqrt_two_pi_pos.ne'

theorem sqrt_two_pi_sq : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)

/-! ## The unitary Fourier transform on Schwartz functions -/

variable [CompleteSpace E] [MeasurableSpace V] [BorelSpace V]

variable (V E) in
/-- **The unitary Fourier transform** `F = S⁻¹ 𝓕 S` on `𝓢(V, E)`, `S f = f(√(2π) ·)`:
`F f(y) = (2π)^{−d/2} ∫ e^{−i⟨x, y⟩} f(x) dx` (`unitaryFourier_apply`). -/
def unitaryFourier : 𝓢(V, E) ≃ₗ[ℂ] 𝓢(V, E) :=
  (schwartzDilation V E (√(2 * π)) sqrt_two_pi_ne_zero).trans
    ((fourierEquiv ℂ 𝓢(V, E)).trans (schwartzDilation V E (√(2 * π)) sqrt_two_pi_ne_zero).symm)

theorem unitaryFourier_apply_eq (f : 𝓢(V, E)) (y : V) :
    unitaryFourier V E f y =
      𝓕 (schwartzDilation V E (√(2 * π)) sqrt_two_pi_ne_zero f) ((√(2 * π))⁻¹ • y) := rfl

/-- **The integral form** `F f(y) = (2π)^{−d/2} ∫ e^{−i⟨x, y⟩} f(x) dx`. -/
theorem unitaryFourier_apply (f : 𝓢(V, E)) (y : V) :
    unitaryFourier V E f y =
      ((2 * π) ^ (-(finrank ℝ V : ℝ) / 2) : ℝ) •
        ∫ x, Complex.exp (-(Complex.I * ⟪x, y⟫)) • f x := by
  set c := √(2 * π)
  have hc : 0 < c := sqrt_two_pi_pos
  rw [unitaryFourier_apply_eq, SchwartzMap.fourier_coe, Real.fourier_eq']
  have h := Measure.integral_comp_smul volume
    (fun x : V => Complex.exp (↑(-2 * π * ⟪c⁻¹ • x, c⁻¹ • y⟫) * Complex.I) • f x) c
  simp only [inv_smul_smul₀ hc.ne'] at h
  simp only [schwartzDilation_apply]
  rw [h]
  have hpow : |(c ^ finrank ℝ V)⁻¹| = (2 * π) ^ (-(finrank ℝ V : ℝ) / 2) := by
    rw [abs_of_pos (by positivity), show c = (2 * π) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
      ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity), ← Real.rpow_neg (by positivity)]
    ring_nf
  rw [hpow]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  congr 2
  rw [real_inner_smul_left, real_inner_smul_right]
  have hcc : c⁻¹ * (c⁻¹ * ⟪x, y⟫) * (-2 * π) = -⟪x, y⟫ := by
    have : c ^ 2 = 2 * π := sqrt_two_pi_sq
    field_simp
    linear_combination ⟪x, y⟫ * this
  push_cast
  rw [show (-2 * (π : ℂ) * ((c : ℂ)⁻¹ * ((c : ℂ)⁻¹ * ⟪x, y⟫))) = ((-⟪x, y⟫ : ℝ) : ℂ) by
    rw [← hcc]; push_cast; ring]
  push_cast; ring

theorem sqrt_two_pi_sq_complex : ((√(2 * π) : ℝ) : ℂ) ^ 2 = 2 * π := by
  rw [← Complex.ofReal_pow, sqrt_two_pi_sq]; push_cast; ring

theorem sqrt_two_sq_complex : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; push_cast; rfl

/-- **`F[∂_v f] = i⟨y, v⟩ F[f]`**. -/
theorem unitaryFourier_lineDerivOp (f : 𝓢(V, E)) (v : V) :
    unitaryFourier V E (∂_{v} f) =
      Complex.I • smulLeftCLM E (fun y : V => ((⟪y, v⟫ : ℝ) : ℂ)) (unitaryFourier V E f) := by
  have hv : (fun y : V => ((⟪y, v⟫ : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hv' : (inner ℝ · v : V → ℝ).HasTemperateGrowth := by fun_prop
  ext y
  rw [unitaryFourier_apply_eq, schwartzDilation_lineDerivOp, FourierTransform.fourier_smul,
    fourier_lineDerivOp_eq, smul_apply, smul_apply, smulLeftCLM_apply_apply hv', smul_apply,
    smulLeftCLM_apply_apply hv, unitaryFourier_apply_eq]
  rw [real_inner_smul_left]
  simp only [← Complex.coe_smul, smul_smul]
  congr 1
  have hc : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sqrt_two_pi_ne_zero
  push_cast
  calc ((√(2 * π) : ℝ) : ℂ)⁻¹ * (2 * π * Complex.I * (((√(2 * π) : ℝ) : ℂ)⁻¹ * ⟪y, v⟫))
      = (2 * π) * (((√(2 * π) : ℝ) : ℂ) ^ 2)⁻¹ * (Complex.I * ⟪y, v⟫) := by ring
    _ = Complex.I * ⟪y, v⟫ := by
        rw [sqrt_two_pi_sq_complex, mul_inv_cancel₀ (by exact_mod_cast (by positivity : (2 * π) ≠ 0)),
          one_mul]

omit [CompleteSpace E] [MeasurableSpace V] [BorelSpace V] in
theorem schwartzDilation_smulLeftCLM_inner (c : ℝ) (hc : c ≠ 0) (f : 𝓢(V, E)) (v : V) :
    schwartzDilation V E c hc (smulLeftCLM E (fun x : V => ((⟪x, v⟫ : ℝ) : ℂ)) f) =
      (c : ℂ) • smulLeftCLM E (fun x : V => ((⟪x, v⟫ : ℝ) : ℂ)) (schwartzDilation V E c hc f) := by
  have hv : (fun y : V => ((⟪y, v⟫ : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  ext x
  simp only [schwartzDilation_apply, smul_apply, smulLeftCLM_apply_apply hv, real_inner_smul_left,
    smul_smul]
  push_cast; ring_nf

/-- **`F[⟨x, v⟩ f] = i ∂_v F[f]`**. -/
theorem unitaryFourier_smulLeftCLM_inner (f : 𝓢(V, E)) (v : V) :
    unitaryFourier V E (smulLeftCLM E (fun x : V => ((⟪x, v⟫ : ℝ) : ℂ)) f) =
      Complex.I • ∂_{v} (unitaryFourier V E f) := by
  have hv : (fun y : V => ((⟪y, v⟫ : ℝ) : ℂ)).HasTemperateGrowth := by fun_prop
  have hv' : (inner ℝ · v : V → ℝ).HasTemperateGrowth := by fun_prop
  have hc0 : (√(2 * π))⁻¹ ≠ 0 := inv_ne_zero sqrt_two_pi_ne_zero
  have hU : unitaryFourier V E f = schwartzDilation V E (√(2 * π))⁻¹ hc0
      (𝓕 (schwartzDilation V E (√(2 * π)) sqrt_two_pi_ne_zero f)) := rfl
  have hD := schwartzDilation_lineDerivOp (√(2 * π))⁻¹ hc0
    (𝓕 (schwartzDilation V E (√(2 * π)) sqrt_two_pi_ne_zero f)) v
  rw [← hU, inv_inv] at hD
  have hD' : ∂_{v} (unitaryFourier V E f) = ((√(2 * π))⁻¹ : ℝ) •
      schwartzDilation V E (√(2 * π))⁻¹ hc0
        (∂_{v} (𝓕 (schwartzDilation V E (√(2 * π)) sqrt_two_pi_ne_zero f))) := by
    rw [hD, ← Complex.coe_smul, smul_smul]
    push_cast
    rw [inv_mul_cancel₀ (by exact_mod_cast sqrt_two_pi_ne_zero), one_smul]
  ext y
  rw [unitaryFourier_apply_eq, schwartzDilation_smulLeftCLM_inner, FourierTransform.fourier_smul,
    smul_apply, hD', smul_apply, smul_apply, schwartzDilation_apply, lineDerivOp_fourier_eq,
    FourierTransform.fourier_smul, smul_apply, ← smulLeftCLM_ofReal ℂ hv']
  simp only [← Complex.coe_smul, smul_smul]
  congr 1
  have hc : ((√(2 * π) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast sqrt_two_pi_ne_zero
  push_cast
  field_simp
  linear_combination sqrt_two_pi_sq_complex + (2 * π : ℂ) * Complex.I_sq

/-! ## Linearity in the values, `F²`, dilations and isometries -/

theorem norm_cexp_neg_I_mul (t : ℝ) : ‖Complex.exp (-(Complex.I * t))‖ = 1 := by
  rw [show -(Complex.I * t) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- `exp(−iπ/2 n) = (−i)ⁿ`. -/
theorem cexp_neg_I_pi_div_two_mul_nat (n : ℕ) :
    Complex.exp (-(Complex.I * ((π / 2 * n : ℝ) : ℂ))) = (-Complex.I) ^ n := by
  rw [show -(Complex.I * ((π / 2 * n : ℝ) : ℂ)) = n * (-((π : ℂ) / 2 * Complex.I)) by
      push_cast; ring, Complex.exp_nat_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
    Complex.inv_I]

omit [CompleteSpace E] in
theorem integrable_cexp_smul (f : 𝓢(V, E)) (y : V) :
    Integrable (fun x => Complex.exp (-(Complex.I * ⟪x, y⟫)) • f x) := by
  refine f.integrable.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (Continuous.smul (by fun_prop) f.continuous).aestronglyMeasurable
  · rw [norm_smul, norm_cexp_neg_I_mul, one_mul]

/-- **`F` is linear in the values**: `F[L ∘ f] = L ∘ F[f]` for `L : E →L[ℂ] E'`. -/
theorem unitaryFourier_postcompCLM {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℂ E']
    [CompleteSpace E'] (L : E →L[ℂ] E') (f : 𝓢(V, E)) :
    unitaryFourier V E' (postcompCLM L f) = postcompCLM L (unitaryFourier V E f) := by
  ext y
  rw [unitaryFourier_apply, postcompCLM_apply, unitaryFourier_apply, L.map_smul_of_tower,
    ← L.integral_comp_comm (integrable_cexp_smul f y)]
  simp only [postcompCLM_apply, map_smul]

/-- **`F² f(x) = f(−x)`**. -/
theorem unitaryFourier_unitaryFourier_apply (f : 𝓢(V, E)) (x : V) :
    unitaryFourier V E (unitaryFourier V E f) x = f (-x) := by
  set c := √(2 * π)
  have hc : c ≠ 0 := sqrt_two_pi_ne_zero
  set g := schwartzDilation V E c hc f
  have hSS : schwartzDilation V E c hc (unitaryFourier V E f) = 𝓕 g :=
    LinearEquiv.apply_symm_apply _ _
  rw [unitaryFourier_apply_eq, hSS]
  have h0 : 𝓕⁻ (𝓕 g) = g := FourierTransform.fourierInv_fourier_eq g
  have h := congrArg (fun χ : 𝓢(V, E) => χ (-(c⁻¹ • x))) h0
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, neg_neg,
    ← SchwartzMap.fourier_coe] at h
  rw [h, schwartzDilation_apply, smul_neg, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- **The change of scale** `F[f(a ·)](y) = a^{−d} F[f](y/a)`, `a > 0`. -/
theorem unitaryFourier_dilation_apply {a : ℝ} (ha : 0 < a) (f : 𝓢(V, E)) (y : V) :
    unitaryFourier V E (schwartzDilation V E a ha.ne' f) y =
      ((a ^ finrank ℝ V)⁻¹ : ℝ) • unitaryFourier V E f (a⁻¹ • y) := by
  rw [unitaryFourier_apply, unitaryFourier_apply, smul_comm]
  congr 1
  have h := Measure.integral_comp_smul volume
    (fun x : V => Complex.exp (-(Complex.I * ⟪a⁻¹ • x, y⟫)) • f x) a
  simp only [inv_smul_smul₀ ha.ne'] at h
  simp only [schwartzDilation_apply]
  rw [abs_of_pos (by positivity)] at h
  rw [h]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [real_inner_smul_left, real_inner_smul_right]

/-- **`F` commutes with the linear isometries of `V`**: `F[f ∘ A] = F[f] ∘ A`. -/
theorem unitaryFourier_comp_linearIsometryEquiv (A : V ≃ₗᵢ[ℝ] V) (f : 𝓢(V, E)) :
    unitaryFourier V E (compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv f) =
      compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv (unitaryFourier V E f) := by
  ext y
  simp only [unitaryFourier_apply, compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  congr 1
  conv_rhs => rw [← (A.measurePreserving).integral_comp A.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [LinearIsometryEquiv.inner_map_map]

/-- `f` is **radial**: `f(x)` depends only on `|x|`. -/
def IsRadial {W F : Type*} [Norm W] (f : W → F) : Prop :=
  ∀ x y, ‖x‖ = ‖y‖ → f x = f y

/-- **The Fourier transform of a radial function remains radial.** -/
theorem isRadial_unitaryFourier {f : 𝓢(V, E)} (hf : IsRadial f) :
    IsRadial (unitaryFourier V E f) := by
  intro y y' hyy'
  obtain ⟨A, hA⟩ : ∃ A : V ≃ₗᵢ[ℝ] V, A y = y' := ⟨_, Submodule.reflection_sub hyy'⟩
  have hfA : compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv f = f :=
    SchwartzMap.ext fun z => hf _ _ (A.norm_map z)
  have h := congrArg (fun g : 𝓢(V, E) => g y) (unitaryFourier_comp_linearIsometryEquiv A f)
  rw [hfA] at h
  simp only [compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, hA] at h
  exact h

/-- `ψ(0) = ∫ 𝓕ψ`, Fourier inversion at the origin. -/
theorem schwartz_apply_zero_eq_integral_fourier (ψ : 𝓢(V, ℂ)) : ψ 0 = ∫ ξ, 𝓕 ψ ξ := by
  have h : 𝓕⁻ (𝓕 ψ) = ψ := FourierTransform.fourierInv_fourier_eq ψ
  have h0 := congrArg (fun χ : 𝓢(V, ℂ) => χ 0) h
  beta_reduce at h0
  rw [← h0, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  simp [SchwartzMap.fourier_coe]

/-- `∫ F ψ = (2π)^{d/2} ψ(0)`. -/
theorem integral_unitaryFourier (ψ : 𝓢(V, ℂ)) :
    ∫ y, unitaryFourier V ℂ ψ y = ((2 * π) ^ ((finrank ℝ V : ℝ) / 2) : ℝ) * ψ 0 := by
  set c := √(2 * π)
  have hc : c ≠ 0 := sqrt_two_pi_ne_zero
  have h := Measure.integral_comp_smul volume
    (fun y : V => 𝓕 (schwartzDilation V ℂ c hc ψ) y) c⁻¹
  simp only [unitaryFourier_apply_eq]
  rw [h, ← schwartz_apply_zero_eq_integral_fourier, schwartzDilation_apply, smul_zero,
    inv_pow, inv_inv, abs_of_pos (by positivity), Complex.real_smul]
  congr 1
  rw [show c = (2 * π) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)]
  ring_nf

/-! ## `F` on `L²` -/

section L2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem norm_toLp_two_sq (f : 𝓢(V, H)) : ‖f.toLp 2‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [L2_norm_sq_eq_integral (𝕜 := ℂ)]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp 2 volume] with x hx
  rw [hx]

omit [CompleteSpace H] in
theorem integral_norm_sq_schwartzDilation (c : ℝ) (hc : c ≠ 0) (f : 𝓢(V, H)) :
    ∫ x, ‖schwartzDilation V H c hc f x‖ ^ 2 = |(c ^ finrank ℝ V)⁻¹| * ∫ x, ‖f x‖ ^ 2 :=
  Measure.integral_comp_smul volume (fun x => ‖f x‖ ^ 2) c

/-- **Plancherel's theorem** for `F`: `∫ |F f|² = ∫ |f|²`. -/
theorem integral_norm_sq_unitaryFourier (f : 𝓢(V, H)) :
    ∫ y, ‖unitaryFourier V H f y‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  set c := √(2 * π)
  have hc : 0 < c := sqrt_two_pi_pos
  set g := schwartzDilation V H c hc.ne' f
  have h := Measure.integral_comp_smul volume (fun y : V => ‖𝓕 g y‖ ^ 2) c⁻¹
  simp only [unitaryFourier_apply_eq]
  rw [h, SchwartzMap.fourier_coe, ← SchwartzMap.fourier_coe, integral_norm_sq_fourier,
    integral_norm_sq_schwartzDilation, smul_eq_mul, ← mul_assoc, inv_pow, inv_inv,
    abs_of_pos (by positivity), abs_of_pos (by positivity),
    mul_inv_cancel₀ (by positivity), one_mul]

theorem norm_toLp_unitaryFourier (f : 𝓢(V, H)) :
    ‖(unitaryFourier V H f).toLp 2‖ = ‖f.toLp 2‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toLp_two_sq, norm_toLp_two_sq,
    integral_norm_sq_unitaryFourier]

variable (V H) in
/-- **The unitary Fourier transform on `L²(V; H)`**: the extension of `F` from `𝓢(V, H)`, a linear
isometry equivalence. -/
def unitaryFourierL2 : Lp H 2 (volume : Measure V) ≃ₗᵢ[ℂ] Lp H 2 (volume : Measure V) :=
  (unitaryFourier V H).extendOfIsometry (toLpCLM ℂ (E := V) H 2 volume)
    (toLpCLM ℂ (E := V) H 2 volume) (denseRange_toLpCLM ENNReal.ofNat_ne_top)
    (denseRange_toLpCLM ENNReal.ofNat_ne_top) norm_toLp_unitaryFourier

@[simp]
theorem unitaryFourierL2_toLp (f : 𝓢(V, H)) :
    unitaryFourierL2 V H (f.toLp 2) = (unitaryFourier V H f).toLp 2 :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem rpow_half_finrank_ne_zero {a : ℝ} (ha : 0 < a) :
    (((a ^ ((finrank ℝ V : ℝ) / 2) : ℝ)) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.rpow_pos_of_pos ha _).ne'

omit [CompleteSpace H] in
theorem norm_toLp_schwartzDilation {a : ℝ} (ha : 0 < a) (f : 𝓢(V, H)) :
    ‖(((a ^ ((finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) • schwartzDilation V H a ha.ne' f).toLp 2‖ =
      ‖f.toLp 2‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_toLp_two_sq, norm_toLp_two_sq]
  simp only [smul_apply, norm_smul, mul_pow]
  rw [integral_const_mul, integral_norm_sq_schwartzDilation, ← mul_assoc,
    abs_of_pos (by positivity)]
  convert one_mul _
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul ha.le, ← Real.rpow_natCast, ← Real.rpow_neg ha.le, ← Real.rpow_add ha]
  norm_num

variable (V H) in
/-- The unitary dilation `f ↦ a^{d/2} f(a ·)` of `L²(V; H)`, `a > 0`. -/
def unitaryDilationL2 {a : ℝ} (ha : 0 < a) :
    Lp H 2 (volume : Measure V) ≃ₗᵢ[ℂ] Lp H 2 (volume : Measure V) :=
  ((schwartzDilation V H a ha.ne').trans (LinearEquiv.smulOfNeZero ℂ 𝓢(V, H)
      (((a ^ ((finrank ℝ V : ℝ) / 2) : ℝ) : ℂ)) (rpow_half_finrank_ne_zero ha))).extendOfIsometry
    (toLpCLM ℂ (E := V) H 2 volume) (toLpCLM ℂ (E := V) H 2 volume)
    (denseRange_toLpCLM ENNReal.ofNat_ne_top) (denseRange_toLpCLM ENNReal.ofNat_ne_top)
    (fun f => norm_toLp_schwartzDilation ha f)

theorem unitaryDilationL2_toLp {a : ℝ} (ha : 0 < a) (f : 𝓢(V, H)) :
    unitaryDilationL2 V H ha (f.toLp 2) =
      ((((a ^ ((finrank ℝ V : ℝ) / 2)) : ℝ) : ℂ) • schwartzDilation V H a ha.ne' f).toLp 2 :=
  LinearEquiv.extendOfIsometry_eq _ _ _ _ _ _ f

/-- **`F` on `L²` is mathlib's Fourier transform conjugated by the unitary dilation by `√(2π)`**:
`D F u = 𝓕 (D u)`, `D u = (2π)^{d/4} u(√(2π) ·)`, `𝓕 = Lp.fourierTransformₗᵢ`. -/
theorem unitaryDilationL2_unitaryFourierL2 (u : Lp H 2 (volume : Measure V)) :
    unitaryDilationL2 V H sqrt_two_pi_pos (unitaryFourierL2 V H u) =
      𝓕 (unitaryDilationL2 V H sqrt_two_pi_pos u) := by
  refine DenseRange.induction_on (p := fun u =>
      unitaryDilationL2 V H sqrt_two_pi_pos (unitaryFourierL2 V H u) =
        Lp.fourierTransformₗᵢ V H (unitaryDilationL2 V H sqrt_two_pi_pos u))
    (denseRange_toLpCLM (F := H) (μ := (volume : Measure V)) (p := (2 : ENNReal))
      ENNReal.ofNat_ne_top) u
    (isClosed_eq ((unitaryDilationL2 V H _).continuous.comp (unitaryFourierL2 V H).continuous)
      ((Lp.fourierTransformₗᵢ V H).continuous.comp (unitaryDilationL2 V H _).continuous))
    fun f => ?_
  change unitaryDilationL2 V H _ (unitaryFourierL2 V H (f.toLp 2)) =
    𝓕 (unitaryDilationL2 V H _ (f.toLp 2))
  rw [unitaryFourierL2_toLp, unitaryDilationL2_toLp, unitaryDilationL2_toLp,
    SchwartzMap.toLp_fourier_eq, FourierTransform.fourier_smul]
  congr 2
  exact (schwartzDilation V H (√(2 * π)) sqrt_two_pi_ne_zero).apply_symm_apply _

/-- `F = D⁻¹ 𝓕 D` on `L²`, `D` the unitary dilation by `√(2π)`. -/
theorem unitaryFourierL2_eq_fourier (u : Lp H 2 (volume : Measure V)) :
    unitaryFourierL2 V H u = (unitaryDilationL2 V H sqrt_two_pi_pos).symm
      (𝓕 (unitaryDilationL2 V H sqrt_two_pi_pos u)) := by
  rw [← unitaryDilationL2_unitaryFourierL2, LinearIsometryEquiv.symm_apply_apply]

variable (V H) in
/-- **The dilation** `f ↦ f(a ·)` of `L²(V; H)`, `a > 0`. -/
def dilationL2 {a : ℝ} (ha : 0 < a) : Lp H 2 (volume : Measure V) →L[ℂ] Lp H 2 (volume : Measure V) :=
  (((a ^ ((finrank ℝ V : ℝ) / 2) : ℝ)⁻¹ : ℝ) : ℂ) •
    ((unitaryDilationL2 V H ha).toContinuousLinearEquiv : Lp H 2 (volume : Measure V) →L[ℂ] _)

theorem dilationL2_toLp {a : ℝ} (ha : 0 < a) (f : 𝓢(V, H)) :
    dilationL2 V H ha (f.toLp 2) = (schwartzDilation V H a ha.ne' f).toLp 2 := by
  have h := LinearEquiv.extendOfIsometry_eq ((schwartzDilation V H a ha.ne').trans
    (LinearEquiv.smulOfNeZero ℂ 𝓢(V, H) (((a ^ ((finrank ℝ V : ℝ) / 2) : ℝ) : ℂ))
      (rpow_half_finrank_ne_zero ha))) (toLpCLM ℂ (E := V) H 2 volume).toLinearMap
    (toLpCLM ℂ (E := V) H 2 volume).toLinearMap (denseRange_toLpCLM ENNReal.ofNat_ne_top)
    (denseRange_toLpCLM ENNReal.ofNat_ne_top) (fun f => norm_toLp_schwartzDilation ha f) f
  simp only [dilationL2, smul_apply]
  change _ • unitaryDilationL2 V H ha (toLpCLM ℂ (E := V) H 2 volume f) = _
  rw [unitaryDilationL2]
  erw [h]
  simp only [LinearEquiv.trans_apply, LinearEquiv.smulOfNeZero_apply, ContinuousLinearMap.coe_coe]
  rw [map_smul, smul_smul]
  have h1 : (((a ^ ((finrank ℝ V : ℝ) / 2))⁻¹ : ℝ) : ℂ) *
      ((a ^ ((finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) = 1 := by
    push_cast; exact inv_mul_cancel₀ (by exact_mod_cast rpow_half_finrank_ne_zero ha)
  rw [h1, one_smul]
  rfl

omit [CompleteSpace H] in
theorem toLp_two_smul (c : ℂ) (g : 𝓢(V, H)) :
    (c • g).toLp 2 (volume : Measure V) = c • g.toLp 2 (volume : Measure V) :=
  (toLpCLM ℂ (E := V) H 2 volume).map_smul c g

omit [CompleteSpace H] in
theorem toLp_two_add (f g : 𝓢(V, H)) :
    (f + g).toLp 2 (volume : Measure V) = f.toLp 2 (volume : Measure V) + g.toLp 2 (volume : Measure V) :=
  (toLpCLM ℂ (E := V) H 2 volume).map_add f g

omit [CompleteSpace H] in
theorem toLp_two_sub (f g : 𝓢(V, H)) :
    (f - g).toLp 2 (volume : Measure V) = f.toLp 2 (volume : Measure V) - g.toLp 2 (volume : Measure V) :=
  (toLpCLM ℂ (E := V) H 2 volume).map_sub f g

omit [CompleteSpace H] in
theorem toLp_two_neg (f : 𝓢(V, H)) :
    (-f).toLp 2 (volume : Measure V) = -f.toLp 2 (volume : Measure V) :=
  (toLpCLM ℂ (E := V) H 2 volume).map_neg f

omit [CompleteSpace H] in
theorem toLp_two_sum {ι : Type*} (s : Finset ι) (f : ι → 𝓢(V, H)) :
    (∑ i ∈ s, f i).toLp 2 (volume : Measure V) = ∑ i ∈ s, (f i).toLp 2 (volume : Measure V) :=
  map_sum (toLpCLM ℂ (E := V) H 2 volume) f s

/-- **The change of scale on `L²`**: `F[f(a ·)] = a^{−d} F[f](· /a)`, `a > 0`. -/
theorem unitaryFourierL2_dilationL2 {a : ℝ} (ha : 0 < a) (u : Lp H 2 (volume : Measure V)) :
    unitaryFourierL2 V H (dilationL2 V H ha u) =
      (((a ^ finrank ℝ V)⁻¹ : ℝ) : ℂ) • dilationL2 V H (inv_pos.2 ha) (unitaryFourierL2 V H u) := by
  refine DenseRange.induction_on (p := fun u => unitaryFourierL2 V H (dilationL2 V H ha u) =
      (((a ^ finrank ℝ V)⁻¹ : ℝ) : ℂ) • dilationL2 V H (inv_pos.2 ha) (unitaryFourierL2 V H u))
    (denseRange_toLpCLM (F := H) (μ := (volume : Measure V)) (p := (2 : ENNReal))
      ENNReal.ofNat_ne_top) u
    (isClosed_eq (by fun_prop) (by fun_prop)) fun f => ?_
  change unitaryFourierL2 V H (dilationL2 V H ha (f.toLp 2)) =
    _ • dilationL2 V H (inv_pos.2 ha) (unitaryFourierL2 V H (f.toLp 2))
  rw [dilationL2_toLp, unitaryFourierL2_toLp, unitaryFourierL2_toLp, dilationL2_toLp,
    ← toLp_two_smul]
  congr 1
  ext y
  rw [unitaryFourier_dilation_apply ha, smul_apply, schwartzDilation_apply, Complex.coe_smul]

variable (V H) in
/-- **The parity operator** `f ↦ f(−·)` on `L²(V; H)`. -/
def parityL2 : Lp H 2 (volume : Measure V) →ₗᵢ[ℂ] Lp H 2 (volume : Measure V) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : V => -x) (Measure.measurePreserving_neg volume)

omit [CompleteSpace H] in
theorem parityL2_toLp (f : 𝓢(V, H)) :
    parityL2 V H (f.toLp 2) =
      (compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := V)).toContinuousLinearEquiv
        f).toLp 2 := by
  change Lp.compMeasurePreserving _ _ ((f.memLp 2 volume).toLp f) = _
  rw [Lp.toLp_compMeasurePreserving]
  rfl

/-- **`F² = ` the parity operator on `L²`**. -/
theorem unitaryFourierL2_unitaryFourierL2 (u : Lp H 2 (volume : Measure V)) :
    unitaryFourierL2 V H (unitaryFourierL2 V H u) = parityL2 V H u := by
  refine DenseRange.induction_on (p := fun u =>
      unitaryFourierL2 V H (unitaryFourierL2 V H u) = parityL2 V H u)
    (denseRange_toLpCLM (F := H) (μ := (volume : Measure V)) (p := (2 : ENNReal))
      ENNReal.ofNat_ne_top) u
    (isClosed_eq (by fun_prop) (parityL2 V H).continuous) fun f => ?_
  change unitaryFourierL2 V H (unitaryFourierL2 V H (f.toLp 2)) = parityL2 V H (f.toLp 2)
  rw [unitaryFourierL2_toLp, unitaryFourierL2_toLp, parityL2_toLp]
  congr 1
  ext x
  rw [unitaryFourier_unitaryFourier_apply]
  rfl

end L2

/-! ## `F` on tempered distributions -/

section Distribution

variable (V E) in
/-- `F` on `𝓢(V, E)` as a continuous linear map. -/
def unitaryFourierCLM : 𝓢(V, E) →L[ℂ] 𝓢(V, E) :=
  compCLMOfContinuousLinearEquiv ℂ (dilationCLE V (√(2 * π))⁻¹ (inv_ne_zero sqrt_two_pi_ne_zero)) ∘L
    (fourierCLM ℂ 𝓢(V, E) ∘L
      compCLMOfContinuousLinearEquiv ℂ (dilationCLE V (√(2 * π)) sqrt_two_pi_ne_zero))

@[simp]
theorem unitaryFourierCLM_apply (f : 𝓢(V, E)) : unitaryFourierCLM V E f = unitaryFourier V E f :=
  rfl

variable {F : Type*} [AddCommGroup F] [Module ℂ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul ℂ F]

variable (V F) in
/-- **`F` on tempered distributions**, `⟨F T, φ⟩ = ⟨T, F φ⟩`: on functions this is `F`, `F` being
symmetric, `∫ F[f] g = ∫ f F[g]`. -/
def unitaryFourierDist : 𝓢'(V, F) →L[ℂ] 𝓢'(V, F) :=
  PointwiseConvergenceCLM.precomp F (unitaryFourierCLM V ℂ)

theorem unitaryFourierDist_apply (T : 𝓢'(V, F)) (φ : 𝓢(V, ℂ)) :
    unitaryFourierDist V F T φ = T (unitaryFourier V ℂ φ) := rfl

/-- **`F δ = (2π)^{−d/2}`**. -/
theorem unitaryFourierDist_delta :
    unitaryFourierDist V ℂ (TemperedDistribution.delta 0) =
      (((2 * π) ^ (-(finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) • (volume : Measure V).toTemperedDistribution := by
  ext φ
  rw [unitaryFourierDist_apply, TemperedDistribution.delta_apply, unitaryFourier_apply]
  simp [Complex.real_smul]

/-- **`F 1 = (2π)^{d/2} δ`**. -/
theorem unitaryFourierDist_one :
    unitaryFourierDist V ℂ (volume : Measure V).toTemperedDistribution =
      (((2 * π) ^ ((finrank ℝ V : ℝ) / 2) : ℝ) : ℂ) • TemperedDistribution.delta 0 := by
  ext φ
  rw [unitaryFourierDist_apply]
  change ∫ x, unitaryFourier V ℂ φ x = _
  rw [integral_unitaryFourier]
  simp [TemperedDistribution.delta_apply]

end Distribution


end ClassicalAnalysis
