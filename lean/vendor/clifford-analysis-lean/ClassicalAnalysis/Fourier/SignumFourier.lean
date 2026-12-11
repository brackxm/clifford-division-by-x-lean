/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Fourier.RieszFourier
public import Mathlib.Analysis.Distribution.FourierMultiplier

/-!
# The signumFourier transform

[Bra24b, §§2–3, 6] (plan item 10, `F6`). For tempered distributions the Fourier transform is
`⟨F[T], φ⟩ = ⟨T, F⁻¹[φ]⟩` [Bra24b, §2]; a tempered signumdistribution is one whose associated
distribution is tempered [Bra24b, Definition 4], and its **signumFourier transform** is defined by
transport [Bra24b, Definition 3],

`G[ωT] = ξ F[T]`,  `G[ˢU] = ξ F[(−ω) ˢU]`,

`ξ` the signum in the frequency variable. Here, on a finite-dimensional real inner product space `V`
with Schwartz test functions:

* `unitDir`, `signumSchwartz`, `signumSchwartz_injective`, `signumSchwartzEquiv` — `ω = x/|x|`, the
  function `x ↦ φ(x) ⟨ω(x), ·⟩` representing `ωφ`, and `𝓢(V, ℂ) ≃ Ω_𝓢`, `dim V ≥ 1`;
* `TemperedSignum`, `toSignumS`, `ofSignumS` — functionals on `Ω_𝓢`, `T ↦ T^∨` and `U ↦ U^∧`, with
  `⟨T^∨, ωφ⟩ = −⟨T, φ⟩`;
* `fourierDual`, `signumFourier` — `F[T] = T ∘ F⁻¹` and `G = ∨ ∘ F ∘ ∧`;
  `signumFourier_toSignumS` — **[Bra24b, Definition 3]**, `G[T^∨] = F[T]^∨`;
  `signumFourier_bijective` — `G` is one-to-one and onto, `F` being so on `𝓢`;
* `normPowFunctional`, `fourierDual_normPowFunctional` — `T_λ = |x|^λ` and **`F[T_λ]`
  [Bra24b, §2] on the strip `−d < λ < 0`**, `F[T_λ] = π^{−λ−d/2} Γ((λ + d)/2)/Γ(−λ/2) T_{−λ−d}`,
  from Riesz's formula (`integral_norm_rpow_neg_smul_fourier`);
* `signumFourier_toSignumS_normPow`, `signumFourier_toSignumS_normPowFunctional` — **[Bra24b,
  Example 9] on the strip `−d < λ < 0`**: `G[ˢU_λ] = π^{−λ−d/2} Γ((λ + d)/2)/Γ(−λ/2) ˢU_{−λ−d}`,
  `ˢU_λ = ωT_λ`, in `a = −λ` and in `λ`;
* `signumFourier_toSignumS_apply` — **[Bra24b, Proposition 8]**, `⟨G[ωT], ξφ⟩ = ⟨ωT, ωF⁻¹[φ]⟩`,
  the source's `G⁻¹[ξφ]` being `ωF⁻¹[φ]`;
* `fourier_fderiv_self`, `fourier_angularMomentum`, `fourier_laplacian` — **the Fourier symbols
  (i)–(iii) of [Bra24b, §2]** on `𝓢(V, ℂ)`: `F[E_x f] = −(E_y + m) F[f]`, `F[L_{jk} f] = L_{jk} F[f]`
  and `F[Δ_x f] = −4π²|y|² F[f]`, through `F[⟨·, u⟩ ∂_v f]`
  (`fourier_smulLeftCLM_inner_lineDerivOp_apply`).

## Deviations from the source

Functionals are linear, without topology, as in `ClassicalAnalysis/RadialDistribution/Signum.lean`; the source's
`ωφ` is a vector, represented here by the functional `v ↦ φ(x)⟨ω(x), v⟩`. Example 9 is proved on the
strip only, where `T_λ` is the function `|x|^λ`; complex `λ`, values in `ℂ ⊗ ℝ_{0,m}`, products,
convolutions and the Hilbert transform of [Bra24b, §§2–7] are in
`CliffordAnalysis/Distribution/TemperedClifford.lean` and the modules built on it.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian

namespace ClassicalAnalysis

open ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The signum `ω = x/|x|`, `0` at the origin. -/
def unitDir (x : V) : V := ‖x‖⁻¹ • x

/-- `ωφ`, represented by `x ↦ φ(x) ⟨ω(x), ·⟩`. -/
def signumSchwartzFun (φ : V → ℂ) (x : V) : V →L[ℝ] ℂ :=
  φ x • (Complex.ofRealCLM.comp (innerSL ℝ (unitDir x)))

/-- **`φ ↦ ωφ` is one-to-one** on continuous functions, `V ≠ 0`. -/
theorem signumSchwartzFun_injective [Nontrivial V] {φ ψ : V → ℂ} (hφ : Continuous φ)
    (hψ : Continuous ψ) (h : signumSchwartzFun φ = signumSchwartzFun ψ) : φ = ψ := by
  have hoff : EqOn φ ψ ({0}ᶜ : Set V) := fun x hx => by
    have hx' : x ≠ 0 := hx
    have := congrArg (fun L => L (unitDir x)) (congrFun h x)
    have hn : ⟪unitDir x, unitDir x⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, unitDir, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hx'), one_pow]
    have hu : unitDir x ≠ 0 := fun h0 => by simp [h0] at hn
    exact (by simpa [signumSchwartzFun, hn] using this : φ x = ψ x ∨ unitDir x = 0).resolve_right hu
  exact hφ.ext_on (dense_compl_singleton 0) hψ hoff

variable (V) in
/-- `φ ↦ ωφ` on Schwartz functions. -/
def signumSchwartz : 𝓢(V, ℂ) →ₗ[ℂ] (V → V →L[ℝ] ℂ) where
  toFun φ := signumSchwartzFun φ
  map_add' φ ψ := by
    funext x
    simp only [signumSchwartzFun, Pi.add_apply]
    exact add_smul (φ x) (ψ x) (Complex.ofRealCLM.comp (innerSL ℝ (unitDir x)))
  map_smul' c φ := by
    funext x
    simp only [signumSchwartzFun, Pi.smul_apply, RingHom.id_apply]
    rw [smul_smul]
    rfl

theorem signumSchwartz_apply (φ : 𝓢(V, ℂ)) : signumSchwartz V φ = signumSchwartzFun φ := rfl

theorem signumSchwartz_injective [Nontrivial V] : Function.Injective (signumSchwartz V) :=
  fun φ ψ h => SchwartzMap.ext fun x =>
    congrFun (signumSchwartzFun_injective φ.continuous ψ.continuous h) x

variable (V) in
/-- **`𝓢(V, ℂ) ≃ Ω_𝓢 = ω𝓢`**. -/
def signumSchwartzEquiv [Nontrivial V] : 𝓢(V, ℂ) ≃ₗ[ℂ] LinearMap.range (signumSchwartz V) :=
  LinearEquiv.ofInjective (signumSchwartz V) signumSchwartz_injective

variable (V) in
/-- **A tempered signumdistribution** [Bra24b, Definition 4]: a functional on `Ω_𝓢`. -/
abbrev TemperedSignum := LinearMap.range (signumSchwartz V) →ₗ[ℂ] ℂ

section Signum

variable [Nontrivial V]

/-- `T^∨`, `⟨T^∨, ωφ⟩ = −⟨T, φ⟩`. -/
def toSignumS (T : 𝓢(V, ℂ) →ₗ[ℂ] ℂ) : TemperedSignum V :=
  -(T ∘ₗ (signumSchwartzEquiv V).symm.toLinearMap)

/-- `U^∧`, `⟨U^∧, φ⟩ = −⟨U, ωφ⟩`. -/
def ofSignumS (U : TemperedSignum V) : 𝓢(V, ℂ) →ₗ[ℂ] ℂ :=
  -(U ∘ₗ (signumSchwartzEquiv V).toLinearMap)

theorem toSignumS_apply (T : 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (φ : 𝓢(V, ℂ)) :
    toSignumS T (signumSchwartzEquiv V φ) = -T φ := by
  simp [toSignumS]

theorem ofSignumS_toSignumS (T : 𝓢(V, ℂ) →ₗ[ℂ] ℂ) : ofSignumS (toSignumS T) = T := by
  ext φ
  simp [ofSignumS, toSignumS]

theorem toSignumS_ofSignumS (U : TemperedSignum V) : toSignumS (ofSignumS U) = U := by
  ext ψ
  obtain ⟨φ, rfl⟩ := (signumSchwartzEquiv V).surjective ψ
  simp [ofSignumS, toSignumS]

theorem toSignumS_smul (c : ℂ) (T : 𝓢(V, ℂ) →ₗ[ℂ] ℂ) : toSignumS (c • T) = c • toSignumS T := by
  ext ψ
  simp [toSignumS]

end Signum

/-- `−λ − d ≤ 0` for `−d < λ`, the exponent of `T_{−λ−d}`. -/
theorem neg_sub_finrank_nonpos {l : ℝ} (hld : -(Module.finrank ℝ V : ℝ) < l) :
    -l - Module.finrank ℝ V ≤ 0 := by
  linarith

/-- `−d < −λ − d` for `λ < 0`, the exponent of `T_{−λ−d}`. -/
theorem neg_finrank_lt_neg_sub_finrank {l : ℝ} (hl : l < 0) :
    -(Module.finrank ℝ V : ℝ) < -l - Module.finrank ℝ V := by
  linarith

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- **The Fourier transform of a tempered functional** [Bra24b, §2], `⟨F[T], φ⟩ = ⟨T, F⁻¹[φ]⟩`. -/
def fourierDual (T : 𝓢(V, ℂ) →ₗ[ℂ] ℂ) : 𝓢(V, ℂ) →ₗ[ℂ] ℂ :=
  T ∘ₗ FourierTransform.fourierInvₗ ℂ 𝓢(V, ℂ)

theorem fourierDual_injective : Function.Injective (fourierDual (V := V)) := fun T T' h => by
  ext φ
  have := congrArg (fun S => S (𝓕 φ)) h
  simpa [fourierDual, FourierTransform.fourierInv_fourier_eq] using this

theorem fourierDual_surjective : Function.Surjective (fourierDual (V := V)) := fun T =>
  ⟨T ∘ₗ FourierTransform.fourierₗ ℂ 𝓢(V, ℂ), by
    ext φ; simp [fourierDual, FourierTransform.fourier_fourierInv_eq]⟩

/-- `T_s = |x|^s` as a functional on Schwartz functions, `−d < s ≤ 0`. -/
def normPowFunctional {s : ℝ} (hs0 : s ≤ 0) (hsd : -(Module.finrank ℝ V : ℝ) < s) :
    𝓢(V, ℂ) →ₗ[ℂ] ℂ where
  toFun φ := ∫ x, ‖x‖ ^ s • φ x
  map_add' φ ψ := by
    have hi : ∀ χ : 𝓢(V, ℂ), Integrable (fun x => ‖x‖ ^ s • χ x) := fun χ => by
      simpa using integrable_norm_rpow_neg_smul (α := -s) (by linarith) (by linarith)
        (χ.integrable (μ := volume)) (fun x => χ.norm_le_seminorm ℝ x)
    rw [← integral_add (hi φ) (hi ψ)]
    congr 1; funext x
    rw [show (φ + ψ : 𝓢(V, ℂ)) x = φ x + ψ x from rfl, smul_add]
  map_smul' c φ := by
    simp only [RingHom.id_apply]
    rw [← integral_smul]
    congr 1; funext x
    rw [show (c • φ : 𝓢(V, ℂ)) x = c • φ x from rfl, smul_comm]

theorem normPowFunctional_apply {s : ℝ} (hs0 : s ≤ 0) (hsd : -(Module.finrank ℝ V : ℝ) < s)
    (φ : 𝓢(V, ℂ)) : normPowFunctional hs0 hsd φ = ∫ x, ‖x‖ ^ s • φ x := rfl

/-- **[Bra24b, §2], `F[T_λ] = π^{−λ−d/2} Γ((λ + d)/2)/Γ(−λ/2) T_{−λ−d}`** on the strip
`−d < λ < 0`, where `T_λ = |x|^λ`: Riesz's formula (`integral_norm_rpow_neg_smul_fourier`) with
`F⁻¹φ(x) = Fφ(−x)` and `T_λ` even. -/
theorem fourierDual_normPowFunctional {l : ℝ} (hl : l < 0) (hld : -(Module.finrank ℝ V : ℝ) < l) :
    fourierDual (normPowFunctional (V := V) hl.le hld) =
      ((π ^ (-l - Module.finrank ℝ V / 2) * Real.Gamma ((l + Module.finrank ℝ V) / 2) /
        Real.Gamma (-l / 2) : ℝ) : ℂ) •
        normPowFunctional (V := V) (neg_sub_finrank_nonpos hld) (neg_finrank_lt_neg_sub_finrank hl) := by
  ext φ
  simp only [fourierDual, LinearMap.coe_comp, Function.comp_apply, FourierTransform.fourierInvₗ_apply,
    normPowFunctional_apply, LinearMap.smul_apply]
  have hinv : ∀ x, (𝓕⁻ φ : 𝓢(V, ℂ)) x = 𝓕 (⇑φ) (-x) := fun x => by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  simp_rw [hinv]
  have hneg := integral_neg_eq_self (fun x : V => ‖x‖ ^ l • 𝓕 (⇑φ) x) volume
  simp only [norm_neg] at hneg
  have h := integral_norm_rpow_neg_smul_fourier (a := -l) (by linarith) (by linarith) φ
  rw [neg_neg, show (Module.finrank ℝ V : ℝ) - -l = l + Module.finrank ℝ V by ring] at h
  rw [hneg, h, Complex.real_smul, smul_eq_mul]

/-! ## [Bra24b, §2]: Fourier symbols -/

section Symbols

/-- **The Fourier transform of `⟨x, u⟩ ∂_v f`** [Bra24b, (3)–(4), p. 4, combined]: for
`f ∈ 𝓢(V, ℂ)`, `F[⟨·, u⟩ ∂_v f](y) = −(⟨u, v⟩ F[f](y) + ⟨y, v⟩ ∂_u F[f](y))`; by
`F[∂_v f] = 2πi ⟨·, v⟩ F[f]` and `∂_u F[g] = F[−2πi ⟨·, u⟩ g]` (`fourier_lineDerivOp_eq`,
`lineDerivOp_fourier_eq`) and the Leibniz rule. -/
theorem fourier_smulLeftCLM_inner_lineDerivOp_apply (f : 𝓢(V, ℂ)) (u v y : V) :
    𝓕 (SchwartzMap.smulLeftCLM ℂ (fun x : V => inner ℝ x u) (∂_{v} f)) y =
      -((inner ℝ u v : ℂ) * 𝓕 f y + (inner ℝ y v : ℂ) * ∂_{u} (𝓕 f) y) := by
  have hu : (fun x : V => inner ℝ x u).HasTemperateGrowth :=
    ((innerSL ℝ).flip u).hasTemperateGrowth
  have hv : (fun x : V => inner ℝ x v).HasTemperateGrowth :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  set F : 𝓢(V, ℂ) := 𝓕 f with hFdef
  have h1 := congrArg (fun g : 𝓢(V, ℂ) => g y) (SchwartzMap.lineDerivOp_fourier_eq (∂_{v} f) u)
  simp only [FourierTransform.fourier_smul, smul_apply, smul_eq_mul] at h1
  rw [SchwartzMap.fourier_lineDerivOp_eq, SchwartzMap.lineDerivOp_apply_eq_fderiv] at h1
  have hcoe : ⇑((2 * π * Complex.I) • SchwartzMap.smulLeftCLM ℂ (fun x : V => inner ℝ x v) (𝓕 f)) =
      fun y => (2 * π * Complex.I) * ((inner ℝ y v : ℝ) • ⇑F y) := by
    funext y
    rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply hv, smul_eq_mul]
  have hF : HasFDerivAt (fun y => (inner ℝ y v : ℝ) • ⇑F y)
      ((inner ℝ y v : ℝ) • fderiv ℝ ⇑F y + ((innerSL ℝ).flip v).smulRight ((𝓕 f) y)) y :=
    ((innerSL ℝ).flip v).hasFDerivAt.smul (𝓕 f).differentiableAt.hasFDerivAt
  rw [hcoe, (hF.const_mul (2 * π * Complex.I)).fderiv] at h1
  have h2 : (2 * π * Complex.I) ≠ 0 := by simp [pi_ne_zero]
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.add_apply, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.flip_apply, innerSL_apply_apply,
    Complex.real_smul] at h1
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul] at *
  apply mul_left_cancel₀ (neg_ne_zero.2 h2)
  linear_combination -h1


/-- **The Fourier symbol of the Euler operator** [Bra24b, §2 (i), p. 4]: `E_x = ∑ⱼ xⱼ∂_{x_j}` has
symbol `−(E_y + m)`, `F[E_x f] = −(E_y + m) F[f]`, `m = dim V`; `E_x f(x) = ∂f(x)[x]`, summed over
an orthonormal basis. -/
theorem fourier_fderiv_self (f : 𝓢(V, ℂ)) :
    𝓕 (fun x => fderiv ℝ (f : V → ℂ) x x) =
      fun y => -((Module.finrank ℝ V : ℂ) * 𝓕 (f : V → ℂ) y + fderiv ℝ (𝓕 (f : V → ℂ)) y y) := by
  set b := stdOrthonormalBasis ℝ V
  have hg : ∀ i, (fun x : V => inner ℝ x (b i)).HasTemperateGrowth := fun i =>
    ((innerSL ℝ).flip (b i)).hasTemperateGrowth
  set T : 𝓢(V, ℂ) := ∑ i, SchwartzMap.smulLeftCLM ℂ (fun x : V => inner ℝ x (b i)) (∂_{b i} f)
  have hfun : (fun x => fderiv ℝ (f : V → ℂ) x x) = ⇑T := by
    funext x
    have hx : fderiv ℝ (f : V → ℂ) x x = fderiv ℝ (f : V → ℂ) x (∑ i, inner ℝ (b i) x • b i) := by
      rw [b.sum_repr']
    rw [hx]
    simp only [T, map_sum, map_smul, sum_apply, SchwartzMap.smulLeftCLM_apply_apply (hg _),
      SchwartzMap.lineDerivOp_apply_eq_fderiv, real_inner_comm x]
  rw [hfun]
  funext y
  change (SchwartzMap.fourierTransformCLM ℂ T) y = _
  simp only [T, map_sum, sum_apply, SchwartzMap.fourierTransformCLM_apply,
    fourier_smulLeftCLM_inner_lineDerivOp_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib]
  congr 1
  congr 1
  · simp [b.orthonormal.1]
    left; rfl
  · have hy : fderiv ℝ (𝓕 (f : V → ℂ)) y y =
        fderiv ℝ (𝓕 (f : V → ℂ)) y (∑ i, inner ℝ (b i) y • b i) := by
      rw [b.sum_repr']
    rw [hy]
    simp only [map_sum, map_smul, Complex.real_smul, real_inner_comm y]
    rfl

/-- **The Fourier symbol of the angular momenta** [Bra24b, §2 (ii), p. 5]: the bivector
`Γ_x = −∑_{j<k} eⱼeₖ L_{jk}` has symbol `Γ_y`, componentwise `F[L_{jk} f] = L_{jk} F[f]` for
`L_{jk} = xⱼ∂_{x_k} − x_k∂_{x_j}`; the terms `δⱼₖ F[f]` cancel. -/
theorem fourier_angularMomentum {m : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (j k : Fin m) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin m) =>
        (x j : ℂ) * fderiv ℝ (f : EuclideanSpace ℝ (Fin m) → ℂ) x (EuclideanSpace.single k 1) -
          (x k : ℂ) * fderiv ℝ (f : EuclideanSpace ℝ (Fin m) → ℂ) x (EuclideanSpace.single j 1)) =
      fun y => (y j : ℂ) * fderiv ℝ (𝓕 (f : EuclideanSpace ℝ (Fin m) → ℂ)) y
          (EuclideanSpace.single k 1) -
        (y k : ℂ) * fderiv ℝ (𝓕 (f : EuclideanSpace ℝ (Fin m) → ℂ)) y (EuclideanSpace.single j 1) := by
  have hg : ∀ i : Fin m, (fun x : EuclideanSpace ℝ (Fin m) =>
      inner ℝ x (EuclideanSpace.single i (1 : ℝ))).HasTemperateGrowth := fun i =>
    ((innerSL ℝ).flip _).hasTemperateGrowth
  set T : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
    SchwartzMap.smulLeftCLM ℂ (fun x => inner ℝ x (EuclideanSpace.single j (1 : ℝ)))
        (∂_{EuclideanSpace.single k (1 : ℝ)} f) -
      SchwartzMap.smulLeftCLM ℂ (fun x => inner ℝ x (EuclideanSpace.single k (1 : ℝ)))
        (∂_{EuclideanSpace.single j (1 : ℝ)} f)
  have hfun : (fun x : EuclideanSpace ℝ (Fin m) =>
        (x j : ℂ) * fderiv ℝ (f : EuclideanSpace ℝ (Fin m) → ℂ) x (EuclideanSpace.single k 1) -
          (x k : ℂ) * fderiv ℝ (f : EuclideanSpace ℝ (Fin m) → ℂ) x (EuclideanSpace.single j 1)) =
      ⇑T := by
    funext x
    simp only [T]
    rw [sub_apply, SchwartzMap.smulLeftCLM_apply_apply (hg j),
      SchwartzMap.smulLeftCLM_apply_apply (hg k), SchwartzMap.lineDerivOp_apply_eq_fderiv,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
    simp [EuclideanSpace.inner_single_right]
  rw [hfun]
  funext y
  change (SchwartzMap.fourierTransformCLM ℂ T) y = (y j : ℂ) * fderiv ℝ ⇑(𝓕 f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) y
      (EuclideanSpace.single k 1) -
    (y k : ℂ) * fderiv ℝ ⇑(𝓕 f : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) y (EuclideanSpace.single j 1)
  simp only [T, map_sub, sub_apply, SchwartzMap.fourierTransformCLM_apply,
    fourier_smulLeftCLM_inner_lineDerivOp_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  simp only [EuclideanSpace.inner_single_right]
  rcases eq_or_ne j k with rfl | hjk
  · ring
  · simp [hjk, hjk.symm]
    ring

/-- **The Fourier symbol of the Laplace operator** [Bra24b, §2 (iii), p. 5]:
`F[Δ_x f] = −4π²ρ² F[f]`, `ρ = |y|`, from `Δ = −(2π)² F⁻¹ ∘ |·|² ∘ F`
(`laplacian_eq_fourierMultiplierCLM`). -/
theorem fourier_laplacian (f : 𝓢(V, ℂ)) :
    𝓕 ((Δ f : 𝓢(V, ℂ)) : V → ℂ) =
      fun y => ((-(4 * π ^ 2 * ‖y‖ ^ 2) : ℝ) : ℂ) * 𝓕 (f : V → ℂ) y := by
  have hg : (fun x : V => ‖x‖ ^ 2).HasTemperateGrowth := by fun_prop
  funext y
  change (𝓕 (Δ f) : 𝓢(V, ℂ)) y = ((-(4 * π ^ 2 * ‖y‖ ^ 2) : ℝ) : ℂ) * (𝓕 f : 𝓢(V, ℂ)) y
  rw [SchwartzMap.laplacian_eq_fourierMultiplierCLM, FourierTransform.fourier_smul,
    SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq, smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hg]
  simp only [Complex.real_smul]
  push_cast
  ring

end Symbols

variable [Nontrivial V]

/-- **The signumFourier transform** [Bra24b, Definition 3], `G[ˢU] = ξ F[(−ω) ˢU]`. -/
def signumFourier (U : TemperedSignum V) : TemperedSignum V :=
  toSignumS (fourierDual (ofSignumS U))

/-- **[Bra24b, Definition 3], `G[ωT] = ξ F[T]`**: `G[T^∨] = F[T]^∨`. -/
theorem signumFourier_toSignumS (T : 𝓢(V, ℂ) →ₗ[ℂ] ℂ) :
    signumFourier (toSignumS T) = toSignumS (fourierDual T) := by
  rw [signumFourier, ofSignumS_toSignumS]

/-- **`G` is one-to-one and onto**: it is `F` transported along `∨`, `∧`. -/
theorem signumFourier_bijective : Function.Bijective (signumFourier (V := V)) := by
  refine ⟨fun U U' h => ?_, fun U => ?_⟩
  · have h1 := congrArg ofSignumS h
    simp only [signumFourier, ofSignumS_toSignumS] at h1
    rw [← toSignumS_ofSignumS U, ← toSignumS_ofSignumS U', fourierDual_injective h1]
  · obtain ⟨T, hT⟩ := fourierDual_surjective (ofSignumS U)
    exact ⟨toSignumS T, by rw [signumFourier_toSignumS, hT, toSignumS_ofSignumS]⟩

/-! ## [Bra24b, Example 9] on the strip -/

/-- **[Bra24b, Example 9] on the strip**: for `0 < a < d`, `λ = −a`,
`G[ˢU_λ] = π^{−λ−d/2} Γ((λ + d)/2)/Γ(−λ/2) ˢU_{−λ−d}`, `ˢU_λ = ωT_λ = T_λ^∨`, by Riesz's formula
`F[T_λ] = π^{−λ−d/2} Γ((λ + d)/2)/Γ(−λ/2) T_{−λ−d}` (with `F⁻¹φ(x) = Fφ(−x)` and `T_λ` even). -/
theorem signumFourier_toSignumS_normPow {a : ℝ} (ha : 0 < a) (had : a < Module.finrank ℝ V) :
    signumFourier (toSignumS (normPowFunctional (V := V) (s := -a) (by linarith) (by linarith))) =
      ((π ^ (a - Module.finrank ℝ V / 2) * Real.Gamma ((Module.finrank ℝ V - a) / 2) /
        Real.Gamma (a / 2) : ℝ) : ℂ) •
        toSignumS (normPowFunctional (V := V) (s := a - Module.finrank ℝ V) (by linarith) (by linarith)) := by
  rw [signumFourier_toSignumS, ← toSignumS_smul]
  congr 1
  ext φ
  simp only [fourierDual, LinearMap.coe_comp, Function.comp_apply, FourierTransform.fourierInvₗ_apply,
    normPowFunctional_apply, LinearMap.smul_apply]
  have hinv : ∀ x, (𝓕⁻ φ : 𝓢(V, ℂ)) x = 𝓕 (⇑φ) (-x) := fun x => by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg]
  simp_rw [hinv]
  have hneg := integral_neg_eq_self (fun x : V => ‖x‖ ^ (-a) • 𝓕 (⇑φ) x) volume
  simp only [norm_neg] at hneg
  rw [hneg, integral_norm_rpow_neg_smul_fourier ha had φ, Complex.real_smul, smul_eq_mul]

/-- **[Bra24b, Example 9] on the strip, in the source's parameter**: for `−d < λ < 0`,
`G[ˢU_λ] = π^{−λ−d/2} Γ((λ + d)/2)/Γ(−λ/2) ˢU_{−λ−d}`, `ˢU_λ = ωT_λ = T_λ^∨`. -/
theorem signumFourier_toSignumS_normPowFunctional {l : ℝ} (hl : l < 0)
    (hld : -(Module.finrank ℝ V : ℝ) < l) :
    signumFourier (toSignumS (normPowFunctional (V := V) hl.le hld)) =
      ((π ^ (-l - Module.finrank ℝ V / 2) * Real.Gamma ((l + Module.finrank ℝ V) / 2) /
        Real.Gamma (-l / 2) : ℝ) : ℂ) •
        toSignumS (normPowFunctional (V := V) (neg_sub_finrank_nonpos hld)
          (neg_finrank_lt_neg_sub_finrank hl)) := by
  rw [signumFourier_toSignumS, fourierDual_normPowFunctional hl hld, toSignumS_smul]

/-- **[Bra24b, Proposition 8]**: `⟨G[ωT], ξφ⟩ = ⟨ωT, G⁻¹[ξφ]⟩` with `G⁻¹[ξφ] = ωF⁻¹[φ]`, the
source's proof: both sides are `−⟨T, F⁻¹φ⟩`. -/
theorem signumFourier_toSignumS_apply (T : 𝓢(V, ℂ) →ₗ[ℂ] ℂ) (φ : 𝓢(V, ℂ)) :
    signumFourier (toSignumS T) (signumSchwartzEquiv V φ) =
      toSignumS T (signumSchwartzEquiv V (𝓕⁻ φ)) := by
  rw [signumFourier_toSignumS, toSignumS_apply, toSignumS_apply]
  rfl

end ClassicalAnalysis
