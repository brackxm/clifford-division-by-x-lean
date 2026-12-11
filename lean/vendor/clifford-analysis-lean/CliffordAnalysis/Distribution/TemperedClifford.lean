/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.SignumCalculus
public import ClassicalAnalysis.NormalizedRadial.FinitePart
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import ClassicalAnalysis.DistributionTheory.TemperedReflection

/-!
# Tempered distributions with values in `ℂ ⊗ ℝ_{0,m}` and their Fourier transform

[Bra24b, §§2–6]. A distribution `T ∈ D′(ℝ^m)` with values in `ℂ ⊗ ℝ_{0,m}` (`CliffordDist m`,
`Distribution/ComplexCliffordDistribution.lean`) is **tempered** when it is the restriction to the test
functions of a tempered distribution, read through every complex linear functional `ℓ` on the
algebra: a family `ℓ ↦ ℓ(T) ∈ 𝓢′(ℝ^m)`, complex linear in `ℓ` (`CliffordTempered m`). The
extension is unique, the test functions being dense in `𝓢(ℝ^m)` (mathlib's
`SchwartzMap.dense_hasCompactSupport`), so the Fourier transform of a tempered `T` is the
restriction of the Fourier transform of its extension, `⟨F[T], φ⟩ = ⟨T, F[φ]⟩` with mathlib's
`F[φ](y) = ∫ φ(x) e^{−2πi⟨x, y⟩} dx`.

* `CliffordTempered`, `pairT` — the extended distribution and its value `⟨A, ψ⟩ ∈ ℂ ⊗ ℝ_{0,m}` on a
  Schwartz function, `ℓ(⟨A, ψ⟩) = ⟨ℓ(A), ψ⟩`; `restrictT`, `restrictT_injective` — the restriction
  to `D(ℝ^m)` and its injectivity;
* `fourierT`, `fourierInvT`, `coordMulT`, `coordDerivT`, `lmulT`, `rmulT` — `F`, `F⁻¹`, `xⱼ`, `∂ⱼ`
  and the constant multiplications on the extensions, with `restrictT_coordMulT`,
  `restrictT_coordDerivT`, `restrictT_lmulT`, `restrictT_rmulT`;
* `IsTemperedD`, `fourierD`, `fourierInvD` — tempered distributions in `D′(ℝ^m)`, `F[T]`, `F⁻¹[T]`;
  `fourierD_restrictT`, `fourierInvD_fourierD`, `fourierD_fourierInvD`;
* the Fourier symbols on tempered distributions: `fourierD_coordDerivD` (`F[∂ⱼT] = 2πi yⱼF[T]`),
  `fourierD_coordMulD` (`F[xⱼT] = −(1/2πi)∂ⱼF[T]`), `fourierD_lmulD`, `fourierD_rmulD`, and from
  them `fourierD_diracD` (`F[∂T] = 2πi yF[T]`, [Bra24b, (5)]), `fourierD_vecMulD`
  (`F[xT] = −(1/2πi)∂F[T]`, (6)), `fourierD_eulerD` (`F[ET] = −(E + m)F[T]`), `fourierD_angMomD`,
  `fourierD_gammaD` (`F[ΓT] = ΓF[T]`), `fourierD_lapD` (`F[ΔT] = −4π²r²F[T]`),
  `fourierD_normSqMulD` (`F[r²T] = −(1/4π²)ΔF[T]`), `fourierD_lapBeltramiD` (`F[Δ*T] = Δ*F[T]`),
  `fourierD_zStarD`, `fourierD_angOmegaD`;
* `IsTemperedS`, `signumFourierD` — **[Bra24b, Definitions 3–4]**: a signumdistribution `ˢU` is
  tempered when `ˢU^∧` is, and its signumFourier transform is `G[ˢU] = ξF[(−ω)ˢU]`,
  `G[T^∨] = F[T]^∨` (`signumFourierD_vee`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions SchwartzMap FourierTransform LineDeriv ContDiff InnerProductSpace

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

set_option hygiene false in
local notation "𝔼" => EuclideanSpace ℝ (Fin m)

/-! ## The algebra as a finite-dimensional complex vector space -/

variable (m) in
/-- **Chevalley's basis `e_I` of `ℂ ⊗ ℝ_{0,m}` over `ℂ`**, indexed by the subsets of `{1, …, m}`. -/
def complexCliffordBasisC : Module.Basis (Finset (Fin m)) ℂ (ComplexClifford m) :=
  haveI : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  cliffordAlgebraBasis (complexCliffordForm m) (Pi.basisFun ℂ (Fin m))

/-- `ℂ ⊗ ℝ_{0,m}` is finite-dimensional over `ℂ`, by Chevalley's basis. -/
instance complexClifford_moduleFinite : Module.Finite ℂ (ComplexClifford m) :=
  Module.Finite.of_basis (complexCliffordBasisC m)

/-- Two elements of `ℂ ⊗ ℝ_{0,m}` are equal when every complex linear functional agrees on them. -/
theorem complexClifford_ext_dual {a b : ComplexClifford m}
    (h : ∀ ℓ : Module.Dual ℂ (ComplexClifford m), ℓ a = ℓ b) : a = b :=
  Module.eval_apply_injective ℂ (LinearMap.ext h)

/-! ## Tempered distributions read through the functionals on the algebra -/

variable (m) in
/-- **A tempered distribution with values in `ℂ ⊗ ℝ_{0,m}`**, read through every complex linear
functional `ℓ` on the algebra: `ℓ ↦ ℓ(A) ∈ 𝓢′(ℝ^m)`, linear in `ℓ`. -/
abbrev CliffordTempered := Module.Dual ℂ (ComplexClifford m) →ₗ[ℂ] 𝓢'(𝔼, ℂ)

/-- The functional `ℓ ↦ ⟨ℓ(A), ψ⟩` on the dual. -/
def pairDual (A : CliffordTempered m) (ψ : 𝓢(𝔼, ℂ)) :
    Module.Dual ℂ (Module.Dual ℂ (ComplexClifford m)) where
  toFun ℓ := A ℓ ψ
  map_add' ℓ ℓ' := by simp
  map_smul' c ℓ := by simp

/-- **The value `⟨A, ψ⟩ ∈ ℂ ⊗ ℝ_{0,m}`** of `A` on a Schwartz function `ψ`, determined by
`ℓ(⟨A, ψ⟩) = ⟨ℓ(A), ψ⟩`. -/
def pairT (A : CliffordTempered m) (ψ : 𝓢(𝔼, ℂ)) : ComplexClifford m :=
  (Module.evalEquiv ℂ (ComplexClifford m)).symm (pairDual A ψ)

@[simp] theorem dual_pairT (A : CliffordTempered m) (ψ : 𝓢(𝔼, ℂ))
    (ℓ : Module.Dual ℂ (ComplexClifford m)) : ℓ (pairT A ψ) = A ℓ ψ := by
  rw [pairT, Module.apply_evalEquiv_symm_apply]; rfl

theorem pairT_add (A : CliffordTempered m) (ψ ψ' : 𝓢(𝔼, ℂ)) :
    pairT A (ψ + ψ') = pairT A ψ + pairT A ψ' :=
  complexClifford_ext_dual fun ℓ => by simp

theorem pairT_smul (A : CliffordTempered m) (c : ℂ) (ψ : 𝓢(𝔼, ℂ)) :
    pairT A (c • ψ) = c • pairT A ψ :=
  complexClifford_ext_dual fun ℓ => by simp

theorem pairT_add_left (A B : CliffordTempered m) (ψ : 𝓢(𝔼, ℂ)) :
    pairT (A + B) ψ = pairT A ψ + pairT B ψ :=
  complexClifford_ext_dual fun ℓ => by simp

theorem pairT_smul_left (c : ℂ) (A : CliffordTempered m) (ψ : 𝓢(𝔼, ℂ)) :
    pairT (c • A) ψ = c • pairT A ψ :=
  complexClifford_ext_dual fun ℓ => by simp

/-! ## The restriction to test functions -/

/-- A real test function as a complex Schwartz function, additively. -/
theorem testSchwartz_add (φ ψ : 𝓓(euclideanOpens m, ℝ)) :
    testSchwartz (φ + ψ).contDiff (φ + ψ).hasCompactSupport =
      testSchwartz φ.contDiff φ.hasCompactSupport +
        testSchwartz ψ.contDiff ψ.hasCompactSupport := by
  ext x
  simp [testSchwartz_apply]

theorem testSchwartz_smul (c : ℝ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    testSchwartz (c • φ).contDiff (c • φ).hasCompactSupport =
      (c : ℂ) • testSchwartz φ.contDiff φ.hasCompactSupport := by
  ext x
  simp [testSchwartz_apply]

theorem testSchwartz_testCoordMul (j : Fin m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    testSchwartz (testCoordMul m j φ).contDiff (testCoordMul m j φ).hasCompactSupport =
      SchwartzMap.smulLeftCLM ℂ (fun x : 𝔼 => ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ))
        (testSchwartz φ.contDiff φ.hasCompactSupport) := by
  ext x
  rw [smulLeftCLM_inner_apply, testSchwartz_apply, testSchwartz_apply, coe_testCoordMul]
  simp [EuclideanSpace.inner_single_right, euclideanSpaceEquiv_apply_coord]

theorem testSchwartz_testCoordDeriv (j : Fin m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    testSchwartz (testCoordDeriv m j φ).contDiff (testCoordDeriv m j φ).hasCompactSupport =
      ∂_{EuclideanSpace.single j (1 : ℝ)} (testSchwartz φ.contDiff φ.hasCompactSupport) := by
  ext x
  have hd : DifferentiableAt ℝ (testSchwartz φ.contDiff φ.hasCompactSupport : 𝔼 → ℂ) x :=
    (SchwartzMap.differentiableAt _)
  rw [SchwartzMap.lineDerivOp_apply, hd.lineDeriv_eq_fderiv, testSchwartz_apply,
    coe_testCoordDeriv, coordDeriv]
  have hφ : DifferentiableAt ℝ (⇑φ) (euclideanSpaceEquiv m x) :=
    (φ.contDiff.differentiable (by simp)).differentiableAt
  have hcomp : (testSchwartz φ.contDiff φ.hasCompactSupport : 𝔼 → ℂ) =
      Complex.ofRealCLM ∘ (⇑φ ∘ (euclideanSpaceEquiv m)) := by
    funext y; rfl
  rw [hcomp, fderiv_comp _ Complex.ofRealCLM.differentiableAt
      (hφ.comp x (euclideanSpaceEquiv m).differentiableAt),
    fderiv_comp _ hφ (euclideanSpaceEquiv m).differentiableAt]
  simp [ContinuousLinearEquiv.fderiv, euclideanSpaceEquiv_single]

/-- **The restriction of `A` to the real test functions**, `⟨A, φ⟩` for `φ ∈ D(ℝ^m)`. -/
def restrictT : CliffordTempered m →ₗ[ℂ] CliffordDist m where
  toFun A :=
    { toFun := fun φ => pairT A (testSchwartz φ.contDiff φ.hasCompactSupport)
      map_add' := fun φ ψ => by rw [testSchwartz_add, pairT_add]
      map_smul' := fun c φ => by
        rw [testSchwartz_smul, pairT_smul, RingHom.id_apply, Complex.coe_smul] }
  map_add' A B := by ext φ; exact pairT_add_left A B _
  map_smul' c A := by ext φ; exact pairT_smul_left c A _

theorem restrictT_apply (A : CliffordTempered m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    restrictT A φ = pairT A (testSchwartz φ.contDiff φ.hasCompactSupport) := rfl

theorem dual_restrictT_apply (A : CliffordTempered m) (ℓ : Module.Dual ℂ (ComplexClifford m))
    (φ : 𝓓(euclideanOpens m, ℝ)) :
    ℓ (restrictT A φ) = A ℓ (testSchwartz φ.contDiff φ.hasCompactSupport) :=
  dual_pairT A _ ℓ

/-- The test function `x ↦ g(x)` on `EuclideanPoint m` of a smooth compactly supported `g`. -/
def testOfFun {g : EuclideanPoint m → ℝ} (hg : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g) :
    𝓓(euclideanOpens m, ℝ) :=
  ⟨g, hg, hcs, by simp⟩

/-- **A tempered distribution vanishing on the real test functions vanishes**: the compactly
supported Schwartz functions are dense, and each is `φ₁ + iφ₂` for real test functions. -/
theorem temperedDistribution_eq_zero_of_testSchwartz (S : 𝓢'(𝔼, ℂ))
    (h : ∀ φ : 𝓓(euclideanOpens m, ℝ), S (testSchwartz φ.contDiff φ.hasCompactSupport) = 0) :
    S = 0 := by
  have hcs : ∀ f : 𝓢(𝔼, ℂ), HasCompactSupport (f : 𝔼 → ℂ) → S f = 0 := by
    intro f hf
    set e := euclideanSpaceEquiv m
    have hsm : ContDiff ℝ ∞ (fun y : EuclideanPoint m => f (e.symm y)) :=
      (f.smooth ⊤).comp e.symm.contDiff
    have hcs' : HasCompactSupport (fun y : EuclideanPoint m => f (e.symm y)) :=
      hf.comp_homeomorph e.symm.toHomeomorph
    have hre : ContDiff ℝ ∞ (fun y => (f (e.symm y)).re) := Complex.reCLM.contDiff.comp hsm
    have him : ContDiff ℝ ∞ (fun y => (f (e.symm y)).im) := Complex.imCLM.contDiff.comp hsm
    have hre' : HasCompactSupport (fun y => (f (e.symm y)).re) :=
      hcs'.comp_left Complex.zero_re
    have him' : HasCompactSupport (fun y => (f (e.symm y)).im) :=
      hcs'.comp_left Complex.zero_im
    have hf' : f =
        testSchwartz (testOfFun hre hre').contDiff (testOfFun hre hre').hasCompactSupport +
        Complex.I • testSchwartz (testOfFun him him').contDiff
          (testOfFun him him').hasCompactSupport := by
      ext x
      simp only [add_apply, smul_apply, testSchwartz_apply, smul_eq_mul]
      change f x = ((f (e.symm (e x))).re : ℂ) + Complex.I * ((f (e.symm (e x))).im : ℂ)
      rw [ContinuousLinearEquiv.symm_apply_apply, mul_comm]
      exact (Complex.re_add_im (f x)).symm
    rw [hf', map_add, map_smul, h, h, smul_zero, add_zero]
  have hcont : Continuous (fun f : 𝓢(𝔼, ℂ) => S f) := S.continuous
  have := Continuous.ext_on (SchwartzMap.dense_hasCompactSupport (E := 𝔼) (F := ℂ)) hcont
    continuous_const (fun f hf => hcs f hf)
  ext f
  exact congrFun this f

/-- **The restriction to test functions is one-to-one.** -/
theorem restrictT_injective : Function.Injective (restrictT (m := m)) := by
  intro A B hAB
  ext ℓ : 1
  have h := temperedDistribution_eq_zero_of_testSchwartz (A ℓ - B ℓ) fun φ => by
    have := congrArg ℓ (LinearMap.congr_fun hAB φ)
    rw [dual_restrictT_apply, dual_restrictT_apply] at this
    simp [this]
  exact sub_eq_zero.1 h

/-! ## Operations on the extensions -/

/-- Apply a linear map of `𝓢′(ℝ^m)` to every coordinate `ℓ(A)`. -/
def mapT (L : 𝓢'(𝔼, ℂ) →ₗ[ℂ] 𝓢'(𝔼, ℂ)) : CliffordTempered m →ₗ[ℂ] CliffordTempered m where
  toFun A := L ∘ₗ A
  map_add' A B := by ext; simp
  map_smul' c A := by ext; simp

@[simp] theorem mapT_apply (L : 𝓢'(𝔼, ℂ) →ₗ[ℂ] 𝓢'(𝔼, ℂ)) (A : CliffordTempered m)
    (ℓ : Module.Dual ℂ (ComplexClifford m)) : mapT L A ℓ = L (A ℓ) := rfl

/-- `F` on the extensions, coordinatewise. -/
def fourierT : CliffordTempered m →ₗ[ℂ] CliffordTempered m :=
  mapT (FourierTransform.fourierₗ ℂ 𝓢'(𝔼, ℂ))

/-- `F⁻¹` on the extensions, coordinatewise. -/
def fourierInvT : CliffordTempered m →ₗ[ℂ] CliffordTempered m :=
  mapT (FourierTransform.fourierInvₗ ℂ 𝓢'(𝔼, ℂ))

/-- `xⱼ` on the extensions. -/
def coordMulT (j : Fin m) : CliffordTempered m →ₗ[ℂ] CliffordTempered m :=
  mapT (innerCoordMul 𝔼 (EuclideanSpace.single j (1 : ℝ))).toLinearMap

/-- `∂ⱼ` on the extensions. -/
def coordDerivT (j : Fin m) : CliffordTempered m →ₗ[ℂ] CliffordTempered m :=
  mapT (LineDeriv.lineDerivOpCLM ℂ 𝓢'(𝔼, ℂ) (EuclideanSpace.single j (1 : ℝ))).toLinearMap

@[simp] theorem fourierT_apply (A : CliffordTempered m) (ℓ : Module.Dual ℂ (ComplexClifford m)) :
    fourierT A ℓ = 𝓕 (A ℓ) := rfl

@[simp] theorem fourierInvT_apply (A : CliffordTempered m)
    (ℓ : Module.Dual ℂ (ComplexClifford m)) : fourierInvT A ℓ = 𝓕⁻ (A ℓ) := rfl

@[simp] theorem coordMulT_apply (j : Fin m) (A : CliffordTempered m)
    (ℓ : Module.Dual ℂ (ComplexClifford m)) :
    coordMulT j A ℓ = innerCoordMul 𝔼 (EuclideanSpace.single j (1 : ℝ)) (A ℓ) := rfl

@[simp] theorem coordDerivT_apply (j : Fin m) (A : CliffordTempered m)
    (ℓ : Module.Dual ℂ (ComplexClifford m)) :
    coordDerivT j A ℓ = ∂_{EuclideanSpace.single j (1 : ℝ)} (A ℓ) := rfl

/-- `ℓ ↦ ℓ ∘ (a·)`. -/
def dualMulLeft (a : ComplexClifford m) :
    Module.Dual ℂ (ComplexClifford m) →ₗ[ℂ] Module.Dual ℂ (ComplexClifford m) where
  toFun ℓ := ℓ ∘ₗ LinearMap.mulLeft ℂ a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `ℓ ↦ ℓ ∘ (·a)`. -/
def dualMulRight (a : ComplexClifford m) :
    Module.Dual ℂ (ComplexClifford m) →ₗ[ℂ] Module.Dual ℂ (ComplexClifford m) where
  toFun ℓ := ℓ ∘ₗ LinearMap.mulRight ℂ a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Left multiplication by a constant on the extensions, `ℓ(aA) = (ℓ ∘ (a·))(A)`. -/
def lmulT (a : ComplexClifford m) : CliffordTempered m →ₗ[ℂ] CliffordTempered m where
  toFun A := A ∘ₗ dualMulLeft a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Right multiplication by a constant on the extensions. -/
def rmulT (a : ComplexClifford m) : CliffordTempered m →ₗ[ℂ] CliffordTempered m where
  toFun A := A ∘ₗ dualMulRight a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pairT_lmulT (a : ComplexClifford m) (A : CliffordTempered m) (ψ : 𝓢(𝔼, ℂ)) :
    pairT (lmulT a A) ψ = a * pairT A ψ :=
  complexClifford_ext_dual fun ℓ => by
    rw [dual_pairT]
    change A (ℓ ∘ₗ LinearMap.mulLeft ℂ a) ψ = _
    rw [← dual_pairT]; rfl

theorem pairT_rmulT (a : ComplexClifford m) (A : CliffordTempered m) (ψ : 𝓢(𝔼, ℂ)) :
    pairT (rmulT a A) ψ = pairT A ψ * a :=
  complexClifford_ext_dual fun ℓ => by
    rw [dual_pairT]
    change A (ℓ ∘ₗ LinearMap.mulRight ℂ a) ψ = _
    rw [← dual_pairT]; rfl

/-! ## The restriction commutes with the operations -/

theorem restrictT_coordMulT (j : Fin m) (A : CliffordTempered m) :
    restrictT (coordMulT j A) = coordMulD j (restrictT A) := by
  ext φ
  refine complexClifford_ext_dual fun ℓ => ?_
  rw [coordMulD_apply, dual_restrictT_apply, dual_restrictT_apply, coordMulT_apply,
    innerCoordMul_apply, testSchwartz_testCoordMul]

theorem restrictT_coordDerivT (j : Fin m) (A : CliffordTempered m) :
    restrictT (coordDerivT j A) = coordDerivD j (restrictT A) := by
  ext φ
  refine complexClifford_ext_dual fun ℓ => ?_
  rw [coordDerivD_apply, map_neg, dual_restrictT_apply, dual_restrictT_apply, coordDerivT_apply,
    TemperedDistribution.lineDerivOp_apply_apply, testSchwartz_testCoordDeriv, map_neg]

theorem restrictT_lmulT (a : ComplexClifford m) (A : CliffordTempered m) :
    restrictT (lmulT a A) = lmulD a (restrictT A) := by
  ext φ
  rw [lmulD_apply, restrictT_apply, restrictT_apply, pairT_lmulT]

theorem restrictT_rmulT (a : ComplexClifford m) (A : CliffordTempered m) :
    restrictT (rmulT a A) = rmulD a (restrictT A) := by
  ext φ
  rw [rmulD_apply, restrictT_apply, restrictT_apply, pairT_rmulT]

/-! ## The Fourier symbols of `xⱼ`, `∂ⱼ` on the extensions -/

theorem fourierT_coordDerivT (j : Fin m) (A : CliffordTempered m) :
    fourierT (coordDerivT j A) = (2 * Real.pi * Complex.I) • coordMulT j (fourierT A) := by
  ext ℓ : 1
  simp only [fourierT_apply, coordDerivT_apply, LinearMap.smul_apply, coordMulT_apply]
  exact fourier_lineDerivOp_eq_innerCoordMul _ _

theorem fourierT_coordMulT (j : Fin m) (A : CliffordTempered m) :
    (2 * Real.pi * Complex.I) • fourierT (coordMulT j A) = -coordDerivT j (fourierT A) := by
  ext ℓ : 1
  simp only [fourierT_apply, coordDerivT_apply, LinearMap.smul_apply, coordMulT_apply,
    LinearMap.neg_apply]
  rw [TemperedDistribution.lineDerivOp_fourier_eq, FourierTransform.fourier_smul, neg_smul,
    neg_neg, ← FourierTransform.fourier_smul]

theorem fourierT_lmulT (a : ComplexClifford m) (A : CliffordTempered m) :
    fourierT (lmulT a A) = lmulT a (fourierT A) := rfl

theorem fourierT_rmulT (a : ComplexClifford m) (A : CliffordTempered m) :
    fourierT (rmulT a A) = rmulT a (fourierT A) := rfl

theorem fourierInvT_fourierT (A : CliffordTempered m) : fourierInvT (fourierT A) = A := by
  ext ℓ : 1
  exact FourierTransform.fourierInv_fourier_eq (F := 𝓢'(𝔼, ℂ)) (A ℓ)

theorem fourierT_fourierInvT (A : CliffordTempered m) : fourierT (fourierInvT A) = A := by
  ext ℓ : 1
  exact FourierTransform.fourier_fourierInv_eq (F := 𝓢'(𝔼, ℂ)) (A ℓ)

/-! ## Tempered distributions in `D′(ℝ^m)` and their Fourier transform -/

/-- **`T` is tempered**: it is the restriction of a tempered distribution. -/
def IsTemperedD (T : CliffordDist m) : Prop := ∃ A : CliffordTempered m, restrictT A = T

/-- The (unique) extension of a tempered `T`, `0` otherwise. -/
def extendT (T : CliffordDist m) : CliffordTempered m :=
  open scoped Classical in if h : IsTemperedD T then h.choose else 0

theorem restrictT_extendT {T : CliffordDist m} (h : IsTemperedD T) : restrictT (extendT T) = T := by
  unfold extendT; simp only [h, ↓reduceDIte]; exact h.choose_spec

theorem extendT_restrictT (A : CliffordTempered m) : extendT (restrictT A) = A :=
  restrictT_injective (restrictT_extendT ⟨A, rfl⟩)

theorem isTemperedD_restrictT (A : CliffordTempered m) : IsTemperedD (restrictT A) := ⟨A, rfl⟩

/-- **The Fourier transform of a tempered distribution** `T`, `⟨F[T], φ⟩ = ⟨T, F[φ]⟩` through the
extension. -/
def fourierD (T : CliffordDist m) : CliffordDist m := restrictT (fourierT (extendT T))

/-- The inverse Fourier transform of a tempered distribution. -/
def fourierInvD (T : CliffordDist m) : CliffordDist m := restrictT (fourierInvT (extendT T))

theorem fourierD_restrictT (A : CliffordTempered m) :
    fourierD (restrictT A) = restrictT (fourierT A) := by
  rw [fourierD, extendT_restrictT]

theorem fourierInvD_restrictT (A : CliffordTempered m) :
    fourierInvD (restrictT A) = restrictT (fourierInvT A) := by
  rw [fourierInvD, extendT_restrictT]

theorem IsTemperedD.fourierD {T : CliffordDist m} (_h : IsTemperedD T) :
    IsTemperedD (fourierD T) := isTemperedD_restrictT _

theorem IsTemperedD.fourierInvD {T : CliffordDist m} (_h : IsTemperedD T) :
    IsTemperedD (fourierInvD T) := isTemperedD_restrictT _

theorem fourierInvD_fourierD {T : CliffordDist m} (h : IsTemperedD T) :
    fourierInvD (fourierD T) = T := by
  obtain ⟨A, rfl⟩ := h
  rw [fourierD_restrictT, fourierInvD_restrictT, fourierInvT_fourierT]

theorem fourierD_fourierInvD {T : CliffordDist m} (h : IsTemperedD T) :
    fourierD (fourierInvD T) = T := by
  obtain ⟨A, rfl⟩ := h
  rw [fourierInvD_restrictT, fourierD_restrictT, fourierT_fourierInvT]

theorem IsTemperedD.add {S T : CliffordDist m} (hS : IsTemperedD S) (hT : IsTemperedD T) :
    IsTemperedD (S + T) := by
  obtain ⟨A, rfl⟩ := hS; obtain ⟨B, rfl⟩ := hT
  exact ⟨A + B, map_add _ _ _⟩

theorem IsTemperedD.smul {T : CliffordDist m} (hT : IsTemperedD T) (c : ℂ) :
    IsTemperedD (c • T) := by
  obtain ⟨A, rfl⟩ := hT
  exact ⟨c • A, map_smul _ _ _⟩

theorem IsTemperedD.neg {T : CliffordDist m} (hT : IsTemperedD T) : IsTemperedD (-T) := by
  simpa using hT.smul (-1)

theorem IsTemperedD.sub {S T : CliffordDist m} (hS : IsTemperedD S) (hT : IsTemperedD T) :
    IsTemperedD (S - T) := by
  rw [sub_eq_add_neg]; exact hS.add hT.neg

theorem isTemperedD_zero : IsTemperedD (0 : CliffordDist m) := ⟨0, map_zero _⟩

theorem IsTemperedD.sum {ι : Type*} (s : Finset ι) {T : ι → CliffordDist m}
    (h : ∀ i ∈ s, IsTemperedD (T i)) : IsTemperedD (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isTemperedD_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem fourierD_add {S T : CliffordDist m} (hS : IsTemperedD S) (hT : IsTemperedD T) :
    fourierD (S + T) = fourierD S + fourierD T := by
  obtain ⟨A, rfl⟩ := hS; obtain ⟨B, rfl⟩ := hT
  rw [← map_add, fourierD_restrictT, fourierD_restrictT, fourierD_restrictT, map_add, map_add]

theorem fourierD_smul {T : CliffordDist m} (hT : IsTemperedD T) (c : ℂ) :
    fourierD (c • T) = c • fourierD T := by
  obtain ⟨A, rfl⟩ := hT
  rw [← map_smul, fourierD_restrictT, fourierD_restrictT, map_smul, map_smul]

theorem fourierD_neg {T : CliffordDist m} (hT : IsTemperedD T) : fourierD (-T) = -fourierD T := by
  simpa using fourierD_smul hT (-1)

theorem fourierD_sub {S T : CliffordDist m} (hS : IsTemperedD S) (hT : IsTemperedD T) :
    fourierD (S - T) = fourierD S - fourierD T := by
  rw [sub_eq_add_neg, fourierD_add hS hT.neg, fourierD_neg hT, sub_eq_add_neg]

theorem fourierD_sum {ι : Type*} (s : Finset ι) {T : ι → CliffordDist m}
    (h : ∀ i ∈ s, IsTemperedD (T i)) : fourierD (∑ i ∈ s, T i) = ∑ i ∈ s, fourierD (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [← map_zero (restrictT (m := m)), fourierD_restrictT, map_zero, map_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      fourierD_add (h a (Finset.mem_insert_self a s))
        (IsTemperedD.sum s fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

/-! ### The operators preserve temperedness -/

theorem IsTemperedD.coordMulD {T : CliffordDist m} (hT : IsTemperedD T) (j : Fin m) :
    IsTemperedD (coordMulD j T) := by
  obtain ⟨A, rfl⟩ := hT; exact ⟨_, restrictT_coordMulT j A⟩

theorem IsTemperedD.coordDerivD {T : CliffordDist m} (hT : IsTemperedD T) (j : Fin m) :
    IsTemperedD (coordDerivD j T) := by
  obtain ⟨A, rfl⟩ := hT; exact ⟨_, restrictT_coordDerivT j A⟩

theorem IsTemperedD.lmulD {T : CliffordDist m} (hT : IsTemperedD T) (a : ComplexClifford m) :
    IsTemperedD (lmulD a T) := by
  obtain ⟨A, rfl⟩ := hT; exact ⟨_, restrictT_lmulT a A⟩

theorem IsTemperedD.rmulD {T : CliffordDist m} (hT : IsTemperedD T) (a : ComplexClifford m) :
    IsTemperedD (rmulD a T) := by
  obtain ⟨A, rfl⟩ := hT; exact ⟨_, restrictT_rmulT a A⟩

theorem IsTemperedD.vecMulD {T : CliffordDist m} (hT : IsTemperedD T) :
    IsTemperedD (CliffordAnalysis.vecMulD T) := by
  rw [vecMulD_apply]; exact IsTemperedD.sum _ fun j _ => (hT.coordMulD j).lmulD _

theorem IsTemperedD.diracD {T : CliffordDist m} (hT : IsTemperedD T) :
    IsTemperedD (CliffordAnalysis.diracD T) := by
  rw [diracD_apply]; exact IsTemperedD.sum _ fun j _ => (hT.coordDerivD j).lmulD _

theorem IsTemperedD.eulerD {T : CliffordDist m} (hT : IsTemperedD T) :
    IsTemperedD (CliffordAnalysis.eulerD T) := by
  rw [eulerD_apply]; exact IsTemperedD.sum _ fun j _ => (hT.coordDerivD j).coordMulD j

theorem IsTemperedD.angMomD {T : CliffordDist m} (hT : IsTemperedD T) (j k : Fin m) :
    IsTemperedD (CliffordAnalysis.angMomD j k T) :=
  ((hT.coordDerivD k).coordMulD j).sub ((hT.coordDerivD j).coordMulD k)

theorem IsTemperedD.gammaD {T : CliffordDist m} (hT : IsTemperedD T) :
    IsTemperedD (CliffordAnalysis.gammaD T) := by
  rw [gammaD_apply]; exact (IsTemperedD.sum _ fun p _ => (hT.angMomD _ _).lmulD _).neg

theorem IsTemperedD.lapD {T : CliffordDist m} (hT : IsTemperedD T) :
    IsTemperedD (CliffordAnalysis.lapD T) := by
  rw [lapD_apply]; exact IsTemperedD.sum _ fun j _ => (hT.coordDerivD j).coordDerivD j

theorem IsTemperedD.normSqMulD {T : CliffordDist m} (hT : IsTemperedD T) :
    IsTemperedD (CliffordAnalysis.normSqMulD T) := by
  rw [normSqMulD_apply]; exact IsTemperedD.sum _ fun j _ => (hT.coordMulD j).coordMulD j

/-! ### The Fourier symbols on tempered distributions -/

/-- **`F[∂ⱼT] = 2πi yⱼ F[T]`** [Bra24b, (3)], for tempered `T`. -/
theorem fourierD_coordDerivD {T : CliffordDist m} (hT : IsTemperedD T) (j : Fin m) :
    fourierD (coordDerivD j T) = (2 * Real.pi * Complex.I) • coordMulD j (fourierD T) := by
  obtain ⟨A, rfl⟩ := hT
  rw [← restrictT_coordDerivT, fourierD_restrictT, fourierD_restrictT, fourierT_coordDerivT,
    map_smul, restrictT_coordMulT]

/-- **`F[xⱼT] = −(1/2πi) ∂ⱼF[T]`** [Bra24b, (4)], for tempered `T`. -/
theorem fourierD_coordMulD {T : CliffordDist m} (hT : IsTemperedD T) (j : Fin m) :
    fourierD (coordMulD j T) = -(1 / (2 * Real.pi * Complex.I)) • coordDerivD j (fourierD T) := by
  obtain ⟨A, rfl⟩ := hT
  have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [← restrictT_coordMulT, fourierD_restrictT, fourierD_restrictT, ← restrictT_coordDerivT,
    ← map_smul]
  congr 1
  rw [neg_smul, ← smul_neg, ← fourierT_coordMulT, smul_smul, one_div, inv_mul_cancel₀ h2, one_smul]

theorem fourierD_lmulD {T : CliffordDist m} (hT : IsTemperedD T) (a : ComplexClifford m) :
    fourierD (lmulD a T) = lmulD a (fourierD T) := by
  obtain ⟨A, rfl⟩ := hT
  rw [← restrictT_lmulT, fourierD_restrictT, fourierD_restrictT, fourierT_lmulT, restrictT_lmulT]

theorem fourierD_rmulD {T : CliffordDist m} (hT : IsTemperedD T) (a : ComplexClifford m) :
    fourierD (rmulD a T) = rmulD a (fourierD T) := by
  obtain ⟨A, rfl⟩ := hT
  rw [← restrictT_rmulT, fourierD_restrictT, fourierD_restrictT, fourierT_rmulT, restrictT_rmulT]

theorem IsTemperedD.lapBeltramiD {T : CliffordDist m} (hT : IsTemperedD T) :
    IsTemperedD (CliffordAnalysis.lapBeltramiD T) := by
  rw [lapBeltramiD_apply]; exact (hT.gammaD.smul _).sub hT.gammaD.gammaD

theorem IsTemperedD.zStarD {T : CliffordDist m} (hT : IsTemperedD T) :
    IsTemperedD (CliffordAnalysis.zStarD T) := by
  rw [zStarD_apply]; exact ((hT.gammaD.gammaD.neg).add (hT.gammaD.smul _)).sub (hT.smul _)

theorem IsTemperedD.angOmegaD {T : CliffordDist m} (hT : IsTemperedD T) :
    IsTemperedD (CliffordAnalysis.angOmegaD T) := by
  rw [angOmegaD_apply]; exact hT.gammaD.sub (hT.smul _)

/-- **[Bra24b, (5)]: `F[∂T] = 2πi y F[T]`**, for tempered `T`. -/
theorem fourierD_diracD {T : CliffordDist m} (hT : IsTemperedD T) :
    fourierD (diracD T) = (2 * Real.pi * Complex.I) • vecMulD (fourierD T) := by
  rw [diracD_apply, fourierD_sum _ fun j _ => (hT.coordDerivD j).lmulD _, vecMulD_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fourierD_lmulD (hT.coordDerivD j), fourierD_coordDerivD hT, map_smul]

/-- **[Bra24b, (6)]: `F[xT] = −(1/2πi) ∂F[T]`**, for tempered `T`. -/
theorem fourierD_vecMulD {T : CliffordDist m} (hT : IsTemperedD T) :
    fourierD (vecMulD T) = -(1 / (2 * Real.pi * Complex.I)) • diracD (fourierD T) := by
  rw [vecMulD_apply, fourierD_sum _ fun j _ => (hT.coordMulD j).lmulD _, diracD_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fourierD_lmulD (hT.coordMulD j), fourierD_coordMulD hT, map_smul]

/-- `F[xⱼ∂ₖT] = −(xₖ∂ⱼ + δⱼₖ)F[T]`. -/
theorem fourierD_coordMulD_coordDerivD {T : CliffordDist m} (hT : IsTemperedD T) (j k : Fin m) :
    fourierD (coordMulD j (coordDerivD k T)) =
      -(coordMulD k (coordDerivD j (fourierD T)) + if k = j then fourierD T else 0) := by
  rw [fourierD_coordMulD (hT.coordDerivD k), fourierD_coordDerivD hT, map_smul, smul_smul,
    coordDerivD_coordMulD, neg_mul, one_div, inv_mul_cancel₀ Complex.two_pi_I_ne_zero, neg_smul, one_smul]

/-- **[Bra24b, §2 (i)]: `F[ET] = −(E + m)F[T]`**, for tempered `T`. -/
theorem fourierD_eulerD {T : CliffordDist m} (hT : IsTemperedD T) :
    fourierD (eulerD T) = -(eulerD (fourierD T) + (m : ℂ) • fourierD T) := by
  rw [eulerD_apply, fourierD_sum _ fun j _ => (hT.coordDerivD j).coordMulD j, eulerD_apply]
  simp only [fourierD_coordMulD_coordDerivD hT, ↓reduceIte]
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]

/-- `F[L_{jk}T] = L_{jk}F[T]` for the angular momentum `L_{jk} = xⱼ∂ₖ − xₖ∂ⱼ`. -/
theorem fourierD_angMomD {T : CliffordDist m} (hT : IsTemperedD T) (j k : Fin m) :
    fourierD (angMomD j k T) = angMomD j k (fourierD T) := by
  simp only [angMomD, LinearMap.sub_apply, LinearMap.comp_apply]
  rw [fourierD_sub ((hT.coordDerivD k).coordMulD j) ((hT.coordDerivD j).coordMulD k),
    fourierD_coordMulD_coordDerivD hT, fourierD_coordMulD_coordDerivD hT]
  by_cases h : k = j
  · subst h; simp
  · simp only [h, Ne.symm h, ↓reduceIte]; abel

/-- **[Bra24b, §2 (ii)]: `F[ΓT] = ΓF[T]`**, for tempered `T`. -/
theorem fourierD_gammaD {T : CliffordDist m} (hT : IsTemperedD T) :
    fourierD (gammaD T) = gammaD (fourierD T) := by
  rw [gammaD_apply, fourierD_neg (IsTemperedD.sum _ fun p _ => (hT.angMomD _ _).lmulD _),
    fourierD_sum _ fun p _ => (hT.angMomD _ _).lmulD _, gammaD_apply]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [fourierD_lmulD (hT.angMomD _ _), fourierD_angMomD hT]

/-- **[Bra24b, §2 (iii)]: `F[ΔT] = −4π²r²F[T]`**, for tempered `T`. -/
theorem fourierD_lapD {T : CliffordDist m} (hT : IsTemperedD T) :
    fourierD (lapD T) = (-(4 * (Real.pi : ℂ) ^ 2)) • normSqMulD (fourierD T) := by
  rw [lapD_apply, fourierD_sum _ fun j _ => (hT.coordDerivD j).coordDerivD j, normSqMulD_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fourierD_coordDerivD (hT.coordDerivD j), fourierD_coordDerivD hT, map_smul, smul_smul]
  congr 1
  ring_nf; rw [Complex.I_sq]; ring

/-- **`F[r²T] = −(1/4π²)ΔF[T]`**, for tempered `T`. -/
theorem fourierD_normSqMulD {T : CliffordDist m} (hT : IsTemperedD T) :
    fourierD (normSqMulD T) = (-(1 / (4 * (Real.pi : ℂ) ^ 2))) • lapD (fourierD T) := by
  rw [normSqMulD_apply, fourierD_sum _ fun j _ => (hT.coordMulD j).coordMulD j, lapD_apply,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fourierD_coordMulD (hT.coordMulD j), fourierD_coordMulD hT, map_smul, smul_smul]
  congr 1
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
  ring_nf; rw [Complex.I_sq]; ring

/-- **[Bra24b, §2 (iv)]: `F[Δ*T] = Δ*F[T]`** for the Laplace–Beltrami operator, tempered `T`. -/
theorem fourierD_lapBeltramiD {T : CliffordDist m} (hT : IsTemperedD T) :
    fourierD (lapBeltramiD T) = lapBeltramiD (fourierD T) := by
  rw [lapBeltramiD_apply, lapBeltramiD_apply, fourierD_sub (hT.gammaD.smul _) hT.gammaD.gammaD,
    fourierD_smul hT.gammaD, fourierD_gammaD hT, fourierD_gammaD hT.gammaD, fourierD_gammaD hT]

/-- `F[Z*T] = Z*F[T]`, `Z* = −Γ² + mΓ − (m − 1)`, for tempered `T`. -/
theorem fourierD_zStarD {T : CliffordDist m} (hT : IsTemperedD T) :
    fourierD (zStarD T) = zStarD (fourierD T) := by
  rw [zStarD_apply, zStarD_apply, fourierD_sub ((hT.gammaD.gammaD.neg).add (hT.gammaD.smul _))
    (hT.smul _), fourierD_add hT.gammaD.gammaD.neg (hT.gammaD.smul _),
    fourierD_neg hT.gammaD.gammaD,
    fourierD_smul hT.gammaD, fourierD_smul hT, fourierD_gammaD hT.gammaD, fourierD_gammaD hT]

/-- `F[∂_ωωT] = ∂_ωωF[T]`, `∂_ωω = Γ − (m − 1)`, for tempered `T`. -/
theorem fourierD_angOmegaD {T : CliffordDist m} (hT : IsTemperedD T) :
    fourierD (angOmegaD T) = angOmegaD (fourierD T) := by
  rw [angOmegaD_apply, angOmegaD_apply, fourierD_sub hT.gammaD (hT.smul _), fourierD_smul hT,
    fourierD_gammaD hT]

/-! ## Tempered signumdistributions and the signumFourier transform -/

/-- **[Bra24b, Definition 4]**: the signumdistribution `ˢU` is tempered when its associated
distribution `ˢU^∧ = (−ω)ˢU` is. -/
def IsTemperedS (U : CliffordSignum m) : Prop := IsTemperedD (wedge U)

/-- **The signumFourier transform** [Bra24b, Definition 3]: `G[ˢU] = ξF[(−ω)ˢU]`. -/
def signumFourierD (U : CliffordSignum m) : CliffordSignum m := vee (fourierD (wedge U))

/-- **[Bra24b, Definition 3]**: `G[ωT] = ξF[T]`. -/
theorem signumFourierD_vee (T : CliffordDist m) : signumFourierD (vee T) = vee (fourierD T) := by
  rw [signumFourierD, wedge_vee]

theorem isTemperedS_vee {T : CliffordDist m} (hT : IsTemperedD T) : IsTemperedS (vee T) := by
  rw [IsTemperedS, wedge_vee]; exact hT

/-- **[Bra24b, Proposition 7]**: if `L` has Fourier symbol `L̃` on tempered distributions, its
signum-partner `L^∨ = ωL(−ω)` has signumFourier symbol `L̃^∨ = ξL̃(−ξ)`:
`G[L^∨ˢU] = L̃^∨G[ˢU]`. -/
theorem signumFourierD_signumPartner {L L' : CliffordDist m →ₗ[ℂ] CliffordDist m}
    (h : ∀ T, IsTemperedD T → fourierD (L T) = L' (fourierD T)) {U : CliffordSignum m}
    (hU : IsTemperedS U) :
    signumFourierD (signumPartner L U) = signumPartner L' (signumFourierD U) := by
  rw [signumPartner_apply, signumFourierD_vee, h _ hU, signumFourierD, signumPartner_apply,
    wedge_vee]

/-! ## The flip operator `R` and `F⁻¹ = RF = FR` -/

/-- `R` on the extensions, coordinatewise. -/
def reflectT : CliffordTempered m →ₗ[ℂ] CliffordTempered m := mapT (temperedReflect 𝔼).toLinearMap

theorem pairT_reflectT (A : CliffordTempered m) (ψ : 𝓢(𝔼, ℂ)) :
    pairT (reflectT A) ψ = pairT A (schwartzFlip 𝔼 ψ) :=
  complexClifford_ext_dual fun ℓ => by
    rw [dual_pairT, dual_pairT]; rfl

/-- **The flip operator** `R[T](x) = T(−x)` on tempered distributions, through the extension. -/
def reflectD (T : CliffordDist m) : CliffordDist m := restrictT (reflectT (extendT T))

theorem reflectD_restrictT (A : CliffordTempered m) :
    reflectD (restrictT A) = restrictT (reflectT A) := by
  rw [reflectD, extendT_restrictT]

theorem IsTemperedD.reflectD {T : CliffordDist m} (_hT : IsTemperedD T) :
    IsTemperedD (CliffordAnalysis.reflectD T) := isTemperedD_restrictT _

/-- The reflected test function `φ(−·)`. -/
def testReflect (φ : 𝓓(euclideanOpens m, ℝ)) : 𝓓(euclideanOpens m, ℝ) :=
  testOfFun (φ.contDiff.comp contDiff_neg)
    (φ.hasCompactSupport.comp_homeomorph (Homeomorph.neg (EuclideanPoint m)))

theorem testSchwartz_testReflect (φ : 𝓓(euclideanOpens m, ℝ)) :
    testSchwartz (testReflect φ).contDiff (testReflect φ).hasCompactSupport =
      schwartzFlip 𝔼 (testSchwartz φ.contDiff φ.hasCompactSupport) := by
  ext x
  rw [schwartzFlip_apply, testSchwartz_apply, testSchwartz_apply,
    ContinuousLinearEquiv.map_neg]
  rfl

/-- **[Bra24b, p. 7]: `⟨RT, φ⟩ = ⟨T, φ(−·)⟩`** for tempered `T`. -/
theorem reflectD_apply {T : CliffordDist m} (hT : IsTemperedD T) (φ : 𝓓(euclideanOpens m, ℝ)) :
    reflectD T φ = T (testReflect φ) := by
  obtain ⟨A, rfl⟩ := hT
  rw [reflectD_restrictT, restrictT_apply, pairT_reflectT, restrictT_apply,
    testSchwartz_testReflect]

/-- **[Bra24b, p. 7]: `F⁻¹ = RF = FR`** on tempered distributions. -/
theorem fourierInvD_eq_reflectD_fourierD {T : CliffordDist m} (hT : IsTemperedD T) :
    fourierInvD T = reflectD (fourierD T) ∧ fourierInvD T = fourierD (reflectD T) := by
  obtain ⟨A, rfl⟩ := hT
  rw [fourierInvD_restrictT, fourierD_restrictT, reflectD_restrictT, reflectD_restrictT,
    fourierD_restrictT]
  refine ⟨congrArg restrictT ?_, congrArg restrictT ?_⟩ <;> ext ℓ : 1
  · exact fourierInv_eq_temperedReflect_fourier (A ℓ)
  · exact fourierInv_eq_fourier_temperedReflect (A ℓ)

end CliffordAnalysis
