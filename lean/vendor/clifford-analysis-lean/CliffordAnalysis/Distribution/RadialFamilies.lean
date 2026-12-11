/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.ComplexCliffordDistribution
public import ClassicalAnalysis.RadialDistribution.FinitePartRadialComplex

/-!
# The distributions `T_λ`, `U_λ` with values in `ℂ ⊗ ℝ_{0,m}`, and the cartesian operators on them

[Bra24a, Definition 1, §§8.1–8.4]. For `λ ∈ ℂ`, `T_λ = Fp r^λ` (scalar) and `U_λ = ω Fp r^λ`
(vector) are the distributions `distT λ`, `distU λ` of `CliffordDist m`, through the spherical means
and the complex finite part of `ClassicalAnalysis/RadialDistribution/FinitePartRadialComplex.lean`:

* `scalarD` — a complex-valued functional read as a scalar distribution; scalar distributions
  commute with Clifford constants (`lmulD_scalarD`) and stay scalar under `xⱼ`, `∂ⱼ`;
* `distT`, `distU` — `⟨T_λ, φ⟩ = a_m⟨Fp r₊^{λ+m−1}, Σ⁰[φ]⟩`, `⟨U_λ, φ⟩ = a_m⟨Fp r₊^{λ+m−1}, Σ¹[φ]⟩`;
* the four primitive facts, for every `λ ∈ ℂ`: `distU_eq_sum` — `U_λ = ∑ₖ (xₖT_{λ−1}) eₖ`;
  `normSqMulD_distT` — `r²T_λ = T_{λ+2}`; `angMomD_distT` — `(xⱼ∂ₖ − xₖ∂ⱼ)T_λ = 0`;
  `coordDerivD_distT`, `coordDerivD_distT_exceptional` — `∂ⱼT_λ = λxⱼT_{λ−2}` off
  `λ = −m − 2l`, and `∂ⱼT_{−m−2l} = −(m + 2l)xⱼT_{−m−2l−2} − a_m/C(m, l) ∂ⱼΔˡδ`;
* `cmlCoeff` — `C(m, l) = 2^{2l+1} l! Γ(m/2 + l + 1)/Γ(m/2)` (with `a_m` = `sphereArea m` of
  `ClassicalAnalysis/Sphere/Polar.lean`);
* from these, by the algebra of `Distribution/ComplexCliffordDistribution.lean`, the formulas of §§8.1–8.4,
  with the `ℓ = 0` cases (11), (17) of (9), (15) as `diracD_distT_neg`, `lapD_distT_neg`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Distributions ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-! ## Linearity of the spherical means and of `T_λ`, `U_λ` -/

theorem sphereIntegralRadial_add {φ ψ : EuclideanPoint m → ℝ} (hφ : Continuous φ)
    (hψ : Continuous ψ) (r : ℝ) :
    sphereIntegralRadial m (fun x => φ x + ψ x) r =
      sphereIntegralRadial m φ r + sphereIntegralRadial m ψ r := by
  simp only [sphereIntegralRadial]
  exact integral_add (integrable_sphereMeasure_of_continuous (by fun_prop))
    (integrable_sphereMeasure_of_continuous (by fun_prop))

theorem sphereIntegralRadial_const_mul (c : ℝ) (φ : EuclideanPoint m → ℝ) (r : ℝ) :
    sphereIntegralRadial m (fun x => c * φ x) r = c * sphereIntegralRadial m φ r := by
  simp only [sphereIntegralRadial]
  exact integral_const_mul c _

theorem sphereIntegralRadialCoord_add {φ ψ : EuclideanPoint m → ℝ} (hφ : Continuous φ)
    (hψ : Continuous ψ) (j : Fin m) (r : ℝ) :
    sphereIntegralRadialCoord m j (fun x => φ x + ψ x) r =
      sphereIntegralRadialCoord m j φ r + sphereIntegralRadialCoord m j ψ r := by
  simp only [sphereIntegralRadialCoord, mul_add]
  exact integral_add (integrable_sphereMeasure_of_continuous (by fun_prop))
    (integrable_sphereMeasure_of_continuous (by fun_prop))

theorem sphereIntegralRadialCoord_const_mul (c : ℝ) (φ : EuclideanPoint m → ℝ) (j : Fin m)
    (r : ℝ) :
    sphereIntegralRadialCoord m j (fun x => c * φ x) r = c * sphereIntegralRadialCoord m j φ r := by
  simp only [sphereIntegralRadialCoord]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only; ring

variable (m) in
/-- `φ ↦ ⟨T_λ, φ⟩` on test functions. -/
def tFunctional (s : ℂ) : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℂ where
  toFun φ := radialFamilyT m s φ
  map_add' φ ψ := by
    rw [radialFamilyT, radialFamilyT, radialFamilyT, ← finitePartComplex_add
      (contDiff_sphereIntegralRadial φ.contDiff) (hasCompactSupport_sphereIntegralRadial
        φ.hasCompactSupport) (contDiff_sphereIntegralRadial ψ.contDiff)
      (hasCompactSupport_sphereIntegralRadial ψ.hasCompactSupport)]
    congr 1
    funext r
    exact sphereIntegralRadial_add φ.continuous ψ.continuous r
  map_smul' c φ := by
    rw [RingHom.id_apply, Complex.real_smul, radialFamilyT, radialFamilyT,
      ← finitePartComplex_const_mul (contDiff_sphereIntegralRadial φ.contDiff)
        (hasCompactSupport_sphereIntegralRadial φ.hasCompactSupport)]
    congr 1
    funext r
    exact sphereIntegralRadial_const_mul c φ r

variable (m) in
/-- `φ ↦ ⟨U_λ, φ⟩ⱼ` on test functions. -/
def uFunctional (j : Fin m) (s : ℂ) : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℂ where
  toFun φ := radialFamilyU m j s φ
  map_add' φ ψ := by
    rw [radialFamilyU, radialFamilyU, radialFamilyU, ← finitePartComplex_add
      (contDiff_sphereIntegralRadialCoord φ.contDiff j) (hasCompactSupport_sphereIntegralRadialCoord
        φ.hasCompactSupport j) (contDiff_sphereIntegralRadialCoord ψ.contDiff j)
      (hasCompactSupport_sphereIntegralRadialCoord ψ.hasCompactSupport j)]
    congr 1
    funext r
    exact sphereIntegralRadialCoord_add φ.continuous ψ.continuous j r
  map_smul' c φ := by
    rw [RingHom.id_apply, Complex.real_smul, radialFamilyU, radialFamilyU,
      ← finitePartComplex_const_mul (contDiff_sphereIntegralRadialCoord φ.contDiff j)
        (hasCompactSupport_sphereIntegralRadialCoord φ.hasCompactSupport j)]
    congr 1
    funext r
    exact sphereIntegralRadialCoord_const_mul c φ j r

@[simp] theorem tFunctional_apply (s : ℂ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    tFunctional m s φ = radialFamilyT m s φ := rfl

@[simp] theorem uFunctional_apply (j : Fin m) (s : ℂ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    uFunctional m j s φ = radialFamilyU m j s φ := rfl

/-! ## Scalar distributions -/

/-- **The scalar distribution** of a complex-valued functional `f`: `⟨f, φ⟩ · 1`. -/
def scalarD (f : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℂ) : CliffordDist m where
  toFun φ := f φ • (1 : ComplexClifford m)
  map_add' φ ψ := by simp [add_smul]
  map_smul' c φ := by
    rw [map_smul, RingHom.id_apply, Complex.real_smul, mul_smul]; rfl

@[simp] theorem scalarD_apply (f : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℂ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    scalarD f φ = f φ • (1 : ComplexClifford m) := rfl

theorem coordMulD_scalarD (j : Fin m) (f : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℂ) :
    coordMulD j (scalarD f) = scalarD (f ∘ₗ (testCoordMul m j).toLinearMap) := rfl

theorem coordDerivD_scalarD (j : Fin m) (f : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℂ) :
    coordDerivD j (scalarD f) = scalarD (-(f ∘ₗ (testCoordDeriv m j).toLinearMap)) := by
  ext φ; simp [neg_smul]

/-- Scalar distributions commute with Clifford constants. -/
theorem lmulD_scalarD (a : ComplexClifford m) (f : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℂ) :
    lmulD a (scalarD f) = rmulD a (scalarD f) := by
  ext φ; simp

theorem scalarD_smul (c : ℂ) (f : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℂ) :
    scalarD (c • f) = c • scalarD f := by
  ext φ; simp [smul_smul]

theorem deltaD_eq_scalarD : deltaD m = scalarD
    { toFun := fun φ : 𝓓(euclideanOpens m, ℝ) => ((φ 0 : ℝ) : ℂ)
      map_add' := fun φ ψ => by simp
      map_smul' := fun c φ => by simp } := by
  ext φ; simp

/-! ## `T_λ` and `U_λ` -/

variable (m) in
/-- **`T_λ`** [Bra24a, Definition 1]: `⟨T_λ, φ⟩ = a_m⟨Fp r₊^{λ+m−1}, Σ⁰[φ]⟩`. -/
def distT (s : ℂ) : CliffordDist m := scalarD (tFunctional m s)

variable (m) in
/-- **`U_λ`** [Bra24a, Definition 1]: `⟨U_λ, φ⟩ = a_m⟨Fp r₊^{λ+m−1}, Σ¹[φ]⟩ = ∑ⱼ ⟨U_λ, φ⟩ⱼ eⱼ`. -/
def distU (s : ℂ) : CliffordDist m where
  toFun φ := ∑ j, uFunctional m j s φ • cliffordE j
  map_add' φ ψ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul, map_add]
  map_smul' c φ := by
    rw [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Complex.real_smul, mul_smul]; rfl

theorem distT_apply (s : ℂ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    distT m s φ = radialFamilyT m s φ • (1 : ComplexClifford m) := rfl

theorem distU_apply (s : ℂ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    distU m s φ = ∑ j, radialFamilyU m j s φ • cliffordE j := rfl

/-- **`U_{λ,k} = xₖT_{λ−1}`**: `U_λ = ∑ₖ (xₖT_{λ−1}) eₖ` for every `λ ∈ ℂ`. -/
theorem distU_eq_sum (s : ℂ) :
    distU m s = ∑ k, rmulD (cliffordE k) (coordMulD k (distT m (s - 1))) := by
  ext φ
  simp only [distU_apply, LinearMap.sum_apply, rmulD_apply, coordMulD_apply, distT_apply,
    smul_mul_assoc, one_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coe_testCoordMul]
  have := radialFamilyT_coordMul (m := m) φ.contDiff φ.hasCompactSupport k (s - 1)
  rw [sub_add_cancel] at this
  rw [← this]

/-- **`r²T_λ = T_{λ+2}`** for every `λ ∈ ℂ`. -/
theorem normSqMulD_distT (s : ℂ) : normSqMulD (distT m s) = distT m (s + 2) := by
  ext φ
  simp only [normSqMulD_apply, LinearMap.sum_apply, coordMulD_apply, distT_apply,
    ← Finset.sum_smul]
  congr 1
  have h1 : ∀ k : Fin m, radialFamilyT m s (testCoordMul m k (testCoordMul m k φ)) =
      radialFamilyU m k (s + 1) (fun x => x k * φ x) := fun k => by
    rw [coe_testCoordMul, radialFamilyT_coordMul (testCoordMul m k φ).contDiff
      (testCoordMul m k φ).hasCompactSupport k s, coe_testCoordMul]
  rw [Finset.sum_congr rfl fun k _ => h1 k, sum_radialFamilyU_coordMul φ.contDiff
    φ.hasCompactSupport]
  ring_nf

/-- **`(xⱼ∂ₖ − xₖ∂ⱼ)T_λ = 0`** for every `λ ∈ ℂ`: the spherical mean of an angular derivative
vanishes. -/
theorem angMomD_distT (j k : Fin m) (s : ℂ) : angMomD j k (distT m s) = 0 := by
  ext φ
  simp only [angMomD, LinearMap.sub_apply, LinearMap.comp_apply, coordMulD_apply,
    distT, coordDerivD_scalarD, scalarD_apply, LinearMap.neg_apply,
    LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.zero_apply,
    testCoordDeriv_testCoordMul, map_add]
  have h : tFunctional m s (testCoordMul m j (testCoordDeriv m k φ)) =
      tFunctional m s (testCoordMul m k (testCoordDeriv m j φ)) := by
    simp only [tFunctional_apply, coe_testCoordMul, coe_testCoordDeriv]
    rw [radialFamilyT_coordMul (contDiff_coordDeriv φ.contDiff k)
        (hasCompactSupport_coordDeriv φ.hasCompactSupport k),
      radialFamilyT_coordMul (contDiff_coordDeriv φ.contDiff j)
        (hasCompactSupport_coordDeriv φ.hasCompactSupport j),
      radialFamilyU_coordDeriv_comm φ.contDiff]
  rw [h]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, Ne.symm hjk]

/-! ## The constant `C(m, l)` -/

variable (m) in
/-- **`C(m, l) = 2^{2l+1} l! Γ(m/2 + l + 1)/Γ(m/2)`** [Bra24a, §8.2]. -/
def cmlCoeff (l : ℕ) : ℝ :=
  2 ^ (2 * l + 1) * l.factorial * Real.Gamma (m / 2 + l + 1) / Real.Gamma (m / 2)

theorem cmlCoeff_pos (hm : 0 < m) (l : ℕ) : 0 < cmlCoeff m l := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold cmlCoeff
  have h1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < m / 2 + l + 1 by positivity)
  have h2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < m / 2 by positivity)
  positivity

theorem cmlCoeff_ne_zero (hm : 0 < m) (l : ℕ) : cmlCoeff m l ≠ 0 := (cmlCoeff_pos hm l).ne'

theorem cmlCoeff_zero (hm : 0 < m) : cmlCoeff m 0 = m := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := Real.Gamma_add_one (show (m : ℝ) / 2 ≠ 0 by positivity)
  have h2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < m / 2 by positivity)
  rw [cmlCoeff]
  simp only [Nat.cast_zero, add_zero, mul_zero, zero_add, pow_one, Nat.factorial_zero,
    Nat.cast_one, mul_one, h]
  field_simp

/-- `C(m, l + 1) = 2(l + 1)(m + 2l + 2) C(m, l)`. -/
theorem cmlCoeff_succ (hm : 0 < m) (l : ℕ) :
    cmlCoeff m (l + 1) = 2 * (l + 1) * (m + 2 * l + 2) * cmlCoeff m l := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := Real.Gamma_add_one (show (m : ℝ) / 2 + l + 1 ≠ 0 by positivity)
  have h2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < m / 2 by positivity)
  rw [cmlCoeff, cmlCoeff, Nat.factorial_succ, show ((m : ℝ) / 2 + ((l + 1 : ℕ) : ℝ) + 1) =
    (m / 2 + l + 1) + 1 by push_cast; ring, h]
  push_cast
  field_simp
  ring

/-- `C(m, l) = 2ˡ l! m(m + 2)⋯(m + 2l)` [Bra24a, §8.2]. -/
theorem cmlCoeff_eq_prod (hm : 0 < m) (l : ℕ) :
    cmlCoeff m l = 2 ^ l * l.factorial * ∏ i ∈ Finset.range (l + 1), ((m : ℝ) + 2 * i) := by
  induction l with
  | zero => simp [cmlCoeff_zero hm]
  | succ l ih =>
    rw [cmlCoeff_succ hm, ih, Finset.prod_range_succ (fun i : ℕ => ((m : ℝ) + 2 * i)) (l + 1),
      Nat.factorial_succ]
    push_cast
    ring

/-- `2(l + 1)C̃(l + 1) = a_m/C(m, l)`. -/
theorem two_mul_succ_radialResidueCoeff (hm : 0 < m) (l : ℕ) :
    2 * ((l : ℝ) + 1) * radialResidueCoeff m (l + 1) = sphereArea m / cmlCoeff m l := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < m / 2 + l + 1 by positivity)
  have h2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < m / 2 by positivity)
  rw [radialResidueCoeff, sphericalMeanCoeff, sphereArea, cmlCoeff, Nat.factorial_succ,
    show ((m : ℝ) / 2 + ((l + 1 : ℕ) : ℝ)) = m / 2 + l + 1 by push_cast; ring]
  have : ((2 * (l + 1)).factorial : ℝ) ≠ 0 := by positivity
  have : (l.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- `C̃(l) = (m + 2l)a_m/C(m, l)`. -/
theorem radialResidueCoeff_eq_cmlCoeff (hm : 0 < m) (l : ℕ) :
    radialResidueCoeff m l = (m + 2 * l) * sphereArea m / cmlCoeff m l := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := Real.Gamma_add_one (show (m : ℝ) / 2 + l ≠ 0 by positivity)
  have h1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < m / 2 + l by positivity)
  have h2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < m / 2 by positivity)
  rw [radialResidueCoeff, sphericalMeanCoeff, sphereArea, cmlCoeff, h]
  have : ((2 * l).factorial : ℝ) ≠ 0 := by positivity
  have : (l.factorial : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-! ## `xT_λ = U_{λ+1}`, `xU_λ = −T_{λ+1}` and `∂T_λ`, `∂U_λ` -/

theorem sum_smul_cliffordE_mul_symm {c : Fin m → Fin m → ℂ} (hc : ∀ j k, c j k = c k j) :
    ∑ j, ∑ k, c j k • (cliffordE j * cliffordE k) = -(∑ j, c j j) • (1 : ComplexClifford m) := by
  have h := sum_cliffordE_mul_symm (m := m) (a := fun j k => c j k • (1 : ComplexClifford m))
    (fun j k => by rw [hc])
  simp only [mul_smul_comm, mul_one] at h
  rw [h, neg_smul, Finset.sum_smul]

/-- **[Bra24a, (6)]**: `xT_λ = U_{λ+1}` for every `λ ∈ ℂ`. -/
theorem vecMulD_distT (s : ℂ) : vecMulD (distT m s) = distU m (s + 1) := by
  ext φ
  simp only [vecMulD_apply, LinearMap.sum_apply, lmulD_apply, coordMulD_apply, distT_apply,
    distU_apply, mul_smul_comm, mul_one, coe_testCoordMul]
  exact Finset.sum_congr rfl fun j _ => by
    rw [radialFamilyT_coordMul φ.contDiff φ.hasCompactSupport]

/-- **[Bra24a, (6)]**: `xU_λ = −T_{λ+1}` for every `λ ∈ ℂ`. -/
theorem vecMulD_distU (s : ℂ) : vecMulD (distU m s) = -distT m (s + 1) := by
  ext φ
  simp only [vecMulD_apply, LinearMap.sum_apply, lmulD_apply, coordMulD_apply, distU_apply,
    Finset.mul_sum, mul_smul_comm, LinearMap.neg_apply, distT_apply,
    coe_testCoordMul]
  rw [sum_smul_cliffordE_mul_symm (c := fun j k => radialFamilyU m k s (fun x => x j * φ x))
    (fun j k => radialFamilyU_coordMul_comm (φ := ⇑φ) j k s), ← neg_smul]
  rw [sum_radialFamilyU_coordMul φ.contDiff φ.hasCompactSupport]

/-- **[Bra24a, (7)]**: `∂T_λ = λU_{λ−1}` for `λ ∉ {−m, −m − 2, …}`. -/
theorem diracD_distT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) :
    diracD (distT m s) = s • distU m (s - 1) := by
  ext φ
  simp only [diracD_apply, LinearMap.sum_apply, lmulD_apply, coordDerivD_apply, distT_apply,
    LinearMap.smul_apply, distU_apply, Finset.smul_sum,
    mul_smul_comm, mul_one, ← neg_smul, smul_smul, coe_testCoordDeriv]
  exact Finset.sum_congr rfl fun j _ => by
    rw [neg_radialFamilyT_coordDeriv φ.contDiff φ.hasCompactSupport j hs]

/-- **[Bra24a, (8)]**: `∂U_λ = −(λ + m − 1)T_{λ−1}` for `λ ∉ {−m + 1, −m − 1, …}`. -/
theorem diracD_distU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) :
    diracD (distU m s) = -(s + m - 1) • distT m (s - 1) := by
  ext φ
  simp only [diracD_apply, LinearMap.sum_apply, lmulD_apply, coordDerivD_apply, distU_apply,
    Finset.mul_sum, mul_smul_comm, LinearMap.smul_apply, distT_apply,
    coe_testCoordDeriv, mul_neg, Finset.sum_neg_distrib]
  rw [sum_smul_cliffordE_mul_symm (c := fun j k => radialFamilyU m k s (coordDeriv j φ))
    (fun j k => radialFamilyU_coordDeriv_comm φ.contDiff j k s), smul_smul, neg_smul, neg_neg]
  congr 1
  rw [sum_radialFamilyU_coordDeriv φ.contDiff φ.hasCompactSupport hs]
  ring

/-- **[Bra24a, (9)]**: `∂T_{−m−2l} = −(m + 2l)U_{−m−2l−1} + (−1)^{l+1} a_m/C(m, l) ∂^{2l+1}δ`. -/
theorem diracD_distT_exceptional (hm : 0 < m) (l : ℕ) :
    diracD (distT m (-(m : ℂ) - 2 * l)) =
      -((m : ℂ) + 2 * l) • distU m (-(m : ℂ) - 2 * l - 1) +
        (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • diracDeltaPow m (2 * l + 1) := by
  ext φ
  simp only [diracD_apply, LinearMap.sum_apply, lmulD_apply, coordDerivD_apply, distT_apply,
    LinearMap.add_apply, LinearMap.smul_apply, distU_apply, 
    diracDeltaPow_odd_apply, Finset.smul_sum, ← Finset.sum_add_distrib, mul_smul_comm,
    mul_one, ← neg_smul, smul_smul, ← add_smul, coe_testCoordDeriv]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [neg_radialFamilyT_coordDeriv_exceptional hm φ.contDiff φ.hasCompactSupport j l]
  congr 1
  rw [mul_div_assoc, ← two_mul_succ_radialResidueCoeff hm l]
  push_cast
  ring

/-- **[Bra24a, (11)]**: `∂T_{−m} = −mU_{−m−1} − (1/m)a_m∂δ`, (9) at `ℓ = 0`. -/
theorem diracD_distT_neg (hm : 0 < m) :
    diracD (distT m (-(m : ℂ))) =
      -(m : ℂ) • distU m (-(m : ℂ) - 1) -
        ((1 / m * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 := by
  have h := diracD_distT_exceptional hm 0
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, zero_add, pow_one, cmlCoeff_zero hm] at h
  rw [h]
  match_scalars <;> scalar_close

/-- **[Bra24a, (10)] at `l + 1`**: `∂U_{−m−2l−1} = (2l + 2)T_{−m−2l−2} +
(−1)ˡ (m + 2l + 2) a_m/C(m, l + 1) ∂^{2l+2}δ`. -/
theorem diracD_distU_exceptional (hm : 0 < m) (l : ℕ) :
    diracD (distU m (-(m : ℂ) - 2 * l - 1)) =
      (2 * (l : ℂ) + 2) • distT m (-(m : ℂ) - 2 * l - 2) +
        (((-1) ^ l * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
          diracDeltaPow m (2 * l + 2) := by
  ext φ
  simp only [diracD_apply, LinearMap.sum_apply, lmulD_apply, coordDerivD_apply, distU_apply,
    Finset.mul_sum, mul_smul_comm, LinearMap.add_apply, LinearMap.smul_apply,
    distT_apply, coe_testCoordDeriv, mul_neg, Finset.sum_neg_distrib]
  rw [sum_smul_cliffordE_mul_symm (c := fun j k => radialFamilyU m k _ (coordDeriv j φ))
    (fun j k => radialFamilyU_coordDeriv_comm φ.contDiff j k _), neg_smul, neg_neg,
    sum_radialFamilyU_coordDeriv_exceptional hm φ.contDiff φ.hasCompactSupport l,
    show 2 * l + 2 = 2 * (l + 1) by ring, diracDeltaPow_even_apply, smul_smul, smul_smul,
    ← add_smul]
  congr 1
  rw [show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) = -(m : ℂ) - 2 * l - 2 by push_cast; ring,
    radialResidueCoeff_eq_cmlCoeff hm (l + 1)]
  have he : ((-1 : ℂ)) ^ (l * 2) = 1 := Even.neg_one_pow ⟨l, by ring⟩
  push_cast
  ring_nf
  rw [he]
  ring

/-- **[Bra24a, (12)]**: `∂U_{−m+1} = −a_mδ`. -/
theorem diracD_distU_one_sub : diracD (distU m (1 - m)) = -((sphereArea m : ℝ) : ℂ) • deltaD m := by
  ext φ
  simp only [diracD_apply, LinearMap.sum_apply, lmulD_apply, coordDerivD_apply, distU_apply,
    Finset.mul_sum, mul_smul_comm, LinearMap.smul_apply, deltaD_apply,
    coe_testCoordDeriv, mul_neg, Finset.sum_neg_distrib, smul_smul]
  rw [sum_smul_cliffordE_mul_symm (c := fun j k => radialFamilyU m k _ (coordDeriv j φ))
    (fun j k => radialFamilyU_coordDeriv_comm φ.contDiff j k _), neg_smul, neg_neg,
    sum_radialFamilyU_coordDeriv_one_sub φ.contDiff φ.hasCompactSupport, sphereArea]
  push_cast; ring_nf

/-! ## The cartesian derivatives `∂ⱼT_λ` -/

/-- **`∂ⱼT_λ = λxⱼT_{λ−2}`** for `λ ∉ {−m, −m − 2, …}` [Bra24a, §9.1]. -/
theorem coordDerivD_distT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) (j : Fin m) :
    coordDerivD j (distT m s) = s • coordMulD j (distT m (s - 2)) := by
  ext φ
  simp only [coordDerivD_apply, distT_apply, LinearMap.smul_apply, coordMulD_apply, smul_smul,
    coe_testCoordDeriv, coe_testCoordMul, ← neg_smul]
  rw [neg_radialFamilyT_coordDeriv φ.contDiff φ.hasCompactSupport j hs,
    radialFamilyT_coordMul φ.contDiff φ.hasCompactSupport]
  ring_nf

/-- `⟨∂ⱼΔˡδ, φ⟩ = −∂ⱼΔˡφ(0)`. -/
theorem coordDerivD_lapD_iterate_deltaD_apply (l : ℕ) (j : Fin m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    coordDerivD j (lapD^[l] (deltaD m)) φ =
      ((-coordDeriv j (hessianTrace^[l] ⇑φ) 0 : ℝ) : ℂ) • (1 : ComplexClifford m) := by
  rw [coordDerivD_apply, lapD_iterate_apply, deltaD_apply, testLaplacian_iterate_testCoordDeriv,
    coe_testCoordDeriv, coe_testLaplacian_iterate, ← neg_smul]
  push_cast; rfl

/-- **`∂ⱼT_{−m−2l} = −(m + 2l)xⱼT_{−m−2l−2} − a_m/C(m, l) ∂ⱼΔˡδ`** [Bra24a, §9.1]. -/
theorem coordDerivD_distT_exceptional (hm : 0 < m) (l : ℕ) (j : Fin m) :
    coordDerivD j (distT m (-(m : ℂ) - 2 * l)) =
      -((m : ℂ) + 2 * l) • coordMulD j (distT m (-(m : ℂ) - 2 * l - 2)) -
        ((sphereArea m / cmlCoeff m l : ℝ) : ℂ) • coordDerivD j (lapD^[l] (deltaD m)) := by
  ext φ
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
    coordDerivD_lapD_iterate_deltaD_apply, coordDerivD_apply, coordMulD_apply, distT_apply,
    distT_apply, smul_smul, smul_smul, ← sub_smul,
    ← neg_smul, coe_testCoordDeriv, coe_testCoordMul,
    neg_radialFamilyT_coordDeriv_exceptional hm φ.contDiff φ.hasCompactSupport j l,
    radialFamilyT_coordMul φ.contDiff φ.hasCompactSupport,
    show -(m : ℂ) - 2 * l - 2 + 1 = -(m : ℂ) - 2 * l - 1 by ring]
  congr 1
  rw [← two_mul_succ_radialResidueCoeff hm l]
  have he : ((-1 : ℝ)) ^ (l + 1) * -(-1) ^ l = 1 := by
    rw [pow_succ]; ring_nf; exact Even.neg_one_pow ⟨l, by ring⟩
  push_cast
  linear_combination (((2 * ((l : ℂ) + 1)) * (radialResidueCoeff m (l + 1) : ℂ) *
    (coordDeriv j (hessianTrace^[l] ⇑φ) 0 : ℂ))) *
      (by exact_mod_cast he : ((-1 : ℂ)) ^ (l + 1) * -(-1) ^ l = 1)

/-! ## Scalar distributions commute with Clifford constants -/

/-- `T` is scalar: `T = scalarD f` for a complex-valued `f`. -/
def IsScalarD (T : CliffordDist m) : Prop := ∃ f : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℂ, T = scalarD f

theorem IsScalarD.lmulD_eq {T : CliffordDist m} (hT : IsScalarD T) (a : ComplexClifford m) :
    lmulD a T = rmulD a T := by
  obtain ⟨f, rfl⟩ := hT; exact lmulD_scalarD a f

theorem IsScalarD.coordMulD {T : CliffordDist m} (hT : IsScalarD T) (j : Fin m) :
    IsScalarD (coordMulD j T) := by
  obtain ⟨f, rfl⟩ := hT; exact ⟨_, coordMulD_scalarD j f⟩

theorem IsScalarD.coordDerivD {T : CliffordDist m} (hT : IsScalarD T) (j : Fin m) :
    IsScalarD (coordDerivD j T) := by
  obtain ⟨f, rfl⟩ := hT; exact ⟨_, coordDerivD_scalarD j f⟩

theorem IsScalarD.add {T S : CliffordDist m} (hT : IsScalarD T) (hS : IsScalarD S) :
    IsScalarD (T + S) := by
  obtain ⟨f, rfl⟩ := hT; obtain ⟨g, rfl⟩ := hS
  exact ⟨f + g, by ext φ; simp [add_smul]⟩

theorem IsScalarD.smul {T : CliffordDist m} (hT : IsScalarD T) (c : ℂ) : IsScalarD (c • T) := by
  obtain ⟨f, rfl⟩ := hT; exact ⟨c • f, (scalarD_smul c f).symm⟩

theorem isScalarD_zero : IsScalarD (0 : CliffordDist m) := ⟨0, by ext φ; simp⟩

theorem IsScalarD.sum {ι : Type*} (s : Finset ι) {T : ι → CliffordDist m}
    (hT : ∀ i, IsScalarD (T i)) : IsScalarD (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isScalarD_zero
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (hT a).add ih

theorem IsScalarD.lapD {T : CliffordDist m} (hT : IsScalarD T) : IsScalarD (lapD T) := by
  rw [lapD_apply]; exact IsScalarD.sum _ fun j => (hT.coordDerivD j).coordDerivD j

theorem IsScalarD.lapD_iterate {T : CliffordDist m} (hT : IsScalarD T) (l : ℕ) :
    IsScalarD (CliffordAnalysis.lapD^[l] T) := by
  induction l with
  | zero => exact hT
  | succ l ih => rw [Function.iterate_succ_apply']; exact ih.lapD

theorem isScalarD_deltaD : IsScalarD (deltaD m) := ⟨_, deltaD_eq_scalarD⟩

theorem isScalarD_distT (s : ℂ) : IsScalarD (distT m s) := ⟨_, rfl⟩

theorem lapD_iterate_deltaD_eq (l : ℕ) :
    lapD^[l] (deltaD m) = ((-1 : ℂ) ^ l) • diracDeltaPow m (2 * l) := by
  rw [diracDeltaPow_two_mul, smul_smul, ← mul_pow]; simp

theorem isScalarD_diracDeltaPow_even (l : ℕ) : IsScalarD (diracDeltaPow m (2 * l)) := by
  rw [diracDeltaPow_two_mul]; exact (IsScalarD.lapD_iterate isScalarD_deltaD l).smul _

/-- For a scalar `S`, `Sx = xS`. -/
theorem IsScalarD.rightVecMulD_eq {S : CliffordDist m} (hS : IsScalarD S) :
    rightVecMulD S = vecMulD S := by
  rw [rightVecMulD_apply, vecMulD_apply]
  exact Finset.sum_congr rfl fun j _ => ((hS.coordMulD j).lmulD_eq _).symm

/-! ## `E`, `Γ` on `T_λ`, `U_λ` -/

/-- **`ΓT_λ = 0`** for every `λ ∈ ℂ` [Bra24a, (28), (30)]. -/
theorem gammaD_distT (s : ℂ) : gammaD (distT m s) = 0 := by
  simp [gammaD_apply, angMomD_distT]

/-- **[Bra24a, (28)]**: `ET_λ = λT_λ` for `λ ∉ {−m, −m − 2, …}`. -/
theorem eulerD_distT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) :
    eulerD (distT m s) = s • distT m s := by
  rw [eulerD_apply]
  simp_rw [coordDerivD_distT hs, map_smul, ← Finset.smul_sum]
  rw [← normSqMulD_apply, normSqMulD_distT, sub_add_cancel]

theorem eulerD_lapD_iterate_deltaD (l : ℕ) :
    eulerD (lapD^[l] (deltaD m)) = -((m : ℂ) + 2 * l) • lapD^[l] (deltaD m) := by
  rw [lapD_iterate_deltaD_eq, map_smul, eulerD_diracDeltaPow, smul_comm]; push_cast; rfl

/-- **[Bra24a, (30)]**: `ET_{−m−2l} = −(m + 2l)T_{−m−2l} + (−1)ˡ (m + 2l)a_m/C(m, l) ∂^{2l}δ`. -/
theorem eulerD_distT_exceptional (hm : 0 < m) (l : ℕ) :
    eulerD (distT m (-(m : ℂ) - 2 * l)) =
      -((m : ℂ) + 2 * l) • distT m (-(m : ℂ) - 2 * l) +
        (((-1) ^ l * (m + 2 * l) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
          diracDeltaPow m (2 * l) := by
  rw [eulerD_apply]
  simp_rw [coordDerivD_distT_exceptional hm, map_sub, map_smul, Finset.sum_sub_distrib,
    ← Finset.smul_sum]
  rw [← normSqMulD_apply, normSqMulD_distT,
    show -(m : ℂ) - 2 * l - 2 + 2 = -(m : ℂ) - 2 * l by ring,
    ← eulerD_apply, eulerD_lapD_iterate_deltaD, lapD_iterate_deltaD_eq, smul_smul, smul_smul,
    sub_eq_add_neg, ← neg_smul]
  congr 2
  push_cast
  ring

/-- **[Bra24a, (32)]**: `ET_{−m} = −mT_{−m} + a_mδ`. -/
theorem eulerD_distT_neg (hm : 0 < m) :
    eulerD (distT m (-(m : ℂ))) =
      -(m : ℂ) • distT m (-(m : ℂ)) + ((sphereArea m : ℝ) : ℂ) • deltaD m := by
  have h := eulerD_distT_exceptional hm (m := m) 0
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, pow_zero, one_mul,
    diracDeltaPow_zero] at h
  rw [h, cmlCoeff_zero hm]
  congr 2
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  field_simp

theorem rightVecMulD_distT (s : ℂ) : rightVecMulD (distT m s) = distU m (s + 1) := by
  rw [rightVecMulD_apply, distU_eq_sum, add_sub_cancel_right]

theorem eulerD_distU_eq (s : ℂ) :
    eulerD (distU m s) = ∑ k, rmulD (cliffordE k) (coordMulD k (eulerD (distT m (s - 1))) +
      coordMulD k (distT m (s - 1))) := by
  rw [distU_eq_sum, map_sum]
  simp_rw [eulerD_rmulD, eulerD_coordMulD]

/-- **[Bra24a, (29)]**: `EU_λ = λU_λ` for `λ ∉ {−m + 1, −m − 1, …}`. -/
theorem eulerD_distU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) :
    eulerD (distU m s) = s • distU m s := by
  rw [eulerD_distU_eq, eulerD_distT (fun l he => hs l (by linear_combination he)), distU_eq_sum,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, ← map_smul (rmulD (cliffordE k)) s]
  congr 1
  rw [sub_smul, one_smul]; abel

/-! ## `Γ(xT) = (m − 1)xT` for `T` annihilated by the angular momenta -/

theorem angMomD_lmulD (j k : Fin m) (a : ComplexClifford m) (T : CliffordDist m) :
    angMomD j k (lmulD a T) = lmulD a (angMomD j k T) := by
  simp only [angMomD, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, ← lmulD_coordDerivD,
    ← lmulD_coordMulD]

/-- `L_{jk}xᵢ = xᵢL_{jk} + δₖᵢxⱼ − δⱼᵢxₖ`. -/
theorem angMomD_coordMulD (j k i : Fin m) (T : CliffordDist m) :
    angMomD j k (coordMulD i T) = coordMulD i (angMomD j k T) +
      ((if i = k then coordMulD j T else 0) - if i = j then coordMulD k T else 0) := by
  simp only [angMomD, LinearMap.sub_apply, LinearMap.comp_apply]
  rw [coordDerivD_coordMulD k i, coordDerivD_coordMulD j i, map_add, map_add, coordMulD_comm j i,
    coordMulD_comm k i, apply_ite (coordMulD j), apply_ite (coordMulD k), map_zero, map_zero,
    map_sub]
  abel

/-- `∑_{j<k} (fⱼ + fₖ) = (m − 1)∑ᵢ fᵢ`. -/
theorem sum_pairs_add {A : Type*} [AddCommGroup A] (f : Fin m → A) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2), (f p.1 + f p.2) =
      (m - 1 : ℕ) • ∑ i, f i := by
  classical
  have h2 : ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2), f p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1), f p.1 :=
    Finset.sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) (by simp) (by simp) (by simp) (by simp)
      (by simp)
  rw [Finset.sum_add_distrib, h2, ← Finset.sum_union]
  · have hset : Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2) ∪
        Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1) =
        Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2) := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.elim ne_of_lt (fun h => (ne_of_lt h).symm), fun h => lt_or_gt_of_ne h⟩
    rw [hset, Finset.sum_filter, Fintype.sum_prod_type, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_ne Finset.univ i,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  · rw [Finset.disjoint_filter]; intro p _ h h'; exact absurd h' (lt_asymm h)

/-- **`Γ(xT) = (m − 1)xT`** when every `L_{jk}T` vanishes (for `T` radial). -/
theorem gammaD_vecMulD_of_angMomD {T : CliffordDist m} (hT : ∀ j k, angMomD j k T = 0) :
    gammaD (vecMulD T) = ((m : ℂ) - 1) • vecMulD T := by
  have hterm : ∀ p : Fin m × Fin m, p.1 < p.2 →
      lmulD (cliffordE p.1 * cliffordE p.2) (angMomD p.1 p.2 (vecMulD T)) =
        -(lmulD (cliffordE p.1) (coordMulD p.1 T) + lmulD (cliffordE p.2) (coordMulD p.2 T)) := by
    rintro ⟨j, k⟩ hjk
    simp only at hjk ⊢
    rw [vecMulD_apply, map_sum, map_sum]
    simp_rw [angMomD_lmulD, angMomD_coordMulD, hT, map_zero, zero_add, lmulD_lmulD, map_sub]
    rw [Finset.sum_sub_distrib]
    simp only [apply_ite (lmulD _), map_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [mul_assoc, cliffordE_mul_self, mul_neg, mul_one, cliffordE_mul_comm_of_ne (ne_of_lt hjk),
      neg_mul, mul_assoc, cliffordE_mul_self, mul_neg, mul_one, neg_neg, lmulD_neg]
    abel
  rw [gammaD_apply, Finset.sum_congr rfl fun p hp => hterm p (Finset.mem_filter.1 hp).2,
    Finset.sum_neg_distrib, neg_neg,
    sum_pairs_add (fun i => lmulD (cliffordE i) (coordMulD i T)), ← vecMulD_apply]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [vecMulD_apply]
  · rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_sub hm]; simp

/-- **`ΓU_λ = (m − 1)U_λ` for every `λ ∈ ℂ`** [Bra24a, (29), (31), (33)]. -/
theorem gammaD_distU (s : ℂ) : gammaD (distU m s) = ((m : ℂ) - 1) • distU m s := by
  have h := vecMulD_distT (m := m) (s - 1)
  rw [sub_add_cancel] at h
  rw [← h, gammaD_vecMulD_of_angMomD fun j k => angMomD_distT j k _]

/-- **[Bra24a, (31)] at `l + 1`**: `EU_{−m−2l−1} = −(m + 2l + 1)U_{−m−2l−1} +
(−1)^{l+1} a_m/C(m, l) ∂^{2l+1}δ`. -/
theorem eulerD_distU_exceptional (hm : 0 < m) (l : ℕ) :
    eulerD (distU m (-(m : ℂ) - 2 * l - 1)) =
      -((m : ℂ) + 2 * l + 1) • distU m (-(m : ℂ) - 2 * l - 1) +
        (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
          diracDeltaPow m (2 * l + 1) := by
  have hS := isScalarD_diracDeltaPow_even (m := m) (l + 1)
  rw [eulerD_distU_eq, show -(m : ℂ) - 2 * l - 1 - 1 = -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) by
    push_cast; ring, eulerD_distT_exceptional hm]
  simp only [map_add, map_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [← rightVecMulD_apply (diracDeltaPow m (2 * (l + 1))), hS.rightVecMulD_eq,
    show 2 * (l + 1) = 2 * l + 2 by ring, vecMulD_diracDeltaPow_even,
    ← rightVecMulD_apply, rightVecMulD_distT,
    show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) - 2 * l - 1 by push_cast; ring]
  have hC : (cmlCoeff m l : ℂ) ≠ 0 := by exact_mod_cast cmlCoeff_ne_zero hm l
  have h2 : (m : ℂ) + 2 * l + 2 ≠ 0 := by
    have : (0 : ℝ) < m + 2 * l + 2 := by positivity
    exact_mod_cast this.ne'
  have h3 : (l : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero l)
  rw [cmlCoeff_succ hm]
  match_scalars <;> scalar_close

/-- **[Bra24a, (33)]**: `EU_{−m+1} = (−m + 1)U_{−m+1}`. -/
theorem eulerD_distU_one_sub (hm : 0 < m) :
    eulerD (distU m (1 - m)) = (1 - (m : ℂ)) • distU m (1 - m) := by
  rw [eulerD_distU_eq, show (1 : ℂ) - m - 1 = -(m : ℂ) by ring, eulerD_distT_neg hm]
  simp only [map_add, map_smul, coordMulD_deltaD, smul_zero, add_zero, Finset.sum_add_distrib,
    ← Finset.smul_sum]
  rw [← rightVecMulD_apply, rightVecMulD_distT, show -(m : ℂ) + 1 = 1 - m by ring]
  match_scalars
  scalar_close

/-! ## `Δ` on `T_λ` and `U_λ` -/

theorem lapD_eq_neg_diracD_diracD (T : CliffordDist m) : lapD T = -diracD (diracD T) := by
  rw [diracD_diracD, neg_neg]

/-- **[Bra24a, (13)]**: `ΔT_λ = λ(λ + m − 2)T_{λ−2}` for `λ ∉ {−m + 2, −m, −m − 2, …}`. -/
theorem lapD_distT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2) :
    lapD (distT m s) = (s * (s + m - 2)) • distT m (s - 2) := by
  rw [lapD_eq_neg_diracD_diracD,
    diracD_distT (fun l he => hs (l + 1) (by rw [he]; push_cast; ring)),
    map_smul, diracD_distU (fun l he => hs l (by linear_combination he)), smul_smul,
    show s - 1 - 1 = s - 2 by ring, ← neg_smul]
  congr 1; ring

/-- **[Bra24a, (14)]**: `ΔU_λ = (λ − 1)(λ + m − 1)U_{λ−2}` for `λ ∉ {−m + 1, −m − 1, …}`. -/
theorem lapD_distU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) :
    lapD (distU m s) = ((s - 1) * (s + m - 1)) • distU m (s - 2) := by
  rw [lapD_eq_neg_diracD_diracD, diracD_distU hs, map_smul,
    diracD_distT (fun l he => hs l (by linear_combination he)), smul_smul,
    show s - 1 - 1 = s - 2 by ring, ← neg_smul]
  congr 1; ring

/-- **[Bra24a, (15)]**: `ΔT_{−m−2l} = (m + 2l)(2l + 2)T_{−m−2l−2} +
(−1)ˡ a_m (m + 4l + 2)(m + 2l + 2)/C(m, l + 1) ∂^{2l+2}δ`. -/
theorem lapD_distT_exceptional (hm : 0 < m) (l : ℕ) :
    lapD (distT m (-(m : ℂ) - 2 * l)) =
      (((m : ℂ) + 2 * l) * (2 * l + 2)) • distT m (-(m : ℂ) - 2 * l - 2) +
        (((-1) ^ l * sphereArea m * ((m + 4 * l + 2) * (m + 2 * l + 2)) / cmlCoeff m (l + 1) : ℝ) :
          ℂ) • diracDeltaPow m (2 * l + 2) := by
  rw [lapD_eq_neg_diracD_diracD, diracD_distT_exceptional hm, map_add, map_smul, map_smul,
    diracD_distU_exceptional hm, ← diracDeltaPow_succ, show 2 * l + 1 + 1 = 2 * l + 2 by ring]
  have hC : (cmlCoeff m l : ℂ) ≠ 0 := by exact_mod_cast cmlCoeff_ne_zero hm l
  have h2 : (m : ℂ) + 2 * l + 2 ≠ 0 := by
    have : (0 : ℝ) < m + 2 * l + 2 := by positivity
    exact_mod_cast this.ne'
  have h3 : (l : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero l)
  rw [cmlCoeff_succ hm]
  match_scalars <;> scalar_close

/-- **[Bra24a, (17)]**: `ΔT_{−m} = 2mT_{−m−2} + (m + 2)/(2m) a_m∂²δ`, (15) at `ℓ = 0`. -/
theorem lapD_distT_neg (hm : 0 < m) :
    lapD (distT m (-(m : ℂ))) =
      (2 * (m : ℂ)) • distT m (-(m : ℂ) - 2) +
        (((m + 2) / (2 * m) * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 2 := by
  have h := lapD_distT_exceptional hm 0
  have hc : cmlCoeff m 1 = 2 * m * (m + 2) := by
    rw [cmlCoeff_eq_prod hm, Finset.prod_range_succ, Finset.prod_range_one]; push_cast; ring
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, zero_add, pow_zero, hc] at h
  rw [h]
  congr 2
  · ring
  · congr 1; field_simp

/-- **[Bra24a, (16)] at `l + 1`**: `ΔU_{−m−2l−1} = (m + 2l + 2)(2l + 2)U_{−m−2l−3} +
(−1)^{l+1} a_m (m + 4l + 4)/C(m, l + 1) ∂^{2l+3}δ`. -/
theorem lapD_distU_exceptional (hm : 0 < m) (l : ℕ) :
    lapD (distU m (-(m : ℂ) - 2 * l - 1)) =
      (((m : ℂ) + 2 * l + 2) * (2 * l + 2)) • distU m (-(m : ℂ) - 2 * l - 3) +
        (((-1) ^ (l + 1) * sphereArea m * (m + 4 * l + 4) / cmlCoeff m (l + 1) : ℝ) : ℂ) •
          diracDeltaPow m (2 * l + 3) := by
  have h := diracD_distT_exceptional hm (m := m) (l + 1)
  rw [show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) = -(m : ℂ) - 2 * l - 2 by push_cast; ring,
    show -(m : ℂ) - 2 * l - 2 - 1 = -(m : ℂ) - 2 * l - 3 by ring,
    show 2 * (l + 1) + 1 = 2 * l + 3 by ring] at h
  rw [lapD_eq_neg_diracD_diracD, diracD_distU_exceptional hm, map_add, map_smul, map_smul, h,
    ← diracDeltaPow_succ, show 2 * l + 2 + 1 = 2 * l + 3 by ring]
  have : (cmlCoeff m (l + 1) : ℂ) ≠ 0 := by exact_mod_cast cmlCoeff_ne_zero hm (l + 1)
  match_scalars <;> scalar_close

/-- **[Bra24a, (18)]**: `ΔU_{−m+1} = a_m∂δ`. -/
theorem lapD_distU_one_sub :
    lapD (distU m (1 - m)) = ((sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 := by
  rw [lapD_eq_neg_diracD_diracD, diracD_distU_one_sub, map_smul, ← diracDeltaPow_zero,
    ← diracDeltaPow_succ, ← neg_smul, neg_neg]

/-- **[Bra24a, (19)]**: `ΔT_{−m+2} = −(m − 2)a_mδ`. -/
theorem lapD_distT_two_sub : lapD (distT m (2 - m)) =
    (-((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • deltaD m := by
  rw [lapD_eq_neg_diracD_diracD, diracD_distT (fun l he => by
      have := congrArg Complex.re he
      simp at this
      have : (0 : ℝ) ≤ l := l.cast_nonneg
      linarith), map_smul, show (2 : ℂ) - m - 1 = 1 - m by ring, diracD_distU_one_sub, smul_smul,
    ← neg_smul]
  congr 1; ring

/-! ## `r²`, and the powers of `x` -/

/-- **`r²U_λ = U_{λ+2}`** for every `λ ∈ ℂ`. -/
theorem normSqMulD_distU (s : ℂ) : normSqMulD (distU m s) = distU m (s + 2) := by
  rw [← neg_neg (normSqMulD _), ← vecMulD_vecMulD, vecMulD_distU, map_neg, vecMulD_distT, neg_neg]
  ring_nf

/-- **`r^{2l}T_λ = T_{λ+2l}`, `r^{2l}U_λ = U_{λ+2l}`** for every `λ ∈ ℂ`. -/
theorem normSqMulD_iterate_distT_distU (l : ℕ) (s : ℂ) :
    normSqMulD^[l] (distT m s) = distT m (s + 2 * l) ∧
      normSqMulD^[l] (distU m s) = distU m (s + 2 * l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, ih.2, normSqMulD_distT,
      normSqMulD_distU]
    push_cast; constructor <;> ring_nf

end CliffordAnalysis
