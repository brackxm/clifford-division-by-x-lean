/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.RadialFamilies
public import CliffordAnalysis.Distribution.SignumCalculus

/-!
# The signumdistributions `ˢT_λ`, `ˢU_λ`, and the actions on the two families

[Bra24a, §8]. With `⟨ˢT_λ, ωφ⟩ = a_m⟨Fp r₊^{λ+m−1}, Σ¹[φ]⟩` and
`⟨ˢU_λ, ωφ⟩ = −a_m⟨Fp r₊^{λ+m−1}, Σ⁰[φ]⟩` (`signumT`, `signumU`):

* `vee_distT`, `vee_distU`, `wedge_signumT`, `wedge_signumU` — `T_λ^∨ = ˢU_λ`, `U_λ^∨ = −ˢT_λ`,
  `ˢU_λ^∧ = T_λ`, `ˢT_λ^∧ = −U_λ`;
* the signum-partner operators `sVecMul` (`x`), `sDirac` (`D`), `sEuler` (`E`), `sGamma` (`Γ`),
  `sLap` (`Z`), `sLapBeltrami` (`Δ*`), `sZStar` (`Z*`), `sNormSqMul` (`r²`), and the class-valued
  `sDiracClass` (`∂`), `sLapClass` (`Δ`), `sDivX` (`x⁻¹`), `sDivNormSq` (`r⁻²`) on
  signumdistributions;
* §§8.1–8.5: `x`, `r`, `r²`, `∂`, `D`, `Δ`, `Z`, `E`, `Γ`, `∂_ω`, `∂_ωω`, `ω∂_ωω`, `Δ*`, `Z*`,
  `x⁻¹`, `r⁻¹`, `r⁻²` on `T_λ`, `U_λ`, `ˢT_λ`, `ˢU_λ`;
* `IsRadialD`, `IsSignumRadial` — Definition 10 (i) for distributions and (ii) for
  signumdistributions, rotation invariance read infinitesimally (`L_{jk}T = 0` for the angular
  momenta `L_{jk} = xⱼ∂ₖ − xₖ∂ⱼ`); `isRadialD_distT`, `isSignumRadial_signumU`: `T_λ` is radial,
  `ˢU_λ` signum-radial; `IsSignumRadialD`, `IsRadialSignum` — signum-radial distributions
  (`T = ωf(r)`) and radial signumdistributions, read through the spherical Dirac operator,
  `ΓT = (m − 1)T`; `IsHomogeneousD` — `ET = kT`.

An action that is an equivalence class is stated as membership of the source's value.

**§6, action uniqueness.** "Uniquely determined" is read, as in [Bra18, Propositions 6–7,
Remark 3], as: the class as the source parametrizes it — a particular solution plus the arbitrary
constants, `S + δc` for `x⁻¹` [Bra24a, Lemma 1] (`deltaCoset`) and `S + δc + Σⱼ∂ⱼδcⱼ` for `r⁻²`
[Bra24a, Proposition 2] (`deltaCoset2`) — has at most one member of the prescribed kind:
`subsingleton_deltaCoset_isSignumRadialD` (i), `subsingleton_deltaCoset_isHomogeneousD` (ii),
`subsingleton_deltaCoset2_isHomogeneousD` (iii), `subsingleton_deltaCoset2_isRadialD` (iv),
`subsingleton_deltaCoset2_isSignumRadialD` (v), each listed action being such a class `x⁻¹(PT)`,
`r⁻²(PT)` with `P` cartesian, or its image under `vee` (`subsingleton_image_vee`). The literal
reading, for the full class of all solutions, fails for `m ≥ 2`, since `x` and `r²` have
homogeneous null-solutions besides `δc`, `∂ⱼδcⱼ` (Lemma 1 is false): `not_subsingleton_divX_homogeneous`
(`x⁻¹δ ∋ (1/m)∂δ, (1/m)∂δ + e₁∂₂δ + e₂∂₁δ`, both of degree `−m − 1`), `not_subsingleton_divNormSq_homogeneous`
(`r⁻²δ ∋ −(1/2m)∂²δ, −(1/2m)∂²δ + ∂₁∂₂δ`, both of degree `−m − 2`). In the full class the
argument of [Bra18] still works for members with a radial difference:
`eulerD_eq_of_isRadialD_of_vecMulD_eq_zero` (a radial null-solution of `x` is homogeneous of degree
`−m`, from `x∂ = −E − Γ` and `{x, ∂} = −2E − m`) and `eq_of_mem_divX_of_isHomogeneousD`. The full
class versions of (i), (iv), (v) without that proviso would need the structure of distributions
supported at the origin, which the framework (no topology) does not provide.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-! ## `ˢT_λ` and `ˢU_λ` -/

variable (m) in
/-- **`ˢT_λ`** [Bra24a, §8]: `⟨ˢT_λ, ωφ⟩ = a_m⟨Fp r₊^{λ+m−1}, Σ¹[φ]⟩`. -/
def signumT (s : ℂ) : CliffordSignum m := CliffordSignum.ofPairing (distU m s)

variable (m) in
/-- **`ˢU_λ`** [Bra24a, §8]: `⟨ˢU_λ, ωφ⟩ = −a_m⟨Fp r₊^{λ+m−1}, Σ⁰[φ]⟩`. -/
def signumU (s : ℂ) : CliffordSignum m := CliffordSignum.ofPairing (-distT m s)

theorem signumT_apply (s : ℂ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    signumT m s φ = ∑ j, radialFamilyU m j s φ • cliffordE j := rfl

theorem signumU_apply (s : ℂ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    signumU m s φ = -(radialFamilyT m s φ • (1 : ComplexClifford m)) := rfl

/-- **`T_λ^∨ = ˢU_λ`**. -/
@[simp] theorem vee_distT (s : ℂ) : vee (distT m s) = signumU m s := rfl

/-- **`U_λ^∨ = −ˢT_λ`**. -/
@[simp] theorem vee_distU (s : ℂ) : vee (distU m s) = -signumT m s := by
  ext φ; simp [signumT]

/-- **`ˢU_λ^∧ = T_λ`**. -/
@[simp] theorem wedge_signumU (s : ℂ) : wedge (signumU m s) = distT m s := by
  rw [← vee_distT, wedge_vee]

/-- **`ˢT_λ^∧ = −U_λ`**. -/
@[simp] theorem wedge_signumT (s : ℂ) : wedge (signumT m s) = -distU m s := by
  rw [← neg_neg (signumT m s), ← vee_distU, map_neg, wedge_vee]

theorem signumT_eq (s : ℂ) : signumT m s = -vee (distU m s) := by rw [vee_distU, neg_neg]

/-! ## Signum-partner operators on signumdistributions -/

/-- `x` on signumdistributions, the partner in `(x, x)`. -/
def sVecMul : CliffordSignum m →ₗ[ℂ] CliffordSignum m := signumPartner vecMulD

/-- **The signum-Dirac operator `D`** on signumdistributions, the partner in `(∂, D)`. -/
def sDirac : CliffordSignum m →ₗ[ℂ] CliffordSignum m := signumPartner diracD

/-- `E` on signumdistributions, the partner in `(E, E)`. -/
def sEuler : CliffordSignum m →ₗ[ℂ] CliffordSignum m := signumPartner eulerD

/-- `Γ` on signumdistributions, the partner in `(−∂_ωω, Γ)`, `−∂_ωω = (m − 1) − Γ`. -/
def sGamma : CliffordSignum m →ₗ[ℂ] CliffordSignum m :=
  signumPartner (((m : ℂ) - 1) • LinearMap.id - gammaD)

/-- **`Z = Δ^∨`** on signumdistributions, the partner in `(Δ, Z)`. -/
def sLap : CliffordSignum m →ₗ[ℂ] CliffordSignum m := signumPartner lapD

/-- `Z*` on signumdistributions, the partner in `(Δ*, Z*)`. -/
def sZStar : CliffordSignum m →ₗ[ℂ] CliffordSignum m := signumPartner lapBeltramiD

/-- `Δ*` on signumdistributions, the partner in `(Z*, Δ*)`. -/
def sLapBeltrami : CliffordSignum m →ₗ[ℂ] CliffordSignum m := signumPartner zStarD

/-- `r²` on signumdistributions, the partner in `(r², r²)`. -/
def sNormSqMul : CliffordSignum m →ₗ[ℂ] CliffordSignum m := signumPartner normSqMulD

/-- **`∂` on signumdistributions**, the partner in `[D, ∂]`, an equivalence class. -/
def sDiracClass (S : CliffordSignum m) : Set (CliffordSignum m) := signumPartnerSet signumDiracD S

/-- **`Δ` on signumdistributions**, the partner in `[Z, Δ]`. -/
def sLapClass (S : CliffordSignum m) : Set (CliffordSignum m) := signumPartnerSet signumLapD S

/-- `x⁻¹` on signumdistributions, the partner in `[x⁻¹, x⁻¹]`. -/
def sDivX (S : CliffordSignum m) : Set (CliffordSignum m) := signumPartnerSet divX S

/-- `r⁻²` on signumdistributions, the partner in `[r⁻², r⁻²]`. -/
def sDivNormSq (S : CliffordSignum m) : Set (CliffordSignum m) := signumPartnerSet divNormSq S

/-! ## §8.1: the operators `x`, `r` and `r²` -/

/-- **[Bra24a, §8.1]**: `rT_λ = ˢT_{λ+1}`. -/
theorem radialMulD_distT (s : ℂ) : radialMulD (distT m s) = signumT m (s + 1) := by
  rw [radialMulD, vecMulD_distT, map_neg, vee_distU, neg_neg]

/-- **[Bra24a, §8.1]**: `r ˢU_λ = U_{λ+1}`. -/
theorem sRadialMul_signumU (s : ℂ) : sRadialMul (signumU m s) = distU m (s + 1) := by
  rw [sRadialMul, wedge_signumU, vecMulD_distT]

/-- **[Bra24a, §8.1]**: `x ˢU_λ = −ˢT_{λ+1}`. -/
theorem sVecMul_signumU (s : ℂ) : sVecMul (signumU m s) = -signumT m (s + 1) := by
  rw [sVecMul, ← vee_distT, signumPartner_vee, vecMulD_distT, vee_distU]

/-- **[Bra24a, §8.1]**: `r ˢT_λ = T_{λ+1}`. -/
theorem sRadialMul_signumT (s : ℂ) : sRadialMul (signumT m s) = distT m (s + 1) := by
  rw [sRadialMul, wedge_signumT, map_neg, vecMulD_distU, neg_neg]

/-- **[Bra24a, §8.1]**: `rU_λ = ˢU_{λ+1}`. -/
theorem radialMulD_distU (s : ℂ) : radialMulD (distU m s) = signumU m (s + 1) := by
  rw [radialMulD, vecMulD_distU, neg_neg, vee_distT]

/-- **[Bra24a, §8.1]**: `x ˢT_λ = ˢU_{λ+1}`. -/
theorem sVecMul_signumT (s : ℂ) : sVecMul (signumT m s) = signumU m (s + 1) := by
  rw [signumT_eq, map_neg, sVecMul, signumPartner_vee, vecMulD_distU, map_neg, neg_neg, vee_distT]

/-- **[Bra24a, §8.1]**: `r²ˢT_λ = ˢT_{λ+2}`, `r²ˢU_λ = ˢU_{λ+2}`. -/
theorem sNormSqMul_signumT_signumU (s : ℂ) :
    sNormSqMul (signumT m s) = signumT m (s + 2) ∧
      sNormSqMul (signumU m s) = signumU m (s + 2) := by
  refine ⟨?_, ?_⟩
  · rw [signumT_eq, map_neg, sNormSqMul, signumPartner_vee, normSqMulD_distU, signumT_eq]
  · rw [← vee_distT, sNormSqMul, signumPartner_vee, normSqMulD_distT, vee_distT]

/-- **[Bra24a, §8.1]**: `r^{2l}ˢT_λ = ˢT_{λ+2l}`, `r^{2l}ˢU_λ = ˢU_{λ+2l}`. -/
theorem sNormSqMul_iterate (l : ℕ) (s : ℂ) :
    sNormSqMul^[l] (signumT m s) = signumT m (s + 2 * l) ∧
      sNormSqMul^[l] (signumU m s) = signumU m (s + 2 * l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, ih.2,
      (sNormSqMul_signumT_signumU _).1, (sNormSqMul_signumT_signumU _).2]
    push_cast; constructor <;> ring_nf

/-- **[Bra24a, §8.1]**: `r^{2l+1}T_λ = ˢT_{λ+2l+1}`, `r^{2l+1}U_λ = ˢU_{λ+2l+1}`. -/
theorem radialMulD_normSqMulD_iterate (l : ℕ) (s : ℂ) :
    radialMulD (normSqMulD^[l] (distT m s)) = signumT m (s + 2 * l + 1) ∧
      radialMulD (normSqMulD^[l] (distU m s)) = signumU m (s + 2 * l + 1) := by
  rw [(normSqMulD_iterate_distT_distU l s).1, (normSqMulD_iterate_distT_distU l s).2,
    radialMulD_distT, radialMulD_distU]
  exact ⟨rfl, rfl⟩

/-! ## §8.2: the operators `∂`, `D`, `Δ`, `Z` on the signumdistributions -/

theorem sDirac_vee (T : CliffordDist m) : sDirac (vee T) = vee (diracD T) := signumPartner_vee _ _

theorem sLap_vee (T : CliffordDist m) : sLap (vee T) = vee (lapD T) := signumPartner_vee _ _

/-- **[Bra24a, §8.2]**: `DˢU_λ = −λˢT_{λ−1}` for `λ ∉ {−m, −m − 2, …}`. -/
theorem sDirac_signumU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) :
    sDirac (signumU m s) = -s • signumT m (s - 1) := by
  rw [← vee_distT, sDirac_vee, diracD_distT hs, map_smul, vee_distU, smul_neg, neg_smul]

/-- **[Bra24a, §8.2]**: `DˢT_λ = (λ + m − 1)ˢU_{λ−1}` for `λ ∉ {−m + 1, −m − 1, …}`. -/
theorem sDirac_signumT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) :
    sDirac (signumT m s) = (s + m - 1) • signumU m (s - 1) := by
  rw [signumT_eq, map_neg, sDirac_vee, diracD_distU hs, map_smul, vee_distT, neg_smul, neg_neg]

/-- **[Bra24a, §8.2]**: `DˢU_{−m−2l} = (m + 2l)ˢT_{−m−2l−1} + (−1)^{l+1}a_m/C(m, l) ω∂^{2l+1}δ`. -/
theorem sDirac_signumU_exceptional (hm : 0 < m) (l : ℕ) :
    sDirac (signumU m (-(m : ℂ) - 2 * l)) =
      ((m : ℂ) + 2 * l) • signumT m (-(m : ℂ) - 2 * l - 1) +
        (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
          omegaD (diracDeltaPow m (2 * l + 1)) := by
  rw [← vee_distT, sDirac_vee, diracD_distT_exceptional hm, map_add, map_smul, map_smul, vee_distU,
    omegaD, smul_neg, neg_smul, neg_neg]

/-- **[Bra24a, §8.2]**: `DˢT_{−m−2l−1} = −(2l + 2)ˢU_{−m−2l−2} +
(−1)^{l+1} (m + 2l + 2)a_m/C(m, l + 1) ω∂^{2l+2}δ`, the source's `DˢT_{−m−2l+1}` at `l + 1`. -/
theorem sDirac_signumT_exceptional (hm : 0 < m) (l : ℕ) :
    sDirac (signumT m (-(m : ℂ) - 2 * l - 1)) =
      -(2 * (l : ℂ) + 2) • signumU m (-(m : ℂ) - 2 * l - 2) +
        (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
          omegaD (diracDeltaPow m (2 * l + 2)) := by
  rw [signumT_eq, map_neg, sDirac_vee, diracD_distU_exceptional hm, map_add, map_smul, map_smul,
    vee_distT, omegaD, neg_add, ← neg_smul, ← neg_smul]
  congr 2
  push_cast; ring

/-- **[Bra24a, §8.2]**: `DˢT_{−m+1} = a_mωδ`. -/
theorem sDirac_signumT_one_sub :
    sDirac (signumT m (1 - m)) = ((sphereArea m : ℝ) : ℂ) • omegaD (deltaD m) := by
  rw [signumT_eq, map_neg, sDirac_vee, diracD_distU_one_sub, map_smul, omegaD, neg_smul, neg_neg]

/-- **[Bra24a, (20)]**: `ZˢU_λ = λ(λ + m − 2)ˢU_{λ−2}` for `λ ∉ {−m + 2, −m, …}`. -/
theorem sLap_signumU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2) :
    sLap (signumU m s) = (s * (s + m - 2)) • signumU m (s - 2) := by
  rw [← vee_distT, sLap_vee, lapD_distT hs, map_smul, vee_distT]

/-- **[Bra24a, (21)]**: `ZˢT_λ = (λ − 1)(λ + m − 1)ˢT_{λ−2}` for `λ ∉ {−m + 1, −m − 1, …}`. -/
theorem sLap_signumT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) :
    sLap (signumT m s) = ((s - 1) * (s + m - 1)) • signumT m (s - 2) := by
  rw [signumT_eq, map_neg, sLap_vee, lapD_distU hs, map_smul, signumT_eq, smul_neg]

/-- **[Bra24a, (22)]**: `ZˢU_{−m−2l} = (m + 2l)(2l + 2)ˢU_{−m−2l−2} +
(−1)ˡ a_m (m + 4l + 2)(m + 2l + 2)/C(m, l + 1) ω∂^{2l+2}δ`. -/
theorem sLap_signumU_exceptional (hm : 0 < m) (l : ℕ) :
    sLap (signumU m (-(m : ℂ) - 2 * l)) =
      (((m : ℂ) + 2 * l) * (2 * l + 2)) • signumU m (-(m : ℂ) - 2 * l - 2) +
        (((-1) ^ l * sphereArea m * ((m + 4 * l + 2) * (m + 2 * l + 2)) / cmlCoeff m (l + 1) : ℝ) :
          ℂ) • omegaD (diracDeltaPow m (2 * l + 2)) := by
  rw [← vee_distT, sLap_vee, lapD_distT_exceptional hm, map_add, map_smul, map_smul, vee_distT,
    omegaD]

/-- **[Bra24a, (25)]**: `ZˢU_{−m} = 2mˢU_{−m−2} + (m + 2)/(2m) a_mω∂²δ`, (22) at `ℓ = 0`. -/
theorem sLap_signumU_neg (hm : 0 < m) :
    sLap (signumU m (-(m : ℂ))) =
      (2 * (m : ℂ)) • signumU m (-(m : ℂ) - 2) +
        (((m + 2) / (2 * m) * sphereArea m : ℝ) : ℂ) • omegaD (diracDeltaPow m 2) := by
  rw [← vee_distT, sLap_vee, lapD_distT_neg hm, map_add, map_smul, map_smul, vee_distT, omegaD]

/-- **[Bra24a, (24)] at `l + 1`**: `ZˢT_{−m−2l−1} = (m + 2l + 2)(2l + 2)ˢT_{−m−2l−3} +
(−1)^{l+2} a_m (m + 4l + 4)/C(m, l + 1) ω∂^{2l+3}δ`. -/
theorem sLap_signumT_exceptional (hm : 0 < m) (l : ℕ) :
    sLap (signumT m (-(m : ℂ) - 2 * l - 1)) =
      (((m : ℂ) + 2 * l + 2) * (2 * l + 2)) • signumT m (-(m : ℂ) - 2 * l - 3) +
        (((-1) ^ (l + 2) * sphereArea m * (m + 4 * l + 4) / cmlCoeff m (l + 1) : ℝ) : ℂ) •
          omegaD (diracDeltaPow m (2 * l + 3)) := by
  rw [signumT_eq, map_neg, sLap_vee, lapD_distU_exceptional hm, map_add, map_smul, map_smul,
    signumT_eq, omegaD]
  match_scalars <;> scalar_close

/-- **[Bra24a, (26)]**: `ZˢT_{−m+1} = a_m∂_rδ`, `∂_rδ = −ω∂δ`. -/
theorem sLap_signumT_one_sub :
    sLap (signumT m (1 - m)) = -((sphereArea m : ℝ) : ℂ) • omegaD (diracDeltaPow m 1) := by
  rw [signumT_eq, map_neg, sLap_vee, lapD_distU_one_sub, map_smul, omegaD, neg_smul]

/-- **[Bra24a, (27)]**: `ZˢU_{−m+2} = −(m − 2)a_mωδ`. -/
theorem sLap_signumU_two_sub :
    sLap (signumU m (2 - m)) = (-((m : ℂ) - 2) * ((sphereArea m : ℝ) : ℂ)) • omegaD (deltaD m) := by
  rw [← vee_distT, sLap_vee, lapD_distT_two_sub, map_smul, omegaD]

/-! ## §8.3: `E`, `Γ` and `∂_ω` -/

theorem sEuler_vee (T : CliffordDist m) : sEuler (vee T) = vee (eulerD T) := signumPartner_vee _ _

theorem sGamma_vee (T : CliffordDist m) :
    sGamma (vee T) = vee (((m : ℂ) - 1) • T - gammaD T) := by
  rw [sGamma, signumPartner_vee]; rfl

/-- **[Bra24a, §8.3]**: `EˢU_λ = λˢU_λ` for `λ ∉ {−m, −m − 2, …}`. -/
theorem sEuler_signumU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) :
    sEuler (signumU m s) = s • signumU m s := by
  rw [← vee_distT, sEuler_vee, eulerD_distT hs, map_smul]

/-- **[Bra24a, §8.3]**: `EˢT_λ = λˢT_λ` for `λ ∉ {−m + 1, −m − 1, …}`. -/
theorem sEuler_signumT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) :
    sEuler (signumT m s) = s • signumT m s := by
  rw [signumT_eq, map_neg, sEuler_vee, eulerD_distU hs, map_smul, smul_neg]

/-- **[Bra24a, §8.3]**: `EˢU_{−m−2l} = −(m + 2l)ˢU_{−m−2l} + (−1)ˡ (m + 2l)a_m/C(m, l) ω∂^{2l}δ`. -/
theorem sEuler_signumU_exceptional (hm : 0 < m) (l : ℕ) :
    sEuler (signumU m (-(m : ℂ) - 2 * l)) =
      -((m : ℂ) + 2 * l) • signumU m (-(m : ℂ) - 2 * l) +
        (((-1) ^ l * (m + 2 * l) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
          omegaD (diracDeltaPow m (2 * l)) := by
  rw [← vee_distT, sEuler_vee, eulerD_distT_exceptional hm, map_add, map_smul, map_smul, omegaD]

/-- **[Bra24a, §8.3]**:
`EˢT_{−m−2l−1} = −(m + 2l + 1)ˢT_{−m−2l−1} + (−1)^{l+2} a_m/C(m, l) ω∂^{2l+1}δ`,
the source's `EˢT_{−m−2l+1}` at `l + 1`. -/
theorem sEuler_signumT_exceptional (hm : 0 < m) (l : ℕ) :
    sEuler (signumT m (-(m : ℂ) - 2 * l - 1)) =
      -((m : ℂ) + 2 * l + 1) • signumT m (-(m : ℂ) - 2 * l - 1) +
        (((-1) ^ (l + 2) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
          omegaD (diracDeltaPow m (2 * l + 1)) := by
  rw [signumT_eq, map_neg, sEuler_vee, eulerD_distU_exceptional hm, map_add, map_smul, map_smul,
    omegaD]
  match_scalars <;> scalar_close

/-- **[Bra24a, §8.3]**: `EˢT_{−m+1} = (−m + 1)ˢT_{−m+1}`. -/
theorem sEuler_signumT_one_sub (hm : 0 < m) :
    sEuler (signumT m (1 - m)) = (1 - (m : ℂ)) • signumT m (1 - m) := by
  rw [signumT_eq, map_neg, sEuler_vee, eulerD_distU_one_sub hm, map_smul, smul_neg]

/-- **[Bra24a, (34)]**: `ΓˢU_λ = (m − 1)ˢU_λ` for every `λ ∈ ℂ`. -/
theorem sGamma_signumU (s : ℂ) : sGamma (signumU m s) = ((m : ℂ) - 1) • signumU m s := by
  rw [← vee_distT, sGamma_vee, gammaD_distT, sub_zero, map_smul]

/-- **[Bra24a, (35)]**: `ΓˢT_λ = 0` for every `λ ∈ ℂ`. -/
theorem sGamma_signumT (s : ℂ) : sGamma (signumT m s) = 0 := by
  rw [signumT_eq, map_neg, sGamma_vee, gammaD_distU, sub_self, map_zero, neg_zero]

/-- **[Bra24a, §8.3]**: `∂_ωT_λ = 0` for every `λ ∈ ℂ`. -/
theorem angularDerivD_distT (s : ℂ) : angularDerivD (distT m s) = 0 := by
  rw [angularDerivD, gammaD_distT, map_zero]

/-- **[Bra24a, §8.3]**: `∂_ωU_λ = −(m − 1)ˢT_λ` for every `λ ∈ ℂ`. -/
theorem angularDerivD_distU (s : ℂ) : angularDerivD (distU m s) = -((m : ℂ) - 1) • signumT m s := by
  rw [angularDerivD, gammaD_distU, map_smul, vee_distU, smul_neg, neg_smul]

/-- **[Bra24a, §8.3]**: `∂_ωω ˢU_λ = 0`, `ω∂_ωω ˢU_λ = 0` (with `ωˢU_λ = −T_λ`). -/
theorem angularDerivD_sOmega_signumU (s : ℂ) :
    angularDerivD (sOmega (signumU m s)) = 0 ∧
      sOmega (angularDerivD (sOmega (signumU m s))) = 0 := by
  have h : angularDerivD (sOmega (signumU m s)) = 0 := by
    rw [sOmega, wedge_signumU, angularDerivD, map_neg, gammaD_distT, neg_zero, map_zero]
  exact ⟨h, by rw [h, sOmega, map_zero, neg_zero]⟩

/-- **[Bra24a, §8.3]**: `∂_ωω ˢT_λ = −(m − 1)ˢT_λ`, `ω∂_ωω ˢT_λ = −(m − 1)U_λ`
(with `ωˢT_λ = U_λ`). -/
theorem angularDerivD_sOmega_signumT (s : ℂ) :
    angularDerivD (sOmega (signumT m s)) = -((m : ℂ) - 1) • signumT m s ∧
      sOmega (angularDerivD (sOmega (signumT m s))) = -((m : ℂ) - 1) • distU m s := by
  have h : angularDerivD (sOmega (signumT m s)) = -((m : ℂ) - 1) • signumT m s := by
    rw [sOmega, wedge_signumT, neg_neg, angularDerivD_distU]
  refine ⟨h, ?_⟩
  rw [h, sOmega, map_smul, wedge_signumT, smul_neg, neg_neg]

/-! ## §8.4: `∂_ωω`, `ω∂_ωω`, `Δ*`, `Z*` -/

/-- **[Bra24a, §8.4]**: `∂_ωω T_λ = −(m − 1)T_λ`, `∂_ωω U_λ = 0` for every `λ ∈ ℂ`. -/
theorem angOmegaD_distT_distU (s : ℂ) :
    angOmegaD (distT m s) = -((m : ℂ) - 1) • distT m s ∧ angOmegaD (distU m s) = 0 := by
  rw [angOmegaD_apply, angOmegaD_apply, gammaD_distT, gammaD_distU, sub_self, zero_sub, neg_smul]
  exact ⟨rfl, rfl⟩

/-- **[Bra24a, §8.4]**: `ω∂_ωω T_λ = −(m − 1)ˢU_λ`, `∂_ω ˢU_λ = −(m − 1)T_λ`, `ω∂_ωω U_λ = 0`,
`∂_ω ˢT_λ = 0`. -/
theorem omegaD_angOmegaD_sAngularDeriv (s : ℂ) :
    omegaD (angOmegaD (distT m s)) = -((m : ℂ) - 1) • signumU m s ∧
      sAngularDeriv (signumU m s) = -((m : ℂ) - 1) • distT m s ∧
      omegaD (angOmegaD (distU m s)) = 0 ∧ sAngularDeriv (signumT m s) = 0 := by
  obtain ⟨h1, h2⟩ := angOmegaD_distT_distU (m := m) s
  refine ⟨by rw [h1, omegaD, map_smul, vee_distT], by rw [sAngularDeriv, wedge_signumU, h1],
    by rw [h2, omegaD, map_zero], by rw [sAngularDeriv, wedge_signumT, map_neg, h2, neg_zero]⟩

/-- **[Bra24a, (36)]**: `Δ*T_λ = 0` and `Z*ˢU_λ = 0`. -/
theorem lapBeltramiD_distT_sZStar (s : ℂ) :
    lapBeltramiD (distT m s) = 0 ∧ sZStar (signumU m s) = 0 := by
  have h : lapBeltramiD (distT m s) = 0 := by simp [gammaD_distT]
  exact ⟨h, by rw [← vee_distT, sZStar, signumPartner_vee, h, map_zero]⟩

/-- **[Bra24a, (37)]**: `Δ*U_λ = −(m − 1)U_λ` and `Z*ˢT_λ = −(m − 1)ˢT_λ`. -/
theorem lapBeltramiD_distU_sZStar (s : ℂ) :
    lapBeltramiD (distU m s) = -((m : ℂ) - 1) • distU m s ∧
      sZStar (signumT m s) = -((m : ℂ) - 1) • signumT m s := by
  have h : lapBeltramiD (distU m s) = -((m : ℂ) - 1) • distU m s := by
    simp only [lapBeltramiD_apply, gammaD_distU, map_smul]
    module
  refine ⟨h, ?_⟩
  rw [signumT_eq, map_neg, sZStar, signumPartner_vee, h, map_smul, smul_neg]

/-- **[Bra24a, (38)]**: `Δ*ˢT_λ = 0` and `Z*U_λ = 0`. -/
theorem sLapBeltrami_signumT_zStarD (s : ℂ) :
    sLapBeltrami (signumT m s) = 0 ∧ zStarD (distU m s) = 0 := by
  have h : zStarD (distU m s) = 0 := by
    simp only [zStarD_apply, gammaD_distU, map_smul]
    module
  refine ⟨?_, h⟩
  rw [signumT_eq, map_neg, sLapBeltrami, signumPartner_vee, h, map_zero, neg_zero]

/-- **[Bra24a, (39)]**: `Δ*ˢU_λ = −(m − 1)ˢU_λ` and `Z*T_λ = −(m − 1)T_λ`. -/
theorem sLapBeltrami_signumU_zStarD (s : ℂ) :
    sLapBeltrami (signumU m s) = -((m : ℂ) - 1) • signumU m s ∧
      zStarD (distT m s) = -((m : ℂ) - 1) • distT m s := by
  have h : zStarD (distT m s) = -((m : ℂ) - 1) • distT m s := by
    rw [zStarD_apply, gammaD_distT, map_zero, neg_zero, smul_zero, zero_add, zero_sub, neg_smul]
  refine ⟨?_, h⟩
  rw [← vee_distT, sLapBeltrami, signumPartner_vee, h, map_smul]

/-! ## §8.5: `x⁻¹`, `r⁻¹` and `r⁻²` -/

/-- **[Bra24a, §8.5]**: `x⁻¹T_λ ∋ −U_{λ−1}` for every `λ ∈ ℂ`. -/
theorem neg_distU_mem_divX_distT (s : ℂ) : -distU m (s - 1) ∈ divX (distT m s) := by
  rw [mem_divX, map_neg, vecMulD_distU, neg_neg, sub_add_cancel]

/-- **[Bra24a, §8.5]**: `x⁻¹U_λ ∋ T_{λ−1}` for every `λ ∈ ℂ`. -/
theorem distT_mem_divX_distU (s : ℂ) : distT m (s - 1) ∈ divX (distU m s) := by
  rw [mem_divX, vecMulD_distT, sub_add_cancel]

/-- **[Bra24a, §8.5]**: `r⁻¹T_λ ∋ ˢT_{λ−1}` for every `λ ∈ ℂ`. -/
theorem signumT_mem_radialDivD_distT (s : ℂ) : signumT m (s - 1) ∈ radialDivD (distT m s) :=
  ⟨_, neg_distU_mem_divX_distT s, by rw [map_neg, vee_distU, neg_neg]⟩

/-- **[Bra24a, §8.5]**: `r⁻¹U_λ ∋ ˢU_{λ−1}` for every `λ ∈ ℂ`. -/
theorem signumU_mem_radialDivD_distU (s : ℂ) : signumU m (s - 1) ∈ radialDivD (distU m s) :=
  ⟨_, distT_mem_divX_distU s, vee_distT _⟩

/-- **[Bra24a, §8.5]**: `r⁻¹ˢU_λ ∋ U_{λ−1}` for every `λ ∈ ℂ`. -/
theorem distU_mem_sRadialDiv_signumU (s : ℂ) : distU m (s - 1) ∈ sRadialDiv (signumU m s) :=
  ⟨_, by rw [wedge_signumU]; exact neg_distU_mem_divX_distT s, neg_neg _⟩

/-- **[Bra24a, §8.5]**: `r⁻¹ˢT_λ ∋ T_{λ−1}` for every `λ ∈ ℂ`. -/
theorem distT_mem_sRadialDiv_signumT (s : ℂ) : distT m (s - 1) ∈ sRadialDiv (signumT m s) :=
  ⟨-distT m (s - 1), by rw [wedge_signumT, mem_divX, map_neg, vecMulD_distT, sub_add_cancel],
    neg_neg _⟩

/-- **[Bra24a, §8.5]**: `x⁻¹ˢU_λ ∋ ˢT_{λ−1}` for every `λ ∈ ℂ`. -/
theorem signumT_mem_sDivX_signumU (s : ℂ) : signumT m (s - 1) ∈ sDivX (signumU m s) :=
  ⟨_, by rw [wedge_signumU]; exact neg_distU_mem_divX_distT s, by rw [map_neg, vee_distU, neg_neg]⟩

/-- **[Bra24a, §8.5]**: `x⁻¹ˢT_λ ∋ −ˢU_{λ−1}` for every `λ ∈ ℂ`. -/
theorem neg_signumU_mem_sDivX_signumT (s : ℂ) : -signumU m (s - 1) ∈ sDivX (signumT m s) :=
  ⟨-distT m (s - 1), by rw [wedge_signumT, mem_divX, map_neg, vecMulD_distT, sub_add_cancel],
    by rw [map_neg, vee_distT]⟩

/-- **[Bra24a, §8.5]**, the exceptional `λ = −m + 1`: `x⁻¹U_{−m+1} ∋ T_{−m} + δc` and
`r⁻¹U_{−m+1} ∋ ˢU_{−m} + ωδc` for every constant `c`. -/
theorem mem_divX_radialDivD_distU_one_sub (c : ComplexClifford m) :
    distT m (-(m : ℂ)) + rmulD c (deltaD m) ∈ divX (distU m (1 - m)) ∧
      signumU m (-(m : ℂ)) + omegaD (rmulD c (deltaD m)) ∈ radialDivD (distU m (1 - m)) := by
  have h : distT m (-(m : ℂ)) ∈ divX (distU m (1 - m)) := by
    have := distT_mem_divX_distU (m := m) (1 - m)
    rwa [show (1 : ℂ) - m - 1 = -(m : ℂ) by ring] at this
  exact ⟨add_deltaD_mem_divX h c, ⟨_, add_deltaD_mem_divX h c, by rw [map_add, vee_distT, omegaD]⟩⟩

/-- **[Bra24a, §8.5]**, the exceptional `λ = −m + 1`: `x⁻¹ˢT_{−m+1} ∋ −ˢU_{−m} − ωδc` and
`r⁻¹ˢT_{−m+1} ∋ T_{−m} + δc`. -/
theorem mem_sDivX_sRadialDiv_signumT_one_sub (c : ComplexClifford m) :
    -signumU m (-(m : ℂ)) - omegaD (rmulD c (deltaD m)) ∈ sDivX (signumT m (1 - m)) ∧
      distT m (-(m : ℂ)) + rmulD c (deltaD m) ∈ sRadialDiv (signumT m (1 - m)) := by
  have h : -distT m (-(m : ℂ)) ∈ divX (wedge (signumT m (1 - m))) := by
    rw [wedge_signumT, mem_divX, map_neg, vecMulD_distT, show -(m : ℂ) + 1 = 1 - m by ring]
  refine ⟨⟨_, add_deltaD_mem_divX h (-c), ?_⟩, ⟨_, add_deltaD_mem_divX h (-c), ?_⟩⟩
  · rw [map_add, map_neg, vee_distT, omegaD, show rmulD (-c) (deltaD m) = -rmulD c (deltaD m) by
      ext φ; simp, map_neg]; abel_nf
  · rw [show rmulD (-c) (deltaD m) = -rmulD c (deltaD m) by ext φ; simp]; abel_nf

/-- **[Bra24a, §8.5]**: `r⁻²T_λ ∋ T_{λ−2}`, `r⁻²U_λ ∋ U_{λ−2}` for every `λ ∈ ℂ`. -/
theorem mem_divNormSq_distT_distU (s : ℂ) :
    distT m (s - 2) ∈ divNormSq (distT m s) ∧ distU m (s - 2) ∈ divNormSq (distU m s) := by
  rw [mem_divNormSq, mem_divNormSq, normSqMulD_distT, normSqMulD_distU, sub_add_cancel]
  exact ⟨rfl, rfl⟩

/-- **[Bra24a, §8.5]**: `r⁻²ˢT_λ ∋ ˢT_{λ−2}`, `r⁻²ˢU_λ ∋ ˢU_{λ−2}` for every `λ ∈ ℂ`. -/
theorem mem_sDivNormSq_signumT_signumU (s : ℂ) :
    signumT m (s - 2) ∈ sDivNormSq (signumT m s) ∧
      signumU m (s - 2) ∈ sDivNormSq (signumU m s) := by
  obtain ⟨h1, h2⟩ := mem_divNormSq_distT_distU (m := m) s
  refine ⟨⟨-distU m (s - 2), ?_, ?_⟩, ⟨distT m (s - 2), ?_, vee_distT _⟩⟩
  · rw [wedge_signumT, mem_divNormSq, map_neg, (mem_divNormSq.1 h2)]
  · rw [map_neg, vee_distU, neg_neg]
  · rw [wedge_signumU]; exact h1

/-- **[Bra24a, §8.5]**, the exceptional values: `r⁻²T_{−m+2} ∋ T_{−m} + δc`,
`r⁻²ˢU_{−m+2} ∋ ˢU_{−m} + ωδc`. -/
theorem mem_divNormSq_distT_two_sub (c : ComplexClifford m) :
    distT m (-(m : ℂ)) + rmulD c (deltaD m) ∈ divNormSq (distT m (2 - m)) ∧
      signumU m (-(m : ℂ)) + omegaD (rmulD c (deltaD m)) ∈ sDivNormSq (signumU m (2 - m)) := by
  have h : distT m (-(m : ℂ)) + rmulD c (deltaD m) ∈ divNormSq (distT m (2 - m)) := by
    rw [mem_divNormSq, map_add, normSqMulD_distT, normSqMulD_rmulD, normSqMulD_deltaD, map_zero,
      add_zero]; ring_nf
  exact ⟨h, ⟨_, by rw [wedge_signumU]; exact h, by rw [map_add, vee_distT, omegaD]⟩⟩

/-! ## Radial and signum-radial (Definition 10) -/

/-- **Radial distributions** [Bra24a, Definition 10 (i)], rotation invariance read
infinitesimally: `T` is annihilated by every angular momentum `L_{jk} = xⱼ∂ₖ − xₖ∂ⱼ`, the generators
of the rotations of `ℝ^m`. -/
def IsRadialD (T : CliffordDist m) : Prop := ∀ j k, angMomD j k T = 0

/-- **Signum-radial signumdistributions** [Bra24a, Definition 10 (ii)]: the associated
distribution `ˢU^∧` is radial. -/
def IsSignumRadial (S : CliffordSignum m) : Prop := IsRadialD (wedge S)

/-- **`T_λ` is radial** for every `λ ∈ ℂ` [Bra24a, Definition 10 (i)]. -/
theorem isRadialD_distT (s : ℂ) : IsRadialD (distT m s) := fun j k => angMomD_distT j k s

/-- **`ˢU_λ` is signum-radial** for every `λ ∈ ℂ` [Bra24a, Definition 10 (ii)]. -/
theorem isSignumRadial_signumU (s : ℂ) : IsSignumRadial (signumU m s) := by
  rw [IsSignumRadial, wedge_signumU]; exact isRadialD_distT s

/-! ## Action uniqueness (§6) -/

/-- **Homogeneous distributions of degree `k`** [Bra24a, §6]: `ET = kT`. -/
def IsHomogeneousD (k : ℂ) (T : CliffordDist m) : Prop := eulerD T = k • T

/-- **Signum-radial distributions** [Bra24a, Definition 10 (ii)]: the associated
signumdistribution `ωT` is radial, i.e. `T = ω f(r)` (with constant coefficients); read through the
spherical Dirac operator, `ΓT = (m − 1)T` (`Γω = (m − 1)ω`, `Γ f(r) = 0`). -/
def IsSignumRadialD (T : CliffordDist m) : Prop := gammaD T = ((m : ℂ) - 1) • T

/-- **Radial signumdistributions** [Bra24a, Definition 10 (i)]: `ˢU = f(r)`, i.e. the associated
distribution `ˢU^∧ = −ωˢU` is signum-radial. -/
def IsRadialSignum (S : CliffordSignum m) : Prop := IsSignumRadialD (wedge S)

/-- **The class `S + δc`**: `[x⁻¹T]` as the source parametrizes it, a particular solution `S` of
`xS = T` and the arbitrary constant of [Bra24a, Lemma 1]. -/
def deltaCoset (S : CliffordDist m) : Set (CliffordDist m) :=
  {R | ∃ c : ComplexClifford m, R = S + rmulD c (deltaD m)}

/-- **The class `S + δc + Σⱼ∂ⱼδ cⱼ`**: `[r⁻²T]` as the source parametrizes it, a particular solution
`S` of `r²S = T` and the arbitrary constants of [Bra24a, Proposition 2]. -/
def deltaCoset2 (S : CliffordDist m) : Set (CliffordDist m) :=
  {R | ∃ (c : ComplexClifford m) (c' : Fin m → ComplexClifford m),
    R = S + rmulD c (deltaD m) + ∑ j, rmulD (c' j) (coordDerivD j (deltaD m))}

theorem angMomD_rmulD (a : ComplexClifford m) (j k : Fin m) (T : CliffordDist m) :
    angMomD j k (rmulD a T) = rmulD a (angMomD j k T) := by
  simp [angMomD, rmulD_coordMulD, rmulD_coordDerivD]

theorem gammaD_rmulD (a : ComplexClifford m) (T : CliffordDist m) :
    gammaD (rmulD a T) = rmulD a (gammaD T) := by
  rw [gammaD_apply, gammaD_apply, map_neg, map_sum]
  simp_rw [angMomD_rmulD, lmulD_rmulD]

theorem eulerD_rmulD_deltaD (c : ComplexClifford m) :
    eulerD (rmulD c (deltaD m)) = -(m : ℂ) • rmulD c (deltaD m) := by
  rw [eulerD_rmulD, eulerD_deltaD, map_smul]

/-- `E∂ⱼδ = −(m + 1)∂ⱼδ`. -/
theorem eulerD_coordDerivD_deltaD (j : Fin m) :
    eulerD (coordDerivD j (deltaD m)) = -((m : ℂ) + 1) • coordDerivD j (deltaD m) := by
  rw [eulerD_coordDerivD, eulerD_deltaD, map_smul]; module

theorem eulerD_rmulD_coordDerivD_deltaD (c : ComplexClifford m) (j : Fin m) :
    eulerD (rmulD c (coordDerivD j (deltaD m))) =
      -((m : ℂ) + 1) • rmulD c (coordDerivD j (deltaD m)) := by
  rw [eulerD_rmulD, eulerD_coordDerivD_deltaD, map_smul]

/-- A homogeneous `δc` of degree `d ≠ −m` vanishes. -/
theorem rmulD_deltaD_eq_zero_of_eulerD {c : ComplexClifford m} {d : ℂ} (hd : d ≠ -(m : ℂ))
    (h : eulerD (rmulD c (deltaD m)) = d • rmulD c (deltaD m)) : rmulD c (deltaD m) = 0 := by
  rw [eulerD_rmulD_deltaD] at h
  have h' : (d + m) • rmulD c (deltaD m) = 0 := by
    rw [add_smul, ← h]; module
  exact (smul_eq_zero.1 h').resolve_left fun h0 => hd (by linear_combination h0)

/-- `Γ(δc) = 0`. -/
theorem gammaD_rmulD_deltaD (c : ComplexClifford m) : gammaD (rmulD c (deltaD m)) = 0 := by
  rw [gammaD_rmulD, gammaD_deltaD, map_zero]

/-- A signum-radial `δc` vanishes for `m ≥ 2`. -/
theorem rmulD_deltaD_eq_zero_of_isSignumRadialD (hm : 2 ≤ m) {c : ComplexClifford m}
    (h : IsSignumRadialD (rmulD c (deltaD m))) : rmulD c (deltaD m) = 0 := by
  rw [IsSignumRadialD, gammaD_rmulD_deltaD] at h
  refine (smul_eq_zero.1 h.symm).resolve_left fun h0 => ?_
  have : (m : ℂ) = 1 := by linear_combination h0
  norm_cast at this; omega

/-- `Lₚ_q∂ⱼδ = δ_{qj}∂ₚδ − δ_{pj}∂_qδ`. -/
theorem angMomD_coordDerivD_deltaD (p q j : Fin m) :
    angMomD p q (coordDerivD j (deltaD m)) =
      (if q = j then coordDerivD p (deltaD m) else 0) -
        if p = j then coordDerivD q (deltaD m) else 0 := by
  simp only [angMomD, LinearMap.sub_apply, LinearMap.comp_apply]
  rw [coordMulD_coordDerivD q p, coordMulD_coordDerivD p q, coordMulD_coordDerivD_deltaD p j,
    coordMulD_coordDerivD_deltaD q j]
  by_cases hpq : p = q
  · subst hpq; split_ifs <;> simp
  · simp only [hpq, Ne.symm hpq, ↓reduceIte, sub_zero]
    split_ifs <;> first | exact absurd (‹p = j›.trans ‹q = j›.symm) hpq | simp

/-- `Σⱼ ∂ⱼδ cⱼ`, the `∂δ`-part of the arbitrary constants of `[r⁻²T]`. -/
def deltaDerivSum (c : Fin m → ComplexClifford m) : CliffordDist m :=
  ∑ j, rmulD (c j) (coordDerivD j (deltaD m))

theorem coordMulD_deltaDerivSum (c : Fin m → ComplexClifford m) (l : Fin m) :
    coordMulD l (deltaDerivSum c) = -rmulD (c l) (deltaD m) := by
  simp_rw [deltaDerivSum, map_sum, ← rmulD_coordMulD, coordMulD_coordDerivD_deltaD, map_neg,
    apply_ite (rmulD _), map_zero]
  simp

theorem eulerD_deltaDerivSum (c : Fin m → ComplexClifford m) :
    eulerD (deltaDerivSum c) = -((m : ℂ) + 1) • deltaDerivSum c := by
  simp_rw [deltaDerivSum, map_sum, eulerD_rmulD_coordDerivD_deltaD, Finset.smul_sum]

theorem deltaDerivSum_eq_zero {c : Fin m → ComplexClifford m}
    (h : ∀ l, rmulD (c l) (deltaD m) = 0) : deltaDerivSum c = 0 := by
  simp_rw [deltaDerivSum, rmulD_coordDerivD, h, map_zero, Finset.sum_const_zero]

/-- A homogeneous `δc + Σⱼ∂ⱼδcⱼ` of degree `d ≠ −m − 1` has no `∂δ`-part. -/
theorem deltaDerivSum_eq_zero_of_eulerD {c : ComplexClifford m} {c' : Fin m → ComplexClifford m}
    {d : ℂ} (hd : d ≠ -(m : ℂ) - 1)
    (h : eulerD (rmulD c (deltaD m) + deltaDerivSum c') =
      d • (rmulD c (deltaD m) + deltaDerivSum c')) : deltaDerivSum c' = 0 := by
  refine deltaDerivSum_eq_zero fun l => ?_
  have h1 := congrArg (coordMulD l) h
  rw [map_add, eulerD_rmulD_deltaD, eulerD_deltaDerivSum, map_smul, map_add, map_add, map_smul,
    map_smul, coordMulD_deltaDerivSum, ← rmulD_coordMulD, coordMulD_deltaD, map_zero,
    smul_zero, zero_add, zero_add] at h1
  have h2 : (d + m + 1) • rmulD (c' l) (deltaD m) = 0 := by
    have := congrArg Neg.neg h1; rw [smul_neg, smul_neg, neg_neg, neg_neg] at this
    rw [add_smul, add_smul, ← this]; module
  exact (smul_eq_zero.1 h2).resolve_left fun h0 => hd (by linear_combination h0)

/-- A radial `Σⱼ∂ⱼδcⱼ` vanishes for `m ≥ 2`. -/
theorem deltaDerivSum_eq_zero_of_isRadialD (hm : 2 ≤ m) {c : Fin m → ComplexClifford m}
    (h : IsRadialD (deltaDerivSum c)) : deltaDerivSum c = 0 := by
  refine deltaDerivSum_eq_zero fun p => ?_
  obtain ⟨q, hq⟩ : ∃ q : Fin m, p ≠ q := by
    by_cases hp : p.val = 0
    · exact ⟨⟨1, by omega⟩, fun h => by simp [Fin.ext_iff, hp] at h⟩
    · exact ⟨⟨0, by omega⟩, fun h => hp (by simp [Fin.ext_iff] at h; exact h)⟩
  have h1 := congrArg (coordMulD q) (h p q)
  simp only [deltaDerivSum, map_sum, angMomD_rmulD, angMomD_coordDerivD_deltaD, map_sub,
    apply_ite (rmulD _), map_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, ← rmulD_coordMulD, coordMulD_coordDerivD_deltaD, map_neg, Ne.symm hq] at h1
  simpa using h1

theorem IsHomogeneousD.sub {k : ℂ} {A B : CliffordDist m} (hA : IsHomogeneousD k A)
    (hB : IsHomogeneousD k B) : IsHomogeneousD k (A - B) := by
  rw [IsHomogeneousD, map_sub, hA, hB, smul_sub]

theorem IsSignumRadialD.sub {A B : CliffordDist m} (hA : IsSignumRadialD A)
    (hB : IsSignumRadialD B) : IsSignumRadialD (A - B) := by
  rw [IsSignumRadialD, map_sub, hA, hB, smul_sub]

theorem IsRadialD.sub {A B : CliffordDist m} (hA : IsRadialD A) (hB : IsRadialD B) :
    IsRadialD (A - B) := fun j k => by rw [map_sub, hA j k, hB j k, sub_zero]

/-- `δc` is radial. -/
theorem isRadialD_rmulD_deltaD (c : ComplexClifford m) : IsRadialD (rmulD c (deltaD m)) :=
  fun j k => by
    rw [angMomD_rmulD]
    simp only [angMomD, LinearMap.sub_apply, LinearMap.comp_apply, coordMulD_coordDerivD_deltaD]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]

theorem sub_deltaCoset (S : CliffordDist m) (c₁ c₂ : ComplexClifford m) :
    S + rmulD c₁ (deltaD m) - (S + rmulD c₂ (deltaD m)) = rmulD (c₁ - c₂) (deltaD m) := by
  ext φ; simp [mul_sub]

theorem sub_deltaCoset2 (S : CliffordDist m) (c₁ c₂ : ComplexClifford m)
    (c₁' c₂' : Fin m → ComplexClifford m) :
    S + rmulD c₁ (deltaD m) + ∑ j, rmulD (c₁' j) (coordDerivD j (deltaD m)) -
      (S + rmulD c₂ (deltaD m) + ∑ j, rmulD (c₂' j) (coordDerivD j (deltaD m))) =
      rmulD (c₁ - c₂) (deltaD m) + deltaDerivSum (c₁' - c₂') := by
  simp only [deltaDerivSum, Pi.sub_apply, rmulD_sub_left, Finset.sum_sub_distrib]; abel

/-- **[Bra24a, §6 (i)]**, after [Bra18, Proposition 6]: for a radial `T` the source's class
`[x⁻¹T] = S + δc` has at most one signum-radial member (`m ≥ 2`), `δc` not being signum-radial;
so are `(ω∂_r)T = [−x⁻¹ET]`, `(−r⁻¹∂_ω + (m − 1)r⁻¹ω)T = [x⁻¹(Γ − (m − 1))T]`, `DT`, and, through
`vee`, `∂_rT`, `r⁻¹T`. -/
theorem subsingleton_deltaCoset_isSignumRadialD (hm : 2 ≤ m) (S : CliffordDist m) :
    {R ∈ deltaCoset S | IsSignumRadialD R}.Subsingleton := by
  rintro _ ⟨⟨c₁, rfl⟩, h₁⟩ _ ⟨⟨c₂, rfl⟩, h₂⟩
  have hX := h₁.sub h₂
  rw [sub_deltaCoset] at hX
  rw [← sub_eq_zero, sub_deltaCoset]
  exact rmulD_deltaD_eq_zero_of_isSignumRadialD hm hX

/-- **[Bra24a, §6 (ii)]**, after [Bra18, Proposition 7]: for `k ≠ −m + 1` the source's class
`[x⁻¹T] = S + δc` has at most one member homogeneous of degree `k − 1`, `δ` being homogeneous of
degree `−m`. -/
theorem subsingleton_deltaCoset_isHomogeneousD {k : ℂ} (hk : k ≠ -(m : ℂ) + 1)
    (S : CliffordDist m) : {R ∈ deltaCoset S | IsHomogeneousD (k - 1) R}.Subsingleton := by
  rintro _ ⟨⟨c₁, rfl⟩, h₁⟩ _ ⟨⟨c₂, rfl⟩, h₂⟩
  have hX := h₁.sub h₂
  rw [sub_deltaCoset] at hX
  rw [← sub_eq_zero, sub_deltaCoset]
  exact rmulD_deltaD_eq_zero_of_eulerD (fun h => hk (by linear_combination h)) hX

/-- **[Bra24a, §6 (iii)]**, after [Bra18, Remark 3]: for `k ≠ −m + 1, −m + 2` the source's class
`[r⁻²T] = S + δc + Σⱼ∂ⱼδcⱼ` has at most one member homogeneous of degree `k − 2`, `δ` and `∂ⱼδ`
being homogeneous of degree `−m` and `−m − 1`. -/
theorem subsingleton_deltaCoset2_isHomogeneousD {k : ℂ} (hk₁ : k ≠ -(m : ℂ) + 1)
    (hk₂ : k ≠ -(m : ℂ) + 2) (S : CliffordDist m) :
    {R ∈ deltaCoset2 S | IsHomogeneousD (k - 2) R}.Subsingleton := by
  rintro _ ⟨⟨c₁, c₁', rfl⟩, h₁⟩ _ ⟨⟨c₂, c₂', rfl⟩, h₂⟩
  have hX := h₁.sub h₂
  rw [sub_deltaCoset2] at hX
  rw [← sub_eq_zero, sub_deltaCoset2]
  have h0 := deltaDerivSum_eq_zero_of_eulerD (fun h => hk₁ (by linear_combination h)) hX
  rw [h0, add_zero] at hX ⊢
  exact rmulD_deltaD_eq_zero_of_eulerD (fun h => hk₂ (by linear_combination h)) hX

/-- **[Bra24a, §6 (iv)]**: for `k ≠ −m + 2` the source's class `[r⁻²T] = S + δc + Σⱼ∂ⱼδcⱼ` has
at most one radial member homogeneous of degree `k − 2` (`m ≥ 2`), `Σⱼ∂ⱼδcⱼ` not being radial. -/
theorem subsingleton_deltaCoset2_isRadialD (hm : 2 ≤ m) {k : ℂ} (hk : k ≠ -(m : ℂ) + 2)
    (S : CliffordDist m) :
    {R ∈ deltaCoset2 S | IsRadialD R ∧ IsHomogeneousD (k - 2) R}.Subsingleton := by
  rintro _ ⟨⟨c₁, c₁', rfl⟩, h₁, h₁'⟩ _ ⟨⟨c₂, c₂', rfl⟩, h₂, h₂'⟩
  have hX := h₁'.sub h₂'
  have hR := h₁.sub h₂
  rw [sub_deltaCoset2] at hX hR
  rw [← sub_eq_zero, sub_deltaCoset2]
  have hR' : IsRadialD (deltaDerivSum (c₁' - c₂')) := by
    have := hR.sub (isRadialD_rmulD_deltaD (c₁ - c₂))
    rwa [add_sub_cancel_left] at this
  rw [deltaDerivSum_eq_zero_of_isRadialD hm hR', add_zero] at hX ⊢
  exact rmulD_deltaD_eq_zero_of_eulerD (fun h => hk (by linear_combination h)) hX

/-- **[Bra24a, §6 (v)]**: for `k ≠ −m + 1` the source's class `[r⁻²T] = S + δc + Σⱼ∂ⱼδcⱼ` has
at most one signum-radial member homogeneous of degree `k − 2` (`m ≥ 2`), `δc` not being
signum-radial. -/
theorem subsingleton_deltaCoset2_isSignumRadialD (hm : 2 ≤ m) {k : ℂ} (hk : k ≠ -(m : ℂ) + 1)
    (S : CliffordDist m) :
    {R ∈ deltaCoset2 S | IsSignumRadialD R ∧ IsHomogeneousD (k - 2) R}.Subsingleton := by
  rintro _ ⟨⟨c₁, c₁', rfl⟩, h₁, h₁'⟩ _ ⟨⟨c₂, c₂', rfl⟩, h₂, h₂'⟩
  have hX := h₁'.sub h₂'
  have hR := h₁.sub h₂
  rw [sub_deltaCoset2] at hX hR
  rw [← sub_eq_zero, sub_deltaCoset2]
  rw [deltaDerivSum_eq_zero_of_eulerD (fun h => hk (by linear_combination h)) hX,
    add_zero] at hR ⊢
  exact rmulD_deltaD_eq_zero_of_isSignumRadialD hm hR

/-- **[Bra24a, §6]**: uniqueness passes to the classes of the signum-partner operators,
`P^∨ˢU = [P ˢU^∧]^∨` being the image under `vee`. -/
theorem subsingleton_image_vee {A : Set (CliffordDist m)} (h : A.Subsingleton) :
    (vee '' A).Subsingleton := h.image _

/-- The two coordinates `0 ≠ 1` of `ℝ^m`, `m ≥ 2`. -/
theorem exists_fin_ne (hm : 2 ≤ m) : ∃ i j : Fin m, i ≠ j :=
  ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩

theorem kerVecMulWitness_ne_zero {i j : Fin m} (hij : i ≠ j) : kerVecMulWitness i j ≠ 0 := by
  intro h
  have h1 : coordMulD i (kerVecMulWitness i j) = -lmulD (cliffordE j) (deltaD m) := by
    rw [kerVecMulWitness, map_add, ← lmulD_coordMulD, ← lmulD_coordMulD,
      coordMulD_coordDerivD_deltaD, coordMulD_coordDerivD_deltaD]
    simp [hij]
  rw [h, map_zero] at h1
  have h3 := congrArg (fun T => T (originBumpTest m)) h1
  simp only [LinearMap.zero_apply, LinearMap.neg_apply, lmulD_apply, deltaD_apply,
    originBumpTest_zero, Complex.ofReal_one, one_smul, mul_one, zero_eq_neg] at h3
  have h4 := cliffordE_mul_self j
  rw [h3, zero_mul, zero_eq_neg] at h4
  exact one_ne_zero h4

theorem eulerD_kerVecMulWitness (i j : Fin m) :
    eulerD (kerVecMulWitness i j) = -((m : ℂ) + 1) • kerVecMulWitness i j := by
  rw [kerVecMulWitness, map_add, eulerD_lmulD, eulerD_lmulD, eulerD_coordDerivD_deltaD,
    eulerD_coordDerivD_deltaD, map_smul, map_smul, smul_add]

/-- **[Bra24a, §6 (ii)] fails for the full class `[x⁻¹T] = {S : xS = T}`** (`m ≥ 2`): for the
`δ`, homogeneous of degree `k = −m ≠ −m + 1`, both `(1/m)∂δ` and `(1/m)∂δ + e₁∂₂δ + e₂∂₁δ` solve
`xS = δ` and are homogeneous of degree `−m − 1`; [Bra18, Example 2] `x⁻¹δ = (1/m)∂δ` fails as a
uniqueness statement in the same way. -/
theorem not_subsingleton_divX_homogeneous (hm : 2 ≤ m) :
    ¬ ∀ k : ℂ, k ≠ -(m : ℂ) + 1 → ∀ T : CliffordDist m, IsHomogeneousD k T →
      {S ∈ divX T | IsHomogeneousD (k - 1) S}.Subsingleton := by
  intro h
  obtain ⟨i, j, hij⟩ := exists_fin_ne hm
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hx : vecMulD (diracDeltaPow m 1) = (m : ℂ) • deltaD m := by
    have := vecMulD_diracDeltaPow_succ (m := m) 0
    simpa [diracDeltaPow_zero] using this
  have hA : (1 / (m : ℂ)) • diracDeltaPow m 1 ∈
      {S ∈ divX (deltaD m) | IsHomogeneousD (-(m : ℂ) - 1) S} := by
    refine ⟨by rw [mem_divX, map_smul, hx, smul_smul, one_div_mul_cancel hm0, one_smul], ?_⟩
    rw [IsHomogeneousD, map_smul, eulerD_diracDeltaPow, smul_comm]; congr 1; push_cast; ring
  have hB : (1 / (m : ℂ)) • diracDeltaPow m 1 + kerVecMulWitness i j ∈
      {S ∈ divX (deltaD m) | IsHomogeneousD (-(m : ℂ) - 1) S} := by
    refine ⟨?_, ?_⟩
    · rw [mem_divX, map_add, hA.1, vecMulD_kerVecMulWitness hij, add_zero]
    · rw [IsHomogeneousD, map_add, hA.2, eulerD_kerVecMulWitness, smul_add]; congr 1; congr 1
      ring
  have := h (-(m : ℂ)) (fun h' => by
    have : (0 : ℂ) = 1 := by linear_combination h'
    exact zero_ne_one this) (deltaD m) (by rw [IsHomogeneousD, eulerD_deltaD])
  have hAB := this hA hB
  exact kerVecMulWitness_ne_zero hij (by
    have := congrArg (· - (1 / (m : ℂ)) • diracDeltaPow m 1) hAB
    simpa using this.symm)

/-- `xₖ∂ₐ∂_bδ = −δ_{kb}∂ₐδ − δ_{ka}∂_bδ`. -/
theorem coordMulD_coordDerivD_coordDerivD_deltaD (k a b : Fin m) :
    coordMulD k (coordDerivD a (coordDerivD b (deltaD m))) =
      -(if k = b then coordDerivD a (deltaD m) else 0) -
        if k = a then coordDerivD b (deltaD m) else 0 := by
  rw [coordMulD_coordDerivD a k, coordMulD_coordDerivD_deltaD k b, map_neg,
    apply_ite (coordDerivD a), map_zero]

/-- `r²∂ₐ∂_bδ = 0` for `a ≠ b`. -/
theorem normSqMulD_coordDerivD_coordDerivD_deltaD {a b : Fin m} (hab : a ≠ b) :
    normSqMulD (coordDerivD a (coordDerivD b (deltaD m))) = 0 := by
  rw [normSqMulD_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [coordMulD_coordDerivD_coordDerivD_deltaD]
  by_cases hka : k = a
  · subst hka; simp [hab, coordMulD_coordDerivD_deltaD]
  · by_cases hkb : k = b
    · subst hkb; simp [hka, coordMulD_coordDerivD_deltaD]
    · simp [hka, hkb]

theorem eulerD_coordDerivD_coordDerivD_deltaD (a b : Fin m) :
    eulerD (coordDerivD a (coordDerivD b (deltaD m))) =
      -((m : ℂ) + 2) • coordDerivD a (coordDerivD b (deltaD m)) := by
  rw [eulerD_coordDerivD, eulerD_coordDerivD_deltaD, map_smul]; module

/-- `r²∂²δ = −2mδ`, from `r²Δ = E(E − 1) + (m − 1)E + Δ*`. -/
theorem normSqMulD_diracDeltaPow_two :
    normSqMulD (diracDeltaPow m 2) = -(2 * (m : ℂ)) • deltaD m := by
  have h2 : diracDeltaPow m 2 = -lapD (deltaD m) := by
    rw [diracDeltaPow_succ, diracDeltaPow_succ, diracDeltaPow_zero, diracD_diracD]
  rw [h2, map_neg, normSqMulD_lapD, lapBeltramiD_apply, gammaD_deltaD, map_zero, smul_zero,
    sub_zero, eulerD_deltaD, map_smul, eulerD_deltaD]
  module

/-- **[Bra24a, §6 (iii)] fails for the full class `[r⁻²T] = {S : r²S = T}`** (`m ≥ 2`): for `δ`,
homogeneous of degree `k = −m ≠ −m + 1, −m + 2`, both `−(1/2m)∂²δ` and `−(1/2m)∂²δ + ∂₁∂₂δ` solve
`r²S = δ` and are homogeneous of degree `−m − 2`. -/
theorem not_subsingleton_divNormSq_homogeneous (hm : 2 ≤ m) :
    ¬ ∀ k : ℂ, k ≠ -(m : ℂ) + 1 → k ≠ -(m : ℂ) + 2 → ∀ T : CliffordDist m, IsHomogeneousD k T →
      {S ∈ divNormSq T | IsHomogeneousD (k - 2) S}.Subsingleton := by
  intro h
  obtain ⟨i, j, hij⟩ := exists_fin_ne hm
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  set W := coordDerivD i (coordDerivD j (deltaD m))
  have hW : W ≠ 0 := fun hW0 => by
    have h1 : coordMulD i (coordMulD j W) = deltaD m := by
      simp only [W, coordMulD_coordDerivD_coordDerivD_deltaD, Ne.symm hij, ↓reduceIte,
        sub_zero, map_neg, coordMulD_coordDerivD_deltaD, neg_neg]
    rw [hW0, map_zero, map_zero] at h1
    have h3 := congrArg (fun T => T (originBumpTest m)) h1
    simp only [LinearMap.zero_apply, deltaD_apply, originBumpTest_zero, Complex.ofReal_one,
      one_smul] at h3
    exact zero_ne_one h3
  have hA : -(1 / (2 * (m : ℂ))) • diracDeltaPow m 2 ∈
      {S ∈ divNormSq (deltaD m) | IsHomogeneousD (-(m : ℂ) - 2) S} := by
    refine ⟨?_, ?_⟩
    · rw [mem_divNormSq, map_smul, normSqMulD_diracDeltaPow_two, smul_smul]
      rw [show -(1 / (2 * (m : ℂ))) * -(2 * (m : ℂ)) = 1 by field_simp, one_smul]
    · rw [IsHomogeneousD, map_smul, eulerD_diracDeltaPow, smul_comm]; congr 1; push_cast; ring
  have hB : -(1 / (2 * (m : ℂ))) • diracDeltaPow m 2 + W ∈
      {S ∈ divNormSq (deltaD m) | IsHomogeneousD (-(m : ℂ) - 2) S} := by
    refine ⟨?_, ?_⟩
    · rw [mem_divNormSq, map_add, hA.1, normSqMulD_coordDerivD_coordDerivD_deltaD hij, add_zero]
    · rw [IsHomogeneousD, map_add, hA.2, eulerD_coordDerivD_coordDerivD_deltaD, smul_add]
      congr 2; ring
  have := h (-(m : ℂ)) (fun h' => by
      have : (0 : ℂ) = 1 := by linear_combination h'
      exact zero_ne_one this) (fun h' => by
      have : (0 : ℂ) = 2 := by linear_combination h'
      exact two_ne_zero this.symm) (deltaD m) (by rw [IsHomogeneousD, eulerD_deltaD])
  have hAB := this hA hB
  exact hW (by
    have := congrArg (· - -(1 / (2 * (m : ℂ))) • diracDeltaPow m 2) hAB
    simpa using this.symm)

/-- `ΓT = 0` for a radial `T`. -/
theorem gammaD_eq_zero_of_isRadialD {T : CliffordDist m} (h : IsRadialD T) : gammaD T = 0 := by
  simp [gammaD_apply, h _ _]

/-- **[Bra24a, §6]**: **a radial null-solution of `x` is homogeneous of degree `−m`**, as
`x∂D = −ED − ΓD = −ED` and
`x∂D + ∂xD = −2ED − mD`. -/
theorem eulerD_eq_of_isRadialD_of_vecMulD_eq_zero {D : CliffordDist m} (hR : IsRadialD D)
    (hx : vecMulD D = 0) : eulerD D = -(m : ℂ) • D := by
  have h1 := vecMulD_diracD D
  have h2 := vecMulD_diracD_add D
  rw [gammaD_eq_zero_of_isRadialD hR, sub_zero] at h1
  rw [hx, map_zero, add_zero, h1] at h2
  linear_combination (norm := module) h2

/-- **[Bra24a, §6 (ii)] in the full class, for members with a radial difference**: two solutions
of `xS = T`, homogeneous of degree `k − 1 ≠ −m` and differing by a radial distribution, coincide
— the argument of [Bra18, Proposition 7], valid without [Bra24a, Lemma 1]. -/
theorem eq_of_mem_divX_of_isHomogeneousD {T S₁ S₂ : CliffordDist m} {k : ℂ}
    (hk : k ≠ -(m : ℂ) + 1) (h₁ : S₁ ∈ divX T) (h₂ : S₂ ∈ divX T)
    (hh₁ : IsHomogeneousD (k - 1) S₁) (hh₂ : IsHomogeneousD (k - 1) S₂)
    (hR : IsRadialD (S₁ - S₂)) : S₁ = S₂ := by
  have hE := eulerD_eq_of_isRadialD_of_vecMulD_eq_zero hR (sub_mem_divX_zero h₁ h₂)
  have hH := hh₁.sub hh₂
  rw [IsHomogeneousD, hE] at hH
  have h0 : (k - 1 + m) • (S₁ - S₂) = 0 := by rw [add_smul, ← hH]; module
  exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_left fun h => hk (by linear_combination h))

end CliffordAnalysis
