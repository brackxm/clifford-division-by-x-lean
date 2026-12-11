/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.RadialFamiliesSpherical

/-!
# The cartesian derivatives of `T_λ`, `U_λ`, `ˢT_λ`, `ˢU_λ`

[Bra24a, §9]. The cartesian derivatives `∂ⱼ`, `∂ₖ∂ⱼ` of `T_λ`, `U_λ` and their partners `dⱼ`,
`dₖdⱼ` on `ˢU_λ`, `ˢT_λ` are unique and stated as equalities; `dⱼ`, `dₖdⱼ` on distributions
(`dCoordD`, `dCoordD2`) and `∂ⱼ`, `∂ₖ∂ⱼ` on signumdistributions (`sCoordDerivClass`,
`sCoordDerivClass2`) are equivalence classes and stated as membership of the source's value. The
pairs `j ≠ k` and `j = k` of the source are one statement, the term `if j = k then … else 0` being
the extra part of `∂ⱼ²`, `dⱼ²`. `U_λʲ = xⱼT_{λ−1}` is `distU_eq_sum`, `∂ⱼT_λ = λxⱼT_{λ−2}` and
`∂ⱼT_{−m−2ℓ}` are `coordDerivD_distT`, `coordDerivD_distT_exceptional`.

* the `δ`-calculus: `coordMulD_lapD_iterate_deltaD` (`xⱼΔ^{l+1}δ = −(2l + 2)∂ⱼΔˡδ`),
  `coordMulD_diracDeltaPow_even`, `coordMulD_diracDeltaPow_odd` (`xⱼ∂^{k}δ`),
  `vecMulD_coordDerivD_lapD_iterate_deltaD` (`x∂ⱼΔˡδ = (−1)ˡxⱼ∂^{2l+1}δ`);
* `sCoordDeriv` (`dⱼ` on signumdistributions), `sRmulD` (`ˢU a`); the introduction:
  `sCoordDeriv_comm`, `sum_sCoordDeriv_sq` (`Σⱼdⱼ² = Z`), `zStarD_sub_lapBeltramiD`;
* §9.1: `coordDerivD_distT_neg`, `diracD_distT_exceptional_eq`,
  `sCoordDeriv_signumU`(`_exceptional`, `_neg`), `dCoordD_distT`(`_value_eq`, `_exceptional`,
  `_neg`), `mem_sCoordDerivClass_signumU`(`_exceptional`, `_neg`),
  `omegaD_diracD_lapD_iterate_deltaD`;
* §9.2: `coordDerivD_distU`(`_exceptional`, `_one_sub`), `sCoordDeriv_signumT`(`_one_sub`,
  `_exceptional`), `dCoordD_distU`(`_exceptional`, `_one_sub`, `_one_sub_fixed`), `cStar_determined`
  (`c* = −a_m/m`), `mem_sCoordDerivClass_signumT`(`_exceptional`, `_one_sub`),
  `sVecMul_omegaD_diracDeltaPow_odd`;
* §9.3: `coordDerivD_coordDerivD_distT`(`_two_sub`, `_exceptional`, `_neg`),
  `sCoordDeriv_sCoordDeriv_signumU`(…), `dCoordD2_distT`(`_two_sub`, `_two_sub_fixed`,
  `_exceptional`, `_neg`), `mem_sCoordDerivClass2_signumU`(…), the constants `αⱼ`
  (`sum_sCoordDerivClass2_value_signumU_two_sub`, `alpha_determined`, `alpha_determined_const`);
* §9.4: `coordDerivD_coordDerivD_distU`(`_exceptional`, `_one_sub`),
  `sCoordDeriv_sCoordDeriv_signumT`(…), `dCoordD2_distU`(`_exceptional`, `_one_sub`),
  `mem_sCoordDerivClass2_signumT`(…);
* right actions: `rightVecMulD_distU` (`U_λx = −T_{λ+1}`), `rightDiracD_distU` (`U_λ∂ = ∂U_λ`),
  `rightDiracD_diracD_of_isScalarD`, `rightVecMulD_diracD_distT`, `rightVecMulD_diracDeltaPow_odd`,
  from `rightDiracD_sum_rmulD_of_symm`, `rightVecMulD_sum_rmulD_of_symm` (`∑ₖAₖeₖ` with scalar,
  symmetric `∂ⱼAₖ`, resp. `xⱼAₖ`).

Misprints: the two identities of p. 59 are false and refuted (`commutator_identity_printed_false`:
`dⱼdₖ = dₖdⱼ`, so `Σ_{j<k}eⱼeₖ(dⱼdₖ − dₖdⱼ) = −Γ/r²` fails; `sum_dCoord_sq_printed_false`:
`Σⱼdⱼ² = Δ + (2Γ − (m − 1))/r²`, not `Δ − (m − 1)/r²`); the printed cartesian expressions of
`dₖdⱼ` (not symmetric in `j, k`) and `dⱼ²` (no first order terms) on p. 59 are wrong as well and are
not used. Index misprints corrected: p. 61 `ET_{−m−2ℓ+1}` for `ET_{−m−2ℓ}`; p. 62 `Σ^m_{ℓ=1}` for
`Σ^m_{j=1}`; p. 65 `EU_{−m+2ℓ+1}` for `EU_{−m−2ℓ+1}`; p. 66 `Σ^ℓ_{j=1}` for `Σ^m_{j=1}`. The
source's `xⱼeⱼˢU` (pp. 73–74) is the right product `ˢU xⱼeⱼ`. The step "all `αⱼ` must be equal
to `a_m`" (p. 68) uses the symmetry of the `αⱼ`: the sum condition alone gives `Σⱼαⱼ = m a_m`.

The verifications through `Σⱼ eⱼ(⋯)` on signumdistributions are stated only where they reduce to
`x` or to `ω∂` (`omegaD_diracD_lapD_iterate_deltaD`, `sVecMul_omegaD_diracDeltaPow_odd`,
`cStar_determined`). [Bra24a, Remark 6] for the partner pairs `[D, ∂]`, `[dⱼ, ∂ⱼ]`, with the left
product `sLmul` (`SignumCalculus.lean`): `sDirac_eq_sum_sCoordDerivClass`
(`DˢU = Σⱼ eⱼ∂ⱼˢU + (m − 1)(x/r²)ˢU`), `neg_sum_sCoordDerivClass_sub_mem_sDiracClass`
(`∂ˢU ∋ −Σⱼ eⱼ∂ⱼˢU − 2x⁻¹EˢU`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-! ## Auxiliary calculus -/

/-- `Δ∂ⱼ = ∂ⱼΔ`. -/
theorem lapD_coordDerivD (j : Fin m) (T : CliffordDist m) :
    lapD (coordDerivD j T) = coordDerivD j (lapD T) := by
  rw [lapD_apply, lapD_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [coordDerivD_comm i j, coordDerivD_comm i j]

/-- `Δxⱼ = xⱼΔ + 2∂ⱼ`. -/
theorem lapD_coordMulD (j : Fin m) (T : CliffordDist m) :
    lapD (coordMulD j T) = coordMulD j (lapD T) + (2 : ℂ) • coordDerivD j T := by
  rw [lapD_apply, lapD_apply, map_sum]
  simp only [coordDerivD_coordMulD, map_add, apply_ite (coordDerivD _), map_zero,
    Finset.sum_add_distrib]
  rw [add_assoc]
  congr 1
  simp [two_smul]

/-- `xⱼ∂ = ∂xⱼ − eⱼ`. -/
theorem coordMulD_diracD (j : Fin m) (T : CliffordDist m) :
    coordMulD j (diracD T) = diracD (coordMulD j T) - lmulD (cliffordE j) T := by
  rw [diracD_apply, diracD_apply, map_sum]
  simp only [← lmulD_coordMulD, coordMulD_coordDerivD, map_sub, apply_ite (lmulD _), map_zero,
    Finset.sum_sub_distrib]
  simp

/-- `∂eⱼ = −eⱼ∂ − 2∂ⱼ`. -/
theorem diracD_lmulD_cliffordE (j : Fin m) (T : CliffordDist m) :
    diracD (lmulD (cliffordE j) T) =
      -lmulD (cliffordE j) (diracD T) - (2 : ℂ) • coordDerivD j T := by
  rw [diracD_apply, diracD_apply, map_sum, ← Finset.sum_neg_distrib]
  have h : ∀ i, lmulD (cliffordE i) (coordDerivD i (lmulD (cliffordE j) T)) =
      -lmulD (cliffordE j) (lmulD (cliffordE i) (coordDerivD i T)) -
        if i = j then (2 : ℂ) • coordDerivD j T else 0 := fun i => by
    rw [← lmulD_coordDerivD, lmulD_lmulD, lmulD_lmulD,
      eq_sub_of_add_eq (cliffordE_anticomm (m := m) i j)]
    split_ifs with hij
    · subst hij; ext φ; simp [sub_mul, two_smul, two_mul]
    · ext φ; simp
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib]
  simp [Finset.sum_ite_eq']

/-- `∂∂ⱼ = ∂ⱼ∂`. -/
theorem diracD_coordDerivD (j : Fin m) (T : CliffordDist m) :
    diracD (coordDerivD j T) = coordDerivD j (diracD T) := by
  rw [diracD_apply, diracD_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [coordDerivD_comm i j, lmulD_coordDerivD]

/-- `x∂ⱼ = ∂ⱼx − eⱼ`. -/
theorem vecMulD_coordDerivD (j : Fin m) (T : CliffordDist m) :
    vecMulD (coordDerivD j T) = coordDerivD j (vecMulD T) - lmulD (cliffordE j) T := by
  rw [vecMulD_apply, vecMulD_apply, map_sum]
  simp only [coordMulD_coordDerivD, map_sub, apply_ite (lmulD _), map_zero,
    Finset.sum_sub_distrib, lmulD_coordDerivD]
  simp

/-! ### `δ`-calculus -/

/-- `xⱼΔ^{l+1}δ = −(2l + 2)∂ⱼΔˡδ`. -/
theorem coordMulD_lapD_iterate_deltaD (j : Fin m) (l : ℕ) :
    coordMulD j (lapD^[l + 1] (deltaD m)) =
      -(2 * (l : ℂ) + 2) • coordDerivD j (lapD^[l] (deltaD m)) := by
  induction l with
  | zero =>
    rw [Function.iterate_one, Function.iterate_zero_apply, eq_sub_of_add_eq
      (lapD_coordMulD j (deltaD m)).symm, coordMulD_deltaD, map_zero]
    simp only [Nat.cast_zero, mul_zero, zero_add, zero_sub, neg_smul]
  | succ l ih =>
    rw [Function.iterate_succ_apply', eq_sub_of_add_eq (lapD_coordMulD j _).symm, ih, map_smul,
      lapD_coordDerivD, ← Function.iterate_succ_apply' lapD]
    push_cast
    rw [sub_eq_add_neg, ← neg_smul, ← add_smul]; congr 1; ring

/-- `xⱼ∂ₖΔ^{l+1}δ = −(2l + 2)∂ₖ∂ⱼΔˡδ − δⱼₖΔ^{l+1}δ`. -/
theorem coordMulD_coordDerivD_lapD_iterate_deltaD (j k : Fin m) (l : ℕ) :
    coordMulD j (coordDerivD k (lapD^[l + 1] (deltaD m))) =
      -(2 * (l : ℂ) + 2) • coordDerivD k (coordDerivD j (lapD^[l] (deltaD m))) -
        if j = k then lapD^[l + 1] (deltaD m) else 0 := by
  rw [coordMulD_coordDerivD, coordMulD_lapD_iterate_deltaD, map_smul]

/-- `xⱼ∂δ = −eⱼδ`. -/
theorem coordMulD_diracDeltaPow_one (j : Fin m) :
    coordMulD j (diracDeltaPow m 1) = -lmulD (cliffordE j) (deltaD m) := by
  rw [diracDeltaPow_succ, diracDeltaPow_zero, coordMulD_diracD, coordMulD_deltaD, map_zero,
    zero_sub]

/-- `xⱼ∂^{2l+2}δ = (2l + 2)∂ⱼ∂^{2l}δ`. -/
theorem coordMulD_diracDeltaPow_even (j : Fin m) (l : ℕ) :
    coordMulD j (diracDeltaPow m (2 * l + 2)) =
      (2 * (l : ℂ) + 2) • coordDerivD j (diracDeltaPow m (2 * l)) := by
  induction l with
  | zero =>
    have e1 : diracD (deltaD m) = diracDeltaPow m 1 := rfl
    rw [show 2 * 0 + 2 = 1 + 1 from rfl, diracDeltaPow_succ, coordMulD_diracD,
      coordMulD_diracDeltaPow_one, map_neg, diracD_lmulD_cliffordE, e1]
    simp only [diracDeltaPow_zero, Nat.cast_zero, mul_zero, zero_add]
    match_scalars <;> scalar_close
  | succ l ih =>
    rw [show 2 * (l + 1) + 2 = (2 * l + 2 + 1) + 1 by ring, diracDeltaPow_succ,
      coordMulD_diracD, diracDeltaPow_succ, coordMulD_diracD, ih]
    simp only [map_sub, map_smul, diracD_lmulD_cliffordE, diracD_coordDerivD,
      ← diracDeltaPow_succ]
    rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring]
    match_scalars <;> scalar_close

/-- `xⱼ∂^{2l+3}δ = (2l + 2)∂ⱼ∂^{2l+1}δ − eⱼ∂^{2l+2}δ`. -/
theorem coordMulD_diracDeltaPow_odd (j : Fin m) (l : ℕ) :
    coordMulD j (diracDeltaPow m (2 * l + 3)) =
      (2 * (l : ℂ) + 2) • coordDerivD j (diracDeltaPow m (2 * l + 1)) -
        lmulD (cliffordE j) (diracDeltaPow m (2 * l + 2)) := by
  rw [show 2 * l + 3 = (2 * l + 2) + 1 by ring, diracDeltaPow_succ, coordMulD_diracD,
    coordMulD_diracDeltaPow_even, map_smul, diracD_coordDerivD, ← diracDeltaPow_succ]

/-- `x∂ⱼΔˡδ = (−1)ˡxⱼ∂^{2l+1}δ`: `Δˡδ` is radial. -/
theorem vecMulD_coordDerivD_lapD_iterate_deltaD (j : Fin m) (l : ℕ) :
    vecMulD (coordDerivD j (lapD^[l] (deltaD m))) =
      ((-1 : ℂ) ^ l) • coordMulD j (diracDeltaPow m (2 * l + 1)) := by
  have h := diracDeltaPow_two_mul (m := m) l
  have h' : lapD^[l] (deltaD m) = ((-1 : ℂ) ^ l) • diracDeltaPow m (2 * l) := by
    rw [h, smul_smul, ← mul_pow]; simp
  rw [h', map_smul, map_smul, vecMulD_coordDerivD]
  congr 1
  rcases l with _ | l
  · rw [Nat.mul_zero, diracDeltaPow_zero, vecMulD_deltaD, map_zero, zero_sub,
      coordMulD_diracDeltaPow_one]
  · rw [show 2 * (l + 1) = 2 * l + 2 by ring, vecMulD_diracDeltaPow_even, map_smul,
      show 2 * l + 2 + 1 = 2 * l + 3 by ring, coordMulD_diracDeltaPow_odd]

/-- `x(Ta) = (xT)a`. -/
theorem vecMulD_rmulD (a : ComplexClifford m) (T : CliffordDist m) :
    vecMulD (rmulD a T) = rmulD a (vecMulD T) := by
  simp only [vecMulD_apply, map_sum, ← rmulD_coordMulD, lmulD_rmulD]

/-- `∂(Ta) = (∂T)a`. -/
theorem diracD_rmulD (a : ComplexClifford m) (T : CliffordDist m) :
    diracD (rmulD a T) = rmulD a (diracD T) := by
  simp only [diracD_apply, map_sum, ← rmulD_coordDerivD, lmulD_rmulD]

/-- `eⱼU_μ + U_μeⱼ = −2xⱼT_{μ−1}`. -/
theorem lmulD_add_rmulD_distU (j : Fin m) (s : ℂ) :
    lmulD (cliffordE j) (distU m s) + rmulD (cliffordE j) (distU m s) =
      -(2 : ℂ) • coordMulD j (distT m (s - 1)) := by
  have h : ∀ k : Fin m, lmulD (cliffordE j) (rmulD (cliffordE k) (coordMulD k (distT m (s - 1)))) +
      rmulD (cliffordE j) (rmulD (cliffordE k) (coordMulD k (distT m (s - 1)))) =
      if k = j then -(2 : ℂ) • coordMulD j (distT m (s - 1)) else 0 := fun k => by
    rw [lmulD_rmulD, ((isScalarD_distT (m := m) (s - 1)).coordMulD k).lmulD_eq, rmulD_rmulD,
      rmulD_rmulD, rmulD_add_rmulD, cliffordE_anticomm]
    split_ifs with hjk hkj hkj
    · subst hjk; ext φ; simp [mul_two, two_smul]
    · exact absurd hjk.symm hkj
    · exact absurd hkj.symm hjk
    · ext φ; simp
  rw [distU_eq_sum, map_sum, map_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl
    fun k _ => h k]
  simp

/-! ## Signum-partners for §9 -/

/-- **`dⱼ` on signumdistributions** [Bra24a, Definition 11, §9]: the signum-partner of `∂ⱼ` in
`(∂ⱼ, dⱼ)`, `dⱼ ˢU = (∂ⱼ ˢU^∧)^∨`, uniquely determined. -/
def sCoordDeriv (j : Fin m) : CliffordSignum m →ₗ[ℂ] CliffordSignum m :=
  signumPartner (coordDerivD j)

/-- **`∂ⱼ` on signumdistributions** [Bra24a, Definition 11, §9]: the partner of `dⱼ` in
`[dⱼ, ∂ⱼ]`, an equivalence class. -/
def sCoordDerivClass (j : Fin m) (S : CliffordSignum m) : Set (CliffordSignum m) :=
  signumPartnerSet (dCoordD j) S

/-- The right product `ˢU a` of a signumdistribution by a constant: `(ωT)a = ω(Ta)`. -/
def sRmulD (a : ComplexClifford m) : CliffordSignum m →ₗ[ℂ] CliffordSignum m :=
  signumPartner (rmulD a)

theorem sCoordDeriv_vee (j : Fin m) (T : CliffordDist m) :
    sCoordDeriv j (vee T) = vee (coordDerivD j T) := signumPartner_vee _ _

theorem sRmulD_vee (a : ComplexClifford m) (T : CliffordDist m) :
    sRmulD a (vee T) = vee (rmulD a T) := signumPartner_vee _ _

theorem sCoordDeriv_comm (j k : Fin m) (S : CliffordSignum m) :
    sCoordDeriv j (sCoordDeriv k S) = sCoordDeriv k (sCoordDeriv j S) := by
  simp only [sCoordDeriv, signumPartner_apply, wedge_vee, coordDerivD_comm j k]

theorem mem_sCoordDerivClass_vee {j : Fin m} {T R : CliffordDist m} (h : R ∈ dCoordD j T) :
    vee R ∈ sCoordDerivClass j (vee T) := vee_mem_signumPartnerSet h

/-- **[Bra24a, Remark 6] for the partners `[D, ∂]`, `[dⱼ, ∂ⱼ]`**: `D ˢU = Σⱼ eⱼ∂ⱼˢU +
(m − 1)(x/r²)ˢU`: for every `B ∈ [r⁻²ˢU]` there are `Rⱼ ∈ [∂ⱼˢU]` with
`DˢU = Σⱼ eⱼRⱼ + (m − 1)xB`. -/
theorem sDirac_eq_sum_sCoordDerivClass {S B : CliffordSignum m} (hB : B ∈ sDivNormSq S) :
    ∃ R : Fin m → CliffordSignum m, (∀ j, R j ∈ sCoordDerivClass j S) ∧
      sDirac S = ∑ j, sLmul (cliffordE j) (R j) + ((m : ℂ) - 1) • sVecMul B := by
  obtain ⟨B₀, hB₀, rfl⟩ := hB
  obtain ⟨R, hR, h⟩ := diracD_eq_sum_dCoordD hB₀
  refine ⟨fun j => vee (R j), fun j => ⟨R j, hR j, rfl⟩, ?_⟩
  rw [← vee_wedge S, sDirac_vee, h, map_add, map_sum, map_smul, sVecMul, signumPartner_vee]
  simp_rw [sLmul_vee]

/-- **[Bra24a, Remark 6] for the partners `[D, ∂]`, `[dⱼ, ∂ⱼ]`**: `∂ˢU = −Σⱼ eⱼ∂ⱼˢU − 2x⁻¹EˢU`:
for `B ∈ [r⁻²ˢU]` and every `C ∈ [x⁻¹EˢU]` there are `Rⱼ ∈ [∂ⱼˢU]` with
`−Σⱼ eⱼRⱼ − 2C ∈ [∂ˢU]`. -/
theorem neg_sum_sCoordDerivClass_sub_mem_sDiracClass {S B C : CliffordSignum m}
    (hB : B ∈ sDivNormSq S) (hC : C ∈ sDivX (sEuler S)) :
    ∃ R : Fin m → CliffordSignum m, (∀ j, R j ∈ sCoordDerivClass j S) ∧
      -∑ j, sLmul (cliffordE j) (R j) - (2 : ℂ) • C ∈ sDiracClass S := by
  obtain ⟨B₀, hB₀, rfl⟩ := hB
  obtain ⟨C₀, hC₀, rfl⟩ := hC
  rw [sEuler, signumPartner_apply, wedge_vee] at hC₀
  obtain ⟨R, hR, h⟩ := neg_sum_dCoordD_sub_mem_signumDiracD hB₀ hC₀
  refine ⟨fun j => vee (R j), fun j => ⟨R j, hR j, rfl⟩, ?_⟩
  have := vee_mem_signumPartnerSet (F := signumDiracD) h
  rw [vee_wedge] at this
  simp_rw [sLmul_vee, ← map_sum, ← map_neg, ← map_smul, ← map_sub]
  exact this

/-- `Zˡ(ωT) = ω(ΔˡT)`. -/
theorem sLap_iterate_omegaD (l : ℕ) (T : CliffordDist m) :
    sLap^[l] (omegaD T) = omegaD (lapD^[l] T) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, omegaD, sLap_vee, Function.iterate_succ_apply']; rfl

/-- `dⱼT ∋ x⁻¹(eⱼT) − xⱼ r⁻²T + ∂ⱼT` for any choice of the two quotients. -/
theorem mem_dCoordD {j : Fin m} {T A B : CliffordDist m} (hA : vecMulD A = lmulD (cliffordE j) T)
    (hB : normSqMulD B = T) : A - coordMulD j B + coordDerivD j T ∈ dCoordD j T :=
  ⟨A, hA, B, hB, rfl⟩

/-- `x(−U_{λ−1}eⱼ) = eⱼT_λ`. -/
theorem vecMulD_neg_rmulD_distU (j : Fin m) (s : ℂ) :
    vecMulD (-rmulD (cliffordE j) (distU m (s - 1))) = lmulD (cliffordE j) (distT m s) := by
  rw [map_neg, vecMulD_rmulD, vecMulD_distU, sub_add_cancel, map_neg, neg_neg,
    (isScalarD_distT s).lmulD_eq]

/-- `x(−eⱼT_{λ−1} + 2xⱼU_{λ−2}) = eⱼU_λ`. -/
theorem vecMulD_lmulD_distU_quot (j : Fin m) (s : ℂ) :
    vecMulD (-lmulD (cliffordE j) (distT m (s - 1)) + (2 : ℂ) • coordMulD j (distU m (s - 2))) =
      lmulD (cliffordE j) (distU m s) := by
  have hx : vecMulD (lmulD (cliffordE j) (distT m (s - 1))) =
      -lmulD (cliffordE j) (distU m s) - (2 : ℂ) • coordMulD j (distT m (s - 1)) := by
    rw [vecMulD_apply]
    have h : ∀ i : Fin m, lmulD (cliffordE i) (coordMulD i (lmulD (cliffordE j) (distT m (s - 1))))
        = -lmulD (cliffordE j) (lmulD (cliffordE i) (coordMulD i (distT m (s - 1)))) +
          if i = j then -(2 : ℂ) • coordMulD j (distT m (s - 1)) else 0 := fun i => by
      rw [← lmulD_coordMulD, lmulD_lmulD, lmulD_lmulD, eq_sub_of_add_eq (cliffordE_anticomm i j)]
      split_ifs with hij
      · subst hij; ext φ; simp [sub_mul, two_mul, two_smul]; abel
      · ext φ; simp
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← map_sum, ← vecMulD_apply, vecMulD_distT, sub_add_cancel]
    simp [sub_eq_add_neg]
  rw [map_add, map_neg, hx, map_smul, vecMulD_coordMulD, vecMulD_distU,
    show s - 2 + 1 = s - 1 by ring, map_neg]
  match_scalars <;> scalar_close

/-! ## §9.1: first order partial derivatives of `T_λ` -/

/-- **[Bra24a, §9.1], `ℓ = 0`**: `∂ⱼT_{−m} = −m xⱼT_{−m−2} − (1/m)a_m ∂ⱼδ`. -/
theorem coordDerivD_distT_neg (hm : 0 < m) (j : Fin m) :
    coordDerivD j (distT m (-(m : ℂ))) =
      -(m : ℂ) • coordMulD j (distT m (-(m : ℂ) - 2)) -
        ((sphereArea m / m : ℝ) : ℂ) • coordDerivD j (deltaD m) := by
  have h := coordDerivD_distT_exceptional hm 0 j
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, Function.iterate_zero_apply,
    cmlCoeff_zero hm] at h
  exact h

/-- **[Bra24a, §9.1]**, the verification of (9): `∂T_{−m−2ℓ} = −(m + 2ℓ)xT_{−m−2ℓ−2} −
a_m/C(m, ℓ) ∂Δˡδ`, where `x T_{−m−2ℓ−2} = U_{−m−2ℓ−1}` and `∂Δˡδ = (−1)ˡ∂^{2ℓ+1}δ`
(`omegaD_diracD_lapD_iterate_deltaD`). -/
theorem diracD_distT_exceptional_eq (hm : 0 < m) (l : ℕ) :
    diracD (distT m (-(m : ℂ) - 2 * l)) =
      -((m : ℂ) + 2 * l) • vecMulD (distT m (-(m : ℂ) - 2 * l - 2)) -
        ((sphereArea m / cmlCoeff m l : ℝ) : ℂ) • diracD (lapD^[l] (deltaD m)) := by
  simp only [diracD_apply, vecMulD_apply, coordDerivD_distT_exceptional hm, map_sub, map_smul,
    Finset.sum_sub_distrib, ← Finset.smul_sum]

/-- **[Bra24a, §9.1]**: `dⱼˢU_λ = λxⱼˢU_{λ−2}` for `λ ∉ {−m, −m − 2, …}`. -/
theorem sCoordDeriv_signumU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) (j : Fin m) :
    sCoordDeriv j (signumU m s) = s • sCoordMul j (signumU m (s - 2)) := by
  rw [← vee_distT, sCoordDeriv_vee, coordDerivD_distT hs, map_smul, ← sCoordMul_vee]; rfl

/-- **[Bra24a, §9.1]**: `dⱼZˡ(ωδ) = ω∂ⱼΔˡδ`. -/
theorem sCoordDeriv_sLap_iterate_omegaD_deltaD (j : Fin m) (l : ℕ) :
    sCoordDeriv j (sLap^[l] (omegaD (deltaD m))) =
      omegaD (coordDerivD j (lapD^[l] (deltaD m))) := by
  rw [sLap_iterate_omegaD, omegaD, sCoordDeriv_vee]; rfl

/-- **[Bra24a, §9.1]**: `dⱼˢU_{−m−2ℓ} = −(m + 2ℓ)xⱼˢU_{−m−2ℓ−2} − a_m/C(m, ℓ) ω∂ⱼΔˡδ`. -/
theorem sCoordDeriv_signumU_exceptional (hm : 0 < m) (l : ℕ) (j : Fin m) :
    sCoordDeriv j (signumU m (-(m : ℂ) - 2 * l)) =
      -((m : ℂ) + 2 * l) • sCoordMul j (signumU m (-(m : ℂ) - 2 * l - 2)) -
        ((sphereArea m / cmlCoeff m l : ℝ) : ℂ) • omegaD (coordDerivD j (lapD^[l] (deltaD m))) := by
  rw [← vee_distT, sCoordDeriv_vee, coordDerivD_distT_exceptional hm, map_sub, map_smul,
    map_smul, ← sCoordMul_vee]; rfl

/-- **[Bra24a, §9.1], `ℓ = 0`**: `dⱼˢU_{−m} = −m xⱼˢU_{−m−2} − (1/m)a_m ω∂ⱼδ`. -/
theorem sCoordDeriv_signumU_neg (hm : 0 < m) (j : Fin m) :
    sCoordDeriv j (signumU m (-(m : ℂ))) =
      -(m : ℂ) • sCoordMul j (signumU m (-(m : ℂ) - 2)) -
        ((sphereArea m / m : ℝ) : ℂ) • omegaD (coordDerivD j (deltaD m)) := by
  rw [← vee_distT, sCoordDeriv_vee, coordDerivD_distT_neg hm, map_sub, map_smul,
    map_smul, ← sCoordMul_vee]; rfl

/-- **[Bra24a, §9.1]**: `dⱼT_λ ∋ −U_{λ−1}eⱼ + (λ − 1)xⱼT_{λ−2}` for `λ ∉ {−m, −m − 2, …}`. -/
theorem dCoordD_distT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) (j : Fin m) :
    -rmulD (cliffordE j) (distU m (s - 1)) + (s - 1) • coordMulD j (distT m (s - 2)) ∈
      dCoordD j (distT m s) := by
  have h := mem_dCoordD (j := j) (vecMulD_neg_rmulD_distU j s)
    (show normSqMulD (distT m (s - 2)) = distT m s by rw [normSqMulD_distT, sub_add_cancel])
  rw [coordDerivD_distT hs] at h
  convert h using 1
  match_scalars <;> scalar_close

/-- **[Bra24a, §9.1]**: `−U_{λ−1}eⱼ + (λ − 1)xⱼT_{λ−2} = eⱼU_{λ−1} + (λ + 1)xⱼT_{λ−2}`. -/
theorem dCoordD_distT_value_eq (j : Fin m) (s : ℂ) :
    -rmulD (cliffordE j) (distU m (s - 1)) + (s - 1) • coordMulD j (distT m (s - 2)) =
      lmulD (cliffordE j) (distU m (s - 1)) + (s + 1) • coordMulD j (distT m (s - 2)) := by
  have h := lmulD_add_rmulD_distU (m := m) j (s - 1)
  rw [show s - 1 - 1 = s - 2 by ring] at h
  rw [eq_sub_of_add_eq' h]
  match_scalars <;> scalar_close

/-- **[Bra24a, §9.1]**: `dⱼT_{−m−2ℓ} ∋ −U_{−m−2ℓ−1}eⱼ − (m + 2ℓ + 1)xⱼT_{−m−2ℓ−2} −
a_m/C(m, ℓ) ∂ⱼΔˡδ`. -/
theorem dCoordD_distT_exceptional (hm : 0 < m) (l : ℕ) (j : Fin m) :
    -rmulD (cliffordE j) (distU m (-(m : ℂ) - 2 * l - 1)) -
        ((m : ℂ) + 2 * l + 1) • coordMulD j (distT m (-(m : ℂ) - 2 * l - 2)) -
        ((sphereArea m / cmlCoeff m l : ℝ) : ℂ) • coordDerivD j (lapD^[l] (deltaD m)) ∈
      dCoordD j (distT m (-(m : ℂ) - 2 * l)) := by
  have h := mem_dCoordD (j := j) (vecMulD_neg_rmulD_distU j (-(m : ℂ) - 2 * l))
    (show normSqMulD (distT m (-(m : ℂ) - 2 * l - 2)) = distT m (-(m : ℂ) - 2 * l) by
      rw [normSqMulD_distT, sub_add_cancel])
  rw [coordDerivD_distT_exceptional hm] at h
  convert h using 1
  match_scalars <;> scalar_close

/-- **[Bra24a, §9.1], `ℓ = 0`**: `dⱼT_{−m} ∋ −U_{−m−1}eⱼ − (m + 1)xⱼT_{−m−2} − (1/m)a_m∂ⱼδ`. -/
theorem dCoordD_distT_neg (hm : 0 < m) (j : Fin m) :
    -rmulD (cliffordE j) (distU m (-(m : ℂ) - 1)) -
        ((m : ℂ) + 1) • coordMulD j (distT m (-(m : ℂ) - 2)) -
        ((sphereArea m / m : ℝ) : ℂ) • coordDerivD j (deltaD m) ∈
      dCoordD j (distT m (-(m : ℂ))) := by
  have h := dCoordD_distT_exceptional hm 0 j
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, Function.iterate_zero_apply,
    cmlCoeff_zero hm] at h
  exact h

/-- **[Bra24a, §9.1]**: `∂ⱼˢU_λ ∋ ˢT_{λ−1}eⱼ + (λ − 1)xⱼˢU_{λ−2}` for `λ ∉ {−m, −m − 2, …}`. -/
theorem mem_sCoordDerivClass_signumU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) (j : Fin m) :
    sRmulD (cliffordE j) (signumT m (s - 1)) + (s - 1) • sCoordMul j (signumU m (s - 2)) ∈
      sCoordDerivClass j (signumU m s) := by
  have h := mem_sCoordDerivClass_vee (dCoordD_distT hs j)
  rw [map_add, map_neg, map_smul, ← sRmulD_vee, ← sCoordMul_vee, vee_distU, vee_distT,
    vee_distT, map_neg, neg_neg] at h
  exact h

/-- **[Bra24a, §9.1]**: `∂ⱼˢU_{−m−2ℓ} ∋ ˢT_{−m−2ℓ−1}eⱼ − (m + 2ℓ + 1)xⱼˢU_{−m−2ℓ−2} −
a_m/C(m, ℓ) ω∂ⱼΔˡδ`. -/
theorem mem_sCoordDerivClass_signumU_exceptional (hm : 0 < m) (l : ℕ) (j : Fin m) :
    sRmulD (cliffordE j) (signumT m (-(m : ℂ) - 2 * l - 1)) -
        ((m : ℂ) + 2 * l + 1) • sCoordMul j (signumU m (-(m : ℂ) - 2 * l - 2)) -
        ((sphereArea m / cmlCoeff m l : ℝ) : ℂ) • omegaD (coordDerivD j (lapD^[l] (deltaD m))) ∈
      sCoordDerivClass j (signumU m (-(m : ℂ) - 2 * l)) := by
  have h := mem_sCoordDerivClass_vee (dCoordD_distT_exceptional hm l j)
  rw [map_sub, map_sub, map_neg, map_smul, map_smul, ← sRmulD_vee, ← sCoordMul_vee, vee_distU,
    vee_distT, vee_distT, map_neg, neg_neg] at h
  exact h

/-- **[Bra24a, §9.1], `ℓ = 0`**: `∂ⱼˢU_{−m} ∋ ˢT_{−m−1}eⱼ − (m + 1)xⱼˢU_{−m−2} −
(1/m)a_m ω∂ⱼδ`. -/
theorem mem_sCoordDerivClass_signumU_neg (hm : 0 < m) (j : Fin m) :
    sRmulD (cliffordE j) (signumT m (-(m : ℂ) - 1)) -
        ((m : ℂ) + 1) • sCoordMul j (signumU m (-(m : ℂ) - 2)) -
        ((sphereArea m / m : ℝ) : ℂ) • omegaD (coordDerivD j (deltaD m)) ∈
      sCoordDerivClass j (signumU m (-(m : ℂ))) := by
  have h := mem_sCoordDerivClass_signumU_exceptional hm 0 j
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, Function.iterate_zero_apply,
    cmlCoeff_zero hm] at h
  exact h

/-- **[Bra24a, §9.1]**: `∂Δˡδ = (−1)ˡ∂^{2l+1}δ`, so that, `Δˡδ` being radial,
`Σⱼ eⱼω∂ⱼΔˡδ = ω∂Δˡδ = (−1)ˡω∂^{2l+1}δ`. -/
theorem omegaD_diracD_lapD_iterate_deltaD (l : ℕ) :
    omegaD (diracD (lapD^[l] (deltaD m))) =
      ((-1 : ℂ) ^ l) • omegaD (diracDeltaPow m (2 * l + 1)) := by
  rw [omegaD, omegaD, diracDeltaPow_succ, diracDeltaPow_two_mul, map_smul, map_smul, smul_smul,
    ← mul_pow]
  simp

/-! ## §9.2: first order partial derivatives of `U_λ` -/

theorem neg_mem_dCoordD_neg {j : Fin m} {T R : CliffordDist m} (h : R ∈ dCoordD j T) :
    -R ∈ dCoordD j (-T) := by
  obtain ⟨A, hA, B, hB, rfl⟩ := h
  refine ⟨-A, ?_, -B, neg_mem_divNormSq_neg hB, ?_⟩
  · rw [map_neg]; exact neg_mem_divX_neg hA
  · rw [map_neg, map_neg]; abel

/-- `Σₖ (xₖT_λ)eₖ = U_{λ+1}`. -/
theorem sum_rmulD_coordMulD_distT (s : ℂ) :
    ∑ k, rmulD (cliffordE k) (coordMulD k (distT m s)) = distU m (s + 1) := by
  rw [distU_eq_sum, add_sub_cancel_right]

/-- `Σₖ (xₖxⱼT_λ)eₖ = xⱼU_{λ+1}`. -/
theorem sum_rmulD_coordMulD_coordMulD_distT (j : Fin m) (s : ℂ) :
    ∑ k, rmulD (cliffordE k) (coordMulD k (coordMulD j (distT m s))) =
      coordMulD j (distU m (s + 1)) := by
  rw [← sum_rmulD_coordMulD_distT, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [coordMulD_comm, rmulD_coordMulD]

/-- `∂ⱼU_λ = T_{λ−1}eⱼ + Σₖ (xₖ∂ⱼT_{λ−1})eₖ` for every `λ`. -/
theorem coordDerivD_distU_eq (j : Fin m) (s : ℂ) :
    coordDerivD j (distU m s) = rmulD (cliffordE j) (distT m (s - 1)) +
      ∑ k, rmulD (cliffordE k) (coordMulD k (coordDerivD j (distT m (s - 1)))) := by
  rw [distU_eq_sum, map_sum]
  simp only [← rmulD_coordDerivD, coordDerivD_coordMulD, map_add, apply_ite (rmulD _), map_zero,
    Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  simp

/-- **[Bra24a, §9.2]**: `∂ⱼU_λ = T_{λ−1}eⱼ + (λ − 1)xⱼU_{λ−2}` for `λ ∉ {−m + 1, −m − 1, …}`. -/
theorem coordDerivD_distU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) (j : Fin m) :
    coordDerivD j (distU m s) =
      rmulD (cliffordE j) (distT m (s - 1)) + (s - 1) • coordMulD j (distU m (s - 2)) := by
  have hs' : ∀ l : ℕ, s - 1 ≠ -(m : ℂ) - 2 * l := fun l h => hs l (by rw [← h]; ring)
  rw [coordDerivD_distU_eq, coordDerivD_distT hs']
  simp only [map_smul, ← Finset.smul_sum, sum_rmulD_coordMulD_coordMulD_distT]
  rw [show s - 1 - 2 + 1 = s - 2 by ring]

/-- **[Bra24a, §9.2]**: `∂ⱼU_{−m−2ℓ+1} = T_{−m−2ℓ}eⱼ − (m + 2ℓ)xⱼU_{−m−2ℓ−1} +
(−1)^{ℓ−1} a_m/C(m, ℓ) xⱼ∂^{2ℓ+1}δ`, `(−1)^{ℓ−1} = (−1)^{ℓ+1}`; for `ℓ = 0` the case
`λ = −m + 1` (`coordDerivD_distU_one_sub`). -/
theorem coordDerivD_distU_exceptional (hm : 0 < m) (l : ℕ) (j : Fin m) :
    coordDerivD j (distU m (-(m : ℂ) - 2 * l + 1)) =
      rmulD (cliffordE j) (distT m (-(m : ℂ) - 2 * l)) -
        ((m : ℂ) + 2 * l) • coordMulD j (distU m (-(m : ℂ) - 2 * l - 1)) +
        (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
          coordMulD j (diracDeltaPow m (2 * l + 1)) := by
  have hY : IsScalarD (coordDerivD j (lapD^[l] (deltaD m))) :=
    (isScalarD_deltaD.lapD_iterate l).coordDerivD j
  have hsum : ∑ k, rmulD (cliffordE k) (coordMulD k (coordDerivD j (lapD^[l] (deltaD m)))) =
      ((-1 : ℂ) ^ l) • coordMulD j (diracDeltaPow m (2 * l + 1)) := by
    rw [← vecMulD_coordDerivD_lapD_iterate_deltaD, vecMulD_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [(hY.coordMulD k).lmulD_eq]
  rw [coordDerivD_distU_eq, show -(m : ℂ) - 2 * l + 1 - 1 = -(m : ℂ) - 2 * l by ring,
    coordDerivD_distT_exceptional hm]
  simp only [map_sub, map_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
    sum_rmulD_coordMulD_coordMulD_distT, hsum]
  rw [show -(m : ℂ) - 2 * l - 2 + 1 = -(m : ℂ) - 2 * l - 1 by ring, smul_smul]
  match_scalars <;> scalar_close

/-- **[Bra24a, §9.2]**: `∂ⱼU_{−m+1} = T_{−m}eⱼ − m xⱼU_{−m−1} + (1/m)a_m δeⱼ`. -/
theorem coordDerivD_distU_one_sub (hm : 0 < m) (j : Fin m) :
    coordDerivD j (distU m (1 - m)) =
      rmulD (cliffordE j) (distT m (-(m : ℂ))) - (m : ℂ) • coordMulD j (distU m (-(m : ℂ) - 1)) +
        ((sphereArea m / m : ℝ) : ℂ) • rmulD (cliffordE j) (deltaD m) := by
  have h := coordDerivD_distU_exceptional hm 0 j
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, zero_add, pow_one, cmlCoeff_zero hm,
    coordMulD_diracDeltaPow_one, isScalarD_deltaD.lmulD_eq] at h
  rw [show (1 : ℂ) - m = -(m : ℂ) + 1 by ring, h]
  match_scalars <;> scalar_close

/-- **[Bra24a, §9.2]**: `dⱼˢT_λ = −ˢU_{λ−1}eⱼ + (λ − 1)xⱼˢT_{λ−2}` for
`λ ∉ {−m + 1, −m − 1, …}`. -/
theorem sCoordDeriv_signumT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) (j : Fin m) :
    sCoordDeriv j (signumT m s) =
      -sRmulD (cliffordE j) (signumU m (s - 1)) + (s - 1) • sCoordMul j (signumT m (s - 2)) := by
  rw [signumT_eq, signumT_eq, map_neg, sCoordDeriv_vee, coordDerivD_distU hs, map_add, map_smul,
    ← sRmulD_vee, ← sCoordMul_vee, vee_distT, map_neg]
  module

/-- **[Bra24a, §9.2]**: `dⱼˢT_{−m+1} = −ˢU_{−m}eⱼ − m xⱼˢT_{−m−1} + (1/m)a_m xⱼDωδ =
−ˢU_{−m}eⱼ − m xⱼˢT_{−m−1} − (1/m)a_m ωδ eⱼ`. -/
theorem sCoordDeriv_signumT_one_sub (hm : 0 < m) (j : Fin m) :
    sCoordDeriv j (signumT m (1 - m)) =
      -sRmulD (cliffordE j) (signumU m (-(m : ℂ))) -
        (m : ℂ) • sCoordMul j (signumT m (-(m : ℂ) - 1)) -
        ((sphereArea m / m : ℝ) : ℂ) • sRmulD (cliffordE j) (omegaD (deltaD m)) := by
  rw [signumT_eq, signumT_eq, map_neg, sCoordDeriv_vee, coordDerivD_distU_one_sub hm, map_add,
    map_sub, map_smul, map_smul, ← sRmulD_vee, ← sCoordMul_vee, ← sRmulD_vee, vee_distT, map_neg]
  rw [omegaD]; module

/-- `D^{k}ωδ = ω∂^{k}δ`. -/
theorem sDirac_iterate_omegaD_deltaD (k : ℕ) :
    sDirac^[k] (omegaD (deltaD m)) = omegaD (diracDeltaPow m k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, omegaD, sDirac_vee, ← diracDeltaPow_succ]; rfl

/-- **[Bra24a, §9.2]**: `dⱼˢT_{−m−2ℓ+1} = −ˢU_{−m−2ℓ}eⱼ − (m + 2ℓ)xⱼˢT_{−m−2ℓ−1} +
(−1)ˡ a_m/C(m, ℓ) ω xⱼ∂^{2ℓ+1}δ`, and `xⱼD^{2ℓ+1}ωδ = ωxⱼ∂^{2ℓ+1}δ`. -/
theorem sCoordDeriv_signumT_exceptional (hm : 0 < m) (l : ℕ) (j : Fin m) :
    sCoordDeriv j (signumT m (-(m : ℂ) - 2 * l + 1)) =
      -sRmulD (cliffordE j) (signumU m (-(m : ℂ) - 2 * l)) -
        ((m : ℂ) + 2 * l) • sCoordMul j (signumT m (-(m : ℂ) - 2 * l - 1)) +
        (((-1) ^ l * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
          omegaD (coordMulD j (diracDeltaPow m (2 * l + 1))) ∧
    sCoordMul j (sDirac^[2 * l + 1] (omegaD (deltaD m))) =
      omegaD (coordMulD j (diracDeltaPow m (2 * l + 1))) := by
  refine ⟨?_, by rw [sDirac_iterate_omegaD_deltaD, omegaD, sCoordMul_vee]; rfl⟩
  rw [← vee_distT]
  simp only [signumT_eq, map_neg, map_add, map_sub, map_smul, sCoordDeriv_vee, sRmulD_vee,
    sCoordMul_vee, omegaD, coordDerivD_distU_exceptional hm]
  match_scalars <;> scalar_close

/-- **[Bra24a, §9.2]**: `dⱼU_λ ∋ λxⱼU_{λ−2}` for `λ ∉ {−m + 1, −m − 1, …}`. -/
theorem dCoordD_distU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) (j : Fin m) :
    s • coordMulD j (distU m (s - 2)) ∈ dCoordD j (distU m s) := by
  have h := mem_dCoordD (j := j) (vecMulD_lmulD_distU_quot j s)
    (show normSqMulD (distU m (s - 2)) = distU m s by rw [normSqMulD_distU, sub_add_cancel])
  rw [coordDerivD_distU hs, (isScalarD_distT (s - 1)).lmulD_eq] at h
  convert h using 1
  match_scalars <;> scalar_close

/-- **[Bra24a, §9.2]**: `dⱼU_{−m−2ℓ+1} ∋ −(m + 2ℓ − 1)xⱼU_{−m−2ℓ−1} +
(−1)^{ℓ−1} a_m/C(m, ℓ) xⱼ∂^{2ℓ+1}δ`; for `ℓ = 0` this is the case `λ = −m + 1` with
`c* = −a_m/m`. -/
theorem dCoordD_distU_exceptional (hm : 0 < m) (l : ℕ) (j : Fin m) :
    -((m : ℂ) + 2 * l - 1) • coordMulD j (distU m (-(m : ℂ) - 2 * l - 1)) +
        (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
          coordMulD j (diracDeltaPow m (2 * l + 1)) ∈
      dCoordD j (distU m (-(m : ℂ) - 2 * l + 1)) := by
  have h := mem_dCoordD (j := j) (vecMulD_lmulD_distU_quot j (-(m : ℂ) - 2 * l + 1))
    (show normSqMulD (distU m (-(m : ℂ) - 2 * l + 1 - 2)) = distU m (-(m : ℂ) - 2 * l + 1) by
      rw [normSqMulD_distU, sub_add_cancel])
  rw [coordDerivD_distU_exceptional hm, show -(m : ℂ) - 2 * l + 1 - 1 = -(m : ℂ) - 2 * l by ring,
    show -(m : ℂ) - 2 * l + 1 - 2 = -(m : ℂ) - 2 * l - 1 by ring,
    (isScalarD_distT (-(m : ℂ) - 2 * l)).lmulD_eq] at h
  convert h using 1
  match_scalars <;> scalar_close

/-- **[Bra24a, §9.2]**: `dⱼU_{−m+1} ∋ −(m − 1)xⱼU_{−m−1} + c* xⱼ∂δ` for every constant `c*`: the
action of `dⱼ` on `U_{−m+1}` is not uniquely determined. -/
theorem dCoordD_distU_one_sub (hm : 0 < m) (j : Fin m) (c : ℂ) :
    -((m : ℂ) - 1) • coordMulD j (distU m (-(m : ℂ) - 1)) + c • coordMulD j (diracDeltaPow m 1) ∈
      dCoordD j (distU m (1 - m)) := by
  have hq := add_deltaD_mem_divX (show -lmulD (cliffordE j) (distT m (1 - m - 1)) +
      (2 : ℂ) • coordMulD j (distU m (1 - m - 2)) ∈ divX (lmulD (cliffordE j) (distU m (1 - m)))
      from vecMulD_lmulD_distU_quot j (1 - m))
    (-(c + ((sphereArea m / m : ℝ) : ℂ)) • cliffordE j)
  have h := mem_dCoordD hq
    (show normSqMulD (distU m (1 - m - 2)) = distU m (1 - m) by
      rw [normSqMulD_distU, sub_add_cancel])
  rw [coordDerivD_distU_one_sub hm, show (1 : ℂ) - m - 1 = -(m : ℂ) by ring,
    show (1 : ℂ) - m - 2 = -(m : ℂ) - 1 by ring, (isScalarD_distT (-(m : ℂ))).lmulD_eq,
    rmulD_smul_deltaD] at h
  rw [coordMulD_diracDeltaPow_one, isScalarD_deltaD.lmulD_eq]
  convert h using 1
  match_scalars <;> scalar_close

/-- **[Bra24a, §9.2]**: with `c* = −a_m/m`, `dⱼU_{−m+1} ∋ −(m − 1)xⱼU_{−m−1} − (1/m)a_m xⱼ∂δ`. -/
theorem dCoordD_distU_one_sub_fixed (hm : 0 < m) (j : Fin m) :
    -((m : ℂ) - 1) • coordMulD j (distU m (-(m : ℂ) - 1)) -
        ((sphereArea m / m : ℝ) : ℂ) • coordMulD j (diracDeltaPow m 1) ∈
      dCoordD j (distU m (1 - m)) := by
  have h := dCoordD_distU_one_sub hm j (-((sphereArea m / m : ℝ) : ℂ))
  convert h using 1; module

theorem omegaD_deltaD_ne_zero : omegaD (deltaD m) ≠ 0 := by
  intro h
  have h1 : deltaD m = 0 := vee_injective (by rw [← omegaD, h, map_zero])
  have h2 := (rmulD_deltaD_eq_zero_iff (m := m) 1).1 (by rw [rmulD_one, h1])
  exact one_ne_zero h2

/-- **[Bra24a, §9.2]: `c* = −a_m/m`**. With `∂ⱼˢT_{−m+1} = −(m − 1)xⱼˢT_{−m−1} + c* xⱼ∂_rδ`,
summing `Σⱼ eⱼ(⋯)` gives `∂ˢT_{−m+1} = −(m − 1)xˢT_{−m−1} + c* x∂_rδ`; this equals the value
`−(m − 1)ˢU_{−m} + a_m ωδ` of [Bra24a, (90)] if and only if `c* = −a_m/m`. -/
theorem cStar_determined (hm : 0 < m) (c : ℂ) :
    -((m : ℂ) - 1) • sVecMul (signumT m (-(m : ℂ) - 1)) + c • sVecMul (radialDerivDelta m) =
        -((m : ℂ) - 1) • signumU m (-(m : ℂ)) + ((sphereArea m : ℝ) : ℂ) • omegaD (deltaD m) ↔
      c = -((sphereArea m / m : ℝ) : ℂ) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hx : sVecMul (radialDerivDelta m) = -(m : ℂ) • omegaD (deltaD m) := by
    rw [radialDerivDelta, map_neg, omegaD, sVecMul, signumPartner_vee, vecMulD_diracDeltaPow_one,
      map_smul, neg_smul]; rfl
  rw [sVecMul_signumT, show -(m : ℂ) - 1 + 1 = -(m : ℂ) by ring, hx, smul_smul, add_right_inj]
  constructor
  · intro h
    have h2 : (c * -(m : ℂ) - ((sphereArea m : ℝ) : ℂ)) • omegaD (deltaD m) = 0 := by
      rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · push_cast; field_simp; linear_combination -h3
    · exact absurd h3 omegaD_deltaD_ne_zero
  · rintro rfl; congr 1; push_cast; field_simp

/-- **[Bra24a, §9.2]**: `∂ⱼˢT_λ ∋ λxⱼˢT_{λ−2}` for `λ ∉ {−m + 1, −m − 1, …}`. -/
theorem mem_sCoordDerivClass_signumT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1)
    (j : Fin m) : s • sCoordMul j (signumT m (s - 2)) ∈ sCoordDerivClass j (signumT m s) := by
  have h := mem_sCoordDerivClass_vee (neg_mem_dCoordD_neg (dCoordD_distU hs j))
  rw [signumT_eq_vee, signumT_eq_vee, sCoordMul_vee, ← map_smul]
  convert h using 2
  rw [map_neg, smul_neg]

/-- **[Bra24a, §9.2]**: `∂ⱼˢT_{−m−2ℓ+1} ∋ −(m + 2ℓ − 1)xⱼˢT_{−m−2ℓ−1} +
(−1)ˡ a_m/C(m, ℓ) ω xⱼ∂^{2ℓ+1}δ`. -/
theorem mem_sCoordDerivClass_signumT_exceptional (hm : 0 < m) (l : ℕ) (j : Fin m) :
    -((m : ℂ) + 2 * l - 1) • sCoordMul j (signumT m (-(m : ℂ) - 2 * l - 1)) +
        (((-1) ^ l * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
          omegaD (coordMulD j (diracDeltaPow m (2 * l + 1))) ∈
      sCoordDerivClass j (signumT m (-(m : ℂ) - 2 * l + 1)) := by
  have h := mem_sCoordDerivClass_vee (neg_mem_dCoordD_neg (dCoordD_distU_exceptional hm l j))
  rw [signumT_eq_vee, signumT_eq_vee, sCoordMul_vee, omegaD]
  convert h using 1
  simp only [map_neg, map_add, map_smul, neg_add, smul_neg]
  match_scalars <;> scalar_close

/-- **[Bra24a, §9.2]**: `∂ⱼˢT_{−m+1} ∋ −(m − 1)xⱼˢT_{−m−1} + (1/m)a_m xⱼω∂δ`. -/
theorem mem_sCoordDerivClass_signumT_one_sub (hm : 0 < m) (j : Fin m) :
    -((m : ℂ) - 1) • sCoordMul j (signumT m (-(m : ℂ) - 1)) +
        ((sphereArea m / m : ℝ) : ℂ) • sCoordMul j (omegaD (diracDeltaPow m 1)) ∈
      sCoordDerivClass j (signumT m (1 - m)) := by
  have h := mem_sCoordDerivClass_signumT_exceptional hm 0 j
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, pow_zero, one_mul, cmlCoeff_zero hm,
    zero_add] at h
  rw [show (1 : ℂ) - m = -(m : ℂ) + 1 by ring, omegaD, sCoordMul_vee]
  exact h

/-- **[Bra24a, §9.2]**: `Σⱼ eⱼωxⱼ∂^{2ℓ+1}δ = xω∂^{2ℓ+1}δ = (m + 2ℓ)ω∂^{2ℓ}δ`. -/
theorem sVecMul_omegaD_diracDeltaPow_odd (l : ℕ) :
    sVecMul (omegaD (diracDeltaPow m (2 * l + 1))) =
      ((m : ℂ) + 2 * l) • omegaD (diracDeltaPow m (2 * l)) := by
  rw [omegaD, sVecMul, signumPartner_vee, vecMulD_diracDeltaPow_odd, map_smul]; rfl

/-! ## §9.3: second order partial derivatives of `T_λ` -/

/-- **[Bra24a, §9.3]**: `∂ₖ∂ⱼT_λ = λ(λ − 2)xₖxⱼT_{λ−4}` (`j ≠ k`) and
`∂ⱼ²T_λ = λ(λ − 2)xⱼ²T_{λ−4} + λT_{λ−2}`, for `λ ∉ {−m + 2, −m, −m − 2, …}`. -/
theorem coordDerivD_coordDerivD_distT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2)
    (j k : Fin m) :
    coordDerivD k (coordDerivD j (distT m s)) =
      (s * (s - 2)) • coordMulD k (coordMulD j (distT m (s - 4))) +
        if j = k then s • distT m (s - 2) else 0 := by
  have hs1 : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l := fun l h => hs (l + 1) (by rw [h]; push_cast; ring)
  have hs2 : ∀ l : ℕ, s - 2 ≠ -(m : ℂ) - 2 * l := fun l h => hs l (by linear_combination h)
  rw [coordDerivD_distT hs1, map_smul, coordDerivD_coordMulD, coordDerivD_distT hs2,
    show s - 2 - 2 = s - 4 by ring, map_smul, coordMulD_comm j k]
  split_ifs <;> match_scalars <;> scalar_close

/-- **[Bra24a, §9.3]**: `dₖdⱼˢU_λ = λ(λ − 2)xₖxⱼˢU_{λ−4}` (`j ≠ k`) and
`dⱼ²ˢU_λ = λ(λ − 2)xⱼ²ˢU_{λ−4} + λˢU_{λ−2}`, for `λ ∉ {−m + 2, −m, −m − 2, …}`. -/
theorem sCoordDeriv_sCoordDeriv_signumU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2)
    (j k : Fin m) :
    sCoordDeriv k (sCoordDeriv j (signumU m s)) =
      (s * (s - 2)) • sCoordMul k (sCoordMul j (signumU m (s - 4))) +
        if j = k then s • signumU m (s - 2) else 0 := by
  simp only [← vee_distT, sCoordDeriv_vee, sCoordMul_vee, coordDerivD_coordDerivD_distT hs]
  split_ifs <;> simp

/-- **[Bra24a, §9.3]**, `λ = −m + 2`: `∂ₖ∂ⱼT_{−m+2} = m(m − 2)xₖxⱼT_{−m−2}` (`j ≠ k`) and
`∂ⱼ²T_{−m+2} = m(m − 2)xⱼ²T_{−m−2} − (m − 2)T_{−m} − ((m − 2)/m)a_m δ`. -/
theorem coordDerivD_coordDerivD_distT_two_sub (hm : 0 < m) (j k : Fin m) :
    coordDerivD k (coordDerivD j (distT m (2 - m))) =
      ((m : ℂ) * (m - 2)) • coordMulD k (coordMulD j (distT m (-(m : ℂ) - 2))) +
        if j = k then -((m : ℂ) - 2) • distT m (-(m : ℂ)) -
          (((m - 2) / m * sphereArea m : ℝ) : ℂ) • deltaD m else 0 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [coordDerivD_distT ClassicalAnalysis.two_sub_ne_exceptional, map_smul, show (2 : ℂ) - m - 2 = -(m : ℂ) by ring,
    coordDerivD_coordMulD, coordDerivD_distT_neg hm, map_sub, map_smul, map_smul,
    coordMulD_coordDerivD_deltaD, coordMulD_comm j k]
  split_ifs <;> match_scalars <;> scalar_close

/-- **[Bra24a, §9.3]**, `λ = −m + 2`: `dₖdⱼˢU_{−m+2} = m(m − 2)xₖxⱼˢU_{−m−2}` (`j ≠ k`) and
`dⱼ²ˢU_{−m+2} = m(m − 2)xⱼ²ˢU_{−m−2} − (m − 2)ˢU_{−m} − ((m − 2)/m)a_m ωδ`. -/
theorem sCoordDeriv_sCoordDeriv_signumU_two_sub (hm : 0 < m) (j k : Fin m) :
    sCoordDeriv k (sCoordDeriv j (signumU m (2 - m))) =
      ((m : ℂ) * (m - 2)) • sCoordMul k (sCoordMul j (signumU m (-(m : ℂ) - 2))) +
        if j = k then -((m : ℂ) - 2) • signumU m (-(m : ℂ)) -
          (((m - 2) / m * sphereArea m : ℝ) : ℂ) • omegaD (deltaD m) else 0 := by
  simp only [← vee_distT, sCoordDeriv_vee, sCoordMul_vee, omegaD,
    coordDerivD_coordDerivD_distT_two_sub hm]
  split_ifs <;> simp

/-- **[Bra24a, §9.3]**, `λ = −m − 2ℓ`: `∂ₖ∂ⱼT_{−m−2ℓ} = (m + 2ℓ)(m + 2ℓ + 2)xₖxⱼT_{−m−2ℓ−4} −
(2m + 4ℓ + 2)/((m + 2ℓ + 2)C(m, ℓ)) a_m ∂ₖ∂ⱼΔˡδ` (`j ≠ k`), and `∂ⱼ²T_{−m−2ℓ}` has the further
terms `−(m + 2ℓ)T_{−m−2ℓ−2} − (m + 2ℓ)/C(m, ℓ + 1) a_m Δ^{ℓ+1}δ`. -/
theorem coordDerivD_coordDerivD_distT_exceptional (hm : 0 < m) (l : ℕ) (j k : Fin m) :
    coordDerivD k (coordDerivD j (distT m (-(m : ℂ) - 2 * l))) =
      (((m : ℂ) + 2 * l) * (m + 2 * l + 2)) •
          coordMulD k (coordMulD j (distT m (-(m : ℂ) - 2 * l - 4))) -
        (((2 * m + 4 * l + 2) / ((m + 2 * l + 2) * cmlCoeff m l) * sphereArea m : ℝ) : ℂ) •
          coordDerivD k (coordDerivD j (lapD^[l] (deltaD m))) +
        if j = k then -((m : ℂ) + 2 * l) • distT m (-(m : ℂ) - 2 * l - 2) -
          (((m + 2 * l) / cmlCoeff m (l + 1) * sphereArea m : ℝ) : ℂ) •
            lapD^[l + 1] (deltaD m) else 0 := by
  have hC := cmlCoeff_ne_zero hm l
  have hm2 : (m : ℝ) + 2 * l + 2 ≠ 0 := by positivity
  have e := coordDerivD_distT_exceptional hm (l + 1) k
  rw [show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) = -(m : ℂ) - 2 * l - 2 by push_cast; ring,
    show -(m : ℂ) - 2 * l - 2 - 2 = -(m : ℂ) - 2 * l - 4 by ring] at e
  rw [coordDerivD_distT_exceptional hm, map_sub, map_smul, map_smul, coordDerivD_coordMulD, e,
    map_sub, map_smul, map_smul, coordMulD_coordDerivD_lapD_iterate_deltaD, coordMulD_comm j k,
    cmlCoeff_succ hm]
  have hC' : ((cmlCoeff m l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hC
  have hm2' : ((m : ℂ) + 2 * l + 2) ≠ 0 := by exact_mod_cast hm2
  have hl : ((l : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero l
  split_ifs <;> match_scalars <;> scalar_close

/-- **[Bra24a, §9.3]**, `λ = −m − 2ℓ`: `dₖdⱼˢU_{−m−2ℓ} = (m + 2ℓ)(m + 2ℓ + 2)xₖxⱼˢU_{−m−2ℓ−4} −
(2m + 4ℓ + 2)/((m + 2ℓ + 2)C(m, ℓ)) a_m ω∂ₖ∂ⱼΔˡδ` (`j ≠ k`), and `dⱼ²ˢU_{−m−2ℓ}` has the further
terms `−(m + 2ℓ)ˢU_{−m−2ℓ−2} − (m + 2ℓ)/C(m, ℓ + 1) a_m ωΔ^{ℓ+1}δ`. -/
theorem sCoordDeriv_sCoordDeriv_signumU_exceptional (hm : 0 < m) (l : ℕ) (j k : Fin m) :
    sCoordDeriv k (sCoordDeriv j (signumU m (-(m : ℂ) - 2 * l))) =
      (((m : ℂ) + 2 * l) * (m + 2 * l + 2)) •
          sCoordMul k (sCoordMul j (signumU m (-(m : ℂ) - 2 * l - 4))) -
        (((2 * m + 4 * l + 2) / ((m + 2 * l + 2) * cmlCoeff m l) * sphereArea m : ℝ) : ℂ) •
          omegaD (coordDerivD k (coordDerivD j (lapD^[l] (deltaD m)))) +
        if j = k then -((m : ℂ) + 2 * l) • signumU m (-(m : ℂ) - 2 * l - 2) -
          (((m + 2 * l) / cmlCoeff m (l + 1) * sphereArea m : ℝ) : ℂ) •
            omegaD (lapD^[l + 1] (deltaD m)) else 0 := by
  simp only [← vee_distT, sCoordDeriv_vee, sCoordMul_vee, omegaD,
    coordDerivD_coordDerivD_distT_exceptional hm]
  split_ifs <;> simp

/-- **[Bra24a, §9.3]**, `λ = −m`: `∂ₖ∂ⱼT_{−m} = m(m + 2)xₖxⱼT_{−m−4} −
(2m + 2)/(m(m + 2)) a_m ∂ₖ∂ⱼδ` (`j ≠ k`), and `∂ⱼ²T_{−m}` has the further terms
`−mT_{−m−2} − 1/(2(m + 2)) a_m Δδ`. -/
theorem coordDerivD_coordDerivD_distT_neg (hm : 0 < m) (j k : Fin m) :
    coordDerivD k (coordDerivD j (distT m (-(m : ℂ)))) =
      ((m : ℂ) * (m + 2)) • coordMulD k (coordMulD j (distT m (-(m : ℂ) - 4))) -
        (((2 * m + 2) / (m * (m + 2)) * sphereArea m : ℝ) : ℂ) •
          coordDerivD k (coordDerivD j (deltaD m)) +
        if j = k then -(m : ℂ) • distT m (-(m : ℂ) - 2) -
          ((1 / (2 * (m + 2)) * sphereArea m : ℝ) : ℂ) • lapD (deltaD m) else 0 := by
  have h := coordDerivD_coordDerivD_distT_exceptional hm 0 j k
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, Function.iterate_zero_apply,
    zero_add, Function.iterate_one, cmlCoeff_succ hm, cmlCoeff_zero hm] at h
  rw [h]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hm'' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hm2' : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast hm2
  split_ifs <;> match_scalars <;> scalar_close

/-- **[Bra24a, §9.3]**, `λ = −m`: `dₖdⱼˢU_{−m} = m(m + 2)xₖxⱼˢU_{−m−4} −
(2m + 2)/(m(m + 2)) a_m ω∂ₖ∂ⱼδ` (`j ≠ k`), and `dⱼ²ˢU_{−m}` has the further terms
`−mˢU_{−m−2} − 1/(2(m + 2)) a_m ωΔδ`. -/
theorem sCoordDeriv_sCoordDeriv_signumU_neg (hm : 0 < m) (j k : Fin m) :
    sCoordDeriv k (sCoordDeriv j (signumU m (-(m : ℂ)))) =
      ((m : ℂ) * (m + 2)) • sCoordMul k (sCoordMul j (signumU m (-(m : ℂ) - 4))) -
        (((2 * m + 2) / (m * (m + 2)) * sphereArea m : ℝ) : ℂ) •
          omegaD (coordDerivD k (coordDerivD j (deltaD m))) +
        if j = k then -(m : ℂ) • signumU m (-(m : ℂ) - 2) -
          ((1 / (2 * (m + 2)) * sphereArea m : ℝ) : ℂ) • omegaD (lapD (deltaD m)) else 0 := by
  simp only [← vee_distT, sCoordDeriv_vee, sCoordMul_vee, omegaD,
    coordDerivD_coordDerivD_distT_neg hm]
  split_ifs <;> simp

/-! ## §9.4: second order partial derivatives of `U_λ` -/

/-- **[Bra24a, §9.4]**: `∂ₖ∂ⱼU_λ = (λ − 1)(λ − 3)xₖxⱼU_{λ−4} + (λ − 1)T_{λ−3}(xₖeⱼ + xⱼeₖ)`
(`j ≠ k`) and `∂ⱼ²U_λ = (λ − 1)(λ − 3)xⱼ²U_{λ−4} + 2(λ − 1)T_{λ−3}xⱼeⱼ + (λ − 1)U_{λ−2}`, for
`λ ∉ {−m + 3, −m + 1, −m − 1, …}`. -/
theorem coordDerivD_coordDerivD_distU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 3)
    (j k : Fin m) :
    coordDerivD k (coordDerivD j (distU m s)) =
      ((s - 1) * (s - 3)) • coordMulD k (coordMulD j (distU m (s - 4))) +
        (s - 1) • (rmulD (cliffordE j) (coordMulD k (distT m (s - 3))) +
          rmulD (cliffordE k) (coordMulD j (distT m (s - 3)))) +
        if j = k then (s - 1) • distU m (s - 2) else 0 := by
  have hsU : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1 := fun l h => hs (l + 1) (by rw [h]; push_cast; ring)
  have hsT : ∀ l : ℕ, s - 1 ≠ -(m : ℂ) - 2 * l := fun l h => hsU l (by linear_combination h)
  have hsU2 : ∀ l : ℕ, s - 2 ≠ -(m : ℂ) - 2 * l + 1 := fun l h => hs l (by linear_combination h)
  rw [coordDerivD_distU hsU j, map_add, map_smul, ← rmulD_coordDerivD, coordDerivD_distT hsT,
    coordDerivD_coordMulD, coordDerivD_distU hsU2, show s - 1 - 2 = s - 3 by ring,
    show s - 2 - 1 = s - 3 by ring, show s - 2 - 2 = s - 4 by ring]
  simp only [map_add, map_smul, ← rmulD_coordMulD, coordMulD_comm j k]
  split_ifs <;> match_scalars <;> scalar_close

/-- **[Bra24a, §9.4]**: `dₖdⱼˢT_λ = (λ − 1)(λ − 3)xₖxⱼˢT_{λ−4} − (λ − 1)ˢU_{λ−3}(xₖeⱼ + xⱼeₖ)`
(`j ≠ k`) and `dⱼ²ˢT_λ = (λ − 1)(λ − 3)xⱼ²ˢT_{λ−4} − 2(λ − 1)ˢU_{λ−3}xⱼeⱼ + (λ − 1)ˢT_{λ−2}`,
for `λ ∉ {−m + 3, −m + 1, −m − 1, …}`. -/
theorem sCoordDeriv_sCoordDeriv_signumT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 3)
    (j k : Fin m) :
    sCoordDeriv k (sCoordDeriv j (signumT m s)) =
      ((s - 1) * (s - 3)) • sCoordMul k (sCoordMul j (signumT m (s - 4))) -
        (s - 1) • (sRmulD (cliffordE j) (sCoordMul k (signumU m (s - 3))) +
          sRmulD (cliffordE k) (sCoordMul j (signumU m (s - 3)))) +
        if j = k then (s - 1) • signumT m (s - 2) else 0 := by
  simp only [signumT_eq, ← vee_distT, map_neg, sCoordDeriv_vee, sCoordMul_vee, sRmulD_vee,
    coordDerivD_coordDerivD_distU hs]
  split_ifs <;> simp only [map_add, map_smul, map_zero] <;> module

/-- `∂ₖ∂ⱼU_{−m−2l+1}` before the reduction of its `δ`-terms. -/
theorem coordDerivD_coordDerivD_distU_exceptional_aux (hm : 0 < m) (l : ℕ) (j k : Fin m) :
    coordDerivD k (coordDerivD j (distU m (-(m : ℂ) - 2 * l + 1))) =
      -((m : ℂ) + 2 * l) • (rmulD (cliffordE j) (coordMulD k (distT m (-(m : ℂ) - 2 * l - 2))) +
          rmulD (cliffordE k) (coordMulD j (distT m (-(m : ℂ) - 2 * l - 2)))) +
        (((m : ℂ) + 2 * l) * (m + 2 * l + 2)) •
          coordMulD k (coordMulD j (distU m (-(m : ℂ) - 2 * l - 3))) -
        (((m + 2 * l) * (-1) ^ (l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
          coordMulD k (coordMulD j (diracDeltaPow m (2 * l + 3))) +
        (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
          coordMulD j (coordDerivD k (diracDeltaPow m (2 * l + 1))) -
        ((sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
          rmulD (cliffordE j) (coordDerivD k (lapD^[l] (deltaD m))) +
        if j = k then -((m : ℂ) + 2 * l) • distU m (-(m : ℂ) - 2 * l - 1) +
          (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
            diracDeltaPow m (2 * l + 1) else 0 := by
  have e := coordDerivD_distU_exceptional hm (l + 1) k
  rw [show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) - 2 * l - 1 by push_cast; ring,
    show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) - 1 = -(m : ℂ) - 2 * l - 3 by push_cast; ring,
    show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) = -(m : ℂ) - 2 * l - 2 by push_cast; ring,
    show 2 * (l + 1) + 1 = 2 * l + 3 by ring] at e
  rw [coordDerivD_distU_exceptional hm l j, map_add, map_sub, map_smul, map_smul,
    ← rmulD_coordDerivD, coordDerivD_distT_exceptional hm l k, coordDerivD_coordMulD,
    coordDerivD_coordMulD, e]
  simp only [map_add, map_sub, map_smul, ← rmulD_coordMulD, coordMulD_comm j k]
  split_ifs <;> match_scalars <;> scalar_close

/-- **[Bra24a, §9.4]**, `λ = −m − 2ℓ + 1`, `ℓ = l + 1 ≥ 1`: `∂ₖ∂ⱼU_{−m−2ℓ+1} =
−(m + 2ℓ)T_{−m−2ℓ−2}(xₖeⱼ + xⱼeₖ) + (m + 2ℓ)(m + 2ℓ + 2)xⱼxₖU_{−m−2ℓ−3} +
(−1)^{ℓ+1}(m + 2ℓ)/C(m, ℓ + 1) a_m xⱼxₖ∂^{2ℓ+3}δ + (−1)^{ℓ+1}(2ℓ) a_m/C(m, ℓ) ∂ₖ∂ⱼ∂^{2ℓ−1}δ`
(`j ≠ k`), and `∂ⱼ²U_{−m−2ℓ+1}` has the further term `−(m + 2ℓ)U_{−m−2ℓ−1}`. -/
theorem coordDerivD_coordDerivD_distU_exceptional (hm : 0 < m) (l : ℕ) (j k : Fin m) :
    coordDerivD k (coordDerivD j (distU m (-(m : ℂ) - 2 * l - 1))) =
      -((m : ℂ) + 2 * l + 2) •
          (rmulD (cliffordE j) (coordMulD k (distT m (-(m : ℂ) - 2 * l - 4))) +
            rmulD (cliffordE k) (coordMulD j (distT m (-(m : ℂ) - 2 * l - 4)))) +
        (((m : ℂ) + 2 * l + 2) * (m + 2 * l + 4)) •
          coordMulD k (coordMulD j (distU m (-(m : ℂ) - 2 * l - 5))) +
        (((-1) ^ (l + 2) * (m + 2 * l + 2) / cmlCoeff m (l + 2) * sphereArea m : ℝ) : ℂ) •
          coordMulD k (coordMulD j (diracDeltaPow m (2 * l + 5))) +
        (((-1) ^ (l + 2) * (2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
          coordDerivD k (coordDerivD j (diracDeltaPow m (2 * l + 1))) +
        if j = k then -((m : ℂ) + 2 * l + 2) • distU m (-(m : ℂ) - 2 * l - 3) else 0 := by
  have h := coordDerivD_coordDerivD_distU_exceptional_aux hm (l + 1) j k
  have hD : lapD^[l + 1] (deltaD m) = ((-1 : ℂ) ^ (l + 1)) • diracDeltaPow m (2 * l + 2) := by
    rw [show 2 * l + 2 = 2 * (l + 1) by ring, diracDeltaPow_two_mul, smul_smul, ← mul_pow]
    simp
  have hS : IsScalarD (coordDerivD k (diracDeltaPow m (2 * l + 2))) := by
    rw [show 2 * l + 2 = 2 * (l + 1) by ring]
    exact (isScalarD_diracDeltaPow_even (l + 1)).coordDerivD k
  rw [show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) - 2 * l - 1 by push_cast; ring,
    show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) - 2 = -(m : ℂ) - 2 * l - 4 by push_cast; ring,
    show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) - 3 = -(m : ℂ) - 2 * l - 5 by push_cast; ring,
    show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) - 1 = -(m : ℂ) - 2 * l - 3 by push_cast; ring,
    show 2 * (l + 1) + 3 = 2 * l + 5 by ring, show 2 * (l + 1) + 1 = 2 * l + 3 by ring,
    hD, coordMulD_coordDerivD, coordMulD_diracDeltaPow_odd, map_sub, map_smul,
    ← lmulD_coordDerivD, hS.lmulD_eq, map_smul, map_smul] at h
  rw [h, show l + 1 + 2 = l + 3 by ring, show l + 1 + 1 = l + 2 by ring, coordDerivD_comm k j]
  split_ifs <;> match_scalars <;> scalar_close

/-- **[Bra24a, §9.4]**, `λ = −m + 1`: `∂ₖ∂ⱼU_{−m+1} = −mT_{−m−2}(xₖeⱼ + xⱼeₖ) +
m(m + 2)xⱼxₖU_{−m−3} − a_m/(2(m + 2)) xⱼxₖ∂³δ` (`j ≠ k`), and `∂ⱼ²U_{−m+1}` has the further
term `−mU_{−m−1}`. -/
theorem coordDerivD_coordDerivD_distU_one_sub (hm : 0 < m) (j k : Fin m) :
    coordDerivD k (coordDerivD j (distU m (1 - m))) =
      -(m : ℂ) • (rmulD (cliffordE j) (coordMulD k (distT m (-(m : ℂ) - 2))) +
          rmulD (cliffordE k) (coordMulD j (distT m (-(m : ℂ) - 2)))) +
        ((m : ℂ) * (m + 2)) • coordMulD k (coordMulD j (distU m (-(m : ℂ) - 3))) -
        ((sphereArea m / (2 * (m + 2)) : ℝ) : ℂ) •
          coordMulD k (coordMulD j (diracDeltaPow m 3)) +
        if j = k then -(m : ℂ) • distU m (-(m : ℂ) - 1) else 0 := by
  have h := coordDerivD_coordDerivD_distU_exceptional_aux hm 0 j k
  have hS : IsScalarD (coordDerivD k (deltaD m)) := isScalarD_deltaD.coordDerivD k
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, zero_add, Function.iterate_zero_apply,
    cmlCoeff_succ hm, cmlCoeff_zero hm] at h
  rw [show (1 : ℂ) - m = -(m : ℂ) + 1 by ring, h, coordMulD_coordDerivD,
    coordMulD_diracDeltaPow_one, map_neg, ← lmulD_coordDerivD, hS.lmulD_eq]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hm'' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hm2' : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast hm2
  split_ifs <;> match_scalars <;> scalar_close

/-- **[Bra24a, §9.4]**, `λ = −m − 2ℓ + 1`, `ℓ = l + 1 ≥ 1`: `dₖdⱼˢT_{−m−2ℓ+1} =
(m + 2ℓ)ˢU_{−m−2ℓ−2}(xₖeⱼ + xⱼeₖ) + (m + 2ℓ)(m + 2ℓ + 2)xⱼxₖˢT_{−m−2ℓ−3} +
(−1)ˡ(m + 2ℓ)/C(m, ℓ + 1) a_m xⱼxₖω∂^{2ℓ+3}δ + (−1)ˡ(2ℓ) a_m/C(m, ℓ) ω∂ₖ∂ⱼ∂^{2ℓ−1}δ`
(`j ≠ k`), and `dⱼ²ˢT_{−m−2ℓ+1}` has the further term `−(m + 2ℓ)ˢT_{−m−2ℓ−1}`; the source's
`xⱼeⱼˢU_{−m−2ℓ−2}` is `ˢU_{−m−2ℓ−2}xⱼeⱼ`. -/
theorem sCoordDeriv_sCoordDeriv_signumT_exceptional (hm : 0 < m) (l : ℕ) (j k : Fin m) :
    sCoordDeriv k (sCoordDeriv j (signumT m (-(m : ℂ) - 2 * l - 1))) =
      ((m : ℂ) + 2 * l + 2) •
          (sRmulD (cliffordE j) (sCoordMul k (signumU m (-(m : ℂ) - 2 * l - 4))) +
            sRmulD (cliffordE k) (sCoordMul j (signumU m (-(m : ℂ) - 2 * l - 4)))) +
        (((m : ℂ) + 2 * l + 2) * (m + 2 * l + 4)) •
          sCoordMul k (sCoordMul j (signumT m (-(m : ℂ) - 2 * l - 5))) +
        (((-1) ^ (l + 1) * (m + 2 * l + 2) / cmlCoeff m (l + 2) * sphereArea m : ℝ) : ℂ) •
          omegaD (coordMulD k (coordMulD j (diracDeltaPow m (2 * l + 5)))) +
        (((-1) ^ (l + 1) * (2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
          omegaD (coordDerivD k (coordDerivD j (diracDeltaPow m (2 * l + 1)))) +
        if j = k then -((m : ℂ) + 2 * l + 2) • signumT m (-(m : ℂ) - 2 * l - 3) else 0 := by
  simp only [signumT_eq, ← vee_distT, map_neg, sCoordDeriv_vee, sCoordMul_vee, sRmulD_vee, omegaD,
    coordDerivD_coordDerivD_distU_exceptional hm]
  split_ifs <;> simp only [map_add, map_smul, map_zero] <;> match_scalars <;> scalar_close

/-- **[Bra24a, §9.4]**, `λ = −m + 1`: `dₖdⱼˢT_{−m+1} = mˢU_{−m−2}(xₖeⱼ + xⱼeₖ) +
m(m + 2)xⱼxₖˢT_{−m−3} + a_m/(2(m + 2)) xⱼxₖω∂³δ` (`j ≠ k`), and `dⱼ²ˢT_{−m+1}` has the further
term `−mˢT_{−m−1}`. -/
theorem sCoordDeriv_sCoordDeriv_signumT_one_sub (hm : 0 < m) (j k : Fin m) :
    sCoordDeriv k (sCoordDeriv j (signumT m (1 - m))) =
      (m : ℂ) • (sRmulD (cliffordE j) (sCoordMul k (signumU m (-(m : ℂ) - 2))) +
          sRmulD (cliffordE k) (sCoordMul j (signumU m (-(m : ℂ) - 2)))) +
        ((m : ℂ) * (m + 2)) • sCoordMul k (sCoordMul j (signumT m (-(m : ℂ) - 3))) +
        ((sphereArea m / (2 * (m + 2)) : ℝ) : ℂ) •
          omegaD (coordMulD k (coordMulD j (diracDeltaPow m 3))) +
        if j = k then -(m : ℂ) • signumT m (-(m : ℂ) - 1) else 0 := by
  simp only [signumT_eq, ← vee_distT, map_neg, sCoordDeriv_vee, sCoordMul_vee, sRmulD_vee, omegaD,
    coordDerivD_coordDerivD_distU_one_sub hm]
  split_ifs <;> simp only [map_add, map_sub, map_smul, map_zero] <;> match_scalars <;>
    scalar_close

/-! ## The second order classes `dₖdⱼT` and `∂ₖ∂ⱼˢU` -/

/-- **`dₖdⱼT`** [Bra24a, §9]: the class of all `R ∈ dₖS`, `S ∈ dⱼT`. -/
def dCoordD2 (k j : Fin m) (T : CliffordDist m) : Set (CliffordDist m) :=
  {R | ∃ S ∈ dCoordD j T, R ∈ dCoordD k S}

/-- **`∂ₖ∂ⱼ` on signumdistributions** [Bra24a, §9]: the partner of `dₖdⱼ`, an equivalence
class. -/
def sCoordDerivClass2 (k j : Fin m) (S : CliffordSignum m) : Set (CliffordSignum m) :=
  signumPartnerSet (dCoordD2 k j) S

theorem neg_mem_dCoordD2_neg {j k : Fin m} {T R : CliffordDist m} (h : R ∈ dCoordD2 k j T) :
    -R ∈ dCoordD2 k j (-T) := by
  obtain ⟨S, hS, hR⟩ := h
  exact ⟨-S, neg_mem_dCoordD_neg hS, neg_mem_dCoordD_neg hR⟩

theorem mem_sCoordDerivClass2_vee {j k : Fin m} {T R : CliffordDist m} (h : R ∈ dCoordD2 k j T) :
    vee R ∈ sCoordDerivClass2 k j (vee T) := vee_mem_signumPartnerSet h

/-- `r²xⱼ = xⱼr²`. -/
theorem normSqMulD_coordMulD (j : Fin m) (T : CliffordDist m) :
    normSqMulD (coordMulD j T) = coordMulD j (normSqMulD T) := by
  simp only [normSqMulD_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [coordMulD_comm i j, coordMulD_comm i j]

/-- **[Bra24a, §9.3]**: `dₖdⱼT_λ ∋ (λ − 1)(λ − 3)xₖxⱼT_{λ−4} − (λ − 1)U_{λ−3}(xₖeⱼ + xⱼeₖ)`
(`j ≠ k`) and `dⱼ²T_λ ∋ (λ − 1)(λ − 3)xⱼ²T_{λ−4} − 2(λ − 1)U_{λ−3}xⱼeⱼ + (λ − 1)T_{λ−2}`, for
`λ ∉ {−m + 2, −m, −m − 2, …}`. -/
theorem dCoordD2_distT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2) (j k : Fin m) :
    ((s - 1) * (s - 3)) • coordMulD k (coordMulD j (distT m (s - 4))) -
        (s - 1) • (rmulD (cliffordE j) (coordMulD k (distU m (s - 3))) +
          rmulD (cliffordE k) (coordMulD j (distU m (s - 3)))) +
        (if j = k then (s - 1) • distT m (s - 2) else 0) ∈ dCoordD2 k j (distT m s) := by
  have hs1 : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l := fun l h => hs (l + 1) (by rw [h]; push_cast; ring)
  have hsU : ∀ l : ℕ, s - 1 ≠ -(m : ℂ) - 2 * l + 1 := fun l h => hs l (by linear_combination h)
  have hsT : ∀ l : ℕ, s - 2 ≠ -(m : ℂ) - 2 * l := fun l h => hs l (by linear_combination h)
  refine ⟨_, dCoordD_distT hs1 j, ?_⟩
  have h1 := vecMulD_lmulD_distU_quot (m := m) k (s - 1)
  have h2 := vecMulD_neg_rmulD_distU (m := m) k (s - 2)
  rw [show s - 1 - 1 = s - 2 by ring, show s - 1 - 2 = s - 3 by ring] at h1
  rw [show s - 2 - 1 = s - 3 by ring] at h2
  have hA : vecMulD (-rmulD (cliffordE j) (-lmulD (cliffordE k) (distT m (s - 2)) +
      (2 : ℂ) • coordMulD k (distU m (s - 3))) +
      (s - 1) • coordMulD j (-rmulD (cliffordE k) (distU m (s - 3)))) =
      lmulD (cliffordE k) (-rmulD (cliffordE j) (distU m (s - 1)) +
        (s - 1) • coordMulD j (distT m (s - 2))) := by
    rw [map_add, map_neg, vecMulD_rmulD, h1, map_smul, vecMulD_coordMulD, h2, map_add, map_neg,
      map_smul, lmulD_rmulD]
    rfl
  have hB : normSqMulD (-rmulD (cliffordE j) (distU m (s - 3)) +
      (s - 1) • coordMulD j (distT m (s - 4))) =
      -rmulD (cliffordE j) (distU m (s - 1)) + (s - 1) • coordMulD j (distT m (s - 2)) := by
    rw [map_add, map_neg, normSqMulD_rmulD, normSqMulD_distU, map_smul, normSqMulD_coordMulD,
      normSqMulD_distT, show s - 3 + 2 = s - 1 by ring, show s - 4 + 2 = s - 2 by ring]
  have h := mem_dCoordD hA hB
  convert h using 1
  simp only [map_add, map_neg, map_smul, ← rmulD_coordDerivD, coordDerivD_coordMulD]
  rw [coordDerivD_distU hsU, coordDerivD_distT hsT, show s - 1 - 1 = s - 2 by ring,
    show s - 1 - 2 = s - 3 by ring, show s - 2 - 2 = s - 4 by ring,
    (isScalarD_distT (s - 2)).lmulD_eq]
  simp only [map_add, map_smul, ← rmulD_coordMulD, coordMulD_comm j k]
  split_ifs <;> match_scalars <;> scalar_close

/-- **[Bra24a, §9.3]**: `∂ₖ∂ⱼˢU_λ ∋ (λ − 1)(λ − 3)xₖxⱼˢU_{λ−4} + (λ − 1)ˢT_{λ−3}(xₖeⱼ + xⱼeₖ)`
(`j ≠ k`) and `∂ⱼ²ˢU_λ ∋ (λ − 1)(λ − 3)xⱼ²ˢU_{λ−4} + 2(λ − 1)ˢT_{λ−3}xⱼeⱼ + (λ − 1)ˢU_{λ−2}`, for
`λ ∉ {−m + 2, −m, −m − 2, …}`. -/
theorem mem_sCoordDerivClass2_signumU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 2)
    (j k : Fin m) :
    ((s - 1) * (s - 3)) • sCoordMul k (sCoordMul j (signumU m (s - 4))) +
        (s - 1) • (sRmulD (cliffordE j) (sCoordMul k (signumT m (s - 3))) +
          sRmulD (cliffordE k) (sCoordMul j (signumT m (s - 3)))) +
        (if j = k then (s - 1) • signumU m (s - 2) else 0) ∈
      sCoordDerivClass2 k j (signumU m s) := by
  have h := mem_sCoordDerivClass2_vee (dCoordD2_distT hs j k)
  rw [← vee_distT]
  convert h using 1
  simp only [signumT_eq, ← vee_distT, map_neg, sCoordMul_vee, sRmulD_vee]
  split_ifs <;> simp only [map_add, map_sub, map_smul, map_zero] <;> module

/-- **[Bra24a, §9.4]**: `dₖdⱼU_λ ∋ λ(λ − 2)xₖxⱼU_{λ−4}` (`j ≠ k`) and
`dⱼ²U_λ ∋ λ(λ − 2)xⱼ²U_{λ−4} + λU_{λ−2}`, for `λ ∉ {−m + 3, −m + 1, −m − 1, …}`. -/
theorem dCoordD2_distU {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 3) (j k : Fin m) :
    (s * (s - 2)) • coordMulD k (coordMulD j (distU m (s - 4))) +
        (if j = k then s • distU m (s - 2) else 0) ∈ dCoordD2 k j (distU m s) := by
  have hsU : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1 := fun l h => hs (l + 1) (by rw [h]; push_cast; ring)
  have hsU2 : ∀ l : ℕ, s - 2 ≠ -(m : ℂ) - 2 * l + 1 := fun l h => hs l (by linear_combination h)
  refine ⟨_, dCoordD_distU hsU j, ?_⟩
  have h1 := vecMulD_lmulD_distU_quot (m := m) k (s - 2)
  rw [show s - 2 - 1 = s - 3 by ring, show s - 2 - 2 = s - 4 by ring] at h1
  have hA : vecMulD (s • coordMulD j (-lmulD (cliffordE k) (distT m (s - 3)) +
      (2 : ℂ) • coordMulD k (distU m (s - 4)))) =
      lmulD (cliffordE k) (s • coordMulD j (distU m (s - 2))) := by
    rw [map_smul, vecMulD_coordMulD, h1, map_smul]; rfl
  have hB : normSqMulD (s • coordMulD j (distU m (s - 4))) = s • coordMulD j (distU m (s - 2)) := by
    rw [map_smul, normSqMulD_coordMulD, normSqMulD_distU, show s - 4 + 2 = s - 2 by ring]
  have h := mem_dCoordD hA hB
  convert h using 1
  simp only [map_smul, coordDerivD_coordMulD]
  rw [coordDerivD_distU hsU2, show s - 2 - 1 = s - 3 by ring,
    show s - 2 - 2 = s - 4 by ring, (isScalarD_distT (s - 3)).lmulD_eq]
  simp only [map_add, map_neg, map_smul, ← rmulD_coordMulD, coordMulD_comm j k]
  split_ifs <;> match_scalars <;> scalar_close

/-- **[Bra24a, §9.4]**: `∂ₖ∂ⱼˢT_λ ∋ λ(λ − 2)xₖxⱼˢT_{λ−4}` (`j ≠ k`) and
`∂ⱼ²ˢT_λ ∋ λ(λ − 2)xⱼ²ˢT_{λ−4} + λˢT_{λ−2}`, for `λ ∉ {−m + 3, −m + 1, −m − 1, …}`. -/
theorem mem_sCoordDerivClass2_signumT {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 3)
    (j k : Fin m) :
    (s * (s - 2)) • sCoordMul k (sCoordMul j (signumT m (s - 4))) +
        (if j = k then s • signumT m (s - 2) else 0) ∈ sCoordDerivClass2 k j (signumT m s) := by
  have h := mem_sCoordDerivClass2_vee (neg_mem_dCoordD2_neg (dCoordD2_distU hs j k))
  rw [signumT_eq_vee]
  convert h using 1
  simp only [signumT_eq, map_neg, sCoordMul_vee]
  split_ifs <;> simp only [map_add, map_smul, map_zero] <;> module

/-! ### `λ = −m + 2`: the constants `αₖ` -/

/-- **[Bra24a, §9.3]**, `λ = −m + 2`: for every constant `α`, `dₖdⱼT_{−m+2} ∋
(m − 1)(m + 1)xⱼxₖT_{−m−2} + (m − 1)U_{−m−1}(xₖeⱼ + xⱼeₖ) − αδeₖeⱼ` (`j ≠ k`) and
`dⱼ²T_{−m+2} ∋ (m − 1)(m + 1)xⱼ²T_{−m−2} + 2(m − 1)U_{−m−1}xⱼeⱼ + (−m + 1)T_{−m} +
(α − ((m − 1)/m)a_m)δ` (the `δeⱼeⱼ = −δ` term and the `if` term together): the action of `dₖdⱼ`
on `T_{−m+2}` is not uniquely determined. -/
theorem dCoordD2_distT_two_sub (hm : 0 < m) (j k : Fin m) (α : ℂ) :
    (((m : ℂ) - 1) * (m + 1)) • coordMulD k (coordMulD j (distT m (-(m : ℂ) - 2))) +
        ((m : ℂ) - 1) • (rmulD (cliffordE j) (coordMulD k (distU m (-(m : ℂ) - 1))) +
          rmulD (cliffordE k) (coordMulD j (distU m (-(m : ℂ) - 1)))) -
        α • rmulD (cliffordE k * cliffordE j) (deltaD m) +
        (if j = k then (1 - (m : ℂ)) • distT m (-(m : ℂ)) -
          (((m - 1) / m * sphereArea m : ℝ) : ℂ) • deltaD m else 0) ∈
      dCoordD2 k j (distT m (2 - m)) := by
  have hS := dCoordD_distT (ClassicalAnalysis.two_sub_ne_exceptional (m := m)) j
  rw [show (2 : ℂ) - m - 1 = 1 - m by ring, show (2 : ℂ) - m - 2 = -(m : ℂ) by ring] at hS
  refine ⟨_, hS, ?_⟩
  have h1 := vecMulD_lmulD_distU_quot (m := m) k (1 - m)
  have h2 := vecMulD_neg_rmulD_distU (m := m) k (-(m : ℂ))
  rw [show (1 : ℂ) - m - 1 = -(m : ℂ) by ring, show (1 : ℂ) - m - 2 = -(m : ℂ) - 1 by ring] at h1
  have hA : vecMulD (-rmulD (cliffordE j) (-lmulD (cliffordE k) (distT m (-(m : ℂ))) +
      (2 : ℂ) • coordMulD k (distU m (-(m : ℂ) - 1))) +
      (1 - (m : ℂ)) • coordMulD j (-rmulD (cliffordE k) (distU m (-(m : ℂ) - 1)))) =
      lmulD (cliffordE k) (-rmulD (cliffordE j) (distU m (1 - m)) +
        (1 - (m : ℂ)) • coordMulD j (distT m (-(m : ℂ)))) := by
    rw [map_add, map_neg, vecMulD_rmulD, h1, map_smul, vecMulD_coordMulD, h2, map_add, map_neg,
      map_smul, lmulD_rmulD]
    rfl
  have hA' := add_deltaD_mem_divX hA
    ((((sphereArea m / m : ℝ) : ℂ) - α) • (cliffordE k * cliffordE j))
  have hB : normSqMulD (-rmulD (cliffordE j) (distU m (-(m : ℂ) - 1)) +
      (1 - (m : ℂ)) • coordMulD j (distT m (-(m : ℂ) - 2))) =
      -rmulD (cliffordE j) (distU m (1 - m)) +
        (1 - (m : ℂ)) • coordMulD j (distT m (-(m : ℂ))) := by
    rw [map_add, map_neg, normSqMulD_rmulD, normSqMulD_distU, map_smul, normSqMulD_coordMulD,
      normSqMulD_distT, show -(m : ℂ) - 1 + 2 = 1 - m by ring,
      show -(m : ℂ) - 2 + 2 = -(m : ℂ) by ring]
  have h := mem_dCoordD hA' hB
  convert h using 1
  simp only [map_add, map_neg, map_smul, ← rmulD_coordDerivD, coordDerivD_coordMulD]
  rw [coordDerivD_distU_one_sub hm, coordDerivD_distT_neg hm,
    (isScalarD_distT (-(m : ℂ))).lmulD_eq]
  simp only [map_add, map_sub, map_smul, ← rmulD_coordMulD, coordMulD_comm j k,
    coordMulD_coordDerivD_deltaD, rmulD_rmulD, rmulD_smul_deltaD]
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  split_ifs <;> match_scalars <;> scalar_close

/-- **[Bra24a, §9.3]**, `λ = −m + 2`: for every `α`, `∂ₖ∂ⱼˢU_{−m+2} ∋
(m − 1)(m + 1)xⱼxₖˢU_{−m−2} + (−m + 1)ˢT_{−m−1}(xₖeⱼ + xⱼeₖ) − αωδeₖeⱼ` (`j ≠ k`), with the
further terms `(−m + 1)ˢU_{−m} − ((m − 1)/m)a_m ωδ` for `∂ⱼ²ˢU_{−m+2}`. -/
theorem mem_sCoordDerivClass2_signumU_two_sub (hm : 0 < m) (j k : Fin m) (α : ℂ) :
    (((m : ℂ) - 1) * (m + 1)) • sCoordMul k (sCoordMul j (signumU m (-(m : ℂ) - 2))) +
        (1 - (m : ℂ)) • (sRmulD (cliffordE j) (sCoordMul k (signumT m (-(m : ℂ) - 1))) +
          sRmulD (cliffordE k) (sCoordMul j (signumT m (-(m : ℂ) - 1)))) -
        α • sRmulD (cliffordE k * cliffordE j) (omegaD (deltaD m)) +
        (if j = k then (1 - (m : ℂ)) • signumU m (-(m : ℂ)) -
          (((m - 1) / m * sphereArea m : ℝ) : ℂ) • omegaD (deltaD m) else 0) ∈
      sCoordDerivClass2 k j (signumU m (2 - m)) := by
  have h := mem_sCoordDerivClass2_vee (dCoordD2_distT_two_sub hm j k α)
  rw [← vee_distT]
  convert h using 1
  simp only [signumT_eq, ← vee_distT, map_neg, sCoordMul_vee, sRmulD_vee, omegaD]
  split_ifs <;> simp only [map_add, map_sub, map_smul, map_zero] <;> module

/-- `Ux = xUx`-type identity: `U_λx = −T_{λ+1}`. -/
theorem rightVecMulD_distU (s : ℂ) : rightVecMulD (distU m s) = -distT m (s + 1) := by
  have h : ∀ T : CliffordDist m, rightVecMulD (vecMulD T) = vecMulD (rightVecMulD T) := fun T => by
    simp only [rightVecMulD_apply, vecMulD_apply, map_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by
      rw [← rmulD_coordMulD, ← lmulD_coordMulD, coordMulD_comm, lmulD_rmulD]
  rw [← sub_add_cancel s 1, ← vecMulD_distT, h, rightVecMulD_distT, vecMulD_distU,
    show s - 1 + 1 + 1 = s + 1 by ring]


/-- For `T = ∑ₖ Aₖeₖ` with scalar `Aₖ` and `∂ⱼAₖ = ∂ₖAⱼ`, `T∂ = ∂T`. -/
theorem rightDiracD_sum_rmulD_of_symm {A : Fin m → CliffordDist m} (hA : ∀ k, IsScalarD (A k))
    (hs : ∀ j k, coordDerivD j (A k) = coordDerivD k (A j)) :
    rightDiracD (∑ k, rmulD (cliffordE k) (A k)) = diracD (∑ k, rmulD (cliffordE k) (A k)) := by
  have hL : rightDiracD (∑ k, rmulD (cliffordE k) (A k)) =
      ∑ k, ∑ j, rmulD (cliffordE k * cliffordE j) (coordDerivD j (A k)) := by
    simp only [rightDiracD_apply, map_sum, ← rmulD_coordDerivD, rmulD_rmulD]
  have hR : diracD (∑ k, rmulD (cliffordE k) (A k)) =
      ∑ k, ∑ j, rmulD (cliffordE j * cliffordE k) (coordDerivD j (A k)) := by
    simp only [diracD_apply, map_sum, ← rmulD_coordDerivD, lmulD_rmulD]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [((hA j).coordDerivD k).lmulD_eq, rmulD_rmulD]
  rw [hL, hR]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [hs k j]

/-- For `T = ∑ₖ Aₖeₖ` with scalar `Aₖ` and `xⱼAₖ = xₖAⱼ`, `Tx = xT`. -/
theorem rightVecMulD_sum_rmulD_of_symm {A : Fin m → CliffordDist m} (hA : ∀ k, IsScalarD (A k))
    (hs : ∀ j k, coordMulD j (A k) = coordMulD k (A j)) :
    rightVecMulD (∑ k, rmulD (cliffordE k) (A k)) = vecMulD (∑ k, rmulD (cliffordE k) (A k)) := by
  have hL : rightVecMulD (∑ k, rmulD (cliffordE k) (A k)) =
      ∑ k, ∑ j, rmulD (cliffordE k * cliffordE j) (coordMulD j (A k)) := by
    simp only [rightVecMulD_apply, map_sum, ← rmulD_coordMulD, rmulD_rmulD]
  have hR : vecMulD (∑ k, rmulD (cliffordE k) (A k)) =
      ∑ k, ∑ j, rmulD (cliffordE j * cliffordE k) (coordMulD j (A k)) := by
    simp only [vecMulD_apply, map_sum, ← rmulD_coordMulD, lmulD_rmulD]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [((hA j).coordMulD k).lmulD_eq, rmulD_rmulD]
  rw [hL, hR]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [hs k j]

/-- `∂S = ∑ₖ (∂ₖS)eₖ` for a scalar distribution `S`. -/
theorem diracD_eq_sum_rmulD {S : CliffordDist m} (hS : IsScalarD S) :
    diracD S = ∑ k, rmulD (cliffordE k) (coordDerivD k S) := by
  rw [diracD_apply]
  exact Finset.sum_congr rfl fun k _ => (hS.coordDerivD k).lmulD_eq _

/-- `xⱼ∂ₖT_λ = xₖ∂ⱼT_λ`, from `(xⱼ∂ₖ − xₖ∂ⱼ)T_λ = 0`. -/
theorem coordMulD_coordDerivD_distT_comm (j k : Fin m) (s : ℂ) :
    coordMulD j (coordDerivD k (distT m s)) = coordMulD k (coordDerivD j (distT m s)) := by
  have h := angMomD_distT j k s
  simp only [angMomD, LinearMap.sub_apply, LinearMap.comp_apply] at h
  exact sub_eq_zero.1 h

/-- `U_λ∂ = ∂U_λ` for every `λ ∈ ℂ`. -/
theorem rightDiracD_distU (s : ℂ) : rightDiracD (distU m s) = diracD (distU m s) := by
  rw [distU_eq_sum]
  refine rightDiracD_sum_rmulD_of_symm (fun k => (isScalarD_distT _).coordMulD k) fun j k => ?_
  rw [coordDerivD_coordMulD, coordDerivD_coordMulD, coordMulD_coordDerivD_distT_comm k j]
  simp only [eq_comm]

/-- `(∂S)∂ = ∂(∂S)` for a scalar distribution `S`. -/
theorem rightDiracD_diracD_of_isScalarD {S : CliffordDist m} (hS : IsScalarD S) :
    rightDiracD (diracD S) = diracD (diracD S) := by
  rw [diracD_eq_sum_rmulD hS]
  exact rightDiracD_sum_rmulD_of_symm (fun k => hS.coordDerivD k) fun j k => coordDerivD_comm j k S

/-- `(∂T_λ)x = x(∂T_λ)` for every `λ ∈ ℂ`. -/
theorem rightVecMulD_diracD_distT (s : ℂ) :
    rightVecMulD (diracD (distT m s)) = vecMulD (diracD (distT m s)) := by
  rw [diracD_eq_sum_rmulD (isScalarD_distT s)]
  exact rightVecMulD_sum_rmulD_of_symm (fun k => (isScalarD_distT s).coordDerivD k)
    fun j k => coordMulD_coordDerivD_distT_comm j k s

/-- `(∂^{2ℓ+1}δ)x = x∂^{2ℓ+1}δ`, from (9): `∂^{2ℓ+1}δ` is a combination of `∂T_{−m−2ℓ}` and
`U_{−m−2ℓ−1}`. -/
theorem rightVecMulD_diracDeltaPow_odd (hm : 0 < m) (l : ℕ) :
    rightVecMulD (diracDeltaPow m (2 * l + 1)) = vecMulD (diracDeltaPow m (2 * l + 1)) := by
  have h := diracD_distT_exceptional hm l
  have hc : (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (sphereArea_pos hm).ne') (cmlCoeff_ne_zero hm l))
  have hδ : diracDeltaPow m (2 * l + 1) =
      (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ)⁻¹ •
        (diracD (distT m (-(m : ℂ) - 2 * l)) +
          ((m : ℂ) + 2 * l) • distU m (-(m : ℂ) - 2 * l - 1)) := by
    rw [h, neg_smul, neg_add_cancel_comm, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hδ, map_smul, map_smul, map_add, map_add, map_smul, map_smul, rightVecMulD_diracD_distT,
    rightVecMulD_distU, vecMulD_distU]

theorem sum_sCoordMul_sCoordMul (S : CliffordSignum m) :
    ∑ j, sCoordMul j (sCoordMul j S) = sNormSqMul S := by
  simp only [sCoordMul, sNormSqMul, signumPartner_apply, wedge_vee, ← map_sum, normSqMulD_apply]

theorem sum_sRmulD_sCoordMul (S : CliffordSignum m) :
    ∑ j, sRmulD (cliffordE j) (sCoordMul j S) = vee (rightVecMulD (wedge S)) := by
  simp only [sCoordMul, sRmulD, signumPartner_apply, wedge_vee, ← map_sum, rightVecMulD_apply]

/-- **[Bra24a, §9.3]**, the "leading to" line: with the constants `αⱼ`, the values of
`∂ⱼ²ˢU_{−m+2}` of `mem_sCoordDerivClass2_signumU_two_sub` sum to
`−(m − 1)ˢU_{−m} + ((Σⱼαⱼ) − (m − 1)a_m)ωδ`. -/
theorem sum_sCoordDerivClass2_value_signumU_two_sub (hm : 0 < m) (α : Fin m → ℂ) :
    ∑ j, ((((m : ℂ) - 1) * (m + 1)) • sCoordMul j (sCoordMul j (signumU m (-(m : ℂ) - 2))) +
        (1 - (m : ℂ)) • (sRmulD (cliffordE j) (sCoordMul j (signumT m (-(m : ℂ) - 1))) +
          sRmulD (cliffordE j) (sCoordMul j (signumT m (-(m : ℂ) - 1)))) -
        α j • sRmulD (cliffordE j * cliffordE j) (omegaD (deltaD m)) +
        ((1 - (m : ℂ)) • signumU m (-(m : ℂ)) -
          (((m - 1) / m * sphereArea m : ℝ) : ℂ) • omegaD (deltaD m))) =
      -((m : ℂ) - 1) • signumU m (-(m : ℂ)) +
        ((∑ j, α j) - ((m : ℂ) - 1) * ((sphereArea m : ℝ) : ℂ)) • omegaD (deltaD m) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hr : ∑ j, sCoordMul j (sCoordMul j (signumU m (-(m : ℂ) - 2))) = signumU m (-(m : ℂ)) := by
    rw [sum_sCoordMul_sCoordMul, (sNormSqMul_signumT_signumU _).2,
      show -(m : ℂ) - 2 + 2 = -(m : ℂ) by ring]
  have hx : ∑ j, sRmulD (cliffordE j) (sCoordMul j (signumT m (-(m : ℂ) - 1))) =
      signumU m (-(m : ℂ)) := by
    rw [sum_sRmulD_sCoordMul, wedge_signumT, map_neg, rightVecMulD_distU, neg_neg,
      show -(m : ℂ) - 1 + 1 = -(m : ℂ) by ring, vee_distT]
  have he : ∀ j : Fin m, sRmulD (cliffordE j * cliffordE j) (omegaD (deltaD m)) =
      -omegaD (deltaD m) := fun j => by
    rw [cliffordE_mul_self, omegaD, sRmulD_vee, ← map_neg]; congr 1; ext φ; simp
  simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, smul_add,
    hr, hx, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_neg,
    Finset.sum_neg_distrib, ← Finset.sum_smul]
  rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ]
  match_scalars <;> scalar_close

/-- **[Bra24a, §9.3]: the constants `αⱼ`**. The sum of `sum_sCoordDerivClass2_value_signumU_two_sub`
equals the value `−(m − 1)ˢU_{−m} + a_mωδ` of `ΔˢU_{−m+2}` found before if and only if
`Σⱼαⱼ = m a_m`; in particular, if all `αⱼ` are equal, they equal `a_m`. The source's conclusion
"all `αⱼ` must be equal to `a_m`" needs this symmetry: the sum alone fixes only `Σⱼαⱼ`. -/
theorem alpha_determined (α : Fin m → ℂ) :
    (-((m : ℂ) - 1) • signumU m (-(m : ℂ)) +
        ((∑ j, α j) - ((m : ℂ) - 1) * ((sphereArea m : ℝ) : ℂ)) • omegaD (deltaD m) =
      -((m : ℂ) - 1) • signumU m (-(m : ℂ)) + ((sphereArea m : ℝ) : ℂ) • omegaD (deltaD m)) ↔
      ∑ j, α j = (m : ℂ) * ((sphereArea m : ℝ) : ℂ) := by
  rw [add_right_inj]
  constructor
  · intro h
    have h2 : ((∑ j, α j) - ((m : ℂ) - 1) * ((sphereArea m : ℝ) : ℂ) -
        ((sphereArea m : ℝ) : ℂ)) • omegaD (deltaD m) = 0 := by rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.1 h2 with h3 | h3
    · linear_combination h3
    · exact absurd h3 omegaD_deltaD_ne_zero
  · intro h; rw [h]; congr 1; ring

/-- **[Bra24a, §9.3]**: with all `αⱼ = c`, `Σⱼαⱼ = m a_m` if and only if `c = a_m`. -/
theorem alpha_determined_const (hm : 0 < m) (c : ℂ) :
    (∑ _j : Fin m, c) = (m : ℂ) * ((sphereArea m : ℝ) : ℂ) ↔ c = ((sphereArea m : ℝ) : ℂ) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact ⟨fun h => mul_left_cancel₀ hm' h, fun h => by rw [h]⟩

/-- **[Bra24a, §9.3]**, `λ = −m + 2`, with all `αⱼ = a_m`: `dₖdⱼT_{−m+2} ∋
(m − 1)(m + 1)xⱼxₖT_{−m−2} + (m − 1)U_{−m−1}(xₖeⱼ + xⱼeₖ) − a_mδeₖeⱼ` (`j ≠ k`) and
`dⱼ²T_{−m+2} ∋ (m − 1)(m + 1)xⱼ²T_{−m−2} + 2(m − 1)U_{−m−1}xⱼeⱼ + (−m + 1)T_{−m} + (1/m)a_mδ`. -/
theorem dCoordD2_distT_two_sub_fixed (hm : 0 < m) (j k : Fin m) :
    (((m : ℂ) - 1) * (m + 1)) • coordMulD k (coordMulD j (distT m (-(m : ℂ) - 2))) +
        ((m : ℂ) - 1) • (rmulD (cliffordE j) (coordMulD k (distU m (-(m : ℂ) - 1))) +
          rmulD (cliffordE k) (coordMulD j (distU m (-(m : ℂ) - 1)))) +
        (if j = k then (1 - (m : ℂ)) • distT m (-(m : ℂ)) +
          ((sphereArea m / m : ℝ) : ℂ) • deltaD m
        else -((sphereArea m : ℝ) : ℂ) • rmulD (cliffordE k * cliffordE j) (deltaD m)) ∈
      dCoordD2 k j (distT m (2 - m)) := by
  have h := dCoordD2_distT_two_sub hm j k ((sphereArea m : ℝ) : ℂ)
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  convert h using 1
  split_ifs with hjk
  · subst hjk
    rw [cliffordE_mul_self, show rmulD (-1 : ComplexClifford m) (deltaD m) = -deltaD m by
      ext φ; simp]
    match_scalars <;> scalar_close
  · match_scalars <;> scalar_close

/-- **[Bra24a, §9.3]**, `λ = −m + 2`, with all `αⱼ = a_m`: `∂ₖ∂ⱼˢU_{−m+2} ∋
(m − 1)(m + 1)xⱼxₖˢU_{−m−2} + (−m + 1)ˢT_{−m−1}(xₖeⱼ + xⱼeₖ) − a_mωδeₖeⱼ` (`j ≠ k`) and
`∂ⱼ²ˢU_{−m+2} ∋ (m − 1)(m + 1)xⱼ²ˢU_{−m−2} + 2(−m + 1)ˢT_{−m−1}xⱼeⱼ + (−m + 1)ˢU_{−m} +
(1/m)a_mωδ`. -/
theorem mem_sCoordDerivClass2_signumU_two_sub_fixed (hm : 0 < m) (j k : Fin m) :
    (((m : ℂ) - 1) * (m + 1)) • sCoordMul k (sCoordMul j (signumU m (-(m : ℂ) - 2))) +
        (1 - (m : ℂ)) • (sRmulD (cliffordE j) (sCoordMul k (signumT m (-(m : ℂ) - 1))) +
          sRmulD (cliffordE k) (sCoordMul j (signumT m (-(m : ℂ) - 1)))) +
        (if j = k then (1 - (m : ℂ)) • signumU m (-(m : ℂ)) +
          ((sphereArea m / m : ℝ) : ℂ) • omegaD (deltaD m)
        else -((sphereArea m : ℝ) : ℂ) • sRmulD (cliffordE k * cliffordE j) (omegaD (deltaD m))) ∈
      sCoordDerivClass2 k j (signumU m (2 - m)) := by
  have h := mem_sCoordDerivClass2_vee (dCoordD2_distT_two_sub_fixed hm j k)
  rw [← vee_distT]
  convert h using 1
  simp only [signumT_eq, ← vee_distT, map_neg, sCoordMul_vee, sRmulD_vee, omegaD]
  split_ifs <;> simp only [map_add, map_smul] <;> module

/-! ## The introduction of §9: `Σ_{j<k} eⱼeₖ(dⱼdₖ − dₖdⱼ)` and `Σⱼ dⱼ²` -/

/-- **[Bra24a, §9]**: `Σⱼ dⱼ² = Z` on signumdistributions: `Σⱼ dⱼ²ˢU = (ΔˢU^∧)^∨`. -/
theorem sum_sCoordDeriv_sq (S : CliffordSignum m) :
    ∑ j, sCoordDeriv j (sCoordDeriv j S) = sLap S := by
  simp only [sCoordDeriv, sLap, signumPartner_apply, wedge_vee, ← map_sum, lapD_apply]

theorem deltaD_ne_zero : deltaD m ≠ 0 := by
  intro h
  have h2 := (rmulD_deltaD_eq_zero_iff (m := m) 1).1 (by rw [rmulD_one, h])
  exact one_ne_zero h2

theorem diracDeltaPow_one_ne_zero (hm : 0 < m) : diracDeltaPow m 1 ≠ 0 := by
  intro h
  have h1 := vecMulD_diracDeltaPow_one (m := m)
  rw [h, map_zero] at h1
  rcases smul_eq_zero.1 h1.symm with h2 | h2
  · exact (Nat.cast_ne_zero.2 hm.ne') h2
  · exact deltaD_ne_zero h2

/-- `0 ∈ [r⁻²S]` only for `S = 0`. -/
theorem zero_mem_sDivNormSq_iff (S : CliffordSignum m) : 0 ∈ sDivNormSq S ↔ S = 0 := by
  constructor
  · rintro ⟨B, hB, h0⟩
    have hB0 : B = 0 := vee_injective (by rw [h0, map_zero])
    rw [mem_divNormSq, hB0, map_zero] at hB
    rw [← vee_wedge S, ← hB, map_zero]
  · rintro rfl
    exact ⟨0, by rw [mem_divNormSq, map_zero, map_zero], map_zero _⟩

/-- **[Bra24a, §9], misprint**: the source's identity `Σ_{j<k} eⱼeₖ(dⱼdₖ − dₖdⱼ) = −(1/r²)Γ` fails.
On signumdistributions `dⱼdₖ = dₖdⱼ` (`sCoordDeriv_comm`, both are partners of `∂ⱼ∂ₖ = ∂ₖ∂ⱼ`),
so the left side vanishes, and `0 ∈ [r⁻²(−ΓˢU)]` would force `ΓˢU = 0`; for `m ≥ 2` this fails at
`ˢU = ωδ`, `Γ(ωδ) = (m − 1)ωδ`. -/
theorem commutator_identity_printed_false (hm : 2 ≤ m) :
    ¬ ∀ S : CliffordSignum m,
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
        signumPartner (lmulD (cliffordE p.1 * cliffordE p.2))
          (sCoordDeriv p.1 (sCoordDeriv p.2 S) - sCoordDeriv p.2 (sCoordDeriv p.1 S)) ∈
        sDivNormSq (-sGamma S) := by
  intro h
  have h1 := h (omegaD (deltaD m))
  have hz : ∀ p : Fin m × Fin m, sCoordDeriv p.1 (sCoordDeriv p.2 (omegaD (deltaD m))) -
      sCoordDeriv p.2 (sCoordDeriv p.1 (omegaD (deltaD m))) = 0 := fun p => by
    rw [sCoordDeriv_comm, sub_self]
  simp only [hz, map_zero, Finset.sum_const_zero] at h1
  rw [zero_mem_sDivNormSq_iff, neg_eq_zero, omegaD, sGamma_vee, gammaD_deltaD, sub_zero,
    map_smul] at h1
  rcases smul_eq_zero.1 h1 with h2 | h2
  · have : (m : ℂ) = 1 := by linear_combination h2
    have : m = 1 := by exact_mod_cast this
    omega
  · exact omegaD_deltaD_ne_zero h2

/-- **[Bra24a, §9], misprint**: the source's identity `Σⱼ dⱼ² = Δ − (m − 1)(1/r²)` fails. By
`sum_sCoordDeriv_sq` `Σⱼ dⱼ² = Z`, and with `Z = ∂_r² + (m − 1)(1/r)∂_r + (1/r²)Z*`,
`Δ = ∂_r² + (m − 1)(1/r)∂_r + (1/r²)Δ*` ([Bra24a, §4]) the printed identity says
`Z* − Δ* = −(m − 1)`; but `Z* − Δ* = 2Γ − (m − 1)`, which differs at `∂δ` (`Γ∂δ = (m − 1)∂δ`) for
`m ≥ 2`. The correct identity is `Σⱼ dⱼ² = Δ + (1/r²)(2Γ − (m − 1))`. -/
theorem sum_dCoord_sq_printed_false (hm : 2 ≤ m) :
    ¬ ∀ T : CliffordDist m, zStarD T - lapBeltramiD T = -((m : ℂ) - 1) • T := by
  intro h
  have h1 := h (diracDeltaPow m 1)
  have hG := gammaD_diracDeltaPow_odd (m := m) 0
  rw [Nat.mul_zero, Nat.zero_add] at hG
  rw [zStarD_apply, lapBeltramiD_apply, hG, map_smul, hG, smul_smul] at h1
  have h2 : (2 * ((m : ℂ) - 1)) • diracDeltaPow m 1 = 0 := by
    rw [← sub_eq_zero.2 h1]; match_scalars; ring
  rcases smul_eq_zero.1 h2 with h3 | h3
  · have : (m : ℂ) = 1 := by linear_combination h3 / 2
    have : m = 1 := by exact_mod_cast this
    omega
  · exact diracDeltaPow_one_ne_zero (by omega) h3

/-- **[Bra24a, §9]**: the correct form: `Z* − Δ* = 2Γ − (m − 1)`, so that
`Σⱼ dⱼ² = Z = Δ + (1/r²)(2Γ − (m − 1))`. -/
theorem zStarD_sub_lapBeltramiD (T : CliffordDist m) :
    zStarD T - lapBeltramiD T = (2 : ℂ) • gammaD T - ((m : ℂ) - 1) • T := by
  rw [zStarD_apply, lapBeltramiD_apply]; module

/-! ### `λ = −m − 2ℓ`: the class `dₖdⱼT_{−m−2ℓ}` -/

/-- `x∂ⱼ∂^{2l+1}δ = (m + 2l)∂ⱼ∂^{2l}δ − eⱼ∂^{2l+1}δ`. -/
theorem vecMulD_coordDerivD_diracDeltaPow_odd (j : Fin m) (l : ℕ) :
    vecMulD (coordDerivD j (diracDeltaPow m (2 * l + 1))) =
      ((m : ℂ) + 2 * l) • coordDerivD j (diracDeltaPow m (2 * l)) -
        lmulD (cliffordE j) (diracDeltaPow m (2 * l + 1)) := by
  rw [vecMulD_coordDerivD, vecMulD_diracDeltaPow_odd, map_smul]

/-- `eⱼ∂S + (∂S)eⱼ = −2∂ⱼS` for scalar `S`. -/
theorem lmulD_add_rmulD_diracD {S : CliffordDist m} (hS : IsScalarD S) (j : Fin m) :
    lmulD (cliffordE j) (diracD S) + rmulD (cliffordE j) (diracD S) =
      -(2 : ℂ) • coordDerivD j S := by
  have h : ∀ i : Fin m, lmulD (cliffordE j) (lmulD (cliffordE i) (coordDerivD i S)) +
      rmulD (cliffordE j) (lmulD (cliffordE i) (coordDerivD i S)) =
      if i = j then -(2 : ℂ) • coordDerivD j S else 0 := fun i => by
    rw [(hS.coordDerivD i).lmulD_eq, lmulD_rmulD, ((hS.coordDerivD i)).lmulD_eq, rmulD_rmulD,
      rmulD_rmulD, rmulD_add_rmulD, cliffordE_anticomm]
    split_ifs with hij hji hji
    · subst hij; ext φ; simp [mul_two, two_smul]
    · exact absurd hij.symm hji
    · exact absurd hji.symm hij
    · ext φ; simp
  rw [diracD_apply, map_sum, map_sum, ← Finset.sum_add_distrib, Finset.sum_congr rfl
    fun i _ => h i]
  simp

theorem isScalarD_diracDeltaPow_two_mul_add_two (l : ℕ) :
    IsScalarD (diracDeltaPow m (2 * l + 2)) := by
  rw [show 2 * l + 2 = 2 * (l + 1) by ring]; exact isScalarD_diracDeltaPow_even (l + 1)

/-- `x((1/(m + 2l + 2))∂ⱼ∂^{2l+1}δ eₖ − 1/((2l + 2)(m + 2l + 2)) ∂^{2l+2}δ eⱼeₖ) = ∂ⱼ∂^{2l}δ eₖ`. -/
theorem vecMulD_quot_coordDerivD_diracDeltaPow (j k : Fin m) (l : ℕ) :
    vecMulD ((1 / ((m : ℂ) + 2 * l + 2)) • rmulD (cliffordE k)
        (coordDerivD j (diracDeltaPow m (2 * l + 1))) -
      (1 / ((2 * (l : ℂ) + 2) * (m + 2 * l + 2))) •
        rmulD (cliffordE j * cliffordE k) (diracDeltaPow m (2 * l + 2))) =
      rmulD (cliffordE k) (coordDerivD j (diracDeltaPow m (2 * l))) := by
  have hl : (2 * (l : ℂ) + 2) ≠ 0 := by
    have : (2 * (l : ℂ) + 2) = ((2 * l + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by omega : 2 * l + 2 ≠ 0)
  have hm2 : ((m : ℂ) + 2 * l + 2) ≠ 0 := by
    have : ((m : ℂ) + 2 * l + 2) = ((m + 2 * l + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by omega : m + 2 * l + 2 ≠ 0)
  have hS : IsScalarD (diracDeltaPow m (2 * l)) := isScalarD_diracDeltaPow_even l
  have h1 := lmulD_add_rmulD_diracD hS j
  rw [← diracDeltaPow_succ] at h1
  rw [map_sub, map_smul, map_smul, vecMulD_rmulD, vecMulD_rmulD,
    vecMulD_coordDerivD_diracDeltaPow_odd, vecMulD_diracDeltaPow_even, ← rmulD_rmulD,
    map_sub, map_smul, map_smul, map_smul, eq_sub_of_add_eq h1]
  simp only [map_sub, map_smul]
  match_scalars <;> scalar_close

/-- `r²∂ⱼ = ∂ⱼr² − 2xⱼ`. -/
theorem normSqMulD_coordDerivD (j : Fin m) (T : CliffordDist m) :
    normSqMulD (coordDerivD j T) = coordDerivD j (normSqMulD T) - (2 : ℂ) • coordMulD j T := by
  rw [normSqMulD_apply, normSqMulD_apply, map_sum]
  have h : ∀ i, coordMulD i (coordMulD i (coordDerivD j T)) =
      coordDerivD j (coordMulD i (coordMulD i T)) -
        if i = j then (2 : ℂ) • coordMulD j T else 0 := fun i => by
    rw [coordMulD_coordDerivD, map_sub, coordMulD_coordDerivD]
    split_ifs with h
    · subst h; rw [two_smul]; abel
    · simp
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib]
  simp

/-- `r²∂ⱼ∂^{2l+2}δ = −(2l + 2)(m + 2l + 2)∂ⱼ∂^{2l}δ`. -/
theorem normSqMulD_coordDerivD_diracDeltaPow_even (j : Fin m) (l : ℕ) :
    normSqMulD (coordDerivD j (diracDeltaPow m (2 * l + 2))) =
      -((2 * (l : ℂ) + 2) * ((m : ℂ) + 2 * l + 2)) • coordDerivD j (diracDeltaPow m (2 * l)) := by
  rw [normSqMulD_coordDerivD, normSqMulD_diracDeltaPow_even, coordMulD_diracDeltaPow_even,
    map_smul, smul_smul, ← sub_smul]
  congr 1; ring

/-- **[Bra24a, §9.3]**, `λ = −m − 2ℓ`: `dₖdⱼT_{−m−2ℓ} ∋ (m + 2ℓ + 1)U_{−m−2ℓ−3}(xₖeⱼ + xⱼeₖ) +
(m + 2ℓ + 1)(m + 2ℓ + 3)xⱼxₖT_{−m−2ℓ−4} + (−1)^{ℓ+1} 1/((m + 2ℓ + 2)C(m, ℓ)) a_m
(∂ₖ∂^{2ℓ+1}δ eⱼ + ∂ⱼ∂^{2ℓ+1}δ eₖ) + 2(−1)^{ℓ+1} a_m/C(m, ℓ) ∂ⱼ∂ₖ∂^{2ℓ}δ` (`j ≠ k`), and
`dⱼ²T_{−m−2ℓ}` has the further terms `−(m + 2ℓ + 1)T_{−m−2ℓ−2} +
(−1)ˡ(m + 2ℓ)/C(m, ℓ + 1) a_m ∂^{2ℓ+2}δ`. -/
theorem dCoordD2_distT_exceptional (hm : 0 < m) (l : ℕ) (j k : Fin m) :
    ((m : ℂ) + 2 * l + 1) • (rmulD (cliffordE j) (coordMulD k (distU m (-(m : ℂ) - 2 * l - 3))) +
          rmulD (cliffordE k) (coordMulD j (distU m (-(m : ℂ) - 2 * l - 3)))) +
        (((m : ℂ) + 2 * l + 1) * (m + 2 * l + 3)) •
          coordMulD k (coordMulD j (distT m (-(m : ℂ) - 2 * l - 4))) +
        (((-1) ^ (l + 1) / ((m + 2 * l + 2) * cmlCoeff m l) * sphereArea m : ℝ) : ℂ) •
          (rmulD (cliffordE j) (coordDerivD k (diracDeltaPow m (2 * l + 1))) +
            rmulD (cliffordE k) (coordDerivD j (diracDeltaPow m (2 * l + 1)))) +
        ((2 * (-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
          coordDerivD j (coordDerivD k (diracDeltaPow m (2 * l))) +
        (if j = k then -((m : ℂ) + 2 * l + 1) • distT m (-(m : ℂ) - 2 * l - 2) +
          (((-1) ^ l * (m + 2 * l) / cmlCoeff m (l + 1) * sphereArea m : ℝ) : ℂ) •
            diracDeltaPow m (2 * l + 2) else 0) ∈
      dCoordD2 k j (distT m (-(m : ℂ) - 2 * l)) := by
  have hC := cmlCoeff_ne_zero hm l
  have hC' : ((cmlCoeff m l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hC
  have hm2' : ((m : ℂ) + 2 * l + 2) ≠ 0 := by
    have : ((m : ℂ) + 2 * l + 2) = ((m + 2 * l + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by omega : m + 2 * l + 2 ≠ 0)
  have hl : ((l : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero l
  have hD : lapD^[l] (deltaD m) = ((-1 : ℂ) ^ l) • diracDeltaPow m (2 * l) := by
    rw [diracDeltaPow_two_mul, smul_smul, ← mul_pow]; simp
  have hD1 : lapD^[l + 1] (deltaD m) = ((-1 : ℂ) ^ (l + 1)) • diracDeltaPow m (2 * l + 2) := by
    rw [show 2 * l + 2 = 2 * (l + 1) by ring, diracDeltaPow_two_mul, smul_smul, ← mul_pow]; simp
  set c : ℂ := ((sphereArea m / cmlCoeff m l : ℝ) : ℂ) with hc
  refine ⟨_, dCoordD_distT_exceptional hm l j, ?_⟩
  have h1 := vecMulD_lmulD_distU_quot (m := m) k (-(m : ℂ) - 2 * l - 1)
  have h2 := vecMulD_neg_rmulD_distU (m := m) k (-(m : ℂ) - 2 * l - 2)
  rw [show -(m : ℂ) - 2 * l - 1 - 1 = -(m : ℂ) - 2 * l - 2 by ring,
    show -(m : ℂ) - 2 * l - 1 - 2 = -(m : ℂ) - 2 * l - 3 by ring] at h1
  rw [show -(m : ℂ) - 2 * l - 2 - 1 = -(m : ℂ) - 2 * l - 3 by ring] at h2
  have hP := vecMulD_quot_coordDerivD_diracDeltaPow (m := m) j k l
  have hA : vecMulD (-rmulD (cliffordE j) (-lmulD (cliffordE k) (distT m (-(m : ℂ) - 2 * l - 2)) +
      (2 : ℂ) • coordMulD k (distU m (-(m : ℂ) - 2 * l - 3))) -
      ((m : ℂ) + 2 * l + 1) • coordMulD j (-rmulD (cliffordE k) (distU m (-(m : ℂ) - 2 * l - 3))) -
      (c * (-1) ^ l) • ((1 / ((m : ℂ) + 2 * l + 2)) • rmulD (cliffordE k)
        (coordDerivD j (diracDeltaPow m (2 * l + 1))) -
      (1 / ((2 * (l : ℂ) + 2) * (m + 2 * l + 2))) •
        rmulD (cliffordE j * cliffordE k) (diracDeltaPow m (2 * l + 2)))) =
      lmulD (cliffordE k) (-rmulD (cliffordE j) (distU m (-(m : ℂ) - 2 * l - 1)) -
        ((m : ℂ) + 2 * l + 1) • coordMulD j (distT m (-(m : ℂ) - 2 * l - 2)) -
        c • coordDerivD j (lapD^[l] (deltaD m))) := by
    rw [map_sub, map_sub, map_neg, vecMulD_rmulD, h1, map_smul, vecMulD_coordMulD, h2, map_smul,
      hP, map_sub, map_sub, map_neg, map_smul, map_smul, lmulD_rmulD, hD, map_smul, map_smul,
      ((isScalarD_diracDeltaPow_even l).coordDerivD j).lmulD_eq, smul_smul]
    rfl
  have hB : normSqMulD (-rmulD (cliffordE j) (distU m (-(m : ℂ) - 2 * l - 3)) -
      ((m : ℂ) + 2 * l + 1) • coordMulD j (distT m (-(m : ℂ) - 2 * l - 4)) +
      (c * (-1) ^ l / ((2 * (l : ℂ) + 2) * (m + 2 * l + 2))) •
        coordDerivD j (diracDeltaPow m (2 * l + 2))) =
      -rmulD (cliffordE j) (distU m (-(m : ℂ) - 2 * l - 1)) -
        ((m : ℂ) + 2 * l + 1) • coordMulD j (distT m (-(m : ℂ) - 2 * l - 2)) -
        c • coordDerivD j (lapD^[l] (deltaD m)) := by
    rw [map_add, map_sub, map_neg, normSqMulD_rmulD, normSqMulD_distU, map_smul,
      normSqMulD_coordMulD, normSqMulD_distT, map_smul, normSqMulD_coordDerivD_diracDeltaPow_even,
      show -(m : ℂ) - 2 * l - 3 + 2 = -(m : ℂ) - 2 * l - 1 by ring,
      show -(m : ℂ) - 2 * l - 4 + 2 = -(m : ℂ) - 2 * l - 2 by ring, hD, map_smul, smul_smul,
      smul_smul]
    rw [sub_eq_add_neg _ ((c * (-1) ^ l) • _), ← neg_smul]
    congr 2
    field_simp
  have h := mem_dCoordD hA hB
  convert h using 1
  have e := coordDerivD_distU_exceptional hm (l + 1) k
  rw [show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) - 2 * l - 1 by push_cast; ring,
    show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) - 1 = -(m : ℂ) - 2 * l - 3 by push_cast; ring,
    show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) = -(m : ℂ) - 2 * l - 2 by push_cast; ring,
    show 2 * (l + 1) + 1 = 2 * l + 3 by ring, coordMulD_diracDeltaPow_odd] at e
  have e2 := coordDerivD_distT_exceptional hm (l + 1) k
  rw [show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) - 2 = -(m : ℂ) - 2 * l - 4 by push_cast; ring,
    show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) = -(m : ℂ) - 2 * l - 2 by push_cast; ring] at e2
  simp only [map_add, map_sub, map_neg, map_smul, ← rmulD_coordDerivD, coordDerivD_coordMulD]
  rw [e, e2]
  simp only [map_add, map_sub, map_smul, coordMulD_coordDerivD_lapD_iterate_deltaD]
  simp only [hD, hD1, map_smul, coordMulD_coordDerivD,
    coordMulD_diracDeltaPow_even]
  simp only [← rmulD_coordMulD, coordMulD_comm j k,
    (isScalarD_diracDeltaPow_two_mul_add_two l).lmulD_eq,
    (isScalarD_distT (-(m : ℂ) - 2 * l - 2)).lmulD_eq, rmulD_rmulD, coordDerivD_comm k j]
  rw [cmlCoeff_succ hm]
  simp only [hc]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte, cliffordE_mul_self, rmulD_neg, rmulD_one]
    match_scalars <;> scalar_close
  · have hkj : cliffordE k * cliffordE j = -(cliffordE j * cliffordE k) := by
      have := cliffordE_anticomm (m := m) k j
      simp only [Ne.symm hjk, ↓reduceIte] at this
      exact eq_neg_of_add_eq_zero_left this
    simp only [hjk, Ne.symm hjk, ↓reduceIte]
    simp only [hkj, rmulD_neg]
    match_scalars <;> scalar_close

/-- **[Bra24a, §9.3]**, `λ = −m − 2ℓ`: `∂ₖ∂ⱼˢU_{−m−2ℓ} ∋ −(m + 2ℓ + 1)ˢT_{−m−2ℓ−3}(xₖeⱼ + xⱼeₖ) +
(m + 2ℓ + 1)(m + 2ℓ + 3)xⱼxₖˢU_{−m−2ℓ−4} + (−1)^{ℓ+1} 1/((m + 2ℓ + 2)C(m, ℓ)) a_m
ω(∂ₖ∂^{2ℓ+1}δ eⱼ + ∂ⱼ∂^{2ℓ+1}δ eₖ) + 2(−1)^{ℓ+1} a_m/C(m, ℓ) ω∂ⱼ∂ₖ∂^{2ℓ}δ` (`j ≠ k`), and
`∂ⱼ²ˢU_{−m−2ℓ}` has the further terms `−(m + 2ℓ + 1)ˢU_{−m−2ℓ−2} +
(−1)ˡ(m + 2ℓ)/C(m, ℓ + 1) a_m ω∂^{2ℓ+2}δ`. -/
theorem mem_sCoordDerivClass2_signumU_exceptional (hm : 0 < m) (l : ℕ) (j k : Fin m) :
    -((m : ℂ) + 2 * l + 1) •
          (sRmulD (cliffordE j) (sCoordMul k (signumT m (-(m : ℂ) - 2 * l - 3))) +
            sRmulD (cliffordE k) (sCoordMul j (signumT m (-(m : ℂ) - 2 * l - 3)))) +
        (((m : ℂ) + 2 * l + 1) * (m + 2 * l + 3)) •
          sCoordMul k (sCoordMul j (signumU m (-(m : ℂ) - 2 * l - 4))) +
        (((-1) ^ (l + 1) / ((m + 2 * l + 2) * cmlCoeff m l) * sphereArea m : ℝ) : ℂ) •
          omegaD (rmulD (cliffordE j) (coordDerivD k (diracDeltaPow m (2 * l + 1))) +
            rmulD (cliffordE k) (coordDerivD j (diracDeltaPow m (2 * l + 1)))) +
        ((2 * (-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
          omegaD (coordDerivD j (coordDerivD k (diracDeltaPow m (2 * l)))) +
        (if j = k then -((m : ℂ) + 2 * l + 1) • signumU m (-(m : ℂ) - 2 * l - 2) +
          (((-1) ^ l * (m + 2 * l) / cmlCoeff m (l + 1) * sphereArea m : ℝ) : ℂ) •
            omegaD (diracDeltaPow m (2 * l + 2)) else 0) ∈
      sCoordDerivClass2 k j (signumU m (-(m : ℂ) - 2 * l)) := by
  have h := mem_sCoordDerivClass2_vee (dCoordD2_distT_exceptional hm l j k)
  rw [← vee_distT]
  convert h using 1
  simp only [signumT_eq, ← vee_distT, map_neg, sCoordMul_vee, sRmulD_vee, omegaD]
  split_ifs <;> simp only [map_add, map_smul, map_zero] <;> module

/-- **[Bra24a, §9.3]**, `λ = −m`: `dₖdⱼT_{−m} ∋ (m + 1)U_{−m−3}(xₖeⱼ + xⱼeₖ) +
(m + 1)(m + 3)xⱼxₖT_{−m−4} − 1/(m(m + 2)) a_m(∂ₖ∂δ eⱼ + ∂ⱼ∂δ eₖ) − (2/m)a_m ∂ⱼ∂ₖδ` (`j ≠ k`), and
`dⱼ²T_{−m}` has the further terms `−(m + 1)T_{−m−2} + 1/(2(m + 2)) a_m ∂²δ`. -/
theorem dCoordD2_distT_neg (hm : 0 < m) (j k : Fin m) :
    ((m : ℂ) + 1) • (rmulD (cliffordE j) (coordMulD k (distU m (-(m : ℂ) - 3))) +
          rmulD (cliffordE k) (coordMulD j (distU m (-(m : ℂ) - 3)))) +
        (((m : ℂ) + 1) * (m + 3)) • coordMulD k (coordMulD j (distT m (-(m : ℂ) - 4))) -
        ((1 / (m * (m + 2)) * sphereArea m : ℝ) : ℂ) •
          (rmulD (cliffordE j) (coordDerivD k (diracDeltaPow m 1)) +
            rmulD (cliffordE k) (coordDerivD j (diracDeltaPow m 1))) -
        ((2 / m * sphereArea m : ℝ) : ℂ) • coordDerivD j (coordDerivD k (deltaD m)) +
        (if j = k then -((m : ℂ) + 1) • distT m (-(m : ℂ) - 2) +
          ((1 / (2 * (m + 2)) * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 2 else 0) ∈
      dCoordD2 k j (distT m (-(m : ℂ))) := by
  have h := dCoordD2_distT_exceptional hm 0 j k
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, zero_add, cmlCoeff_succ hm,
    cmlCoeff_zero hm, diracDeltaPow_zero] at h
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hm'' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hm2' : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast hm2
  convert h using 1
  split_ifs <;> match_scalars <;> scalar_close

/-- **[Bra24a, §9.3]**, `λ = −m`: `∂ₖ∂ⱼˢU_{−m} ∋ −(m + 1)ˢT_{−m−3}(xₖeⱼ + xⱼeₖ) +
(m + 1)(m + 3)xⱼxₖˢU_{−m−4} − 1/(m(m + 2)) a_m ω(∂ₖ∂δ eⱼ + ∂ⱼ∂δ eₖ) − (2/m)a_m ω∂ⱼ∂ₖδ`
(`j ≠ k`), and `∂ⱼ²ˢU_{−m}` has the further terms `−(m + 1)ˢU_{−m−2} + 1/(2(m + 2)) a_m ω∂²δ`. -/
theorem mem_sCoordDerivClass2_signumU_neg (hm : 0 < m) (j k : Fin m) :
    -((m : ℂ) + 1) • (sRmulD (cliffordE j) (sCoordMul k (signumT m (-(m : ℂ) - 3))) +
          sRmulD (cliffordE k) (sCoordMul j (signumT m (-(m : ℂ) - 3)))) +
        (((m : ℂ) + 1) * (m + 3)) • sCoordMul k (sCoordMul j (signumU m (-(m : ℂ) - 4))) -
        ((1 / (m * (m + 2)) * sphereArea m : ℝ) : ℂ) •
          omegaD (rmulD (cliffordE j) (coordDerivD k (diracDeltaPow m 1)) +
            rmulD (cliffordE k) (coordDerivD j (diracDeltaPow m 1))) -
        ((2 / m * sphereArea m : ℝ) : ℂ) • omegaD (coordDerivD j (coordDerivD k (deltaD m))) +
        (if j = k then -((m : ℂ) + 1) • signumU m (-(m : ℂ) - 2) +
          ((1 / (2 * (m + 2)) * sphereArea m : ℝ) : ℂ) • omegaD (diracDeltaPow m 2) else 0) ∈
      sCoordDerivClass2 k j (signumU m (-(m : ℂ))) := by
  have h := mem_sCoordDerivClass2_vee (dCoordD2_distT_neg hm j k)
  rw [← vee_distT]
  convert h using 1
  simp only [signumT_eq, ← vee_distT, map_neg, sCoordMul_vee, sRmulD_vee, omegaD]
  split_ifs <;> simp only [map_add, map_sub, map_smul, map_zero] <;> module

/-! ### `λ = −m − 2ℓ + 1`: the class `dₖdⱼU_{−m−2ℓ+1}` -/

/-- `xeⱼ = −eⱼx − 2xⱼ`. -/
theorem vecMulD_lmulD_cliffordE (j : Fin m) (T : CliffordDist m) :
    vecMulD (lmulD (cliffordE j) T) =
      -lmulD (cliffordE j) (vecMulD T) - (2 : ℂ) • coordMulD j T := by
  rw [vecMulD_apply, vecMulD_apply]
  have h : ∀ i : Fin m, lmulD (cliffordE i) (coordMulD i (lmulD (cliffordE j) T)) =
      -lmulD (cliffordE j) (lmulD (cliffordE i) (coordMulD i T)) +
        if i = j then -(2 : ℂ) • coordMulD j T else 0 := fun i => by
    rw [← lmulD_coordMulD, lmulD_lmulD, lmulD_lmulD, eq_sub_of_add_eq (cliffordE_anticomm i j)]
    split_ifs with hij
    · subst hij; ext φ; simp [sub_mul, two_mul, two_smul]; abel
    · ext φ; simp
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← map_sum]
  simp [sub_eq_add_neg]

/-- `x(−(m + 2l)/((2l + 2)(m + 2l + 2)) eₖ∂^{2l+2}δ − 2/(m + 2l + 2) ∂ₖ∂^{2l+1}δ) =
eₖ∂^{2l+1}δ`. -/
theorem vecMulD_quot_diracDeltaPow_odd (k : Fin m) (l : ℕ) :
    vecMulD ((-((m : ℂ) + 2 * l) / ((2 * (l : ℂ) + 2) * (m + 2 * l + 2))) •
        lmulD (cliffordE k) (diracDeltaPow m (2 * l + 2)) +
      (-2 / ((m : ℂ) + 2 * l + 2)) • coordDerivD k (diracDeltaPow m (2 * l + 1))) =
      lmulD (cliffordE k) (diracDeltaPow m (2 * l + 1)) := by
  have hl : (2 * (l : ℂ) + 2) ≠ 0 := by
    have : (2 * (l : ℂ) + 2) = ((2 * l + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by omega : 2 * l + 2 ≠ 0)
  have hm2 : ((m : ℂ) + 2 * l + 2) ≠ 0 := by
    have : ((m : ℂ) + 2 * l + 2) = ((m + 2 * l + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by omega : m + 2 * l + 2 ≠ 0)
  rw [map_add, map_smul, map_smul, vecMulD_lmulD_cliffordE, vecMulD_diracDeltaPow_even,
    coordMulD_diracDeltaPow_even, vecMulD_coordDerivD_diracDeltaPow_odd]
  simp only [map_smul]
  match_scalars <;> scalar_close

/-- `dₖdⱼU_{−m−2l+1}` before the reduction of its `δ`-terms. -/
theorem dCoordD2_distU_exceptional_aux (hm : 0 < m) (l : ℕ) (j k : Fin m) :
    (((m : ℂ) + 2 * l - 1) * (m + 2 * l + 1)) •
        coordMulD k (coordMulD j (distU m (-(m : ℂ) - 2 * l - 3))) +
      ((((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) *
          (2 * ((m : ℂ) + 2 * l) / ((m : ℂ) + 2 * l + 2))) •
        (coordMulD j (coordDerivD k (diracDeltaPow m (2 * l + 1))) -
          lmulD (cliffordE k) (coordDerivD j (diracDeltaPow m (2 * l)))) +
      (if j = k then -((m : ℂ) + 2 * l - 1) • distU m (-(m : ℂ) - 2 * l - 1) +
        (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
          diracDeltaPow m (2 * l + 1) else 0) ∈
      dCoordD2 k j (distU m (-(m : ℂ) - 2 * l + 1)) := by
  have hC := cmlCoeff_ne_zero hm l
  have hC' : ((cmlCoeff m l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hC
  have hm2' : ((m : ℂ) + 2 * l + 2) ≠ 0 := by
    have : ((m : ℂ) + 2 * l + 2) = ((m + 2 * l + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by omega : m + 2 * l + 2 ≠ 0)
  have hl : ((l : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero l
  set c₁ : ℂ := (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) with hc₁
  refine ⟨_, dCoordD_distU_exceptional hm l j, ?_⟩
  have h1 := vecMulD_lmulD_distU_quot (m := m) k (-(m : ℂ) - 2 * l - 1)
  rw [show -(m : ℂ) - 2 * l - 1 - 1 = -(m : ℂ) - 2 * l - 2 by ring,
    show -(m : ℂ) - 2 * l - 1 - 2 = -(m : ℂ) - 2 * l - 3 by ring] at h1
  have hQ := vecMulD_quot_diracDeltaPow_odd (m := m) k l
  have hA : vecMulD (-((m : ℂ) + 2 * l - 1) • coordMulD j
        (-lmulD (cliffordE k) (distT m (-(m : ℂ) - 2 * l - 2)) +
          (2 : ℂ) • coordMulD k (distU m (-(m : ℂ) - 2 * l - 3))) +
      c₁ • coordMulD j ((-((m : ℂ) + 2 * l) / ((2 * (l : ℂ) + 2) * (m + 2 * l + 2))) •
        lmulD (cliffordE k) (diracDeltaPow m (2 * l + 2)) +
      (-2 / ((m : ℂ) + 2 * l + 2)) • coordDerivD k (diracDeltaPow m (2 * l + 1)))) =
      lmulD (cliffordE k) (-((m : ℂ) + 2 * l - 1) • coordMulD j (distU m (-(m : ℂ) - 2 * l - 1)) +
        c₁ • coordMulD j (diracDeltaPow m (2 * l + 1))) := by
    rw [map_add, map_smul, map_smul, vecMulD_coordMulD, vecMulD_coordMulD, h1, hQ, map_add,
      map_smul, map_smul]
    rfl
  have hB : normSqMulD (-((m : ℂ) + 2 * l - 1) • coordMulD j (distU m (-(m : ℂ) - 2 * l - 3)) +
      (c₁ * (-1 / (((m : ℂ) + 2 * l + 2) * (2 * l + 2)))) •
        coordMulD j (diracDeltaPow m (2 * l + 3))) =
      -((m : ℂ) + 2 * l - 1) • coordMulD j (distU m (-(m : ℂ) - 2 * l - 1)) +
        c₁ • coordMulD j (diracDeltaPow m (2 * l + 1)) := by
    rw [map_add, map_smul, map_smul, normSqMulD_coordMulD, normSqMulD_coordMulD, normSqMulD_distU,
      normSqMulD_diracDeltaPow_odd, show -(m : ℂ) - 2 * l - 3 + 2 = -(m : ℂ) - 2 * l - 1 by ring,
      map_smul, smul_smul]
    congr 2
    field_simp
  have h := mem_dCoordD hA hB
  convert h using 1
  have e := coordDerivD_distU_exceptional hm (l + 1) k
  rw [show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) - 2 * l - 1 by push_cast; ring,
    show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) - 1 = -(m : ℂ) - 2 * l - 3 by push_cast; ring,
    show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) = -(m : ℂ) - 2 * l - 2 by push_cast; ring,
    show 2 * (l + 1) + 1 = 2 * l + 3 by ring] at e
  simp only [map_add, map_smul, coordDerivD_coordMulD]
  rw [e, coordMulD_comm k j (diracDeltaPow m (2 * l + 3))]
  simp only [map_add, map_sub, map_neg, map_smul, coordMulD_diracDeltaPow_odd, ← lmulD_coordMulD,
    coordMulD_diracDeltaPow_even, ← rmulD_coordMulD, coordMulD_comm j k,
    ((isScalarD_distT (-(m : ℂ) - 2 * l - 2)).coordMulD j).lmulD_eq]
  rw [cmlCoeff_succ hm]
  simp only [hc₁]
  split_ifs <;> match_scalars <;> scalar_close

/-- **[Bra24a, §9.4]**, `λ = −m − 2ℓ + 1`, `ℓ = l + 1 ≥ 1`: `dₖdⱼU_{−m−2ℓ+1} ∋
(m + 2ℓ − 1)(m + 2ℓ + 1)xⱼxₖU_{−m−2ℓ−3} + (−1)ˡ 2(m + 2ℓ)(2ℓ + 2)/C(m, ℓ + 1) a_m
(eₖ∂ⱼ∂^{2ℓ}δ + eⱼ∂ₖ∂^{2ℓ}δ) + (−1)^{ℓ+1} 2(m + 2ℓ)(2ℓ + 2)(2ℓ)/C(m, ℓ + 1) a_m ∂ⱼ∂ₖ∂^{2ℓ−1}δ`
(`j ≠ k`), and `dⱼ²U_{−m−2ℓ+1}` has the further terms `−(m + 2ℓ − 1)U_{−m−2ℓ−1} +
(−1)ˡ(2ℓ + 2)(m + 2ℓ − 2)/C(m, ℓ + 1) a_m ∂^{2ℓ+1}δ`. -/
theorem dCoordD2_distU_exceptional (hm : 0 < m) (l : ℕ) (j k : Fin m) :
    (((m : ℂ) + 2 * l + 1) * (m + 2 * l + 3)) •
        coordMulD k (coordMulD j (distU m (-(m : ℂ) - 2 * l - 5))) +
      (((-1) ^ (l + 1) * 2 * (m + 2 * l + 2) * (2 * l + 4) / cmlCoeff m (l + 2) *
          sphereArea m : ℝ) : ℂ) •
        (lmulD (cliffordE k) (coordDerivD j (diracDeltaPow m (2 * l + 2))) +
          lmulD (cliffordE j) (coordDerivD k (diracDeltaPow m (2 * l + 2)))) +
      (((-1) ^ (l + 2) * 2 * (m + 2 * l + 2) * (2 * l + 4) * (2 * l + 2) / cmlCoeff m (l + 2) *
          sphereArea m : ℝ) : ℂ) • coordDerivD j (coordDerivD k (diracDeltaPow m (2 * l + 1))) +
      (if j = k then -((m : ℂ) + 2 * l + 1) • distU m (-(m : ℂ) - 2 * l - 3) +
        (((-1) ^ (l + 1) * (2 * l + 4) * (m + 2 * l) / cmlCoeff m (l + 2) * sphereArea m : ℝ) : ℂ) •
          diracDeltaPow m (2 * l + 3) else 0) ∈
      dCoordD2 k j (distU m (-(m : ℂ) - 2 * l - 1)) := by
  have h := dCoordD2_distU_exceptional_aux hm (l + 1) j k
  have hC := cmlCoeff_ne_zero hm (l + 1)
  have hC' : ((cmlCoeff m (l + 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hC
  have hm4 : ((m : ℂ) + 2 * l + 4) ≠ 0 := by
    have : ((m : ℂ) + 2 * l + 4) = ((m + 2 * l + 4 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by omega : m + 2 * l + 4 ≠ 0)
  have hl2 : ((l : ℂ) + 2) ≠ 0 := by
    have : ((l : ℂ) + 2) = ((l + 2 : ℕ) : ℂ) := by push_cast; ring
    rw [this]; exact_mod_cast (by omega : l + 2 ≠ 0)
  have hm4' : ((m : ℂ) + 2 * ((l : ℂ) + 1) + 2) ≠ 0 := by
    rw [show ((m : ℂ) + 2 * ((l : ℂ) + 1) + 2) = (m : ℂ) + 2 * l + 4 by ring]; exact hm4
  have hl2' : ((l : ℂ) + 1 + 1) ≠ 0 := by
    rw [show ((l : ℂ) + 1 + 1) = (l : ℂ) + 2 by ring]; exact hl2
  rw [show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) - 2 * l - 1 by push_cast; ring,
    show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) - 3 = -(m : ℂ) - 2 * l - 5 by push_cast; ring,
    show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) - 1 = -(m : ℂ) - 2 * l - 3 by push_cast; ring,
    show 2 * (l + 1) + 1 = 2 * l + 3 by ring, show 2 * (l + 1) = 2 * l + 2 by ring,
    coordMulD_coordDerivD, coordMulD_diracDeltaPow_odd] at h
  convert h using 1
  simp only [map_sub, map_smul, ← lmulD_coordDerivD, coordDerivD_comm k j]
  rw [show l + 2 = l + 1 + 1 from rfl, cmlCoeff_succ hm (l + 1)]
  split_ifs <;> match_scalars <;> scalar_close

/-- **[Bra24a, §9.4]**, `λ = −m + 1` ("putting `ℓ = 0`"): `dₖdⱼU_{−m+1} ∋
(m − 1)(m + 1)xₖxⱼU_{−m−3} + 2/(m + 2) a_m(eₖ∂ⱼδ + eⱼ∂ₖδ)` (`j ≠ k`), and `dⱼ²U_{−m+1}` has the
further terms `−(m − 1)U_{−m−1} + (m − 2)/(m(m + 2)) a_m ∂δ`. -/
theorem dCoordD2_distU_one_sub (hm : 0 < m) (j k : Fin m) :
    (((m : ℂ) - 1) * (m + 1)) • coordMulD k (coordMulD j (distU m (-(m : ℂ) - 3))) +
      ((2 / (m + 2) * sphereArea m : ℝ) : ℂ) •
        (lmulD (cliffordE k) (coordDerivD j (deltaD m)) +
          lmulD (cliffordE j) (coordDerivD k (deltaD m))) +
      (if j = k then -((m : ℂ) - 1) • distU m (-(m : ℂ) - 1) +
        (((m - 2) / (m * (m + 2)) * sphereArea m : ℝ) : ℂ) • diracDeltaPow m 1 else 0) ∈
      dCoordD2 k j (distU m (1 - m)) := by
  have h := dCoordD2_distU_exceptional_aux hm 0 j k
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, zero_add, cmlCoeff_zero hm,
    diracDeltaPow_zero, coordMulD_coordDerivD, coordMulD_diracDeltaPow_one] at h
  rw [show (1 : ℂ) - m = -(m : ℂ) + 1 by ring]
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
  have hm'' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hm2' : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast hm2
  convert h using 1
  simp only [map_neg, ← lmulD_coordDerivD]
  split_ifs <;> match_scalars <;> scalar_close

/-- **[Bra24a, §9.4]**, `λ = −m − 2ℓ + 1`, `ℓ = l + 1 ≥ 1`: `∂ₖ∂ⱼˢT_{−m−2ℓ+1} ∋
(m + 2ℓ − 1)(m + 2ℓ + 1)xⱼxₖˢT_{−m−2ℓ−3} + (−1)^{ℓ+1} 2(m + 2ℓ)(2ℓ + 2)/C(m, ℓ + 1) a_m
ω(eₖ∂ⱼ∂^{2ℓ}δ + eⱼ∂ₖ∂^{2ℓ}δ) + (−1)ˡ 2(m + 2ℓ)(2ℓ + 2)(2ℓ)/C(m, ℓ + 1) a_m ω∂ⱼ∂ₖ∂^{2ℓ−1}δ`
(`j ≠ k`), and `∂ⱼ²ˢT_{−m−2ℓ+1}` has the further terms `−(m + 2ℓ − 1)ˢT_{−m−2ℓ−1} +
(−1)^{ℓ+1}(2ℓ + 2)(m + 2ℓ − 2)/C(m, ℓ + 1) a_m ω∂^{2ℓ+1}δ`. -/
theorem mem_sCoordDerivClass2_signumT_exceptional (hm : 0 < m) (l : ℕ) (j k : Fin m) :
    (((m : ℂ) + 2 * l + 1) * (m + 2 * l + 3)) •
        sCoordMul k (sCoordMul j (signumT m (-(m : ℂ) - 2 * l - 5))) +
      (((-1) ^ (l + 2) * 2 * (m + 2 * l + 2) * (2 * l + 4) / cmlCoeff m (l + 2) *
          sphereArea m : ℝ) : ℂ) •
        omegaD (lmulD (cliffordE k) (coordDerivD j (diracDeltaPow m (2 * l + 2))) +
          lmulD (cliffordE j) (coordDerivD k (diracDeltaPow m (2 * l + 2)))) +
      (((-1) ^ (l + 1) * 2 * (m + 2 * l + 2) * (2 * l + 4) * (2 * l + 2) / cmlCoeff m (l + 2) *
          sphereArea m : ℝ) : ℂ) •
        omegaD (coordDerivD j (coordDerivD k (diracDeltaPow m (2 * l + 1)))) +
      (if j = k then -((m : ℂ) + 2 * l + 1) • signumT m (-(m : ℂ) - 2 * l - 3) +
        (((-1) ^ (l + 2) * (2 * l + 4) * (m + 2 * l) / cmlCoeff m (l + 2) * sphereArea m : ℝ) : ℂ) •
          omegaD (diracDeltaPow m (2 * l + 3)) else 0) ∈
      sCoordDerivClass2 k j (signumT m (-(m : ℂ) - 2 * l - 1)) := by
  have h := mem_sCoordDerivClass2_vee (neg_mem_dCoordD2_neg (dCoordD2_distU_exceptional hm l j k))
  rw [signumT_eq_vee]
  convert h using 1
  simp only [signumT_eq, map_neg, sCoordMul_vee, omegaD]
  split_ifs <;> simp only [map_add, map_smul, map_zero] <;> match_scalars <;>
    scalar_close

/-- **[Bra24a, §9.4]**, `λ = −m + 1`: `∂ₖ∂ⱼˢT_{−m+1} ∋ (m − 1)(m + 1)xₖxⱼˢT_{−m−3} −
2/(m + 2) a_m ω(eₖ∂ⱼδ + eⱼ∂ₖδ)` (`j ≠ k`), and `∂ⱼ²ˢT_{−m+1}` has the further terms
`−(m − 1)ˢT_{−m−1} − (m − 2)/(m(m + 2)) a_m ω∂δ`. -/
theorem mem_sCoordDerivClass2_signumT_one_sub (hm : 0 < m) (j k : Fin m) :
    (((m : ℂ) - 1) * (m + 1)) • sCoordMul k (sCoordMul j (signumT m (-(m : ℂ) - 3))) -
      ((2 / (m + 2) * sphereArea m : ℝ) : ℂ) •
        omegaD (lmulD (cliffordE k) (coordDerivD j (deltaD m)) +
          lmulD (cliffordE j) (coordDerivD k (deltaD m))) +
      (if j = k then -((m : ℂ) - 1) • signumT m (-(m : ℂ) - 1) -
        (((m - 2) / (m * (m + 2)) * sphereArea m : ℝ) : ℂ) • omegaD (diracDeltaPow m 1) else 0) ∈
      sCoordDerivClass2 k j (signumT m (1 - m)) := by
  have h := mem_sCoordDerivClass2_vee (neg_mem_dCoordD2_neg (dCoordD2_distU_one_sub hm j k))
  rw [signumT_eq_vee]
  convert h using 1
  simp only [signumT_eq, map_neg, sCoordMul_vee, omegaD]
  split_ifs <;> simp only [map_add, map_smul, map_zero] <;> module

end CliffordAnalysis
