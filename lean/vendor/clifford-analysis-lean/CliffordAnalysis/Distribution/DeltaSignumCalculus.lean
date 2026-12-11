/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.DeltaRadialCalculus
public import CliffordAnalysis.Distribution.RadialFamiliesPhysics

/-!
# The signumdistributions associated to the delta distribution

[Bra24c, §§16–20]. In the signum model of `Distribution/SignumCalculus.lean` (a signumdistribution
`ˢU` stored as `φ ↦ ⟨ˢU, ωφ⟩`, `ωT = vee T`, `rT = (−xT)^∨`, `∂_rT = [x⁻¹ET]^∨`, `r⁻¹T = [x⁻¹T]^∨`),
with `∂_r^{2k}δ = radialSecondPowDelta k`, `ω∂_r^{2k+1}δ = omegaRadialOddPowDelta k`,
`∂_r^{2k+1}δ = radialOddPowDelta k`:

* §16 — `radialMulD_diracDeltaPow_two_mul_add_one`, `radialMulD_omegaRadialOddPowDelta` (`rω∂_r^{2k+1}δ =
  −(m + 2k)ω∂_r^{2k}δ`), `radialMulD_radialSecondPowDelta_succ` (`r∂_r^{2k+2}δ =
  −(m + 2k + 1)∂_r^{2k+1}δ`), `omegaD_radialSecondPowDelta_succ_mem_radialDerivD` (`∂_r(ω∂_r^{2k+1}δ) =
  ω∂_r^{2k+2}δ`), `radialOddPowDelta_mem_radialDerivD` (`∂_r∂_r^{2k}δ = ∂_r^{2k+1}δ`), …;
* §17 — `D(ωδ)`, `Z(ωδ)`, `Dδ = (1/m)∂δ`, `Zδ = (m + 1)/(2m) Δδ`; the operator
  `F = D + r⁻¹∂_ω = −x⁻¹(E + (m − 1))` (`fOperatorD`), `∂ + D − F = ω∂_r`, its signum invariance,
  `Fδ`, `−F²δ`;
* §18 — the classes `r⁻²ᵏT` (`divNormSqPow`), `r^{−2k−1}T` (`radialDivOddPowD`) and their partners on
  signumdistributions, with the quotients of `∂ⁿδ`, `∂_r^{2k}δ`, `∂_r^{2k+1}δ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions ContDiff

namespace CliffordAnalysis

variable {m : ℕ}

/-! ## Helpers -/

theorem smul_mem_divXPow {k : ℕ} {S T : CliffordDist m} (h : S ∈ divXPow k T) (c : ℂ) :
    c • S ∈ divXPow k (c • T) := by
  rw [divXPow, Set.mem_ofPred_eq, linearMap_iterate_smul, h]

theorem vee_neg (T : CliffordDist m) : vee (-T) = -vee T := map_neg _ _

theorem vee_smul (c : ℂ) (T : CliffordDist m) : vee (c • T) = c • vee T := map_smul _ _ _

/-- `x∂_r^{2k+2}δ = −(m + 2k + 1) ω∂_r^{2k+1}δ`. -/
theorem vecMulD_radialSecondPowDelta_succ (k : ℕ) :
    vecMulD (radialSecondPowDelta m (k + 1)) = -((m : ℂ) + 2 * k + 1) • omegaRadialOddPowDelta m k := by
  rw [radialSecondPowDelta_eq, omegaRadialOddPowDelta_eq, map_smul,
    show 2 * (k + 1) = 2 * k + 1 + 1 by ring, vecMulD_diracDeltaPow_eq, Nat.add_sub_cancel,
    show 2 * k + 1 + 1 = 2 * (k + 1) by ring, deltaMulCoeff_two_mul, smul_smul, smul_smul,
    radialCoeff_succ]
  congr 1
  have : (2 * (k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 2 ≠ 0)
  push_cast; field_simp; ring

/-- `xω∂_r^{2k+1}δ = (m + 2k) ∂_r^{2k}δ`. -/
theorem vecMulD_omegaRadialOddPowDelta (k : ℕ) :
    vecMulD (omegaRadialOddPowDelta m k) = ((m : ℂ) + 2 * k) • radialSecondPowDelta m k := by
  rw [radialSecondPowDelta_eq, omegaRadialOddPowDelta_eq, map_smul, vecMulD_diracDeltaPow_odd,
    smul_smul, smul_smul]
  congr 1; ring

theorem eulerD_radialSecondPowDelta (k : ℕ) :
    eulerD (radialSecondPowDelta m k) = -((m : ℂ) + 2 * k) • radialSecondPowDelta m k := by
  rw [radialSecondPowDelta_eq, map_smul, eulerD_diracDeltaPow, smul_comm]; push_cast; rfl

theorem eulerD_omegaRadialOddPowDelta (k : ℕ) :
    eulerD (omegaRadialOddPowDelta m k) =
      -((m : ℂ) + 2 * k + 1) • omegaRadialOddPowDelta m k := by
  rw [omegaRadialOddPowDelta_eq, map_smul, eulerD_diracDeltaPow, smul_comm]; push_cast; ring_nf

/-! ## §16: `ωδ`, `∂_rδ`, `rδ` and the products by `r` -/

/-- **`rδ = 0`** [Bra24c, Definition 15]. -/
theorem radialMulD_deltaD : radialMulD (deltaD m) = 0 := by
  rw [radialMulD, vecMulD_deltaD, neg_zero, map_zero]

/-- **`x(ωδ) = 0`** [Bra24c, Definition 15]. -/
theorem sVecMul_omegaD_deltaD : sVecMul (omegaD (deltaD m)) = 0 := by
  rw [sVecMul, omegaD, signumPartner_vee, vecMulD_deltaD, map_zero]

/-- **(15)**: `r(ω∂_r)δ = r∂δ = −mωδ`. -/
theorem radialMulD_diracDeltaPow_one : radialMulD (diracDeltaPow m 1) = -(m : ℂ) • omegaD (deltaD m) := by
  rw [radialMulD, vecMulD_diracDeltaPow_one, omegaD, ← vee_smul, neg_smul]

/-- **`r ω∂_r^{2k+1}δ = −(m + 2k) ω∂_r^{2k}δ`** [Bra24c, §16, Property 1]. -/
theorem radialMulD_omegaRadialOddPowDelta (k : ℕ) :
    radialMulD (omegaRadialOddPowDelta m k) = -((m : ℂ) + 2 * k) • omegaD (radialSecondPowDelta m k) := by
  rw [radialMulD, vecMulD_omegaRadialOddPowDelta, omegaD, ← vee_smul]; congr 1; module

/-- **`r∂_r^{2k+2}δ = −(m + 2k + 1) ∂_r^{2k+1}δ`** [Bra24c, Definition 18, Property 1]. -/
theorem radialMulD_radialSecondPowDelta_succ (k : ℕ) :
    radialMulD (radialSecondPowDelta m (k + 1)) =
      -((m : ℂ) + 2 * k + 1) • radialOddPowDelta m k := by
  rw [radialMulD, vecMulD_radialSecondPowDelta_succ, radialOddPowDelta, omegaD, ← vee_neg,
    ← vee_smul]; congr 1; module

/-- **`∂_r(ω∂_r^{2k+1}δ) = ω∂_r^{2k+2}δ`** [Bra24c, Property 1]. -/
theorem omegaD_radialSecondPowDelta_succ_mem_radialDerivD (k : ℕ) :
    omegaD (radialSecondPowDelta m (k + 1)) ∈ radialDerivD (omegaRadialOddPowDelta m k) :=
  ⟨_, by rw [mem_divX, vecMulD_radialSecondPowDelta_succ, eulerD_omegaRadialOddPowDelta], rfl⟩

/-- **`∂_r∂_r^{2k}δ = ∂_r^{2k+1}δ`** [Bra24c, §16, Property 1]. -/
theorem radialOddPowDelta_mem_radialDerivD (k : ℕ) :
    radialOddPowDelta m k ∈ radialDerivD (radialSecondPowDelta m k) :=
  ⟨-omegaRadialOddPowDelta m k, by
    rw [mem_divX, map_neg, vecMulD_omegaRadialOddPowDelta, eulerD_radialSecondPowDelta, neg_smul],
    by rw [radialOddPowDelta, omegaD, vee_neg]⟩

/-- **`(ω∂_r)(ω∂_r^{2k+1}δ) = −∂_r^{2k+2}δ`**, the diagram of [Bra24c, §16]. -/
theorem neg_radialSecondPowDelta_succ_mem_radialDiracD (k : ℕ) :
    -radialSecondPowDelta m (k + 1) ∈ radialDiracD (omegaRadialOddPowDelta m k) := by
  rw [radialDiracD, mem_divX, map_neg, vecMulD_radialSecondPowDelta_succ,
    eulerD_omegaRadialOddPowDelta]

/-- **`(ω∂_r)(ωδ) = −∂_rδ`** [Bra24c, §16]. -/
theorem neg_radialDerivDelta_mem_signumPartnerSet_radialDiracD :
    -radialDerivDelta m ∈ signumPartnerSet radialDiracD (omegaD (deltaD m)) := by
  rw [radialDerivDelta, neg_neg]
  exact vee_mem_signumPartnerSet diracDeltaPow_one_mem_radialDiracD

/-- **`∂_r∂^{2k+1}δ = (−1)ᵏ (m + 2k + 1)/(2(k + 1)) ωΔ^{k+1}δ`** [Bra24c, §16]. -/
theorem omegaD_lapD_iterate_mem_radialDerivD (k : ℕ) :
    ((-1) ^ k * (((m : ℂ) + 2 * k + 1) / (2 * (k + 1)))) • omegaD (lapD^[k + 1] (deltaD m)) ∈
      radialDerivD (diracDeltaPow m (2 * k + 1)) := by
  refine ⟨((-1) ^ k * (((m : ℂ) + 2 * k + 1) / (2 * (k + 1)))) • lapD^[k + 1] (deltaD m), ?_,
    by rw [omegaD, vee_smul]⟩
  have hl : lapD^[k + 1] (deltaD m) = ((-1 : ℂ) ^ (k + 1)) • diracDeltaPow m (2 * k + 2) := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, diracDeltaPow_two_mul, smul_smul, ← mul_pow]; simp
  rw [mem_divX, map_smul, eulerD_diracDeltaPow, hl, map_smul, vecMulD_diracDeltaPow_even,
    smul_smul, smul_smul]
  congr 1
  have : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rcases neg_one_pow_eq_or ℂ k with h | h <;> rw [pow_succ, h] <;> push_cast <;> field_simp <;>
    ring

/-- **`rΔδ = −2∂_rδ`** [Bra24c, Definition 17]. -/
theorem radialMulD_lapD_deltaD : radialMulD (lapD (deltaD m)) = -(2 : ℂ) • radialDerivDelta m := by
  have h2 : vecMulD (diracDeltaPow m 2) = (2 : ℂ) • diracDeltaPow m 1 := by
    simpa using vecMulD_diracDeltaPow_even (m := m) 0
  rw [radialMulD, lapD_deltaD_eq_neg, map_neg vecMulD, neg_neg, h2, radialDerivDelta, omegaD,
    ← vee_neg,
    ← vee_smul]
  congr 1; module

/-- **`r∂^{2k}δ = −2k ω∂^{2k−1}δ`** [Bra24c, Definition 18], at `k + 1`. -/
theorem radialMulD_diracDeltaPow_two_mul_add_two (k : ℕ) :
    radialMulD (diracDeltaPow m (2 * k + 2)) =
      -(2 * (k : ℂ) + 2) • omegaD (diracDeltaPow m (2 * k + 1)) := by
  rw [radialMulD, vecMulD_diracDeltaPow_even, omegaD, ← vee_smul, neg_smul]

/-- **`r∂^{2k+1}δ = −(m + 2k) ω∂^{2k}δ`** [Bra24c, Definition 16]. -/
theorem radialMulD_diracDeltaPow_two_mul_add_one (k : ℕ) :
    radialMulD (diracDeltaPow m (2 * k + 1)) = -((m : ℂ) + 2 * k) • omegaD (diracDeltaPow m (2 * k)) := by
  rw [radialMulD, vecMulD_diracDeltaPow_odd, omegaD, ← vee_smul, neg_smul]

/-- **`∂_r∂^{2k}δ = −ω∂^{2k+1}δ`** [Bra24c, Definition 20]. -/
theorem neg_omegaD_diracDeltaPow_mem_radialDerivD (k : ℕ) :
    -omegaD (diracDeltaPow m (2 * k + 1)) ∈ radialDerivD (diracDeltaPow m (2 * k)) :=
  ⟨-diracDeltaPow m (2 * k + 1), by
    rw [mem_divX, map_neg, vecMulD_diracDeltaPow_odd, eulerD_diracDeltaPow]; push_cast; module,
    by rw [omegaD, vee_neg]⟩

theorem radialCoeff_ne_zero (hm : 0 < m) (k : ℕ) : radialCoeff m k ≠ 0 := by
  rw [radialCoeff]
  refine div_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => ?_) ?_
  · exact_mod_cast (by omega : m + 2 * i + 1 ≠ 0)
  · exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (by exact_mod_cast Nat.factorial_ne_zero k)

/-- **`−ω∂^{2k+1}δ = (−1)ᵏ 2ᵏk!/((m + 1)⋯(m + 2k − 1)) ∂_r^{2k+1}δ`** [Bra24c, Definition 20]. -/
theorem neg_omegaD_diracDeltaPow_eq (hm : 0 < m) (k : ℕ) :
    -omegaD (diracDeltaPow m (2 * k + 1)) = ((-1) ^ k / radialCoeff m k) • radialOddPowDelta m k := by
  rw [radialOddPowDelta, omegaRadialOddPowDelta_eq, omegaD, omegaD, vee_smul, smul_neg, smul_smul]
  have h := radialCoeff_ne_zero hm k
  rw [show (-1 : ℂ) ^ k / radialCoeff m k * ((-1) ^ k * radialCoeff m k) = 1 by
    field_simp; rw [← pow_mul, mul_comm, pow_mul]; norm_num, one_smul]

/-- **`(m + 1)(m + 3)⋯(m + 2k − 1)/(2ᵏk!) ω∂^{2k}δ = (−1)ᵏ ω∂_r^{2k}δ`** [Bra24c, Definition 19]. -/
theorem radialCoeff_smul_omegaD_diracDeltaPow (k : ℕ) :
    radialCoeff m k • omegaD (diracDeltaPow m (2 * k)) =
      ((-1 : ℂ) ^ k) • omegaD (radialSecondPowDelta m k) := by
  rw [radialSecondPowDelta_eq, omegaD, omegaD, vee_smul, smul_smul, ← mul_assoc,
    ← mul_pow]
  simp

/-! ## §19: the two sequences -/

/-- **`ω² = −1`**: `ω(ωT) = −T` [Bra24c, §20 (vi)]. -/
theorem sOmega_omegaD (T : CliffordDist m) : sOmega (omegaD T) = -T := by
  rw [sOmega, omegaD, wedge_vee]

/-- **`ω∂_r^{2k+1}δ = ω(∂_r^{2k+1}δ)`** [Bra24c, (20)]. -/
theorem sOmega_radialOddPowDelta (k : ℕ) :
    sOmega (radialOddPowDelta m k) = omegaRadialOddPowDelta m k := by
  rw [radialOddPowDelta, sOmega, map_neg, omegaD, wedge_vee, neg_neg]

/-- **`r∂_r^{2k+1}δ = −(m + 2k)∂_r^{2k}δ`** [Bra24c, Property 2]. -/
theorem sRadialMul_radialOddPowDelta (k : ℕ) :
    sRadialMul (radialOddPowDelta m k) = -((m : ℂ) + 2 * k) • radialSecondPowDelta m k := by
  rw [sRadialMul, radialOddPowDelta, map_neg, omegaD, wedge_vee, map_neg,
    vecMulD_omegaRadialOddPowDelta, neg_smul]

/-- **`r(ω∂_r^{2k+2})δ = −(m + 2k + 1)ω∂_r^{2k+1}δ`** [Bra24c, Property 2]. -/
theorem sRadialMul_omegaD_radialSecondPowDelta_succ (k : ℕ) :
    sRadialMul (omegaD (radialSecondPowDelta m (k + 1))) =
      -((m : ℂ) + 2 * k + 1) • omegaRadialOddPowDelta m k := by
  rw [sRadialMul, omegaD, wedge_vee, vecMulD_radialSecondPowDelta_succ]

/-- **`r(r⁻¹T) = T`** [Bra24c, Property 2]: every member of `[r⁻¹T]`. -/
theorem sRadialMul_of_mem_radialDivD {T : CliffordDist m} {S : CliffordSignum m}
    (h : S ∈ radialDivD T) : sRadialMul S = T := by
  obtain ⟨R, hR, rfl⟩ := h
  rw [sRadialMul, wedge_vee, hR]

/-- **`r(rT) = r²T`**. -/
theorem sRadialMul_radialMulD (T : CliffordDist m) : sRadialMul (radialMulD T) = normSqMulD T := by
  rw [sRadialMul, radialMulD, wedge_vee, map_neg, normSqMulD_eq_neg_vecMulD_vecMulD]

/-- **`∂_r∂_r^{2k+1}δ = ∂_r^{2k+2}δ`** [Bra24c, Property 2]. -/
theorem radialSecondPowDelta_succ_mem_sRadialDeriv (k : ℕ) :
    radialSecondPowDelta m (k + 1) ∈ sRadialDeriv (radialOddPowDelta m k) :=
  ⟨-radialSecondPowDelta m (k + 1), by
    rw [mem_divX, map_neg, vecMulD_radialSecondPowDelta_succ, radialOddPowDelta, omegaD, ← vee_neg,
      wedge_vee, map_neg, eulerD_omegaRadialOddPowDelta], neg_neg _⟩

/-- **`∂_r(ω∂_r^{2k})δ = ω∂_r^{2k+1}δ`** [Bra24c, Property 2]. -/
theorem omegaRadialOddPowDelta_mem_sRadialDeriv (k : ℕ) :
    omegaRadialOddPowDelta m k ∈ sRadialDeriv (omegaD (radialSecondPowDelta m k)) :=
  ⟨-omegaRadialOddPowDelta m k, by
    rw [mem_divX, map_neg, vecMulD_omegaRadialOddPowDelta, omegaD, wedge_vee,
      eulerD_radialSecondPowDelta, neg_smul], neg_neg _⟩

/-- **`(ω∂_r)∂_r^{2k}δ = ω∂_r^{2k+1}δ`** [Bra24c, §20 (v)]. -/
theorem omegaRadialOddPowDelta_mem_radialDiracD (k : ℕ) :
    omegaRadialOddPowDelta m k ∈ radialDiracD (radialSecondPowDelta m k) := by
  rw [radialDiracD, mem_divX, vecMulD_omegaRadialOddPowDelta, eulerD_radialSecondPowDelta,
    neg_smul, neg_neg]

/-- **`r²∂_r^{2k+2}δ = (m + 2k)(m + 2k + 1)∂_r^{2k}δ`** [Bra24c, §20 (i)]. -/
theorem normSqMulD_radialSecondPowDelta_succ (k : ℕ) :
    normSqMulD (radialSecondPowDelta m (k + 1)) =
      (((m : ℂ) + 2 * k) * ((m : ℂ) + 2 * k + 1)) • radialSecondPowDelta m k := by
  rw [normSqMulD_eq_neg_vecMulD_vecMulD, vecMulD_radialSecondPowDelta_succ, map_smul,
    vecMulD_omegaRadialOddPowDelta, smul_smul]; module

/-- **`r²ω∂_r^{2k+3}δ = (m + 2k + 1)(m + 2k + 2)ω∂_r^{2k+1}δ`** [Bra24c, §20 (i)]. -/
theorem normSqMulD_omegaRadialOddPowDelta_succ (k : ℕ) :
    normSqMulD (omegaRadialOddPowDelta m (k + 1)) =
      (((m : ℂ) + 2 * k + 1) * ((m : ℂ) + 2 * k + 2)) • omegaRadialOddPowDelta m k := by
  rw [normSqMulD_eq_neg_vecMulD_vecMulD, vecMulD_omegaRadialOddPowDelta, map_smul,
    vecMulD_radialSecondPowDelta_succ, smul_smul]; push_cast; module

/-- **`∂_r²(ω∂_r^{2k+1}δ) = ω∂_r^{2k+3}δ`** [Bra24c, §20 (iv)]. -/
theorem omegaRadialOddPowDelta_succ_mem_radialSecondD (k : ℕ) :
    omegaRadialOddPowDelta m (k + 1) ∈ radialSecondD (omegaRadialOddPowDelta m k) := by
  rw [radialSecondD, mem_divNormSq, normSqMulD_omegaRadialOddPowDelta_succ,
    eulerD_omegaRadialOddPowDelta, map_smul, eulerD_omegaRadialOddPowDelta]
  module

/-! ## §17: the signum-operators on `δ` -/

/-- **`D(ωδ) = ω∂δ`**. -/
theorem sDirac_omegaD_deltaD : sDirac (omegaD (deltaD m)) = omegaD (diracDeltaPow m 1) :=
  sDirac_vee _

/-- **`Z(ωδ) = ωΔδ`**. -/
theorem sLap_omegaD_deltaD : sLap (omegaD (deltaD m)) = omegaD (lapD (deltaD m)) := sLap_vee _

/-- **`Dδ = (1/m)∂δ`**. -/
theorem inv_smul_diracDeltaPow_one_mem_signumDiracD (hm : 0 < m) :
    ((1 : ℂ) / m) • diracDeltaPow m 1 ∈ signumDiracD (deltaD m) := by
  rw [signumDiracD, mem_divX, map_smul, vecMulD_diracDeltaPow_one, eulerD_deltaD, gammaD_deltaD,
    smul_smul]
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [show (1 : ℂ) / m * m = 1 by field_simp]; module

/-- **`∂(ωδ) = (1/m)ω∂δ = −(1/m)∂_rδ`**. -/
theorem smul_omegaD_mem_sDiracClass (hm : 0 < m) :
    ((1 : ℂ) / m) • omegaD (diracDeltaPow m 1) ∈ sDiracClass (omegaD (deltaD m)) := by
  show (1 / (m : ℂ)) • vee (diracDeltaPow m 1) ∈ signumPartnerSet signumDiracD (vee (deltaD m))
  rw [← vee_smul]
  exact vee_mem_signumPartnerSet (inv_smul_diracDeltaPow_one_mem_signumDiracD hm)

theorem smul_omegaD_diracDeltaPow_one_eq :
    ((1 : ℂ) / m) • omegaD (diracDeltaPow m 1) = -((1 : ℂ) / m) • radialDerivDelta m := by
  rw [radialDerivDelta, smul_neg, neg_smul, neg_neg]

/-- **`Zδ = (m + 1)/(2m) Δδ`**. -/
theorem smul_lapD_deltaD_mem_signumLapD (hm : 0 < m) :
    (((m : ℂ) + 1) / (2 * m)) • lapD (deltaD m) ∈ signumLapD (deltaD m) := by
  refine ⟨((1 : ℂ) / m) • diracDeltaPow m 1, inv_smul_diracDeltaPow_one_mem_signumDiracD hm, ?_⟩
  have : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h2 : vecMulD (diracDeltaPow m 2) = (2 : ℂ) • diracDeltaPow m 1 := by
    simpa using vecMulD_diracDeltaPow_even (m := m) 0
  have hE : eulerD (diracDeltaPow m 1) = -((m : ℂ) + 1) • diracDeltaPow m 1 := by
    simpa using eulerD_diracDeltaPow (m := m) 1
  have hG : gammaD (diracDeltaPow m 1) = ((m : ℂ) - 1) • diracDeltaPow m 1 := by
    simpa using gammaD_diracDeltaPow_odd (m := m) 0
  rw [signumDiracD, mem_divX, map_neg, map_smul, lapD_deltaD_eq_neg, map_neg vecMulD, h2, map_smul,
    map_smul, hE, hG]
  have e : ((m : ℂ) + 1) / (2 * m) * 2 = -(1 / m) * -((m : ℂ) + 1) + (1 / m) * ((m : ℂ) - 1) -
      ((m : ℂ) - 1) * (1 / m) := by field_simp; ring
  rw [smul_neg, neg_neg, smul_smul, e]; module

/-- **`Δ(ωδ) = (m + 1)/(2m) ωΔδ`**. -/
theorem smul_omegaD_lapD_mem_sLapClass (hm : 0 < m) :
    (((m : ℂ) + 1) / (2 * m)) • omegaD (lapD (deltaD m)) ∈ sLapClass (omegaD (deltaD m)) := by
  show (((m : ℂ) + 1) / (2 * m)) • vee (lapD (deltaD m)) ∈
    signumPartnerSet signumLapD (vee (deltaD m))
  rw [← vee_smul]
  exact vee_mem_signumPartnerSet (smul_lapD_deltaD_mem_signumLapD hm)

/-- **The operator `F = D + r⁻¹∂_ω = ω∂_r + (m − 1)r⁻¹ω = −x⁻¹(E + (m − 1))`** [Bra24c, §17], on
distributions, an equivalence class. -/
def fOperatorD (T : CliffordDist m) : Set (CliffordDist m) :=
  divX (-(eulerD T + ((m : ℂ) - 1) • T))

/-- **`F` on signumdistributions**, the same cartesian formula `−x⁻¹(E + (m − 1))`. -/
def sFOperator (S : CliffordSignum m) : Set (CliffordSignum m) :=
  sDivX (-(sEuler S + ((m : ℂ) - 1) • S))

/-- **`F` is signum-invariant**: `−ωFω = F`, its signum-partner is `F`. -/
theorem signumPartnerSet_fOperatorD (S : CliffordSignum m) :
    signumPartnerSet fOperatorD S = sFOperator S := by
  rw [signumPartnerSet, sFOperator, sDivX, signumPartnerSet, fOperatorD, map_neg, map_add,
    map_smul, sEuler, signumPartner_apply, wedge_vee]

/-- **`∂ + D − F = ω∂_r`**: for `A ∈ DT`, `B ∈ FT`, `∂T + A − B ∈ (ω∂_r)T`. -/
theorem diracD_add_sub_mem_radialDiracD {T A B : CliffordDist m} (hA : A ∈ signumDiracD T)
    (hB : B ∈ fOperatorD T) : diracD T + A - B ∈ radialDiracD T := by
  rw [signumDiracD, mem_divX] at hA
  rw [fOperatorD, mem_divX] at hB
  rw [radialDiracD, mem_divX, map_sub, map_add, hA, hB, vecMulD_diracD]; module

/-- **(i)**: for a radial `T`, `FT = DT`. -/
theorem fOperatorD_eq_signumDiracD_of_isRadialD {T : CliffordDist m} (h : IsRadialD T) :
    fOperatorD T = signumDiracD T := by
  rw [fOperatorD, signumDiracD, gammaD_eq_zero_of_isRadialD h]; congr 1; module

/-- **(ii)**: for a signum-radial `T`, `FT ∋ ∂T`. -/
theorem diracD_mem_fOperatorD_of_isSignumRadialD {T : CliffordDist m} (h : IsSignumRadialD T) :
    diracD T ∈ fOperatorD T := by
  rw [fOperatorD, mem_divX, vecMulD_diracD, h]; module

/-- **`−F² = ∂_r² + 2(m − 1)r⁻¹∂_r + (m − 1)(m − 2)r⁻²`**: for `B ∈ FT`, `C ∈ FB`,
`−C ∈ [r⁻²(E(E − 1) + 2(m − 1)E + (m − 1)(m − 2))T]`. -/
theorem neg_mem_divNormSq_of_mem_fOperatorD {T B C : CliffordDist m} (hB : B ∈ fOperatorD T)
    (hC : C ∈ fOperatorD B) :
    -C ∈ divNormSq (eulerD (eulerD T) - eulerD T + (2 * ((m : ℂ) - 1)) • eulerD T +
      (((m : ℂ) - 1) * ((m : ℂ) - 2)) • T) := by
  rw [fOperatorD, mem_divX] at hB hC
  rw [mem_divNormSq, map_neg, normSqMulD_eq_neg_vecMulD_vecMulD, neg_neg, hC, map_neg, map_add,
    map_smul, vecMulD_eulerD, hB]
  simp only [map_neg, map_add, map_smul]
  module

/-- **`Fδ = (1/m)∂δ`**. -/
theorem inv_smul_diracDeltaPow_one_mem_fOperatorD (hm : 0 < m) :
    ((1 : ℂ) / m) • diracDeltaPow m 1 ∈ fOperatorD (deltaD m) := by
  rw [fOperatorD_eq_signumDiracD_of_isRadialD (T := deltaD m) (isRadialD_lapD_iterate_deltaD 0)]
  exact inv_smul_diracDeltaPow_one_mem_signumDiracD hm

/-- **`F(ωδ) = (1/m)ω∂δ`**. -/
theorem smul_omegaD_mem_sFOperator (hm : 0 < m) :
    ((1 : ℂ) / m) • omegaD (diracDeltaPow m 1) ∈ sFOperator (omegaD (deltaD m)) := by
  rw [← signumPartnerSet_fOperatorD]
  show (1 / (m : ℂ)) • vee (diracDeltaPow m 1) ∈ signumPartnerSet fOperatorD (vee (deltaD m))
  rw [← vee_smul]
  exact vee_mem_signumPartnerSet (inv_smul_diracDeltaPow_one_mem_fOperatorD hm)

/-- **`−F²δ = (1/m)Δδ`**: `F(Fδ) ∋ −(1/m)Δδ`. -/
theorem neg_smul_lapD_mem_fOperatorD :
    -(((1 : ℂ) / m) • lapD (deltaD m)) ∈ fOperatorD (((1 : ℂ) / m) • diracDeltaPow m 1) := by
  have h2 : vecMulD (diracDeltaPow m 2) = (2 : ℂ) • diracDeltaPow m 1 := by
    simpa using vecMulD_diracDeltaPow_even (m := m) 0
  have hE : eulerD (diracDeltaPow m 1) = -((m : ℂ) + 1) • diracDeltaPow m 1 := by
    simpa using eulerD_diracDeltaPow (m := m) 1
  rw [fOperatorD, mem_divX, lapD_deltaD_eq_neg, smul_neg, neg_neg, map_smul, h2, map_smul, hE]
  module

/-- **`−F²(ωδ) = (1/m)ωΔδ`**. -/
theorem neg_smul_omegaD_lapD_mem_sFOperator :
    -(((1 : ℂ) / m) • omegaD (lapD (deltaD m))) ∈
      sFOperator (((1 : ℂ) / m) • omegaD (diracDeltaPow m 1)) := by
  rw [← signumPartnerSet_fOperatorD]
  show -((1 / (m : ℂ)) • vee (lapD (deltaD m))) ∈
    signumPartnerSet fOperatorD ((1 / (m : ℂ)) • vee (diracDeltaPow m 1))
  rw [← vee_smul, ← vee_smul, ← vee_neg]
  exact vee_mem_signumPartnerSet (neg_smul_lapD_mem_fOperatorD (m := m))

/-- **`r⁻²Z*δ = −(m − 1)/(2m) Δδ`**. -/
theorem smul_lapD_deltaD_mem_zStarOverR2D (hm : 0 < m) :
    (-((m : ℂ) - 1) / (2 * m)) • lapD (deltaD m) ∈ zStarOverR2D (deltaD m) := by
  have h := (smul_lapD_deltaD_mem_divNormSq hm ⟨0, hm⟩ ⟨0, hm⟩).1
  rw [mem_divNormSq] at h
  rw [zStarOverR2D, mem_divNormSq, zStarD_apply, gammaD_deltaD, map_zero, neg_zero, smul_zero,
    add_zero, zero_sub, map_smul, show (-((m : ℂ) - 1) / (2 * m)) = (-((m : ℂ) - 1)) * (1 / (2 * m))
      by ring, mul_smul, ← map_smul, h, neg_smul]

/-- **`r⁻²Δ*δ = 0`**. -/
theorem zero_mem_lapBeltramiOverR2D_deltaD :
    (0 : CliffordDist m) ∈ lapBeltramiOverR2D (deltaD m) := by
  rw [lapBeltramiOverR2D, mem_divNormSq, map_zero, lapBeltramiD_deltaD]

/-! ## §14: `Z = ∂_r² + (m − 1)r⁻¹∂_r + r⁻²Z*` on the classes -/

/-- **`xΓ = (m − 1 − Γ)x`**: `x(ΓS) = (m − 1)xS − Γ(xS)`. -/
theorem vecMulD_gammaD (S : CliffordDist m) :
    vecMulD (gammaD S) = ((m : ℂ) - 1) • vecMulD S - gammaD (vecMulD S) := by
  have h1 : gammaD S = diracD (vecMulD S) + eulerD S + (m : ℂ) • S := by
    rw [diracD_vecMulD]; abel
  rw [h1, map_add, map_add, map_smul, vecMulD_diracD, vecMulD_eulerD]
  module

/-- **`r²Z = E(E − 1) + (m − 1)E + Z*`** on the class `ZT`: every `R ∈ ZT` has
`r²R = E(E − 1)T + (m − 1)ET + Z*T`. -/
theorem normSqMulD_of_mem_signumLapD {T R : CliffordDist m} (hR : R ∈ signumLapD T) :
    normSqMulD R = eulerD (eulerD T) - eulerD T + ((m : ℂ) - 1) • eulerD T + zStarD T := by
  obtain ⟨S, hS, hR'⟩ := hR
  change vecMulD S = _ at hS
  change vecMulD (-R) = _ at hR'
  have hx : normSqMulD R = vecMulD (vecMulD (-R)) := by
    rw [map_neg, map_neg, vecMulD_vecMulD, neg_neg]
  rw [hx, hR', map_sub, map_add, map_neg, map_smul, vecMulD_eulerD, vecMulD_gammaD, hS]
  simp only [map_add, map_sub, map_neg, map_smul, zStarD_apply, eulerD_gammaD]
  module

/-- **[Bra24c, §14], `Z = ∂_r² + (m − 1)r⁻¹∂_r + r⁻²Z*` on the classes**: for `R ∈ ZT`,
`A ∈ ∂_r²T`, `B ∈ r⁻¹∂_rT`, the remainder `R − A − (m − 1)B` lies in `r⁻²Z*T`. -/
theorem sub_mem_zStarOverR2D_of_mem_signumLapD {T R A B : CliffordDist m}
    (hR : R ∈ signumLapD T) (hA : A ∈ radialSecondD T) (hB : B ∈ radialFirstOverRD T) :
    R - A - ((m : ℂ) - 1) • B ∈ zStarOverR2D T := by
  change normSqMulD A = _ at hA
  change normSqMulD B = _ at hB
  change normSqMulD _ = _
  rw [map_sub, map_sub, map_smul, normSqMulD_of_mem_signumLapD hR, hA, hB]
  abel

/-- **The entanglement of the three parts of `Z`**: `r²(A + (m − 1)B + C) = r²R` for `R ∈ ZT`,
`A ∈ ∂_r²T`, `B ∈ r⁻¹∂_rT`, `C ∈ r⁻²Z*T`. -/
theorem normSqMulD_zStar_entanglement {T R A B C : CliffordDist m} (hR : R ∈ signumLapD T)
    (hA : A ∈ radialSecondD T) (hB : B ∈ radialFirstOverRD T) (hC : C ∈ zStarOverR2D T) :
    normSqMulD (A + ((m : ℂ) - 1) • B + C) = normSqMulD R := by
  change normSqMulD A = _ at hA
  change normSqMulD B = _ at hB
  change normSqMulD C = _ at hC
  rw [map_add, map_add, map_smul, hA, hB, hC, normSqMulD_of_mem_signumLapD hR]

/-- **`(∂_r²)^∨ = ∂_r²`**: the signum-partner class of `∂_r²` is the class
`{A : r²A = E(E − 1)ˢU}` of the signum-partner operators. -/
theorem signumPartnerSet_radialSecondD (S : CliffordSignum m) :
    signumPartnerSet radialSecondD S = {A | sNormSqMul A = sEuler (sEuler S) - sEuler S} := by
  ext A
  constructor
  · rintro ⟨A', hA', rfl⟩
    change normSqMulD A' = _ at hA'
    simp only [Set.mem_ofPred_eq, sNormSqMul, sEuler, signumPartner_apply, wedge_vee, hA',
      map_sub]
  · intro hA
    refine ⟨wedge A, ?_, vee_wedge A⟩
    change normSqMulD (wedge A) = _
    have := congrArg wedge hA
    simpa [sNormSqMul, sEuler, signumPartner_apply, map_sub] using this

/-- **`(r⁻¹∂_r)^∨ = r⁻¹∂_r`**. -/
theorem signumPartnerSet_radialFirstOverRD (S : CliffordSignum m) :
    signumPartnerSet radialFirstOverRD S = {A | sNormSqMul A = sEuler S} := by
  ext A
  constructor
  · rintro ⟨A', hA', rfl⟩
    change normSqMulD A' = _ at hA'
    simp only [Set.mem_ofPred_eq, sNormSqMul, sEuler, signumPartner_apply, wedge_vee, hA']
  · intro hA
    refine ⟨wedge A, ?_, vee_wedge A⟩
    change normSqMulD (wedge A) = _
    have := congrArg wedge hA
    simpa [sNormSqMul, sEuler, signumPartner_apply] using this

/-- **`(r⁻²Δ*)^∨ = r⁻²Z*`**: the signum-partner class of `r⁻²Δ*` is `{A : r²A = Z*ˢU}`. -/
theorem signumPartnerSet_lapBeltramiOverR2D (S : CliffordSignum m) :
    signumPartnerSet lapBeltramiOverR2D S = {A | sNormSqMul A = sZStar S} := by
  ext A
  constructor
  · rintro ⟨A', hA', rfl⟩
    change normSqMulD A' = _ at hA'
    simp only [Set.mem_ofPred_eq, sNormSqMul, sZStar, signumPartner_apply, wedge_vee, hA']
  · intro hA
    refine ⟨wedge A, ?_, vee_wedge A⟩
    change normSqMulD (wedge A) = _
    have := congrArg wedge hA
    simpa [sNormSqMul, sZStar, signumPartner_apply] using this

/-- **[Bra24c, §14], `Z = ∂_r² + (m − 1)r⁻¹∂_r + r⁻²Z*` on signumdistributions**: for
`A ∈ ∂_r²ˢU`, `B ∈ r⁻¹∂_rˢU` (the signum-partner classes), `ZˢU − A − (m − 1)B ∈ r⁻²Z*ˢU`. -/
theorem sLap_sub_mem_signumPartnerSet_lapBeltramiOverR2D {S A B : CliffordSignum m}
    (hA : A ∈ signumPartnerSet radialSecondD S) (hB : B ∈ signumPartnerSet radialFirstOverRD S) :
    sLap S - A - ((m : ℂ) - 1) • B ∈ signumPartnerSet lapBeltramiOverR2D S := by
  obtain ⟨A', hA', rfl⟩ := hA
  obtain ⟨B', hB', rfl⟩ := hB
  refine ⟨lapD (wedge S) - A' - ((m : ℂ) - 1) • B', ?_, ?_⟩
  · change normSqMulD A' = _ at hA'
    change normSqMulD B' = _ at hB'
    change normSqMulD _ = _
    rw [map_sub, map_sub, map_smul, normSqMulD_lapD, hA', hB']
    abel
  · rw [sLap, signumPartner_apply, map_sub, map_sub, map_smul]

end CliffordAnalysis
