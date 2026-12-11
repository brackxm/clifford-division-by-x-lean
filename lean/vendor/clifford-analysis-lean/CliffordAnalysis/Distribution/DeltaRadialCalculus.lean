/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.DeltaMultiplication

/-!
# The radial and angular operators on the delta distribution

[Bra24c, §§9–10]. The actions of `ω∂_r = [−x⁻¹E]`, `r⁻¹∂_ω = [−x⁻¹Γ]`, `∂_r² = [r⁻²E(E − 1)]` and
`r⁻¹∂_r = [r⁻²E]` (`Distribution/SignumCalculus.lean`) on `δ` and on its Dirac derivatives `∂ⁿδ`:
each class has a member that is a multiple of `∂ⁿ⁺¹δ` or `∂ⁿ⁺²δ`, the unique member homogeneous of the
right degree in the class as the source parametrizes it (`S + δc`, `S + δc + Σⱼ∂ⱼδcⱼ`).

* `isRadialD_diracDeltaPow_two_mul`, `isHomogeneousD_diracDeltaPow` — `∂^{2l}δ` is radial, `∂ⁿδ` is
  homogeneous of degree `−m − n`; `subsingleton_deltaCoset_diracDeltaPow`,
  `subsingleton_deltaCoset2_diracDeltaPow` — the uniqueness;
* `radialStep`, `radialDiracChain s n` — the chain `(ω∂_r)ⁿ∂ˢδ`, `radialDiracChain_succ_mem`;
  `radialCoeff k = (m + 1)(m + 3)⋯(m + 2k − 1)/(2ᵏk!)`, `radialDiracChain_zero_two_mul`
  (`(ω∂_r)^{2k}δ = radialCoeff k ∂^{2k}δ`), `radialSecondPowDelta k` (`∂_r^{2k}δ`),
  `omegaRadialOddPowDelta k` (`ω∂_r^{2k+1}δ`), `radialSecondPowDelta_succ_mem`;
* `radialFirstPowDelta k = ∂^{2k}δ/(2ᵏk!)` and `radialFirstPowDelta_succ_mem` — `(r⁻¹∂_r)ᵏδ`;
* the products `r^{2l}∂_r^{2k}δ`, `ωr^{2l+1}∂_r^{2k}δ`, `ωr^{2l}∂_r^{2k+1}δ`, `r^{2l+1}∂_r^{2k+1}δ`
  (`normSqMulD_iterate_radialSecondPowDelta`, …);
* `zero_mem_angularDiracD_diracDeltaPow_two_mul`, `mem_angularDiracD_diracDeltaPow_two_mul_add_one` —
  `(r⁻¹∂_ω)∂^{2l}δ = 0`, `(r⁻¹∂_ω)∂^{2l+1}δ = −(m − 1)/(2l + 2) ∂^{2l+2}δ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-! ## Radiality, homogeneity and uniqueness -/

/-- `L_{jk}Δ = ΔL_{jk}`. -/
theorem angMomD_lapD (j k : Fin m) (T : CliffordDist m) :
    angMomD j k (lapD T) = lapD (angMomD j k T) := by
  have h : ∀ (a i : Fin m) (S : CliffordDist m), coordMulD a (coordDerivD i (coordDerivD i S)) =
      coordDerivD i (coordDerivD i (coordMulD a S)) - (2 : ℂ) • (if a = i then coordDerivD i S
        else 0) := fun a i S => by
    rw [coordMulD_coordDerivD, coordMulD_coordDerivD, map_sub]
    split_ifs with h
    · subst h; rw [two_smul]; abel
    · simp
  have e : ∀ i, coordMulD j (coordDerivD k (coordDerivD i (coordDerivD i T))) -
      coordMulD k (coordDerivD j (coordDerivD i (coordDerivD i T))) =
      (coordDerivD i (coordDerivD i (coordMulD j (coordDerivD k T))) -
        coordDerivD i (coordDerivD i (coordMulD k (coordDerivD j T)))) -
      (2 : ℂ) • ((if j = i then coordDerivD i (coordDerivD k T) else 0) -
        if k = i then coordDerivD i (coordDerivD j T) else 0) := fun i => by
    rw [coordDerivD_comm k i, coordDerivD_comm k i, h, coordDerivD_comm j i, coordDerivD_comm j i,
      h, smul_sub]
    abel
  simp only [angMomD, LinearMap.sub_apply, LinearMap.comp_apply, lapD_apply, map_sum, map_sub]
  rw [Finset.sum_congr rfl fun i _ => e i]
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    ← Finset.smul_sum, coordDerivD_comm j k, sub_self, smul_zero, sub_zero]

/-- **`Δˡδ` is radial.** -/
theorem isRadialD_lapD_iterate_deltaD (l : ℕ) : IsRadialD (lapD^[l] (deltaD m)) := by
  intro j k
  induction l with
  | zero =>
    simp only [Function.iterate_zero_apply, angMomD, LinearMap.sub_apply, LinearMap.comp_apply,
      coordMulD_coordDerivD_deltaD]
    split_ifs <;> simp_all
  | succ l ih => rw [Function.iterate_succ_apply', angMomD_lapD, ih, map_zero]

/-- **`∂^{2l}δ` is radial.** -/
theorem isRadialD_diracDeltaPow_two_mul (l : ℕ) : IsRadialD (diracDeltaPow m (2 * l)) := by
  intro j k
  rw [diracDeltaPow_two_mul, map_smul, isRadialD_lapD_iterate_deltaD l j k, smul_zero]

/-- **`∂ⁿδ` is homogeneous of degree `−m − n`.** -/
theorem isHomogeneousD_diracDeltaPow (n : ℕ) :
    IsHomogeneousD (-(m : ℂ) - n) (diracDeltaPow m n) := by
  rw [IsHomogeneousD, eulerD_diracDeltaPow]; congr 1; ring

theorem IsHomogeneousD.smul {k : ℂ} {T : CliffordDist m} (h : IsHomogeneousD k T) (c : ℂ) :
    IsHomogeneousD k (c • T) := by
  rw [IsHomogeneousD, map_smul, h, smul_comm]

/-- **`x⁻¹∂ⁿδ` is uniquely determined**: the class `S + δc` has at most one member homogeneous of
degree `−m − n − 1`. -/
theorem subsingleton_deltaCoset_diracDeltaPow (n : ℕ) (S : CliffordDist m) :
    {R ∈ deltaCoset S | IsHomogeneousD (-(m : ℂ) - n - 1) R}.Subsingleton :=
  subsingleton_deltaCoset_isHomogeneousD (k := -(m : ℂ) - n) (fun h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) S

/-- **`r⁻²∂ⁿδ` is uniquely determined among radial members**: the class `S + δc + Σⱼ∂ⱼδcⱼ` has at
most one radial member homogeneous of degree `−m − n − 2` (`m ≥ 2`). -/
theorem subsingleton_deltaCoset2_diracDeltaPow (hm : 2 ≤ m) (n : ℕ) (S : CliffordDist m) :
    {R ∈ deltaCoset2 S | IsRadialD R ∧ IsHomogeneousD (-(m : ℂ) - n - 2) R}.Subsingleton :=
  subsingleton_deltaCoset2_isRadialD hm (k := -(m : ℂ) - n) (fun h => by
    have := congrArg Complex.re h; simp at this; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) S

/-! ## `ω∂_r`, `r⁻¹∂_ω`, `∂_r²`, `r⁻¹∂_r` on `δ` -/

/-- **`(ω∂_r)δ = ∂δ`** [Bra24c, Proposition 8]: `x∂δ = mδ = −Eδ`. -/
theorem diracDeltaPow_one_mem_radialDiracD : diracDeltaPow m 1 ∈ radialDiracD (deltaD m) := by
  rw [radialDiracD, mem_divX, vecMulD_diracDeltaPow_one, eulerD_deltaD, neg_smul, neg_neg]

/-- **`(r⁻¹∂_ω)δ = 0`** [Bra24c, Proposition 8]: `Γδ = 0`. -/
theorem zero_mem_angularDiracD_deltaD : (0 : CliffordDist m) ∈ angularDiracD (deltaD m) := by
  rw [angularDiracD, mem_divX, map_zero, gammaD_deltaD, neg_zero]

/-- **`Δ*δ = 0`**. -/
theorem lapBeltramiD_deltaD : lapBeltramiD (deltaD m) = 0 := by
  rw [lapBeltramiD_apply, gammaD_deltaD]; simp

/-- `r²∂ⁿδ = −cₙcₙ₋₁∂ⁿ⁻²δ`. -/
theorem normSqMulD_diracDeltaPow_eq (n : ℕ) :
    normSqMulD (diracDeltaPow m n) =
      -(deltaMulCoeff m n * deltaMulCoeff m (n - 1)) • diracDeltaPow m (n - 2) := by
  rw [normSqMulD_eq_neg_vecMulD_vecMulD, show vecMulD (vecMulD (diracDeltaPow m n)) =
    vecMulD^[2] (diracDeltaPow m n) from rfl, vecMulD_iterate_diracDeltaPow, Finset.prod_range_succ,
    Finset.prod_range_one, neg_smul]
  simp

/-- `Δδ = −∂²δ`. -/
theorem lapD_deltaD_eq_neg : lapD (deltaD m) = -diracDeltaPow m 2 := by
  rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, diracDeltaPow_succ, diracDeltaPow_succ, diracD_diracD,
    diracDeltaPow_zero, neg_neg]

/-- **`(∂_r²)δ = ½(m + 1)Δδ`** [Bra24c, Proposition 9]: `r²Δδ = 2mδ`, `E(E − 1)δ = m(m + 1)δ`. -/
theorem half_lapD_deltaD_mem_radialSecondD :
    (((m : ℂ) + 1) / 2) • lapD (deltaD m) ∈ radialSecondD (deltaD m) := by
  rw [radialSecondD, mem_divNormSq, map_smul, eulerD_deltaD, map_smul, eulerD_deltaD, smul_smul,
    lapD_deltaD_eq_neg, map_neg, normSqMulD_diracDeltaPow_eq]
  have h2 : deltaMulCoeff m 2 = 2 := by simp [deltaMulCoeff]
  have h1 : deltaMulCoeff m 1 = m := by simp [deltaMulCoeff]
  simp only [show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, h1, h2, diracDeltaPow_zero]
  module

/-- **`(r⁻¹∂_r)δ = −½Δδ`** [Bra24c, Proposition 9]: `r²Δδ = 2mδ = −2Eδ`. -/
theorem neg_half_lapD_deltaD_mem_radialFirstOverRD :
    (-(1 / 2 : ℂ)) • lapD (deltaD m) ∈ radialFirstOverRD (deltaD m) := by
  rw [radialFirstOverRD, mem_divNormSq, map_smul, eulerD_deltaD, lapD_deltaD_eq_neg, map_neg,
    normSqMulD_diracDeltaPow_eq]
  have h2 : deltaMulCoeff m 2 = 2 := by simp [deltaMulCoeff]
  have h1 : deltaMulCoeff m 1 = m := by simp [deltaMulCoeff]
  simp only [show 2 - 1 = 1 from rfl, show 2 - 2 = 0 from rfl, h1, h2, diracDeltaPow_zero]
  module

theorem isHomogeneousD_lapD_deltaD : IsHomogeneousD (-(m : ℂ) - 2) (lapD (deltaD m)) := by
  have h := (isHomogeneousD_diracDeltaPow (m := m) 2).smul (-1)
  rw [show diracDeltaPow m 2 = -lapD (deltaD m) by
    rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, diracDeltaPow_succ, diracDeltaPow_succ, diracD_diracD,
      diracDeltaPow_zero]] at h
  simpa using h

theorem isRadialD_lapD_deltaD : IsRadialD (lapD (deltaD m)) := isRadialD_lapD_iterate_deltaD 1

theorem IsRadialD.smul {T : CliffordDist m} (h : IsRadialD T) (c : ℂ) : IsRadialD (c • T) :=
  fun j k => by rw [map_smul, h j k, smul_zero]

/-! ## The chain `(ω∂_r)ⁿ∂ˢδ` -/

variable (m) in
/-- **The constant of `(ω∂_r)∂ʲδ`**: `1` for even `j`, `(m + j)/(j + 1)` for odd `j`. -/
def radialStep (j : ℕ) : ℂ := if Even j then 1 else ((m : ℂ) + j) / (j + 1)

theorem radialStep_two_mul (l : ℕ) : radialStep m (2 * l) = 1 := by simp [radialStep]

theorem radialStep_two_mul_add_one (l : ℕ) :
    radialStep m (2 * l + 1) = ((m : ℂ) + 2 * l + 1) / (2 * l + 2) := by
  simp only [radialStep, Nat.not_even_iff_odd.2 (odd_two_mul_add_one l), ↓reduceIte]
  push_cast; ring_nf

/-- **`(ω∂_r)∂ʲδ ∋ radialStep j · ∂ʲ⁺¹δ`**. -/
theorem radialStep_smul_mem_radialDiracD (j : ℕ) :
    radialStep m j • diracDeltaPow m (j + 1) ∈ radialDiracD (diracDeltaPow m j) := by
  rw [radialDiracD, mem_divX, map_smul, vecMulD_diracDeltaPow_succ, eulerD_diracDeltaPow,
    smul_smul, neg_smul, neg_neg, radialStep]
  rcases Nat.even_or_odd j with h | h
  · simp [h]
  · simp only [Nat.not_even_iff_odd.2 h, ↓reduceIte]
    congr 1
    have : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    field_simp

/-- **`(ω∂_r)∂^{2l}δ = ∂^{2l+1}δ`** [Bra24c, Corollary 3]. -/
theorem diracDeltaPow_succ_mem_radialDiracD_even (l : ℕ) :
    diracDeltaPow m (2 * l + 1) ∈ radialDiracD (diracDeltaPow m (2 * l)) := by
  simpa [radialStep_two_mul] using radialStep_smul_mem_radialDiracD (m := m) (2 * l)

/-- **`(ω∂_r)∂^{2l+1}δ = (m + 2l + 1)/(2(l + 1)) ∂^{2l+2}δ`** [Bra24c, Corollary 3]. -/
theorem smul_diracDeltaPow_mem_radialDiracD_odd (l : ℕ) :
    (((m : ℂ) + 2 * l + 1) / (2 * (l + 1))) • diracDeltaPow m (2 * l + 2) ∈
      radialDiracD (diracDeltaPow m (2 * l + 1)) := by
  have h := radialStep_smul_mem_radialDiracD (m := m) (2 * l + 1)
  rwa [radialStep_two_mul_add_one, show 2 * (l : ℂ) + 2 = 2 * (l + 1) by ring] at h

variable (m) in
/-- **`(ω∂_r)ⁿ∂ˢδ`**, the `n`-th member of the chain from `∂ˢδ`. -/
def radialDiracChain (s n : ℕ) : CliffordDist m :=
  (∏ i ∈ Finset.range n, radialStep m (s + i)) • diracDeltaPow m (s + n)

theorem radialDiracChain_zero (s : ℕ) : radialDiracChain m s 0 = diracDeltaPow m s := by
  simp [radialDiracChain]

/-- **`(ω∂_r)ⁿ⁺¹∂ˢδ ∋ (ω∂_r)((ω∂_r)ⁿ∂ˢδ)`**. -/
theorem radialDiracChain_succ_mem (s n : ℕ) :
    radialDiracChain m s (n + 1) ∈ radialDiracD (radialDiracChain m s n) := by
  have h := radialStep_smul_mem_radialDiracD (m := m) (s + n)
  rw [radialDiracD, mem_divX] at h ⊢
  rw [radialDiracChain, radialDiracChain, Finset.prod_range_succ, mul_smul, ← add_assoc, map_smul, h,
    map_smul, smul_neg]

variable (m) in
/-- **`(m + 1)(m + 3)⋯(m + 2k − 1)/(2ᵏk!)`**. -/
def radialCoeff (k : ℕ) : ℂ := (∏ i ∈ Finset.range k, ((m : ℂ) + 2 * i + 1)) / (2 ^ k * k.factorial)

theorem radialCoeff_succ (k : ℕ) :
    radialCoeff m (k + 1) = radialCoeff m k * (((m : ℂ) + 2 * k + 1) / (2 * k + 2)) := by
  rw [radialCoeff, radialCoeff, Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
  have : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  push_cast; field_simp

theorem prod_radialStep_two_mul (k : ℕ) :
    ∏ i ∈ Finset.range (2 * k), radialStep m i = radialCoeff m k := by
  induction k with
  | zero => simp [radialCoeff]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, radialStep_two_mul, radialStep_two_mul_add_one, radialCoeff_succ, mul_one]

/-- **`(ω∂_r)^{2k}δ = (m + 1)(m + 3)⋯(m + 2k − 1)/(2ᵏk!) ∂^{2k}δ`** [Bra24c, Corollary 3]. -/
theorem radialDiracChain_zero_two_mul (k : ℕ) :
    radialDiracChain m 0 (2 * k) = radialCoeff m k • diracDeltaPow m (2 * k) := by
  simp only [radialDiracChain, zero_add, prod_radialStep_two_mul]

/-- **`(ω∂_r)^{2k+1}δ = (m + 1)(m + 3)⋯(m + 2k − 1)/(2ᵏk!) ∂^{2k+1}δ`** [Bra24c, Corollary 3]. -/
theorem radialDiracChain_zero_two_mul_add_one (k : ℕ) :
    radialDiracChain m 0 (2 * k + 1) = radialCoeff m k • diracDeltaPow m (2 * k + 1) := by
  simp only [radialDiracChain, zero_add, Finset.prod_range_succ, prod_radialStep_two_mul,
    radialStep_two_mul, mul_one]

variable (m) in
/-- **`∂_r^{2k}δ = (−1)ᵏ(ω∂_r)^{2k}δ`**, `∂_r² = −(ω∂_r)²`. -/
def radialSecondPowDelta (k : ℕ) : CliffordDist m := ((-1 : ℂ) ^ k) • radialDiracChain m 0 (2 * k)

variable (m) in
/-- **`ω∂_r^{2k+1}δ = (−1)ᵏ(ω∂_r)^{2k+1}δ`**. -/
def omegaRadialOddPowDelta (k : ℕ) : CliffordDist m :=
  ((-1 : ℂ) ^ k) • radialDiracChain m 0 (2 * k + 1)

theorem radialSecondPowDelta_eq (k : ℕ) :
    radialSecondPowDelta m k = ((-1) ^ k * radialCoeff m k) • diracDeltaPow m (2 * k) := by
  rw [radialSecondPowDelta, radialDiracChain_zero_two_mul, smul_smul]

theorem omegaRadialOddPowDelta_eq (k : ℕ) :
    omegaRadialOddPowDelta m k = ((-1) ^ k * radialCoeff m k) • diracDeltaPow m (2 * k + 1) := by
  rw [omegaRadialOddPowDelta, radialDiracChain_zero_two_mul_add_one, smul_smul]

/-- **`∂_r^{2k+2}δ ∈ ∂_r²(∂_r^{2k}δ) = [r⁻²E(E − 1)∂_r^{2k}δ]`**. -/
theorem radialSecondPowDelta_succ_mem (k : ℕ) :
    radialSecondPowDelta m (k + 1) ∈ radialSecondD (radialSecondPowDelta m k) := by
  rw [radialSecondD, mem_divNormSq, radialSecondPowDelta_eq, radialSecondPowDelta_eq, map_smul,
    map_smul, map_smul, eulerD_diracDeltaPow, map_smul, eulerD_diracDeltaPow,
    normSqMulD_diracDeltaPow_eq, show 2 * (k + 1) - 2 = 2 * k by omega,
    show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) = 2 * k + 2 by ring,
    deltaMulCoeff_two_mul_add_one, show 2 * k + 2 = 2 * (k + 1) by ring, deltaMulCoeff_two_mul,
    radialCoeff_succ]
  simp only [smul_smul, ← sub_smul]
  congr 1
  have : (2 * (k : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 2 ≠ 0)
  push_cast; field_simp; ring

/-! ## `(r⁻¹∂_r)ᵏδ` -/

variable (m) in
/-- **`(r⁻¹∂_r)ᵏδ = ∂^{2k}δ/(2ᵏk!)`** [Bra24c, Corollary 4]. -/
def radialFirstPowDelta (k : ℕ) : CliffordDist m :=
  ((1 : ℂ) / (2 ^ k * k.factorial)) • diracDeltaPow m (2 * k)

/-- **`(r⁻¹∂_r)ᵏ⁺¹δ ∈ r⁻¹∂_r((r⁻¹∂_r)ᵏδ) = [r⁻²E(r⁻¹∂_r)ᵏδ]`**. -/
theorem radialFirstPowDelta_succ_mem (k : ℕ) :
    radialFirstPowDelta m (k + 1) ∈ radialFirstOverRD (radialFirstPowDelta m k) := by
  rw [radialFirstOverRD, mem_divNormSq, radialFirstPowDelta, radialFirstPowDelta, map_smul,
    map_smul, eulerD_diracDeltaPow, normSqMulD_diracDeltaPow_eq,
    show 2 * (k + 1) - 2 = 2 * k by omega, show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
    show 2 * (k + 1) = 2 * k + 2 by ring, deltaMulCoeff_two_mul_add_one,
    show 2 * k + 2 = 2 * (k + 1) by ring, deltaMulCoeff_two_mul, smul_smul, smul_smul]
  congr 1
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  rw [Nat.factorial_succ, pow_succ]; push_cast; field_simp

/-- **`(r⁻¹∂_r)ᵏδ = (−1)ᵏΔᵏδ/(2ᵏk!)`**. -/
theorem radialFirstPowDelta_eq_lapD (k : ℕ) :
    radialFirstPowDelta m k = ((-1) ^ k / (2 ^ k * k.factorial : ℂ)) • lapD^[k] (deltaD m) := by
  rw [radialFirstPowDelta, diracDeltaPow_two_mul, smul_smul]; congr 1; ring

/-! ## Products by powers of `r`: [Bra24c, Proposition 10] -/

theorem linearMap_iterate_smul (f : CliffordDist m →ₗ[ℂ] CliffordDist m) (n : ℕ) (c : ℂ)
    (T : CliffordDist m) : f^[n] (c • T) = c • f^[n] T := by
  rw [← pow_apply_eq_iterate, map_smul, pow_apply_eq_iterate]

/-- `r^{2l} = (−1)ˡx^{2l}`. -/
theorem normSqMulD_iterate_eq (l : ℕ) (T : CliffordDist m) :
    normSqMulD^[l] T = ((-1 : ℂ) ^ l) • vecMulD^[2 * l] T := by
  induction l generalizing T with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply, ih, normSqMulD_eq_neg_vecMulD_vecMulD, iterate_map_neg,
      show 2 * (l + 1) = 2 * l + 2 by ring, Function.iterate_add_apply, pow_succ, mul_neg_one,
      neg_smul, smul_neg]
    rfl

/-- **`r^{2l}∂_r^{2k}δ`** [Bra24c, Proposition 10 (i)], `l ≤ k`. -/
theorem normSqMulD_iterate_radialSecondPowDelta {k l : ℕ} (h : l ≤ k) :
    normSqMulD^[l] (radialSecondPowDelta m k) =
      ((-1) ^ (k + l) * (∏ i ∈ Finset.range k, ((m : ℂ) + 2 * i + 1)) /
          (2 ^ (k - l) * ((k - l).factorial : ℂ)) *
        ∏ i ∈ Finset.range l, ((m : ℂ) + 2 * k - 2 - 2 * i)) •
        diracDeltaPow m (2 * k - 2 * l) := by
  rw [normSqMulD_iterate_eq, radialSecondPowDelta_eq, linearMap_iterate_smul,
    vecMulD_iterate_even_diracDeltaPow_even h, smul_smul, smul_smul,
    ClassicalAnalysis.prod_two_mul_sub_eq (R := ℂ) k l h, radialCoeff]
  congr 1
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have : ((k - l).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [show (2 : ℂ) ^ k = 2 ^ (k - l) * 2 ^ l by rw [← pow_add, Nat.sub_add_cancel h], pow_add]
  field_simp

/-- **`ωr^{2l+1}∂_r^{2k}δ = xr^{2l}∂_r^{2k}δ`** [Bra24c, Proposition 10 (ii)], `l < k`. -/
theorem sOmega_radialMulD_normSqMulD_iterate_radialSecondPowDelta {k l : ℕ} (h : l < k) :
    sOmega (radialMulD (normSqMulD^[l] (radialSecondPowDelta m k))) =
      ((-1) ^ (k + l) * (∏ i ∈ Finset.range k, ((m : ℂ) + 2 * i + 1)) /
          (2 ^ (k - l - 1) * ((k - l - 1).factorial : ℂ)) *
        ∏ i ∈ Finset.range l, ((m : ℂ) + 2 * k - 2 - 2 * i)) •
        diracDeltaPow m (2 * k - 2 * l - 1) := by
  rw [sOmega, radialMulD, wedge_vee, neg_neg, normSqMulD_iterate_eq, radialSecondPowDelta_eq,
    map_smul, linearMap_iterate_smul, map_smul,
    ← Function.iterate_succ_apply' (f := ⇑vecMulD), vecMulD_iterate_odd_diracDeltaPow_even h.le,
    smul_smul, smul_smul, ClassicalAnalysis.prod_two_mul_sub_eq (R := ℂ) k (l + 1) h, radialCoeff]
  congr 1
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have : ((k - (l + 1)).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [show k - l - 1 = k - (l + 1) by omega,
    show (2 : ℂ) ^ k = 2 ^ (k - (l + 1)) * 2 ^ (l + 1) by
      rw [← pow_add, Nat.sub_add_cancel h], pow_succ]
  field_simp
  ring

variable (m) in
/-- **The signumdistribution `∂_r^{2k+1}δ = −ω(ω∂_r^{2k+1}δ)`** [Bra24c, Definition 26]. -/
def radialOddPowDelta (k : ℕ) : CliffordSignum m := -omegaD (omegaRadialOddPowDelta m k)

theorem sNormSqMul_iterate_vee (l : ℕ) (T : CliffordDist m) :
    sNormSqMul^[l] (vee T) = vee (normSqMulD^[l] T) := by
  induction l with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', sNormSqMul,
      signumPartner_vee]

/-- **`ωr^{2l}∂_r^{2k+1}δ`** [Bra24c, Proposition 10 (iii)], `l ≤ k`. -/
theorem sOmega_sNormSqMul_iterate_radialOddPowDelta {k l : ℕ} (h : l ≤ k) :
    sOmega (sNormSqMul^[l] (radialOddPowDelta m k)) =
      ((-1) ^ (k + l) * (∏ i ∈ Finset.range k, ((m : ℂ) + 2 * i + 1)) /
          (2 ^ (k - l) * ((k - l).factorial : ℂ)) *
        ∏ i ∈ Finset.range l, ((m : ℂ) + 2 * k - 2 * i)) •
        diracDeltaPow m (2 * k - 2 * l + 1) := by
  rw [radialOddPowDelta, omegaD, ← map_neg, sNormSqMul_iterate_vee, sOmega, wedge_vee,
    iterate_map_neg, neg_neg, normSqMulD_iterate_eq, omegaRadialOddPowDelta_eq,
    linearMap_iterate_smul, vecMulD_iterate_even_diracDeltaPow_odd h, smul_smul, smul_smul,
    ClassicalAnalysis.prod_two_mul_sub_eq (R := ℂ) k l h, radialCoeff]
  congr 1
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have : ((k - l).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [show (2 : ℂ) ^ k = 2 ^ (k - l) * 2 ^ l by rw [← pow_add, Nat.sub_add_cancel h], pow_add]
  field_simp

/-- **`r^{2l+1}∂_r^{2k+1}δ = r^{2l}(r∂_r^{2k+1}δ)`** [Bra24c, Proposition 10 (iv)], `l ≤ k`. -/
theorem normSqMulD_iterate_sRadialMul_radialOddPowDelta {k l : ℕ} (h : l ≤ k) :
    normSqMulD^[l] (sRadialMul (radialOddPowDelta m k)) =
      ((-1) ^ (k + l + 1) * (∏ i ∈ Finset.range k, ((m : ℂ) + 2 * i + 1)) /
          (2 ^ (k - l) * ((k - l).factorial : ℂ)) *
        ∏ i ∈ Finset.range (l + 1), ((m : ℂ) + 2 * k - 2 * i)) •
        diracDeltaPow m (2 * k - 2 * l) := by
  rw [radialOddPowDelta, sRadialMul, map_neg, omegaD, wedge_vee, map_neg, iterate_map_neg,
    normSqMulD_iterate_eq, omegaRadialOddPowDelta_eq, map_smul, linearMap_iterate_smul,
    ← Function.iterate_succ_apply (f := ⇑vecMulD), vecMulD_iterate_odd_diracDeltaPow_odd h,
    smul_smul, smul_smul, ← neg_smul, ClassicalAnalysis.prod_two_mul_sub_eq (R := ℂ) k l h, radialCoeff]
  congr 1
  have : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have : ((k - l).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  rw [show (2 : ℂ) ^ k = 2 ^ (k - l) * 2 ^ l by rw [← pow_add, Nat.sub_add_cancel h], pow_add,
    pow_succ]
  field_simp
  ring

/-! ## The chains from `∂^{2l}δ` and `∂^{2l+1}δ`: [Bra24c, Proposition 11] -/

variable (m) in
/-- `(m + 2l + 1)(m + 2l + 3)⋯(m + 2l + 2k − 1)/(2ᵏ(l + 1)(l + 2)⋯(l + k))`. -/
def radialChainCoeff (l k : ℕ) : ℂ :=
  (∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 * i + 1)) /
    (2 ^ k * ∏ i ∈ Finset.range k, ((l : ℂ) + 1 + i))

theorem radialChainCoeff_succ (l k : ℕ) :
    radialChainCoeff m l (k + 1) =
      radialChainCoeff m l k * (((m : ℂ) + 2 * (l + k) + 1) / (2 * (l + k) + 2)) := by
  rw [radialChainCoeff, radialChainCoeff, Finset.prod_range_succ, Finset.prod_range_succ, pow_succ]
  have : ∏ i ∈ Finset.range k, ((l : ℂ) + 1 + i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (by omega : l + 1 + i ≠ 0)
  have : ((l : ℂ) + 1 + k) ≠ 0 := by exact_mod_cast (by omega : l + 1 + k ≠ 0)
  rw [show (2 * ((l : ℂ) + k) + 2) = 2 * ((l : ℂ) + 1 + k) by ring]
  field_simp; ring

theorem prod_radialStep_from_even (l k : ℕ) :
    ∏ i ∈ Finset.range (2 * k), radialStep m (2 * l + i) = radialChainCoeff m l k := by
  induction k with
  | zero => simp [radialChainCoeff]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, show 2 * l + 2 * k = 2 * (l + k) by ring, radialStep_two_mul,
      show 2 * l + (2 * k + 1) = 2 * (l + k) + 1 by ring, radialStep_two_mul_add_one,
      radialChainCoeff_succ, mul_one]
    push_cast; ring_nf

theorem prod_radialStep_from_odd (l k : ℕ) :
    ∏ i ∈ Finset.range (2 * k), radialStep m (2 * l + 1 + i) = radialChainCoeff m l k := by
  induction k with
  | zero => simp [radialChainCoeff]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, show 2 * l + 1 + 2 * k = 2 * (l + k) + 1 by ring, radialStep_two_mul_add_one,
      show 2 * l + 1 + (2 * k + 1) = 2 * (l + k + 1) by ring, radialStep_two_mul,
      radialChainCoeff_succ, mul_one]
    push_cast; ring_nf

/-- **`(ω∂_r)^{2k}∂^{2l}δ`** [Bra24c, Proposition 11 (i)]. -/
theorem radialDiracChain_even_even (l k : ℕ) :
    radialDiracChain m (2 * l) (2 * k) = radialChainCoeff m l k • diracDeltaPow m (2 * l + 2 * k) := by
  rw [radialDiracChain, prod_radialStep_from_even]

/-- **`(ω∂_r)^{2k}∂^{2l+1}δ`** [Bra24c, Proposition 11 (ii)]. -/
theorem radialDiracChain_odd_even (l k : ℕ) :
    radialDiracChain m (2 * l + 1) (2 * k) =
      radialChainCoeff m l k • diracDeltaPow m (2 * l + 2 * k + 1) := by
  rw [radialDiracChain, prod_radialStep_from_odd, show 2 * l + 1 + 2 * k = 2 * l + 2 * k + 1 by ring]

/-- **`(ω∂_r)^{2k+1}∂^{2l}δ`** [Bra24c, Proposition 11 (iii)]. -/
theorem radialDiracChain_even_odd (l k : ℕ) :
    radialDiracChain m (2 * l) (2 * k + 1) =
      radialChainCoeff m l k • diracDeltaPow m (2 * l + 2 * k + 1) := by
  rw [radialDiracChain, Finset.prod_range_succ, prod_radialStep_from_even,
    show 2 * l + 2 * k = 2 * (l + k) by ring, radialStep_two_mul, mul_one, ← add_assoc,
    show 2 * (l + k) = 2 * l + 2 * k by ring]

/-- **`(ω∂_r)^{2k+1}∂^{2l+1}δ`** [Bra24c, Proposition 11 (iv)]. -/
theorem radialDiracChain_odd_odd (l k : ℕ) :
    radialDiracChain m (2 * l + 1) (2 * k + 1) =
      radialChainCoeff m l (k + 1) • diracDeltaPow m (2 * l + 2 * k + 2) := by
  rw [radialDiracChain, Finset.prod_range_succ, prod_radialStep_from_odd,
    show 2 * l + 1 + 2 * k = 2 * (l + k) + 1 by ring, radialStep_two_mul_add_one,
    radialChainCoeff_succ, show 2 * l + 1 + (2 * k + 1) = 2 * l + 2 * k + 2 by ring]
  push_cast; ring_nf

/-! ## `r⁻¹∂_ω` on `∂ⁿδ`: [Bra24c, §10] -/

/-- **`(r⁻¹∂_ω)∂^{2l}δ = 0`**. -/
theorem zero_mem_angularDiracD_diracDeltaPow_two_mul (l : ℕ) :
    (0 : CliffordDist m) ∈ angularDiracD (diracDeltaPow m (2 * l)) := by
  rw [angularDiracD, mem_divX, map_zero, gammaD_diracDeltaPow_even, neg_zero]

/-- **`(r⁻¹∂_ω)∂^{2l+1}δ = −(m − 1)/(2l + 2) ∂^{2l+2}δ`**. -/
theorem mem_angularDiracD_diracDeltaPow_two_mul_add_one (l : ℕ) :
    (-((m : ℂ) - 1) / (2 * l + 2)) • diracDeltaPow m (2 * l + 2) ∈
      angularDiracD (diracDeltaPow m (2 * l + 1)) := by
  rw [angularDiracD, mem_divX, map_smul, vecMulD_diracDeltaPow_even, gammaD_diracDeltaPow_odd,
    smul_smul, ← neg_smul]
  congr 1
  have : (2 * (l : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * l + 2 ≠ 0)
  field_simp

/-- **`(r⁻¹∂_r)∂^{2l}δ = ∂^{2l+2}δ/(2l + 2)`**. -/
theorem mem_radialFirstOverRD_diracDeltaPow_two_mul (l : ℕ) :
    ((1 : ℂ) / (2 * l + 2)) • diracDeltaPow m (2 * l + 2) ∈
      radialFirstOverRD (diracDeltaPow m (2 * l)) := by
  rw [radialFirstOverRD, mem_divNormSq, map_smul, eulerD_diracDeltaPow,
    normSqMulD_diracDeltaPow_eq, show 2 * l + 2 - 2 = 2 * l by omega,
    show 2 * l + 2 - 1 = 2 * l + 1 by omega, show 2 * l + 2 = 2 * (l + 1) by ring,
    deltaMulCoeff_two_mul_add_one, deltaMulCoeff_two_mul, smul_smul]
  congr 1
  have : (2 * (l : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * l + 2 ≠ 0)
  push_cast; field_simp

/-! ## `∂ⁿδ` through the spherical means: [Bra24c, §11, (8), (10)] -/

theorem sphericalMeanCoeff_eq_cmlCoeff (hm : 0 < m) (l : ℕ) :
    sphericalMeanCoeff m l = cmlCoeff m l / ((2 * l).factorial * (m + 2 * l)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h := Real.Gamma_add_one (show (m : ℝ) / 2 + l ≠ 0 by positivity)
  have h2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < m / 2 by positivity)
  have h3 : ((2 * l).factorial : ℝ) ≠ 0 := by positivity
  rw [sphericalMeanCoeff, cmlCoeff, h]
  field_simp
  ring

theorem sphericalMeanCoeff_succ_eq_cmlCoeff (hm : 0 < m) (l : ℕ) :
    sphericalMeanCoeff m (l + 1) = cmlCoeff m l / (2 * l + 1).factorial := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < m / 2 by positivity)
  have h3 : ((2 * l + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [sphericalMeanCoeff, cmlCoeff, show 2 * (l + 1) = 2 * l + 1 + 1 by ring, Nat.factorial_succ,
    Nat.factorial_succ]
  push_cast
  rw [show (m : ℝ) / 2 + (l + 1) = m / 2 + l + 1 by ring]
  field_simp
  ring

/-- **`{∂_r^{2ℓ}Σ⁰[φ]}_{r=0} = (−1)ˡ(2ℓ)!(m + 2ℓ)/C(m, ℓ) {∂^{2ℓ}φ}_{x=0}`** [Bra24c, Lemma 8],
[Bra25, Lemma 10], with `∂^{2ℓ}φ = (−1)ˡΔˡφ`. -/
theorem iteratedDeriv_two_mul_sphericalMean_zero {φ : EuclideanPoint m → ℝ} (hm : 0 < m)
    (hφ : ContDiff ℝ ∞ φ) (l : ℕ) :
    iteratedDeriv (2 * l) (sphericalMean m φ) 0 =
      (-1) ^ l * ((2 * l).factorial * (m + 2 * l) / cmlCoeff m l) *
        ((-1) ^ l * (hessianTrace^[l] φ) 0) := by
  have hM := contDiff_sphereIntegralRadial (m := m) hφ
  have hd : ∀ k, iteratedDeriv k (sphericalMean m φ) 0 =
      ((sphereMeasure m).real Set.univ)⁻¹ * iteratedDeriv k (sphereIntegralRadial m φ) 0 := fun k =>
    iteratedDeriv_const_mul _ (hM.contDiffAt.of_le (mod_cast le_top))
  have ha := (sphereMeasure_real_univ_pos hm).ne'
  have hC := sphericalMeanCoeff_eq_cmlCoeff hm l
  have hc := cmlCoeff_ne_zero hm l
  have hp : ((-1 : ℝ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
  have hm' : ((m : ℝ) + 2 * l) ≠ 0 := by positivity
  have hf : ((2 * l).factorial : ℝ) ≠ 0 := by positivity
  rw [hd, iteratedDeriv_two_mul_sphereIntegralRadial_zero_eq_div hm hφ,
    show (2 : ℝ) ^ (2 * l) * l.factorial / (2 * l).factorial *
      (Real.Gamma (m / 2 + l) / Real.Gamma (m / 2)) = sphericalMeanCoeff m l from rfl, hC]
  rw [show ∀ A D : ℝ, (-1) ^ l * A * ((-1) ^ l * D) = A * D from fun A D => by
    linear_combination (A * D) * hp]
  field_simp

/-- **`{∂_r^{2ℓ+1}Σ¹[φ]}_{r=0} = (−1)ˡ(2ℓ + 1)!/C(m, ℓ) {∂^{2ℓ+1}φ}_{x=0}`** in coordinates
[Bra24c, Lemma 9], [Bra25, Lemma 11], with `(∂^{2ℓ+1}φ)ⱼ = (−1)ˡ∂ⱼΔˡφ`. -/
theorem iteratedDeriv_two_mul_add_one_sphericalMeanCoord_zero {φ : EuclideanPoint m → ℝ}
    (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (j : Fin m) (l : ℕ) :
    iteratedDeriv (2 * l + 1) (sphericalMeanCoord m j φ) 0 =
      (-1) ^ l * ((2 * l + 1).factorial / cmlCoeff m l) *
        ((-1) ^ l * coordDeriv j (hessianTrace^[l] φ) 0) := by
  have hh := contDiff_sphereIntegralRadialCoord hφ j
  have hd : ∀ k, iteratedDeriv k (sphericalMeanCoord m j φ) 0 =
      ((sphereMeasure m).real Set.univ)⁻¹ * iteratedDeriv k (sphereIntegralRadialCoord m j φ) 0 :=
    fun k => iteratedDeriv_const_mul _ (hh.contDiffAt.of_le (mod_cast le_top))
  have ha := (sphereMeasure_real_univ_pos hm).ne'
  have hC := sphericalMeanCoeff_succ_eq_cmlCoeff hm l
  have hc := cmlCoeff_ne_zero hm l
  have hp : ((-1 : ℝ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
  have hf : ((2 * l + 1).factorial : ℝ) ≠ 0 := by positivity
  have hC' : (2 : ℝ) ^ (2 * (l + 1)) * ((l + 1).factorial : ℝ) / ((2 * (l + 1)).factorial : ℝ) *
      (Real.Gamma ((m : ℝ) / 2 + ((l : ℝ) + 1)) / Real.Gamma ((m : ℝ) / 2)) =
        cmlCoeff m l / (2 * l + 1).factorial := by
    rw [← hC, sphericalMeanCoeff]; push_cast; ring
  rw [hd, iteratedDeriv_two_mul_add_one_sphereIntegralRadialCoord_zero_eq_div hm hφ, hC',
    show ∀ A D : ℝ, (-1) ^ l * A * ((-1) ^ l * D) = A * D from fun A D => by
      linear_combination (A * D) * hp]
  field_simp

/-- **(8)**: `⟨δ, φ⟩ = ⟨δ(r), Σ⁰[φ](r)⟩ = Σ⁰[φ](0)`. -/
theorem deltaD_apply_eq_sphericalMean (hm : 0 < m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    deltaD m φ = ((sphericalMean m φ 0 : ℝ) : ℂ) • (1 : ComplexClifford m) := by
  rw [deltaD_apply, (sphericalMean_zero hm φ).1]

/-- **`⟨∂^{2l}δ, φ⟩ = (−1)ˡ C(m, l)/((2l)!(m + 2l)) {∂_r^{2l}Σ⁰[φ]}_{r=0}`** [Bra24c, §11]. -/
theorem diracDeltaPow_two_mul_apply_sphericalMean (hm : 0 < m) (l : ℕ)
    (φ : 𝓓(euclideanOpens m, ℝ)) :
    diracDeltaPow m (2 * l) φ =
      ((((-1) ^ l * (cmlCoeff m l / ((2 * l).factorial * (m + 2 * l))) *
        iteratedDeriv (2 * l) (sphericalMean m φ) 0 : ℝ)) : ℂ) • (1 : ComplexClifford m) := by
  rw [diracDeltaPow_even_apply, (sphericalMean_taylor hm φ.contDiff φ.hasCompactSupport).2.2.2.2 l,
    sphericalMeanCoeff_eq_cmlCoeff hm]

/-- **(10)**: `⟨∂^{2l+1}δ, φ⟩ = (−1)ˡ C(m, l)/(2l + 1)! ⟨∂_r^{2l+1}δ(r), Σ¹[φ](r)⟩`, with
`⟨∂_r^{2l+1}δ(r), g⟩ = −g^{(2l+1)}(0)`, in coordinates. -/
theorem diracDeltaPow_two_mul_add_one_apply_sphericalMeanCoord (hm : 0 < m) (l : ℕ)
    (φ : 𝓓(euclideanOpens m, ℝ)) :
    diracDeltaPow m (2 * l + 1) φ =
      ∑ j, ((((-1) ^ l * (cmlCoeff m l / (2 * l + 1).factorial) *
        (-iteratedDeriv (2 * l + 1) (sphericalMeanCoord m j φ) 0) : ℝ)) : ℂ) • cliffordE j := by
  rw [diracDeltaPow_odd_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := (sphericalMeanCoord_taylor hm φ.contDiff φ.hasCompactSupport j).2.2.2.2 l
  rw [sphericalMeanCoeff_succ_eq_cmlCoeff hm] at h
  congr 2
  rw [neg_mul, h]; ring

/-- **`⟨∂_r^{2l}δ, φ⟩ = m(m + 1)⋯(m + 2l − 1)/(2l)! {∂_r^{2l}Σ⁰[φ]}_{r=0}`** [Bra24c, §11, (9) with
Corollary 3]. -/
theorem radialSecondPowDelta_apply_sphericalMean (hm : 0 < m) (l : ℕ)
    (φ : 𝓓(euclideanOpens m, ℝ)) :
    radialSecondPowDelta m l φ =
      (((∏ i ∈ Finset.range (2 * l), ((m : ℝ) + i)) / (2 * l).factorial *
        iteratedDeriv (2 * l) (sphericalMean m φ) 0 : ℝ) : ℂ) • (1 : ComplexClifford m) := by
  rw [radialSecondPowDelta_eq, LinearMap.smul_apply, diracDeltaPow_two_mul_apply_sphericalMean hm,
    smul_smul, cmlCoeff_eq_prod hm, ClassicalAnalysis.prod_range_two_mul_eq, mul_comm, Finset.prod_range_succ, radialCoeff]
  congr 1
  have : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have : ((2 * l).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have : ((m : ℂ) + 2 * l) ≠ 0 := by exact_mod_cast (by omega : m + 2 * l ≠ 0)
  push_cast
  field_simp
  have h1 : ((-1 : ℂ) ^ l) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h1]; ring

/-- **`⟨ω∂_r^{2l+1}δ, φ⟩ = m(m + 1)⋯(m + 2l)/(2l + 1)! ⟨∂_r^{2l+1}δ(r), Σ¹[φ](r)⟩`** [Bra24c, §11,
(11)], in coordinates. -/
theorem omegaRadialOddPowDelta_apply_sphericalMeanCoord (hm : 0 < m) (l : ℕ)
    (φ : 𝓓(euclideanOpens m, ℝ)) :
    omegaRadialOddPowDelta m l φ =
      ∑ j, (((∏ i ∈ Finset.range (2 * l + 1), ((m : ℝ) + i)) / (2 * l + 1).factorial *
        (-iteratedDeriv (2 * l + 1) (sphericalMeanCoord m j φ) 0) : ℝ) : ℂ) • cliffordE j := by
  rw [omegaRadialOddPowDelta_eq, LinearMap.smul_apply,
    diracDeltaPow_two_mul_add_one_apply_sphericalMeanCoord hm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, cmlCoeff_eq_prod hm, Finset.prod_range_succ (fun i : ℕ => (m : ℝ) + i),
    ClassicalAnalysis.prod_range_two_mul_eq, mul_comm, Finset.prod_range_succ (fun i : ℕ => (m : ℝ) + 2 * i), radialCoeff]
  congr 1
  have : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have : ((2 * l + 1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  push_cast
  field_simp
  have h1 : ((-1 : ℂ) ^ l) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h1]; ring

/-! ## The spherical means of `ωφ`: [Bra24c, Lemma 5] -/

/-- **`Σ⁰[ωⱼφ] = Σ¹ⱼ[φ]`** for `r > 0`, `ωⱼ = xⱼ/|x|`. -/
theorem sphericalMean_omega_mul (j : Fin m) (φ : EuclideanPoint m → ℝ) {r : ℝ} (hr : 0 < r) :
    sphericalMean m (fun x => x j / euclideanNorm x * φ x) r = sphericalMeanCoord m j φ r := by
  rw [sphericalMean, sphericalMeanCoord, sphereIntegralRadial, sphereIntegralRadialCoord]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  simp only [euclideanNorm_smul_unitSphere, abs_of_pos hr]
  change (r * (w : EuclideanSpace ℝ (Fin m)) j) / r * _ = _
  rw [mul_div_cancel_left₀ _ hr.ne']

/-- **`Σ¹[ωφ]` is scalar**: its bivector part vanishes, `Σ¹ⱼ[ωₖφ] = Σ¹ₖ[ωⱼφ]` [Bra25, Lemma 7]. -/
theorem sphericalMeanCoord_omega_mul_comm (j k : Fin m) (φ : EuclideanPoint m → ℝ) (r : ℝ) :
    sphericalMeanCoord m j (fun x => x k / euclideanNorm x * φ x) r =
      sphericalMeanCoord m k (fun x => x j / euclideanNorm x * φ x) r := by
  rw [sphericalMeanCoord, sphericalMeanCoord, sphereIntegralRadialCoord, sphereIntegralRadialCoord]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  change (w : EuclideanSpace ℝ (Fin m)) j * ((r * (w : EuclideanSpace ℝ (Fin m)) k) / _ * _) =
    (w : EuclideanSpace ℝ (Fin m)) k * ((r * (w : EuclideanSpace ℝ (Fin m)) j) / _ * _)
  ring

/-- **`−Σ¹[ωφ] = Σⱼ Σ¹ⱼ[ωⱼφ] = Σ⁰[φ]`** for `r > 0`, the scalar part, `ω² = −1`. -/
theorem sum_sphericalMeanCoord_omega_mul (φ : EuclideanPoint m → ℝ) {r : ℝ} (hr : 0 < r)
    (hφ : Continuous φ) :
    ∑ j, sphericalMeanCoord m j (fun x => x j / euclideanNorm x * φ x) r = sphericalMean m φ r := by
  have hc : Continuous fun w : unitSphere m => φ (r • euclideanSpaceEquiv m w) :=
    hφ.comp (by fun_prop)
  have he : ∀ (j : Fin m) (w : unitSphere m), (w : EuclideanSpace ℝ (Fin m)) j *
      ((r • euclideanSpaceEquiv m w) j / euclideanNorm (r • euclideanSpaceEquiv m w) *
        φ (r • euclideanSpaceEquiv m w)) =
      (w : EuclideanSpace ℝ (Fin m)) j ^ 2 * φ (r • euclideanSpaceEquiv m w) := fun j w => by
    rw [euclideanNorm_smul_unitSphere, abs_of_pos hr]
    change _ * ((r * (w : EuclideanSpace ℝ (Fin m)) j) / r * _) = _
    rw [mul_div_cancel_left₀ _ hr.ne']; ring
  simp only [sphericalMeanCoord, sphericalMean, sphereIntegralRadialCoord, sphereIntegralRadial,
    he, ← Finset.mul_sum]
  congr 1
  rw [← MeasureTheory.integral_finsetSum]
  · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    simp only [← Finset.sum_mul, sum_sq_coord_unitSphere, one_mul]
  · intro j _
    have hj : Continuous fun w : unitSphere m => (w : EuclideanSpace ℝ (Fin m)) j :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val
    exact integrable_sphereMeasure_of_continuous ((hj.pow 2).mul hc)

end CliffordAnalysis
