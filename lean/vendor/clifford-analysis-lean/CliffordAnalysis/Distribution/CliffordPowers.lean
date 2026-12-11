/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.RadialFamiliesCartesian

/-!
# Powers of the vector variable `x` as (signum)distributions

[Bra24a, §10]. The powers of the vector variable `x` are read off the families `T_λ`, `U_λ`,
`ˢT_λ`, `ˢU_λ`; an action that is a class (`D` on distributions, `∂` on signumdistributions,
`x⁻¹`) is stated as membership of the source's value.

* §10.1 — `cliffordVec` (`x = Σⱼxⱼeⱼ` at a point), `cliffordVec_pow_two_mul`,
  `cliffordVec_pow_two_mul_add_one` (`x^{2ℓ} = (−1)^ℓr^{2ℓ}`, `x^{2ℓ+1} = (−1)^ℓr^{2ℓ}x`),
  `cliffordVec_mul_inv` (`x⁻¹ = −x/r²`); the regular (signum)distributions as integrals
  (`fpPow_two_mul_apply_eq_integral`, `fpPow_two_mul_add_one_apply_eq_integral`,
  `sFpPow_two_mul_apply_eq_integral`, `sFpPow_two_mul_add_one_apply_eq_integral`), the associated
  (signum)distributions (`vee_fpPow_two_mul`, …, `wedge_sFpPow_two_mul_add_one`) and the
  derivation formulas (`diracD_fpPow_two_mul`, `diracD_fpPow_two_mul_add_one`,
  `sDirac_sFpPow_two_mul`, `sDirac_sFpPow_two_mul_add_one`);
* §10.2 — `fpPow`, `sFpPow` (Definition 13, Remark 9: `Fp x^k`, `Fp ˢx^k` for every `k ∈ ℤ`),
  `fpPow_vee_wedge`, the division by `x` (`fpPow_two_mul_sub_one_mem_divX`,
  `fpPow_two_mul_mem_divX`, `fpPow_neg_add_deltaD_mem_divX`);
* §10.3 — `ixPow` (Definition 14), `ixPow_intCast` (Remark 10), `ixPow_odd_dim`,
  `ixPow_even_dim`, `analyticAt_ixPow_coeff` (holomorphy off `ℤ`), `diracD_ixPow` (105),
  `mem_signumDiracD_ixPow` (106), and the exceptional values `ixPow_one_sub_of_odd`,
  `ixPow_one_sub_of_even`, `ixPow_neg_of_odd`, `ixPow_neg_of_even`,
  `ixPow_exceptional_of_odd`, `ixPow_exceptional_of_even`,
  `ixPow_exceptional_sub_one_of_odd`, `ixPow_exceptional_sub_one_of_even` (each with the
  consequences for `∂Fp x^k`, `D Fp x^k`);
* §10.4 — `sIxPow` (Definition 15), `sIxPow_intCast` (Remark 11), `sIxPow_even_dim`,
  `sIxPow_odd_dim`, `mem_sDiracClass_sIxPow` (107), `sDirac_sIxPow` (108), and the exceptional
  values `sIxPow_one_sub_of_even`, …, `sIxPow_exceptional_sub_one_of_odd`.

The signs `(−1)^{−m/2+1}`, `(−1)^{−m/2−1}` of the source are written `(−1)^{m/2+1}`, and
`(−1)^{(−m+1)/2}` is written `(−1)^{(m−1)/2}` (equal values). Misprint corrected: p. 86
`∂Fp ˢx^{−m−2ℓ−1} = (2ℓ + 2)Fp x^{−m−2ℓ−2}` for `Fp ˢx^{−m−2ℓ−2}`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-! ## Linear combinations in the classes `D` and `∂` -/

theorem smul_add_smul_mem_signumDiracD {A B T U : CliffordDist m} (hA : A ∈ signumDiracD T)
    (hB : B ∈ signumDiracD U) (a b : ℂ) : a • A + b • B ∈ signumDiracD (a • T + b • U) := by
  rw [signumDiracD, mem_divX] at *
  rw [map_add, map_smul, map_smul, hA, hB]
  simp only [map_add, map_smul]
  module

theorem smul_mem_signumDiracD {A T : CliffordDist m} (hA : A ∈ signumDiracD T) (a : ℂ) :
    a • A ∈ signumDiracD (a • T) := by
  have := smul_add_smul_mem_signumDiracD hA hA a 0
  rwa [zero_smul, add_zero, zero_smul, add_zero] at this

theorem smul_add_smul_mem_sDiracClass {A B S R : CliffordSignum m} (hA : A ∈ sDiracClass S)
    (hB : B ∈ sDiracClass R) (a b : ℂ) : a • A + b • B ∈ sDiracClass (a • S + b • R) := by
  obtain ⟨A', hA', rfl⟩ := hA
  obtain ⟨B', hB', rfl⟩ := hB
  refine ⟨a • A' + b • B', ?_, by simp only [map_add, map_smul]⟩
  rw [map_add, map_smul, map_smul]
  exact smul_add_smul_mem_signumDiracD hA' hB' a b

theorem smul_mem_sDiracClass {A S : CliffordSignum m} (hA : A ∈ sDiracClass S) (a : ℂ) :
    a • A ∈ sDiracClass (a • S) := by
  have := smul_add_smul_mem_sDiracClass hA hA a 0
  rwa [zero_smul, add_zero, zero_smul, add_zero] at this

/-! ## §10.1: the integer powers of `x` as regular (signum)distributions -/

variable (m) in
/-- The vector variable `x = ∑ⱼ xⱼeⱼ` at a point, in `ℂ ⊗ ℝ_{0,m}`. -/
def cliffordVec (y : EuclideanPoint m) : ComplexClifford m := ∑ j, ((y j : ℝ) : ℂ) • cliffordE j

/-- **`x² = −r²`** pointwise. -/
theorem cliffordVec_mul_self (y : EuclideanPoint m) :
    cliffordVec m y * cliffordVec m y =
      -((euclideanNorm y ^ 2 : ℝ) : ℂ) • (1 : ComplexClifford m) := by
  have h : ∀ j k, (((y j : ℝ) : ℂ) • cliffordE j) * (((y k : ℝ) : ℂ) • cliffordE k) =
      cliffordE j * cliffordE k * ((((y j * y k : ℝ)) : ℂ) • (1 : ComplexClifford m)) := by
    intro j k
    rw [smul_mul_smul_comm, mul_smul_one]; push_cast; rfl
  rw [cliffordVec, Finset.sum_mul_sum]
  simp_rw [h]
  rw [sum_cliffordE_mul_symm (fun j k => by rw [mul_comm]), sq_euclideanNorm, euclideanNormSq,
    ← Finset.sum_smul]
  push_cast
  simp_rw [sq]
  rw [neg_smul]

/-- **`ωω = −|ω|² = −1`** for `|ω| = 1` [Bra25, §2]. -/
theorem cliffordVec_mul_self_of_euclideanNorm_eq_one {w : EuclideanPoint m}
    (hw : euclideanNorm w = 1) : cliffordVec m w * cliffordVec m w = -1 := by
  rw [cliffordVec_mul_self, hw]; simp

/-- **`xy + yx = −2⟨x, y⟩`** pointwise: the dot product `x·y = ½(xy + yx)` of two vectors is the
scalar `−Σⱼxⱼyⱼ` [Bra25, §2]. -/
theorem cliffordVec_mul_add_swap (x y : EuclideanPoint m) :
    cliffordVec m x * cliffordVec m y + cliffordVec m y * cliffordVec m x =
      (-(2 * ∑ j, x j * y j : ℝ) : ℂ) • (1 : ComplexClifford m) := by
  have h := cliffordVec_mul_self (m := m) (x + y)
  have hx := cliffordVec_mul_self (m := m) x
  have hy := cliffordVec_mul_self (m := m) y
  have hadd : cliffordVec m (x + y) = cliffordVec m x + cliffordVec m y := by
    simp only [cliffordVec, Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  rw [hadd] at h
  have hn : ∀ z : EuclideanPoint m, euclideanNorm z ^ 2 = ∑ j, z j ^ 2 := fun z => by
    rw [sq_euclideanNorm, euclideanNormSq]
  rw [hn] at h hx hy
  have e0 : (∑ j, (x + y) j ^ 2) = ∑ j, x j ^ 2 + 2 * ∑ j, x j * y j + ∑ j, y j ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by simp only [Pi.add_apply]; ring
  have e : (-(2 * ∑ j, x j * y j : ℝ) : ℂ) = -((∑ j, (x + y) j ^ 2 : ℝ) : ℂ) +
      ((∑ j, x j ^ 2 : ℝ) : ℂ) + ((∑ j, y j ^ 2 : ℝ) : ℂ) := by
    rw [e0]; push_cast; ring
  rw [e, add_smul, add_smul, ← h,
    show ((∑ j, x j ^ 2 : ℝ) : ℂ) • (1 : ComplexClifford m) = -(cliffordVec m x * cliffordVec m x) by
      rw [hx, neg_smul, neg_neg],
    show ((∑ j, y j ^ 2 : ℝ) : ℂ) • (1 : ComplexClifford m) = -(cliffordVec m y * cliffordVec m y) by
      rw [hy, neg_smul, neg_neg]]
  noncomm_ring

/-- **`x^{2ℓ} = (−1)^ℓ r^{2ℓ}`** pointwise. -/
theorem cliffordVec_pow_two_mul (y : EuclideanPoint m) (l : ℕ) :
    cliffordVec m y ^ (2 * l) =
      (((-1) ^ l * euclideanNorm y ^ (2 * l) : ℝ) : ℂ) • (1 : ComplexClifford m) := by
  rw [pow_mul, sq, cliffordVec_mul_self, smul_pow, one_pow]
  push_cast
  rw [neg_pow, ← pow_mul]

/-- **`x^{2ℓ+1} = (−1)^ℓ r^{2ℓ} x`** pointwise. -/
theorem cliffordVec_pow_two_mul_add_one (y : EuclideanPoint m) (l : ℕ) :
    cliffordVec m y ^ (2 * l + 1) =
      (((-1) ^ l * euclideanNorm y ^ (2 * l) : ℝ) : ℂ) • cliffordVec m y := by
  rw [pow_succ, cliffordVec_pow_two_mul, smul_mul_assoc, one_mul]

/-- **`x⁻¹ = −x/r²`** pointwise, `x ≠ 0`. -/
theorem cliffordVec_mul_inv {y : EuclideanPoint m} (hy : euclideanNorm y ≠ 0) :
    cliffordVec m y * ((-((euclideanNorm y ^ 2)⁻¹ : ℝ) : ℂ) • cliffordVec m y) = 1 := by
  rw [mul_smul_comm, cliffordVec_mul_self, smul_smul]
  have : (-((euclideanNorm y ^ 2)⁻¹ : ℝ) : ℂ) * -((euclideanNorm y ^ 2 : ℝ) : ℂ) = 1 := by
    have : (euclideanNorm y : ℂ) ≠ 0 := by exact_mod_cast hy
    push_cast; field_simp
  rw [this, one_smul]

variable (m) in
/-- **`Fp x^k`** [Bra24a, Definition 13, Remark 9]: `Fp x^{2ℓ} = (−1)^ℓ T_{2ℓ}` and
`Fp x^{2ℓ+1} = (−1)^ℓ U_{2ℓ+1}` for every `k ∈ ℤ` (`ℓ = ⌊k/2⌋`); for `k ≥ −m + 1` the regular
distribution `x^k`. -/
def fpPow (k : ℤ) : CliffordDist m :=
  if Even k then ((-1 : ℂ) ^ (k / 2)) • distT m k else ((-1 : ℂ) ^ (k / 2)) • distU m k

variable (m) in
/-- **`Fp ˢx^k`** [Bra24a, Definition 13, Remark 9]: `Fp ˢx^{2ℓ} = (−1)^ℓ ˢT_{2ℓ}` and
`Fp ˢx^{2ℓ+1} = (−1)^ℓ ˢU_{2ℓ+1}`; for `k ≥ −m + 1` the regular signumdistribution `ˢx^k`. -/
def sFpPow (k : ℤ) : CliffordSignum m :=
  if Even k then ((-1 : ℂ) ^ (k / 2)) • signumT m k else ((-1 : ℂ) ^ (k / 2)) • signumU m k

theorem fpPow_of_even {k : ℤ} (hk : Even k) {s : ℂ} (hs : (k : ℂ) = s) :
    fpPow m k = ((-1 : ℂ) ^ (k / 2)) • distT m s := by
  simp only [fpPow, hk, ↓reduceIte, hs]

theorem fpPow_of_odd {k : ℤ} (hk : Odd k) {s : ℂ} (hs : (k : ℂ) = s) :
    fpPow m k = ((-1 : ℂ) ^ (k / 2)) • distU m s := by
  have hk' := Int.not_even_iff_odd.2 hk
  simp only [fpPow, hk', ↓reduceIte, hs]

theorem sFpPow_of_even {k : ℤ} (hk : Even k) {s : ℂ} (hs : (k : ℂ) = s) :
    sFpPow m k = ((-1 : ℂ) ^ (k / 2)) • signumT m s := by
  simp only [sFpPow, hk, ↓reduceIte, hs]

theorem sFpPow_of_odd {k : ℤ} (hk : Odd k) {s : ℂ} (hs : (k : ℂ) = s) :
    sFpPow m k = ((-1 : ℂ) ^ (k / 2)) • signumU m s := by
  have hk' := Int.not_even_iff_odd.2 hk
  simp only [sFpPow, hk', ↓reduceIte, hs]

/-- **[Bra24a, Definition 13]**: `Fp x^{2ℓ} = (−1)^ℓ T_{2ℓ}`. -/
theorem fpPow_two_mul (l : ℤ) : fpPow m (2 * l) = ((-1 : ℂ) ^ l) • distT m (2 * l) := by
  rw [fpPow_of_even (even_two_mul l) (by push_cast; rfl), Int.mul_ediv_cancel_left _ two_ne_zero]

/-- **[Bra24a, Definition 13]**: `Fp x^{2ℓ+1} = (−1)^ℓ U_{2ℓ+1}`. -/
theorem fpPow_two_mul_add_one (l : ℤ) :
    fpPow m (2 * l + 1) = ((-1 : ℂ) ^ l) • distU m (2 * l + 1) := by
  rw [fpPow_of_odd (odd_two_mul_add_one l) (by push_cast; rfl)]
  congr 2; omega

/-- **[Bra24a, Definition 13]**: `Fp ˢx^{2ℓ} = (−1)^ℓ ˢT_{2ℓ}`. -/
theorem sFpPow_two_mul (l : ℤ) : sFpPow m (2 * l) = ((-1 : ℂ) ^ l) • signumT m (2 * l) := by
  rw [sFpPow_of_even (even_two_mul l) (by push_cast; rfl), Int.mul_ediv_cancel_left _ two_ne_zero]

/-- **[Bra24a, Definition 13]**: `Fp ˢx^{2ℓ+1} = (−1)^ℓ ˢU_{2ℓ+1}`. -/
theorem sFpPow_two_mul_add_one (l : ℤ) :
    sFpPow m (2 * l + 1) = ((-1 : ℂ) ^ l) • signumU m (2 * l + 1) := by
  rw [sFpPow_of_odd (odd_two_mul_add_one l) (by push_cast; rfl)]
  congr 2; omega

section Regular

variable (hm : 0 < m)
include hm

/-- **[Bra24a, §10.1]**, `2ℓ ≥ −m + 1`: `⟨x^{2ℓ}, φ⟩ = (−1)^ℓ ∫ r^{2ℓ}φ = (−1)^ℓ⟨T_{2ℓ}, φ⟩`, the
function `x^{2ℓ} = (−1)^ℓ r^{2ℓ}` being `cliffordVec_pow_two_mul`. -/
theorem fpPow_two_mul_apply_eq_integral {l : ℤ} (hl : -(m : ℤ) < 2 * l)
    (φ : 𝓓(euclideanOpens m, ℝ)) :
    fpPow m (2 * l) φ = ((-1 : ℂ) ^ l *
      ((∫ y, euclideanNorm y ^ ((2 * l : ℤ) : ℝ) * φ y : ℝ) : ℂ)) • (1 : ComplexClifford m) := by
  have hl' : -(m : ℝ) < ((2 * l : ℤ) : ℝ) := by exact_mod_cast hl
  rw [fpPow_two_mul, LinearMap.smul_apply, distT_apply, smul_smul,
    show (2 * (l : ℂ)) = (((2 * l : ℤ) : ℝ) : ℂ) by push_cast; ring,
    radialFamilyT_ofReal φ.contDiff φ.hasCompactSupport (fun l' h => by
      have : ((2 * l : ℤ) : ℝ) + m + 2 * l' = 0 := by linarith
      push_cast at hl' this; linarith [(l'.cast_nonneg : (0 : ℝ) ≤ l')]),
    radialFinitePart_eq_integral hm φ.contDiff φ.hasCompactSupport hl']

/-- **[Bra24a, §10.1]**, `2ℓ ≥ −m`: `⟨x^{2ℓ+1}, φ⟩ = (−1)^ℓ ∫ ω r^{2ℓ+1}φ = (−1)^ℓ⟨U_{2ℓ+1}, φ⟩`,
the function `x^{2ℓ+1} = (−1)^ℓ r^{2ℓ}x` being `cliffordVec_pow_two_mul_add_one`. -/
theorem fpPow_two_mul_add_one_apply_eq_integral {l : ℤ} (hl : -(m : ℤ) < 2 * l + 1)
    (φ : 𝓓(euclideanOpens m, ℝ)) :
    fpPow m (2 * l + 1) φ = ∑ j, ((-1 : ℂ) ^ l * ((∫ y, y j / euclideanNorm y *
      (euclideanNorm y ^ ((2 * l + 1 : ℤ) : ℝ) * φ y) : ℝ) : ℂ)) • cliffordE j := by
  have hl' : -(m : ℝ) < ((2 * l + 1 : ℤ) : ℝ) := by exact_mod_cast hl
  rw [fpPow_two_mul_add_one, LinearMap.smul_apply, distU_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, show (2 * (l : ℂ) + 1) = (((2 * l + 1 : ℤ) : ℝ) : ℂ) by push_cast; ring,
    radialFamilyU_ofReal φ.contDiff φ.hasCompactSupport j (fun l' h => by
      have : ((2 * l + 1 : ℤ) : ℝ) + m + 2 * l' + 1 = 0 := by linarith
      push_cast at hl' this; linarith [(l'.cast_nonneg : (0 : ℝ) ≤ l')]),
    radialFinitePartCoord_eq_integral hm φ.contDiff φ.hasCompactSupport j hl']

/-- **[Bra24a, §10.1]**, `2ℓ ≥ −m + 1`:
`⟨ˢx^{2ℓ}, ωφ⟩ = (−1)^ℓ ∫ ω r^{2ℓ}φ = (−1)^ℓ⟨ˢT_{2ℓ}, ωφ⟩`. -/
theorem sFpPow_two_mul_apply_eq_integral {l : ℤ} (hl : -(m : ℤ) < 2 * l)
    (φ : 𝓓(euclideanOpens m, ℝ)) :
    sFpPow m (2 * l) φ = ∑ j, ((-1 : ℂ) ^ l * ((∫ y, y j / euclideanNorm y *
      (euclideanNorm y ^ ((2 * l : ℤ) : ℝ) * φ y) : ℝ) : ℂ)) • cliffordE j := by
  have hl' : -(m : ℝ) < ((2 * l : ℤ) : ℝ) := by exact_mod_cast hl
  rw [sFpPow_two_mul]
  erw [LinearMap.smul_apply, signumT_apply]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul, show (2 * (l : ℂ)) = (((2 * l : ℤ) : ℝ) : ℂ) by push_cast; ring,
    radialFamilyU_ofReal φ.contDiff φ.hasCompactSupport j (fun l' h => by
      have : ((2 * l : ℤ) : ℝ) + m + 2 * l' + 1 = 0 := by linarith
      push_cast at hl' this; linarith [(l'.cast_nonneg : (0 : ℝ) ≤ l')]),
    radialFinitePartCoord_eq_integral hm φ.contDiff φ.hasCompactSupport j hl']

/-- **[Bra24a, §10.1]**, `2ℓ ≥ −m`: `⟨ˢx^{2ℓ+1}, ωφ⟩ = (−1)^{ℓ+1} ∫ r^{2ℓ+1}φ
= (−1)^ℓ⟨ˢU_{2ℓ+1}, ωφ⟩`. -/
theorem sFpPow_two_mul_add_one_apply_eq_integral {l : ℤ} (hl : -(m : ℤ) < 2 * l + 1)
    (φ : 𝓓(euclideanOpens m, ℝ)) :
    sFpPow m (2 * l + 1) φ = ((-1 : ℂ) ^ (l + 1) * ((∫ y, euclideanNorm y ^ ((2 * l + 1 : ℤ) : ℝ) *
      φ y : ℝ) : ℂ)) • (1 : ComplexClifford m) := by
  have hl' : -(m : ℝ) < ((2 * l + 1 : ℤ) : ℝ) := by exact_mod_cast hl
  rw [sFpPow_two_mul_add_one]
  erw [LinearMap.smul_apply, signumU_apply]
  rw [smul_neg, smul_smul,
    show (2 * (l : ℂ) + 1) = (((2 * l + 1 : ℤ) : ℝ) : ℂ) by push_cast; ring,
    radialFamilyT_ofReal φ.contDiff φ.hasCompactSupport (fun l' h => by
      have : ((2 * l + 1 : ℤ) : ℝ) + m + 2 * l' = 0 := by linarith
      push_cast at hl' this; linarith [(l'.cast_nonneg : (0 : ℝ) ≤ l')]),
    radialFinitePart_eq_integral hm φ.contDiff φ.hasCompactSupport hl', ← neg_smul,
    neg_one_zpow_add_one, neg_mul]

end Regular

theorem fpPow_two_mul_sub_one (l : ℤ) :
    fpPow m (2 * l - 1) = -((-1 : ℂ) ^ l) • distU m (2 * l - 1) := by
  rw [fpPow_of_odd (by rw [Int.odd_iff]; omega) (by push_cast; rfl),
    show (2 * l - 1) / 2 = l - 1 by omega, ClassicalAnalysis.neg_one_zpow_sub_one]

theorem sFpPow_two_mul_sub_one (l : ℤ) :
    sFpPow m (2 * l - 1) = -((-1 : ℂ) ^ l) • signumU m (2 * l - 1) := by
  rw [sFpPow_of_odd (by rw [Int.odd_iff]; omega) (by push_cast; rfl),
    show (2 * l - 1) / 2 = l - 1 by omega, ClassicalAnalysis.neg_one_zpow_sub_one]

/-- **[Bra24a, §10.1]**: `(x^{2ℓ})^∨ = ωx^{2ℓ} = (−1)^ℓ ˢU_{2ℓ}`. -/
theorem vee_fpPow_two_mul (l : ℤ) :
    vee (fpPow m (2 * l)) = ((-1 : ℂ) ^ l) • signumU m (2 * l) := by
  rw [fpPow_two_mul, map_smul, vee_distT]

/-- **[Bra24a, §10.1]**: `(x^{2ℓ+1})^∨ = ωx^{2ℓ+1} = (−1)^{ℓ+1} ˢT_{2ℓ+1}`. -/
theorem vee_fpPow_two_mul_add_one (l : ℤ) :
    vee (fpPow m (2 * l + 1)) = ((-1 : ℂ) ^ (l + 1)) • signumT m (2 * l + 1) := by
  rw [fpPow_two_mul_add_one, map_smul, vee_distU, neg_one_zpow_add_one, smul_neg, neg_smul]

/-- **[Bra24a, §10.1]**: `(ˢx^{2ℓ})^∧ = −ωˢx^{2ℓ} = (−1)^{ℓ+1} U_{2ℓ}`. -/
theorem wedge_sFpPow_two_mul (l : ℤ) :
    wedge (sFpPow m (2 * l)) = ((-1 : ℂ) ^ (l + 1)) • distU m (2 * l) := by
  rw [sFpPow_two_mul, map_smul, wedge_signumT, neg_one_zpow_add_one, smul_neg, neg_smul]

/-- **[Bra24a, §10.1]**: `(ˢx^{2ℓ+1})^∧ = −ωˢx^{2ℓ+1} = (−1)^ℓ T_{2ℓ+1}`. -/
theorem wedge_sFpPow_two_mul_add_one (l : ℤ) :
    wedge (sFpPow m (2 * l + 1)) = ((-1 : ℂ) ^ l) • distT m (2 * l + 1) := by
  rw [sFpPow_two_mul_add_one, map_smul, wedge_signumU]

/-- **[Bra24a, §10.1]**, `2ℓ − 1 ≥ −m + 1`: `∂x^{2ℓ} = −(2ℓ)x^{2ℓ−1}`,
`Dx^{2ℓ} ∋ −(m + 2ℓ − 1)x^{2ℓ−1}`, and for the associated signumdistributions
`D(ωx^{2ℓ}) = −(2ℓ)(ωx^{2ℓ−1})`, `∂(ωx^{2ℓ}) ∋ −(m + 2ℓ − 1)(ωx^{2ℓ−1})`. -/
theorem diracD_fpPow_two_mul {l : ℤ} (hl : -(m : ℤ) + 1 ≤ 2 * l - 1) :
    diracD (fpPow m (2 * l)) = -(2 * (l : ℂ)) • fpPow m (2 * l - 1) ∧
      -((m : ℂ) + 2 * l - 1) • fpPow m (2 * l - 1) ∈ signumDiracD (fpPow m (2 * l)) ∧
      sDirac (vee (fpPow m (2 * l))) = -(2 * (l : ℂ)) • vee (fpPow m (2 * l - 1)) ∧
      -((m : ℂ) + 2 * l - 1) • vee (fpPow m (2 * l - 1)) ∈
        sDiracClass (vee (fpPow m (2 * l))) := by
  have hs : ∀ l' : ℕ, 2 * (l : ℂ) ≠ -(m : ℂ) - 2 * l' := fun l' =>
    ClassicalAnalysis.ne_of_intCast_ne (a := 2 * l) (b := -(m : ℤ) - 2 * l') (by omega) (by push_cast; ring)
      (by push_cast; ring)
  have h1 : diracD (fpPow m (2 * l)) = -(2 * (l : ℂ)) • fpPow m (2 * l - 1) := by
    rw [fpPow_two_mul, fpPow_two_mul_sub_one, map_smul, diracD_distT hs, smul_smul, smul_smul]
    congr 1; ring
  have h2 : -((m : ℂ) + 2 * l - 1) • fpPow m (2 * l - 1) ∈ signumDiracD (fpPow m (2 * l)) := by
    rw [fpPow_two_mul, fpPow_two_mul_sub_one, smul_smul]
    have := smul_mem_signumDiracD (smul_distU_mem_signumDiracD_distT hs) ((-1 : ℂ) ^ l)
    rw [smul_smul] at this
    convert this using 2; ring
  refine ⟨h1, h2, by rw [sDirac_vee, h1, map_smul], ?_⟩
  rw [← map_smul]
  exact vee_mem_signumPartnerSet h2

/-- **[Bra24a, §10.1]**, `2ℓ ≥ −m + 1`: `∂x^{2ℓ+1} = −(m + 2ℓ)x^{2ℓ}`,
`Dx^{2ℓ+1} ∋ −(2ℓ + 1)x^{2ℓ}`, and `D(ωx^{2ℓ+1}) = −(m + 2ℓ)(ωx^{2ℓ})`,
`∂(ωx^{2ℓ+1}) ∋ −(2ℓ + 1)(ωx^{2ℓ})`. -/
theorem diracD_fpPow_two_mul_add_one {l : ℤ} (hl : -(m : ℤ) + 1 ≤ 2 * l) :
    diracD (fpPow m (2 * l + 1)) = -((m : ℂ) + 2 * l) • fpPow m (2 * l) ∧
      -(2 * (l : ℂ) + 1) • fpPow m (2 * l) ∈ signumDiracD (fpPow m (2 * l + 1)) ∧
      sDirac (vee (fpPow m (2 * l + 1))) = -((m : ℂ) + 2 * l) • vee (fpPow m (2 * l)) ∧
      -(2 * (l : ℂ) + 1) • vee (fpPow m (2 * l)) ∈ sDiracClass (vee (fpPow m (2 * l + 1))) := by
  have hs : ∀ l' : ℕ, 2 * (l : ℂ) + 1 ≠ -(m : ℂ) - 2 * l' + 1 := fun l' =>
    ClassicalAnalysis.ne_of_intCast_ne (a := 2 * l + 1) (b := -(m : ℤ) - 2 * l' + 1) (by omega)
      (by push_cast; ring) (by push_cast; ring)
  have h1 : diracD (fpPow m (2 * l + 1)) = -((m : ℂ) + 2 * l) • fpPow m (2 * l) := by
    rw [fpPow_two_mul, fpPow_two_mul_add_one, map_smul, diracD_distU hs, add_sub_cancel_right,
      smul_smul, smul_smul]
    congr 1; ring
  have h2 : -(2 * (l : ℂ) + 1) • fpPow m (2 * l) ∈ signumDiracD (fpPow m (2 * l + 1)) := by
    rw [fpPow_two_mul, fpPow_two_mul_add_one, smul_smul]
    have := smul_mem_signumDiracD (neg_smul_distT_mem_signumDiracD_distU hs) ((-1 : ℂ) ^ l)
    rw [smul_smul, add_sub_cancel_right] at this
    convert this using 2; ring
  refine ⟨h1, h2, by rw [sDirac_vee, h1, map_smul], ?_⟩
  rw [← map_smul]
  exact vee_mem_signumPartnerSet h2

/-- **[Bra24a, §10.1]**, `2ℓ − 1 ≥ −m + 1`: `∂ˢx^{2ℓ} ∋ −(2ℓ)ˢx^{2ℓ−1}`,
`Dˢx^{2ℓ} = −(m + 2ℓ − 1)ˢx^{2ℓ−1}`, and for the associated distributions (`ωˢx = −(ˢx)^∧`)
`D(ωˢx^{2ℓ}) ∋ −(2ℓ)(ωˢx^{2ℓ−1})`, `∂(ωˢx^{2ℓ}) = −(m + 2ℓ − 1)(ωˢx^{2ℓ−1})`. -/
theorem sDirac_sFpPow_two_mul {l : ℤ} (hl : -(m : ℤ) + 1 ≤ 2 * l - 1) :
    -(2 * (l : ℂ)) • sFpPow m (2 * l - 1) ∈ sDiracClass (sFpPow m (2 * l)) ∧
      sDirac (sFpPow m (2 * l)) = -((m : ℂ) + 2 * l - 1) • sFpPow m (2 * l - 1) ∧
      -(2 * (l : ℂ)) • -wedge (sFpPow m (2 * l - 1)) ∈
        signumDiracD (-wedge (sFpPow m (2 * l))) ∧
      diracD (-wedge (sFpPow m (2 * l))) =
        -((m : ℂ) + 2 * l - 1) • -wedge (sFpPow m (2 * l - 1)) := by
  have hs : ∀ l' : ℕ, 2 * (l : ℂ) ≠ -(m : ℂ) - 2 * l' + 1 := fun l' =>
    ClassicalAnalysis.ne_of_intCast_ne (a := 2 * l) (b := -(m : ℤ) - 2 * l' + 1) (by omega)
      (by push_cast; ring) (by push_cast; ring)
  have h1 : -(2 * (l : ℂ)) • sFpPow m (2 * l - 1) ∈ sDiracClass (sFpPow m (2 * l)) := by
    rw [sFpPow_two_mul, sFpPow_two_mul_sub_one, smul_smul]
    have := smul_mem_sDiracClass (dirac_signumT hs).2.2.2 ((-1 : ℂ) ^ l)
    rw [smul_smul] at this
    convert this using 2; ring
  have h2 : sDirac (sFpPow m (2 * l)) = -((m : ℂ) + 2 * l - 1) • sFpPow m (2 * l - 1) := by
    rw [sFpPow_two_mul, sFpPow_two_mul_sub_one, map_smul, sDirac_signumT hs, smul_smul, smul_smul]
    congr 1; ring
  refine ⟨h1, h2, ?_, ?_⟩
  · obtain ⟨A, hA, hAe⟩ := h1
    rw [smul_neg, ← map_smul, ← hAe, wedge_vee]
    exact neg_mem_signumDiracD_neg hA
  · rw [map_neg, smul_neg, ← map_smul, ← h2, sDirac, signumPartner_apply, wedge_vee]

/-- **[Bra24a, §10.1]**, `2ℓ ≥ −m + 1`: `∂ˢx^{2ℓ+1} ∋ −(m + 2ℓ)ˢx^{2ℓ}`,
`Dˢx^{2ℓ+1} = −(2ℓ + 1)ˢx^{2ℓ}`, and `D(ωˢx^{2ℓ+1}) ∋ −(m + 2ℓ)(ωˢx^{2ℓ})`,
`∂(ωˢx^{2ℓ+1}) = −(2ℓ + 1)(ωˢx^{2ℓ})`. -/
theorem sDirac_sFpPow_two_mul_add_one {l : ℤ} (hl : -(m : ℤ) + 1 ≤ 2 * l) :
    -((m : ℂ) + 2 * l) • sFpPow m (2 * l) ∈ sDiracClass (sFpPow m (2 * l + 1)) ∧
      sDirac (sFpPow m (2 * l + 1)) = -(2 * (l : ℂ) + 1) • sFpPow m (2 * l) ∧
      -((m : ℂ) + 2 * l) • -wedge (sFpPow m (2 * l)) ∈
        signumDiracD (-wedge (sFpPow m (2 * l + 1))) ∧
      diracD (-wedge (sFpPow m (2 * l + 1))) =
        -(2 * (l : ℂ) + 1) • -wedge (sFpPow m (2 * l)) := by
  have hs : ∀ l' : ℕ, 2 * (l : ℂ) + 1 ≠ -(m : ℂ) - 2 * l' := fun l' =>
    ClassicalAnalysis.ne_of_intCast_ne (a := 2 * l + 1) (b := -(m : ℤ) - 2 * l') (by omega)
      (by push_cast; ring) (by push_cast; ring)
  have h1 : -((m : ℂ) + 2 * l) • sFpPow m (2 * l) ∈ sDiracClass (sFpPow m (2 * l + 1)) := by
    rw [sFpPow_two_mul, sFpPow_two_mul_add_one, smul_smul]
    have := smul_mem_sDiracClass (dirac_signumU hs).2.2.2 ((-1 : ℂ) ^ l)
    rw [smul_smul, add_sub_cancel_right] at this
    convert this using 2; ring
  have h2 : sDirac (sFpPow m (2 * l + 1)) = -(2 * (l : ℂ) + 1) • sFpPow m (2 * l) := by
    rw [sFpPow_two_mul, sFpPow_two_mul_add_one, map_smul, sDirac_signumU hs, add_sub_cancel_right,
      smul_smul, smul_smul]
    congr 1; ring
  refine ⟨h1, h2, ?_, ?_⟩
  · obtain ⟨A, hA, hAe⟩ := h1
    rw [smul_neg, ← map_smul, ← hAe, wedge_vee]
    exact neg_mem_signumDiracD_neg hA
  · rw [map_neg, smul_neg, ← map_smul, ← h2, sDirac, signumPartner_apply, wedge_vee]

/-! ## §10.2: `Fp x^k`, `Fp ˢx^k` and the division by `x` -/

/-- **[Bra24a, Definition 13]**: `(Fp x^{2ℓ})^∨ = (−1)^ℓ ˢU_{2ℓ}`,
`(Fp x^{2ℓ+1})^∨ = (−1)^{ℓ+1}ˢT_{2ℓ+1}`, `(Fp ˢx^{2ℓ})^∧ = (−1)^{ℓ+1}U_{2ℓ}`,
`(Fp ˢx^{2ℓ+1})^∧ = (−1)^ℓ T_{2ℓ+1}`, for every `ℓ ∈ ℤ`. -/
theorem fpPow_vee_wedge (l : ℤ) :
    vee (fpPow m (2 * l)) = ((-1 : ℂ) ^ l) • signumU m (2 * l) ∧
      vee (fpPow m (2 * l + 1)) = ((-1 : ℂ) ^ (l + 1)) • signumT m (2 * l + 1) ∧
      wedge (sFpPow m (2 * l)) = ((-1 : ℂ) ^ (l + 1)) • distU m (2 * l) ∧
      wedge (sFpPow m (2 * l + 1)) = ((-1 : ℂ) ^ l) • distT m (2 * l + 1) :=
  ⟨vee_fpPow_two_mul l, vee_fpPow_two_mul_add_one l, wedge_sFpPow_two_mul l,
    wedge_sFpPow_two_mul_add_one l⟩

/-- **[Bra24a, §10.2]**: `x⁻¹Fp x^{2ℓ} ∋ Fp x^{2ℓ−1}`, for every `ℓ ∈ ℤ`. -/
theorem fpPow_two_mul_sub_one_mem_divX (l : ℤ) :
    fpPow m (2 * l - 1) ∈ divX (fpPow m (2 * l)) := by
  rw [mem_divX, fpPow_two_mul, fpPow_two_mul_sub_one, map_smul, vecMulD_distU, sub_add_cancel,
    smul_neg, neg_smul, neg_neg]

/-- **[Bra24a, §10.2]**: `x⁻¹Fp x^{2ℓ+1} ∋ Fp x^{2ℓ}`, for every `ℓ ∈ ℤ` (the source's
restriction `2ℓ ≠ −m` marks the case where the source writes the class `[Fp x^{−m}]`, the next
statement). -/
theorem fpPow_two_mul_mem_divX (l : ℤ) : fpPow m (2 * l) ∈ divX (fpPow m (2 * l + 1)) := by
  rw [mem_divX, fpPow_two_mul, fpPow_two_mul_add_one, map_smul, vecMulD_distT]

/-- **[Bra24a, §10.2]**, `m` even: `x⁻¹Fp x^{−m+1} = [Fp x^{−m}] ∋ Fp x^{−m} + δc` for all `c`
(true for every `m`). -/
theorem fpPow_neg_add_deltaD_mem_divX (c : ComplexClifford m) :
    fpPow m (-(m : ℤ)) + rmulD c (deltaD m) ∈ divX (fpPow m (-(m : ℤ) + 1)) := by
  refine add_deltaD_mem_divX ?_ c
  rcases Int.even_or_odd (m : ℤ) with ⟨n, hn⟩ | ⟨n, hn⟩
  · have := fpPow_two_mul_mem_divX (m := m) (-n)
    rwa [show 2 * -n = -(m : ℤ) by omega] at this
  · have := fpPow_two_mul_sub_one_mem_divX (m := m) (-n)
    rwa [show 2 * -n - 1 = -(m : ℤ) by omega, show 2 * -n = -(m : ℤ) + 1 by omega] at this

/-! ## §10.3: `(ix)^λ` -/

variable (m) in
/-- **`(ix)^λ`** [Bra24a, Definition 14]: `(ix)^λ = ½(1 + e^{iπλ})T_λ + i½(1 − e^{iπλ})U_λ`. -/
def ixPow (s : ℂ) : CliffordDist m :=
  ((1 + Complex.exp (Real.pi * Complex.I * s)) / 2) • distT m s +
    (Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2)) • distU m s

theorem ixPow_of_even {n : ℤ} (hn : Even n) {s : ℂ} (hs : s = n) : ixPow m s = distT m s := by
  rw [ixPow, ClassicalAnalysis.exp_pi_mul_I_of_even hn hs]; module

theorem ixPow_of_odd {n : ℤ} (hn : Odd n) {s : ℂ} (hs : s = n) :
    ixPow m s = Complex.I • distU m s := by
  rw [ixPow, ClassicalAnalysis.exp_pi_mul_I_of_odd hn hs]; module

/-- **[Bra24a, Remark 10]**: `(ix)^{2ℓ} = T_{2ℓ} = (−1)^ℓ Fp x^{2ℓ}` and
`(ix)^{2ℓ+1} = iU_{2ℓ+1} = i(−1)^ℓ Fp x^{2ℓ+1}`, `ℓ ∈ ℤ`. -/
theorem ixPow_intCast (l : ℤ) :
    ixPow m (2 * l) = distT m (2 * l) ∧ distT m (2 * l) = ((-1 : ℂ) ^ l) • fpPow m (2 * l) ∧
      ixPow m (2 * l + 1) = Complex.I • distU m (2 * l + 1) ∧
      Complex.I • distU m (2 * l + 1) = Complex.I • ((-1 : ℂ) ^ l) • fpPow m (2 * l + 1) := by
  refine ⟨ixPow_of_even (even_two_mul l) (by push_cast; rfl), ?_,
    ixPow_of_odd (odd_two_mul_add_one l) (by push_cast; rfl), ?_⟩
  · rw [fpPow_two_mul, smul_smul, neg_one_zpow_mul_self, one_smul]
  · rw [fpPow_two_mul_add_one, smul_smul, smul_smul, mul_assoc, neg_one_zpow_mul_self,
      mul_one]

theorem odd_neg_sub_two_mul {l : ℕ} (hm : Odd m) : Odd (-(m : ℤ) - 2 * l) := by
  obtain ⟨k, hk⟩ := hm
  exact ⟨-(k : ℤ) - l - 1, by rw [hk]; push_cast; ring⟩

theorem even_neg_sub_two_mul {l : ℕ} (hm : Even m) : Even (-(m : ℤ) - 2 * l) := by
  obtain ⟨k, hk⟩ := hm
  exact ⟨-(k : ℤ) - l, by rw [hk]; push_cast; ring⟩

theorem even_neg_sub_two_mul_sub_one {l : ℕ} (hm : Odd m) : Even (-(m : ℤ) - 2 * l - 1) := by
  obtain ⟨k, hk⟩ := hm
  exact ⟨-(k : ℤ) - l - 1, by rw [hk]; push_cast; ring⟩

theorem odd_neg_sub_two_mul_sub_one {l : ℕ} (hm : Even m) : Odd (-(m : ℤ) - 2 * l - 1) := by
  obtain ⟨k, hk⟩ := hm
  exact ⟨-(k : ℤ) - l - 1, by rw [hk]; push_cast; ring⟩

/-- **[Bra24a, §10.3]**, `m` odd: `(ix)^{−m−2ℓ} = iU_{−m−2ℓ}` and `(ix)^{−m−2ℓ−1} = T_{−m−2ℓ−1}`. -/
theorem ixPow_odd_dim (hm : Odd m) (l : ℕ) :
    ixPow m (-(m : ℂ) - 2 * l) = Complex.I • distU m (-(m : ℂ) - 2 * l) ∧
      ixPow m (-(m : ℂ) - 2 * l - 1) = distT m (-(m : ℂ) - 2 * l - 1) :=
  ⟨ixPow_of_odd (odd_neg_sub_two_mul (l := l) hm) (by push_cast; ring),
    ixPow_of_even (even_neg_sub_two_mul_sub_one (l := l) hm) (by push_cast; ring)⟩

/-- **[Bra24a, §10.3]**, `m` even: `(ix)^{−m−2ℓ} = T_{−m−2ℓ}` and
`(ix)^{−m−2ℓ−1} = iU_{−m−2ℓ−1}`. -/
theorem ixPow_even_dim (hm : Even m) (l : ℕ) :
    ixPow m (-(m : ℂ) - 2 * l) = distT m (-(m : ℂ) - 2 * l) ∧
      ixPow m (-(m : ℂ) - 2 * l - 1) = Complex.I • distU m (-(m : ℂ) - 2 * l - 1) :=
  ⟨ixPow_of_even (even_neg_sub_two_mul (l := l) hm) (by push_cast; ring),
    ixPow_of_odd (odd_neg_sub_two_mul_sub_one (l := l) hm) (by push_cast; ring)⟩

/-- **[Bra24a, §10.3]**, holomorphy off the integers: the coefficients
`λ ↦ ½(1 + e^{iπλ})⟨T_λ, φ⟩` and `λ ↦ i½(1 − e^{iπλ})⟨U_λ, φ⟩ⱼ` of `(ix)^λ` are analytic at every
`λ ∉ ℤ`. -/
theorem analyticAt_ixPow_coeff {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) {z : ℂ} (hz : z ∉ Set.range (Int.cast : ℤ → ℂ)) :
    AnalyticAt ℂ (fun s => (1 + Complex.exp (Real.pi * Complex.I * s)) / 2 * radialFamilyT m s φ)
        z ∧
      ∀ j, AnalyticAt ℂ (fun s => Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) *
        radialFamilyU m j s φ) z := by
  have hT := analyticAt_radialFamilyT hφ hcs 0 hz
  simp only [Int.cast_zero, add_zero] at hT
  refine ⟨by fun_prop, fun j => ?_⟩
  have hU := analyticAt_radialFamilyU hφ hcs j 0 hz
  simp only [Int.cast_zero, add_zero] at hU
  fun_prop

/-- On the coefficient `½(1 + e^{iπλ})`, `∂T_λ = λU_{λ−1}` holds for `m` odd at every `λ`. -/
theorem smul_diracD_distT_ixPow {s : ℂ} (h : Odd m ∨ ∀ n : ℕ, s ≠ -(m : ℂ) + 1 - n) :
    ((1 + Complex.exp (Real.pi * Complex.I * s)) / 2) • diracD (distT m s) =
      ((1 + Complex.exp (Real.pi * Complex.I * s)) / 2) • (s • distU m (s - 1)) := by
  by_cases hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l
  · rw [diracD_distT hs]
  · push Not at hs
    obtain ⟨l, rfl⟩ := hs
    rcases h with hm | h
    · rw [ClassicalAnalysis.exp_pi_mul_I_of_odd (odd_neg_sub_two_mul (l := l) hm) (by push_cast; ring)]
      simp
    · exact absurd (by push_cast; ring) (h (2 * l + 1))

/-- On the coefficient `½(1 − e^{iπλ})`, `∂U_λ = −(λ + m − 1)T_{λ−1}` holds for `m` odd at
every `λ`. -/
theorem smul_diracD_distU_ixPow {s : ℂ} (h : Odd m ∨ ∀ n : ℕ, s ≠ -(m : ℂ) + 1 - n) :
    ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) • diracD (distU m s) =
      ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) • (-(s + m - 1) • distT m (s - 1)) := by
  by_cases hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1
  · rw [diracD_distU hs]
  · push Not at hs
    obtain ⟨l, rfl⟩ := hs
    rcases h with hm | h
    · obtain ⟨k, hk⟩ := hm
      rw [ClassicalAnalysis.exp_pi_mul_I_of_even (n := -(m : ℤ) - 2 * l + 1)
        ⟨-(k : ℤ) - l, by rw [hk]; push_cast; ring⟩
        (by push_cast; ring)]
      simp
    · exact absurd (by push_cast; ring) (h (2 * l))

/-- **[Bra24a, (105)]**: `∂(ix)^λ = ½(1 − e^{iπ(λ−1)})∂T_λ + i½(1 + e^{iπ(λ−1)})∂U_λ
= (−i)λ(ix)^{λ−1} − ½i(m − 1)(1 − e^{iπλ})T_{λ−1}`, for every `λ` if `m` is odd, and for
`λ ∉ {−m + 1, −m, −m − 1, …}` if `m` is even. -/
theorem diracD_ixPow {s : ℂ} (h : Odd m ∨ ∀ n : ℕ, s ≠ -(m : ℂ) + 1 - n) :
    diracD (ixPow m s) =
        ((1 - Complex.exp (Real.pi * Complex.I * (s - 1))) / 2) • diracD (distT m s) +
          (Complex.I * ((1 + Complex.exp (Real.pi * Complex.I * (s - 1))) / 2)) •
            diracD (distU m s) ∧
      diracD (ixPow m s) = (-Complex.I * s) • ixPow m (s - 1) -
        (Complex.I * (m - 1) * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2)) •
          distT m (s - 1) := by
  have h1 : diracD (ixPow m s) =
      ((1 - Complex.exp (Real.pi * Complex.I * (s - 1))) / 2) • diracD (distT m s) +
        (Complex.I * ((1 + Complex.exp (Real.pi * Complex.I * (s - 1))) / 2)) •
          diracD (distU m s) := by
    rw [ixPow, map_add, map_smul, map_smul, ClassicalAnalysis.exp_pi_mul_I_sub_one, sub_neg_eq_add,
      ← sub_eq_add_neg]
  refine ⟨h1, ?_⟩
  rw [h1, ClassicalAnalysis.exp_pi_mul_I_sub_one, sub_neg_eq_add, ← sub_eq_add_neg, smul_diracD_distT_ixPow h,
    mul_smul, smul_diracD_distU_ixPow h, ixPow, ClassicalAnalysis.exp_pi_mul_I_sub_one]
  match_scalars <;> first | ring1 | (ring_nf; simp only [Complex.I_sq]; ring1)

/-- On the coefficient `½(1 + e^{iπλ})`, `DT_λ ∋ (λ + m − 1)U_{λ−1}` holds for `m` odd at every
`λ`. -/
theorem smul_mem_signumDiracD_distT_ixPow {s : ℂ} (hm : 0 < m)
    (h : Odd m ∨ ∀ n : ℕ, s ≠ -(m : ℂ) + 1 - n) :
    ∃ A ∈ signumDiracD (distT m s), ((1 + Complex.exp (Real.pi * Complex.I * s)) / 2) • A =
      ((1 + Complex.exp (Real.pi * Complex.I * s)) / 2) • ((s + m - 1) • distU m (s - 1)) := by
  by_cases hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l
  · exact ⟨_, smul_distU_mem_signumDiracD_distT hs, rfl⟩
  · push Not at hs
    obtain ⟨l, rfl⟩ := hs
    rcases h with hm' | h
    · refine ⟨_, (dirac_distT_exceptional hm l).2.2.2, ?_⟩
      rw [ClassicalAnalysis.exp_pi_mul_I_of_odd (odd_neg_sub_two_mul (l := l) hm') (by push_cast; ring)]
      simp
    · exact absurd (by push_cast; ring) (h (2 * l + 1))

/-- On the coefficient `½(1 − e^{iπλ})`, `DU_λ ∋ −λT_{λ−1}` holds for `m` odd at every `λ`. -/
theorem smul_mem_signumDiracD_distU_ixPow {s : ℂ} (hm : 0 < m)
    (h : Odd m ∨ ∀ n : ℕ, s ≠ -(m : ℂ) + 1 - n) :
    ∃ B ∈ signumDiracD (distU m s), ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) • B =
      ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) • (-s • distT m (s - 1)) := by
  by_cases hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1
  · exact ⟨_, neg_smul_distT_mem_signumDiracD_distU hs, rfl⟩
  · push Not at hs
    obtain ⟨l, rfl⟩ := hs
    rcases h with hm' | h
    · obtain ⟨k, hk⟩ := hm'
      have he := ClassicalAnalysis.exp_pi_mul_I_of_even (n := -(m : ℤ) - 2 * l + 1)
        ⟨-(k : ℤ) - l, by rw [hk]; push_cast; ring⟩ (s := -(m : ℂ) - 2 * l + 1) (by push_cast; ring)
      rcases l with _ | l
      · rw [show -(m : ℂ) - 2 * ((0 : ℕ) : ℂ) + 1 = 1 - m by push_cast; ring] at he ⊢
        refine ⟨_, (dirac_distU_signumT_one_sub hm 0 0 0).2.2.2.1, ?_⟩
        rw [he]; simp
      · rw [show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) - 2 * l - 1 by push_cast; ring]
          at he ⊢
        refine ⟨_, (dirac_distU_exceptional hm l).2.2.2, ?_⟩
        rw [he]; simp
    · exact absurd (by push_cast; ring) (h (2 * l))

/-- **[Bra24a, (106)]**: `D(ix)^λ ∋ ½(1 + e^{iπλ})(λ + m − 1)U_{λ−1} − i½(1 − e^{iπλ})λT_{λ−1}`
(`D` on distributions is a class), for every `λ` if `m` is odd, and for
`λ ∉ {−m + 1, −m, −m − 1, …}` if `m` is even. -/
theorem mem_signumDiracD_ixPow {s : ℂ} (hm : 0 < m) (h : Odd m ∨ ∀ n : ℕ, s ≠ -(m : ℂ) + 1 - n) :
    ((1 + Complex.exp (Real.pi * Complex.I * s)) / 2 * (s + m - 1)) • distU m (s - 1) -
        (Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) * s) • distT m (s - 1) ∈
      signumDiracD (ixPow m s) := by
  obtain ⟨A, hA, hAe⟩ := smul_mem_signumDiracD_distT_ixPow hm h
  obtain ⟨B, hB, hBe⟩ := smul_mem_signumDiracD_distU_ixPow hm h
  have := smul_add_smul_mem_signumDiracD hA hB ((1 + Complex.exp (Real.pi * Complex.I * s)) / 2)
    (Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2))
  have e2 : (Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2)) • B =
      (Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2)) • (-s • distT m (s - 1)) := by
    rw [mul_smul, hBe, ← mul_smul]
  rw [hAe, e2] at this
  rw [ixPow]
  convert this using 1
  module

/-! ### The exceptional values of `λ` in (105), (106) -/

/-- Close a scalar sign goal: `ring`, or `grind` after splitting the powers of `−1`. -/
macro (name := negOnePowClose) "neg_one_pow_close" : tactic =>
  `(tactic| first | ring1 | (push_cast; ring1) |
    (push_cast; simp only [pow_add, pow_one]; grind))

theorem fpPow_eq_distT {k : ℤ} (hk : Even k) {s : ℂ} (hs : (k : ℂ) = s) {a : ℕ}
    (ha : k / 2 = -(a : ℤ)) : fpPow m k = ((-1 : ℂ) ^ a) • distT m s := by
  rw [fpPow_of_even hk hs, ha, neg_one_zpow_neg, zpow_natCast]

theorem fpPow_eq_distU {k : ℤ} (hk : Odd k) {s : ℂ} (hs : (k : ℂ) = s) {a : ℕ}
    (ha : k / 2 = -(a : ℤ)) : fpPow m k = ((-1 : ℂ) ^ a) • distU m s := by
  rw [fpPow_of_odd hk hs, ha, neg_one_zpow_neg, zpow_natCast]

theorem sFpPow_eq_signumT {k : ℤ} (hk : Even k) {s : ℂ} (hs : (k : ℂ) = s) {a : ℕ}
    (ha : k / 2 = -(a : ℤ)) : sFpPow m k = ((-1 : ℂ) ^ a) • signumT m s := by
  rw [sFpPow_of_even hk hs, ha, neg_one_zpow_neg, zpow_natCast]

theorem sFpPow_eq_signumU {k : ℤ} (hk : Odd k) {s : ℂ} (hs : (k : ℂ) = s) {a : ℕ}
    (ha : k / 2 = -(a : ℤ)) : sFpPow m k = ((-1 : ℂ) ^ a) • signumU m s := by
  rw [sFpPow_of_odd hk hs, ha, neg_one_zpow_neg, zpow_natCast]

/-- **[Bra24a, §10.3]**, `λ = −m + 1`, `m` odd: `(ix)^{−m+1} = T_{−m+1}`,
`∂(ix)^{−m+1} = (−m + 1)U_{−m}`, `∂Fp x^{−m+1} = (m − 1)Fp x^{−m}`, `D(ix)^{−m+1} = DT_{−m+1} ∋ 0`,
`D Fp x^{−m+1} ∋ 0`. -/
theorem ixPow_one_sub_of_odd {k : ℕ} (hk : m = 2 * k + 1) :
    ixPow m (1 - m) = distT m (1 - m) ∧
      diracD (ixPow m (1 - m)) = (-(m : ℂ) + 1) • distU m (-(m : ℂ)) ∧
      diracD (fpPow m (-(m : ℤ) + 1)) = ((m : ℂ) - 1) • fpPow m (-(m : ℤ)) ∧
      (0 : CliffordDist m) ∈ signumDiracD (ixPow m (1 - m)) ∧
      (0 : CliffordDist m) ∈ signumDiracD (fpPow m (-(m : ℤ) + 1)) := by
  have hs : ∀ l : ℕ, (1 - (m : ℂ)) ≠ -(m : ℂ) - 2 * l := fun l =>
    ClassicalAnalysis.ne_of_intCast_ne (a := 1 - m) (b := -(m : ℤ) - 2 * l) (by omega) (by push_cast; ring)
      (by push_cast; ring)
  have hix : ixPow m (1 - m) = distT m (1 - m) :=
    ixPow_of_even (n := 1 - (m : ℤ)) ⟨-(k : ℤ), by omega⟩ (by push_cast; ring)
  have hd : diracD (distT m (1 - m)) = (-(m : ℂ) + 1) • distU m (-(m : ℂ)) := by
    rw [diracD_distT hs, show (1 - (m : ℂ) - 1) = -(m : ℂ) by ring]; congr 1; ring
  have hF1 : fpPow m (-(m : ℤ) + 1) = ((-1 : ℂ) ^ k) • distT m (1 - m) :=
    fpPow_eq_distT ⟨-(k : ℤ), by omega⟩ (by push_cast; ring) (by omega)
  have hF2 : fpPow m (-(m : ℤ)) = ((-1 : ℂ) ^ (k + 1)) • distU m (-(m : ℂ)) :=
    fpPow_eq_distU ⟨-(k : ℤ) - 1, by omega⟩ (by push_cast; ring) (by omega)
  have hD : (0 : CliffordDist m) ∈ signumDiracD (distT m (1 - m)) := by
    have := smul_distU_mem_signumDiracD_distT hs
    rwa [show (1 - (m : ℂ) + m - 1) = 0 by ring, zero_smul] at this
  refine ⟨hix, by rw [hix, hd], ?_, by rw [hix]; exact hD, ?_⟩
  · rw [hF1, hF2, map_smul, hd, smul_smul, smul_smul]
    congr 1; neg_one_pow_close
  · rw [hF1]
    have := smul_mem_signumDiracD hD ((-1 : ℂ) ^ k)
    rwa [smul_zero] at this

/-- **[Bra24a, §10.3]**, `λ = −m + 1`, `m` even: `(ix)^{−m+1} = iU_{−m+1}`,
`∂(ix)^{−m+1} = i(−a_m)δ`, `∂Fp x^{−m+1} = (−1)^{m/2+1}a_mδ`,
`D(ix)^{−m+1} = iDU_{−m+1} ∋ i(m − 1)T_{−m} − ia_mδ`, and
`D Fp x^{−m+1} ∋ (m − 1)Fp x^{−m} + (−1)^{m/2+1}a_mδ` (the source's sign `(−1)^{−m/2+1}`). -/
theorem ixPow_one_sub_of_even {k : ℕ} (hk : m = 2 * k) (hm : 0 < m) :
    ixPow m (1 - m) = Complex.I • distU m (1 - m) ∧
      diracD (ixPow m (1 - m)) = Complex.I • (-((sphereArea m : ℝ) : ℂ) • deltaD m) ∧
      diracD (fpPow m (-(m : ℤ) + 1)) =
        ((-1 : ℂ) ^ (m / 2 + 1) * ((sphereArea m : ℝ) : ℂ)) • deltaD m ∧
      Complex.I • (((m : ℂ) - 1) • distT m (-(m : ℂ)) - ((sphereArea m : ℝ) : ℂ) • deltaD m) ∈
        signumDiracD (ixPow m (1 - m)) ∧
      ((m : ℂ) - 1) • fpPow m (-(m : ℤ)) +
          ((-1 : ℂ) ^ (m / 2 + 1) * ((sphereArea m : ℝ) : ℂ)) • deltaD m ∈
        signumDiracD (fpPow m (-(m : ℤ) + 1)) := by
  have hix : ixPow m (1 - m) = Complex.I • distU m (1 - m) :=
    ixPow_of_odd (n := 1 - (m : ℤ)) ⟨-(k : ℤ), by omega⟩ (by push_cast; ring)
  have hF1 : fpPow m (-(m : ℤ) + 1) = ((-1 : ℂ) ^ k) • distU m (1 - m) :=
    fpPow_eq_distU ⟨-(k : ℤ), by omega⟩ (by push_cast; ring) (by omega)
  have hF2 : fpPow m (-(m : ℤ)) = ((-1 : ℂ) ^ k) • distT m (-(m : ℂ)) :=
    fpPow_eq_distT ⟨-(k : ℤ), by omega⟩ (by push_cast; ring) (by omega)
  have hk2 : m / 2 = k := by omega
  have hD := (dirac_distU_signumT_one_sub hm 0 0
    (-((sphereArea m : ℝ) : ℂ) • (1 : ComplexClifford m))).2.2.2.1
  rw [rmulD_smul_one_eq_smul, neg_smul, ← sub_eq_add_neg] at hD
  refine ⟨hix, by rw [hix, map_smul, diracD_distU_one_sub], ?_, ?_, ?_⟩
  · rw [hF1, map_smul, diracD_distU_one_sub, smul_smul, hk2]
    congr 1; neg_one_pow_close
  · rw [hix]; exact smul_mem_signumDiracD hD _
  · rw [hF1]
    convert smul_mem_signumDiracD hD ((-1 : ℂ) ^ k) using 1
    rw [hF2, hk2]
    match_scalars <;> neg_one_pow_close

/-- **[Bra24a, §10.3]**, `λ = −m`, `m` odd: `(ix)^{−m} = iU_{−m}`, `∂(ix)^{−m} = iT_{−m−1}`,
`∂Fp x^{−m} = Fp x^{−m−1}`, `D(ix)^{−m} = iDU_{−m} ∋ imT_{−m−1}`, `D Fp x^{−m} ∋ m Fp x^{−m−1}`. -/
theorem ixPow_neg_of_odd {k : ℕ} (hk : m = 2 * k + 1) :
    ixPow m (-(m : ℂ)) = Complex.I • distU m (-(m : ℂ)) ∧
      diracD (ixPow m (-(m : ℂ))) = Complex.I • distT m (-(m : ℂ) - 1) ∧
      diracD (fpPow m (-(m : ℤ))) = fpPow m (-(m : ℤ) - 1) ∧
      Complex.I • ((m : ℂ) • distT m (-(m : ℂ) - 1)) ∈ signumDiracD (ixPow m (-(m : ℂ))) ∧
      (m : ℂ) • fpPow m (-(m : ℤ) - 1) ∈ signumDiracD (fpPow m (-(m : ℤ))) := by
  have hs : ∀ l : ℕ, -(m : ℂ) ≠ -(m : ℂ) - 2 * l + 1 := fun l =>
    ClassicalAnalysis.ne_of_intCast_ne (a := -(m : ℤ)) (b := -(m : ℤ) - 2 * l + 1) (by omega)
      (by push_cast; ring) (by push_cast; ring)
  have hix : ixPow m (-(m : ℂ)) = Complex.I • distU m (-(m : ℂ)) :=
    ixPow_of_odd (n := -(m : ℤ)) ⟨-(k : ℤ) - 1, by omega⟩ (by push_cast; ring)
  have hd : diracD (distU m (-(m : ℂ))) = distT m (-(m : ℂ) - 1) := by
    rw [diracD_distU hs, show -(-(m : ℂ) + m - 1) = 1 by ring, one_smul]
  have hD := neg_smul_distT_mem_signumDiracD_distU hs
  rw [neg_neg] at hD
  have hF1 : fpPow m (-(m : ℤ)) = ((-1 : ℂ) ^ (k + 1)) • distU m (-(m : ℂ)) :=
    fpPow_eq_distU ⟨-(k : ℤ) - 1, by omega⟩ (by push_cast; ring) (by omega)
  have hF2 : fpPow m (-(m : ℤ) - 1) = ((-1 : ℂ) ^ (k + 1)) • distT m (-(m : ℂ) - 1) :=
    fpPow_eq_distT ⟨-(k : ℤ) - 1, by omega⟩ (by push_cast; ring) (by omega)
  refine ⟨hix, by rw [hix, map_smul, hd], by rw [hF1, hF2, map_smul, hd], by
    rw [hix]; exact smul_mem_signumDiracD hD _, ?_⟩
  rw [hF1, hF2, smul_comm]
  exact smul_mem_signumDiracD hD _

/-- **[Bra24a, §10.3]**, `λ = −m`, `m` even: `(ix)^{−m} = T_{−m}`,
`∂(ix)^{−m} = (−m)U_{−m−1} − (1/m)a_m∂δ`, `∂Fp x^{−m} = m Fp x^{−m−1} + (−1)^{m/2+1}(1/m)a_m∂δ`,
`D(ix)^{−m} = DT_{−m} ∋ −U_{−m−1} − (1/m)a_m∂δ`, and
`D Fp x^{−m} ∋ Fp x^{−m−1} + (−1)^{m/2+1}(1/m)a_m∂δ` (the source's sign `(−1)^{−m/2+1}`). -/
theorem ixPow_neg_of_even {k : ℕ} (hk : m = 2 * k) (hm : 0 < m) :
    ixPow m (-(m : ℂ)) = distT m (-(m : ℂ)) ∧
      diracD (ixPow m (-(m : ℂ))) = -(m : ℂ) • distU m (-(m : ℂ) - 1) -
        ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∧
      diracD (fpPow m (-(m : ℤ))) = (m : ℂ) • fpPow m (-(m : ℤ) - 1) +
        ((-1 : ℂ) ^ (m / 2 + 1) * ((sphereArea m / m : ℝ) : ℂ)) • diracDeltaPow m 1 ∧
      -distU m (-(m : ℂ) - 1) - ((sphereArea m / m : ℝ) : ℂ) • diracDeltaPow m 1 ∈
        signumDiracD (ixPow m (-(m : ℂ))) ∧
      fpPow m (-(m : ℤ) - 1) +
          ((-1 : ℂ) ^ (m / 2 + 1) * ((sphereArea m / m : ℝ) : ℂ)) • diracDeltaPow m 1 ∈
        signumDiracD (fpPow m (-(m : ℤ))) := by
  have hix : ixPow m (-(m : ℂ)) = distT m (-(m : ℂ)) :=
    ixPow_of_even (n := -(m : ℤ)) ⟨-(k : ℤ), by omega⟩ (by push_cast; ring)
  have hF1 : fpPow m (-(m : ℤ)) = ((-1 : ℂ) ^ k) • distT m (-(m : ℂ)) :=
    fpPow_eq_distT ⟨-(k : ℤ), by omega⟩ (by push_cast; ring) (by omega)
  have hF2 : fpPow m (-(m : ℤ) - 1) = ((-1 : ℂ) ^ (k + 1)) • distU m (-(m : ℂ) - 1) :=
    fpPow_eq_distU ⟨-(k : ℤ) - 1, by omega⟩ (by push_cast; ring) (by omega)
  have hk2 : m / 2 = k := by omega
  obtain ⟨-, -, hd, hD⟩ := dirac_distT_neg hm
  refine ⟨hix, by rw [hix, hd], ?_, by rw [hix]; exact hD, ?_⟩
  · rw [hF1, hF2, map_smul, hd, hk2]
    match_scalars <;> neg_one_pow_close
  · rw [hF1]
    convert smul_mem_signumDiracD hD ((-1 : ℂ) ^ k) using 1
    rw [hF2, hk2]
    match_scalars <;> neg_one_pow_close

/-- **[Bra24a, §10.3]**, `λ = −m − 2ℓ`, `m` odd: `(ix)^{−m−2ℓ} = iU_{−m−2ℓ}`,
`∂(ix)^{−m−2ℓ} = i(2ℓ + 1)T_{−m−2ℓ−1}`, `∂Fp x^{−m−2ℓ} = (2ℓ + 1)Fp x^{−m−2ℓ−1}`,
`D(ix)^{−m−2ℓ} = iDU_{−m−2ℓ} ∋ i(m + 2ℓ)T_{−m−2ℓ−1}`, `D Fp x^{−m−2ℓ} ∋ (m + 2ℓ)Fp x^{−m−2ℓ−1}`. -/
theorem ixPow_exceptional_of_odd {k : ℕ} (hk : m = 2 * k + 1) (l : ℕ) :
    ixPow m (-(m : ℂ) - 2 * l) = Complex.I • distU m (-(m : ℂ) - 2 * l) ∧
      diracD (ixPow m (-(m : ℂ) - 2 * l)) =
        Complex.I • ((2 * (l : ℂ) + 1) • distT m (-(m : ℂ) - 2 * l - 1)) ∧
      diracD (fpPow m (-(m : ℤ) - 2 * l)) = (2 * (l : ℂ) + 1) • fpPow m (-(m : ℤ) - 2 * l - 1) ∧
      Complex.I • (((m : ℂ) + 2 * l) • distT m (-(m : ℂ) - 2 * l - 1)) ∈
        signumDiracD (ixPow m (-(m : ℂ) - 2 * l)) ∧
      ((m : ℂ) + 2 * l) • fpPow m (-(m : ℤ) - 2 * l - 1) ∈
        signumDiracD (fpPow m (-(m : ℤ) - 2 * l)) := by
  have hs : ∀ l' : ℕ, -(m : ℂ) - 2 * l ≠ -(m : ℂ) - 2 * l' + 1 := fun l' =>
    ClassicalAnalysis.ne_of_intCast_ne (a := -(m : ℤ) - 2 * l) (b := -(m : ℤ) - 2 * l' + 1) (by omega)
      (by push_cast; ring) (by push_cast; ring)
  have hix := (ixPow_odd_dim (⟨k, hk⟩ : Odd m) l).1
  have hd : diracD (distU m (-(m : ℂ) - 2 * l)) =
      (2 * (l : ℂ) + 1) • distT m (-(m : ℂ) - 2 * l - 1) := by
    rw [diracD_distU hs]; congr 1; ring
  have hD := neg_smul_distT_mem_signumDiracD_distU hs
  rw [show -(-(m : ℂ) - 2 * l) = (m : ℂ) + 2 * l by ring] at hD
  have hF1 : fpPow m (-(m : ℤ) - 2 * l) = ((-1 : ℂ) ^ (k + l + 1)) • distU m (-(m : ℂ) - 2 * l) :=
    fpPow_eq_distU ⟨-(k : ℤ) - l - 1, by omega⟩ (by push_cast; ring) (by omega)
  have hF2 : fpPow m (-(m : ℤ) - 2 * l - 1) =
      ((-1 : ℂ) ^ (k + l + 1)) • distT m (-(m : ℂ) - 2 * l - 1) :=
    fpPow_eq_distT ⟨-(k : ℤ) - l - 1, by omega⟩ (by push_cast; ring) (by omega)
  refine ⟨hix, by rw [hix, map_smul, hd], by rw [hF1, hF2, map_smul, hd, smul_comm], by
    rw [hix]; exact smul_mem_signumDiracD hD _, ?_⟩
  rw [hF1, hF2, smul_comm]
  exact smul_mem_signumDiracD hD _

/-- **[Bra24a, §10.3]**, `λ = −m − 2ℓ`, `m` even: `(ix)^{−m−2ℓ} = T_{−m−2ℓ}`,
`∂(ix)^{−m−2ℓ} = (−m − 2ℓ)U_{−m−2ℓ−1} + (−1)^{ℓ+1}a_m/C(m, ℓ) ∂^{2ℓ+1}δ`,
`∂Fp x^{−m−2ℓ} = (m + 2ℓ)Fp x^{−m−2ℓ−1} + (−1)^{m/2+1}a_m/C(m, ℓ) ∂^{2ℓ+1}δ`,
`D(ix)^{−m−2ℓ} = DT_{−m−2ℓ} ∋ −(2ℓ + 1)U_{−m−2ℓ−1} + (−1)^{ℓ+1}a_m/C(m, ℓ) ∂^{2ℓ+1}δ`, and
`D Fp x^{−m−2ℓ} ∋ (2ℓ + 1)Fp x^{−m−2ℓ−1} + (−1)^{m/2+1}a_m/C(m, ℓ) ∂^{2ℓ+1}δ` (the source's sign
`(−1)^{−m/2+1}`). -/
theorem ixPow_exceptional_of_even {k : ℕ} (hk : m = 2 * k) (hm : 0 < m) (l : ℕ) :
    ixPow m (-(m : ℂ) - 2 * l) = distT m (-(m : ℂ) - 2 * l) ∧
      diracD (ixPow m (-(m : ℂ) - 2 * l)) =
        -((m : ℂ) + 2 * l) • distU m (-(m : ℂ) - 2 * l - 1) +
          (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • diracDeltaPow m (2 * l + 1) ∧
      diracD (fpPow m (-(m : ℤ) - 2 * l)) = ((m : ℂ) + 2 * l) • fpPow m (-(m : ℤ) - 2 * l - 1) +
        ((-1 : ℂ) ^ (m / 2 + 1) * ((sphereArea m / cmlCoeff m l : ℝ) : ℂ)) •
          diracDeltaPow m (2 * l + 1) ∧
      -(2 * (l : ℂ) + 1) • distU m (-(m : ℂ) - 2 * l - 1) +
          (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) • diracDeltaPow m (2 * l + 1) ∈
        signumDiracD (ixPow m (-(m : ℂ) - 2 * l)) ∧
      (2 * (l : ℂ) + 1) • fpPow m (-(m : ℤ) - 2 * l - 1) +
          ((-1 : ℂ) ^ (m / 2 + 1) * ((sphereArea m / cmlCoeff m l : ℝ) : ℂ)) •
            diracDeltaPow m (2 * l + 1) ∈
        signumDiracD (fpPow m (-(m : ℤ) - 2 * l)) := by
  have hix := (ixPow_even_dim (⟨k, by omega⟩ : Even m) l).1
  have hF1 : fpPow m (-(m : ℤ) - 2 * l) = ((-1 : ℂ) ^ (k + l)) • distT m (-(m : ℂ) - 2 * l) :=
    fpPow_eq_distT ⟨-(k : ℤ) - l, by omega⟩ (by push_cast; ring) (by omega)
  have hF2 : fpPow m (-(m : ℤ) - 2 * l - 1) =
      ((-1 : ℂ) ^ (k + l + 1)) • distU m (-(m : ℂ) - 2 * l - 1) :=
    fpPow_eq_distU ⟨-(k : ℤ) - l - 1, by omega⟩ (by push_cast; ring) (by omega)
  have hk2 : m / 2 = k := by omega
  have hσ : ((-1 : ℂ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
  obtain ⟨-, -, hd, hD⟩ := dirac_distT_exceptional hm l
  refine ⟨hix, by rw [hix, hd], ?_, by rw [hix]; exact hD, ?_⟩
  · rw [hF1, hF2, map_smul, hd, hk2]
    match_scalars <;> neg_one_pow_close
  · rw [hF1]
    convert smul_mem_signumDiracD hD ((-1 : ℂ) ^ (k + l)) using 1
    rw [hF2, hk2]
    match_scalars <;> neg_one_pow_close

/-- **[Bra24a, §10.3]**, `λ = −m − 2ℓ − 1`, `m` odd: `(ix)^{−m−2ℓ−1} = T_{−m−2ℓ−1}`,
`∂(ix)^{−m−2ℓ−1} = −(m + 2ℓ + 1)U_{−m−2ℓ−2}`, `∂Fp x^{−m−2ℓ−1} = (m + 2ℓ + 1)Fp x^{−m−2ℓ−2}`,
`D(ix)^{−m−2ℓ−1} = DT_{−m−2ℓ−1} ∋ −(2ℓ + 2)U_{−m−2ℓ−2}`,
`D Fp x^{−m−2ℓ−1} ∋ (2ℓ + 2)Fp x^{−m−2ℓ−2}`. -/
theorem ixPow_exceptional_sub_one_of_odd {k : ℕ} (hk : m = 2 * k + 1) (l : ℕ) :
    ixPow m (-(m : ℂ) - 2 * l - 1) = distT m (-(m : ℂ) - 2 * l - 1) ∧
      diracD (ixPow m (-(m : ℂ) - 2 * l - 1)) =
        -((m : ℂ) + 2 * l + 1) • distU m (-(m : ℂ) - 2 * l - 2) ∧
      diracD (fpPow m (-(m : ℤ) - 2 * l - 1)) =
        ((m : ℂ) + 2 * l + 1) • fpPow m (-(m : ℤ) - 2 * l - 2) ∧
      -(2 * (l : ℂ) + 2) • distU m (-(m : ℂ) - 2 * l - 2) ∈
        signumDiracD (ixPow m (-(m : ℂ) - 2 * l - 1)) ∧
      (2 * (l : ℂ) + 2) • fpPow m (-(m : ℤ) - 2 * l - 2) ∈
        signumDiracD (fpPow m (-(m : ℤ) - 2 * l - 1)) := by
  have hs : ∀ l' : ℕ, -(m : ℂ) - 2 * l - 1 ≠ -(m : ℂ) - 2 * l' := fun l' =>
    ClassicalAnalysis.ne_of_intCast_ne (a := -(m : ℤ) - 2 * l - 1) (b := -(m : ℤ) - 2 * l') (by omega)
      (by push_cast; ring) (by push_cast; ring)
  have hix := (ixPow_odd_dim (⟨k, hk⟩ : Odd m) l).2
  have hd : diracD (distT m (-(m : ℂ) - 2 * l - 1)) =
      -((m : ℂ) + 2 * l + 1) • distU m (-(m : ℂ) - 2 * l - 2) := by
    rw [diracD_distT hs, show -(m : ℂ) - 2 * l - 1 - 1 = -(m : ℂ) - 2 * l - 2 by ring]
    congr 1; ring
  have hD := smul_distU_mem_signumDiracD_distT hs
  rw [show -(m : ℂ) - 2 * l - 1 + m - 1 = -(2 * (l : ℂ) + 2) by ring,
    show -(m : ℂ) - 2 * l - 1 - 1 = -(m : ℂ) - 2 * l - 2 by ring] at hD
  have hF1 : fpPow m (-(m : ℤ) - 2 * l - 1) =
      ((-1 : ℂ) ^ (k + l + 1)) • distT m (-(m : ℂ) - 2 * l - 1) :=
    fpPow_eq_distT ⟨-(k : ℤ) - l - 1, by omega⟩ (by push_cast; ring) (by omega)
  have hF2 : fpPow m (-(m : ℤ) - 2 * l - 2) =
      ((-1 : ℂ) ^ (k + l + 2)) • distU m (-(m : ℂ) - 2 * l - 2) :=
    fpPow_eq_distU ⟨-(k : ℤ) - l - 2, by omega⟩ (by push_cast; ring) (by omega)
  refine ⟨hix, by rw [hix, hd], ?_, by rw [hix]; exact hD, ?_⟩
  · rw [hF1, hF2, map_smul, hd]
    match_scalars; neg_one_pow_close
  · rw [hF1]
    convert smul_mem_signumDiracD hD ((-1 : ℂ) ^ (k + l + 1)) using 1
    rw [hF2]
    match_scalars; neg_one_pow_close

/-- **[Bra24a, §10.3]**, `λ = −m − 2ℓ − 1`, `m` even: `(ix)^{−m−2ℓ−1} = iU_{−m−2ℓ−1}`,
`∂(ix)^{−m−2ℓ−1} = i(2ℓ + 2)T_{−m−2ℓ−2} + i(−1)^ℓ(m + 2ℓ + 2)/C(m, ℓ + 1) a_m∂^{2ℓ+2}δ`,
`∂Fp x^{−m−2ℓ−1} = (2ℓ + 2)Fp x^{−m−2ℓ−2} + (−1)^{m/2+1}(m + 2ℓ + 2)/C(m, ℓ + 1) a_m∂^{2ℓ+2}δ`,
`D(ix)^{−m−2ℓ−1} = iDU_{−m−2ℓ−1} ∋ i(m + 2ℓ + 1)T_{−m−2ℓ−2} + i(−1)^ℓ(m + 2ℓ + 2)/C(m, ℓ + 1)
a_m∂^{2ℓ+2}δ`, and `D Fp x^{−m−2ℓ−1} ∋ (m + 2ℓ + 1)Fp x^{−m−2ℓ−2} +
(−1)^{m/2+1}(m + 2ℓ + 2)/C(m, ℓ + 1) a_m∂^{2ℓ+2}δ` (the source's sign `(−1)^{−m/2−1}`). -/
theorem ixPow_exceptional_sub_one_of_even {k : ℕ} (hk : m = 2 * k) (hm : 0 < m) (l : ℕ) :
    ixPow m (-(m : ℂ) - 2 * l - 1) = Complex.I • distU m (-(m : ℂ) - 2 * l - 1) ∧
      diracD (ixPow m (-(m : ℂ) - 2 * l - 1)) =
        Complex.I • ((2 * (l : ℂ) + 2) • distT m (-(m : ℂ) - 2 * l - 2) +
          (((-1) ^ l * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
            diracDeltaPow m (2 * l + 2)) ∧
      diracD (fpPow m (-(m : ℤ) - 2 * l - 1)) =
        (2 * (l : ℂ) + 2) • fpPow m (-(m : ℤ) - 2 * l - 2) +
          ((-1 : ℂ) ^ (m / 2 + 1) *
            (((m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ)) •
            diracDeltaPow m (2 * l + 2) ∧
      Complex.I • (((m : ℂ) + 2 * l + 1) • distT m (-(m : ℂ) - 2 * l - 2) +
          (((-1) ^ l * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
            diracDeltaPow m (2 * l + 2)) ∈
        signumDiracD (ixPow m (-(m : ℂ) - 2 * l - 1)) ∧
      ((m : ℂ) + 2 * l + 1) • fpPow m (-(m : ℤ) - 2 * l - 2) +
          ((-1 : ℂ) ^ (m / 2 + 1) *
            (((m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ)) •
            diracDeltaPow m (2 * l + 2) ∈
        signumDiracD (fpPow m (-(m : ℤ) - 2 * l - 1)) := by
  have hix := (ixPow_even_dim (⟨k, by omega⟩ : Even m) l).2
  have hF1 : fpPow m (-(m : ℤ) - 2 * l - 1) =
      ((-1 : ℂ) ^ (k + l + 1)) • distU m (-(m : ℂ) - 2 * l - 1) :=
    fpPow_eq_distU ⟨-(k : ℤ) - l - 1, by omega⟩ (by push_cast; ring) (by omega)
  have hF2 : fpPow m (-(m : ℤ) - 2 * l - 2) =
      ((-1 : ℂ) ^ (k + l + 1)) • distT m (-(m : ℂ) - 2 * l - 2) :=
    fpPow_eq_distT ⟨-(k : ℤ) - l - 1, by omega⟩ (by push_cast; ring) (by omega)
  have hk2 : m / 2 = k := by omega
  have hσ : ((-1 : ℂ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
  obtain ⟨-, -, hd, hD⟩ := dirac_distU_exceptional hm l
  refine ⟨hix, by rw [hix, map_smul, hd], ?_, by rw [hix]; exact smul_mem_signumDiracD hD _, ?_⟩
  · rw [hF1, hF2, map_smul, hd, hk2]
    match_scalars <;> neg_one_pow_close
  · rw [hF1]
    convert smul_mem_signumDiracD hD ((-1 : ℂ) ^ (k + l + 1)) using 1
    rw [hF2, hk2]
    match_scalars <;> neg_one_pow_close

/-! ## §10.4: `ˢ(ix)^λ` -/

variable (m) in
/-- **`ˢ(ix)^λ`** [Bra24a, Definition 15]: `ˢ(ix)^λ = ½(1 + e^{iπλ})ˢT_λ + i½(1 − e^{iπλ})ˢU_λ`. -/
def sIxPow (s : ℂ) : CliffordSignum m :=
  ((1 + Complex.exp (Real.pi * Complex.I * s)) / 2) • signumT m s +
    (Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2)) • signumU m s

theorem sIxPow_of_even {n : ℤ} (hn : Even n) {s : ℂ} (hs : s = n) : sIxPow m s = signumT m s := by
  rw [sIxPow, ClassicalAnalysis.exp_pi_mul_I_of_even hn hs]; module

theorem sIxPow_of_odd {n : ℤ} (hn : Odd n) {s : ℂ} (hs : s = n) :
    sIxPow m s = Complex.I • signumU m s := by
  rw [sIxPow, ClassicalAnalysis.exp_pi_mul_I_of_odd hn hs]; module

/-- **[Bra24a, Remark 11]**: `ˢ(ix)^{2ℓ} = ˢT_{2ℓ} = (−1)^ℓ Fp ˢx^{2ℓ}` and
`ˢ(ix)^{2ℓ+1} = iˢU_{2ℓ+1} = i(−1)^ℓ Fp ˢx^{2ℓ+1}`, `ℓ ∈ ℤ`. -/
theorem sIxPow_intCast (l : ℤ) :
    sIxPow m (2 * l) = signumT m (2 * l) ∧ signumT m (2 * l) = ((-1 : ℂ) ^ l) • sFpPow m (2 * l) ∧
      sIxPow m (2 * l + 1) = Complex.I • signumU m (2 * l + 1) ∧
      Complex.I • signumU m (2 * l + 1) = Complex.I • ((-1 : ℂ) ^ l) • sFpPow m (2 * l + 1) := by
  refine ⟨sIxPow_of_even (even_two_mul l) (by push_cast; rfl), ?_,
    sIxPow_of_odd (odd_two_mul_add_one l) (by push_cast; rfl), ?_⟩
  · rw [sFpPow_two_mul, smul_smul, neg_one_zpow_mul_self, one_smul]
  · rw [sFpPow_two_mul_add_one, smul_smul, smul_smul, mul_assoc, neg_one_zpow_mul_self,
      mul_one]

/-- **[Bra24a, §10.4]**, `m` even: `ˢ(ix)^{−m−2ℓ} = ˢT_{−m−2ℓ}` and
`ˢ(ix)^{−m−2ℓ−1} = iˢU_{−m−2ℓ−1}`. -/
theorem sIxPow_even_dim (hm : Even m) (l : ℕ) :
    sIxPow m (-(m : ℂ) - 2 * l) = signumT m (-(m : ℂ) - 2 * l) ∧
      sIxPow m (-(m : ℂ) - 2 * l - 1) = Complex.I • signumU m (-(m : ℂ) - 2 * l - 1) :=
  ⟨sIxPow_of_even (even_neg_sub_two_mul (l := l) hm) (by push_cast; ring),
    sIxPow_of_odd (odd_neg_sub_two_mul_sub_one (l := l) hm) (by push_cast; ring)⟩

/-- **[Bra24a, §10.4]**, `m` odd: `ˢ(ix)^{−m−2ℓ} = iˢU_{−m−2ℓ}` and
`ˢ(ix)^{−m−2ℓ−1} = ˢT_{−m−2ℓ−1}`. -/
theorem sIxPow_odd_dim (hm : Odd m) (l : ℕ) :
    sIxPow m (-(m : ℂ) - 2 * l) = Complex.I • signumU m (-(m : ℂ) - 2 * l) ∧
      sIxPow m (-(m : ℂ) - 2 * l - 1) = signumT m (-(m : ℂ) - 2 * l - 1) :=
  ⟨sIxPow_of_odd (odd_neg_sub_two_mul (l := l) hm) (by push_cast; ring),
    sIxPow_of_even (even_neg_sub_two_mul_sub_one (l := l) hm) (by push_cast; ring)⟩

/-- On `½(1 + e^{iπλ})`, `DˢT_λ = (λ + m − 1)ˢU_{λ−1}` holds for `m` even at every `λ`. -/
theorem smul_sDirac_signumT_sIxPow {s : ℂ} (h : Even m ∨ ∀ n : ℕ, s ≠ -(m : ℂ) + 1 - n) :
    ((1 + Complex.exp (Real.pi * Complex.I * s)) / 2) • sDirac (signumT m s) =
      ((1 + Complex.exp (Real.pi * Complex.I * s)) / 2) • ((s + m - 1) • signumU m (s - 1)) := by
  by_cases hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1
  · rw [sDirac_signumT hs]
  · push Not at hs
    obtain ⟨l, rfl⟩ := hs
    rcases h with ⟨k, hk⟩ | h
    · rw [ClassicalAnalysis.exp_pi_mul_I_of_odd (n := -(m : ℤ) - 2 * l + 1) ⟨-(k : ℤ) - l, by omega⟩
        (by push_cast; ring)]
      simp
    · exact absurd (by push_cast; ring) (h (2 * l))

/-- On `½(1 − e^{iπλ})`, `DˢU_λ = −λˢT_{λ−1}` holds for `m` even at every `λ`. -/
theorem smul_sDirac_signumU_sIxPow {s : ℂ} (h : Even m ∨ ∀ n : ℕ, s ≠ -(m : ℂ) + 1 - n) :
    ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) • sDirac (signumU m s) =
      ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) • (-s • signumT m (s - 1)) := by
  by_cases hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l
  · rw [sDirac_signumU hs]
  · push Not at hs
    obtain ⟨l, rfl⟩ := hs
    rcases h with hm | h
    · rw [ClassicalAnalysis.exp_pi_mul_I_of_even (even_neg_sub_two_mul (l := l) hm) (by push_cast; ring)]
      simp
    · exact absurd (by push_cast; ring) (h (2 * l + 1))

/-- **[Bra24a, (108)]**: `Dˢ(ix)^λ = ½(1 + e^{iπλ})(λ + m − 1)ˢU_{λ−1} − i½(1 − e^{iπλ})λˢT_{λ−1}`,
for every `λ` if `m` is even, and for `λ ∉ {−m + 1, −m, −m − 1, …}` if `m` is odd. -/
theorem sDirac_sIxPow {s : ℂ} (h : Even m ∨ ∀ n : ℕ, s ≠ -(m : ℂ) + 1 - n) :
    sDirac (sIxPow m s) =
      ((1 + Complex.exp (Real.pi * Complex.I * s)) / 2 * (s + m - 1)) • signumU m (s - 1) -
        (Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) * s) •
          signumT m (s - 1) := by
  rw [sIxPow, map_add, map_smul, map_smul, smul_sDirac_signumT_sIxPow h, mul_smul,
    smul_sDirac_signumU_sIxPow h]
  module

/-- On `½(1 + e^{iπλ})`, `∂ˢT_λ ∋ λˢU_{λ−1}` holds for `m` even at every `λ`. -/
theorem smul_mem_sDiracClass_signumT_sIxPow {s : ℂ} (hm : 0 < m)
    (h : Even m ∨ ∀ n : ℕ, s ≠ -(m : ℂ) + 1 - n) :
    ∃ A ∈ sDiracClass (signumT m s), ((1 + Complex.exp (Real.pi * Complex.I * s)) / 2) • A =
      ((1 + Complex.exp (Real.pi * Complex.I * s)) / 2) • (s • signumU m (s - 1)) := by
  by_cases hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1
  · exact ⟨_, (dirac_signumT hs).2.2.2, rfl⟩
  · push Not at hs
    obtain ⟨l, rfl⟩ := hs
    rcases h with ⟨k, hk⟩ | h
    · have he := ClassicalAnalysis.exp_pi_mul_I_of_odd (n := -(m : ℤ) - 2 * l + 1) ⟨-(k : ℤ) - l, by omega⟩
        (s := -(m : ℂ) - 2 * l + 1) (by push_cast; ring)
      rcases l with _ | l
      · rw [show -(m : ℂ) - 2 * ((0 : ℕ) : ℂ) + 1 = 1 - m by push_cast; ring] at he ⊢
        refine ⟨_, (dirac_distU_signumT_one_sub hm 0 0 0).2.2.2.2.2.2.2, ?_⟩
        rw [he]; simp
      · rw [show -(m : ℂ) - 2 * ((l + 1 : ℕ) : ℂ) + 1 = -(m : ℂ) - 2 * l - 1 by push_cast; ring]
          at he ⊢
        refine ⟨_, (dirac_signumT_exceptional hm l).2.2.2, ?_⟩
        rw [he]; simp
    · exact absurd (by push_cast; ring) (h (2 * l))

/-- On `½(1 − e^{iπλ})`, `∂ˢU_λ ∋ −(λ + m − 1)ˢT_{λ−1}` holds for `m` even at every `λ`. -/
theorem smul_mem_sDiracClass_signumU_sIxPow {s : ℂ} (hm : 0 < m)
    (h : Even m ∨ ∀ n : ℕ, s ≠ -(m : ℂ) + 1 - n) :
    ∃ B ∈ sDiracClass (signumU m s), ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) • B =
      ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) • (-(s + m - 1) • signumT m (s - 1)) := by
  by_cases hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l
  · exact ⟨_, (dirac_signumU hs).2.2.2, rfl⟩
  · push Not at hs
    obtain ⟨l, rfl⟩ := hs
    rcases h with hm' | h
    · refine ⟨_, (dirac_signumU_exceptional hm l).2.2.2, ?_⟩
      rw [ClassicalAnalysis.exp_pi_mul_I_of_even (even_neg_sub_two_mul (l := l) hm') (by push_cast; ring)]
      simp
    · exact absurd (by push_cast; ring) (h (2 * l + 1))

/-- **[Bra24a, (107)]**: `∂ˢ(ix)^λ ∋ ½(1 + e^{iπλ})λˢU_{λ−1} − i½(1 − e^{iπλ})(λ + m − 1)ˢT_{λ−1}`
(`∂` on signumdistributions is a class), for every `λ` if `m` is even, and for
`λ ∉ {−m + 1, −m, −m − 1, …}` if `m` is odd. -/
theorem mem_sDiracClass_sIxPow {s : ℂ} (hm : 0 < m)
    (h : Even m ∨ ∀ n : ℕ, s ≠ -(m : ℂ) + 1 - n) :
    ((1 + Complex.exp (Real.pi * Complex.I * s)) / 2 * s) • signumU m (s - 1) -
        (Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2) * (s + m - 1)) •
          signumT m (s - 1) ∈
      sDiracClass (sIxPow m s) := by
  obtain ⟨A, hA, hAe⟩ := smul_mem_sDiracClass_signumT_sIxPow hm h
  obtain ⟨B, hB, hBe⟩ := smul_mem_sDiracClass_signumU_sIxPow hm h
  have := smul_add_smul_mem_sDiracClass hA hB ((1 + Complex.exp (Real.pi * Complex.I * s)) / 2)
    (Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2))
  have e2 : (Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2)) • B =
      (Complex.I * ((1 - Complex.exp (Real.pi * Complex.I * s)) / 2)) •
        (-(s + m - 1) • signumT m (s - 1)) := by
    rw [mul_smul, hBe, ← mul_smul]
  rw [hAe, e2] at this
  rw [sIxPow]
  convert this using 1
  module

/-! ### The exceptional values of `λ` in (107), (108) -/

/-- **[Bra24a, §10.4]**, `λ = −m + 1`, `m` even: `ˢ(ix)^{−m+1} = iˢU_{−m+1}`,
`∂ˢ(ix)^{−m+1} = i∂ˢU_{−m+1} ∋ 0`, `∂Fp ˢx^{−m+1} ∋ 0`, `Dˢ(ix)^{−m+1} = i(m − 1)ˢT_{−m}`,
`D Fp ˢx^{−m+1} = (m − 1)Fp ˢx^{−m}`. -/
theorem sIxPow_one_sub_of_even {k : ℕ} (hk : m = 2 * k) :
    sIxPow m (1 - m) = Complex.I • signumU m (1 - m) ∧
      (0 : CliffordSignum m) ∈ sDiracClass (sIxPow m (1 - m)) ∧
      (0 : CliffordSignum m) ∈ sDiracClass (sFpPow m (-(m : ℤ) + 1)) ∧
      sDirac (sIxPow m (1 - m)) = Complex.I • (((m : ℂ) - 1) • signumT m (-(m : ℂ))) ∧
      sDirac (sFpPow m (-(m : ℤ) + 1)) = ((m : ℂ) - 1) • sFpPow m (-(m : ℤ)) := by
  have hs : ∀ l : ℕ, (1 - (m : ℂ)) ≠ -(m : ℂ) - 2 * l := fun l =>
    ClassicalAnalysis.ne_of_intCast_ne (a := 1 - m) (b := -(m : ℤ) - 2 * l) (by omega) (by push_cast; ring)
      (by push_cast; ring)
  have hix : sIxPow m (1 - m) = Complex.I • signumU m (1 - m) :=
    sIxPow_of_odd (n := 1 - (m : ℤ)) ⟨-(k : ℤ), by omega⟩ (by push_cast; ring)
  have hF1 : sFpPow m (-(m : ℤ) + 1) = ((-1 : ℂ) ^ k) • signumU m (1 - m) :=
    sFpPow_eq_signumU ⟨-(k : ℤ), by omega⟩ (by push_cast; ring) (by omega)
  have hF2 : sFpPow m (-(m : ℤ)) = ((-1 : ℂ) ^ k) • signumT m (-(m : ℂ)) :=
    sFpPow_eq_signumT ⟨-(k : ℤ), by omega⟩ (by push_cast; ring) (by omega)
  have hD : (0 : CliffordSignum m) ∈ sDiracClass (signumU m (1 - m)) := by
    have := (dirac_signumU hs).2.2.2
    rwa [show -(1 - (m : ℂ) + m - 1) = 0 by ring, zero_smul] at this
  have hd : sDirac (signumU m (1 - m)) = ((m : ℂ) - 1) • signumT m (-(m : ℂ)) := by
    rw [sDirac_signumU hs, show (1 - (m : ℂ) - 1) = -(m : ℂ) by ring]; congr 1; ring
  refine ⟨hix, ?_, ?_, by rw [hix, map_smul, hd], by rw [hF1, hF2, map_smul, hd, smul_comm]⟩
  · rw [hix]; have := smul_mem_sDiracClass hD Complex.I; rwa [smul_zero] at this
  · rw [hF1]; have := smul_mem_sDiracClass hD ((-1 : ℂ) ^ k); rwa [smul_zero] at this

/-- **[Bra24a, §10.4]**, `λ = −m + 1`, `m` odd: `ˢ(ix)^{−m+1} = ˢT_{−m+1}`,
`∂ˢ(ix)^{−m+1} ∋ −(m − 1)ˢU_{−m} + a_mωδ`, `∂Fp ˢx^{−m+1} ∋ (m − 1)Fp ˢx^{−m} +
(−1)^{(m−1)/2}a_mωδ`, `Dˢ(ix)^{−m+1} = a_mωδ`, `D Fp ˢx^{−m+1} = (−1)^{(m−1)/2}a_mωδ` (the
source's sign `(−1)^{(−m+1)/2}`). -/
theorem sIxPow_one_sub_of_odd {k : ℕ} (hk : m = 2 * k + 1) :
    sIxPow m (1 - m) = signumT m (1 - m) ∧
      -((m : ℂ) - 1) • signumU m (-(m : ℂ)) + ((sphereArea m : ℝ) : ℂ) • omegaD (deltaD m) ∈
        sDiracClass (sIxPow m (1 - m)) ∧
      ((m : ℂ) - 1) • sFpPow m (-(m : ℤ)) +
          ((-1 : ℂ) ^ ((m - 1) / 2) * ((sphereArea m : ℝ) : ℂ)) • omegaD (deltaD m) ∈
        sDiracClass (sFpPow m (-(m : ℤ) + 1)) ∧
      sDirac (sIxPow m (1 - m)) = ((sphereArea m : ℝ) : ℂ) • omegaD (deltaD m) ∧
      sDirac (sFpPow m (-(m : ℤ) + 1)) =
        ((-1 : ℂ) ^ ((m - 1) / 2) * ((sphereArea m : ℝ) : ℂ)) • omegaD (deltaD m) := by
  have hm : 0 < m := by omega
  have hix : sIxPow m (1 - m) = signumT m (1 - m) :=
    sIxPow_of_even (n := 1 - (m : ℤ)) ⟨-(k : ℤ), by omega⟩ (by push_cast; ring)
  have hF1 : sFpPow m (-(m : ℤ) + 1) = ((-1 : ℂ) ^ k) • signumT m (1 - m) :=
    sFpPow_eq_signumT ⟨-(k : ℤ), by omega⟩ (by push_cast; ring) (by omega)
  have hF2 : sFpPow m (-(m : ℤ)) = ((-1 : ℂ) ^ (k + 1)) • signumU m (-(m : ℂ)) :=
    sFpPow_eq_signumU ⟨-(k : ℤ) - 1, by omega⟩ (by push_cast; ring) (by omega)
  have hk2 : (m - 1) / 2 = k := by omega
  have hD := (dirac_distU_signumT_one_sub hm 0 0
    (-((sphereArea m : ℝ) : ℂ) • (1 : ComplexClifford m))).2.2.2.2.2.2.2
  rw [rmulD_smul_one_eq_smul, omegaD, map_smul, ← omegaD] at hD
  replace hD : -((m : ℂ) - 1) • signumU m (-(m : ℂ)) +
      ((sphereArea m : ℝ) : ℂ) • omegaD (deltaD m) ∈ sDiracClass (signumT m (1 - m)) := by
    convert hD using 1; module
  refine ⟨hix, by rw [hix]; exact hD, ?_, by rw [hix, sDirac_signumT_one_sub], ?_⟩
  · rw [hF1]
    convert smul_mem_sDiracClass hD ((-1 : ℂ) ^ k) using 1
    rw [hF2, hk2]
    match_scalars <;> neg_one_pow_close
  · rw [hF1, map_smul, sDirac_signumT_one_sub, hk2, smul_smul]

/-- **[Bra24a, §10.4]**, `λ = −m`, `m` even: `ˢ(ix)^{−m} = ˢT_{−m}`, `∂ˢ(ix)^{−m} ∋ −mˢU_{−m−1}`,
`∂Fp ˢx^{−m} ∋ m Fp ˢx^{−m−1}`, `Dˢ(ix)^{−m} = −ˢU_{−m−1}`, `D Fp ˢx^{−m} = Fp ˢx^{−m−1}`. -/
theorem sIxPow_neg_of_even {k : ℕ} (hk : m = 2 * k) :
    sIxPow m (-(m : ℂ)) = signumT m (-(m : ℂ)) ∧
      -(m : ℂ) • signumU m (-(m : ℂ) - 1) ∈ sDiracClass (sIxPow m (-(m : ℂ))) ∧
      (m : ℂ) • sFpPow m (-(m : ℤ) - 1) ∈ sDiracClass (sFpPow m (-(m : ℤ))) ∧
      sDirac (sIxPow m (-(m : ℂ))) = -signumU m (-(m : ℂ) - 1) ∧
      sDirac (sFpPow m (-(m : ℤ))) = sFpPow m (-(m : ℤ) - 1) := by
  have hs : ∀ l : ℕ, -(m : ℂ) ≠ -(m : ℂ) - 2 * l + 1 := fun l =>
    ClassicalAnalysis.ne_of_intCast_ne (a := -(m : ℤ)) (b := -(m : ℤ) - 2 * l + 1) (by omega)
      (by push_cast; ring) (by push_cast; ring)
  have hix : sIxPow m (-(m : ℂ)) = signumT m (-(m : ℂ)) :=
    sIxPow_of_even (n := -(m : ℤ)) ⟨-(k : ℤ), by omega⟩ (by push_cast; ring)
  have hF1 : sFpPow m (-(m : ℤ)) = ((-1 : ℂ) ^ k) • signumT m (-(m : ℂ)) :=
    sFpPow_eq_signumT ⟨-(k : ℤ), by omega⟩ (by push_cast; ring) (by omega)
  have hF2 : sFpPow m (-(m : ℤ) - 1) = ((-1 : ℂ) ^ (k + 1)) • signumU m (-(m : ℂ) - 1) :=
    sFpPow_eq_signumU ⟨-(k : ℤ) - 1, by omega⟩ (by push_cast; ring) (by omega)
  have hD := (dirac_signumT hs).2.2.2
  have hd : sDirac (signumT m (-(m : ℂ))) = -signumU m (-(m : ℂ) - 1) := by
    rw [sDirac_signumT hs, show -(m : ℂ) + m - 1 = -1 by ring, neg_one_smul]
  refine ⟨hix, by rw [hix]; exact hD, ?_, by rw [hix, hd], ?_⟩
  · rw [hF1]
    convert smul_mem_sDiracClass hD ((-1 : ℂ) ^ k) using 1
    rw [hF2]
    match_scalars; neg_one_pow_close
  · rw [hF1, hF2, map_smul, hd]
    match_scalars; neg_one_pow_close

/-- **[Bra24a, §10.4]**, `λ = −m`, `m` odd: `ˢ(ix)^{−m} = iˢU_{−m}`,
`∂ˢ(ix)^{−m} ∋ iˢT_{−m−1} − i(1/m)a_mω∂δ`, `∂Fp ˢx^{−m} ∋ Fp ˢx^{−m−1} +
(−1)^{(m−1)/2}(1/m)a_mω∂δ`, `Dˢ(ix)^{−m} = i(mˢT_{−m−1} − (1/m)a_mω∂δ)`, and
`D Fp ˢx^{−m} = m Fp ˢx^{−m−1} + (−1)^{(m−1)/2}(1/m)a_mω∂δ` (the source's sign
`(−1)^{(−m+1)/2}`). -/
theorem sIxPow_neg_of_odd {k : ℕ} (hk : m = 2 * k + 1) :
    sIxPow m (-(m : ℂ)) = Complex.I • signumU m (-(m : ℂ)) ∧
      Complex.I • (signumT m (-(m : ℂ) - 1) -
          ((sphereArea m / m : ℝ) : ℂ) • omegaD (diracDeltaPow m 1)) ∈
        sDiracClass (sIxPow m (-(m : ℂ))) ∧
      sFpPow m (-(m : ℤ) - 1) + ((-1 : ℂ) ^ ((m - 1) / 2) * ((sphereArea m / m : ℝ) : ℂ)) •
          omegaD (diracDeltaPow m 1) ∈ sDiracClass (sFpPow m (-(m : ℤ))) ∧
      sDirac (sIxPow m (-(m : ℂ))) = Complex.I • ((m : ℂ) • signumT m (-(m : ℂ) - 1) -
          ((sphereArea m / m : ℝ) : ℂ) • omegaD (diracDeltaPow m 1)) ∧
      sDirac (sFpPow m (-(m : ℤ))) = (m : ℂ) • sFpPow m (-(m : ℤ) - 1) +
        ((-1 : ℂ) ^ ((m - 1) / 2) * ((sphereArea m / m : ℝ) : ℂ)) •
          omegaD (diracDeltaPow m 1) := by
  have hm : 0 < m := by omega
  have hix : sIxPow m (-(m : ℂ)) = Complex.I • signumU m (-(m : ℂ)) :=
    sIxPow_of_odd (n := -(m : ℤ)) ⟨-(k : ℤ) - 1, by omega⟩ (by push_cast; ring)
  have hF1 : sFpPow m (-(m : ℤ)) = ((-1 : ℂ) ^ (k + 1)) • signumU m (-(m : ℂ)) :=
    sFpPow_eq_signumU ⟨-(k : ℤ) - 1, by omega⟩ (by push_cast; ring) (by omega)
  have hF2 : sFpPow m (-(m : ℤ) - 1) = ((-1 : ℂ) ^ (k + 1)) • signumT m (-(m : ℂ) - 1) :=
    sFpPow_eq_signumT ⟨-(k : ℤ) - 1, by omega⟩ (by push_cast; ring) (by omega)
  have hk2 : (m - 1) / 2 = k := by omega
  obtain ⟨-, -, hd, hD⟩ := dirac_signumU_neg hm
  rw [radialDerivDelta, smul_neg, ← sub_eq_add_neg] at hd hD
  refine ⟨hix, by rw [hix]; exact smul_mem_sDiracClass hD _, ?_, by rw [hix, map_smul, hd], ?_⟩
  · rw [hF1]
    convert smul_mem_sDiracClass hD ((-1 : ℂ) ^ (k + 1)) using 1
    rw [hF2, hk2]
    match_scalars <;> neg_one_pow_close
  · rw [hF1, hF2, map_smul, hd, hk2]
    match_scalars <;> neg_one_pow_close

/-- **[Bra24a, §10.4]**, `λ = −m − 2ℓ`, `m` even: `ˢ(ix)^{−m−2ℓ} = ˢT_{−m−2ℓ}`,
`∂ˢ(ix)^{−m−2ℓ} ∋ (−m − 2ℓ)ˢU_{−m−2ℓ−1}`, `∂Fp ˢx^{−m−2ℓ} ∋ (m + 2ℓ)Fp ˢx^{−m−2ℓ−1}`,
`Dˢ(ix)^{−m−2ℓ} = −(2ℓ + 1)ˢU_{−m−2ℓ−1}`, `D Fp ˢx^{−m−2ℓ} = (2ℓ + 1)Fp ˢx^{−m−2ℓ−1}`. -/
theorem sIxPow_exceptional_of_even {k : ℕ} (hk : m = 2 * k) (l : ℕ) :
    sIxPow m (-(m : ℂ) - 2 * l) = signumT m (-(m : ℂ) - 2 * l) ∧
      (-(m : ℂ) - 2 * l) • signumU m (-(m : ℂ) - 2 * l - 1) ∈
        sDiracClass (sIxPow m (-(m : ℂ) - 2 * l)) ∧
      ((m : ℂ) + 2 * l) • sFpPow m (-(m : ℤ) - 2 * l - 1) ∈
        sDiracClass (sFpPow m (-(m : ℤ) - 2 * l)) ∧
      sDirac (sIxPow m (-(m : ℂ) - 2 * l)) =
        -(2 * (l : ℂ) + 1) • signumU m (-(m : ℂ) - 2 * l - 1) ∧
      sDirac (sFpPow m (-(m : ℤ) - 2 * l)) =
        (2 * (l : ℂ) + 1) • sFpPow m (-(m : ℤ) - 2 * l - 1) := by
  have hs : ∀ l' : ℕ, -(m : ℂ) - 2 * l ≠ -(m : ℂ) - 2 * l' + 1 := fun l' =>
    ClassicalAnalysis.ne_of_intCast_ne (a := -(m : ℤ) - 2 * l) (b := -(m : ℤ) - 2 * l' + 1) (by omega)
      (by push_cast; ring) (by push_cast; ring)
  have hix := (sIxPow_even_dim (⟨k, by omega⟩ : Even m) l).1
  have hF1 : sFpPow m (-(m : ℤ) - 2 * l) =
      ((-1 : ℂ) ^ (k + l)) • signumT m (-(m : ℂ) - 2 * l) :=
    sFpPow_eq_signumT ⟨-(k : ℤ) - l, by omega⟩ (by push_cast; ring) (by omega)
  have hF2 : sFpPow m (-(m : ℤ) - 2 * l - 1) =
      ((-1 : ℂ) ^ (k + l + 1)) • signumU m (-(m : ℂ) - 2 * l - 1) :=
    sFpPow_eq_signumU ⟨-(k : ℤ) - l - 1, by omega⟩ (by push_cast; ring) (by omega)
  have hD := (dirac_signumT hs).2.2.2
  have hd : sDirac (signumT m (-(m : ℂ) - 2 * l)) =
      -(2 * (l : ℂ) + 1) • signumU m (-(m : ℂ) - 2 * l - 1) := by
    rw [sDirac_signumT hs]; congr 1; ring
  refine ⟨hix, by rw [hix]; exact hD, ?_, by rw [hix, hd], ?_⟩
  · rw [hF1]
    convert smul_mem_sDiracClass hD ((-1 : ℂ) ^ (k + l)) using 1
    rw [hF2]
    match_scalars; neg_one_pow_close
  · rw [hF1, hF2, map_smul, hd]
    match_scalars; neg_one_pow_close

/-- **[Bra24a, §10.4]**, `λ = −m − 2ℓ`, `m` odd: `ˢ(ix)^{−m−2ℓ} = iˢU_{−m−2ℓ}`,
`∂ˢ(ix)^{−m−2ℓ} ∋ i((2ℓ + 1)ˢT_{−m−2ℓ−1} + (−1)^{ℓ+1}a_m/C(m, ℓ) ω∂^{2ℓ+1}δ)`,
`∂Fp ˢx^{−m−2ℓ} ∋ (2ℓ + 1)Fp ˢx^{−m−2ℓ−1} + (−1)^{(m−1)/2}a_m/C(m, ℓ) ω∂^{2ℓ+1}δ`,
`Dˢ(ix)^{−m−2ℓ} = i((m + 2ℓ)ˢT_{−m−2ℓ−1} + (−1)^{ℓ+1}a_m/C(m, ℓ) ω∂^{2ℓ+1}δ)`, and
`D Fp ˢx^{−m−2ℓ} = (m + 2ℓ)Fp ˢx^{−m−2ℓ−1} + (−1)^{(m−1)/2}a_m/C(m, ℓ) ω∂^{2ℓ+1}δ` (the source's
sign `(−1)^{(−m+1)/2}`). -/
theorem sIxPow_exceptional_of_odd {k : ℕ} (hk : m = 2 * k + 1) (l : ℕ) :
    sIxPow m (-(m : ℂ) - 2 * l) = Complex.I • signumU m (-(m : ℂ) - 2 * l) ∧
      Complex.I • ((2 * (l : ℂ) + 1) • signumT m (-(m : ℂ) - 2 * l - 1) +
          (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
            omegaD (diracDeltaPow m (2 * l + 1))) ∈
        sDiracClass (sIxPow m (-(m : ℂ) - 2 * l)) ∧
      (2 * (l : ℂ) + 1) • sFpPow m (-(m : ℤ) - 2 * l - 1) +
          ((-1 : ℂ) ^ ((m - 1) / 2) * ((sphereArea m / cmlCoeff m l : ℝ) : ℂ)) •
            omegaD (diracDeltaPow m (2 * l + 1)) ∈
        sDiracClass (sFpPow m (-(m : ℤ) - 2 * l)) ∧
      sDirac (sIxPow m (-(m : ℂ) - 2 * l)) =
        Complex.I • (((m : ℂ) + 2 * l) • signumT m (-(m : ℂ) - 2 * l - 1) +
          (((-1) ^ (l + 1) * sphereArea m / cmlCoeff m l : ℝ) : ℂ) •
            omegaD (diracDeltaPow m (2 * l + 1))) ∧
      sDirac (sFpPow m (-(m : ℤ) - 2 * l)) =
        ((m : ℂ) + 2 * l) • sFpPow m (-(m : ℤ) - 2 * l - 1) +
          ((-1 : ℂ) ^ ((m - 1) / 2) * ((sphereArea m / cmlCoeff m l : ℝ) : ℂ)) •
            omegaD (diracDeltaPow m (2 * l + 1)) := by
  have hm : 0 < m := by omega
  have hix := (sIxPow_odd_dim (⟨k, hk⟩ : Odd m) l).1
  have hF1 : sFpPow m (-(m : ℤ) - 2 * l) =
      ((-1 : ℂ) ^ (k + l + 1)) • signumU m (-(m : ℂ) - 2 * l) :=
    sFpPow_eq_signumU ⟨-(k : ℤ) - l - 1, by omega⟩ (by push_cast; ring) (by omega)
  have hF2 : sFpPow m (-(m : ℤ) - 2 * l - 1) =
      ((-1 : ℂ) ^ (k + l + 1)) • signumT m (-(m : ℂ) - 2 * l - 1) :=
    sFpPow_eq_signumT ⟨-(k : ℤ) - l - 1, by omega⟩ (by push_cast; ring) (by omega)
  have hk2 : (m - 1) / 2 = k := by omega
  have hσ : ((-1 : ℂ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
  obtain ⟨-, -, hd, hD⟩ := dirac_signumU_exceptional hm l
  refine ⟨hix, by rw [hix]; exact smul_mem_sDiracClass hD _, ?_, by rw [hix, map_smul, hd], ?_⟩
  · rw [hF1]
    convert smul_mem_sDiracClass hD ((-1 : ℂ) ^ (k + l + 1)) using 1
    rw [hF2, hk2]
    match_scalars <;> neg_one_pow_close
  · rw [hF1, hF2, map_smul, hd, hk2]
    match_scalars <;> neg_one_pow_close

/-- **[Bra24a, §10.4]**, `λ = −m − 2ℓ − 1`, `m` even: `ˢ(ix)^{−m−2ℓ−1} = iˢU_{−m−2ℓ−1}`,
`∂ˢ(ix)^{−m−2ℓ−1} ∋ i(2ℓ + 2)ˢT_{−m−2ℓ−2}`, `∂Fp ˢx^{−m−2ℓ−1} ∋ (2ℓ + 2)Fp ˢx^{−m−2ℓ−2}` (the
source prints `Fp x^{−m−2ℓ−2}`), `Dˢ(ix)^{−m−2ℓ−1} = i(m + 2ℓ + 1)ˢT_{−m−2ℓ−2}`, and
`D Fp ˢx^{−m−2ℓ−1} = (m + 2ℓ + 1)Fp ˢx^{−m−2ℓ−2}`. -/
theorem sIxPow_exceptional_sub_one_of_even {k : ℕ} (hk : m = 2 * k) (l : ℕ) :
    sIxPow m (-(m : ℂ) - 2 * l - 1) = Complex.I • signumU m (-(m : ℂ) - 2 * l - 1) ∧
      Complex.I • ((2 * (l : ℂ) + 2) • signumT m (-(m : ℂ) - 2 * l - 2)) ∈
        sDiracClass (sIxPow m (-(m : ℂ) - 2 * l - 1)) ∧
      (2 * (l : ℂ) + 2) • sFpPow m (-(m : ℤ) - 2 * l - 2) ∈
        sDiracClass (sFpPow m (-(m : ℤ) - 2 * l - 1)) ∧
      sDirac (sIxPow m (-(m : ℂ) - 2 * l - 1)) =
        Complex.I • (((m : ℂ) + 2 * l + 1) • signumT m (-(m : ℂ) - 2 * l - 2)) ∧
      sDirac (sFpPow m (-(m : ℤ) - 2 * l - 1)) =
        ((m : ℂ) + 2 * l + 1) • sFpPow m (-(m : ℤ) - 2 * l - 2) := by
  have hs : ∀ l' : ℕ, -(m : ℂ) - 2 * l - 1 ≠ -(m : ℂ) - 2 * l' := fun l' =>
    ClassicalAnalysis.ne_of_intCast_ne (a := -(m : ℤ) - 2 * l - 1) (b := -(m : ℤ) - 2 * l') (by omega)
      (by push_cast; ring) (by push_cast; ring)
  have hix := (sIxPow_even_dim (⟨k, by omega⟩ : Even m) l).2
  have hF1 : sFpPow m (-(m : ℤ) - 2 * l - 1) =
      ((-1 : ℂ) ^ (k + l + 1)) • signumU m (-(m : ℂ) - 2 * l - 1) :=
    sFpPow_eq_signumU ⟨-(k : ℤ) - l - 1, by omega⟩ (by push_cast; ring) (by omega)
  have hF2 : sFpPow m (-(m : ℤ) - 2 * l - 2) =
      ((-1 : ℂ) ^ (k + l + 1)) • signumT m (-(m : ℂ) - 2 * l - 2) :=
    sFpPow_eq_signumT ⟨-(k : ℤ) - l - 1, by omega⟩ (by push_cast; ring) (by omega)
  have hD := (dirac_signumU hs).2.2.2
  rw [show -(-(m : ℂ) - 2 * l - 1 + m - 1) = 2 * (l : ℂ) + 2 by ring,
    show -(m : ℂ) - 2 * l - 1 - 1 = -(m : ℂ) - 2 * l - 2 by ring] at hD
  have hd : sDirac (signumU m (-(m : ℂ) - 2 * l - 1)) =
      ((m : ℂ) + 2 * l + 1) • signumT m (-(m : ℂ) - 2 * l - 2) := by
    rw [sDirac_signumU hs, show -(m : ℂ) - 2 * l - 1 - 1 = -(m : ℂ) - 2 * l - 2 by ring]
    congr 1; ring
  refine ⟨hix, by rw [hix]; exact smul_mem_sDiracClass hD _, ?_, by rw [hix, map_smul, hd], ?_⟩
  · rw [hF1, hF2, smul_comm]
    exact smul_mem_sDiracClass hD _
  · rw [hF1, hF2, map_smul, hd, smul_comm]

/-- **[Bra24a, §10.4]**, `λ = −m − 2ℓ − 1`, `m` odd: `ˢ(ix)^{−m−2ℓ−1} = ˢT_{−m−2ℓ−1}`,
`∂ˢ(ix)^{−m−2ℓ−1} ∋ −(m + 2ℓ + 1)ˢU_{−m−2ℓ−2} + (−1)^{ℓ+1}(m + 2ℓ + 2)/C(m, ℓ + 1)
a_mω∂^{2ℓ+2}δ`, `∂Fp ˢx^{−m−2ℓ−1} ∋ (m + 2ℓ + 1)Fp ˢx^{−m−2ℓ−2} + (−1)^{(m−1)/2}(m + 2ℓ + 2)/
C(m, ℓ + 1) a_mω∂^{2ℓ+2}δ`, `Dˢ(ix)^{−m−2ℓ−1} = −(2ℓ + 2)ˢU_{−m−2ℓ−2} + (−1)^{ℓ+1}(m + 2ℓ + 2)/
C(m, ℓ + 1) a_mω∂^{2ℓ+2}δ`, and `D Fp ˢx^{−m−2ℓ−1} = (2ℓ + 2)Fp ˢx^{−m−2ℓ−2} +
(−1)^{(m−1)/2}(m + 2ℓ + 2)/C(m, ℓ + 1) a_mω∂^{2ℓ+2}δ` (the source's sign `(−1)^{(−m+1)/2}`). -/
theorem sIxPow_exceptional_sub_one_of_odd {k : ℕ} (hk : m = 2 * k + 1) (l : ℕ) :
    sIxPow m (-(m : ℂ) - 2 * l - 1) = signumT m (-(m : ℂ) - 2 * l - 1) ∧
      -((m : ℂ) + 2 * l + 1) • signumU m (-(m : ℂ) - 2 * l - 2) +
          (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
            omegaD (diracDeltaPow m (2 * l + 2)) ∈
        sDiracClass (sIxPow m (-(m : ℂ) - 2 * l - 1)) ∧
      ((m : ℂ) + 2 * l + 1) • sFpPow m (-(m : ℤ) - 2 * l - 2) +
          ((-1 : ℂ) ^ ((m - 1) / 2) *
            (((m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ)) •
            omegaD (diracDeltaPow m (2 * l + 2)) ∈
        sDiracClass (sFpPow m (-(m : ℤ) - 2 * l - 1)) ∧
      sDirac (sIxPow m (-(m : ℂ) - 2 * l - 1)) =
        -(2 * (l : ℂ) + 2) • signumU m (-(m : ℂ) - 2 * l - 2) +
          (((-1) ^ (l + 1) * (m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ) •
            omegaD (diracDeltaPow m (2 * l + 2)) ∧
      sDirac (sFpPow m (-(m : ℤ) - 2 * l - 1)) =
        (2 * (l : ℂ) + 2) • sFpPow m (-(m : ℤ) - 2 * l - 2) +
          ((-1 : ℂ) ^ ((m - 1) / 2) *
            (((m + 2 * l + 2) * sphereArea m / cmlCoeff m (l + 1) : ℝ) : ℂ)) •
            omegaD (diracDeltaPow m (2 * l + 2)) := by
  have hm : 0 < m := by omega
  have hix := (sIxPow_odd_dim (⟨k, hk⟩ : Odd m) l).2
  have hF1 : sFpPow m (-(m : ℤ) - 2 * l - 1) =
      ((-1 : ℂ) ^ (k + l + 1)) • signumT m (-(m : ℂ) - 2 * l - 1) :=
    sFpPow_eq_signumT ⟨-(k : ℤ) - l - 1, by omega⟩ (by push_cast; ring) (by omega)
  have hF2 : sFpPow m (-(m : ℤ) - 2 * l - 2) =
      ((-1 : ℂ) ^ (k + l + 2)) • signumU m (-(m : ℂ) - 2 * l - 2) :=
    sFpPow_eq_signumU ⟨-(k : ℤ) - l - 2, by omega⟩ (by push_cast; ring) (by omega)
  have hk2 : (m - 1) / 2 = k := by omega
  have hσ : ((-1 : ℂ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
  obtain ⟨-, -, hd, hD⟩ := dirac_signumT_exceptional hm l
  refine ⟨hix, by rw [hix]; exact hD, ?_, by rw [hix, hd], ?_⟩
  · rw [hF1]
    convert smul_mem_sDiracClass hD ((-1 : ℂ) ^ (k + l + 1)) using 1
    rw [hF2, hk2]
    match_scalars <;> neg_one_pow_close
  · rw [hF1, hF2, map_smul, hd, hk2]
    match_scalars <;> neg_one_pow_close

end CliffordAnalysis
