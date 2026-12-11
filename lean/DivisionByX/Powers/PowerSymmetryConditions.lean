/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.PointSupportClasses
import DivisionByX.Kernel.PredicateClosure
import DivisionByX.Powers.NullSolutions
import DivisionByX.Uniqueness.SymmetryConditions

/-!
# Uniqueness with a symmetry condition for powers

Theorem 5.9 for `xⁿ` and `r^{2n}`. Multiplication by `r²` commutes with the angular momenta and
with `Γ` (`angMomD_normSqMulD`, `gammaD_normSqMulD`), so it keeps radial and signum-radial
distributions radial and signum-radial (`IsRadialD.normSqMulD_iterate`,
`IsSignumRadialD.normSqMulD_iterate`), and it raises the degree by two. A radial (signum-radial)
homogeneous null-solution `D` of `r^{2n}` therefore gives, through `r^{2(n−1)}D`, one of `r²`,
which by Theorem 5.9 at `T = 0` has degree `−m` (`−m − 1`); by induction:

* `eq_zero_of_normSqMulD_iterate_of_isRadialD`, `eq_zero_of_normSqMulD_iterate_of_isSignumRadialD`
  — a continuous radial (signum-radial) null-solution of `r^{2n}` homogeneous of degree `μ` is
  `0` unless `μ = −m − 2l` (`μ = −m − 1 − 2l`) for some `l < n`;
* for `xⁿ`, `x^{2p} = (−1)^p r^{2p}` (`vecMulD_iterate_two_mul`,
  `normSqMulD_iterate_eq_zero_of_vecMulD_iterate`), and for odd `n` the last factor `x` has no
  signum-radial null-solution: `eq_zero_of_vecMulD_iterate_of_isRadialD` (degrees `−m − 2l`,
  `2l < n`), `eq_zero_of_vecMulD_iterate_of_isSignumRadialD` (degrees `−m − 1 − 2l`, `2l + 2 ≤ n`);
* `subsingleton_vecMulD_iterate_isRadialD`, `subsingleton_vecMulD_iterate_isSignumRadialD`,
  `subsingleton_normSqMulD_iterate_isRadialD`, `subsingleton_normSqMulD_iterate_isSignumRadialD`
  — hence for every
  `T`, at most one continuous radial (signum-radial) homogeneous solution off these degrees;
* `subsingleton_vecMulD_iterate_isRadialD_iff`, `subsingleton_vecMulD_iterate_isSignumRadialD_iff`,
  `subsingleton_normSqMulD_iterate_isRadialD_iff`,
  `subsingleton_normSqMulD_iterate_isSignumRadialD_iff` — and the
  excluded degrees are sharp: `∂^{2l}δ` is radial, `∂^{2l+1}δ` signum-radial, and
  `xᵏ∂ʲδ = 0` for `k > j` (`vecMulD_iterate_diracDeltaPow_eq_zero`,
  `normSqMulD_iterate_diracDeltaPow_eq_zero`), with `∂ʲδ ≠ 0` (`diracDeltaPow_ne_zero`), so at each
  excluded degree `T = 0` has two solutions.
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis

variable {m : ℕ}

/-! ## `r²` commutes with the angular operators -/

private theorem angMomD_normSqMulD (j k : Fin m) (T : CliffordDist m) :
    angMomD j k (normSqMulD T) = normSqMulD (angMomD j k T) := by
  rw [normSqMulD_apply, normSqMulD_apply, map_sum]
  simp only [angMomD_coordMulD, map_add, map_sub, apply_ite (coordMulD _), map_zero,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  rw [coordMulD_comm k j, coordMulD_comm j k]
  abel

theorem lmulD_normSqMulD (a : ComplexClifford m) (T : CliffordDist m) :
    lmulD a (normSqMulD T) = normSqMulD (lmulD a T) := by
  rw [normSqMulD_apply, normSqMulD_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lmulD_coordMulD, lmulD_coordMulD]

private theorem gammaD_normSqMulD (T : CliffordDist m) :
    gammaD (normSqMulD T) = normSqMulD (gammaD T) := by
  rw [gammaD_apply, gammaD_apply, map_neg, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [angMomD_normSqMulD, lmulD_normSqMulD]

private theorem _root_.CliffordAnalysis.IsRadialD.normSqMulD {T : CliffordDist m}
    (h : IsRadialD T) :
    IsRadialD (normSqMulD T) := fun j k => by rw [angMomD_normSqMulD, h j k, map_zero]

private theorem _root_.CliffordAnalysis.IsSignumRadialD.normSqMulD {T : CliffordDist m}
    (h : IsSignumRadialD T) : IsSignumRadialD (normSqMulD T) := by
  rw [IsSignumRadialD, gammaD_normSqMulD, h, map_smul]

private theorem _root_.CliffordAnalysis.IsRadialD.normSqMulD_iterate {T : CliffordDist m}
    (h : IsRadialD T) (n : ℕ) : IsRadialD (normSqMulD^[n] T) :=
  Function.Iterate.rec (motive := IsRadialD) (f := ⇑normSqMulD) h (fun _ h => h.normSqMulD) n

private theorem _root_.CliffordAnalysis.IsSignumRadialD.normSqMulD_iterate {T : CliffordDist m}
    (h : IsSignumRadialD T) (n : ℕ) : IsSignumRadialD (normSqMulD^[n] T) :=
  Function.Iterate.rec (motive := IsSignumRadialD) (f := ⇑normSqMulD) h (fun _ h => h.normSqMulD) n

/-- **`x^{2p} = (−1)^p r^{2p}`**. -/
private theorem vecMulD_iterate_two_mul (p : ℕ) (S : CliffordDist m) :
    vecMulD^[2 * p] S = ((-1 : ℂ) ^ p) • normSqMulD^[p] S := by
  rw [normSqMulD_iterate_eq, smul_smul, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_smul]

/-! ## `r^{2n}` -/

/-- **Radial homogeneous null-solutions of `r^{2n}`** (`m ≥ 2`): only in the degrees `−m − 2l`,
`l < n`. -/
private theorem eq_zero_of_normSqMulD_iterate_of_isRadialD (hm : 2 ≤ m) (n : ℕ) {D : CliffordDist m}
    {μ : ℂ} (hμ : ∀ l : ℕ, l < n → μ ≠ -(m : ℂ) - 2 * l) (hc : IsContinuousD D)
    (hr : normSqMulD^[n] D = 0) (hrad : IsRadialD D) (hh : IsHomogeneousD μ D) : D = 0 := by
  induction n with
  | zero => simpa using hr
  | succ n ih =>
    refine ih (fun l hl => hμ l (by omega)) ?_
    rw [Function.iterate_succ_apply'] at hr
    refine eq_zero_of_normSqMulD_eq_zero_of_isRadialD hm (μ := μ + 2 * n) (fun h => hμ n
      (by omega) (by linear_combination h)) (hc.normSqMulD_iterate n) hr
      (hrad.normSqMulD_iterate n) (hh.normSqMulD_iterate n)

/-- **Signum-radial homogeneous null-solutions of `r^{2n}`** (`m ≥ 2`): only in the degrees
`−m − 1 − 2l`, `l < n`. -/
private theorem eq_zero_of_normSqMulD_iterate_of_isSignumRadialD (hm : 2 ≤ m) (n : ℕ)
    {D : CliffordDist m} {μ : ℂ} (hμ : ∀ l : ℕ, l < n → μ ≠ -(m : ℂ) - 1 - 2 * l)
    (hc : IsContinuousD D) (hr : normSqMulD^[n] D = 0) (hsr : IsSignumRadialD D)
    (hh : IsHomogeneousD μ D) : D = 0 := by
  induction n with
  | zero => simpa using hr
  | succ n ih =>
    refine ih (fun l hl => hμ l (by omega)) ?_
    rw [Function.iterate_succ_apply'] at hr
    refine eq_zero_of_normSqMulD_eq_zero_of_isSignumRadialD hm (μ := μ + 2 * n) (fun h => hμ n
      (by omega) (by linear_combination h)) (hc.normSqMulD_iterate n) hr
      (hsr.normSqMulD_iterate n) (hh.normSqMulD_iterate n)

/-! ## `xⁿ` -/

/-- A null-solution of `xⁿ` is one of `r^{2p}` for `2p ≥ n`. -/
private theorem normSqMulD_iterate_eq_zero_of_vecMulD_iterate {n p : ℕ} (hnp : n ≤ 2 * p)
    {D : CliffordDist m} (hx : vecMulD^[n] D = 0) : normSqMulD^[p] D = 0 := by
  have h := vecMulD_iterate_two_mul p D
  rw [show 2 * p = (2 * p - n) + n by omega, Function.iterate_add_apply, hx,
    iterate_map_zero] at h
  exact (smul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ (by norm_num))

/-- **Radial homogeneous null-solutions of `xⁿ`** (`m ≥ 2`): only in the degrees `−m − 2l`,
`2l < n`. -/
private theorem eq_zero_of_vecMulD_iterate_of_isRadialD (hm : 2 ≤ m) (n : ℕ) {D : CliffordDist m}
    {μ : ℂ} (hμ : ∀ l : ℕ, 2 * l < n → μ ≠ -(m : ℂ) - 2 * l) (hc : IsContinuousD D)
    (hx : vecMulD^[n] D = 0) (hrad : IsRadialD D) (hh : IsHomogeneousD μ D) : D = 0 :=
  eq_zero_of_normSqMulD_iterate_of_isRadialD hm ((n + 1) / 2) (fun l hl => hμ l (by omega)) hc
    (normSqMulD_iterate_eq_zero_of_vecMulD_iterate (by omega) hx) hrad hh

/-- **Signum-radial homogeneous null-solutions of `xⁿ`** (`m ≥ 2`): only in the degrees
`−m − 1 − 2l`, `2l + 2 ≤ n`; for odd `n` the last factor `x` has no signum-radial
null-solution. -/
private theorem eq_zero_of_vecMulD_iterate_of_isSignumRadialD (hm : 2 ≤ m) (n : ℕ)
    {D : CliffordDist m}
    {μ : ℂ} (hμ : ∀ l : ℕ, 2 * l + 2 ≤ n → μ ≠ -(m : ℂ) - 1 - 2 * l) (hc : IsContinuousD D)
    (hx : vecMulD^[n] D = 0) (hsr : IsSignumRadialD D) (hh : IsHomogeneousD μ D) : D = 0 := by
  have hr : normSqMulD^[n / 2] D = 0 := by
    rcases Nat.even_or_odd n with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · exact normSqMulD_iterate_eq_zero_of_vecMulD_iterate (by omega) hx
    · rw [show (2 * p + 1) / 2 = p by omega]
      have hY : vecMulD^[2 * p] D = 0 := by
        refine eq_zero_of_vecMulD_eq_zero_of_isSignumRadialD hm ?_ ?_ ?_
        · rw [vecMulD_iterate_two_mul]; exact (hc.normSqMulD_iterate p).smul _
        · rw [← Function.iterate_succ_apply' vecMulD]; exact hx
        · rw [vecMulD_iterate_two_mul, IsSignumRadialD, map_smul, hsr.normSqMulD_iterate p,
            smul_comm]
      exact normSqMulD_iterate_eq_zero_of_vecMulD_iterate le_rfl hY
  exact eq_zero_of_normSqMulD_iterate_of_isSignumRadialD hm (n / 2)
    (fun l hl => hμ l (by omega)) hc hr hsr hh

/-- **`∂ᵏδ ≠ 0`** (`m ≥ 1`): `x∂ᵏ⁺¹δ` is a nonzero multiple of `∂ᵏδ`. -/
theorem diracDeltaPow_ne_zero (hm : 0 < m) (k : ℕ) : diracDeltaPow m k ≠ 0 := by
  induction k with
  | zero => exact deltaD_ne_zero
  | succ k ih =>
    intro h
    have hx := vecMulD_diracDeltaPow_succ (m := m) k
    rw [h, map_zero, eq_comm, smul_eq_zero] at hx
    refine hx.elim (fun hc => ?_) ih
    split_ifs at hc
    · have : ((m + k : ℕ) : ℂ) = 0 := by push_cast; exact hc
      have := Nat.cast_eq_zero.1 this; omega
    · have : ((k + 1 : ℕ) : ℂ) = 0 := by push_cast; exact hc
      have := Nat.cast_eq_zero.1 this; omega

/-- **`xᵏ∂ʲδ = 0` for `k > j`**: `x` lowers the order of `∂ʲδ` by one, and `xδ = 0`; the product
of `CliffordAnalysis.vecMulD_iterate_diracDeltaPow` contains `deltaMulCoeff m 0 = 0`. -/
private theorem vecMulD_iterate_diracDeltaPow_eq_zero {j k : ℕ} (h : j < k) :
    vecMulD^[k] (diracDeltaPow m j) = 0 := by
  rw [vecMulD_iterate_diracDeltaPow,
    Finset.prod_eq_zero (Finset.mem_range.2 h) (by simp [deltaMulCoeff]), zero_smul]

/-- **`r^{2n}∂ʲδ = 0` for `j < 2n`**. -/
private theorem normSqMulD_iterate_diracDeltaPow_eq_zero {j n : ℕ} (h : j < 2 * n) :
    normSqMulD^[n] (diracDeltaPow m j) = 0 :=
  normSqMulD_iterate_eq_zero_of_vecMulD_iterate (n := j + 1) (by omega)
    (vecMulD_iterate_diracDeltaPow_eq_zero (Nat.lt_succ_self j))

private theorem isHomogeneousD_diracDeltaPow_of_eq {ν : ℂ} (j : ℕ) (hν : ν = -(m : ℂ) - j) :
    IsHomogeneousD ν (diracDeltaPow m j) :=
  hν ▸ CliffordAnalysis.isHomogeneousD_diracDeltaPow j

/-! ## Uniqueness -/

/-- **Symmetric uniqueness for `x⁻ⁿ`, radial** (`m ≥ 2`): for every `T`, `xⁿS = T` has at most one
continuous radial solution homogeneous of degree `ν` when `ν ∉ {−m − 2l : 2l < n}`. -/
private theorem subsingleton_vecMulD_iterate_isRadialD (hm : 2 ≤ m) (n : ℕ) {ν : ℂ}
    (hν : ∀ l : ℕ, 2 * l < n → ν ≠ -(m : ℂ) - 2 * l) (T : CliffordDist m) :
    {S | vecMulD^[n] S = T ∧ IsContinuousD S ∧ IsRadialD S ∧
      IsHomogeneousD ν S}.Subsingleton := by
  rintro S₁ ⟨h₁, hc₁, hr₁, hh₁⟩ S₂ ⟨h₂, hc₂, hr₂, hh₂⟩
  exact sub_eq_zero.1 (eq_zero_of_vecMulD_iterate_of_isRadialD hm n hν (hc₁.sub hc₂)
    (by rw [iterate_map_sub vecMulD, h₁, h₂, sub_self]) (hr₁.sub hr₂) (hh₁.sub hh₂))

/-- **Symmetric uniqueness for `x⁻ⁿ`, signum-radial** (`m ≥ 2`): off
`{−m − 1 − 2l : 2l + 2 ≤ n}`. -/
private theorem subsingleton_vecMulD_iterate_isSignumRadialD (hm : 2 ≤ m) (n : ℕ) {ν : ℂ}
    (hν : ∀ l : ℕ, 2 * l + 2 ≤ n → ν ≠ -(m : ℂ) - 1 - 2 * l) (T : CliffordDist m) :
    {S | vecMulD^[n] S = T ∧ IsContinuousD S ∧ IsSignumRadialD S ∧
      IsHomogeneousD ν S}.Subsingleton := by
  rintro S₁ ⟨h₁, hc₁, hr₁, hh₁⟩ S₂ ⟨h₂, hc₂, hr₂, hh₂⟩
  exact sub_eq_zero.1 (eq_zero_of_vecMulD_iterate_of_isSignumRadialD hm n hν (hc₁.sub hc₂)
    (by rw [iterate_map_sub vecMulD, h₁, h₂, sub_self]) (hr₁.sub hr₂) (hh₁.sub hh₂))

/-- **Symmetric uniqueness for `r^{−2n}`, radial** (`m ≥ 2`): off `{−m − 2l : l < n}`. -/
theorem subsingleton_normSqMulD_iterate_isRadialD (hm : 2 ≤ m) (n : ℕ) {ν : ℂ}
    (hν : ∀ l : ℕ, l < n → ν ≠ -(m : ℂ) - 2 * l) (T : CliffordDist m) :
    {S | normSqMulD^[n] S = T ∧ IsContinuousD S ∧ IsRadialD S ∧
      IsHomogeneousD ν S}.Subsingleton := by
  rintro S₁ ⟨h₁, hc₁, hr₁, hh₁⟩ S₂ ⟨h₂, hc₂, hr₂, hh₂⟩
  exact sub_eq_zero.1 (eq_zero_of_normSqMulD_iterate_of_isRadialD hm n hν (hc₁.sub hc₂)
    (by rw [iterate_map_sub normSqMulD, h₁, h₂, sub_self]) (hr₁.sub hr₂) (hh₁.sub hh₂))

/-- **Symmetric uniqueness for `r^{−2n}`, signum-radial** (`m ≥ 2`): off
`{−m − 1 − 2l : l < n}`. -/
private theorem subsingleton_normSqMulD_iterate_isSignumRadialD (hm : 2 ≤ m) (n : ℕ) {ν : ℂ}
    (hν : ∀ l : ℕ, l < n → ν ≠ -(m : ℂ) - 1 - 2 * l) (T : CliffordDist m) :
    {S | normSqMulD^[n] S = T ∧ IsContinuousD S ∧ IsSignumRadialD S ∧
      IsHomogeneousD ν S}.Subsingleton := by
  rintro S₁ ⟨h₁, hc₁, hr₁, hh₁⟩ S₂ ⟨h₂, hc₂, hr₂, hh₂⟩
  exact sub_eq_zero.1 (eq_zero_of_normSqMulD_iterate_of_isSignumRadialD hm n hν (hc₁.sub hc₂)
    (by rw [iterate_map_sub normSqMulD, h₁, h₂, sub_self]) (hr₁.sub hr₂) (hh₁.sub hh₂))

/-! ## The excluded degrees are sharp -/

/-- **Theorem 6.2 (3), exactly, `xⁿ`, radial** (`m ≥ 2`): uniqueness for every `T` holds iff
`ν ∉ {−m − 2l : 2l < n}`; at `ν = −m − 2l`, `T = 0` has `0` and `∂^{2l}δ`. -/
theorem subsingleton_vecMulD_iterate_isRadialD_iff (hm : 2 ≤ m) (n : ℕ) (ν : ℂ) :
    (∀ T : CliffordDist m, {S | vecMulD^[n] S = T ∧ IsContinuousD S ∧ IsRadialD S ∧
      IsHomogeneousD ν S}.Subsingleton) ↔ ∀ l : ℕ, 2 * l < n → ν ≠ -(m : ℂ) - 2 * l := by
  refine ⟨fun h l hl hν => ?_, fun hν T => subsingleton_vecMulD_iterate_isRadialD hm n hν T⟩
  refine diracDeltaPow_ne_zero (by omega) (2 * l) (h 0
    ⟨vecMulD_iterate_diracDeltaPow_eq_zero hl, isContinuousD_diracDeltaPow _,
      isRadialD_diracDeltaPow_two_mul l,
      isHomogeneousD_diracDeltaPow_of_eq _ (by rw [hν]; push_cast; ring)⟩
    ⟨iterate_map_zero _ _, isContinuousD_zero, fun _ _ => map_zero _, by simp [IsHomogeneousD]⟩)

/-- **Theorem 6.2 (3), exactly, `xⁿ`, signum-radial** (`m ≥ 2`): iff
`ν ∉ {−m − 1 − 2l : 2l + 2 ≤ n}`; at `ν = −m − 1 − 2l`, `T = 0` has `0` and `∂^{2l+1}δ`. -/
theorem subsingleton_vecMulD_iterate_isSignumRadialD_iff (hm : 2 ≤ m) (n : ℕ) (ν : ℂ) :
    (∀ T : CliffordDist m, {S | vecMulD^[n] S = T ∧ IsContinuousD S ∧ IsSignumRadialD S ∧
      IsHomogeneousD ν S}.Subsingleton) ↔ ∀ l : ℕ, 2 * l + 2 ≤ n → ν ≠ -(m : ℂ) - 1 - 2 * l := by
  refine ⟨fun h l hl hν => ?_,
    fun hν T => subsingleton_vecMulD_iterate_isSignumRadialD hm n hν T⟩
  refine diracDeltaPow_ne_zero (by omega) (2 * l + 1) (h 0
    ⟨vecMulD_iterate_diracDeltaPow_eq_zero (by omega), isContinuousD_diracDeltaPow _,
      gammaD_diracDeltaPow_odd l,
      isHomogeneousD_diracDeltaPow_of_eq _ (by rw [hν]; push_cast; ring)⟩
    ⟨iterate_map_zero _ _, isContinuousD_zero, by simp [IsSignumRadialD],
      by simp [IsHomogeneousD]⟩)

/-- **Theorem 6.2 (3), exactly, `r^{2n}`, radial** (`m ≥ 2`): iff `ν ∉ {−m − 2l : l < n}`. -/
theorem subsingleton_normSqMulD_iterate_isRadialD_iff (hm : 2 ≤ m) (n : ℕ) (ν : ℂ) :
    (∀ T : CliffordDist m, {S | normSqMulD^[n] S = T ∧ IsContinuousD S ∧ IsRadialD S ∧
      IsHomogeneousD ν S}.Subsingleton) ↔ ∀ l : ℕ, l < n → ν ≠ -(m : ℂ) - 2 * l := by
  refine ⟨fun h l hl hν => ?_, fun hν T => subsingleton_normSqMulD_iterate_isRadialD hm n hν T⟩
  refine diracDeltaPow_ne_zero (by omega) (2 * l) (h 0
    ⟨normSqMulD_iterate_diracDeltaPow_eq_zero (by omega), isContinuousD_diracDeltaPow _,
      isRadialD_diracDeltaPow_two_mul l,
      isHomogeneousD_diracDeltaPow_of_eq _ (by rw [hν]; push_cast; ring)⟩
    ⟨iterate_map_zero _ _, isContinuousD_zero, fun _ _ => map_zero _, by simp [IsHomogeneousD]⟩)

/-- **Theorem 6.2 (3), exactly, `r^{2n}`, signum-radial** (`m ≥ 2`): iff
`ν ∉ {−m − 1 − 2l : l < n}`. -/
theorem subsingleton_normSqMulD_iterate_isSignumRadialD_iff (hm : 2 ≤ m) (n : ℕ) (ν : ℂ) :
    (∀ T : CliffordDist m, {S | normSqMulD^[n] S = T ∧ IsContinuousD S ∧ IsSignumRadialD S ∧
      IsHomogeneousD ν S}.Subsingleton) ↔ ∀ l : ℕ, l < n → ν ≠ -(m : ℂ) - 1 - 2 * l := by
  refine ⟨fun h l hl hν => ?_,
    fun hν T => subsingleton_normSqMulD_iterate_isSignumRadialD hm n hν T⟩
  refine diracDeltaPow_ne_zero (by omega) (2 * l + 1) (h 0
    ⟨normSqMulD_iterate_diracDeltaPow_eq_zero (by omega), isContinuousD_diracDeltaPow _,
      gammaD_diracDeltaPow_odd l,
      isHomogeneousD_diracDeltaPow_of_eq _ (by rw [hν]; push_cast; ring)⟩
    ⟨iterate_map_zero _ _, isContinuousD_zero, by simp [IsSignumRadialD],
      by simp [IsHomogeneousD]⟩)

end DivisionByX
