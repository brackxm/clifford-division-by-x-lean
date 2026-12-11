/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import DivisionByX.Kernel.PointMultiplication
import DivisionByX.DimensionOne.DeltaNullSolutions
import DivisionByX.Kernel.HomogeneousPoint
import DivisionByX.Powers.NullSolutions
import DivisionByX.Uniqueness.SymmetryConditions

/-!
# Uniqueness of homogeneous solutions in one variable (Propositions A.2, A.4)

For `m = 1` the null-solutions of `xⁿ` are the `P(∇)δ` with `deg P < n`, those of `r^{2n}` the
`P(∇)δ` with `deg P < 2n`. So the homogeneous `x⁻ⁿT` (degree `μ − n`) is unique exactly for
`μ ∉ {0, …, n − 1}` (`subsingleton_vecMulD_iterate_isHomogeneousD_iff_of_one`), and the
homogeneous `r^{−2n}T` (degree `μ − 2n`) exactly for `μ ∉ {0, …, 2n − 1}`
(`subsingleton_normSqMulD_iterate_isHomogeneousD_iff_of_one`): Proposition A.4, through
`subsingleton_iterate_isHomogeneousD_iff_of_pointD_kernel_of_one`. For `n = 1` these are the printed
conditions `μ ≠ 0` and `μ ≠ 0, 1` of Proposition A.2, which is derived here in the form stated in
the paper (`subsingleton_divX_isHomogeneousD_iff_of_one`, `subsingleton_divNormSq_of_one`,
`subsingleton_divNormSq_isHomogeneousD_iff_of_one`). The degree bounds are
`eq_zero_of_iterate_diracXiCoeff_of_one`, `iterate_diracXiCoeff_eq_zero_of_one` and their `Δ_ξ`
versions, the witnesses the `∂₁ʲδ` (`isHomogeneousD_coordDerivPowD_deltaD_and_ne_zero_of_one`).
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis

/-! ## `xᵏ` -/

/-- In one variable `∂_ξᵏP = 0` forces `deg P < k`. -/
private theorem eq_zero_of_iterate_diracXiCoeff_of_one (k : ℕ) {c : (Fin 1 → ℕ) → ComplexClifford 1}
    (h : diracXiCoeff^[k] c = 0) : ∀ β : Fin 1 → ℕ, k ≤ β 0 → c β = 0 := by
  induction k generalizing c with
  | zero => exact fun β _ => congrFun h β
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    exact fun β hβ => eq_zero_of_monogenic_step_of_one (ih h) hβ

/-- In one variable, `deg P < n` gives `∂_ξⁱP = 0` in the degrees `≥ n − i`. -/
private theorem iterate_diracXiCoeff_eq_zero_of_one {c : (Fin 1 → ℕ) → ComplexClifford 1} {n : ℕ}
    (h : ∀ β : Fin 1 → ℕ, n ≤ β 0 → c β = 0) (i : ℕ) :
    ∀ β : Fin 1 → ℕ, n ≤ β 0 + i → (diracXiCoeff^[i] c) β = 0 := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    intro β hβ
    rw [Function.iterate_succ_apply']
    simp only [diracXiCoeff, Fin.sum_univ_one]
    rw [ih (β + Pi.single 0 1) (by simp; omega), mul_zero, smul_zero]

/-- The coefficients of `∂₁ʲδ` in one variable. -/
private noncomputable def singleCoeff (j : ℕ) : (Fin 1 → ℕ) → ComplexClifford 1 :=
  fun β => if β = Pi.single 0 j then 1 else 0

private theorem pointD_singleCoeff_of_one (j : ℕ) :
    pointD {Pi.single 0 j} (singleCoeff j) = coordDerivPowD (Pi.single 0 j) (deltaD 1) := by
  rw [pointD, Finset.sum_singleton, singleCoeff, ite_eq_left rfl, rmulD_one]

private theorem singleCoeff_eq_zero_of_notMem_of_one (j : ℕ) (β : Fin 1 → ℕ)
    (hβ : β ∉ ({Pi.single 0 j} : Finset _)) :
    singleCoeff j β = 0 :=
  ite_eq_right (by simpa using hβ)

private theorem singleCoeff_eq_zero_of_le_of_one (j : ℕ) (β : Fin 1 → ℕ) (hβ : j + 1 ≤ β 0) :
    singleCoeff j β = 0 :=
  ite_eq_right fun h => by rw [h] at hβ; simp at hβ

/-- `∂₁ʲδ` in one variable: continuous, homogeneous of degree `−1 − j`, nonzero. -/
private theorem isHomogeneousD_coordDerivPowD_deltaD_and_ne_zero_of_one (j : ℕ) :
    IsContinuousD (coordDerivPowD (Pi.single 0 j) (deltaD 1)) ∧
      IsHomogeneousD (-1 - j) (coordDerivPowD (Pi.single 0 j) (deltaD 1)) ∧
      coordDerivPowD (Pi.single 0 j) (deltaD 1) ≠ 0 := by
  refine ⟨isContinuousD_deltaD.coordDerivPowD _, ?_, fun h => ?_⟩
  · rw [IsHomogeneousD, eulerD_coordDerivPowD_deltaD]
    simp
  · rw [← pointD_singleCoeff_of_one,
      pointD_eq_zero_iff (singleCoeff_eq_zero_of_notMem_of_one j)] at h
    have := congrFun h (Pi.single 0 j)
    simp [singleCoeff] at this

/-- **`m = 1`: uniqueness for `L⁻ᵏ` holds exactly for `μ ∉ {0, …, N − 1}`**, for an operator whose
null-solutions of `Lᵏ` are the `P(∇)δ` with `Cᵏ` of the coefficients zero, where `Cᵏc = 0` holds
exactly when `deg P < N`. -/
private theorem subsingleton_iterate_isHomogeneousD_iff_of_pointD_kernel_of_one
    {L : CliffordDist 1 →ₗ[ℂ] CliffordDist 1}
    {C : ((Fin 1 → ℕ) → ComplexClifford 1) → ((Fin 1 → ℕ) → ComplexClifford 1)} (k N : ℕ)
    (hker : ∀ S, IsContinuousD S → (L^[k] S = 0 ↔ ∃ (s : Finset (Fin 1 → ℕ))
      (c : (Fin 1 → ℕ) → ComplexClifford 1), (∀ β ∉ s, c β = 0) ∧ C^[k] c = 0 ∧ S = pointD s c))
    (hdown : ∀ c, C^[k] c = 0 → ∀ β : Fin 1 → ℕ, N ≤ β 0 → c β = 0)
    (hup : ∀ c n, (∀ β : Fin 1 → ℕ, n ≤ β 0 → c β = 0) →
      ∀ β : Fin 1 → ℕ, n ≤ β 0 + N → (C^[k] c) β = 0) (μ : ℂ) :
    (∀ T : CliffordDist 1,
      {S | L^[k] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (μ - N) S}.Subsingleton) ↔
      ∀ n : ℕ, n < N → μ ≠ n := by
  constructor
  · intro h n hn hμ
    obtain ⟨j, hj⟩ : ∃ j, N = n + 1 + j := ⟨N - n - 1, by omega⟩
    obtain ⟨hc, hh, hne⟩ := isHomogeneousD_coordDerivPowD_deltaD_and_ne_zero_of_one j
    have hx : L^[k] (coordDerivPowD (Pi.single 0 j) (deltaD 1)) = 0 := by
      rw [← pointD_singleCoeff_of_one]
      refine (hker _ (isContinuousD_pointD _ _)).2
        ⟨_, _, singleCoeff_eq_zero_of_notMem_of_one j, funext fun β => ?_, rfl⟩
      exact hup _ _ (singleCoeff_eq_zero_of_le_of_one j) β (by omega)
    refine hne (h 0 ⟨hx, hc, ?_⟩ ⟨iterate_map_zero L _, isContinuousD_zero,
      by simp [IsHomogeneousD]⟩)
    have hj' : (N : ℂ) = n + 1 + j := by exact_mod_cast hj
    rw [hμ, show (n : ℂ) - N = -1 - j by rw [hj']; ring]
    exact hh
  · rintro hμ T S₁ ⟨h₁, hc₁, hh₁⟩ S₂ ⟨h₂, hc₂, hh₂⟩
    rw [← sub_eq_zero]
    have hx : L^[k] (S₁ - S₂) = 0 := by rw [iterate_map_sub L, h₁, h₂, sub_self]
    obtain ⟨s, c, hcs, hk, hD⟩ := (hker _ (hc₁.sub hc₂)).1 hx
    have hE := hD ▸ hh₁.sub hh₂
    rw [hD, (pointD_eq_zero_iff hcs)]
    funext γ
    by_contra hne
    have hlt : γ 0 < N := by
      by_contra hle
      exact hne (hdown c hk γ (by omega))
    have hdeg := eq_of_eulerD_pointD hcs hE γ hne
    obtain ⟨t, ht⟩ : ∃ t, N = γ 0 + 1 + t := ⟨N - γ 0 - 1, by omega⟩
    have ht' : (N : ℂ) = γ 0 + 1 + t := by exact_mod_cast ht
    refine hμ t (by omega) ?_
    rw [Fin.sum_univ_one] at hdeg
    push_cast at hdeg
    linear_combination hdeg + ht'

/-- **`m = 1`: uniqueness for `x⁻ᵏ` holds exactly for `μ ∉ {0, …, k − 1}`**. -/
theorem subsingleton_vecMulD_iterate_isHomogeneousD_iff_of_one (k : ℕ) (μ : ℂ) :
    (∀ T : CliffordDist 1,
      {S | vecMulD^[k] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (μ - k) S}.Subsingleton) ↔
      ∀ n : ℕ, n < k → μ ≠ n :=
  subsingleton_iterate_isHomogeneousD_iff_of_pointD_kernel_of_one k k
    (fun _ hS => vecMulD_iterate_eq_zero_iff one_pos k hS)
    (fun _ h => eq_zero_of_iterate_diracXiCoeff_of_one k h)
    (fun _ _ h => iterate_diracXiCoeff_eq_zero_of_one h k) μ

/-! ## `r^{2k}` -/

/-- In one variable `Δ_ξᵏP = 0` forces `deg P < 2k`. -/
private theorem eq_zero_of_iterate_lapXiCoeff_of_one (k : ℕ) {c : (Fin 1 → ℕ) → ComplexClifford 1}
    (h : lapXiCoeff^[k] c = 0) : ∀ β : Fin 1 → ℕ, 2 * k ≤ β 0 → c β = 0 := by
  induction k generalizing c with
  | zero => exact fun β _ => congrFun h β
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    exact fun β hβ => eq_zero_of_harmonic_step_of_one (ih h) (by omega)

private theorem iterate_lapXiCoeff_eq_zero_of_one {c : (Fin 1 → ℕ) → ComplexClifford 1} {n : ℕ}
    (h : ∀ β : Fin 1 → ℕ, n ≤ β 0 → c β = 0) (i : ℕ) :
    ∀ β : Fin 1 → ℕ, n ≤ β 0 + 2 * i → (lapXiCoeff^[i] c) β = 0 := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    intro β hβ
    rw [Function.iterate_succ_apply']
    simp only [lapXiCoeff, Fin.sum_univ_one]
    rw [ih (β + Pi.single 0 1 + Pi.single 0 1) (by simp; omega), smul_zero]

/-- **`m = 1`: uniqueness for `r^{−2k}` holds exactly for `μ ∉ {0, …, 2k − 1}`**. -/
theorem subsingleton_normSqMulD_iterate_isHomogeneousD_iff_of_one (k : ℕ) (μ : ℂ) :
    (∀ T : CliffordDist 1,
      {S | normSqMulD^[k] S = T ∧ IsContinuousD S ∧
        IsHomogeneousD (μ - 2 * k) S}.Subsingleton) ↔
      ∀ n : ℕ, n < 2 * k → μ ≠ n := by
  have := subsingleton_iterate_isHomogeneousD_iff_of_pointD_kernel_of_one k (2 * k)
    (fun _ hS => normSqMulD_iterate_eq_zero_iff one_pos k hS)
    (fun _ h => eq_zero_of_iterate_lapXiCoeff_of_one k h)
    (fun _ _ h => iterate_lapXiCoeff_eq_zero_of_one h k) μ
  push_cast at this
  exact this

/-! ## Proposition A.2: `n = 1` -/

/-- **`m = 1`: uniqueness of `x⁻¹`, exactly as printed**: `[x⁻¹T]` has at most one continuous
member homogeneous of degree `k − 1` for every `T` homogeneous of degree `k` iff
`k ≠ −m + 1 = 0`. -/
theorem subsingleton_divX_isHomogeneousD_iff_of_one (k : ℂ) :
    (∀ T : CliffordDist 1, IsHomogeneousD k T →
      {S ∈ divX T | IsContinuousD S ∧ IsHomogeneousD (k - 1) S}.Subsingleton) ↔ k ≠ 0 := by
  constructor
  · rintro h rfl
    have hδ : deltaD 1 ≠ 0 := deltaD_ne_zero
    refine hδ (h 0 (by simp [IsHomogeneousD]) ⟨vecMulD_deltaD, isContinuousD_deltaD, ?_⟩
      ⟨by simp [mem_divX], isContinuousD_zero, by simp [IsHomogeneousD]⟩)
    rw [IsHomogeneousD, eulerD_deltaD]; norm_num
  · rintro hk T - S₁ ⟨h₁, hc₁, hh₁⟩ S₂ ⟨h₂, hc₂, hh₂⟩
    have h := (subsingleton_vecMulD_iterate_isHomogeneousD_iff_of_one 1 k).2
      (fun l hl => by rw [show l = 0 by omega]; simpa using hk) T
    exact h ⟨h₁, hc₁, by rw [Nat.cast_one]; exact hh₁⟩ ⟨h₂, hc₂, by rw [Nat.cast_one]; exact hh₂⟩

/-- `m = 1`: for `k ≠ 0, 1`, `[r⁻²T]` has at most one continuous member homogeneous of degree
`k − 2`, for every `T`. -/
theorem subsingleton_divNormSq_of_one {k : ℂ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (T : CliffordDist 1) :
    {S ∈ divNormSq T | IsContinuousD S ∧ IsHomogeneousD (k - 2) S}.Subsingleton := by
  rintro S₁ ⟨h₁, hc₁, hh₁⟩ S₂ ⟨h₂, hc₂, hh₂⟩
  have h := (subsingleton_normSqMulD_iterate_isHomogeneousD_iff_of_one 1 k).2
    (fun l hl => by
      interval_cases l
      · simpa using hk0
      · simpa using hk1) T
  exact h ⟨h₁, hc₁, by rw [Nat.cast_one, mul_one]; exact hh₁⟩
    ⟨h₂, hc₂, by rw [Nat.cast_one, mul_one]; exact hh₂⟩

/-- **`m = 1`: uniqueness of `r⁻²`, exactly as printed**: `[r⁻²T]` has at most one continuous
member homogeneous of degree `k − 2` for every `T` homogeneous of degree `k` iff
`k ≠ −m + 1, −m + 2`, i.e. `k ≠ 0, 1`. -/
theorem subsingleton_divNormSq_isHomogeneousD_iff_of_one (k : ℂ) :
    (∀ T : CliffordDist 1, IsHomogeneousD k T →
      {S ∈ divNormSq T | IsContinuousD S ∧ IsHomogeneousD (k - 2) S}.Subsingleton) ↔
      k ≠ 0 ∧ k ≠ 1 := by
  constructor
  · intro h
    have h0 := (h 0 (by simp [IsHomogeneousD])).anti fun S (hS : S ∈ {S ∈ divNormSq 0 |
      IsContinuousD S ∧ True ∧ IsHomogeneousD (k - 2) S}) => ⟨hS.1, hS.2.1, hS.2.2.2⟩
    refine ⟨fun hk => ?_, fun hk => ?_⟩
    · exact not_subsingleton_divNormSq_zero_diracDeltaPow_one one_pos trivial trivial
        (by rw [hk]; norm_num) h0
    · exact not_subsingleton_divNormSq_zero_deltaD trivial trivial (by rw [hk]; norm_num) h0
  · rintro ⟨hk0, hk1⟩ T -
    exact subsingleton_divNormSq_of_one hk0 hk1 T

end DivisionByX
