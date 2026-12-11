/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

import DivisionByX.Kernel.HomogeneousPoint
import DivisionByX.Powers.Surjectivity
public import CliffordAnalysis.Distribution.DivisionProblems
import DivisionByX.Powers.Dimension

/-!
# The homogeneous null-solutions of `xⁿ` and of `r^{2n}`, parametrized

Fix a coordinate `i`. The coefficients `c_β`, `|β| = j`, of a polynomial `P ∈ 𝒫_j` with
`∂_ξⁿP = 0` are determined by those with `β_i < n`, and these can be prescribed freely:

* `eq_zero_of_iterate_diracXiCoeff` — if `∂_ξⁿP = 0` and `c_β = 0` for `β_i < n`, then
  `P = 0`: `Q = ∂_ξP` has `∂_ξ^{n−1}Q = 0` and its coefficients `∑_k (γ_k + 1) e_k c_{γ+ε_k}`
  vanish for `γ_i < n − 1`, so `Q = 0` by induction, and a monogenic `P` vanishing on `β_i = 0`
  is zero (`eq_zero_of_isMonogenicCoeff` in `DivisionByX.Powers.CoeffKernels`); likewise
  `eq_zero_of_iterate_lapXiCoeff` for `Δ_ξⁿ` and `β_i < 2n`;
* `card_filter_lt_add_card` — `β ↦ β − tε_i` maps `{|β| = j + t, β_i ≥ t}` onto `{|β| = j}`, so
  the number of free coefficients is `dim 𝒫_j − dim 𝒫_{j−n}` over `2^m`, the dimension of the
  kernel (`finrank_inf_ker_pow_eq`); an injective map between spaces of equal dimension is onto;
* `existsUnique_vecMulD_iterate_eq_zero_homogeneous` — for every choice of coefficients
  `f β ∈ ℂ ⊗ ℝ_{0,m}` on `F^n_j = {β : β_i < n, |β| = j}` there is exactly one continuous
  null-solution of `xⁿ`, homogeneous of degree `−m − j`, with those coefficients (read through
  the moments, through `homKerXPow` and `momentCoeffMap` of `DivisionByX.Powers.Dimension`, and
  `exists_mem_eq_on_of_finrank`, `existsUnique_mem_momentD_of_finrank`).

For `Δ_ξ` the steps are by two, the free coefficients those with `β_i < 2n`
(`existsUnique_normSqMulD_iterate_eq_zero_homogeneous`). For `n = 1` the index sets are those of
Theorem 5.10: `β_i < 1 ↔ β_i = 0`, `β_i < 2 ↔ β_i ≤ 1` (`existsUnique_vecMulD_eq_zero_homogeneous`,
`existsUnique_normSqMulD_eq_zero_homogeneous`, which are Theorem 5.10 (1)–(2)).
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis Finset

variable {m : ℕ}

/-! ## Uniqueness: vanishing on the free indices -/

private theorem add_single_one_apply_le (γ : Fin m → ℕ) (i k : Fin m) :
    (γ + Pi.single k 1 : Fin m → ℕ) i ≤ γ i + 1 := by
  by_cases h : i = k
  · subst h; simp
  · simp [h]

/-- **A polynomial in the kernel of `∂_ξⁿ` vanishing on `{β : β_i < n}` vanishes**. -/
private theorem eq_zero_of_iterate_diracXiCoeff (i : Fin m) (n : ℕ)
    {c : (Fin m → ℕ) → ComplexClifford m} (hc : diracXiCoeff^[n] c = 0)
    (h0 : ∀ β, β i < n → c β = 0) : c = 0 := by
  induction n generalizing c with
  | zero => simpa using hc
  | succ n ih =>
    have hQ : diracXiCoeff c = 0 :=
      ih (by rwa [← Function.iterate_succ_apply]) fun γ hγ => sum_eq_zero fun k _ => by
        rw [h0 _ (by have := add_single_one_apply_le γ i k; omega), mul_zero, smul_zero]
    exact eq_zero_of_isMonogenicCoeff i (fun γ => congrFun hQ γ) fun β hβ => h0 β (by omega)

/-- **A polynomial in the kernel of `Δ_ξⁿ` vanishing on `{β : β_i < 2n}` vanishes**. -/
private theorem eq_zero_of_iterate_lapXiCoeff (i : Fin m) (n : ℕ)
    {c : (Fin m → ℕ) → ComplexClifford m} (hc : lapXiCoeff^[n] c = 0)
    (h0 : ∀ β, β i < 2 * n → c β = 0) : c = 0 := by
  induction n generalizing c with
  | zero => simpa using hc
  | succ n ih =>
    have hQ : lapXiCoeff c = 0 :=
      ih (by rwa [← Function.iterate_succ_apply]) fun γ hγ => sum_eq_zero fun k _ => by
        rw [h0 _ (by
          have h1 := add_single_one_apply_le (γ + Pi.single k 1) i k
          have h2 := add_single_one_apply_le γ i k
          omega), smul_zero]
    exact eq_zero_of_isHarmonicCoeff i (fun γ => congrFun hQ γ) fun β hβ => h0 β (by omega)

/-! ## The count -/

/-- **The free indices and the indices of degree `j`**: `|{β : |β| = j + t, β_i < t}| +
|{β : |β| = j}| = |{β : |β| = j + t}|`, by `β ↦ β − tε_i`. -/
private theorem card_filter_lt_add_card (i : Fin m) (t j : ℕ) :
    ((Finset.Nat.antidiagonalTuple m (j + t)).filter (fun β => β i < t)).card +
        (Finset.Nat.antidiagonalTuple m j).card =
      (Finset.Nat.antidiagonalTuple m (j + t)).card := by
  rw [← card_filter_add_card_filter_not (s := Finset.Nat.antidiagonalTuple m (j + t))
    (p := fun β : Fin m → ℕ => β i < t)]
  congr 1
  symm
  refine card_nbij' (fun β : Fin m → ℕ => β - Pi.single i t)
    (fun α : Fin m → ℕ => α + Pi.single i t) ?_ ?_ ?_ ?_
  · intro β hβ
    simp only [coe_filter, Finset.Nat.mem_antidiagonalTuple, Set.mem_ofPred_eq, not_lt] at hβ
    simp only [mem_coe, Finset.Nat.mem_antidiagonalTuple]
    have hβ' : β - Pi.single i t + Pi.single i t = β := by
      funext k; by_cases hk : k = i
      · subst hk; simp; omega
      · simp [hk]
    have := sum_add_single (β - Pi.single i t) i t
    rw [hβ', hβ.1] at this
    omega
  · intro α hα
    simp only [mem_coe, Finset.Nat.mem_antidiagonalTuple] at hα
    simp only [coe_filter, Finset.Nat.mem_antidiagonalTuple, Set.mem_ofPred_eq, not_lt]
    exact ⟨by rw [sum_add_single, hα], by simp⟩
  · intro β hβ
    simp only [coe_filter, Finset.Nat.mem_antidiagonalTuple, Set.mem_ofPred_eq, not_lt] at hβ
    funext k; by_cases hk : k = i
    · subst hk; simp; omega
    · simp [hk]
  · intro α _
    funext k; simp

private theorem finrank_homCoeff_eq_card (j : ℕ) :
    Module.finrank ℂ (homCoeff m j) = 2 ^ m * (Finset.Nat.antidiagonalTuple m j).card := by
  rw [finrank_homCoeff, card_antidiagonalTuple]

/-- **The dimension of the kernel is `2^m` times the number of free indices**: if `L` lowers the
degree by `s` and maps `𝒫_{j+s}` onto `𝒫_j`, the kernel of `Lⁿ` on `𝒫_j` has dimension
`2^m |{β : |β| = j, β_i < sn}|`. -/
private theorem finrank_inf_ker_pow_eq {L : Module.End ℂ ((Fin m → ℕ) → ComplexClifford m)} {s : ℕ}
    (hL : ∀ j c, c ∈ homCoeff m j → ∀ γ, ∑ k, γ k + s ≠ j → L c γ = 0)
    (hsurj : ∀ j, ∀ d ∈ homCoeff m j, ∃ c ∈ homCoeff m (j + s), L c = d) (i : Fin m) (n j : ℕ) :
    Module.finrank ℂ (homCoeff m j ⊓ LinearMap.ker (L ^ n) : Submodule ℂ _) =
      2 ^ m * ((Finset.Nat.antidiagonalTuple m j).filter (fun β => β i < s * n)).card := by
  by_cases hj : j < s * n
  · rw [inf_eq_left.2 fun _ hc => LinearMap.mem_ker.2 (pow_eq_zero_of_homCoeff_of_lt hL hj hc),
      finrank_homCoeff_eq_card, filter_true_of_mem fun β hβ => ?_]
    rw [Finset.Nat.mem_antidiagonalTuple] at hβ
    have := single_le_sum (f := fun k => β k) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + s * n := ⟨j - s * n, by omega⟩
    have h := finrank_inf_ker_pow_add hL hsurj n j'
    have hc := card_filter_lt_add_card i (s * n) j'
    rw [finrank_homCoeff_eq_card, finrank_homCoeff_eq_card, ← hc, mul_add] at h
    omega

/-! ## Prescribing the free coefficients -/

/-- **An injective restriction between spaces of equal dimension is onto**: if a finite
dimensional space `K'` of coefficient functions meets the functions vanishing on `F` only in
`0`, and `dim K' = 2^m |F|`, every choice of values on `F` is taken by exactly one `c ∈ K'`. -/
private theorem exists_mem_eq_on_of_finrank {K' : Submodule ℂ ((Fin m → ℕ) → ComplexClifford m)}
    [FiniteDimensional ℂ K'] (F : Finset (Fin m → ℕ))
    (hzero : ∀ c ∈ K', (∀ β ∈ F, c β = 0) → c = 0)
    (hdim : Module.finrank ℂ K' = 2 ^ m * F.card) (f : (Fin m → ℕ) → ComplexClifford m) :
    ∃ c ∈ K', ∀ β ∈ F, c β = f β := by
  set R : K' →ₗ[ℂ] (F → ComplexClifford m) :=
    { toFun := fun c β => c.1 β.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective R := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    exact Subtype.ext (hzero c.1 c.2 fun β hβ => congrFun hc ⟨β, hβ⟩)
  have hfin : Module.finrank ℂ K' = Module.finrank ℂ (F → ComplexClifford m) := by
    rw [hdim, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      finrank_complexClifford, smul_eq_mul, mul_comm]
  obtain ⟨c, hc⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).1 hinj
    fun β => f β.1
  exact ⟨c.1, c.2, fun β hβ => congrFun hc ⟨β, hβ⟩⟩

/-- **The distributions with prescribed free coefficients**: if the normalized moments map a
space `K` of distributions isomorphically onto a space `K'` of coefficient functions, and `K'`
is parametrized by its values on `F`, then for every choice of values on `F` exactly one
`S ∈ K` has those coefficients. -/
private theorem existsUnique_mem_momentD_of_finrank {K : Submodule ℂ (CliffordDist m)}
    {K' : Submodule ℂ ((Fin m → ℕ) → ComplexClifford m)} [FiniteDimensional ℂ K']
    (hinj : Function.Injective (momentCoeffMap K))
    (hrange : LinearMap.range (momentCoeffMap K) = K')
    (F : Finset (Fin m → ℕ)) (hzero : ∀ c ∈ K', (∀ β ∈ F, c β = 0) → c = 0)
    (hdim : Module.finrank ℂ K' = 2 ^ m * F.card) (f : (Fin m → ℕ) → ComplexClifford m) :
    ∃! S : CliffordDist m, S ∈ K ∧ ∀ β ∈ F, momentD β S = momentCoeff β • f β := by
  have hmc : ∀ (S : K) β, momentD β S.1 = momentCoeff β • momentCoeffMap K S β := fun S β => by
    simp [momentCoeffMap, smul_smul, mul_inv_cancel₀ (momentCoeff_ne_zero β)]
  obtain ⟨c, hcK, hcf⟩ := exists_mem_eq_on_of_finrank F hzero hdim f
  obtain ⟨S, hS⟩ := (hrange ▸ hcK : c ∈ LinearMap.range (momentCoeffMap K))
  refine ⟨S.1, ⟨S.2, fun β hβ => by rw [hmc, hS, hcf β hβ]⟩, ?_⟩
  rintro T ⟨hTK, hTf⟩
  have hd : momentCoeffMap K (⟨T, hTK⟩ - S) = 0 := by
    refine hzero _ (hrange ▸ LinearMap.mem_range_self _ _) fun β hβ => ?_
    have h1 := hmc ⟨T, hTK⟩ β
    rw [hTf β hβ] at h1
    rw [map_sub, Pi.sub_apply, sub_eq_zero, hS, hcf β hβ]
    exact smul_right_injective _ (momentCoeff_ne_zero β) h1.symm
  rw [map_sub, sub_eq_zero] at hd
  exact congrArg Subtype.val (hinj hd)

/-! ## The theorem -/

private theorem mem_filter_antidiagonalTuple_iff (i : Fin m) (t j : ℕ) (β : Fin m → ℕ) :
    β ∈ (Finset.Nat.antidiagonalTuple m j).filter (fun β => β i < t) ↔
      β i < t ∧ ∑ k, β k = j := by
  rw [mem_filter, Finset.Nat.mem_antidiagonalTuple, and_comm]

/-- **The homogeneous null-solutions of `xⁿ`, parametrized** (`i` any coordinate): for every
degree `j` and every choice of coefficients `f β` on `F^n_j = {β : β_i < n, |β| = j}`, there is
exactly one continuous `S` with `xⁿS = 0`, homogeneous of degree `−m − j`, whose coefficients
there are `f β` (`momentD β S = momentCoeff β • f β`). -/
theorem existsUnique_vecMulD_iterate_eq_zero_homogeneous (i : Fin m) (n j : ℕ)
    (f : (Fin m → ℕ) → ComplexClifford m) :
    ∃! S : CliffordDist m, IsContinuousD S ∧ vecMulD^[n] S = 0 ∧
      eulerD S = (-(m : ℂ) - j) • S ∧
      ∀ β : Fin m → ℕ, β i < n → ∑ k, β k = j → momentD β S = momentCoeff β • f β := by
  have hm : 0 < m := i.pos
  have hdim := finrank_inf_ker_pow_eq (L := diracXiLin) (s := 1)
    (fun _ _ => diracXiCoeff_homCoeff) (fun j _ hd => surjective_diracXiCoeff hm j hd) i n j
  rw [one_mul] at hdim
  have hK : FiniteDimensional ℂ (homCoeff m j ⊓ LinearMap.ker (diracXiLin ^ n) :
      Submodule ℂ _) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _)
  simpa only [mem_homKerPow, mem_filter_antidiagonalTuple_iff, and_imp, and_assoc] using
    existsUnique_mem_momentD_of_finrank
      (injective_momentCoeffMap_homKerXPow hm n j) (range_momentCoeffMap_homKerXPow hm n j) _
      (fun c hc h0 => eq_zero_of_iterate_diracXiCoeff i n
        (by rw [← diracXiLin_pow_apply]; exact hc.2) fun β hβ => by
          by_cases hβj : ∑ k, β k = j
          · exact h0 β ((mem_filter_antidiagonalTuple_iff i n j β).2 ⟨hβ, hβj⟩)
          · exact hc.1 β hβj) hdim f

/-- **The homogeneous null-solutions of `r^{2n}`, parametrized** (`i` any coordinate): for every
degree `j` and every choice of coefficients `f β` on `H^n_j = {β : β_i < 2n, |β| = j}`, there
is exactly one continuous `S` with `r^{2n}S = 0`, homogeneous of degree `−m − j`, whose
coefficients there are `f β`. -/
theorem existsUnique_normSqMulD_iterate_eq_zero_homogeneous (i : Fin m) (n j : ℕ)
    (f : (Fin m → ℕ) → ComplexClifford m) :
    ∃! S : CliffordDist m, IsContinuousD S ∧ normSqMulD^[n] S = 0 ∧
      eulerD S = (-(m : ℂ) - j) • S ∧
      ∀ β : Fin m → ℕ, β i < 2 * n → ∑ k, β k = j → momentD β S = momentCoeff β • f β := by
  have hm : 0 < m := i.pos
  have hdim := finrank_inf_ker_pow_eq (L := lapXiLin) (s := 2)
    (fun _ _ => lapXiCoeff_homCoeff) (fun j _ hd => surjective_lapXiCoeff hm j hd) i n j
  have hK : FiniteDimensional ℂ (homCoeff m j ⊓ LinearMap.ker (lapXiLin ^ n) :
      Submodule ℂ _) :=
    Module.Finite.of_injective (Submodule.inclusion inf_le_left) (Submodule.inclusion_injective _)
  simpa only [mem_homKerPow, mem_filter_antidiagonalTuple_iff, and_imp, and_assoc] using
    existsUnique_mem_momentD_of_finrank
      (injective_momentCoeffMap_homKerR2Pow hm n j) (range_momentCoeffMap_homKerR2Pow hm n j) _
      (fun c hc h0 => eq_zero_of_iterate_lapXiCoeff i n
        (by rw [← lapXiLin_pow_apply]; exact hc.2) fun β hβ => by
          by_cases hβj : ∑ k, β k = j
          · exact h0 β ((mem_filter_antidiagonalTuple_iff i (2 * n) j β).2 ⟨hβ, hβj⟩)
          · exact hc.1 β hβj) hdim f

/-! ## `n = 1`: Theorem 5.10 (1)–(2) -/

/-- **For `n = 1`, Theorem 5.10 (1)**: `F¹_j = F_j`, since `β_i < 1 ↔ β_i = 0`; read off
`existsUnique_vecMulD_iterate_eq_zero_homogeneous` at `n = 1`. -/
theorem existsUnique_vecMulD_eq_zero_homogeneous (i : Fin m) (j : ℕ)
    (f : (Fin m → ℕ) → ComplexClifford m) :
    ∃! S : CliffordDist m, IsContinuousD S ∧ vecMulD S = 0 ∧
      eulerD S = (-(m : ℂ) - j) • S ∧
      ∀ β : Fin m → ℕ, β i = 0 → ∑ k, β k = j → momentD β S = momentCoeff β • f β := by
  simpa only [Function.iterate_one, Nat.lt_one_iff] using
    existsUnique_vecMulD_iterate_eq_zero_homogeneous i 1 j f

/-- **For `n = 1`, Theorem 5.10 (2)**: `H¹_j = H_j`, since `β_i < 2 ↔ β_i ≤ 1`; read off
`existsUnique_normSqMulD_iterate_eq_zero_homogeneous` at `n = 1`. -/
theorem existsUnique_normSqMulD_eq_zero_homogeneous (i : Fin m) (j : ℕ)
    (f : (Fin m → ℕ) → ComplexClifford m) :
    ∃! S : CliffordDist m, IsContinuousD S ∧ normSqMulD S = 0 ∧
      eulerD S = (-(m : ℂ) - j) • S ∧
      ∀ β : Fin m → ℕ, β i ≤ 1 → ∑ k, β k = j → momentD β S = momentCoeff β • f β := by
  simpa only [Function.iterate_one, mul_one, Nat.lt_succ_iff] using
    existsUnique_normSqMulD_iterate_eq_zero_homogeneous i 1 j f

end DivisionByX
