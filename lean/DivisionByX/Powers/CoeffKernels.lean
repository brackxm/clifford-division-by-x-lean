/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import DivisionByX.Kernel.PointMultiplication
import DivisionByX.Kernel.HomogeneousPoint
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Homogeneous coefficient functions and the abstract kernel count

* `finrank_complexClifford` — `dim_ℂ (ℂ ⊗ ℝ_{0,m}) = 2^m`;
* `eq_zero_of_isMonogenicCoeff`, `eq_zero_of_isHarmonicCoeff` — a left monogenic (harmonic)
  coefficient function vanishing on `β_i = 0` (`β_i ≤ 1`) vanishes; the base of the induction
  in `DivisionByX.Powers.Parametrization`;
* `homCoeff`, `finrank_homCoeff` — `𝒫_j`, the coefficient functions `c` of the
  `ℂ ⊗ ℝ_{0,m}`-valued polynomials `P = ∑_β ξ^β c_β` homogeneous of degree `j`, has dimension
  `2^m · C(m + j − 1, j)`;
* `diracXiLin`, `lapXiLin` — `∂_ξ` and `Δ_ξ` as linear maps;
* `finrank_inf_ker_pow_add` — for a map lowering the degree by `s` and onto, the kernel of its
  `n`-th power on `𝒫_{j+sn}` has dimension `dim 𝒫_{j+sn} − dim 𝒫_j` (rank–nullity; the powers
  lower the degree by `sn`, `pow_mem_homCoeff`, and are onto, `exists_pow_eq_of_homCoeff`).
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis Finset

variable {m : ℕ}

theorem update_add_single_self (i : Fin m) (γ : Fin m → ℕ) :
    Function.update (γ + Pi.single i 1) i 0 = Function.update γ i 0 := by
  ext k; by_cases hk : k = i <;> simp [Function.update, hk]

theorem update_add_single_of_ne {i j : Fin m} (hj : j ≠ i) (γ : Fin m → ℕ) :
    Function.update (γ + Pi.single j 1) i 0 = Function.update γ i 0 + Pi.single j 1 := by
  ext k; by_cases hk : k = i
  · subst hk; simp [Function.update, Ne.symm hj]
  · simp [Function.update, hk]

/-- **Uniqueness of the extension**: a left monogenic coefficient function vanishing on
`{β : β_i = 0}` vanishes. -/
theorem eq_zero_of_isMonogenicCoeff (i : Fin m) {c : (Fin m → ℕ) → ComplexClifford m}
    (hmono : IsMonogenicCoeff c) (h0 : ∀ β, β i = 0 → c β = 0) : c = 0 := by
  suffices h : ∀ n β, β i = n → c β = 0 from funext fun β => h _ β rfl
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro β hβ
    set γ := Function.update β i n
    have hγ : γ + Pi.single i 1 = β := by
      ext k; by_cases hk : k = i
      · subst hk; simp [γ, hβ]
      · simp [γ, Function.update, hk]
    have h1 := hmono γ
    rw [← add_sum_erase _ _ (mem_univ i), hγ, sum_eq_zero (fun j hj => by
      rw [ih _ (by simp [γ, Ne.symm (ne_of_mem_erase hj)]), mul_zero, smul_zero]),
      add_zero, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exact absurd h1 (by norm_cast)
    · exact eq_zero_of_cliffordE_mul_eq_zero h1

/-- **Uniqueness of the extension**: a harmonic coefficient function vanishing on
`{β : β_i ≤ 1}` vanishes. -/
theorem eq_zero_of_isHarmonicCoeff (i : Fin m) {c : (Fin m → ℕ) → ComplexClifford m}
    (hharm : IsHarmonicCoeff c) (h0 : ∀ β, β i ≤ 1 → c β = 0) : c = 0 := by
  suffices h : ∀ n β, β i = n → c β = 0 from funext fun β => h _ β rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro β hβ
    by_cases hn : n ≤ 1
    · exact h0 β (hβ ▸ hn)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    set γ := Function.update β i k
    have hγ : γ + Pi.single i 1 + Pi.single i 1 = β := by
      ext l; by_cases hl : l = i
      · subst hl; simp [γ, hβ]
      · simp [γ, Function.update, hl]
    have h1 := hharm γ
    rw [← add_sum_erase _ _ (mem_univ i), hγ, sum_eq_zero (fun j hj => by
      rw [ih k (by omega) _ (by simp [γ, Ne.symm (ne_of_mem_erase hj)]), smul_zero]),
      add_zero, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · refine absurd h1 ?_
      simp only [γ, Function.update_self]
      exact_mod_cast (by positivity : (k + 1) * (k + 2) ≠ 0)
    · exact h1

/-- **`dim_ℂ (ℂ ⊗ ℝ_{0,m}) = 2^m`**, by Chevalley's basis `e_I`, `I ⊆ {1, …, m}`. -/
theorem finrank_complexClifford : Module.finrank ℂ (ComplexClifford m) = 2 ^ m := by
  rw [Module.finrank_eq_card_basis (complexCliffordBasisC m), Fintype.card_finset,
    Fintype.card_fin]

/-! ## Homogeneous coefficient functions -/

variable (m) in

/-- `𝒫_j`: the coefficient functions of the polynomials homogeneous of degree `j`. -/
def homCoeff (j : ℕ) : Submodule ℂ ((Fin m → ℕ) → ComplexClifford m) where
  carrier := {c | ∀ β, ∑ k, β k ≠ j → c β = 0}
  add_mem' := fun ha hb β hβ => by simp [ha β hβ, hb β hβ]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun a c hc β hβ => by simp [hc β hβ]

variable (m) in

/-- `𝒫_j ≃ (ℂ ⊗ ℝ_{0,m})^{|β| = j}`. -/
private noncomputable def homCoeffEquiv (j : ℕ) :
    homCoeff m j ≃ₗ[ℂ] (Finset.Nat.antidiagonalTuple m j → ComplexClifford m) where
  toFun c β := c.1 β.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun g := ⟨fun β => if h : β ∈ Finset.Nat.antidiagonalTuple m j then g ⟨β, h⟩ else 0,
    fun β hβ => dite_eq_right fun h => hβ (Finset.Nat.mem_antidiagonalTuple.1 h)⟩
  left_inv c := by
    refine Subtype.ext (funext fun β => ?_)
    by_cases h : β ∈ Finset.Nat.antidiagonalTuple m j
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact (c.2 β fun h' => h (Finset.Nat.mem_antidiagonalTuple.2 h')).symm
  right_inv g := by
    funext β
    simp [β.2]

/-- The number of multi-indices of degree `j` in `m` variables is `C(m + j − 1, j)`. -/
theorem card_antidiagonalTuple (j : ℕ) :
    (Finset.Nat.antidiagonalTuple m j).card = (m + j - 1).choose j := by
  classical
  have hs : (univ : Finset (Fin m)).card = m := by rw [card_univ, Fintype.card_fin]
  conv_rhs => rw [← hs]
  rw [← card_finsuppAntidiag_nat_eq_choose]
  refine card_nbij' (fun β => Finsupp.equivFunOnFinite.symm β) (fun f => ⇑f) ?_ ?_ ?_ ?_
  · intro β hβ
    rw [mem_coe, Finset.Nat.mem_antidiagonalTuple] at hβ
    rw [mem_coe, mem_finsuppAntidiag]
    exact ⟨by simpa using hβ, fun _ _ => mem_univ _⟩
  · intro f hf
    rw [mem_coe, mem_finsuppAntidiag] at hf
    rw [mem_coe, Finset.Nat.mem_antidiagonalTuple, ← hf.1]
  · intro β _; simp
  · intro f _; simp

instance (j : ℕ) : Module.Finite ℂ (homCoeff m j) :=
  Module.Finite.equiv (homCoeffEquiv m j).symm

/-- **`dim 𝒫_j = 2^m · C(m + j − 1, j)`**. -/
theorem finrank_homCoeff (j : ℕ) :
    Module.finrank ℂ (homCoeff m j) = 2 ^ m * (m + j - 1).choose j := by
  rw [LinearEquiv.finrank_eq (homCoeffEquiv m j), Module.finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_coe, card_antidiagonalTuple, finrank_complexClifford,
    smul_eq_mul, mul_comm]

/-! ## `∂_ξ` and `Δ_ξ` as linear maps -/

/-- `∂_ξ` on coefficient functions. -/
noncomputable def diracXiLin : Module.End ℂ ((Fin m → ℕ) → ComplexClifford m) where
  toFun := diracXiCoeff
  map_add' c d := by
    funext γ
    simp only [diracXiCoeff, Pi.add_apply, mul_add, smul_add, sum_add_distrib]
  map_smul' a c := by
    funext γ
    simp only [diracXiCoeff, Pi.smul_apply, mul_smul_comm, smul_sum, RingHom.id_apply]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

/-- `Δ_ξ` on coefficient functions. -/
noncomputable def lapXiLin : Module.End ℂ ((Fin m → ℕ) → ComplexClifford m) where
  toFun := lapXiCoeff
  map_add' c d := by
    funext γ
    simp only [lapXiCoeff, Pi.add_apply, smul_add, sum_add_distrib]
  map_smul' a c := by
    funext γ
    simp only [lapXiCoeff, Pi.smul_apply, smul_sum, RingHom.id_apply]
    exact sum_congr rfl fun _ _ => smul_comm _ _ _

theorem diracXiLin_pow_apply (n : ℕ) (c : (Fin m → ℕ) → ComplexClifford m) :
    (diracXiLin ^ n) c = diracXiCoeff^[n] c := by
  rw [pow_apply_eq_iterate]; rfl

theorem lapXiLin_pow_apply (n : ℕ) (c : (Fin m → ℕ) → ComplexClifford m) :
    (lapXiLin ^ n) c = lapXiCoeff^[n] c := by
  rw [pow_apply_eq_iterate]; rfl

/-- `∂_ξ` lowers the degree by one: on `𝒫_j`, `(∂_ξP)_γ = 0` unless `|γ| + 1 = j`. -/
theorem diracXiCoeff_homCoeff {j : ℕ} {c : (Fin m → ℕ) → ComplexClifford m}
    (hc : c ∈ homCoeff m j) (γ : Fin m → ℕ) (hγ : ∑ k, γ k + 1 ≠ j) : diracXiCoeff c γ = 0 :=
  sum_eq_zero fun k _ => by rw [hc _ (by rwa [sum_add_single]), mul_zero, smul_zero]

/-- `Δ_ξ` lowers the degree by two. -/
theorem lapXiCoeff_homCoeff {j : ℕ} {c : (Fin m → ℕ) → ComplexClifford m}
    (hc : c ∈ homCoeff m j) (γ : Fin m → ℕ) (hγ : ∑ k, γ k + 2 ≠ j) : lapXiCoeff c γ = 0 :=
  sum_eq_zero fun k _ => by
    rw [hc _ (by rwa [sum_add_single, sum_add_single, add_assoc]), smul_zero]

/-! ## The abstract count -/

section Abstract

variable {L : Module.End ℂ ((Fin m → ℕ) → ComplexClifford m)} {s : ℕ}

private theorem pow_apply_eq_zero_of_homCoeff
    (hL : ∀ j c, c ∈ homCoeff m j → ∀ γ, ∑ k, γ k + s ≠ j → L c γ = 0) (n : ℕ) :
    ∀ j c, c ∈ homCoeff m j → ∀ γ, ∑ k, γ k + s * n ≠ j → (L ^ n) c γ = 0 := by
  induction n with
  | zero => intro j c hc γ hγ; exact hc γ (by simpa using hγ)
  | succ n ih =>
    intro j c hc γ hγ
    rw [pow_succ', mul_apply_eq_comp]
    by_cases hj : s * n ≤ j
    · exact hL (j - s * n) _ (fun β hβ => ih j c hc β (by omega)) γ
        (by rw [mul_add, mul_one] at hγ; omega)
    · have h0 : (L ^ n) c = 0 := funext fun β => ih j c hc β (by omega)
      rw [h0, map_zero, Pi.zero_apply]

private theorem pow_mem_homCoeff (hL : ∀ j c, c ∈ homCoeff m j → ∀ γ, ∑ k, γ k + s ≠ j → L c γ = 0)
    (n j : ℕ) {c : (Fin m → ℕ) → ComplexClifford m} (hc : c ∈ homCoeff m (j + s * n)) :
    (L ^ n) c ∈ homCoeff m j :=
  fun γ hγ => pow_apply_eq_zero_of_homCoeff hL n _ c hc γ (by omega)

theorem pow_eq_zero_of_homCoeff_of_lt
    (hL : ∀ j c, c ∈ homCoeff m j → ∀ γ, ∑ k, γ k + s ≠ j → L c γ = 0)
    {n j : ℕ} (hj : j < s * n) {c : (Fin m → ℕ) → ComplexClifford m} (hc : c ∈ homCoeff m j) :
    (L ^ n) c = 0 :=
  funext fun γ => pow_apply_eq_zero_of_homCoeff hL n j c hc γ (by omega)

private theorem exists_pow_eq_of_homCoeff
    (hsurj : ∀ j, ∀ d ∈ homCoeff m j, ∃ c ∈ homCoeff m (j + s), L c = d) (n : ℕ) :
    ∀ j, ∀ d ∈ homCoeff m j, ∃ c ∈ homCoeff m (j + s * n), (L ^ n) c = d := by
  induction n with
  | zero => intro j d hd; exact ⟨d, by simpa using hd, by simp⟩
  | succ n ih =>
    intro j d hd
    obtain ⟨c₁, hc₁, rfl⟩ := hsurj j d hd
    obtain ⟨c, hc, rfl⟩ := ih (j + s) c₁ hc₁
    refine ⟨c, (show j + s + s * n = j + s * (n + 1) by ring) ▸ hc, ?_⟩
    rw [pow_succ', mul_apply_eq_comp]

/-- **Rank–nullity for a surjective step**: if `L` lowers the degree by `s` and maps `𝒫_{j+s}`
onto `𝒫_j`, then `dim (𝒫_{j+sn} ∩ ker Lⁿ) + dim 𝒫_j = dim 𝒫_{j+sn}`. -/
theorem finrank_inf_ker_pow_add
    (hL : ∀ j c, c ∈ homCoeff m j → ∀ γ, ∑ k, γ k + s ≠ j → L c γ = 0)
    (hsurj : ∀ j, ∀ d ∈ homCoeff m j, ∃ c ∈ homCoeff m (j + s), L c = d) (n j : ℕ) :
    Module.finrank ℂ (homCoeff m (j + s * n) ⊓ LinearMap.ker (L ^ n) : Submodule ℂ _) +
        Module.finrank ℂ (homCoeff m j) = Module.finrank ℂ (homCoeff m (j + s * n)) := by
  set Φ : homCoeff m (j + s * n) →ₗ[ℂ] homCoeff m j :=
    (L ^ n).restrict fun c hc => pow_mem_homCoeff hL n j hc
  have hΦ : LinearMap.range Φ = ⊤ := by
    refine LinearMap.range_eq_top.2 fun d => ?_
    obtain ⟨c, hc, hcd⟩ := exists_pow_eq_of_homCoeff hsurj n j d.1 d.2
    exact ⟨⟨c, hc⟩, Subtype.ext hcd⟩
  have hker : LinearMap.ker Φ ≃ₗ[ℂ]
      (homCoeff m (j + s * n) ⊓ LinearMap.ker (L ^ n) : Submodule ℂ _) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, by
        have h := x.2
        rw [LinearMap.mem_ker] at h
        exact LinearMap.mem_ker.2 (congrArg Subtype.val h)⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, by
        rw [LinearMap.mem_ker]
        exact Subtype.ext y.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hΦ, finrank_top, hker.finrank_eq] at h
  omega

end Abstract

end DivisionByX
