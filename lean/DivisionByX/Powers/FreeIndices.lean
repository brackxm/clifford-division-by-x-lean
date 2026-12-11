/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

/-!
# Counting the free coefficients

The multi-indices that parametrize the homogeneous null-solutions of `x` (`β_i = 0`) and of `r²`
(`β_i ≤ 1`), and their numbers.

* `freeIndices`, `card_freeIndices` — `{β : β_i = 0, |β| = j}` has `C(m + j − 2, j)` elements;
* `freeIndicesHarm`, `card_freeIndicesHarm` — `{β : β_i ≤ 1, |β| = j}` has
  `C(m + j − 2, j) + C(m + j − 3, j − 1)` elements for `j ≥ 1`.
-/

@[expose] public section

namespace DivisionByX

open Finset

variable {m : ℕ}

theorem sum_update_zero_add (i : Fin m) (β : Fin m → ℕ) :
    ∑ k, Function.update β i 0 k + β i = ∑ k, β k := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun k => β k) (mem_univ i)]
  simp only [Function.update_self, zero_add]
  rw [add_comm, sum_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]]

/-- **The free coefficients** of a homogeneous left monogenic polynomial of degree `j`: the
multi-indices `β` with `β_i = 0` and `|β| = j`. -/
def freeIndices (i : Fin m) (j : ℕ) : Finset (Fin m → ℕ) :=
  (Finset.Nat.antidiagonalTuple m j).filter fun β => β i = 0

/-- **Their number** is `C(m + j − 2, j)` (`m ≥ 1`): the multi-indices of degree `j` in the
`m − 1` other variables. -/
theorem card_freeIndices (i : Fin m) (j : ℕ) :
    (freeIndices i j).card = (m - 1 + j - 1).choose j := by
  classical
  have hs : ((univ : Finset (Fin m)).erase i).card = m - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
  rw [← hs, ← card_finsuppAntidiag_nat_eq_choose]
  refine card_nbij' (fun β => Finsupp.equivFunOnFinite.symm β) (fun f => ⇑f) ?_ ?_ ?_ ?_
  · intro β hβ
    rw [mem_coe, freeIndices, mem_filter, Finset.Nat.mem_antidiagonalTuple] at hβ
    rw [mem_coe, mem_finsuppAntidiag]
    refine ⟨?_, fun k hk => ?_⟩
    · rw [← hβ.1, ← add_sum_erase _ _ (mem_univ i)]; simp [hβ.2]
    · rw [Finsupp.mem_support_iff] at hk
      exact mem_erase.2 ⟨fun h => hk (by simp [h, hβ.2]), mem_univ k⟩
  · intro f hf
    rw [mem_coe, mem_finsuppAntidiag] at hf
    rw [mem_coe, freeIndices, mem_filter, Finset.Nat.mem_antidiagonalTuple]
    have hi : f i = 0 := by
      by_contra h
      exact (notMem_erase i univ) (hf.2 (Finsupp.mem_support_iff.2 h))
    refine ⟨?_, hi⟩
    rw [← hf.1, ← add_sum_erase _ _ (mem_univ i)]
    simp [hi]
  · intro β _; simp
  · intro f _; simp

/-- The free coefficients of a homogeneous harmonic polynomial of degree `j`: `β_i ≤ 1`,
`|β| = j`. -/
def freeIndicesHarm (i : Fin m) (j : ℕ) : Finset (Fin m → ℕ) :=
  (Finset.Nat.antidiagonalTuple m j).filter fun β => β i ≤ 1

/-- **Their number** is `C(m + j − 2, j) + C(m + j − 3, j − 1)` for `j ≥ 1`: those with `β_i = 0`
in degree `j`, and those with `β_i = 1`, matched with `β_i = 0` in degree `j − 1`. -/
theorem card_freeIndicesHarm (i : Fin m) (k : ℕ) :
    (freeIndicesHarm i (k + 1)).card = (freeIndices i (k + 1)).card + (freeIndices i k).card := by
  classical
  have hsplit : freeIndicesHarm i (k + 1) = freeIndices i (k + 1) ∪
      ((Finset.Nat.antidiagonalTuple m (k + 1)).filter fun β => β i = 1) := by
    ext β
    simp only [freeIndicesHarm, freeIndices, mem_union, mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      rcases (show β i = 0 ∨ β i = 1 by omega) with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, h⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
  rw [hsplit, card_union_of_disjoint (disjoint_left.2 fun β h0 h1 => by
    simp only [freeIndices, mem_filter] at h0 h1; omega)]
  congr 1
  refine card_nbij' (fun β => Function.update β i 0) (fun α => α + Pi.single i 1) ?_ ?_ ?_ ?_
  · intro β hβ
    rw [mem_coe, mem_filter, Finset.Nat.mem_antidiagonalTuple] at hβ
    rw [mem_coe, freeIndices, mem_filter, Finset.Nat.mem_antidiagonalTuple]
    refine ⟨?_, by simp⟩
    have := sum_update_zero_add i β
    simp only at this ⊢
    omega
  · intro α hα
    rw [mem_coe, freeIndices, mem_filter, Finset.Nat.mem_antidiagonalTuple] at hα
    rw [mem_coe, mem_filter, Finset.Nat.mem_antidiagonalTuple]
    refine ⟨?_, by simp [hα.2]⟩
    simp only [Pi.add_apply, sum_add_distrib, Finset.sum_pi_single']
    simp [hα.1]
  · intro β hβ
    rw [mem_coe, mem_filter] at hβ
    ext l; by_cases hl : l = i
    · subst hl; simp [hβ.2]
    · simp [Function.update, hl]
  · intro α hα
    rw [mem_coe, freeIndices, mem_filter] at hα
    ext l; by_cases hl : l = i
    · subst hl; simp [hα.2]
    · simp [Function.update, hl]

end DivisionByX

end
