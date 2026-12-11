/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Euclidean.Basis

/-!
# The multiplication table of the Clifford monomials

`Euclidean/Basis.lean` identifies the canonical basis of `Cl_{0,n}` with the ordered
monomials `e_S = e_{i₁} ⋯ e_{i_k}`, `S = {i₁ < ⋯ < i_k}`.  This file supplies how two of them
multiply:

`e_S * e_T = (-1) ^ (|S ∩ T| + #{(s, t) ∈ S × T : t < s}) • e_{S ∆ T}`

(`euclideanCliffordMonomial_mul`).  One sign per generator of `S` that has to move past a
smaller generator of `T`, and one per `eᵢ² = -1`.  This is the classical definition of the
product on the basis `e_A` [BDS82, 1.3, eq. (1.1), p. 2]:
`e_A e_B = (-1)^{n(A ∩ B)} (-1)^{p(A,B)} e_{A △ B}` with
`p(A, B) = ∑_{j ∈ B} #{i ∈ A : i > j}` (for the negative-definite case `s = 0`), which is the
exponent here written as a sum over `S`.

Consequences proved here:

* `euclideanCliffordMonomial_mul_eq_neg_one_pow`: the rule in the book's form, with `p(A, B)`
  summed over `B`;
* `euclideanCliffordMonomial_mul_self`: `e_S * e_S = (-1) ^ (|S| + C(|S|, 2))`, so every
  monomial is invertible with inverse `± e_S`;
* `euclideanCliffordMonomial_sq_sign`: the exponent is `|S| (|S| + 1) / 2`, the sign
  given for the conjugation `ē_A = (-1)^{n(A)(n(A)+1)/2} e_A` [BDS82, 1.10, p. 7];
* `gen_mul_euclideanCliffordMonomial`: a single generator toggles its index in or out of
  `S`, with the sign counting the smaller indices it passes.

The scalar-part consequences — `⟨e_S e_T⟩₀ = 0` for `S ≠ T`, and positive definiteness of the
scalar part of `ā a` — live in `Polynomial/FischerScalarPart.lean`, next to the conjugation.

## Method

Everything is induction on the *smallest* element, by mathlib's `Finset.induction_on_min`.
The key step is `euclideanCliffordMonomial_insert_of_lt`: inserting an element below all of `S`
prepends its generator, because `Finset.sort_insert` prepends the index.
-/

@[expose] public section

noncomputable section

open scoped symmDiff
open Finset

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ### Finset preliminaries -/

/-- Toggling one element: `S ∆ {i}` removes `i` if present and inserts it otherwise. -/
theorem symmDiff_singleton_eq (s : Finset (Fin n)) (i : Fin n) :
    s ∆ {i} = if i ∈ s then s.erase i else insert i s := by
  split_ifs with h <;> ext j <;> simp only [mem_symmDiff, mem_singleton, mem_erase, mem_insert]
  · constructor
    · rintro (⟨hj, hji⟩ | ⟨rfl, hj⟩)
      · exact ⟨hji, hj⟩
      · exact absurd h hj
    · rintro ⟨hji, hj⟩; exact Or.inl ⟨hj, hji⟩
  · constructor
    · rintro (⟨hj, _⟩ | ⟨rfl, _⟩)
      · exact Or.inr hj
      · exact Or.inl rfl
    · rintro (rfl | hj)
      · exact Or.inr ⟨rfl, h⟩
      · exact Or.inl ⟨hj, fun hji => h (hji ▸ hj)⟩

/-- The number of strictly smaller partners summed over a finset is `C(|S|, 2)`. -/
theorem sum_card_filter_lt (s : Finset (Fin n)) :
    ∑ x ∈ s, (s.filter (· < x)).card = s.card.choose 2 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
      have ha' : a ∉ s := fun h => lt_irrefl a (ha a h)
      have h1 : (insert a s).filter (· < a) = s := by
        ext x; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hx, hlt⟩
          · exact absurd hlt (lt_irrefl _)
          · exact hx
        · intro hx; exact ⟨Or.inr hx, ha x hx⟩
      have h2 : ∀ x ∈ s, (insert a s).filter (· < x) = s.filter (· < x) := by
        intro x hx; ext y; simp only [mem_filter, mem_insert]
        constructor
        · rintro ⟨rfl | hy, hlt⟩
          · exact absurd (lt_trans hlt (ha x hx)) (lt_irrefl _)
          · exact ⟨hy, hlt⟩
        · rintro ⟨hy, hlt⟩; exact ⟨Or.inr hy, hlt⟩
      rw [sum_insert ha', h1, sum_congr rfl (fun x hx => by rw [h2 x hx]), ih,
        card_insert_of_notMem ha', Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-! ### The monomials -/

/-- Inserting an index below every index of `S` prepends its generator to `e_S`. -/
theorem euclideanCliffordMonomial_insert_of_lt {s : Finset (Fin n)} {a : Fin n}
    (h : ∀ x ∈ s, a < x) (ha : a ∉ s) :
    euclideanCliffordMonomial n (insert a s) =
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector a) *
        euclideanCliffordMonomial n s := by
  unfold euclideanCliffordMonomial
  rw [Finset.sort_insert _ (fun x hx => (h x hx).le) ha, List.map_cons, List.prod_cons]

@[simp]
theorem euclideanCliffordMonomial_empty :
    euclideanCliffordMonomial n ∅ = 1 := by
  simp [euclideanCliffordMonomial]

@[simp]
theorem euclideanCliffordMonomial_singleton (i : Fin n) :
    euclideanCliffordMonomial n {i} =
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) := by
  simp [euclideanCliffordMonomial]

/-- **A generator times a monomial.**  `eᵢ` toggles `i` in `S`; the sign counts the indices of
`S` below `i` that it passes, plus one if it meets itself (`eᵢ² = -1`). -/
theorem gen_mul_euclideanCliffordMonomial (i : Fin n) (s : Finset (Fin n)) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
        euclideanCliffordMonomial n s =
      ((-1 : ℝ) ^ ((s.filter (· < i)).card + if i ∈ s then 1 else 0)) •
        euclideanCliffordMonomial n (s ∆ {i}) := by
  induction s using Finset.induction_on_min with
  | empty => simp [symmDiff_singleton_eq]
  | insert a s ha ih =>
      have has : a ∉ s := fun h => lt_irrefl a (ha a h)
      rw [euclideanCliffordMonomial_insert_of_lt ha has]
      rcases lt_trichotomy i a with hia | rfl | hai
      · -- `i < a`: `i` goes in front of everything and nothing moves.
        have hi : i ∉ insert a s := by
          simp only [mem_insert, not_or]
          exact ⟨hia.ne, fun h => lt_asymm hia (ha i h)⟩
        have hfilter : (insert a s).filter (· < i) = ∅ := by
          ext x; simp only [mem_filter, mem_insert, notMem_empty, iff_false, not_and]
          rintro (rfl | hx) hlt
          · exact lt_asymm hia hlt
          · exact lt_asymm (lt_trans hia (ha x hx)) hlt
        rw [hfilter, card_empty, ite_eq_right hi, add_zero, pow_zero, one_smul,
          symmDiff_singleton_eq, ite_eq_right hi,
          euclideanCliffordMonomial_insert_of_lt (fun x hx => by
            rcases mem_insert.1 hx with rfl | hx
            · exact hia
            · exact lt_trans hia (ha x hx)) hi,
          euclideanCliffordMonomial_insert_of_lt ha has]
      · -- `i = a`: the two generators meet, `eᵢ² = -1`.
        have hfilter : (insert i s).filter (· < i) = ∅ := by
          ext x; simp only [mem_filter, mem_insert, notMem_empty, iff_false, not_and]
          rintro (rfl | hx) hlt
          · exact lt_irrefl _ hlt
          · exact lt_asymm (ha x hx) hlt
        have hsq := (standardCliffordFrame n).gen_sq i
        simp only [standardCliffordFrame_vec] at hsq
        rw [← mul_assoc, hsq, hfilter, card_empty,
          ite_eq_left (mem_insert_self i s), zero_add, pow_one, symmDiff_singleton_eq,
          ite_eq_left (mem_insert_self i s), erase_insert has, neg_one_smul, neg_one_mul]
      · -- `a < i`: `eᵢ` anticommutes past `eₐ`, then the induction hypothesis applies.
        have hne : a ≠ i := hai.ne
        have hanti :
            CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
              CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector a) =
            -(CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector a) *
              CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) :=
          eq_neg_of_add_eq_zero_left ((standardCliffordFrame n).gen_anticommute hne.symm)
        have hnot : a ∉ s ∆ {i} := by
          rw [symmDiff_singleton_eq]; split_ifs with hi
          · exact fun h => has (mem_of_mem_erase h)
          · simp only [mem_insert, not_or]; exact ⟨hne, has⟩
        have hlt : ∀ x ∈ s ∆ {i}, a < x := by
          intro x hx
          rcases mem_symmDiff.1 hx with ⟨hx, _⟩ | ⟨hx, _⟩
          · exact ha x hx
          · rw [mem_singleton.1 hx]; exact hai
        have hsd : insert a (s ∆ {i}) = (insert a s) ∆ {i} := by
          ext x; simp only [mem_insert, mem_symmDiff, mem_singleton]
          constructor
          · rintro (rfl | ⟨hx, hxi⟩ | ⟨rfl, hx⟩)
            · exact Or.inl ⟨Or.inl rfl, hne⟩
            · exact Or.inl ⟨Or.inr hx, hxi⟩
            · exact Or.inr ⟨rfl, fun h => h.elim (fun h => hne h.symm) hx⟩
          · rintro (⟨rfl | hx, hxi⟩ | ⟨rfl, hx⟩)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl ⟨hx, hxi⟩)
            · exact Or.inr (Or.inr ⟨rfl, fun h => hx (Or.inr h)⟩)
        have hfilter : (insert a s).filter (· < i) = insert a (s.filter (· < i)) := by
          rw [filter_insert, ite_eq_left hai]
        have hite : (if i ∈ insert a s then (1 : ℕ) else 0) = if i ∈ s then 1 else 0 := by
          simp only [mem_insert, hne.symm, false_or]
        rw [← mul_assoc, hanti, neg_mul, mul_assoc, ih, mul_smul_comm, ← hsd,
          euclideanCliffordMonomial_insert_of_lt hlt hnot, hfilter,
          card_insert_of_notMem (fun h => has (mem_filter.1 h).1), hite, ← neg_smul]
        congr 1
        rw [show (s.filter (· < i)).card + 1 + (if i ∈ s then 1 else 0) =
            ((s.filter (· < i)).card + (if i ∈ s then 1 else 0)) + 1 by ring, pow_succ]
        ring

/-- The sign of `e_S * e_T`: one `-1` per common index (`eᵢ² = -1`) and one per pair
`(s, t) ∈ S × T` with `t < s` (an anticommutation), the pairs counted index by index of `S`. -/
def euclideanMonomialSign (s t : Finset (Fin n)) : ℝ :=
  (-1) ^ ((s ∩ t).card + ∑ x ∈ s, (t.filter (· < x)).card)

/-- **The multiplication table of the Clifford monomials.**
`e_S * e_T = ± e_{S ∆ T}`, with the sign `euclideanMonomialSign S T`. -/
theorem euclideanCliffordMonomial_mul (s t : Finset (Fin n)) :
    euclideanCliffordMonomial n s * euclideanCliffordMonomial n t =
      euclideanMonomialSign s t • euclideanCliffordMonomial n (s ∆ t) := by
  induction s using Finset.induction_on_min with
  | empty =>
      rw [euclideanCliffordMonomial_empty, one_mul, ← Finset.bot_eq_empty, bot_symmDiff]
      simp [euclideanMonomialSign]
  | insert a s ha ih =>
      have has : a ∉ s := fun h => lt_irrefl a (ha a h)
      rw [euclideanCliffordMonomial_insert_of_lt ha has, mul_assoc, ih, mul_smul_comm,
        gen_mul_euclideanCliffordMonomial, smul_smul]
      have hsd : (s ∆ t) ∆ {a} = (insert a s) ∆ t := by
        rw [symmDiff_comm (s ∆ t), ← symmDiff_assoc, symmDiff_comm {a} s,
          symmDiff_singleton_eq, ite_eq_right has]
      have hfilter : (s ∆ t).filter (· < a) = t.filter (· < a) := by
        ext x; simp only [mem_filter, mem_symmDiff]
        constructor
        · rintro ⟨⟨hx, _⟩ | ⟨hx, _⟩, hlt⟩
          · exact absurd (ha x hx) (lt_asymm hlt)
          · exact ⟨hx, hlt⟩
        · rintro ⟨hx, hlt⟩
          exact ⟨Or.inr ⟨hx, fun h => lt_asymm hlt (ha x h)⟩, hlt⟩
      have hite : (if a ∈ s ∆ t then (1 : ℕ) else 0) = if a ∈ t then 1 else 0 := by
        simp [mem_symmDiff, has]
      rw [hsd, hfilter, hite]
      congr 1
      unfold euclideanMonomialSign
      rw [← pow_add, sum_insert has]
      congr 1
      by_cases hat : a ∈ t
      · rw [insert_inter_of_mem hat, card_insert_of_notMem (fun h => has (mem_inter.1 h).1),
          ite_eq_left hat]
        omega
      · rw [insert_inter_of_notMem hat, ite_eq_right hat]
        omega

/-- **The product rule (1.1) of [BDS82, 1.3, p. 2] in the book's form**, `s = 0`:
`e_A e_B = (−1)^{n(A∩B)} (−1)^{p(A,B)} e_{A△B}`, `p(A, B) = ∑_{j∈B} #{i ∈ A : i > j}`; the
anticommutations counted index by index of `B`, where `euclideanMonomialSign` counts them by `A`. -/
theorem euclideanCliffordMonomial_mul_eq_neg_one_pow (A B : Finset (Fin n)) :
    euclideanCliffordMonomial n A * euclideanCliffordMonomial n B =
      ((-1 : ℝ) ^ (A ∩ B).card * (-1) ^ ∑ j ∈ B, (A.filter (fun i => j < i)).card) •
        euclideanCliffordMonomial n (A ∆ B) := by
  rw [euclideanCliffordMonomial_mul, euclideanMonomialSign, pow_add]
  congr 3
  simp only [card_filter]
  exact sum_comm

/-- `e_S * e_S` is the scalar `(-1) ^ (|S| + C(|S|, 2))`. -/
theorem euclideanCliffordMonomial_mul_self (s : Finset (Fin n)) :
    euclideanCliffordMonomial n s * euclideanCliffordMonomial n s =
      ((-1 : ℝ) ^ (s.card + s.card.choose 2)) • (1 : EuclideanCliffordAlgebra n) := by
  rw [euclideanCliffordMonomial_mul, symmDiff_self, bot_eq_empty, euclideanCliffordMonomial_empty,
    euclideanMonomialSign, inter_self, sum_card_filter_lt]

/-- The exponent in `euclideanCliffordMonomial_mul_self` is `|S| (|S| + 1) / 2`: the sign of
`e_S²` is the classical `(-1)^{k(k+1)/2}`. -/
theorem euclideanCliffordMonomial_sq_sign (k : ℕ) :
    k + k.choose 2 = k * (k + 1) / 2 := by
  rw [Nat.choose_two_right]
  cases k with
  | zero => simp
  | succ k =>
      rw [Nat.add_sub_cancel, show (k + 1) * (k + 1 + 1) = (k + 1) * k + (k + 1) * 2 by ring,
        Nat.add_mul_div_right _ _ (by norm_num : (0 : ℕ) < 2), add_comm]

/-- Every monomial is a unit, with inverse `± e_S`. -/
theorem euclideanCliffordMonomial_isUnit (s : Finset (Fin n)) :
    IsUnit (euclideanCliffordMonomial n s) := by
  refine isUnit_iff_exists.2 ⟨((-1 : ℝ) ^ (s.card + s.card.choose 2)) •
    euclideanCliffordMonomial n s, ?_, ?_⟩
  · rw [mul_smul_comm, euclideanCliffordMonomial_mul_self, smul_smul, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow, one_smul]
  · rw [smul_mul_assoc, euclideanCliffordMonomial_mul_self, smul_smul, ← pow_add, ← two_mul,
      pow_mul, neg_one_sq, one_pow, one_smul]

/-- Every monomial `e_S` is nonzero.  (That `e_S * e_T` is `±e_{S △ T}` is
`euclideanCliffordMonomial_mul`.) -/
theorem euclideanCliffordMonomial_ne_zero (s : Finset (Fin n)) :
    euclideanCliffordMonomial n s ≠ 0 :=
  (euclideanCliffordMonomial_isUnit s).ne_zero

/-- The sign is its own inverse. -/
theorem euclideanMonomialSign_mul_self (s t : Finset (Fin n)) :
    euclideanMonomialSign s t * euclideanMonomialSign s t = 1 := by
  unfold euclideanMonomialSign
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

/-- **The main involution on a monomial** [BDS82, 1.8, pp. 6–7]: `e_A' = (−1)^{#A} e_A`. -/
theorem involute_euclideanCliffordMonomial (s : Finset (Fin n)) :
    CliffordAlgebra.involute (euclideanCliffordMonomial n s) =
      ((-1 : ℝ) ^ s.card) • euclideanCliffordMonomial n s := by
  unfold euclideanCliffordMonomial
  rw [map_list_prod, List.map_map]
  have h : (CliffordAlgebra.involute ∘ fun i : Fin n =>
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)) =
      Neg.neg ∘ fun i : Fin n =>
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) := by
    funext i
    simp [CliffordAlgebra.involute_ι]
  rw [h, ← List.map_map, List.prod_map_neg, List.length_map, Finset.length_sort,
    Algebra.smul_def, map_pow, map_neg, map_one]

/-- **`ι` is injective** on `ℝⁿ`: the generators are the basis vectors indexed by the singletons. -/
theorem ι_euclidean_injective {n : ℕ} : Function.Injective (CliffordAlgebra.ι (euclideanQuadraticForm n)) := by
  classical
  have hcoord : ∀ (v : Fin n → ℝ) (j : Fin n),
      (euclideanCliffordBasis n).repr
        (CliffordAlgebra.ι (euclideanQuadraticForm n) v) {j} = v j := by
    intro v j
    rw [ι_eq_sum_smul_generator, map_sum]
    have hb : ∀ i : Fin n, CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) =
        euclideanCliffordBasis n {i} := fun i => by
      rw [euclideanCliffordBasis_eq_monomial, euclideanCliffordMonomial_singleton]
    simp only [hb, map_smul, Module.Basis.repr_self, Finsupp.coe_finsetSum,
      Finset.sum_apply, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Finset.singleton_inj, hij]
    · simp
  intro v w hvw
  funext j
  rw [← hcoord v j, ← hcoord w j, hvw]

end CliffordAnalysis
