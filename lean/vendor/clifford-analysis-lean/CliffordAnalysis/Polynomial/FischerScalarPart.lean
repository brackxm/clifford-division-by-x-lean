/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Euclidean.MonomialProduct
public import CliffordAnalysis.Polynomial.FischerInner

/-!
# The scalar part of `ā a` is positive definite

`Polynomial/FischerInner.lean` builds the Clifford-valued Fischer form from the conjugation
`ā`, and every orthogonality theorem about it is an equality in `Cl_{0,n}`.  Audit `W14`
records the gap: the scalar part `⟨·⟩₀` was never extracted, so no real positive definite
form was derived, and "orthogonal" yielded no independence on its own.  The ingredient it
named is the multiplication table of the monomials, `Euclidean/MonomialProduct.lean`.

This file draws the consequences at the level of the algebra:

* `cliffordScalarCoord_euclideanCliffordMonomial_mul`: `⟨e_S e_T⟩₀ = 0` for `S ≠ T`;
* `cliffordConj_euclideanCliffordMonomial`: `ē_S = (-1)^{|S| + C(|S|,2)} e_S`, the classical
  `(-1)^{k(k+1)/2}` of Brackx–Delanghe–Sommen, *Clifford Analysis* (1982), item 1.10, p. 7;
* `cliffordScalarCoord_cliffordConj_euclideanCliffordMonomial_mul`: `⟨ē_S e_T⟩₀ = δ_{ST}`;
* `cliffordScalarCoord_cliffordConj_mul_self`: **`⟨ā a⟩₀ = ∑_S a_S²`**, the classical inner
  product on `Cl_{0,n}` (the same book, item 1.11, p. 8, writes `(a, b)₀ = 2ⁿ [a b̄]₀`; the
  normalisation and the side of the conjugation are conventions), hence nonnegative and zero
  only at `a = 0`.
* `cliffordScalarCoord_mul_comm`: the scalar part is a trace, `⟨a b⟩₀ = ⟨b a⟩₀`;
  `cliffordConj_euclideanCliffordMonomial_mul_self`, `euclideanCliffordMonomial_mul_cliffordConj_self`:
  `ē_S e_S = e_S ē_S = 1`; `euclideanCliffordBasis_repr_eq_cliffordScalarCoord`: `a_S = ⟨ē_S a⟩₀`.

Then on Clifford-valued polynomials: every `f` expands as `∑_S e_S ⊗ f_S` along the monomial
basis of its Clifford factor (`sum_tmul_cliffordCoordinate`, with `f_S = cliffordCoordinate n S f`),
the form is `⟨f, g⟩ = ∑_{S,T} ⟨f_S, g_T⟩ • ē_S e_T` (`cliffordFischerInner_eq_sum`), and its scalar
part is **`⟨f, f⟩₀ = ∑_S ⟨f_S, f_S⟩`** (`cliffordScalarCoord_cliffordFischerInner_self`), a sum of
scalar Fischer norms: nonnegative, and zero only at `f = 0`.  This is the real positive definite
form `W14` asked for, and it turns every `Cl_{0,n}`-valued orthogonality of
`Polynomial/FischerInner.lean` into an orthogonality for a genuine inner product.
-/

@[expose] public section

noncomputable section

open scoped symmDiff
open Finset

namespace CliffordAnalysis

open ClassicalAnalysis

variable {n : ℕ}

/-! ### Orthogonality of the monomials for the scalar part -/

/-- `⟨e_S e_T⟩₀` vanishes unless `S = T`, in which case it is the sign of `e_S²`. -/
theorem cliffordScalarCoord_euclideanCliffordMonomial_mul (s t : Finset (Fin n)) :
    cliffordScalarCoord n (euclideanCliffordMonomial n s * euclideanCliffordMonomial n t) =
      if s = t then euclideanMonomialSign s t else 0 := by
  rw [euclideanCliffordMonomial_mul, map_smul, cliffordScalarCoord_euclideanCliffordMonomial,
    smul_eq_mul]
  by_cases h : s = t
  · subst h
    simp
  · have h' : s ∆ t ≠ ∅ := fun h' => h (symmDiff_eq_bot.1 (Finset.bot_eq_empty ▸ h'))
    simp [h, h']

/-! ### The conjugation on monomials -/

/-- Moving a generator from the right end of a product of other generators to its left end
costs one sign per generator passed. -/
theorem list_prod_gen_mul_gen_of_notMem (l : List (Fin n)) {x : Fin n} (hx : x ∉ l) :
    (l.map fun i => CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)).prod *
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector x) =
      ((-1 : ℝ) ^ l.length) •
        (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector x) *
          (l.map fun i =>
            CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)).prod) := by
  induction l with
  | nil => simp
  | cons y l ih =>
      have hyx : y ≠ x := fun h => hx (h ▸ List.mem_cons_self)
      have hxl : x ∉ l := fun h => hx (List.mem_cons_of_mem _ h)
      have hanti :
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector y) *
            CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector x) =
          -(CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector x) *
            CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector y)) :=
        eq_neg_of_add_eq_zero_left ((standardCliffordFrame n).gen_anticommute hyx)
      rw [List.map_cons, List.prod_cons, mul_assoc, ih hxl, mul_smul_comm, ← mul_assoc, hanti,
        neg_mul, mul_assoc, List.length_cons, pow_succ, mul_neg_one, neg_smul, smul_neg]

/-- Reversing a product of distinct generators costs `(-1)^{C(k,2)}`, one sign per pair. -/
theorem list_prod_gen_reverse_of_nodup (l : List (Fin n)) (hl : l.Nodup) :
    (l.reverse.map fun i =>
        CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)).prod =
      ((-1 : ℝ) ^ l.length.choose 2) •
        (l.map fun i => CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
      rw [List.nodup_cons] at hl
      rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, ih hl.2, smul_mul_assoc, list_prod_gen_mul_gen_of_notMem l hl.1,
        smul_smul, List.map_cons, List.prod_cons, List.length_cons, ← pow_add,
        Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

/-- The conjugation of a product of generators is `(-1)^k` times the reversed product. -/
theorem cliffordConj_list_prod_gen (l : List (Fin n)) :
    cliffordConj
        (l.map fun i => CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)).prod =
      ((-1 : ℝ) ^ l.length) •
        (l.reverse.map fun i =>
          CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
      rw [List.map_cons, List.prod_cons, cliffordConj_mul, cliffordConj_ι, ih, List.reverse_cons,
        List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_neg,
        smul_mul_assoc, List.length_cons, pow_succ, mul_neg_one, neg_smul]

/-- **The conjugation on monomials**: `ē_S = (-1)^{|S| + C(|S|, 2)} e_S`, i.e. the classical
sign `(-1)^{k(k+1)/2}` of [BDS82, 1.10, p. 7] (`euclideanCliffordMonomial_sq_sign`). -/
theorem cliffordConj_euclideanCliffordMonomial (s : Finset (Fin n)) :
    cliffordConj (euclideanCliffordMonomial n s) =
      ((-1 : ℝ) ^ (s.card + s.card.choose 2)) • euclideanCliffordMonomial n s := by
  unfold euclideanCliffordMonomial
  rw [cliffordConj_list_prod_gen, list_prod_gen_reverse_of_nodup _ (Finset.sort_nodup _ _),
    smul_smul, ← pow_add, Finset.length_sort]

/-- **The conjugation of the monomials in the form of [BDS82, 1.10, p. 7]**:
`ē_A = (−1)^{n(A)(n(A)+1)/2} e_A`. -/
theorem cliffordConj_euclideanCliffordMonomial_eq_neg_one_pow (s : Finset (Fin n)) :
    cliffordConj (euclideanCliffordMonomial n s) =
      ((-1 : ℝ) ^ (s.card * (s.card + 1) / 2)) • euclideanCliffordMonomial n s := by
  rw [cliffordConj_euclideanCliffordMonomial, euclideanCliffordMonomial_sq_sign]

/-- `⟨ē_S e_T⟩₀ = δ_{ST}`: the monomials are orthonormal for the scalar part of `ā b`. -/
theorem cliffordScalarCoord_cliffordConj_euclideanCliffordMonomial_mul (s t : Finset (Fin n)) :
    cliffordScalarCoord n
        (cliffordConj (euclideanCliffordMonomial n s) * euclideanCliffordMonomial n t) =
      if s = t then 1 else 0 := by
  rw [cliffordConj_euclideanCliffordMonomial, smul_mul_assoc, map_smul,
    cliffordScalarCoord_euclideanCliffordMonomial_mul, smul_eq_mul]
  split_ifs with h
  · subst h
    unfold euclideanMonomialSign
    rw [inter_self, sum_card_filter_lt, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  · exact mul_zero _

/-- `[ā b]₀ = ∑_S a_S b_S` in the monomial coordinates: the polarization of
`cliffordScalarCoord_cliffordConj_mul_self`. -/
theorem cliffordScalarCoord_cliffordConj_mul (a b : EuclideanCliffordAlgebra n) :
    cliffordScalarCoord n (cliffordConj a * b) =
      ∑ S : Finset (Fin n), (euclideanCliffordBasis n).repr a S *
        (euclideanCliffordBasis n).repr b S := by
  classical
  have hexp : ∀ c : EuclideanCliffordAlgebra n,
      c = ∑ S, (euclideanCliffordBasis n).repr c S • euclideanCliffordMonomial n S := by
    intro c
    conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr c]
    simp only [euclideanCliffordBasis_eq_monomial]
  conv_lhs => rw [hexp a, hexp b]
  simp only [map_sum, map_smul, Finset.sum_mul_sum, smul_mul_smul_comm,
    cliffordScalarCoord_cliffordConj_euclideanCliffordMonomial_mul, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-! ### Positive definiteness -/

/-- **`⟨ā a⟩₀ = ∑_S a_S²`** in the monomial coordinates `a = ∑_S a_S e_S`. -/
theorem cliffordScalarCoord_cliffordConj_mul_self (a : EuclideanCliffordAlgebra n) :
    cliffordScalarCoord n (cliffordConj a * a) =
      ∑ S : Finset (Fin n), ((euclideanCliffordBasis n).repr a S) ^ 2 := by
  classical
  set c := (euclideanCliffordBasis n).repr a with hc
  have ha : a = ∑ S, c S • euclideanCliffordMonomial n S := by
    conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr a]
    simp only [euclideanCliffordBasis_eq_monomial, hc]
  rw [ha]
  simp only [map_sum, map_smul, Finset.sum_mul_sum, smul_mul_smul_comm,
    cliffordScalarCoord_cliffordConj_euclideanCliffordMonomial_mul, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, sq]

/-- The scalar part of `ā a` is nonnegative. -/
theorem cliffordScalarCoord_cliffordConj_mul_self_nonneg (a : EuclideanCliffordAlgebra n) :
    0 ≤ cliffordScalarCoord n (cliffordConj a * a) := by
  rw [cliffordScalarCoord_cliffordConj_mul_self]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The scalar part of `ā a` vanishes only at `a = 0`: **positive definiteness**. -/
theorem cliffordScalarCoord_cliffordConj_mul_self_eq_zero_iff (a : EuclideanCliffordAlgebra n) :
    cliffordScalarCoord n (cliffordConj a * a) = 0 ↔ a = 0 := by
  constructor
  · intro h
    rw [cliffordScalarCoord_cliffordConj_mul_self] at h
    have hS := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h
    apply (euclideanCliffordBasis n).ext_elem
    intro S
    simpa using pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (hS S (Finset.mem_univ S))
  · rintro rfl
    simp

/-- The scalar part of `ā a` is positive for `a ≠ 0`. -/
theorem cliffordScalarCoord_cliffordConj_mul_self_pos {a : EuclideanCliffordAlgebra n}
    (ha : a ≠ 0) :
    0 < cliffordScalarCoord n (cliffordConj a * a) :=
  lt_of_le_of_ne (cliffordScalarCoord_cliffordConj_mul_self_nonneg a)
    fun h => ha ((cliffordScalarCoord_cliffordConj_mul_self_eq_zero_iff a).1 h.symm)

/-! ### Clifford-valued polynomials -/

/-- **Every Clifford-valued polynomial expands along the monomial basis**:
`f = ∑_S e_S ⊗ f_S` with `f_S = cliffordCoordinate n S f`. -/
theorem sum_tmul_cliffordCoordinate (f : CliffordPolynomial n) :
    ∑ S : Finset (Fin n),
      CliffordPolynomial.tmul (euclideanCliffordMonomial n S) (cliffordCoordinate n S f) = f := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      simp only [cliffordCoordinate_tmul, CliffordPolynomial.tmul, TensorProduct.tmul_smul,
        TensorProduct.smul_tmul', ← TensorProduct.sum_tmul, ← euclideanCliffordBasis_eq_monomial,
        Module.Basis.sum_repr]
  | add f g hf hg =>
      simp only [map_add, CliffordPolynomial.tmul, TensorProduct.tmul_add,
        Finset.sum_add_distrib] at hf hg ⊢
      rw [hf, hg]

/-- The form in Clifford coordinates: `⟨f, g⟩ = ∑_{S,T} ⟨f_S, g_T⟩ • ē_S e_T`. -/
theorem cliffordFischerInner_eq_sum (f g : CliffordPolynomial n) :
    cliffordFischerInner f g =
      ∑ S : Finset (Fin n), ∑ T : Finset (Fin n),
        fischerInner (cliffordCoordinate n S f) (cliffordCoordinate n T g) •
          (cliffordConj (euclideanCliffordMonomial n S) * euclideanCliffordMonomial n T) := by
  conv_lhs => rw [← sum_tmul_cliffordCoordinate f, ← sum_tmul_cliffordCoordinate g]
  simp only [cliffordFischerInner_sum_left, cliffordFischerInner_sum_right,
    cliffordFischerInner_tmul]
  exact Finset.sum_comm

/-- **The scalar part of the Clifford Fischer form is a sum of scalar Fischer norms**:
`⟨f, f⟩₀ = ∑_S ⟨f_S, f_S⟩`.  This closes audit `W14`. -/
theorem cliffordScalarCoord_cliffordFischerInner_self (f : CliffordPolynomial n) :
    cliffordScalarCoord n (cliffordFischerInner f f) =
      ∑ S : Finset (Fin n), fischerInner (cliffordCoordinate n S f) (cliffordCoordinate n S f) := by
  rw [cliffordFischerInner_eq_sum]
  simp only [map_sum, map_smul, cliffordScalarCoord_cliffordConj_euclideanCliffordMonomial_mul,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The scalar part of `⟨f, f⟩` is nonnegative. -/
theorem cliffordScalarCoord_cliffordFischerInner_self_nonneg (f : CliffordPolynomial n) :
    0 ≤ cliffordScalarCoord n (cliffordFischerInner f f) := by
  rw [cliffordScalarCoord_cliffordFischerInner_self]
  exact Finset.sum_nonneg fun S _ => fischerInner_self_nonneg _

/-- The scalar part of `⟨f, f⟩` vanishes only at `f = 0`: **the Clifford Fischer form has a
positive definite scalar part.** -/
theorem cliffordScalarCoord_cliffordFischerInner_self_eq_zero_iff (f : CliffordPolynomial n) :
    cliffordScalarCoord n (cliffordFischerInner f f) = 0 ↔ f = 0 := by
  constructor
  · intro h
    rw [cliffordScalarCoord_cliffordFischerInner_self] at h
    have hS := (Finset.sum_eq_zero_iff_of_nonneg fun S _ => fischerInner_self_nonneg _).1 h
    rw [← sum_tmul_cliffordCoordinate f]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [(fischerInner_self_eq_zero_iff _).1 (hS S (Finset.mem_univ S))]
    exact CliffordPolynomial.tmul_zero _
  · rintro rfl
    simp

/-- `⟨f, f⟩₀ > 0` for `f ≠ 0`. -/
theorem cliffordScalarCoord_cliffordFischerInner_self_pos {f : CliffordPolynomial n}
    (hf : f ≠ 0) :
    0 < cliffordScalarCoord n (cliffordFischerInner f f) :=
  lt_of_le_of_ne (cliffordScalarCoord_cliffordFischerInner_self_nonneg f)
    fun h => hf ((cliffordScalarCoord_cliffordFischerInner_self_eq_zero_iff f).1 h.symm)

/-! ### The scalar part as a trace -/

/-- **The scalar part is a trace**: `[a b]₀ = [b a]₀`, from `[e_S e_T]₀ = 0` for `S ≠ T`
(`cliffordScalarCoord_euclideanCliffordMonomial_mul`). -/
theorem cliffordScalarCoord_mul_comm (a b : EuclideanCliffordAlgebra n) :
    cliffordScalarCoord n (a * b) = cliffordScalarCoord n (b * a) := by
  classical
  have hexp : ∀ c : EuclideanCliffordAlgebra n,
      c = ∑ S, (euclideanCliffordBasis n).repr c S • euclideanCliffordMonomial n S := by
    intro c
    conv_lhs => rw [← (euclideanCliffordBasis n).sum_repr c]
    simp only [euclideanCliffordBasis_eq_monomial]
  rw [hexp a, hexp b]
  simp only [Finset.sum_mul_sum, map_sum, smul_mul_smul_comm, map_smul,
    cliffordScalarCoord_euclideanCliffordMonomial_mul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun T _ => ?_
  by_cases h : T = S
  · subst h; ring
  · simp [h, Ne.symm h]

/-- `ē_T e_T = 1`: the monomials are units with inverse their conjugate. -/
theorem cliffordConj_euclideanCliffordMonomial_mul_self (T : Finset (Fin n)) :
    cliffordConj (euclideanCliffordMonomial n T) * euclideanCliffordMonomial n T = 1 := by
  have key : cliffordConj (euclideanCliffordMonomial n T) * euclideanCliffordMonomial n T =
      ((-1 : ℝ) ^ (T.card + T.card.choose 2) * euclideanMonomialSign T T) •
        (1 : EuclideanCliffordAlgebra n) := by
    rw [cliffordConj_euclideanCliffordMonomial, smul_mul_assoc, euclideanCliffordMonomial_mul,
      symmDiff_self, Finset.bot_eq_empty, euclideanCliffordMonomial_empty, smul_smul]
  have h := cliffordScalarCoord_cliffordConj_euclideanCliffordMonomial_mul (n := n) T T
  have if_T : (if T = T then (1 : ℝ) else 0) = 1 := by simp
  rw [key, map_smul, cliffordScalarCoord_one, smul_eq_mul, mul_one, if_T] at h
  rw [key, h, one_smul]

/-- `e_T ē_T = 1`. -/
theorem euclideanCliffordMonomial_mul_cliffordConj_self (T : Finset (Fin n)) :
    euclideanCliffordMonomial n T * cliffordConj (euclideanCliffordMonomial n T) = 1 := by
  rw [← cliffordConj_euclideanCliffordMonomial_mul_self T, cliffordConj_euclideanCliffordMonomial,
    mul_smul_comm, smul_mul_assoc]

/-- **The coordinates through the scalar part**: `a_S = [ē_S a]₀`. -/
theorem euclideanCliffordBasis_repr_eq_cliffordScalarCoord (a : EuclideanCliffordAlgebra n)
    (s : Finset (Fin n)) :
    (euclideanCliffordBasis n).repr a s =
      cliffordScalarCoord n (cliffordConj (euclideanCliffordMonomial n s) * a) := by
  classical
  conv_rhs => rw [← (euclideanCliffordBasis n).sum_repr a]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, euclideanCliffordBasis_eq_monomial,
    cliffordScalarCoord_cliffordConj_euclideanCliffordMonomial_mul, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end CliffordAnalysis
