/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.IntervalCases
public import ClassicalAnalysis.Grid.GridDifference

/-!
# Finite sums and products, and small algebraic facts

* `ClassicalAnalysis.sum_sum_eq_diag_add_lt`, `sum_sum_eq_two_smul_sum_Ioi`, `sum_sum_eq_zero_of_antisymm` —
  a double sum over `Fin n` as the diagonal plus the pairs `i < j`.
* `natCast_two_mul_div_two_add_mod_two` — `p = p_e + e` in any additive monoid with one;
  `sum_range_eq_sum_range_half`, `sum_range_eq_sum_range_two_mul` — a sum whose odd terms vanish
  over its even terms; `sum_sum_sum_comm_jik`, `sum_sum_sum_comm_jki` — reordering triple sums.
* `sum_range_choose_hockey` — the hockey stick identity; `ascPochhammer_eval_eq_prod_range` — the
  rising factorial as a product; `finsupp_prod_pow_le_prod_pow` — monotonicity of monomials.
* `iterate_neg_apply` — `(−f)ⁿ = (−1)ⁿ fⁿ` for a map commuting with the scalars;
  `isUnit_of_mul_self_eq_neg_one` — an element of square `−1` is a unit;
  `det_orthogonalGroup_eq_one_or` — an orthogonal matrix has determinant `±1`.
* `prod_range_two_mul_eq`, `prod_range_two_mul_add_one_eq` — `∏_{i<2k}(a + i)` split into its even
  and odd factors; `factorial_add_eq`, `prod_two_mul_sub_eq` and the reflections
  `prod_add_sub_two_mul_reflect`, `prod_two_mul_add_sub_reflect` — products of arithmetic
  progressions; `list_prod_map_mul_prod_map`, `list_prod_map_eq_of_eq_one` — products along lists
  without repetitions; `sum_injective_eq_sum_powersetCard` — a sum over the injections
  `Fin p → Fin q` as a sum over the complements and the bijections onto them.
* `odd_choose_two_iff` — `n(n − 1)/2` is odd exactly for `n ≡ 2, 3 (mod 4)`.

Clifford-free; stated so that they can be offered to mathlib as they stand.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

/-- `∏ᵢ sᵢ^{αᵢ} ≤ ∏ᵢ rᵢ^{αᵢ}` for `0 ≤ sᵢ ≤ rᵢ`. -/
theorem finsupp_prod_pow_le_prod_pow {n : ℕ} (α : Fin n →₀ ℕ) {s r : Fin n → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hsr : ∀ i, s i ≤ r i) : (α.prod fun i e => s i ^ e) ≤ α.prod fun i e => r i ^ e :=
  Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hs i) _)
    fun i _ => pow_le_pow_left₀ (hs i) (hsr i) _

/-- An orthogonal matrix has determinant `±1`. -/
theorem det_orthogonalGroup_eq_one_or {n : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ) :
    (A : Matrix (Fin n) (Fin n) ℝ).det = 1 ∨ (A : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
  have h := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 A.2)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  exact mul_self_eq_one_iff.1 h

/-- The hockey stick: `∑_{i ≤ k} (i + a − 2 choose i) = (a + k − 1 choose k)` for `a ≥ 1`, the dimension
of the scalar homogeneous polynomials of degree `k` in `a` variables as a sum over `a − 1` variables. -/
theorem sum_range_choose_hockey {a : ℕ} (ha : 0 < a) (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), (a + i - 2).choose i = (a + k - 1).choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.lt_or_ge a 2 with h | h
    · obtain rfl : a = 1 := by omega
      simp only [show 1 + k - 1 = k by omega, show 1 + (k + 1) - 2 = k by omega,
        show 1 + (k + 1) - 1 = k + 1 by omega, Nat.choose_self, Nat.choose_succ_self, add_zero]
    · rw [show a + (k + 1) - 1 = (a + k - 1) + 1 by omega,
        show a + (k + 1) - 2 = a + k - 1 by omega, Nat.choose_succ_succ', add_comm]

/-! ## Sums over pairs `i < j` -/

/-- A double sum of a symmetric family vanishing on the diagonal is twice its sum over `i < j`. -/
theorem sum_sum_eq_two_smul_sum_Ioi {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → M)
    (hsymm : ∀ i j, f i j = f j i) (hdiag : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 2 • ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
  rw [ClassicalAnalysis.sum_sum_eq_diag_add_lt]
  simp only [hdiag, Finset.sum_const_zero, zero_add, Finset.smul_sum, two_smul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hsymm j i]

/-- `∑ᵢⱼ Tᵢⱼ = 0` when `Tᵢᵢ = 0` and `Tᵢⱼ = −Tⱼᵢ`. -/
theorem sum_sum_eq_zero_of_antisymm {n : ℕ} {M : Type*} [AddCommGroup M] (T : Fin n → Fin n → M)
    (hd : ∀ i, T i i = 0) (ha : ∀ i j, i ≠ j → T i j = -T j i) : ∑ i, ∑ j, T i j = 0 := by
  rw [ClassicalAnalysis.sum_sum_eq_diag_add_lt]
  simp only [hd, Finset.sum_const_zero, zero_add]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
  rw [ha i j (ne_of_lt (Finset.mem_Ioi.1 hj)), neg_add_cancel]

/-- **The powers of `−f`**: `(−f)ⁿ x = (−1)ⁿ fⁿ x` for `f` commuting with the scalars, as the
Laplacian does; it turns `(−Δ)ⁿ` into `Δⁿ`. -/
theorem iterate_neg_apply {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {f : M → M}
    (hf : ∀ (c : R) x, f (c • x) = c • f x) (n : ℕ) (x : M) :
    (fun y => -f y)^[n] x = ((-1 : R) ^ n) • f^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, hf, Function.iterate_succ_apply', pow_succ', mul_smul,
      neg_one_smul]

/-- **The rising factorial as a product**: `(x)_m = ∏_{j<m} (x + j)`. -/
theorem ascPochhammer_eval_eq_prod_range {R : Type*} [CommSemiring R] (m : ℕ) (x : R) :
    (ascPochhammer R m).eval x = ∏ j ∈ Finset.range m, (x + j) := by
  induction m with
  | zero => simp
  | succ m ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]

/-! ## Even and odd parts of an index -/

/-- `p = p_e + e`, `p_e = 2⌊p/2⌋` and `e = p mod 2`, read in any additive monoid with one. -/
theorem natCast_two_mul_div_two_add_mod_two {R : Type*} [AddMonoidWithOne R] (p : ℕ) :
    ((2 * (p / 2) : ℕ) : R) + ((p % 2 : ℕ) : R) = p := by
  rw [← Nat.cast_add, Nat.div_add_mod]

/-- A sum whose odd terms vanish runs over the even indices. -/
theorem sum_range_eq_sum_range_half {M : Type*} [AddCommMonoid M] {f : ℕ → M}
    (hf : ∀ i, f (2 * i + 1) = 0) (N : ℕ) :
    ∑ j ∈ Finset.range N, f j = ∑ i ∈ Finset.range ((N + 1) / 2), f (2 * i) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd N with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show (k + k + 1 + 1) / 2 = (k + k + 1) / 2 + 1 by omega, Finset.sum_range_succ,
        show (k + k + 1) / 2 = k by omega, show 2 * k = k + k by ring]
    · rw [hf, add_zero, show (2 * k + 1 + 1 + 1) / 2 = (2 * k + 1 + 1) / 2 by omega]

/-- A sum over `range N` of a function vanishing at the odd integers, `2l − 1 ≤ N ≤ 2l`, is the
sum of its even terms `f(2j)`, `j < l`. -/
theorem sum_range_eq_sum_range_two_mul {M : Type*} [AddCommMonoid M] {f : ℕ → M}
    (hf : ∀ i, Odd i → f i = 0) {N l : ℕ} (h1 : 2 * l ≤ N + 1) (h2 : N ≤ 2 * l) :
    ∑ i ∈ Finset.range N, f i = ∑ j ∈ Finset.range l, f (2 * j) := by
  rw [sum_range_eq_sum_range_half (fun i => hf _ (odd_two_mul_add_one i)) N,
    show (N + 1) / 2 = l by omega]

/-- Reordering a triple sum: `∑ⱼ∑ᵢ∑ₖ F i k j = ∑ᵢ∑ₖ∑ⱼ F i k j`. -/
theorem sum_sum_sum_comm_jik {V α β γ : Type*} [AddCommMonoid V] [Fintype α] [Fintype β]
    [Fintype γ] (F : α → β → γ → V) :
    ∑ j, ∑ i, ∑ k, F i k j = ∑ i, ∑ k, ∑ j, F i k j := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- Reordering a triple sum: `∑ⱼ∑ᵢ∑ₖ F j k i = ∑ᵢ∑ₖ∑ⱼ F i k j`. -/
theorem sum_sum_sum_comm_jki {V α β γ : Type*} [AddCommMonoid V] [Fintype α] [Fintype β]
    [Fintype γ] (F : α → β → γ → V) :
    ∑ j, ∑ i, ∑ k, F j k i = ∑ i, ∑ k, ∑ j, F i k j :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- An element of a ring with square `−1` is a unit. -/
theorem isUnit_of_mul_self_eq_neg_one {R : Type*} [Ring R] {u : R} (h : u * u = -1) :
    IsUnit u :=
  Units.isUnit ⟨u, -u, by rw [mul_neg, h, neg_neg], by rw [neg_mul, h, neg_neg]⟩

/-- `∑_{i<N} g(i) = ∑_{2l<N} g(2l) + ∑_{2l+1<N} g(2l + 1)`. -/
theorem sum_range_eq_even_add_odd {M : Type*} [AddCommMonoid M] (g : ℕ → M) (N : ℕ) :
    ∑ i ∈ Finset.range N, g i =
      ∑ l ∈ Finset.range ((N + 1) / 2), g (2 * l) + ∑ l ∈ Finset.range (N / 2), g (2 * l + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd' N with ⟨a, rfl | rfl⟩
    · have h1 : 2 * a / 2 = a := by omega
      have h2 : (2 * a + 1) / 2 = a := by omega
      have h3 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
      simp only [h1, h2, h3, Finset.sum_range_succ]
      abel
    · have h2 : (2 * a + 1) / 2 = a := by omega
      have h3 : (2 * a + 1 + 1) / 2 = a + 1 := by omega
      have h4 : (2 * a + 1 + 1 + 1) / 2 = a + 1 := by omega
      simp only [h2, h3, h4, Finset.sum_range_succ]
      abel

/-- `∑_{p+q=n} f(p, q) = ∑_{q ≤ n} f(n − q, q)`. -/
theorem sum_antidiagonal_eq_sum_range_snd {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M)
    (n : ℕ) : ∑ x ∈ Finset.antidiagonal n, f x.1 x.2 = ∑ q ∈ Finset.range (n + 1), f (n - q) q := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simpa using Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f j i) n

/-! ## Products over ranges and lists, factorials, injections -/

theorem prod_range_two_mul_eq {R : Type*} [CommSemiring R] (a : R) (k : ℕ) :
    ∏ i ∈ Finset.range (2 * k), (a + i) =
      (∏ i ∈ Finset.range k, (a + 2 * i)) * ∏ i ∈ Finset.range k, (a + 2 * i + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih, Finset.prod_range_succ, Finset.prod_range_succ]
    push_cast; ring

theorem prod_range_two_mul_add_one_eq {R : Type*} [CommSemiring R] (a : R) (k : ℕ) :
    ∏ i ∈ Finset.range (2 * k + 1), (a + i) =
      (∏ i ∈ Finset.range (k + 1), (a + 2 * i)) * ∏ i ∈ Finset.range k, (a + 2 * i + 1) := by
  rw [Finset.prod_range_succ, prod_range_two_mul_eq, Finset.prod_range_succ (fun i : ℕ => a + 2 * i)]
  push_cast; ring

theorem factorial_add_eq {R : Type*} [CommSemiring R] (N j : ℕ) :
    ((N + j).factorial : R) = N.factorial * ∏ i ∈ Finset.range j, ((N : R) + 1 + i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, Nat.factorial_succ, Finset.prod_range_succ]; push_cast; rw [ih]; ring

theorem prod_nat_add_one_ne_zero {R : Type*} [CommRing R] [IsDomain R] [CharZero R] (l k : ℕ) :
    ∏ i ∈ Finset.range k, ((l : R) + 1 + i) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => by exact_mod_cast (by omega : l + 1 + i ≠ 0)

/-- `∏_{i<l}(2k − 2i) = 2ˡk!/(k − l)!`. -/
theorem prod_two_mul_sub_eq {R : Type*} [Field R] [CharZero R] (k l : ℕ) (h : l ≤ k) :
    ∏ i ∈ Finset.range l, (2 * (k : R) - 2 * i) =
      2 ^ l * (k.factorial : R) / ((k - l).factorial : R) := by
  induction l with
  | zero =>
    have : (k.factorial : R) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    simp [this]
  | succ l ih =>
    rw [Finset.prod_range_succ, ih (by omega), pow_succ]
    have h1 : ((k - l).factorial : R) = ((k : R) - l) * (k - (l + 1)).factorial := by
      rw [show k - l = (k - (l + 1)) + 1 by omega, Nat.factorial_succ]; push_cast
      rw [Nat.cast_sub h]; push_cast; ring
    rw [h1]
    have : ((k - (l + 1)).factorial : R) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have : (k : R) - l ≠ 0 := by
      rw [sub_ne_zero]; exact_mod_cast (by omega : k ≠ l)
    field_simp

theorem prod_add_sub_two_mul_reflect {R : Type*} [CommRing R] (a : R) (k : ℕ) :
    ∏ i ∈ Finset.range k, (a + 2 * k - 2 * i) = ∏ i ∈ Finset.range k, (a + 2 + 2 * i) := by
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

/-- `∏_{i<l}(2l − 2i) = ∏_{i<l}(2i + 2)`. -/
theorem prod_two_mul_sub_reflect {R : Type*} [CommRing R] (l : ℕ) :
    ∏ i ∈ Finset.range l, (2 * (l : R) - 2 * i) = ∏ i ∈ Finset.range l, (2 * (i : R) + 2) := by
  simpa [add_comm] using prod_add_sub_two_mul_reflect (0 : R) l

/-- `∏_{i<l}(m + 2l − c − 2i) = ∏_{i<l}(m + 2 − c + 2i)`. -/
theorem prod_add_two_mul_sub_reflect {R : Type*} [CommRing R] (m l : ℕ) (c : R) :
    ∏ i ∈ Finset.range l, ((m : R) + 2 * l - c - 2 * i) =
      ∏ i ∈ Finset.range l, ((m : R) + 2 - c + 2 * i) := by
  calc _ = ∏ i ∈ Finset.range l, (((m : R) - c) + 2 * l - 2 * i) :=
        Finset.prod_congr rfl fun i _ => by ring
    _ = _ := (prod_add_sub_two_mul_reflect _ l).trans (Finset.prod_congr rfl fun i _ => by ring)

theorem prod_two_mul_add_sub_reflect {R : Type*} [CommRing R] (l k : ℕ) :
    ∏ i ∈ Finset.range k, (2 * ((l + k : ℕ) : R) - 2 * i) =
      2 ^ k * ∏ i ∈ Finset.range k, ((l : R) + 1 + i) := by
  have h2 : (2 : R) ^ k = ∏ _i ∈ Finset.range k, (2 : R) := by simp
  rw [← Finset.prod_range_reflect, h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

/-- `(∏ fᵢ)(∏ gᵢ) = ∏ fᵢgᵢ` along a list without repetitions when `fᵢ` and `gⱼ` commute for
`i ≠ j`. -/
theorem list_prod_map_mul_prod_map {ι M : Type*} [Monoid M] {L : List ι} (hL : L.Nodup)
    (f g : ι → M) (hc : ∀ i j, i ≠ j → Commute (f i) (g j)) :
    (L.map f).prod * (L.map g).prod = (L.map fun i => f i * g i).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    simp only [List.map_cons, List.prod_cons]
    have hca : Commute (L.map f).prod (g a) := Commute.list_prod_left _ _ fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact hc i a fun h => hL.1 (h ▸ hi)
    rw [mul_assoc, ← mul_assoc (L.map f).prod, hca.eq, mul_assoc, ih hL.2, mul_assoc]

/-- In a list without repetitions, a product whose factors are `1` off one member `a`. -/
theorem list_prod_map_eq_of_eq_one {ι M : Type*} [Monoid M] {L : List ι} (hL : L.Nodup) {a : ι}
    (ha : a ∈ L) (f : ι → M) (hf : ∀ i, i ≠ a → f i = 1) : (L.map f).prod = f a := by
  induction L with
  | nil => simp at ha
  | cons b L ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.prod_cons]
    rcases List.mem_cons.1 ha with rfl | ha'
    · rw [List.prod_eq_one fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
        exact hf i fun h => hL.1 (h ▸ hi), mul_one]
    · rw [hf b fun h => hL.1 (h ▸ ha'), one_mul, ih hL.2 ha']

/-- The image of `Fin.cons l ι` is `{l} ∪ image ι`. -/
theorem image_fin_cons {p q : ℕ} (l : Fin q) (ι : Fin p → Fin q) :
    Finset.univ.image (Fin.cons l ι : Fin (p + 1) → Fin q) = insert l (Finset.univ.image ι) := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Fin.exists_fin_succ,
    Fin.cons_zero, Fin.cons_succ]
  tauto

/-- **The index set of (3)**: summing over the injections `ι : Fin p → Fin q` is summing over the
combinations `C` of `s = q − p` indices (the derivatives kept) and the bijections of `Fin p` onto the
complement of `C` (the matching of the `j`'s with the other `k`'s). -/
theorem sum_injective_eq_sum_powersetCard {M : Type*} [AddCommMonoid M] {p s q : ℕ}
    (h : p + s = q) (F : (Fin p → Fin q) → Finset (Fin q) → M) :
    ∑ ι : Fin p → Fin q,
        (if Function.Injective ι then F ι (Finset.univ \ Finset.univ.image ι) else 0) =
      ∑ C ∈ Finset.univ.powersetCard s, ∑ σ : Fin p ≃ ↥(Finset.univ \ C),
        F (fun i => (σ i : Fin q)) C := by
  rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to
    (g := fun ι => Finset.univ \ Finset.univ.image ι) (t := Finset.univ.powersetCard s)]
  · refine Finset.sum_congr rfl fun C _ => ?_
    have hcc : ∀ A : Finset (Fin q), Finset.univ \ (Finset.univ \ A) = A := fun A => by
      rw [sdiff_sdiff_right_self, Finset.univ_inter]
    have hmem : ∀ ι ∈ {ι ∈ Finset.univ.filter (fun ι : Fin p → Fin q => Function.Injective ι) |
        Finset.univ \ Finset.univ.image ι = C}, ∀ i, ι i ∈ Finset.univ \ C := fun ι hι i => by
      obtain ⟨-, hC⟩ := Finset.mem_filter.1 hι
      rw [← hC, hcc]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    have hbij : ∀ ι (hι : ι ∈ {ι ∈ Finset.univ.filter (fun ι : Fin p → Fin q =>
        Function.Injective ι) | Finset.univ \ Finset.univ.image ι = C}),
        Function.Bijective (fun i => (⟨ι i, hmem ι hι i⟩ : ↥(Finset.univ \ C))) := by
      intro ι hι
      obtain ⟨hinj, hC⟩ := Finset.mem_filter.1 hι
      refine ⟨fun a b hab => (Finset.mem_filter.1 hinj).2 (congrArg Subtype.val hab), ?_⟩
      rintro ⟨y, hy⟩
      rw [← hC, hcc] at hy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨i, rfl⟩
    have himg : ∀ σ : Fin p ≃ ↥(Finset.univ \ C),
        Finset.univ.image (fun i => (σ i : Fin q)) = Finset.univ \ C := fun σ => by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (σ i).2
      · intro hy; exact ⟨σ.symm ⟨y, hy⟩, by simp⟩
    symm
    refine Finset.sum_bij' (fun σ _ => fun i => (σ i : Fin q))
      (fun ι hι => Equiv.ofBijective _ (hbij ι hι)) (fun σ _ => ?_) (fun ι hι => Finset.mem_univ _)
      (fun σ _ => Equiv.ext fun i => rfl) (fun ι hι => rfl) (fun σ _ => ?_)
    · refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Subtype.val_injective.comp σ.injective⟩, ?_⟩
      rw [himg, hcc]
    · rw [himg, hcc]
  · intro ι hι
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ (Finset.mem_filter.1 hι).2, Finset.card_univ,
      Fintype.card_fin]
    omega

/-- `n(n − 1)/2` is odd exactly for `n ≡ 2, 3 (mod 4)`. -/
theorem odd_choose_two_iff (n : ℕ) : Odd (n.choose 2) ↔ n % 4 = 2 ∨ n % 4 = 3 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 4 with hn | hn
    · interval_cases n <;> decide
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      have h1 : ∀ n : ℕ, (n + 1).choose 2 = n.choose 2 + n := fun n => by
        rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
      have hc : (k + 4).choose 2 = k.choose 2 + 2 * (2 * k + 3) := by
        rw [show k + 4 = k + 3 + 1 by rfl, h1, h1, h1, h1]; ring
      rw [hc, Nat.odd_add, ih k (by omega)]
      simp only [even_two, Even.mul_right, iff_true]
      omega

end ClassicalAnalysis
