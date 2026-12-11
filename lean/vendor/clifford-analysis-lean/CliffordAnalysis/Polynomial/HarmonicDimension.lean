/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.MonogenicDimension
public import ClassicalAnalysis.PolynomialFischer.HarmonicDimension

/-!
# Dimension of the homogeneous harmonic Clifford polynomials

This file counts `homogeneousHarmonicSubmodule n d`, the degree-`d` homogeneous
`Cl_{0,n}`-valued polynomials annihilated by the Laplacian:

`finrank ℝ (homogeneousHarmonicSubmodule n (d+2)) = 2^n * (C(n+d+1, d+2) - C(n+d-1, d))`.

It is the Clifford-valued counterpart of `ClassicalAnalysis.PolynomialFischer.HarmonicDimension`, and the
proof is the same telescoping: the *harmonic* Fischer decomposition
`f = ∑_{2j ≤ d} |x|^{2j} h_{d-2j}` exists (`homogeneousHarmonicFischer_reconstruction` together
with `homogeneousHarmonicFischer_reconstruction_components`) and its coefficients are unique
(`homogeneousHarmonicFischer_expansion_unique`), so assembly is a linear equivalence and both
sides can be counted.

## Degrees, and why the formula starts at two

As in the scalar case the closed form is stated at degree `d + 2`: at degrees `0` and `1` the
subtracted binomial has nothing to subtract from, and the answers are `2^n` (the constants) and
`2^n · n` (the linear forms), given separately below.

## Non-triviality

The audits record that non-triviality was proved only for the *scalar* harmonic submodules, so
that nothing ruled out the Clifford-valued Fischer decomposition being a statement about zero
modules.  Two theorems here close that, and neither needs the scalar layer:

* `homogeneousMonogenicSubmodule_ne_bot` — from the dimension formula
  `2^n * C(n+d-2, d)` of `MonogenicDimension`, positive exactly when `2 ≤ n`;
* `homogeneousHarmonicSubmodule_ne_bot` — because monogenic polynomials are harmonic, so the
  monogenic space is a nonzero subspace of the harmonic one.

Both hypotheses are sharp in the sense that `n = 1` really is degenerate: in one variable the
only homogeneous monogenic polynomials of positive degree are zero
(`finrank_homogeneousMonogenic_one_dim`), and the only harmonic ones are the polynomials of
degree at most one.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis

/-! ### Radial powers as a linear map -/

/-- Iterated multiplication by the squared radius, packaged as a real-linear map. -/
def polynomialRadiusPowerLinearMap {n : ℕ} :
    ℕ → (CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n)
  | 0 => LinearMap.id
  | j + 1 => (polynomialRadiusSqLinearMap (n := n)).comp
      (polynomialRadiusPowerLinearMap j)

/-- The linear-map packaging computes the plain iterate; true by `rfl` at each stage. -/
@[simp]
theorem polynomialRadiusPowerLinearMap_apply
    {n : ℕ} (j : ℕ) (f : CliffordPolynomial n) :
    polynomialRadiusPowerLinearMap j f = polynomialRadiusPower j f := by
  induction j with
  | zero => rfl
  | succ j ih =>
      show polynomialRadiusSqLinearMap (polynomialRadiusPowerLinearMap j f) = _
      rw [ih]
      rfl

/-! ### Finite-dimensionality -/

/-- Degree-`d` homogeneous harmonic Clifford polynomials form a finite-dimensional real vector
space: they are a submodule of the degree-`d` homogeneous piece. -/
instance homogeneousHarmonicModuleFinite (n d : ℕ) :
    Module.Finite ℝ (HomogeneousHarmonicPolynomial n d) :=
  Submodule.finiteDimensional_of_le
    (S₁ := homogeneousHarmonicSubmodule n d)
    (S₂ := (homogeneousCliffordSubmodule n d).restrictScalars ℝ) inf_le_left

/-- Freeness, needed to count the product decomposition with `Module.finrank_pi_fintype`; see
the corresponding instance in `MonogenicDimension` for why instance search needs help. -/
instance homogeneousHarmonicModuleFree (n d : ℕ) :
    Module.Free ℝ (HomogeneousHarmonicPolynomial n d) :=
  @Module.Free.of_divisionRing ℝ (HomogeneousHarmonicPolynomial n d) Real.instDivisionRing
    (Submodule.addCommGroup _) (by infer_instance)

/-! ### The harmonic Fischer decomposition as a linear equivalence -/

/-- A tuple of harmonic Fischer coefficients: one harmonic polynomial in each degree `d - 2j`
with `2j ≤ d`. -/
abbrev HomogeneousHarmonicTuple (n d : ℕ) :=
  ∀ j : Fin (d / 2 + 1), HomogeneousHarmonicPolynomial n (d - 2 * (j : ℕ))

/-- Assembling a tuple of harmonic coefficients lands in the degree-`d` homogeneous piece, because
`|x|^{2j}` raises degree by `2j` and the coefficient has degree `d - 2j`. -/
theorem harmonicFischerAssembly_mem {n d : ℕ} (h : HomogeneousHarmonicTuple n d) :
    ∑ j : Fin (d / 2 + 1), polynomialRadiusPower (j : ℕ) (h j).1 ∈
      homogeneousCliffordSubmodule n d := by
  refine Submodule.sum_mem _ fun j _ => ?_
  have hj : (j : ℕ) ≤ d / 2 := Nat.lt_succ_iff.mp j.2
  have hmem : (h j).1 ∈ homogeneousCliffordSubmodule n (d - 2 * (j : ℕ)) :=
    ((mem_homogeneousHarmonicSubmodule _).mp (h j).2).1
  have hpow := polynomialRadiusPower_mem_homogeneous (j : ℕ) hmem
  rwa [show d - 2 * (j : ℕ) + 2 * (j : ℕ) = d by omega] at hpow

/-- The harmonic Fischer assembly map `(h_j) ↦ ∑_j |x|^{2j} h_j`. -/
def harmonicFischerAssembly (n d : ℕ) :
    HomogeneousHarmonicTuple n d →ₗ[ℝ] HomogeneousCliffordPolynomial n d where
  toFun h := ⟨∑ j : Fin (d / 2 + 1), polynomialRadiusPower (j : ℕ) (h j).1,
    harmonicFischerAssembly_mem h⟩
  map_add' h k := by
    refine Subtype.ext ?_
    change ∑ j : Fin (d / 2 + 1), polynomialRadiusPower (j : ℕ) ((h j).1 + (k j).1) =
      (∑ j : Fin (d / 2 + 1), polynomialRadiusPower (j : ℕ) (h j).1) +
        ∑ j : Fin (d / 2 + 1), polynomialRadiusPower (j : ℕ) (k j).1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← polynomialRadiusPowerLinearMap_apply (j : ℕ) ((h j).1 + (k j).1),
      ← polynomialRadiusPowerLinearMap_apply (j : ℕ) (h j).1,
      ← polynomialRadiusPowerLinearMap_apply (j : ℕ) (k j).1, map_add]
  map_smul' c h := by
    refine Subtype.ext ?_
    change ∑ j : Fin (d / 2 + 1), polynomialRadiusPower (j : ℕ) (c • (h j).1) =
      c • ∑ j : Fin (d / 2 + 1), polynomialRadiusPower (j : ℕ) (h j).1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← polynomialRadiusPowerLinearMap_apply (j : ℕ) (c • (h j).1),
      ← polynomialRadiusPowerLinearMap_apply (j : ℕ) (h j).1, map_smul]

/-- Value of the harmonic Fischer assembly map; true by `rfl`, since the map is *defined* as that
sum with the homogeneity proof attached. -/
@[simp]
theorem harmonicFischerAssembly_apply {n d : ℕ} (h : HomogeneousHarmonicTuple n d) :
    (harmonicFischerAssembly n d h).1 =
      ∑ j : Fin (d / 2 + 1), polynomialRadiusPower (j : ℕ) (h j).1 :=
  rfl

/-- Extend a tuple of harmonic coefficients to the raw function used by the Fischer
statements. -/
private def harmonicTupleExtend {n d : ℕ} (h : HomogeneousHarmonicTuple n d) :
    ℕ → CliffordPolynomial n :=
  fun j => if hj : j < d / 2 + 1 then (h ⟨j, hj⟩).1 else 0

/-- The extended family still lands in the harmonic submodules the Fischer uniqueness statement
asks for. -/
private theorem harmonicTupleExtend_mem
    {n d : ℕ} (h : HomogeneousHarmonicTuple n d) :
    ∀ j ∈ Finset.range (d / 2 + 1),
      harmonicTupleExtend h j ∈ homogeneousHarmonicSubmodule n (d - 2 * j) := by
  intro j hj
  have hj' := Finset.mem_range.mp hj
  simp only [harmonicTupleExtend, hj', ↓reduceDIte]
  exact (h ⟨j, hj'⟩).2

/-- Extending changes no value inside the range, so the two shapes of the Fischer sum agree. -/
private theorem harmonicTupleExtend_sum
    {n d : ℕ} (h : HomogeneousHarmonicTuple n d) :
    ∑ j ∈ Finset.range (d / 2 + 1), polynomialRadiusPower j (harmonicTupleExtend h j) =
      ∑ j : Fin (d / 2 + 1), polynomialRadiusPower (j : ℕ) (h j).1 := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun j => polynomialRadiusPower j (harmonicTupleExtend h j)) (d / 2 + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [harmonicTupleExtend, j.2, ↓reduceDIte, Fin.eta]

/-- Assembly is injective: uniqueness of the harmonic Fischer expansion. -/
theorem harmonicFischerAssembly_injective {n d : ℕ} (hn : 0 < n) :
    Function.Injective (harmonicFischerAssembly n d) := by
  intro h k hhk
  have hsum : ∑ j ∈ Finset.range (d / 2 + 1),
      polynomialRadiusPower j (harmonicTupleExtend h j) =
      ∑ j ∈ Finset.range (d / 2 + 1),
        polynomialRadiusPower j (harmonicTupleExtend k j) := by
    rw [harmonicTupleExtend_sum, harmonicTupleExtend_sum]
    exact congrArg Subtype.val hhk
  have hcoef := homogeneousHarmonicFischer_expansion_unique hn
    (harmonicTupleExtend_mem h) (harmonicTupleExtend_mem k) hsum
  funext j
  refine Subtype.ext ?_
  have hj := hcoef (j : ℕ) (Finset.mem_range.mpr j.2)
  simpa only [harmonicTupleExtend, j.2, ↓reduceDIte, Fin.eta] using hj

/-- Assembly is surjective: existence of the harmonic Fischer expansion, which here is the
finite reconstruction identity together with membership of its components. -/
theorem harmonicFischerAssembly_surjective {n d : ℕ} (hn : 0 < n) :
    Function.Surjective (harmonicFischerAssembly n d) := by
  intro f
  refine ⟨fun j => ⟨homogeneousHarmonicFischerComponent n d (j : ℕ) f.1,
    homogeneousHarmonicFischer_reconstruction_components hn f.2 (j : ℕ)
      (Finset.mem_range.mpr j.2)⟩, ?_⟩
  refine Subtype.ext ?_
  rw [harmonicFischerAssembly_apply, Fin.sum_univ_eq_sum_range
    (fun j => polynomialRadiusPower j (homogeneousHarmonicFischerComponent n d j f.1))
    (d / 2 + 1)]
  exact (homogeneousHarmonicFischer_reconstruction (d := d) f.1).symm

/-- **The harmonic Fischer decomposition as a linear equivalence.** -/
def harmonicFischerAssemblyEquiv {n d : ℕ} (hn : 0 < n) :
    HomogeneousHarmonicTuple n d ≃ₗ[ℝ] HomogeneousCliffordPolynomial n d :=
  LinearEquiv.ofBijective (harmonicFischerAssembly n d)
    ⟨harmonicFischerAssembly_injective hn, harmonicFischerAssembly_surjective hn⟩

/-! ### Telescoping -/

/-- Counting both sides of the harmonic Fischer equivalence: the degree-`d` homogeneous Clifford
space has the dimension of the product of the harmonic spaces in the degrees `d, d-2, …`. -/
theorem finrank_homogeneousCliffordPolynomial_eq_sum_harmonic
    {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ (HomogeneousCliffordPolynomial n d) =
      ∑ j ∈ Finset.range (d / 2 + 1),
        Module.finrank ℝ (HomogeneousHarmonicPolynomial n (d - 2 * j)) := by
  rw [← (harmonicFischerAssemblyEquiv (n := n) (d := d) hn).finrank_eq,
    Module.finrank_pi_fintype ℝ]
  exact Fin.sum_univ_eq_sum_range
    (fun j => Module.finrank ℝ (HomogeneousHarmonicPolynomial n (d - 2 * j))) (d / 2 + 1)

/-- Two-step telescoping: the degree-`d+2` homogeneous space is the degree-`d` one plus the new
harmonic piece. -/
theorem finrank_homogeneousCliffordPolynomial_add_two
    {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ (HomogeneousCliffordPolynomial n (d + 2)) =
      Module.finrank ℝ (HomogeneousCliffordPolynomial n d) +
        Module.finrank ℝ (HomogeneousHarmonicPolynomial n (d + 2)) := by
  rw [finrank_homogeneousCliffordPolynomial_eq_sum_harmonic hn (d + 2),
    finrank_homogeneousCliffordPolynomial_eq_sum_harmonic hn d,
    show (d + 2) / 2 + 1 = (d / 2 + 1) + 1 by omega,
    Finset.sum_range_succ'
      (fun j => Module.finrank ℝ (HomogeneousHarmonicPolynomial n (d + 2 - 2 * j)))
      (d / 2 + 1)]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show d + 2 - 2 * (j + 1) = d - 2 * j by omega]

/-- The harmonic dimension as a difference of two homogeneous dimensions. -/
theorem finrank_homogeneousHarmonic_eq_sub
    {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ (HomogeneousHarmonicPolynomial n (d + 2)) =
      Module.finrank ℝ (HomogeneousCliffordPolynomial n (d + 2)) -
        Module.finrank ℝ (HomogeneousCliffordPolynomial n d) := by
  rw [finrank_homogeneousCliffordPolynomial_add_two hn d]
  omega

/-- **The dimension of the homogeneous harmonic Clifford polynomials.**  For `0 < n`,

`dim H_{d+2} = 2^n * (C(n+d+1, d+2) - C(n+d-1, d))`,

which is `2^n` copies of the classical scalar count, the Clifford coefficients being inert for
the Laplacian. -/
theorem finrank_homogeneousHarmonic_closedForm
    {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ (HomogeneousHarmonicPolynomial n (d + 2)) =
      2 ^ n * ((n + d + 1).choose (d + 2) - (n + d - 1).choose d) := by
  rw [finrank_homogeneousHarmonic_eq_sub hn d, finrank_homogeneousCliffordPolynomial_closedForm,
    finrank_homogeneousCliffordPolynomial_closedForm, show n + (d + 2) - 1 = n + d + 1 by omega,
    Nat.mul_sub_left_distrib]

/-- The same in the classical indexing, for `2 ≤ k`. -/
theorem finrank_homogeneousHarmonic_closedForm_of_two_le
    {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k) :
    Module.finrank ℝ (HomogeneousHarmonicPolynomial n k) =
      2 ^ n * ((n + k - 1).choose k - (n + k - 3).choose (k - 2)) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  rw [finrank_homogeneousHarmonic_closedForm hn d, show n + (d + 2) - 1 = n + d + 1 by omega,
    show n + (d + 2) - 3 = n + d - 1 by omega, show d + 2 - 2 = d by omega]

/-- Degree `0`: every constant is harmonic. -/
theorem finrank_homogeneousHarmonic_degree_zero {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ (HomogeneousHarmonicPolynomial n 0) = 2 ^ n := by
  have h := finrank_homogeneousCliffordPolynomial_eq_sum_harmonic hn 0
  rw [finrank_homogeneousCliffordPolynomial_closedForm] at h
  simpa using h.symm

/-- Degree `1`: every linear form is harmonic. -/
theorem finrank_homogeneousHarmonic_degree_one {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ (HomogeneousHarmonicPolynomial n 1) = 2 ^ n * n := by
  have h := finrank_homogeneousCliffordPolynomial_eq_sum_harmonic hn 1
  rw [finrank_homogeneousCliffordPolynomial_closedForm] at h
  simpa using h.symm

/-! ### Non-triviality of the Clifford-valued submodules -/

/-- For two or more variables the degree-`d` monogenic space is nonzero, in every degree.
The dimension `2^n * C(n+d-2, d)` is positive exactly because `d ≤ n + d - 2` when `2 ≤ n`. -/
theorem homogeneousMonogenicSubmodule_ne_bot {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    homogeneousMonogenicSubmodule n d ≠ ⊥ := by
  intro hbot
  have hdim : Module.finrank ℝ (HomogeneousMonogenicPolynomial n d) = 0 :=
    Submodule.finrank_eq_zero.mpr hbot
  rw [finrank_homogeneousMonogenic_closedForm (by omega) d] at hdim
  have hpos : 0 < (n + d - 2).choose d := Nat.choose_pos (by omega)
  exact absurd hdim (Nat.mul_ne_zero (Nat.two_pow_pos n).ne' hpos.ne')

/-- For two or more variables the degree-`d` harmonic space is nonzero, in every degree: it
contains the monogenic space, which is nonzero.  This is the Clifford-valued counterpart of the
scalar non-triviality results, and it is what stops the Clifford Fischer decomposition from
being a statement about zero modules. -/
theorem homogeneousHarmonicSubmodule_ne_bot {n : ℕ} (hn : 2 ≤ n) (d : ℕ) :
    homogeneousHarmonicSubmodule n d ≠ ⊥ := by
  intro hbot
  refine homogeneousMonogenicSubmodule_ne_bot hn d (le_bot_iff.mp ?_)
  rw [← hbot]
  intro f hf
  obtain ⟨hhom, hmono⟩ := (mem_homogeneousMonogenicSubmodule f).mp hf
  exact (mem_homogeneousHarmonicSubmodule f).mpr
    ⟨hhom, PolynomialMonogenic.polynomialHarmonic f hmono⟩

/-! ### Comparison with the Clifford-valued count

The Clifford coefficients are inert for the Laplacian, so the Clifford-valued harmonic space
should be `2 ^ n` copies of the scalar one.  Both closed forms are known, so this is arithmetic
rather than a new decomposition — but it is the statement a reader will want, and having it
proved stops the two formulas from drifting apart. -/

/-- The Clifford-valued harmonic dimension is `2 ^ n` times the scalar one. -/
theorem finrank_homogeneousHarmonic_eq_two_pow_mul_scalar
    {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ (HomogeneousHarmonicPolynomial n (d + 2)) =
      2 ^ n * Module.finrank ℝ ↥(scalarHarmonicSubmodule n (d + 2)) := by
  rw [finrank_homogeneousHarmonic_closedForm hn d, finrank_scalarHarmonic_closedForm hn d]

/-- **The dimension of the Clifford-valued `H_k(ℝⁿ)` as a quotient** [BDS10, §7, p. 18]: for
`n ≥ 1` and `k ≥ 2`, `2ⁿ (n + 2k − 2)/(n + k − 2) C(n + k − 2, k)`. -/
theorem finrank_homogeneousHarmonic_eq_two_pow_mul_div_mul_choose {n k : ℕ} (hn : 0 < n)
    (hk : 2 ≤ k) :
    (Module.finrank ℝ (HomogeneousHarmonicPolynomial n k) : ℝ) =
      2 ^ n * (((n + 2 * k - 2 : ℕ) : ℝ) / ((n + k - 2 : ℕ) : ℝ)) * ((n + k - 2).choose k : ℝ) := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
  rw [finrank_homogeneousHarmonic_eq_two_pow_mul_scalar hn d, Nat.cast_mul,
    finrank_scalarHarmonic_eq_div_mul_choose hn (by omega), mul_assoc]
  push_cast
  rfl

end CliffordAnalysis
