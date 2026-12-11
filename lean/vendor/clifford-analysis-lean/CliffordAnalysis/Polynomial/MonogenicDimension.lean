/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.FischerClassicalUnique
public import CliffordAnalysis.Polynomial.HomogeneousDimension

/-!
# Dimension of the homogeneous monogenic polynomials

This file proves the classical dimension formula for the space of degree-`d` homogeneous
monogenic polynomials on `ℝ^n` with values in `Cl_{0,n}`,

`finrank ℝ (homogeneousMonogenicSubmodule n d) = 2 ^ n * (n + d - 2).choose d`   (`0 < n`),

together with the finiteness instance and the telescoping identity it comes from.

## How this differs from `finrank_homogeneousCKMonogenic_closedForm`

The library already contains a dimension formula that *looks* like this one and is not:

* `finrank_homogeneousCKMonogenic_closedForm`
  (`CliffordAnalysis.CK.HomogeneousDimension`) says
  `finrank ℝ (homogeneousCKMonogenicSubmodule n d) = 2 ^ n * (n + d - 1).choose d`.
  That space lives on `ℝ^{n+1}`, is cut out by the Cauchy–Kovalevskaya operator
  `∂₀ + ∑ᵢ₌₁ⁿ eᵢ ∂ᵢ`, and the formula is obtained by *transport*: the CK extension is a linear
  isomorphism onto arbitrary boundary data, so the count is the stars-and-bars count of the
  boundary space `HomogeneousCliffordPolynomial n d` and carries no monogenicity content.
* `finrank_homogeneousMonogenic_closedForm`, proved below, says
  `finrank ℝ (homogeneousMonogenicSubmodule n d) = 2 ^ n * (n + d - 2).choose d`.
  That space lives on `ℝ^n`, is cut out by the Euclidean Dirac operator `∑ᵢ₌₁ⁿ eᵢ ∂ᵢ`
  (`polynomialDirac`), and the formula is obtained by *counting solutions*: the Fischer
  decomposition identifies the degree-`d` homogeneous space with the product of the monogenic
  pieces in all complementary degrees, and the closed form drops out by telescoping.

The two binomial indices differ by one (`n + d - 1` versus `n + d - 2`) and the two spaces have
different ambient dimensions. Neither statement implies the other. This is audit finding `F1`:
only the second one is the classical spherical-monogenic count in ambient dimension `n`.

Nothing here is *spherical*: no sphere, no restriction map and no surface measure occur. The
identification with the spherical monogenics of degree `d` needs injectivity of restriction to
`S^{n-1}`, which is proved separately, in `CliffordAnalysis.Spherical.Restriction`.

## Proof outline

1. `homogeneousMonogenicSubmodule n d` is contained in the degree-`d` homogeneous piece, which
   has an explicit finite basis, so it is finite-dimensional
   (`homogeneousMonogenicModuleFinite`).
2. The literal textbook Fischer expansion `f = ∑_{s=0}^{d} X^s M_{d-s}` exists
   (`homogeneousCliffordFischer_classical_exists`) and is unique
   (`homogeneousCliffordFischer_classical_unique`). Packaging assembly as a linear map and
   reading those two statements as surjectivity and injectivity gives the linear equivalence
   `fischerAssemblyEquiv`.
3. Counting both sides of that equivalence gives
   `finrank P_d = ∑_{j=0}^{d} finrank M_j`
   (`finrank_homogeneousCliffordPolynomial_eq_sum_monogenic`), hence the telescoping identity
   `finrank M_{d+1} = finrank P_{d+1} - finrank P_d`.
4. Substituting the boundary closed form `finrank P_d = 2^n * (n + d - 1).choose d` and applying
   Pascal's rule collapses the difference to `2^n * (n + d - 2).choose d`.

All four rungs of the plan are reached, including the low-degree sanity checks
`finrank_homogeneousMonogenic_degree_zero`, `finrank_homogeneousMonogenic_degree_one` and the
concrete evaluations at the end of the file.

## Degenerate cases

`0 < n` is required: it is the hypothesis of both Fischer lemmas, and `n = 0` is genuinely
outside the argument. The `ℕ`-subtraction in `n + d - 2` is truncated, so the statement has to be
checked by hand in low degree rather than read off:

* `d = 0` gives `2 ^ n * (n - 2).choose 0 = 2 ^ n`, correct, since every constant is monogenic
  and `Cl_{0,n}` has real dimension `2 ^ n`. Note that this is the value for *every* `n`,
  including `n = 1`, where `n + d - 2` truncates to `0`.
* `n = 1` gives `2 * (d - 1).choose d = 0` for `d ≥ 1`, correct, since
  `polynomialDirac (a x₁ ^ d) = d • (e₁ a) x₁ ^ {d-1}` and `e₁` is invertible.
* `d = 1` gives `2 ^ n * (n - 1)`, which is the classical dimension of the degree-one
  monogenics.

## References

For the count see [BDS10, §7], which obtains it as here, `dim M_k = dim P_k − dim P_{k−1}` from
the Fischer decomposition, and [DSS92, II.1.2 (3)–(5), pp. 158–159]: `dim M⁺(k; V) = dim V ·
K(m; k)`, `K(m; k) = C(m+k−1, k)`, obtained there instead by the CK isomorphism
`P(m; k; V) ≅ M⁺(k; V)`; with `m + 1 = n` and `V = Cl_{0,n}` the value is the same. [DSS92,
II.1.1, p. 157] calls `M⁺(k; V)` the inner spherical monogenics; see `references.md`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-! ### Finite-dimensionality -/

/-- The degree-`d` homogeneous Clifford boundary space, viewed as a real submodule, is the same
real vector space as the Clifford-linear subtype `HomogeneousCliffordPolynomial n d`.  True by
`rfl` on both directions: `Submodule.restrictScalars` changes only the scalar ring recorded in
the submodule, not the carrier or the ambient scalar action. -/
def homogeneousCliffordRestrictScalarsEquiv (n d : ℕ) :
    ↥((homogeneousCliffordSubmodule n d).restrictScalars ℝ) ≃ₗ[ℝ]
      HomogeneousCliffordPolynomial n d where
  toFun f := ⟨f.1, f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f := ⟨f.1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The real restriction of the degree-`d` homogeneous Clifford boundary space is
finite-dimensional. -/
instance homogeneousCliffordRestrictScalarsModuleFinite (n d : ℕ) :
    Module.Finite ℝ ↥((homogeneousCliffordSubmodule n d).restrictScalars ℝ) :=
  Module.Finite.equiv (homogeneousCliffordRestrictScalarsEquiv n d).symm

/-- Degree-`d` homogeneous monogenic polynomials form a finite-dimensional real vector space:
they are a submodule of the degree-`d` homogeneous piece, which has the explicit finite
Clifford-monomial basis `homogeneousCliffordMonomialBasis`. -/
instance homogeneousMonogenicModuleFinite (n d : ℕ) :
    Module.Finite ℝ (HomogeneousMonogenicPolynomial n d) :=
  Submodule.finiteDimensional_of_le
    (S₁ := homogeneousMonogenicSubmodule n d)
    (S₂ := (homogeneousCliffordSubmodule n d).restrictScalars ℝ) inf_le_left

/-- Every real vector space is free, but instance search does not find this for submodules of
`CliffordPolynomial n`: the additive group structure that `Module.Free.of_divisionRing` needs
travels through the ring structure of the tensor product, and typeclass resolution will not
unfold that far.  Supplying `Submodule.addCommGroup` explicitly closes the gap.  The instance
is needed to count the Fischer product decomposition with `Module.finrank_pi_fintype`. -/
instance homogeneousMonogenicModuleFree (n d : ℕ) :
    Module.Free ℝ (HomogeneousMonogenicPolynomial n d) :=
  @Module.Free.of_divisionRing ℝ (HomogeneousMonogenicPolynomial n d) Real.instDivisionRing
    (Submodule.addCommGroup _) (by infer_instance)

/-! ### Position powers as a linear map -/

/-- Iterated application of the Clifford position operator, packaged as a real-linear map. -/
def polynomialPositionPowerLinearMap {n : ℕ} :
    ℕ → (CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n)
  | 0 => LinearMap.id
  | s + 1 => (polynomialPositionLinearMap (n := n)).comp (polynomialPositionPowerLinearMap s)

/-- The linear-map packaging of the iterated position operator computes the plain iterate.
True by `rfl`: both sides are the same `s`-fold composite, one recorded as a bundled map. -/
@[simp]
theorem polynomialPositionPowerLinearMap_apply
    {n : ℕ} (s : ℕ) (f : CliffordPolynomial n) :
    polynomialPositionPowerLinearMap s f = polynomialPositionPower s f := by
  induction s with
  | zero => rfl
  | succ s ih =>
      show polynomialPositionLinearMap (polynomialPositionPowerLinearMap s f) = _
      rw [ih]
      rfl

/-- `s` position factors raise homogeneous degree by `s`. -/
theorem polynomialPositionPower_mem_homogeneous
    {n k : ℕ} (s : ℕ) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialPositionPower s f ∈ homogeneousCliffordSubmodule n (k + s) := by
  induction s with
  | zero => simpa using hf
  | succ s ih =>
      rw [polynomialPositionPower_succ]
      exact polynomialPosition_mem_homogeneous ih

/-! ### The Fischer decomposition as a linear equivalence -/

/-- A tuple of monogenic Fischer coefficients: one monogenic polynomial in each complementary
degree `d - s`, for `s ≤ d`. -/
abbrev HomogeneousMonogenicTuple (n d : ℕ) :=
  ∀ s : Fin (d + 1), HomogeneousMonogenicPolynomial n (d - (s : ℕ))

/-- Assembling a tuple of monogenic coefficients lands in the degree-`d` homogeneous piece. -/
theorem fischerAssembly_mem {n d : ℕ} (M : HomogeneousMonogenicTuple n d) :
    ∑ s : Fin (d + 1), polynomialPositionPower (s : ℕ) (M s).1 ∈
      homogeneousCliffordSubmodule n d := by
  refine Submodule.sum_mem _ fun s _ => ?_
  have hmem : (M s).1 ∈ homogeneousCliffordSubmodule n (d - (s : ℕ)) :=
    ((mem_homogeneousMonogenicSubmodule _).mp (M s).2).1
  have hpow := polynomialPositionPower_mem_homogeneous (s : ℕ) hmem
  have hs : d - (s : ℕ) + (s : ℕ) = d := Nat.sub_add_cancel (Nat.lt_succ_iff.mp s.2)
  rwa [hs] at hpow

/-- The Fischer assembly map `(Mₛ) ↦ ∑ₛ Xˢ Mₛ`, from tuples of monogenic coefficients to the
degree-`d` homogeneous Clifford polynomials. -/
def fischerAssembly (n d : ℕ) :
    HomogeneousMonogenicTuple n d →ₗ[ℝ] HomogeneousCliffordPolynomial n d where
  toFun M := ⟨∑ s : Fin (d + 1), polynomialPositionPower (s : ℕ) (M s).1,
    fischerAssembly_mem M⟩
  map_add' M N := by
    refine Subtype.ext ?_
    change ∑ s : Fin (d + 1), polynomialPositionPower (s : ℕ) ((M s).1 + (N s).1) =
      (∑ s : Fin (d + 1), polynomialPositionPower (s : ℕ) (M s).1) +
        ∑ s : Fin (d + 1), polynomialPositionPower (s : ℕ) (N s).1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← polynomialPositionPowerLinearMap_apply (s : ℕ) ((M s).1 + (N s).1),
      ← polynomialPositionPowerLinearMap_apply (s : ℕ) (M s).1,
      ← polynomialPositionPowerLinearMap_apply (s : ℕ) (N s).1, map_add]
  map_smul' c M := by
    refine Subtype.ext ?_
    change ∑ s : Fin (d + 1), polynomialPositionPower (s : ℕ) (c • (M s).1) =
      c • ∑ s : Fin (d + 1), polynomialPositionPower (s : ℕ) (M s).1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← polynomialPositionPowerLinearMap_apply (s : ℕ) (c • (M s).1),
      ← polynomialPositionPowerLinearMap_apply (s : ℕ) (M s).1, map_smul]

/-- Value of the Fischer assembly map. True by `rfl`: `fischerAssembly` is *defined* as that
sum, with the homogeneity proof attached. -/
@[simp]
theorem fischerAssembly_apply {n d : ℕ} (M : HomogeneousMonogenicTuple n d) :
    (fischerAssembly n d M).1 =
      ∑ s : Fin (d + 1), polynomialPositionPower (s : ℕ) (M s).1 :=
  rfl

/-- Extend a tuple of monogenic coefficients to the raw function `ℕ → CliffordPolynomial n`
used by the Fischer existence and uniqueness statements. -/
private def fischerTupleExtend {n d : ℕ} (M : HomogeneousMonogenicTuple n d) :
    ℕ → CliffordPolynomial n :=
  fun s => if h : s < d + 1 then (M ⟨s, h⟩).1 else 0

private theorem fischerTupleExtend_mem
    {n d : ℕ} (M : HomogeneousMonogenicTuple n d) :
    ∀ s ∈ Finset.range (d + 1),
      fischerTupleExtend M s ∈ homogeneousMonogenicSubmodule n (d - s) := by
  intro s hs
  have h := Finset.mem_range.mp hs
  simp only [fischerTupleExtend, h, ↓reduceDIte]
  exact (M ⟨s, h⟩).2

private theorem fischerTupleExtend_sum
    {n d : ℕ} (M : HomogeneousMonogenicTuple n d) :
    ∑ s ∈ Finset.range (d + 1), polynomialPositionPower s (fischerTupleExtend M s) =
      ∑ s : Fin (d + 1), polynomialPositionPower (s : ℕ) (M s).1 := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun s => polynomialPositionPower s (fischerTupleExtend M s)) (d + 1)]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp only [fischerTupleExtend, s.2, ↓reduceDIte, Fin.eta]

/-- Fischer assembly is injective: this is uniqueness of the classical Fischer expansion,
`homogeneousCliffordFischer_classical_unique`. -/
theorem fischerAssembly_injective {n d : ℕ} (hn : 0 < n) :
    Function.Injective (fischerAssembly n d) := by
  intro M N hMN
  have hsum : ∑ s ∈ Finset.range (d + 1),
      polynomialPositionPower s (fischerTupleExtend M s) =
      ∑ s ∈ Finset.range (d + 1),
        polynomialPositionPower s (fischerTupleExtend N s) := by
    rw [fischerTupleExtend_sum, fischerTupleExtend_sum]
    exact congrArg Subtype.val hMN
  have hcoef := homogeneousCliffordFischer_classical_unique hn
    (fischerTupleExtend_mem M) (fischerTupleExtend_mem N) hsum
  funext s
  refine Subtype.ext ?_
  have hs := hcoef (s : ℕ) (Finset.mem_range.mpr s.2)
  simpa only [fischerTupleExtend, s.2, ↓reduceDIte, Fin.eta] using hs

/-- Fischer assembly is surjective: this is existence of the classical Fischer expansion,
`homogeneousCliffordFischer_classical_exists`. -/
theorem fischerAssembly_surjective {n d : ℕ} (hn : 0 < n) :
    Function.Surjective (fischerAssembly n d) := by
  intro f
  obtain ⟨M, hMmem, hMsum⟩ := homogeneousCliffordFischer_classical_exists hn f
  refine ⟨fun s => ⟨M (s : ℕ), hMmem (s : ℕ) (Finset.mem_range.mpr s.2)⟩, ?_⟩
  refine Subtype.ext ?_
  rw [fischerAssembly_apply, hMsum]
  exact Fin.sum_univ_eq_sum_range (fun s => polynomialPositionPower s (M s)) (d + 1)

/-- **The Fischer decomposition as a linear equivalence.**  In positive spatial dimension the
degree-`d` homogeneous Clifford polynomials are linearly isomorphic to the tuples of monogenic
coefficients `(M_{d-s})_{s ≤ d}`, via `(Mₛ) ↦ ∑ₛ Xˢ Mₛ`.  Existence of the expansion is
surjectivity, uniqueness is injectivity. -/
def fischerAssemblyEquiv {n d : ℕ} (hn : 0 < n) :
    HomogeneousMonogenicTuple n d ≃ₗ[ℝ] HomogeneousCliffordPolynomial n d :=
  LinearEquiv.ofBijective (fischerAssembly n d)
    ⟨fischerAssembly_injective hn, fischerAssembly_surjective hn⟩

/-! ### Telescoping -/

/-- Counting both sides of the Fischer equivalence: the degree-`d` homogeneous Clifford space has
the dimension of the product of the monogenic spaces in all degrees up to `d`. -/
theorem finrank_homogeneousCliffordPolynomial_eq_sum_monogenic
    {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ (HomogeneousCliffordPolynomial n d) =
      ∑ j ∈ Finset.range (d + 1),
        Module.finrank ℝ (HomogeneousMonogenicPolynomial n j) := by
  rw [← (fischerAssemblyEquiv (n := n) (d := d) hn).finrank_eq,
    Module.finrank_pi_fintype ℝ,
    Fin.sum_univ_eq_sum_range
      (fun s => Module.finrank ℝ (HomogeneousMonogenicPolynomial n (d - s))) (d + 1)]
  simpa using
    Finset.sum_range_reflect
      (fun j => Module.finrank ℝ (HomogeneousMonogenicPolynomial n j)) (d + 1)

/-- Consecutive homogeneous Clifford dimensions differ by the dimension of the monogenic space
in the higher degree. -/
theorem finrank_homogeneousCliffordPolynomial_succ
    {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ (HomogeneousCliffordPolynomial n (d + 1)) =
      Module.finrank ℝ (HomogeneousCliffordPolynomial n d) +
        Module.finrank ℝ (HomogeneousMonogenicPolynomial n (d + 1)) := by
  rw [finrank_homogeneousCliffordPolynomial_eq_sum_monogenic hn (d + 1),
    finrank_homogeneousCliffordPolynomial_eq_sum_monogenic hn d, Finset.sum_range_succ]

/-- The monogenic space in degree `0` is the whole degree-`0` homogeneous space: constants are
monogenic. -/
theorem finrank_homogeneousMonogenic_zero {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial n 0) =
      Module.finrank ℝ (HomogeneousCliffordPolynomial n 0) := by
  rw [finrank_homogeneousCliffordPolynomial_eq_sum_monogenic hn 0]
  simp

/-- **The telescoping step.**  The dimension of the degree-`d+1` monogenic space is the jump in
the dimension of the homogeneous Clifford spaces from degree `d` to degree `d+1`. -/
theorem finrank_homogeneousMonogenic_eq_sub
    {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial n (d + 1)) =
      Module.finrank ℝ (HomogeneousCliffordPolynomial n (d + 1)) -
        Module.finrank ℝ (HomogeneousCliffordPolynomial n d) := by
  rw [finrank_homogeneousCliffordPolynomial_succ hn d]
  omega

/-! ### The closed form -/

/-- **Classical dimension formula for homogeneous monogenic polynomials.**  For `0 < n` the real
dimension of the space of degree-`d` homogeneous `Cl_{0,n}`-valued polynomials on `ℝ^n`
annihilated by the Euclidean Dirac operator is `2 ^ n * (n + d - 2).choose d`.

This is *not* `finrank_homogeneousCKMonogenic_closedForm`, which counts the degree-`d` kernel of
the Cauchy–Kovalevskaya operator on `ℝ^{n+1}` and gives `2 ^ n * (n + d - 1).choose d`; see the
module docstring. -/
theorem finrank_homogeneousMonogenic_closedForm {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial n d) =
      2 ^ n * (n + d - 2).choose d := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  cases d with
  | zero =>
      rw [finrank_homogeneousMonogenic_zero hn,
        finrank_homogeneousCliffordPolynomial_closedForm]
      simp
  | succ e =>
      rw [finrank_homogeneousMonogenic_eq_sub hn e,
        finrank_homogeneousCliffordPolynomial_closedForm,
        finrank_homogeneousCliffordPolynomial_closedForm,
        show p + 1 + (e + 1) - 1 = p + e + 1 by omega,
        show p + 1 + e - 1 = p + e by omega,
        show p + 1 + (e + 1) - 2 = p + e by omega,
        Nat.choose_succ_succ' (p + e) e, Nat.mul_add]
      omega

/-! ### Low-degree sanity checks

The closed form at values known independently (`F1`: a plausible formula can be the wrong one).
The proofs only evaluate the closed form; the independent derivations are docstring prose. -/

/-- Every constant is monogenic, so the degree-`0` monogenic space is all of `Cl_{0,n}`. -/
theorem finrank_homogeneousMonogenic_degree_zero {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial n 0) = 2 ^ n := by
  rw [finrank_homogeneousMonogenic_closedForm hn]
  simp

/-- The degree-one monogenics have dimension `2 ^ n * (n - 1)`: solving
`∑ᵢ eᵢ aᵢ = 0` for `∑ᵢ aᵢ xᵢ` leaves `n - 1` free Clifford coefficients. -/
theorem finrank_homogeneousMonogenic_degree_one {n : ℕ} (hn : 0 < n) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial n 1) = 2 ^ n * (n - 1) := by
  rw [finrank_homogeneousMonogenic_closedForm hn]
  congr 1
  rw [show n + 1 - 2 = n - 1 by omega, Nat.choose_one_right]

/-- In one spatial variable there are no monogenic polynomials of positive degree:
`D (a x₁ ^ d) = d • (e₁ a) x₁ ^ {d-1}` and `e₁` is invertible. -/
theorem finrank_homogeneousMonogenic_one_dim {d : ℕ} (hd : 0 < d) :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial 1 d) = 0 := by
  rw [finrank_homogeneousMonogenic_closedForm Nat.one_pos]
  rw [show 1 + d - 2 = d - 1 by omega, Nat.choose_eq_zero_of_lt (by omega)]
  simp

/-- Two spatial variables, degree one: `D (a x₁ + b x₂) = e₁ a + e₂ b = 0` forces
`a = e₁ e₂ b` with `b ∈ Cl_{0,2}` free, so the dimension is `4`. -/
theorem finrank_homogeneousMonogenic_two_one :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial 2 1) = 4 := by
  rw [finrank_homogeneousMonogenic_closedForm Nat.zero_lt_two]
  rfl

/-- Two spatial variables, degree two: `dim P₂ - dim P₁ = 12 - 8 = 4`. -/
theorem finrank_homogeneousMonogenic_two_two :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial 2 2) = 4 := by
  rw [finrank_homogeneousMonogenic_closedForm Nat.zero_lt_two]
  rfl

/-- Three spatial variables, degree two: `2 ^ 3 * (3).choose 2 = 24`. -/
theorem finrank_homogeneousMonogenic_three_two :
    Module.finrank ℝ (HomogeneousMonogenicPolynomial 3 2) = 24 := by
  rw [finrank_homogeneousMonogenic_closedForm (by norm_num)]
  rfl

end CliffordAnalysis
