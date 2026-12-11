/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.MonogenicDimension
public import CliffordAnalysis.Polynomial.RightModule

/-!
# The right Dirac operator, and left/right duality

Every operator in this library so far multiplies by the Clifford generators on the **left**, and
"monogenic" has meant left monogenic throughout.  Audit finding `R9`/`F10` records the
consequences: no right Dirac operator, no two-sided monogenicity, no left/right duality.
`Polynomial/RightModule.lean` supplied the right *module* structure; this file supplies the
missing operator and the duality that relates the two theories.

## The operator and the duality

`polynomialRightDirac f = ∑ᵢ (∂ᵢ f) eᵢ`, with the generators on the right.  It is **not** a
restatement of `polynomialDirac`: the two differ on a polynomial as simple as `e₀e₁ x₀`, which
`CliffordAnalysis.Examples.RightDirac` proves rather than asserts
(`polynomialDirac_ne_polynomialRightDirac`).

The bridge is grade reversion `CliffordAlgebra.reverse`, the main anti-automorphism, applied to
the Clifford tensor factor (`polynomialReverse`).  Since reversion turns `a * b` into
`reverse b * reverse a` and fixes the generators, it intertwines the two operators:

`polynomialReverse (D f) = D_r (polynomialReverse f)`   (`polynomialReverse_polynomialDirac`)

Everything else follows from that one identity and involutivity of reversion, rather than from
redoing the Clifford symmetrization on the other side:

* `polynomialRightDirac_sq`: `D_r² = -Δ`, conjugated from `polynomialDirac_sq`;
* `polynomialRightMonogenic_polynomialReverse_iff`: reversion is a bijection between the left
  and right monogenic polynomials — the classical left/right duality;
* right monogenics are harmonic, and form a **left** `Cl_{0,n}`-module, mirroring the right
  module structure on the left monogenics.

## What is still missing

Two-sided monogenicity (`D f = 0 ∧ D_r f = 0`) is definable from what is here but is not
developed: no Fischer decomposition, dimension count or basis is proved for it, and the
decompositions of the library remain statements about *left* monogenics.  Reversion is an
anti-automorphism, so the duality is an isomorphism of real vector spaces, **not** of Clifford
modules; it exchanges the left and right module structures.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## Reversion on polynomials -/

/-- Grade reversion applied to the Clifford coefficient of a polynomial. -/
def polynomialReverse {n : ℕ} : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  LinearMap.rTensor (MvPolynomial (Fin n) ℝ)
    (CliffordAlgebra.reverse (Q := euclideanQuadraticForm n))

/-- Value on a pure tensor; true by `rfl`, since `polynomialReverse` is *defined* as `rTensor`
of reversion. -/
@[simp]
theorem polynomialReverse_tmul
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (p : MvPolynomial (Fin n) ℝ) :
    polynomialReverse (CliffordPolynomial.tmul a p) =
      CliffordPolynomial.tmul (CliffordAlgebra.reverse a) p :=
  rfl

/-- Reversion is involutive on polynomials, as on the algebra. -/
@[simp]
theorem polynomialReverse_polynomialReverse
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialReverse (polynomialReverse f) = f := by
  induction f using TensorProduct.inductionOn with
  | tmul a p => simp [CliffordAlgebra.reverse_reverse]
  | add f g hf hg => simp [hf, hg]

/-- Reversion on polynomials, as a linear equivalence. -/
def polynomialReverseEquiv (n : ℕ) : CliffordPolynomial n ≃ₗ[ℝ] CliffordPolynomial n where
  toFun := polynomialReverse
  invFun := polynomialReverse
  left_inv := polynomialReverse_polynomialReverse
  right_inv := polynomialReverse_polynomialReverse
  map_add' := map_add _
  map_smul' := map_smul _

/-- Value of the reversion equivalence; true by `rfl`. -/
@[simp]
theorem polynomialReverseEquiv_apply {n : ℕ} (f : CliffordPolynomial n) :
    polynomialReverseEquiv n f = polynomialReverse f :=
  rfl

/-- Reversion turns left multiplication into right multiplication by the reversed element: the
defining property of the main anti-automorphism, read on polynomials. -/
theorem polynomialReverse_smul
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (f : CliffordPolynomial n) :
    polynomialReverse (a • f) =
      polynomialRightMul (CliffordAlgebra.reverse a) (polynomialReverse f) := by
  induction f using TensorProduct.inductionOn with
  | tmul b p =>
      rw [TensorProduct.smul_tmul']
      show CliffordPolynomial.tmul (CliffordAlgebra.reverse (a • b)) p =
        polynomialRightMul (CliffordAlgebra.reverse a)
          (CliffordPolynomial.tmul (CliffordAlgebra.reverse b) p)
      rw [polynomialRightMul_tmul, smul_eq_mul, CliffordAlgebra.reverse.map_mul]
  | add f g hf hg => simp [smul_add, hf, hg]

/-- Reversion acts on the Clifford factor, differentiation on the polynomial factor, so the two
commute. -/
theorem polynomialReverse_polynomialPartialDerivative
    {n : ℕ} (i : Fin n) (f : CliffordPolynomial n) :
    polynomialReverse (polynomialPartialDerivative i f) =
      polynomialPartialDerivative i (polynomialReverse f) := by
  induction f using TensorProduct.inductionOn with
  | tmul a p => simp
  | add f g hf hg => simp [hf, hg]

/-! ## The right Dirac operator -/

/-- The **right** Euclidean Dirac operator `f ↦ ∑ᵢ (∂ᵢ f) eᵢ`, with the generators multiplying on
the right.  This is a different operator from `polynomialDirac`, not a restatement of it. -/
def polynomialRightDirac {n : ℕ} (f : CliffordPolynomial n) : CliffordPolynomial n :=
  ∑ i : Fin n,
    polynomialRightMul (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))
      (polynomialPartialDerivative i f)

/-- Defining formula of the right Dirac operator; true by `rfl`. -/
theorem polynomialRightDirac_eq_sum {n : ℕ} (f : CliffordPolynomial n) :
    polynomialRightDirac f =
      ∑ i : Fin n,
        polynomialRightMul (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))
          (polynomialPartialDerivative i f) :=
  rfl

/-- The right Dirac operator is real-linear. -/
def polynomialRightDiracLinearMap {n : ℕ} :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n where
  toFun := polynomialRightDirac
  map_add' f g := by
    show polynomialRightDirac (f + g) = polynomialRightDirac f + polynomialRightDirac g
    rw [polynomialRightDirac_eq_sum, polynomialRightDirac_eq_sum, polynomialRightDirac_eq_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_add (polynomialPartialDerivative i) f g, map_add]
  map_smul' c f := by
    show polynomialRightDirac (c • f) = c • polynomialRightDirac f
    rw [polynomialRightDirac_eq_sum, polynomialRightDirac_eq_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.map_smul_of_tower (polynomialPartialDerivative i) c f, map_smul]

/-- Value of the bundled right Dirac operator; true by `rfl`. -/
@[simp]
theorem polynomialRightDiracLinearMap_apply {n : ℕ} (f : CliffordPolynomial n) :
    polynomialRightDiracLinearMap f = polynomialRightDirac f :=
  rfl

/-- The right Dirac operator kills zero. -/
@[simp]
theorem polynomialRightDirac_zero {n : ℕ} :
    polynomialRightDirac (0 : CliffordPolynomial n) = 0 :=
  map_zero (polynomialRightDiracLinearMap (n := n))

/-- **Reversion intertwines the two Dirac operators.**  This is the one computation of the file;
everything below is a consequence of it and of involutivity. -/
theorem polynomialReverse_polynomialDirac
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialReverse (polynomialDirac f) =
      polynomialRightDirac (polynomialReverse f) := by
  classical
  rw [polynomialDirac_eq_sum, map_sum, polynomialRightDirac_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polynomialReverse_smul, polynomialReverse_polynomialPartialDerivative,
    CliffordAlgebra.reverse_ι]

/-- The right Dirac operator is reversion-conjugate to the left one. -/
theorem polynomialRightDirac_eq_reverse_conj
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialRightDirac f =
      polynomialReverse (polynomialDirac (polynomialReverse f)) := by
  rw [polynomialReverse_polynomialDirac, polynomialReverse_polynomialReverse]

/-- Reversion commutes with the Laplacian, which differentiates the polynomial factor only. -/
theorem polynomialReverse_polynomialLaplacian
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialReverse (polynomialLaplacian f) =
      polynomialLaplacian (polynomialReverse f) := by
  classical
  rw [polynomialLaplacian_eq_sum, polynomialLaplacian_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polynomialReverse_polynomialPartialDerivative,
    polynomialReverse_polynomialPartialDerivative]

/-- **`D_r² = -Δ` for the right Dirac operator**, conjugated from the left identity rather than
reproved: reversion is involutive and commutes with `Δ`. -/
theorem polynomialRightDirac_sq {n : ℕ} (f : CliffordPolynomial n) :
    polynomialRightDirac (polynomialRightDirac f) = -polynomialLaplacian f := by
  rw [polynomialRightDirac_eq_reverse_conj, polynomialRightDirac_eq_reverse_conj,
    polynomialReverse_polynomialReverse, polynomialDirac_sq,
    map_neg, polynomialReverse_polynomialLaplacian, polynomialReverse_polynomialReverse]

/-! ## Right monogenic polynomials -/

/-- A polynomial is **right monogenic** when the right Dirac operator kills it. -/
def PolynomialRightMonogenic {n : ℕ} (f : CliffordPolynomial n) : Prop :=
  polynomialRightDirac f = 0

/-- **Left/right duality.**  Reversion is a bijection between left and right monogenic
polynomials.  It is an anti-automorphism on coefficients, so this is an isomorphism of real
vector spaces and exchanges the two module structures; it is not Clifford-linear. -/
theorem polynomialRightMonogenic_polynomialReverse_iff
    {n : ℕ} (f : CliffordPolynomial n) :
    PolynomialRightMonogenic (polynomialReverse f) ↔ PolynomialMonogenic f := by
  constructor
  · intro h
    have := congrArg polynomialReverse h
    rwa [← polynomialReverse_polynomialDirac, polynomialReverse_polynomialReverse,
      map_zero] at this
  · intro h
    show polynomialRightDirac (polynomialReverse f) = 0
    rw [← polynomialReverse_polynomialDirac, h, map_zero]

/-- A right monogenic polynomial is harmonic, by `D_r² = -Δ`. -/
theorem PolynomialRightMonogenic.polynomialHarmonic
    {n : ℕ} {f : CliffordPolynomial n} (hf : PolynomialRightMonogenic f) :
    PolynomialHarmonic f := by
  have h := polynomialRightDirac_sq f
  rw [show polynomialRightDirac f = 0 from hf, polynomialRightDirac_zero] at h
  show polynomialLaplacian f = 0
  exact neg_eq_zero.mp h.symm

/-- Right multiplication does **not** preserve right monogenicity in general, but left
multiplication does: the right Dirac operator multiplies by the generators on the right, so a
constant on the left commutes with it. -/
theorem PolynomialRightMonogenic.smul
    {n : ℕ} {f : CliffordPolynomial n} (hf : PolynomialRightMonogenic f)
    (a : EuclideanCliffordAlgebra n) :
    PolynomialRightMonogenic (a • f) := by
  classical
  show polynomialRightDirac (a • f) = 0
  rw [polynomialRightDirac_eq_sum]
  have hzero : ∀ i : Fin n,
      polynomialRightMul (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))
          (polynomialPartialDerivative i (a • f)) =
        a • polynomialRightMul
          (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))
          (polynomialPartialDerivative i f) := by
    intro i
    rw [map_smul, polynomialRightMul_smul]
  rw [Finset.sum_congr rfl fun i _ => hzero i, ← Finset.smul_sum,
    show ∑ i : Fin n, polynomialRightMul
      (CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i))
      (polynomialPartialDerivative i f) = polynomialRightDirac f from rfl,
    show polynomialRightDirac f = 0 from hf, smul_zero]

/-- The degree-`k` homogeneous right monogenic polynomials, a real submodule. -/
def homogeneousRightMonogenicSubmodule (n k : ℕ) :
    Submodule ℝ (CliffordPolynomial n) :=
  (homogeneousCliffordSubmodule n k).restrictScalars ℝ ⊓
    LinearMap.ker (polynomialRightDiracLinearMap (n := n))

/-- Membership unfolding, true by `rfl`: the submodule is *defined* as that intersection. -/
@[simp]
theorem mem_homogeneousRightMonogenicSubmodule
    {n k : ℕ} (f : CliffordPolynomial n) :
    f ∈ homogeneousRightMonogenicSubmodule n k ↔
      f ∈ homogeneousCliffordSubmodule n k ∧ PolynomialRightMonogenic f := by
  simp [homogeneousRightMonogenicSubmodule, PolynomialRightMonogenic]

/-- Reversion preserves homogeneous degree, acting on the Clifford factor only. -/
theorem polynomialReverse_mem_homogeneous
    {n k : ℕ} {f : CliffordPolynomial n} (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialReverse f ∈ homogeneousCliffordSubmodule n k := by
  obtain ⟨t, rfl⟩ : ∃ t, homogeneousCliffordInclusion n k t = f := hf
  induction t using TensorProduct.inductionOn with
  | tmul a p =>
      rw [homogeneousCliffordInclusion_tmul, polynomialReverse_tmul]
      exact CliffordPolynomial.tmul_mem_homogeneous _ p.2
  | add t₁ t₂ h₁ h₂ =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ h₁ h₂

/-- **The duality, degreewise**: reversion is a real-linear isomorphism from the degree-`k`
left monogenics onto the degree-`k` right monogenics.  Every dimension statement about the left
theory therefore transfers to the right one. -/
def homogeneousMonogenicReverseEquiv (n k : ℕ) :
    ↥(homogeneousMonogenicSubmodule n k) ≃ₗ[ℝ] ↥(homogeneousRightMonogenicSubmodule n k) where
  toFun f :=
    ⟨polynomialReverse f.1, by
      obtain ⟨hhom, hmono⟩ := (mem_homogeneousMonogenicSubmodule f.1).mp f.2
      exact (mem_homogeneousRightMonogenicSubmodule _).mpr
        ⟨polynomialReverse_mem_homogeneous hhom,
          (polynomialRightMonogenic_polynomialReverse_iff f.1).mpr hmono⟩⟩
  invFun F :=
    ⟨polynomialReverse F.1, by
      obtain ⟨hhom, hmono⟩ := (mem_homogeneousRightMonogenicSubmodule F.1).mp F.2
      refine (mem_homogeneousMonogenicSubmodule _).mpr
        ⟨polynomialReverse_mem_homogeneous hhom, ?_⟩
      refine (polynomialRightMonogenic_polynomialReverse_iff _).mp ?_
      rwa [polynomialReverse_polynomialReverse]⟩
  left_inv f := Subtype.ext (polynomialReverse_polynomialReverse f.1)
  right_inv F := Subtype.ext (polynomialReverse_polynomialReverse F.1)
  map_add' f g := Subtype.ext (map_add polynomialReverse f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul polynomialReverse c f.1)

/-- The right monogenic spaces have the dimensions of the left ones, by the duality. -/
theorem finrank_homogeneousRightMonogenic_closedForm
    {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ ↥(homogeneousRightMonogenicSubmodule n d) =
      2 ^ n * (n + d - 2).choose d := by
  rw [← (homogeneousMonogenicReverseEquiv n d).finrank_eq,
    finrank_homogeneousMonogenic_closedForm hn]

end CliffordAnalysis
