/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.FischerDirectSum
public import CliffordAnalysis.Polynomial.RightDirac
public import ClassicalAnalysis.PolynomialFischer.FischerOperator
public import CliffordAnalysis.Polynomial.ScalarFischerBridge
public import CliffordAnalysis.Polynomial.HarmonicDimension

/-!
# The Clifford-valued Fischer form

`ClassicalAnalysis/PolynomialFischer/FischerInner.lean` supplies the real Fischer inner product `⟨p, q⟩ = ∑_α α!(coeff α p)
(coeff α q)` on `MvPolynomial (Fin n) ℝ`.  Audit finding `W12` records what it leaves out: the
Fischer form of the Clifford-analysis literature is **`Cl_{0,n}`-valued**, built from the
Clifford conjugation `a ↦ ā`, and it is the form for which the *monogenic* Fischer decomposition
`P_d = M_d ⊕ x·P_{d-1}` is orthogonal.  This file constructs it.

## The form

On pure tensors,

`⟨a ⊗ p, b ⊗ q⟩ = ⟨p, q⟩_scalar • (ā b)`,

extended bilinearly (`cliffordFischerBilin`, built by `TensorProduct.lift` twice).  Here
`ā = reverse (involute a)` is the Clifford conjugation (`cliffordConj`), which sends every
generator `eᵢ` to `-eᵢ` and reverses products.  For `f = ∑_α x^α a_α`, `g = ∑_α x^α b_α` this is
the classical `∑_α α! ā_α b_α`.

## What is proved

* the form is a **Clifford sesquilinear form for the right module structure**:
  `⟨f a, g⟩ = ā ⟨f, g⟩` and `⟨f, g a⟩ = ⟨f, g⟩ a` (`cliffordFischerInner_polynomialRightMul_left`,
  `cliffordFischerInner_polynomialRightMul_right`); the left action is carried across as
  `⟨c • f, g⟩ = ⟨f, c̄ • g⟩` (`cliffordFischerInner_smul_left`);
* it is **conjugate-symmetric**: `conj ⟨f, g⟩ = ⟨g, f⟩` (`cliffordFischerInner_conj`);
* on scalar polynomials it is the scalar form: `⟨1 ⊗ p, 1 ⊗ q⟩ = ⟨p, q⟩ • 1`
  (`cliffordFischerInner_ofMvPolynomial`);
* **adjointness**: `xᵢ` is adjoint to `∂ᵢ` (`cliffordFischerInner_polynomialCoordinateMultiplication`),
  each generator is skew-adjoint (`cliffordFischerInner_generator_smul`), and therefore the
  position operator `x = ∑ᵢ eᵢxᵢ` is adjoint to minus the Dirac operator:

  `⟨x f, g⟩ = -⟨f, D g⟩`   (`cliffordFischerInner_polynomialPosition`);

* **orthogonality of the monogenic Fischer decomposition**: a monogenic polynomial is orthogonal
  to every `x`-multiple (`cliffordFischerInner_polynomialPosition_eq_zero_of_monogenic`), hence
  the monogenic summand `M_d` of `Polynomial/FischerDirectSum.lean` is orthogonal to every
  position-monogenic piece `x^s M_{d-s}` with `s ≥ 1`
  (`cliffordFischerInner_positionMonogenicPiece_eq_zero`); and, iterating the adjointness
  against `D (x^{m+1} N) = c · x^m N` for `N` homogeneous monogenic
  (`exists_polynomialDirac_polynomialPositionPower_succ`), **the pieces are pairwise
  orthogonal** (`cliffordFischerInner_positionMonogenicPiece_eq_zero_of_ne`), so the monogenic
  Fischer decomposition is an orthogonal direct sum;
* since `|x|² = -x²` and `D² = -Δ`, multiplication by `|x|²` is adjoint to the Laplacian
  (`cliffordFischerInner_polynomialRadiusSq`) and a harmonic polynomial is orthogonal to
  every positive radial power (`cliffordFischerInner_polynomialRadiusPower_eq_zero_of_harmonic`).

## Scope, and what is *not* proved

The form takes values in `Cl_{0,n}`, so "positive definite" is not a statement about it but
about its scalar part `[⟨f, f⟩]₀`.  Classically `[ā a]₀ = ∑_A a_A²` for `a = ∑_A a_A e_A`, so the
scalar part is a positive definite real form; **that computation is not carried out here**.  It
needs the multiplication table of the canonical basis `euclideanCliffordBasis`, which is
transported from the exterior algebra and has no product formula in this library.  Consequently:

* no real inner product is extracted from the form, and nothing about it feeds mathlib's
  `InnerProductSpace` API;
* "orthogonal" below means `⟨f, g⟩ = 0` in `Cl_{0,n}`, which is the classical meaning — and it is
  stronger than vanishing of the scalar part — but it does not by itself yield independence of
  the summands.  Independence of the monogenic grading is proved separately, by the uniqueness
  theorem, in `Polynomial/FischerDirectSum.lean`;
* the harmonic Clifford-valued grading `⨁ |x|^{2j} H_{d-2j}` is treated in
  `Polynomial/FischerRadialOrthogonal.lean`, which names its pieces and proves them pairwise
  orthogonal; here only its first summand is shown orthogonal to the rest.

The sign in `⟨x f, g⟩ = -⟨f, D g⟩` is forced by the conventions in use: `eᵢ² = -1`, conjugation
`ēᵢ = -eᵢ`, and `D = ∑ᵢ eᵢ∂ᵢ`.  Literature that writes `⟨x f, g⟩ = ⟨f, ∂ g⟩` differs from this
file by a sign in the definition of the form or of the operator, not in substance.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis
open scoped TensorProduct

/-! ## Clifford conjugation -/

/-- The **Clifford conjugation** `ā = reverse (involute a)`, the composite of the grade involution
and the reversion anti-automorphism.  It sends every vector to its negative and reverses
products. -/
def cliffordConj {n : ℕ} : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n :=
  (CliffordAlgebra.reverse (Q := euclideanQuadraticForm n)).comp
    (CliffordAlgebra.involute (Q := euclideanQuadraticForm n)).toLinearMap

/-- Unfolding the conjugation; true by `rfl`. -/
theorem cliffordConj_apply {n : ℕ} (a : EuclideanCliffordAlgebra n) :
    cliffordConj a = CliffordAlgebra.reverse (CliffordAlgebra.involute a) :=
  rfl

/-- Conjugation is an anti-automorphism: it reverses products. -/
theorem cliffordConj_mul {n : ℕ} (a b : EuclideanCliffordAlgebra n) :
    cliffordConj (a * b) = cliffordConj b * cliffordConj a := by
  rw [cliffordConj_apply, cliffordConj_apply, cliffordConj_apply, map_mul,
    CliffordAlgebra.reverse.map_mul]

/-- Conjugation fixes `1`. -/
@[simp]
theorem cliffordConj_one {n : ℕ} : cliffordConj (1 : EuclideanCliffordAlgebra n) = 1 := by
  rw [cliffordConj_apply, map_one, CliffordAlgebra.reverse.map_one]

/-- Conjugation negates every vector: the involution does, and reversion fixes vectors. -/
@[simp]
theorem cliffordConj_ι {n : ℕ} (v : Fin n → ℝ) :
    cliffordConj (CliffordAlgebra.ι (euclideanQuadraticForm n) v) =
      -CliffordAlgebra.ι (euclideanQuadraticForm n) v := by
  rw [cliffordConj_apply, CliffordAlgebra.involute_ι, map_neg, CliffordAlgebra.reverse_ι]

/-- Conjugation negates every generator. -/
@[simp]
theorem cliffordConj_generator {n : ℕ} (i : Fin n) :
    cliffordConj (euclideanCliffordGenerator i) = -euclideanCliffordGenerator i := by
  unfold euclideanCliffordGenerator
  exact cliffordConj_ι _

/-- Conjugation is involutive: reversion and the involution commute and are each involutive. -/
@[simp]
theorem cliffordConj_cliffordConj {n : ℕ} (a : EuclideanCliffordAlgebra n) :
    cliffordConj (cliffordConj a) = a := by
  rw [cliffordConj_apply, cliffordConj_apply, ← CliffordAlgebra.reverse_involute,
    CliffordAlgebra.involute_involute, CliffordAlgebra.reverse_reverse]

/-! ## The form -/

/-- The form with the left argument a pure tensor `a ⊗ p`, as a linear map in the right
argument: `b ⊗ q ↦ ⟨p, q⟩ • (ā b)`. -/
def cliffordFischerRight {n : ℕ} (a : EuclideanCliffordAlgebra n) (p : MvPolynomial (Fin n) ℝ) :
    CliffordPolynomial n →ₗ[ℝ] EuclideanCliffordAlgebra n :=
  TensorProduct.lift
    (LinearMap.mk₂ ℝ (fun b q => fischerInner p q • (cliffordConj a * b))
      (fun b₁ b₂ q => by rw [mul_add, smul_add])
      (fun c b q => by rw [mul_smul_comm, smul_comm])
      (fun b q₁ q₂ => by rw [fischerInner_add_right, add_smul])
      (fun c b q => by rw [fischerInner_smul_right, mul_smul]))

/-- Value of `cliffordFischerRight` on a pure tensor; true by `rfl`. -/
@[simp]
theorem cliffordFischerRight_tmul
    {n : ℕ} (a b : EuclideanCliffordAlgebra n) (p q : MvPolynomial (Fin n) ℝ) :
    cliffordFischerRight a p (CliffordPolynomial.tmul b q) =
      fischerInner p q • (cliffordConj a * b) :=
  rfl

/-- The **Clifford-valued Fischer form**, bundled as a real-bilinear map
`CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n →ₗ[ℝ] Cl_{0,n}`.  On pure tensors,
`⟨a ⊗ p, b ⊗ q⟩ = ⟨p, q⟩ • (ā b)`. -/
def cliffordFischerBilin (n : ℕ) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n →ₗ[ℝ] EuclideanCliffordAlgebra n :=
  TensorProduct.lift
    (LinearMap.mk₂ ℝ (cliffordFischerRight (n := n))
      (fun a₁ a₂ p => TensorProduct.ext' fun b q => by
        show fischerInner p q • (cliffordConj (a₁ + a₂) * b) =
          fischerInner p q • (cliffordConj a₁ * b) + fischerInner p q • (cliffordConj a₂ * b)
        rw [map_add, add_mul, smul_add])
      (fun c a p => TensorProduct.ext' fun b q => by
        show fischerInner p q • (cliffordConj (c • a) * b) =
          c • (fischerInner p q • (cliffordConj a * b))
        rw [map_smul, smul_mul_assoc, smul_comm])
      (fun a p₁ p₂ => TensorProduct.ext' fun b q => by
        show fischerInner (p₁ + p₂) q • (cliffordConj a * b) =
          fischerInner p₁ q • (cliffordConj a * b) + fischerInner p₂ q • (cliffordConj a * b)
        rw [fischerInner_add_left, add_smul])
      (fun c a p => TensorProduct.ext' fun b q => by
        show fischerInner (c • p) q • (cliffordConj a * b) =
          c • (fischerInner p q • (cliffordConj a * b))
        rw [fischerInner_smul_left, mul_smul]))

/-- The Clifford-valued Fischer form, as a function of two arguments. -/
def cliffordFischerInner {n : ℕ} (f g : CliffordPolynomial n) : EuclideanCliffordAlgebra n :=
  cliffordFischerBilin n f g

/-- The bundled form computes the two-argument function; true by `rfl`. -/
@[simp]
theorem cliffordFischerBilin_apply {n : ℕ} (f g : CliffordPolynomial n) :
    cliffordFischerBilin n f g = cliffordFischerInner f g :=
  rfl

/-- **Value on pure tensors**: `⟨a ⊗ p, b ⊗ q⟩ = ⟨p, q⟩ • (ā b)`.  True by `rfl`: this is how
the form is defined, through two `TensorProduct.lift`s. -/
@[simp]
theorem cliffordFischerInner_tmul
    {n : ℕ} (a b : EuclideanCliffordAlgebra n) (p q : MvPolynomial (Fin n) ℝ) :
    cliffordFischerInner (CliffordPolynomial.tmul a p) (CliffordPolynomial.tmul b q) =
      fischerInner p q • (cliffordConj a * b) :=
  rfl

/-! ### Bilinearity -/

/-- Additivity in the left argument. -/
theorem cliffordFischerInner_add_left {n : ℕ} (f₁ f₂ g : CliffordPolynomial n) :
    cliffordFischerInner (f₁ + f₂) g = cliffordFischerInner f₁ g + cliffordFischerInner f₂ g := by
  show cliffordFischerBilin n (f₁ + f₂) g = cliffordFischerBilin n f₁ g + cliffordFischerBilin n f₂ g
  rw [map_add, LinearMap.add_apply]

/-- Additivity in the right argument. -/
theorem cliffordFischerInner_add_right {n : ℕ} (f g₁ g₂ : CliffordPolynomial n) :
    cliffordFischerInner f (g₁ + g₂) = cliffordFischerInner f g₁ + cliffordFischerInner f g₂ :=
  map_add (cliffordFischerBilin n f) g₁ g₂

/-- Real homogeneity in the left argument. -/
theorem cliffordFischerInner_real_smul_left {n : ℕ} (c : ℝ) (f g : CliffordPolynomial n) :
    cliffordFischerInner (c • f) g = c • cliffordFischerInner f g := by
  show cliffordFischerBilin n (c • f) g = c • cliffordFischerBilin n f g
  rw [map_smul, LinearMap.smul_apply]

/-- Real homogeneity in the right argument. -/
theorem cliffordFischerInner_real_smul_right {n : ℕ} (c : ℝ) (f g : CliffordPolynomial n) :
    cliffordFischerInner f (c • g) = c • cliffordFischerInner f g :=
  map_smul (cliffordFischerBilin n f) c g

/-- The form vanishes when the left argument does. -/
@[simp]
theorem cliffordFischerInner_zero_left {n : ℕ} (g : CliffordPolynomial n) :
    cliffordFischerInner 0 g = 0 := by
  show cliffordFischerBilin n 0 g = 0
  rw [map_zero, LinearMap.zero_apply]

/-- The form vanishes when the right argument does. -/
@[simp]
theorem cliffordFischerInner_zero_right {n : ℕ} (f : CliffordPolynomial n) :
    cliffordFischerInner f 0 = 0 :=
  map_zero (cliffordFischerBilin n f)

/-- The form distributes over a finite sum in the left argument. -/
theorem cliffordFischerInner_sum_left
    {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → CliffordPolynomial n) (g : CliffordPolynomial n) :
    cliffordFischerInner (∑ i ∈ s, f i) g = ∑ i ∈ s, cliffordFischerInner (f i) g := by
  show cliffordFischerBilin n (∑ i ∈ s, f i) g = ∑ i ∈ s, cliffordFischerBilin n (f i) g
  rw [map_sum, LinearMap.sum_apply]

/-- The form distributes over a finite sum in the right argument. -/
theorem cliffordFischerInner_sum_right
    {n : ℕ} {ι : Type*} (s : Finset ι) (f : CliffordPolynomial n) (g : ι → CliffordPolynomial n) :
    cliffordFischerInner f (∑ i ∈ s, g i) = ∑ i ∈ s, cliffordFischerInner f (g i) :=
  map_sum (cliffordFischerBilin n f) g s

/-! ### The Clifford-module laws -/

/-- **Right multiplication on the left argument comes out conjugated**: `⟨f a, g⟩ = ā ⟨f, g⟩`.
Together with `cliffordFischerInner_polynomialRightMul_right` this is the sesquilinearity of a
Clifford-valued form on a right `Cl_{0,n}`-module. -/
theorem cliffordFischerInner_polynomialRightMul_left
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (f g : CliffordPolynomial n) :
    cliffordFischerInner (polynomialRightMul a f) g = cliffordConj a * cliffordFischerInner f g := by
  induction f using TensorProduct.inductionOn with
  | tmul b p =>
      induction g using TensorProduct.inductionOn with
      | tmul c q =>
          rw [polynomialRightMul_tmul, cliffordFischerInner_tmul, cliffordFischerInner_tmul,
            cliffordConj_mul, mul_assoc, mul_smul_comm]
      | add g₁ g₂ h₁ h₂ =>
          rw [cliffordFischerInner_add_right, cliffordFischerInner_add_right, h₁, h₂, mul_add]
  | add f₁ f₂ h₁ h₂ =>
      rw [map_add, cliffordFischerInner_add_left, cliffordFischerInner_add_left, h₁, h₂, mul_add]

/-- **Right multiplication on the right argument comes out on the right**: `⟨f, g a⟩ = ⟨f, g⟩ a`. -/
theorem cliffordFischerInner_polynomialRightMul_right
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (f g : CliffordPolynomial n) :
    cliffordFischerInner f (polynomialRightMul a g) = cliffordFischerInner f g * a := by
  induction f using TensorProduct.inductionOn with
  | tmul b p =>
      induction g using TensorProduct.inductionOn with
      | tmul c q =>
          rw [polynomialRightMul_tmul, cliffordFischerInner_tmul, cliffordFischerInner_tmul,
            ← mul_assoc, smul_mul_assoc]
      | add g₁ g₂ h₁ h₂ =>
          rw [map_add, cliffordFischerInner_add_right, cliffordFischerInner_add_right, h₁, h₂,
            add_mul]
  | add f₁ f₂ h₁ h₂ =>
      rw [cliffordFischerInner_add_left, cliffordFischerInner_add_left, h₁, h₂, add_mul]

/-- **The left action moves across the form conjugated**: `⟨c • f, g⟩ = ⟨f, c̄ • g⟩`. -/
theorem cliffordFischerInner_smul_left
    {n : ℕ} (c : EuclideanCliffordAlgebra n) (f g : CliffordPolynomial n) :
    cliffordFischerInner (c • f) g = cliffordFischerInner f (cliffordConj c • g) := by
  induction f using TensorProduct.inductionOn with
  | tmul b p =>
      induction g using TensorProduct.inductionOn with
      | tmul d q =>
          rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul']
          show cliffordFischerInner (CliffordPolynomial.tmul (c • b) p)
              (CliffordPolynomial.tmul d q) =
            cliffordFischerInner (CliffordPolynomial.tmul b p)
              (CliffordPolynomial.tmul (cliffordConj c • d) q)
          rw [cliffordFischerInner_tmul, cliffordFischerInner_tmul, smul_eq_mul, smul_eq_mul,
            cliffordConj_mul, mul_assoc]
      | add g₁ g₂ h₁ h₂ =>
          rw [smul_add, cliffordFischerInner_add_right, cliffordFischerInner_add_right, h₁, h₂]
  | add f₁ f₂ h₁ h₂ =>
      rw [smul_add, cliffordFischerInner_add_left, cliffordFischerInner_add_left, h₁, h₂]

/-! ### Conjugate symmetry, and the scalar form -/

/-- **Conjugate symmetry**: `conj ⟨f, g⟩ = ⟨g, f⟩`.  On pure tensors this is symmetry of the
scalar form and involutivity of the conjugation. -/
theorem cliffordFischerInner_conj {n : ℕ} (f g : CliffordPolynomial n) :
    cliffordConj (cliffordFischerInner f g) = cliffordFischerInner g f := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      induction g using TensorProduct.inductionOn with
      | tmul b q =>
          rw [cliffordFischerInner_tmul, cliffordFischerInner_tmul, map_smul, cliffordConj_mul,
            cliffordConj_cliffordConj, fischerInner_comm]
      | add g₁ g₂ h₁ h₂ =>
          rw [cliffordFischerInner_add_right, cliffordFischerInner_add_left, map_add, h₁, h₂]
  | add f₁ f₂ h₁ h₂ =>
      rw [cliffordFischerInner_add_left, cliffordFischerInner_add_right, map_add, h₁, h₂]

/-- **On scalar polynomials the Clifford form is the scalar Fischer form**, placed in the scalar
line of `Cl_{0,n}`: `⟨1 ⊗ p, 1 ⊗ q⟩ = ⟨p, q⟩ • 1`. -/
theorem cliffordFischerInner_ofMvPolynomial
    {n : ℕ} (p q : MvPolynomial (Fin n) ℝ) :
    cliffordFischerInner (CliffordPolynomial.ofMvPolynomial p)
        (CliffordPolynomial.ofMvPolynomial q) =
      fischerInner p q • (1 : EuclideanCliffordAlgebra n) := by
  rw [CliffordPolynomial.ofMvPolynomial, CliffordPolynomial.ofMvPolynomial,
    cliffordFischerInner_tmul, cliffordConj_one, one_mul]

/-- On constants the form is `ā b`: the Fischer weight of the empty multi-index is `1`. -/
theorem cliffordFischerInner_ofClifford
    {n : ℕ} (a b : EuclideanCliffordAlgebra n) :
    cliffordFischerInner (CliffordPolynomial.ofClifford a) (CliffordPolynomial.ofClifford b) =
      cliffordConj a * b := by
  rw [CliffordPolynomial.ofClifford, CliffordPolynomial.ofClifford, cliffordFischerInner_tmul]
  have h1 : fischerInner (1 : MvPolynomial (Fin n) ℝ) 1 = 1 := by
    classical
    rw [fischerInner_eq_sum (s := {0}) (le_of_eq MvPolynomial.support_one),
      Finset.sum_singleton, MvPolynomial.coeff_one]
    simp [fischerWeight]
  rw [h1, one_smul]

/-! ### Adjointness -/

/-- **`xᵢ` is adjoint to `∂ᵢ`** for the Clifford form as for the scalar one: both act on the
polynomial factor only. -/
theorem cliffordFischerInner_polynomialCoordinateMultiplication
    {n : ℕ} (i : Fin n) (f g : CliffordPolynomial n) :
    cliffordFischerInner (polynomialCoordinateMultiplication i f) g =
      cliffordFischerInner f (polynomialPartialDerivative i g) := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      induction g using TensorProduct.inductionOn with
      | tmul b q =>
          rw [polynomialCoordinateMultiplication_tmul, polynomialPartialDerivative_tmul,
            cliffordFischerInner_tmul, cliffordFischerInner_tmul, fischerInner_X_mul]
      | add g₁ g₂ h₁ h₂ =>
          rw [map_add, cliffordFischerInner_add_right, cliffordFischerInner_add_right, h₁, h₂]
  | add f₁ f₂ h₁ h₂ =>
      rw [map_add, cliffordFischerInner_add_left, cliffordFischerInner_add_left, h₁, h₂]

/-- Negation in the right argument, a special case of real linearity. -/
theorem cliffordFischerInner_neg_right {n : ℕ} (f g : CliffordPolynomial n) :
    cliffordFischerInner f (-g) = -cliffordFischerInner f g :=
  map_neg (cliffordFischerBilin n f) g

/-- Negation in the left argument, a special case of real linearity. -/
theorem cliffordFischerInner_neg_left {n : ℕ} (f g : CliffordPolynomial n) :
    cliffordFischerInner (-f) g = -cliffordFischerInner f g := by
  show cliffordFischerBilin n (-f) g = -cliffordFischerBilin n f g
  rw [map_neg, LinearMap.neg_apply]

/-- **Each generator is skew-adjoint**: `⟨eᵢ • f, g⟩ = -⟨f, eᵢ • g⟩`, since `ēᵢ = -eᵢ`. -/
theorem cliffordFischerInner_generator_smul
    {n : ℕ} (i : Fin n) (f g : CliffordPolynomial n) :
    cliffordFischerInner (euclideanCliffordGenerator i • f) g =
      -cliffordFischerInner f (euclideanCliffordGenerator i • g) := by
  have hneg : (-euclideanCliffordGenerator i) • g = -(euclideanCliffordGenerator i • g) := by
    induction g using TensorProduct.inductionOn with
    | tmul b q =>
        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', ← TensorProduct.neg_tmul]
        show CliffordPolynomial.tmul (-euclideanCliffordGenerator i * b) q =
          CliffordPolynomial.tmul (-(euclideanCliffordGenerator i * b)) q
        rw [neg_mul]
    | add g₁ g₂ h₁ h₂ => rw [smul_add, smul_add, h₁, h₂, neg_add]
  rw [cliffordFischerInner_smul_left, cliffordConj_generator, hneg,
    cliffordFischerInner_neg_right]

/-- **The position operator is adjoint to minus the Dirac operator**: `⟨x f, g⟩ = -⟨f, D g⟩`.
Summing the adjointness of `xᵢ` and `∂ᵢ` and the skew-adjointness of `eᵢ` over the `n`
coordinates; the sign is forced by `ēᵢ = -eᵢ`. -/
theorem cliffordFischerInner_polynomialPosition
    {n : ℕ} (f g : CliffordPolynomial n) :
    cliffordFischerInner (polynomialPosition f) g =
      -cliffordFischerInner f (polynomialDirac g) := by
  rw [polynomialPosition_eq_sum, cliffordFischerInner_sum_left, polynomialDirac_eq_sum,
    cliffordFischerInner_sum_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cliffordFischerInner_generator_smul, cliffordFischerInner_polynomialCoordinateMultiplication,
    map_smul]
  rfl

/-! ### Orthogonality of the monogenic Fischer decomposition -/

/-- **A monogenic polynomial is orthogonal to every `x`-multiple.**  This is the orthogonality
the monogenic Fischer decomposition `P_d = M_d ⊕ x·P_{d-1}` is named for. -/
theorem cliffordFischerInner_polynomialPosition_eq_zero_of_monogenic
    {n : ℕ} {g : CliffordPolynomial n} (hg : PolynomialMonogenic g) (f : CliffordPolynomial n) :
    cliffordFischerInner (polynomialPosition f) g = 0 := by
  rw [cliffordFischerInner_polynomialPosition, show polynomialDirac g = 0 from hg,
    cliffordFischerInner_zero_right, neg_zero]

/-- The same orthogonality with the arguments exchanged. -/
theorem cliffordFischerInner_monogenic_polynomialPosition_eq_zero
    {n : ℕ} {g : CliffordPolynomial n} (hg : PolynomialMonogenic g) (f : CliffordPolynomial n) :
    cliffordFischerInner g (polynomialPosition f) = 0 := by
  rw [← cliffordFischerInner_conj, cliffordFischerInner_polynomialPosition_eq_zero_of_monogenic hg,
    map_zero]

/-- A monogenic polynomial is orthogonal to every positive position power. -/
theorem cliffordFischerInner_polynomialPositionPower_eq_zero_of_monogenic
    {n : ℕ} {g : CliffordPolynomial n} (hg : PolynomialMonogenic g) {s : ℕ} (hs : 0 < s)
    (f : CliffordPolynomial n) :
    cliffordFischerInner (polynomialPositionPower s f) g = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
  rw [polynomialPositionPower_succ]
  exact cliffordFischerInner_polynomialPosition_eq_zero_of_monogenic hg _

/-- **The monogenic summand is orthogonal to every other piece of the monogenic Fischer
decomposition**: each position-monogenic piece `x^s M_{d-s}` with `s ≥ 1` is orthogonal to every
monogenic polynomial.  This is orthogonality of `M_d` against the rest of the direct sum of
`Polynomial/FischerDirectSum.lean`; pairwise orthogonality of two pieces with distinct positive
indices is *not* proved here. -/
theorem cliffordFischerInner_positionMonogenicPiece_eq_zero
    {n d : ℕ} {s : Fin (d + 1)} (hs : 0 < (s : ℕ))
    {f : CliffordPolynomial n} (hf : f ∈ positionMonogenicPiece n d s)
    {g : CliffordPolynomial n} (hg : PolynomialMonogenic g) :
    cliffordFischerInner f g = 0 := by
  obtain ⟨M, -, rfl⟩ := mem_positionMonogenicPiece.mp hf
  exact cliffordFischerInner_polynomialPositionPower_eq_zero_of_monogenic hg hs M

/-! ### Multiplication by `|x|²` is adjoint to the Laplacian -/

/-- **Multiplication by `|x|²` is adjoint to the Laplacian** for the Clifford form too: since
`|x|² = -x²` and `D² = -Δ`, this is the position/Dirac adjointness applied twice, the two signs
cancelling. -/
theorem cliffordFischerInner_polynomialRadiusSq
    {n : ℕ} (f g : CliffordPolynomial n) :
    cliffordFischerInner (polynomialRadiusSq f) g =
      cliffordFischerInner f (polynomialLaplacian g) := by
  rw [polynomialRadiusSq_apply, cliffordFischerInner_neg_left,
    cliffordFischerInner_polynomialPosition, cliffordFischerInner_polynomialPosition,
    polynomialDirac_sq, cliffordFischerInner_neg_right, neg_neg, neg_neg]

/-- A harmonic Clifford polynomial is orthogonal to every `|x|²`-multiple. -/
theorem cliffordFischerInner_polynomialRadiusSq_eq_zero_of_harmonic
    {n : ℕ} {g : CliffordPolynomial n} (hg : PolynomialHarmonic g) (f : CliffordPolynomial n) :
    cliffordFischerInner (polynomialRadiusSq f) g = 0 := by
  rw [cliffordFischerInner_polynomialRadiusSq, show polynomialLaplacian g = 0 from hg,
    cliffordFischerInner_zero_right]

/-- A harmonic Clifford polynomial is orthogonal to every positive radial power: the
orthogonality of the harmonic summand in the Clifford-valued harmonic Fischer decomposition. -/
theorem cliffordFischerInner_polynomialRadiusPower_eq_zero_of_harmonic
    {n : ℕ} {g : CliffordPolynomial n} (hg : PolynomialHarmonic g) {j : ℕ} (hj : 0 < j)
    (f : CliffordPolynomial n) :
    cliffordFischerInner (polynomialRadiusPower j f) g = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
  rw [polynomialRadiusPower_succ]
  exact cliffordFischerInner_polynomialRadiusSq_eq_zero_of_harmonic hg _

/-! ### Pairwise orthogonality of the position-monogenic pieces -/

/-- For `N` homogeneous monogenic, `D (x^{m+1} N)` is a real multiple of `x^m N`: the Clifford
counterpart of the radial Laplacian identity, obtained by iterating the anticommutation
`D x + x D = -(2k+n)` on homogeneous pieces.  Only the existence of the constant is recorded. -/
theorem exists_polynomialDirac_polynomialPositionPower_succ
    {n k : ℕ} {N : CliffordPolynomial n} (hN : N ∈ homogeneousCliffordSubmodule n k)
    (hmono : PolynomialMonogenic N) (m : ℕ) :
    ∃ c : ℝ, polynomialDirac (polynomialPositionPower (m + 1) N) =
      c • polynomialPositionPower m N := by
  induction m with
  | zero =>
      refine ⟨-((2 * k + n : ℕ) : ℝ), ?_⟩
      rw [polynomialPositionPower_succ, polynomialPositionPower_zero,
        polynomialDirac_polynomialPosition_of_homogeneous_monogenic hN hmono,
        ← Nat.cast_smul_eq_nsmul ℝ]
      exact (neg_smul _ _).symm
  | succ m ih =>
      obtain ⟨c, hc⟩ := ih
      refine ⟨-((2 * (k + (m + 1)) + n : ℕ) : ℝ) - c, ?_⟩
      have hhom : polynomialPositionPower (m + 1) N ∈
          homogeneousCliffordSubmodule n (k + (m + 1)) :=
        polynomialPositionPower_mem_homogeneous (m + 1) hN
      have h := polynomialDirac_polynomialPosition_anticomm_homogeneous hhom
      have hsm : polynomialPosition (c • polynomialPositionPower m N) =
          c • polynomialPosition (polynomialPositionPower m N) :=
        map_smul (polynomialPositionLinearMap (n := n)) c _
      rw [polynomialPositionPower_succ (m + 1), eq_sub_of_add_eq h, hc, hsm,
        ← polynomialPositionPower_succ, ← Nat.cast_smul_eq_nsmul ℝ]
      module

/-- Position powers of homogeneous monogenic polynomials with distinct exponents are
orthogonal, the case `s < t`: by adjointness `⟨x^{s+1} M, x^t N⟩ = -⟨x^s M, D (x^t N)⟩`, and
`D (x^t N)` is a multiple of `x^{t-1} N`. -/
theorem cliffordFischerInner_polynomialPositionPower_eq_zero_of_lt
    {n l : ℕ} {M N : CliffordPolynomial n} (hMm : PolynomialMonogenic M)
    (hN : N ∈ homogeneousCliffordSubmodule n l) (hNm : PolynomialMonogenic N) (s : ℕ) :
    ∀ t, s < t →
      cliffordFischerInner (polynomialPositionPower s M) (polynomialPositionPower t N) = 0 := by
  induction s with
  | zero =>
      intro t ht
      obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
      rw [polynomialPositionPower_zero, polynomialPositionPower_succ]
      exact cliffordFischerInner_monogenic_polynomialPosition_eq_zero hMm _
  | succ s ih =>
      intro t ht
      obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
      obtain ⟨c, hc⟩ := exists_polynomialDirac_polynomialPositionPower_succ hN hNm m
      rw [polynomialPositionPower_succ, cliffordFischerInner_polynomialPosition, hc,
        cliffordFischerInner_real_smul_right, ih m (by omega), smul_zero, neg_zero]

/-- **The position-monogenic pieces are pairwise orthogonal** for the Clifford-valued Fischer
form.  Together with `positionMonogenicPiece_iSupIndep` and `iSup_positionMonogenicPiece`, the
monogenic Fischer decomposition `P_d = ⨁_s xˢ M_{d-s}` is an orthogonal direct sum. -/
theorem cliffordFischerInner_positionMonogenicPiece_eq_zero_of_ne
    {n d : ℕ} {s t : Fin (d + 1)} (hst : s ≠ t)
    {f : CliffordPolynomial n} (hf : f ∈ positionMonogenicPiece n d s)
    {g : CliffordPolynomial n} (hg : g ∈ positionMonogenicPiece n d t) :
    cliffordFischerInner f g = 0 := by
  obtain ⟨M, hM, rfl⟩ := mem_positionMonogenicPiece.mp hf
  obtain ⟨N, hN, rfl⟩ := mem_positionMonogenicPiece.mp hg
  obtain ⟨hMh, hMm⟩ := (mem_homogeneousMonogenicSubmodule M).mp hM
  obtain ⟨hNh, hNm⟩ := (mem_homogeneousMonogenicSubmodule N).mp hN
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hst) with h | h
  · exact cliffordFischerInner_polynomialPositionPower_eq_zero_of_lt hMm hNh hNm s t h
  · rw [← cliffordFischerInner_conj,
      cliffordFischerInner_polynomialPositionPower_eq_zero_of_lt hNm hMh hMm t s h, map_zero]

/-! ## `f̄(∂ₓ)g` [BCRS89, (∗)] -/

/-- `(p₁ + p₂)(∂) = p₁(∂) + p₂(∂)`. -/
theorem fischerOperator_add_apply {n : ℕ} (p₁ p₂ q : MvPolynomial (Fin n) ℝ) :
    fischerOperator n (p₁ + p₂) q = fischerOperator n p₁ q + fischerOperator n p₂ q := by
  simp [fischerOperator, map_add]

/-- `(c p)(∂) = c p(∂)`. -/
theorem fischerOperator_smul_apply {n : ℕ} (c : ℝ) (p q : MvPolynomial (Fin n) ℝ) :
    fischerOperator n (c • p) q = c • fischerOperator n p q := by
  simp [fischerOperator, map_smul]

/-- The right factor `b ⊗ q ↦ (ā b) ⊗ p(∂)q` of `f̄(∂)g`. -/
def cliffordFischerOperatorRight {n : ℕ} (a : EuclideanCliffordAlgebra n)
    (p : MvPolynomial (Fin n) ℝ) : CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  TensorProduct.lift
    (LinearMap.mk₂ ℝ (fun b q => (cliffordConj a * b) ⊗ₜ[ℝ] fischerOperator n p q)
      (fun b₁ b₂ q => by rw [mul_add, TensorProduct.add_tmul])
      (fun c b q => by rw [mul_smul_comm, TensorProduct.smul_tmul'])
      (fun b q₁ q₂ => by rw [map_add, TensorProduct.tmul_add])
      (fun c b q => by rw [map_smul, TensorProduct.tmul_smul]))

/-- **`f̄(∂ₓ)g`** for Clifford polynomials [BCRS89, (∗)]: on pure tensors
`(a ⊗ p)‾(∂)(b ⊗ q) = (ā b) ⊗ p(∂)q`. -/
def cliffordFischerOperator (n : ℕ) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  TensorProduct.lift
    (LinearMap.mk₂ ℝ (cliffordFischerOperatorRight (n := n))
      (fun a₁ a₂ p => TensorProduct.ext' fun b q => by
        simp [cliffordFischerOperatorRight, map_add, add_mul, TensorProduct.add_tmul])
      (fun c a p => TensorProduct.ext' fun b q => by
        simp [cliffordFischerOperatorRight, map_smul, TensorProduct.smul_tmul'])
      (fun a p₁ p₂ => TensorProduct.ext' fun b q => by
        simp [cliffordFischerOperatorRight, fischerOperator_add_apply, TensorProduct.tmul_add])
      (fun c a p => TensorProduct.ext' fun b q => by
        simp [cliffordFischerOperatorRight, fischerOperator_smul_apply, TensorProduct.tmul_smul]))

/-- The constant term of a Clifford polynomial. -/
def cliffordConstantTerm (n : ℕ) : CliffordPolynomial n →ₗ[ℝ] EuclideanCliffordAlgebra n :=
  (TensorProduct.rid ℝ (EuclideanCliffordAlgebra n)).toLinearMap ∘ₗ
    LinearMap.lTensor _ (MvPolynomial.lcoeff ℝ (0 : Fin n →₀ ℕ))

/-- **[BCRS89, (∗), p. 299]**: `⟨f, g⟩ = [f̄(∂ₓ)g]₀`, the Clifford-valued Fischer form is the
constant term of `f̄(∂ₓ)g`. -/
theorem cliffordConstantTerm_cliffordFischerOperator {n : ℕ} (f g : CliffordPolynomial n) :
    cliffordConstantTerm n (cliffordFischerOperator n f g) = cliffordFischerInner f g := by
  have h : (cliffordFischerOperator n).compr₂ (cliffordConstantTerm n) = cliffordFischerBilin n := by
    refine TensorProduct.ext' fun a p => TensorProduct.ext' fun b q => ?_
    show cliffordConstantTerm n ((cliffordConj a * b) ⊗ₜ[ℝ] fischerOperator n p q) =
      fischerInner p q • (cliffordConj a * b)
    rw [← coeff_zero_fischerOperator]
    simp [cliffordConstantTerm]
  exact LinearMap.congr_fun₂ h f g

end CliffordAnalysis
