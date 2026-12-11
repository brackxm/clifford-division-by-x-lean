/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.FischerHarmonicUnique

/-!
# The scalar Fischer decomposition inside the Clifford one

The scalar harmonic Fischer decomposition of `ClassicalAnalysis.PolynomialFischer.Fischer` is the
scalar part of the Clifford-valued one of `CliffordAnalysis.Polynomial.FischerHarmonic`.  Two maps
connect them: the embedding `p ↦ 1 ⊗ p` (`CliffordPolynomial.ofMvPolynomial`) and the retraction

`polynomialScalarPart : CliffordPolynomial n →ₗ[ℝ] MvPolynomial (Fin n) ℝ`,

the `∅`-coordinate in the canonical Clifford basis of `CliffordAnalysis.Euclidean.Basis`, a left
inverse of the embedding.  Both intertwine the Laplacian, multiplication by `|x|²` and the
homogeneous gradings.  Since the Clifford components and the scalar ones are built by the same
radial–Laplacian formula with the same coefficients, the Clifford components of `1 ⊗ p` are
`1 ⊗ Hⱼ p` for every polynomial `p` (`homogeneousHarmonicFischerComponent_ofMvPolynomial`), and
the scalar components are the scalar parts of the Clifford ones
(`polynomialScalarPart_homogeneousHarmonicFischerComponent_ofMvPolynomial`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open ClassicalAnalysis

/-! ### The scalar retraction of the Clifford tensor model -/

/-- The scalar (grade-zero) coordinate of a Clifford number in the canonical
Clifford basis.  That basis is the Clifford-monomial basis, so this is the classical scalar
part `⟨·⟩₀`: see `cliffordScalarCoord_euclideanCliffordMonomial`. -/
def cliffordScalarCoord (n : ℕ) : EuclideanCliffordAlgebra n →ₗ[ℝ] ℝ :=
  (euclideanCliffordBasis n).coord ∅

/-- **`cliffordScalarCoord` is the classical scalar part `⟨·⟩₀`.**  It is `1` on `e_∅ = 1`
and `0` on every other Clifford monomial `e_S`, which is the classical definition of the scalar
part; since the monomials form a basis (`euclideanCliffordBasis_eq_monomial`), these values
determine the functional, so it is not one arbitrary unital functional among many. -/
theorem cliffordScalarCoord_euclideanCliffordMonomial (n : ℕ) (s : Finset (Fin n)) :
    cliffordScalarCoord n (euclideanCliffordMonomial n s) = if s = ∅ then 1 else 0 := by
  classical
  rw [← euclideanCliffordBasis_eq_monomial, cliffordScalarCoord, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_apply]

@[simp]
theorem cliffordScalarCoord_one (n : ℕ) :
    cliffordScalarCoord n 1 = 1 := by
  classical
  have h : (1 : EuclideanCliffordAlgebra n) = euclideanCliffordBasis n ∅ :=
    (euclideanCliffordBasis_empty n).symm
  rw [cliffordScalarCoord, h, Module.Basis.coord_apply,
    Module.Basis.repr_self]
  simp

/-- Extract the scalar part of a Clifford-valued polynomial: apply the
grade-zero Clifford coordinate to the coefficient tensor factor. -/
def polynomialScalarPart (n : ℕ) :
    CliffordPolynomial n →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
  TensorProduct.lift
    ((cliffordScalarCoord n).smulRight
      (LinearMap.id : MvPolynomial (Fin n) ℝ →ₗ[ℝ] MvPolynomial (Fin n) ℝ))

/-- Value of the scalar retraction on a pure tensor.  True by `rfl`:
`polynomialScalarPart` is *defined* as the `TensorProduct.lift` of exactly this
assignment.  The earned statement about the retraction is
`polynomialScalarPart_ofMvPolynomial`, which consumes `cliffordScalarCoord_one`. -/
@[simp]
theorem polynomialScalarPart_tmul
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (p : MvPolynomial (Fin n) ℝ) :
    polynomialScalarPart n (CliffordPolynomial.tmul a p) =
      cliffordScalarCoord n a • p :=
  rfl

@[simp]
theorem polynomialScalarPart_ofMvPolynomial
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    polynomialScalarPart n (CliffordPolynomial.ofMvPolynomial p) = p := by
  rw [CliffordPolynomial.ofMvPolynomial, polynomialScalarPart_tmul,
    cliffordScalarCoord_one, one_smul]

/-- The scalar embedding `p ↦ 1 ⊗ p` as an `ℝ`-linear map. -/
def ofMvPolynomialLinearMap (n : ℕ) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] CliffordPolynomial n :=
  TensorProduct.mk ℝ (EuclideanCliffordAlgebra n) (MvPolynomial (Fin n) ℝ) 1

/-- The bundled and unbundled scalar embeddings agree, by `rfl`: both are `p ↦ 1 ⊗ p`.
A coercion lemma. -/
@[simp]
theorem ofMvPolynomialLinearMap_apply
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    ofMvPolynomialLinearMap n p = CliffordPolynomial.ofMvPolynomial p :=
  rfl

theorem ofMvPolynomial_sum
    {n : ℕ} {ι : Type*} (s : Finset ι) (g : ι → MvPolynomial (Fin n) ℝ) :
    CliffordPolynomial.ofMvPolynomial (∑ i ∈ s, g i) =
      ∑ i ∈ s, CliffordPolynomial.ofMvPolynomial (g i) :=
  map_sum (ofMvPolynomialLinearMap n) g s

/-- The scalar embedding `p ↦ 1 ⊗ p` is injective: `polynomialScalarPart` is a
left inverse. -/
theorem ofMvPolynomial_injective (n : ℕ) :
    Function.Injective
      (CliffordPolynomial.ofMvPolynomial (n := n)) := by
  intro p q hpq
  have h := congrArg (polynomialScalarPart n) hpq
  simpa using h

/-! ### The retraction intertwines the Fischer operators -/

/-- Taking scalar parts turns the polynomial Laplacian into the scalar
Laplacian. -/
theorem polynomialScalarPart_polynomialLaplacian
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialScalarPart n (polynomialLaplacian f) =
      scalarLaplacian (polynomialScalarPart n f) := by
  classical
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      rw [polynomialLaplacian_eq_sum]
      have hterm : ∀ i : Fin n,
          polynomialPartialDerivative i
              (polynomialPartialDerivative i (CliffordPolynomial.tmul a p)) =
            CliffordPolynomial.tmul a
              (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) := by
        intro i
        rw [polynomialPartialDerivative_tmul, polynomialPartialDerivative_tmul]
      rw [Finset.sum_congr rfl (fun i _ => hterm i), map_sum]
      simp_rw [polynomialScalarPart_tmul]
      rw [map_smul, scalarLaplacian_apply, Finset.smul_sum]
  | add x y hx hy =>
      rw [polynomialLaplacian_add, map_add, map_add, hx, hy]
      exact (map_add _ _ _).symm

/-- Taking scalar parts turns multiplication by `-X²` into multiplication by the
scalar polynomial `∑ i, xᵢ²`. -/
theorem polynomialScalarPart_polynomialRadiusSq
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialScalarPart n (polynomialRadiusSq f) =
      scalarRadiusSq n * polynomialScalarPart n f := by
  induction f using TensorProduct.inductionOn with
  | tmul a p =>
      rw [polynomialRadiusSq_tmul, polynomialScalarPart_tmul,
        polynomialScalarPart_tmul]
      exact (mul_smul_comm _ _ _).symm
  | add x y hx hy =>
      have hmap : polynomialRadiusSq (x + y) =
          polynomialRadiusSq x + polynomialRadiusSq y := by
        change polynomialRadiusSqLinearMap (x + y) =
          polynomialRadiusSqLinearMap x + polynomialRadiusSqLinearMap y
        rw [map_add]
      rw [hmap, map_add, map_add, hx, hy, mul_add]

theorem polynomialScalarPart_polynomialRadiusPower
    {n : ℕ} (j : ℕ) (f : CliffordPolynomial n) :
    polynomialScalarPart n (polynomialRadiusPower j f) =
      scalarRadiusSq n ^ j * polynomialScalarPart n f := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [polynomialRadiusPower_succ,
        polynomialScalarPart_polynomialRadiusSq, ih, pow_succ,
        mul_comm (scalarRadiusSq n ^ j) (scalarRadiusSq n),
        mul_assoc]

/-- The scalar part of a homogeneous Clifford polynomial is homogeneous of the
same degree. -/
theorem polynomialScalarPart_mem_homogeneousSubmodule
    {n k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialScalarPart n f ∈
      MvPolynomial.homogeneousSubmodule (Fin n) ℝ k := by
  rcases hf with ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul a p =>
      rw [homogeneousCliffordInclusion_tmul, polynomialScalarPart_tmul]
      exact (MvPolynomial.homogeneousSubmodule (Fin n) ℝ k).smul_mem _ p.2
  | add x y hx hy =>
      rw [map_add, map_add]
      exact (MvPolynomial.homogeneousSubmodule (Fin n) ℝ k).add_mem hx hy

/-! ### The embedding intertwines the Fischer operators -/

theorem polynomialLaplacian_ofMvPolynomial
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    polynomialLaplacian (CliffordPolynomial.ofMvPolynomial p) =
      CliffordPolynomial.ofMvPolynomial (scalarLaplacian p) := by
  classical
  rw [polynomialLaplacian_eq_sum, scalarLaplacian_apply]
  have hterm : ∀ i : Fin n,
      polynomialPartialDerivative i
          (polynomialPartialDerivative i
            (CliffordPolynomial.ofMvPolynomial p)) =
        CliffordPolynomial.ofMvPolynomial
          (MvPolynomial.pderiv i (MvPolynomial.pderiv i p)) := by
    intro i
    rw [polynomialPartialDerivative_ofMvPolynomial,
      polynomialPartialDerivative_ofMvPolynomial]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  exact (ofMvPolynomial_sum _ _).symm

/-- `1 ⊗ p` is harmonic exactly when `p` is. -/
theorem polynomialHarmonic_ofMvPolynomial_iff
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    PolynomialHarmonic (CliffordPolynomial.ofMvPolynomial p) ↔
      ScalarHarmonic p := by
  constructor
  · intro h
    have h' : CliffordPolynomial.ofMvPolynomial (scalarLaplacian p) =
        CliffordPolynomial.ofMvPolynomial (0 : MvPolynomial (Fin n) ℝ) := by
      rw [← polynomialLaplacian_ofMvPolynomial, h,
        CliffordPolynomial.ofMvPolynomial_zero]
    exact ofMvPolynomial_injective n h'
  · intro h
    unfold PolynomialHarmonic
    rw [polynomialLaplacian_ofMvPolynomial, h,
      CliffordPolynomial.ofMvPolynomial_zero]

theorem polynomialRadiusSq_ofMvPolynomial
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    polynomialRadiusSq (CliffordPolynomial.ofMvPolynomial p) =
      CliffordPolynomial.ofMvPolynomial (scalarRadiusSq n * p) :=
  polynomialRadiusSq_tmul 1 p

theorem polynomialRadiusPower_ofMvPolynomial
    {n : ℕ} (j : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    polynomialRadiusPower j (CliffordPolynomial.ofMvPolynomial p) =
      CliffordPolynomial.ofMvPolynomial (scalarRadiusSq n ^ j * p) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [polynomialRadiusPower_succ, ih, polynomialRadiusSq_ofMvPolynomial,
        pow_succ, mul_comm (scalarRadiusSq n ^ j) (scalarRadiusSq n),
        mul_assoc]

/-! ### The Fischer components of a scalar input -/

theorem polynomialLaplacianPower_ofMvPolynomial
    {n : ℕ} (j : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    polynomialLaplacianPower j (CliffordPolynomial.ofMvPolynomial p) =
      CliffordPolynomial.ofMvPolynomial (scalarLaplacian^[j] p) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [polynomialLaplacianPower_succ, ih, polynomialLaplacian_ofMvPolynomial,
        Function.iterate_succ_apply']

/-- The embedding `p ↦ 1 ⊗ p` commutes with real scalars. -/
theorem ofMvPolynomial_smul {n : ℕ} (c : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    CliffordPolynomial.ofMvPolynomial (c • p) = c • CliffordPolynomial.ofMvPolynomial p :=
  map_smul (ofMvPolynomialLinearMap n) c p

/-- The Clifford harmonic projection of `1 ⊗ p` is `1 ⊗` the scalar one. -/
theorem homogeneousHarmonicProjection_ofMvPolynomial
    {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    homogeneousHarmonicProjection n d (CliffordPolynomial.ofMvPolynomial p) =
      CliffordPolynomial.ofMvPolynomial (scalarHarmonicFischerProjection n d p) := by
  rw [homogeneousHarmonicProjection, scalarHarmonicFischerProjection, ofMvPolynomial_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [harmonicProjectionTerm, polynomialLaplacianPower_ofMvPolynomial,
    polynomialRadiusPower_ofMvPolynomial, ofMvPolynomial_smul]

/-- The Clifford radial remainder of `1 ⊗ p` is `1 ⊗` the scalar one. -/
theorem homogeneousHarmonicProjectionRemainder_ofMvPolynomial
    {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    homogeneousHarmonicProjectionRemainder n d (CliffordPolynomial.ofMvPolynomial p) =
      CliffordPolynomial.ofMvPolynomial (scalarHarmonicFischerProjectionRemainder n d p) := by
  rw [homogeneousHarmonicProjectionRemainder, homogeneousHarmonicProjectionTail,
    scalarHarmonicFischerProjectionRemainder,
    show ∀ q : MvPolynomial (Fin n) ℝ, CliffordPolynomial.ofMvPolynomial (-q) =
      -CliffordPolynomial.ofMvPolynomial q from fun q => map_neg (ofMvPolynomialLinearMap n) q,
    ofMvPolynomial_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [harmonicProjectionTailTerm, polynomialLaplacianPower_ofMvPolynomial,
    polynomialRadiusPower_ofMvPolynomial, ofMvPolynomial_smul]

/-- **The Clifford Fischer components of a scalar input are scalar**: for every polynomial `p`
and all `n`, `d`, `j`, the `j`th harmonic Fischer component of `1 ⊗ p` is `1 ⊗ Hⱼ p`.  The two
decompositions are built by the same radial–Laplacian formula
(`ClassicalAnalysis.scalarHarmonicFischerComponent`, `homogeneousHarmonicFischerComponent`), and
the embedding commutes with every operator in it. -/
theorem homogeneousHarmonicFischerComponent_ofMvPolynomial
    {n : ℕ} (d j : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    homogeneousHarmonicFischerComponent n d j (CliffordPolynomial.ofMvPolynomial p) =
      CliffordPolynomial.ofMvPolynomial (scalarHarmonicFischerComponent n d j p) := by
  have hchain : ∀ i, homogeneousHarmonicFischerRemainderChain n d i
      (CliffordPolynomial.ofMvPolynomial p) =
        CliffordPolynomial.ofMvPolynomial (scalarHarmonicFischerRemainderChain n d i p) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
        rw [homogeneousHarmonicFischerRemainderChain_succ, ih,
          homogeneousHarmonicProjectionRemainder_ofMvPolynomial,
          scalarHarmonicFischerRemainderChain_succ]
  rw [homogeneousHarmonicFischerComponent, scalarHarmonicFischerComponent, hchain,
    homogeneousHarmonicProjection_ofMvPolynomial]

/-- **The scalar Fischer components are the scalar parts of the Clifford ones**: for every
polynomial `p`, `Hⱼ p = ⟨Hⱼ^{Cl}(1 ⊗ p)⟩₀`.  Until 2026-12-02 this was the definition of
`ClassicalAnalysis.scalarHarmonicFischerComponent`. -/
theorem polynomialScalarPart_homogeneousHarmonicFischerComponent_ofMvPolynomial
    {n : ℕ} (d j : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    polynomialScalarPart n
        (homogeneousHarmonicFischerComponent n d j (CliffordPolynomial.ofMvPolynomial p)) =
      scalarHarmonicFischerComponent n d j p := by
  rw [homogeneousHarmonicFischerComponent_ofMvPolynomial, polynomialScalarPart_ofMvPolynomial]

end CliffordAnalysis
