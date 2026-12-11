/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Euclidean.Frame
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# The canonical real basis of the Euclidean Clifford algebra

This file fixes the canonical finite real basis of `Cl_{0,n}`, indexed by finite
subsets of the standard coordinate basis, by transporting the standard
exterior-algebra basis through `CliffordAlgebra.equivExterior`.

The basis is used by two otherwise independent layers: the explicit polynomial
monomial bases in `CliffordAnalysis.Polynomial.MonomialBasis`, and the
basis-coordinate smoothness model in `CliffordAnalysis.Smooth.Basic`.  Keeping
it here lets the smooth layer avoid depending on the Cauchy–Kovalevskaya
development.

## The basis vectors are the Clifford monomials

`CliffordAlgebra.equivExterior` is only a *linear* equivalence, so nothing about the
transport makes the basis vector indexed by `S` a product.  It is one nevertheless:
`euclideanCliffordBasis_eq_monomial` proves that the basis vector indexed by
`S = {i₁ < ⋯ < i_k}` is the ordered Clifford monomial `e_{i₁} ⋯ e_{i_k}`.

The mechanism is Clifford-general.  The inverse of `equivExterior Q` is
`CliffordAlgebra.changeForm` along `B = QuadraticMap.associated Q`, which sends
`ι m * x` to `ι m * x' - (B m)⌋x'`.  On a product of pairwise `B`-orthogonal vectors
every contraction term vanishes (`contractLeft_list_prod_ι_eq_zero`), so the product
passes through unchanged (`changeForm_list_prod_ι`); the standard basis vectors are
pairwise orthogonal for the Euclidean form, and mathlib's exterior basis lists the
indices of `S` in increasing order.  The two general lemmas mention no Euclidean
structure and are candidates for mathlib.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

/-- The standard Euclidean vector-space basis used to coordinatize the
Clifford algebra. -/
def euclideanVectorBasis (n : ℕ) :
    Module.Basis (Fin n) ℝ (Fin n → ℝ) :=
  Pi.basisFun ℝ (Fin n)

@[simp]
theorem euclideanVectorBasis_apply
    {n : ℕ} (i : Fin n) :
    euclideanVectorBasis n i = standardBasisVector i := by
  classical
  simp [euclideanVectorBasis, standardBasisVector]

/-- A canonical real basis of the Euclidean Clifford algebra, indexed by finite
subsets of the standard coordinate basis.  It is obtained by transporting the
standard exterior-algebra basis through the Clifford/exterior linear equivalence.

The transport is only linear, but the result is the monomial basis:
`euclideanCliffordBasis_eq_monomial` shows the vector indexed by `s` is the ordered
product `e_{i₁} ⋯ e_{i_k}` over `s` in increasing order.  So every basis written
`e_S ⊗ x^α` downstream — `Polynomial/MonomialBasis.lean`,
`Polynomial/DegreeOneBasis.lean`, `Polynomial/HomogeneousBasis.lean`, `CK/Basis.lean`,
`CK/FueterBasis.lean` — is explicit in the classical sense, and `cliffordScalarCoord`
(`ClassicalAnalysis/PolynomialFischer/Fischer.lean`) is the coefficient of `e_∅ = 1`. -/
def euclideanCliffordBasis (n : ℕ) :
    Module.Basis (Finset (Fin n)) ℝ (EuclideanCliffordAlgebra n) :=
  ((euclideanVectorBasis n).ExteriorAlgebra).map
    (CliffordAlgebra.equivExterior (euclideanQuadraticForm n)).symm

/-- The empty Clifford-basis coordinate is the scalar unit.  Also a special case of
`euclideanCliffordBasis_eq_monomial`; kept because it is the form `simp` uses. -/
@[simp]
theorem euclideanCliffordBasis_empty (n : ℕ) :
    euclideanCliffordBasis n ∅ = 1 := by
  classical
  simp [euclideanCliffordBasis, ExteriorAlgebra.basis_apply]

/-- `1 ≠ 0` in `Cl_{0,n}`: `1` is the basis vector `e_∅`. -/
theorem euclideanClifford_one_ne_zero {n : ℕ} : (1 : EuclideanCliffordAlgebra n) ≠ 0 := by
  rw [← euclideanCliffordBasis_empty]
  exact (euclideanCliffordBasis n).ne_zero ∅

/-! ### Identification with the Clifford monomials -/

section ChangeForm

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  {Q Q' : QuadraticForm R M} {B : LinearMap.BilinForm R M}

open CliffordAlgebra in
/-- A left contraction kills any product of vectors on which it vanishes: each step of
`contractLeft_ι_mul` contributes `d v • x - ι v * (d⌋x)`, and both terms are zero. -/
theorem contractLeft_list_prod_ι_eq_zero (d : Module.Dual R M) (l : List M)
    (hl : ∀ v ∈ l, d v = 0) :
    contractLeft (Q := Q) d (l.map (ι Q)).prod = 0 := by
  induction l with
  | nil => simp
  | cons v t ih =>
      rw [List.map_cons, List.prod_cons, contractLeft_ι_mul, hl v List.mem_cons_self, zero_smul,
        ih fun w hw => hl w (List.mem_cons_of_mem _ hw), mul_zero, sub_zero]

open CliffordAlgebra in
/-- **`changeForm` fixes a product of pairwise orthogonal vectors.**  Although
`changeForm` is only linear, it sends `ι m * x` to `ι m * x' - (B m)⌋x'`, and on a
product of pairwise `B`-orthogonal vectors every contraction term vanishes. -/
theorem changeForm_list_prod_ι (h : B.toQuadraticMap = Q' - Q) (l : List M)
    (hl : l.Pairwise fun u v => B u v = 0) :
    changeForm h (l.map (ι Q)).prod = (l.map (ι Q')).prod := by
  induction l with
  | nil => simp
  | cons v t ih =>
      rw [List.pairwise_cons] at hl
      rw [List.map_cons, List.prod_cons, changeForm_ι_mul, ih hl.2,
        contractLeft_list_prod_ι_eq_zero _ _ hl.1, sub_zero, List.map_cons, List.prod_cons]

end ChangeForm

/-- The Clifford monomial `e_S = e_{i₁} ⋯ e_{i_k}`, the ordered product of the generators
indexed by `S = {i₁ < ⋯ < i_k}`; `e_∅ = 1`. -/
def euclideanCliffordMonomial (n : ℕ) (s : Finset (Fin n)) : EuclideanCliffordAlgebra n :=
  (s.sort.map fun i => CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)).prod

/-- mathlib's exterior-algebra basis vector indexed by `s` is the wedge product of the
standard vectors over `s`, in increasing order. -/
theorem euclideanVectorBasis_exteriorAlgebra_apply {n : ℕ} (s : Finset (Fin n)) :
    (euclideanVectorBasis n).ExteriorAlgebra s =
      (s.sort.map fun i => ExteriorAlgebra.ι ℝ (standardBasisVector i)).prod := by
  rw [ExteriorAlgebra.basis_apply]
  simp only [ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply, List.ofFn_eq_map,
    Function.comp_apply, euclideanVectorBasis_apply]
  rw [← s.listMap_orderEmbOfFin_finRange rfl, List.map_map]
  rfl

open CliffordAlgebra in
/-- **The canonical basis is the Clifford-monomial basis.**  The basis vector indexed by
`S = {i₁ < ⋯ < i_k}` is `e_{i₁} ⋯ e_{i_k}`, although it was defined by transport along a
merely linear equivalence. -/
theorem euclideanCliffordBasis_eq_monomial (n : ℕ) (s : Finset (Fin n)) :
    euclideanCliffordBasis n s = euclideanCliffordMonomial n s := by
  have hl : (s.sort.map fun i => ExteriorAlgebra.ι ℝ (standardBasisVector i)) =
      (s.sort.map standardBasisVector).map (ι (0 : QuadraticForm ℝ (Fin n → ℝ))) := by
    rw [List.map_map]; rfl
  rw [euclideanCliffordBasis, Module.Basis.map_apply, euclideanVectorBasis_exteriorAlgebra_apply,
    hl, equivExterior, changeFormEquiv_symm, changeFormEquiv_apply, changeForm_list_prod_ι,
    euclideanCliffordMonomial, List.map_map]
  · rfl
  · refine List.pairwise_map.2 ((Finset.sort_nodup s _).imp fun {i j} hij => ?_)
    have hp := euclideanQuadraticForm_polar_standardBasisVector hij
    simp only [QuadraticMap.polar] at hp
    simp only [LinearMap.neg_apply, QuadraticMap.associated_apply, neg_apply, neg_eq_zero]
    rw [show -(euclideanQuadraticForm n) (standardBasisVector i + standardBasisVector j) -
        -(euclideanQuadraticForm n) (standardBasisVector i) -
        -(euclideanQuadraticForm n) (standardBasisVector j) = 0 by linarith, smul_zero]

/-- The basis vector indexed by a singleton is the generator: `e_{{i}} = eᵢ`. -/
@[simp]
theorem euclideanCliffordBasis_singleton {n : ℕ} (i : Fin n) :
    euclideanCliffordBasis n {i} =
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) := by
  simp [euclideanCliffordBasis_eq_monomial, euclideanCliffordMonomial]

/-- The Euclidean Clifford algebra is finite-dimensional over `ℝ`, by its canonical basis. -/
instance euclideanCliffordAlgebraModuleFinite (n : ℕ) :
    Module.Finite ℝ (EuclideanCliffordAlgebra n) :=
  Module.Finite.of_basis (euclideanCliffordBasis n)

/-- **Chevalley's theorem** [DSS92, I.3.1, p. 84]: over a field in which `2` is invertible, a basis of
`V` indexed by a linearly ordered `ι` gives a basis of the Clifford algebra `C(V, Q)` indexed by the
finite subsets of `ι`, for any quadratic form `Q`, through `C(V, Q) ≅ ΛV` as vector spaces. -/
def cliffordAlgebraBasis {F V ι : Type*} [Field F] [Invertible (2 : F)] [AddCommGroup V] [Module F V]
    [LinearOrder ι] (Q : QuadraticForm F V) (b : Module.Basis ι F V) :
    Module.Basis (Finset ι) F (CliffordAlgebra Q) :=
  b.ExteriorAlgebra.map (CliffordAlgebra.equivExterior Q).symm

/-- **`dim C(V, Q) = 2^{dim V}`** [DSS92, I.3.1, p. 84], over any field of characteristic `≠ 2`. -/
theorem finrank_cliffordAlgebra {F V : Type*} [Field F] [Invertible (2 : F)] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (Q : QuadraticForm F V) :
    Module.finrank F (CliffordAlgebra Q) = 2 ^ Module.finrank F V := by
  rw [Module.finrank_eq_card_basis (cliffordAlgebraBasis Q (Module.finBasis F V)),
    Fintype.card_finset, Fintype.card_fin]

/-- `dim_ℝ Cl_{0,n} = 2 ^ n`: the canonical basis is indexed by the subsets of `Fin n`. -/
theorem finrank_euclideanCliffordAlgebra (n : ℕ) :
    Module.finrank ℝ (EuclideanCliffordAlgebra n) = 2 ^ n := by
  rw [finrank_cliffordAlgebra, Module.finrank_fin_fun]

/-- The Euclidean Clifford generators are nonzero.  If `eᵢ` vanished then
`eᵢ² = -1` would force `1 = 0`. -/
theorem generator_ne_zero {n : ℕ} (i : Fin n) :
    CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) ≠ 0 := by
  intro hzero
  have hsq : CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) *
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) =
      -1 := (standardCliffordFrame n).gen_sq i
  rw [hzero, mul_zero] at hsq
  exact one_ne_zero (neg_eq_zero.mp hsq.symm)

/-- `1 = e_∅` has the coordinates `δ_{A,∅}`. -/
theorem euclideanCliffordBasis_repr_one_eq_single {n : ℕ} :
    (euclideanCliffordBasis n).repr 1 = Finsupp.single ∅ 1 := by
  rw [← euclideanCliffordBasis_empty n, Module.Basis.repr_self]

end CliffordAnalysis
