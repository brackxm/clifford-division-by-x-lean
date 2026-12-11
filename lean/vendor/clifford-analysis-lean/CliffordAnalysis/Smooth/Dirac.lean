/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Smooth.PolynomialRealization

/-!
# The smooth Euclidean Dirac operator

The smooth Dirac operator uses the same canonical negative Euclidean Clifford frame as
the polynomial theory and, crucially, the same **left** Clifford multiplication convention:

`D f = ∑ i, eᵢ • ∂ᵢ f`.

The main theorem of this file states that polynomial realization intertwines the polynomial
and smooth Dirac operators.  Consequently every polynomial monogenic becomes an honest
smooth monogenic function.  `D` commutes with translations (`smoothDirac_comp_add`).
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

/-- The Euclidean Dirac operator on Clifford-valued functions, using left Clifford
multiplication and the basis-coordinate partial derivatives from `Smooth.Derivative`.

**This operator is total, and therefore `smoothDirac f = 0` is not monogenicity.**
It is built from `smoothPartial`, which is built from mathlib's `fderiv`, and
`fderiv` returns `0` at points where the function is not differentiable rather
than being undefined.  Consequently a nowhere-differentiable `f` satisfies
`smoothDirac f = 0` for entirely junk reasons, and so does any `f` whose genuine
derivatives happen to cancel against junk ones.  The same caveat applies to
`smoothLaplacian`.

The consequences, which are presentational rather than mathematical:

* `SmoothMonogenic` is the correct notion and deliberately conjoins
  `CliffordSmooth`; no theorem in this library is weakened by the totality.
* Any lemma stated on the bare equation `smoothDirac f = 0` — including
  `smoothDirac_zero` and, upstream, `smoothPartial_const` — is *weaker than it
  reads*, because it also covers inputs for which the equation is vacuous.
* A prose sentence of the form "`D f = 0` characterizes the monogenic functions"
  is false as stated about this definition; the smoothness hypothesis must stay
  visible.

This is finding `F4` of `docs/audit-smooth.md`.  The resolution adopted here is
to document the limitation rather than to restrict the operator: making
`smoothDirac` partial, or bundling differentiability into its type, would
propagate a hypothesis through every downstream statement in order to rule out
inputs the library never applies it to. -/
def smoothDirac {n : ℕ}
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x =>
    ∑ i : Fin n,
      CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i) •
        smoothPartial i f x

/-- Polynomial realization intertwines the polynomial Dirac operator with the smooth
Euclidean Dirac operator. -/
theorem smoothDirac_cliffordPolynomialRealize
    {n : ℕ} (P : CliffordPolynomial n) :
    smoothDirac (cliffordPolynomialRealize n P) =
      cliffordPolynomialRealize n (polynomialDirac P) := by
  funext x
  rw [smoothDirac, polynomialDirac_eq_sum]
  simp only [map_sum, cliffordPolynomialRealize_clifford_smul,
    smoothPartial_cliffordPolynomialRealize, Finset.sum_apply, Pi.smul_apply]

/-- A Clifford-valued Euclidean function is smooth monogenic when it is smooth in the
canonical basis-coordinate sense and is annihilated by the smooth Dirac operator.

[BDS82, 8.3, p. 46] defines monogenicity for `C¹` functions, equivalent since these are `C^∞`
[BDS82, 8.4, p. 47].  For `C²` functions this regularity is proved via the Poisson integral
(`smoothMonogenicOnNhd_of_cliffordContDiffOn`, `Harmonic/HarmonicRegularity.lean`), and for `C¹` ones
via Morera's theorem (`smoothMonogenicOnNhd_of_cliffordContDiffOn_one`, `Harmonic/Morera.lean`).

The `CliffordSmooth` conjunct is load-bearing and must not be dropped: because
`smoothDirac` is total (see its docstring, and finding `F4` of
`docs/audit-smooth.md`), the second conjunct alone is satisfied vacuously by
non-differentiable functions. -/
def SmoothMonogenic {n : ℕ}
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) : Prop :=
  CliffordSmooth f ∧ smoothDirac f = 0

/-- Polynomial monogenicity transfers to smooth monogenicity under realization. -/
theorem polynomialMonogenic_realize_smoothMonogenic
    {n : ℕ} {P : CliffordPolynomial n} (hP : PolynomialMonogenic P) :
    SmoothMonogenic (cliffordPolynomialRealize n P) := by
  refine ⟨cliffordPolynomialRealize_smooth P, ?_⟩
  rw [smoothDirac_cliffordPolynomialRealize, hP]
  exact map_zero (cliffordPolynomialRealize n)

/-- **The whole content of the polynomial/smooth monogenicity transfer**: a
polynomial is monogenic exactly when the smooth Dirac operator annihilates its
realization.  Forward is `smoothDirac_cliffordPolynomialRealize`, backward is
injectivity of realization.

Prefer this statement to `polynomialMonogenic_iff_realize_smoothMonogenic` when
what is wanted is the equivalence itself; see that lemma's docstring for why. -/
theorem polynomialMonogenic_iff_smoothDirac_realize_eq_zero
    {n : ℕ} (P : CliffordPolynomial n) :
    PolynomialMonogenic P ↔ smoothDirac (cliffordPolynomialRealize n P) = 0 := by
  rw [smoothDirac_cliffordPolynomialRealize]
  constructor
  · intro hP
    rw [hP]
    exact map_zero (cliffordPolynomialRealize n)
  · intro hP
    exact cliffordPolynomialRealize_injective n (by simpa using hP)

/-- Since realization is injective, polynomial monogenicity is equivalent to smooth
monogenicity of the realized function: the converse transfer also holds.

**The smoothness half of the right-hand side is vacuous.**  `CliffordSmooth
(cliffordPolynomialRealize n P)` holds for *every* `P`, unconditionally, by
`cliffordPolynomialRealize_smooth`.  So this equivalence carries no information
about smoothness, and a reader who takes it as saying that monogenicity of `P` is
what makes `P♯` smooth has over-read it.  Its real content is exactly
`polynomialMonogenic_iff_smoothDirac_realize_eq_zero`, from which it is derived
below by pairing with that unconditional smoothness.

This is finding `F6` of `docs/audit-smooth.md`.  The resolution adopted here is
to keep the statement — it is the convenient form for producing a
`SmoothMonogenic`, and `SmoothMonogenic` is the right notion because
`smoothDirac` is total (finding `F4`) — and to add the sharper equivalence
alongside it rather than to replace it. -/
theorem polynomialMonogenic_iff_realize_smoothMonogenic
    {n : ℕ} (P : CliffordPolynomial n) :
    PolynomialMonogenic P ↔ SmoothMonogenic (cliffordPolynomialRealize n P) :=
  ⟨polynomialMonogenic_realize_smoothMonogenic, fun hP =>
    (polynomialMonogenic_iff_smoothDirac_realize_eq_zero P).mpr hP.2⟩

/-- Smooth monogenic Clifford-valued functions on Euclidean space. -/
def SmoothMonogenicFunction (n : ℕ) :=
  {f : EuclideanPoint n → EuclideanCliffordAlgebra n // SmoothMonogenic f}

/-- Package a polynomial monogenic as a smooth monogenic function by realization. -/
def realizePolynomialMonogenic {n : ℕ}
    (P : {P : CliffordPolynomial n // PolynomialMonogenic P}) :
    SmoothMonogenicFunction n :=
  ⟨cliffordPolynomialRealize n P.1,
    polynomialMonogenic_realize_smoothMonogenic P.2⟩

/-- Polynomial monogenics embed into smooth monogenic functions. -/
theorem realizePolynomialMonogenic_injective {n : ℕ} :
    Function.Injective (realizePolynomialMonogenic (n := n)) := fun _ _ h =>
  Subtype.ext
    (cliffordPolynomialRealize_injective n (congrArg Subtype.val h))

/-- `D` commutes with translations. -/
theorem smoothDirac_comp_add (a : EuclideanPoint n)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (x : EuclideanPoint n) :
    smoothDirac (fun y => f (y + a)) x = smoothDirac f (x + a) := by
  simp only [smoothDirac, smoothPartial]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  funext s
  have hupd : ∀ t : ℝ, Function.update x i t + a = Function.update (x + a) i (t + a i) := fun t => by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  simp only [hupd]
  rw [deriv_comp_add_const (f := fun t => euclideanCliffordCoordinateEquiv n
    (f (Function.update (x + a) i t)) s)]
  rfl

end CliffordAnalysis
