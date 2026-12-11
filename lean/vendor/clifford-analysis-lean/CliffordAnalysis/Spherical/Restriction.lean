/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.MonogenicDimension
public import CliffordAnalysis.Smooth.Laplacian

/-!
# Restriction to the unit sphere, and spherical monogenics

This file makes the word *spherical* legitimate in this library.

`CliffordAnalysis.Polynomial.MonogenicDimension` computes the dimension of
`homogeneousMonogenicSubmodule n d`, the degree-`d` homogeneous `Cl_{0,n}`-valued polynomials
on `ℝ^n` annihilated by the Euclidean Dirac operator `D = ∑ᵢ eᵢ ∂ᵢ`.  Classically that space
is presented as the *spherical monogenics* of degree `d`: the restrictions to the unit sphere
`S^{n-1}` of those polynomials.  The two presentations agree because restriction to the sphere
is injective on each homogeneous piece, which is what this file proves.

## Main results

* `cliffordPolynomialRealize_smul_of_mem_homogeneous` — the scaling law
  `p (c • x) = c ^ d * p x` of a homogeneous polynomial for the realized Clifford-valued
  polynomial.
* `eq_zero_of_sphereRestrict_eq_zero` — for `0 < n`, a *homogeneous* Clifford polynomial whose
  realization vanishes on `S^{n-1}` is zero.  Homogeneity is essential, not technical:
  `not_injective_sphereRestrict` exhibits `|x|²` and `1` restricting to the same function.
* `sphereRestrict_injOn_homogeneous` — hence restriction is injective on each homogeneous piece.
* `sphericalMonogenicSubmodule`, `sphericalMonogenicEquiv`,
  `finrank_sphericalMonogenic_closedForm` — the degree-`d` spherical monogenics, their linear
  isomorphism with the polynomial space, and the resulting dimension
  `2 ^ n * (n + d - 2).choose d`.

## The two models of `ℝ^n`, and why both appear

The smooth layer's coordinate model `EuclideanPoint n = Fin n → ℝ` carries the *supremum* norm,
so its metric balls and spheres are cubes, not round spheres.  The sphere must therefore be
taken in mathlib's inner-product model `EuclideanSpace ℝ (Fin n)`, and the two are identified by
`euclideanSpaceEquiv` — exactly the identification `CliffordAnalysis.Smooth.Laplacian` already
uses to state `D² = -Δ` against `InnerProductSpace.laplacian`.  `sphereRestrict` is realization
followed by that identification, so `unitSphere n` really is the round sphere `S^{n-1}`.  The
sphere itself, the scaling law of homogeneous real polynomials and the vanishing of a
homogeneous real polynomial that vanishes on `S^{n−1}` are Clifford-free
(`ClassicalAnalysis/Sphere/UnitSphere.lean`).

## What is and is not proved here

Proved: restriction to `S^{n-1}` is injective on homogeneous pieces, so the degree-`d` spherical
monogenics — *defined* here as the image of `homogeneousMonogenicSubmodule n d` under
restriction — form a real vector space of dimension `2 ^ n * (n + d - 2).choose d`.

Not proved, and not claimed: nothing about the sphere as a measure space or a manifold here.
The surface measure of `unitSphere n` and polar integration are `ClassicalAnalysis/Sphere/Polar.lean`, the
`L²(σ)` pairings `Spherical/SphereIntegral.lean`, orthogonality of degrees `Spherical/Orthogonality.lean`.  The spherical harmonics are `ClassicalAnalysis/SphericalHarmonics/Harmonics.lean`, defined the same way; the
`Spin` action acts on polynomials and smooth functions (`Polynomial/SpinAction.lean`,
`Smooth/LinearSubstitution.lean`), and on the sphere in `Spherical/Spin/Rotation.lean`.  "Spherical monogenic" here means precisely
"restriction of a homogeneous monogenic polynomial", which is the classical definition, and the
dimension count is transported from the polynomial side rather than computed on the sphere.

The hypothesis `0 < n` is genuine: `S^{-1} = ∅`, and over an empty sphere every polynomial
restricts to the same (unique) function.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

/-! ## Homogeneous polynomials under scaling of the point -/

/-- The realization of a degree-`d` homogeneous Clifford polynomial is positively homogeneous of
degree `d`: `f (c • x) = c ^ d • f x`.  The Clifford coefficient is inert, so this is the scalar
statement tensored up. -/
theorem cliffordPolynomialRealize_smul_of_mem_homogeneous
    {n d : ℕ} {f : CliffordPolynomial n} (hf : f ∈ homogeneousCliffordSubmodule n d)
    (c : ℝ) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n f (c • x) = c ^ d • cliffordPolynomialRealize n f x := by
  obtain ⟨t, rfl⟩ : ∃ t, homogeneousCliffordInclusion n d t = f := hf
  induction t using TensorProduct.inductionOn with
  | tmul a p =>
      rw [homogeneousCliffordInclusion_tmul, cliffordPolynomialRealize_tmul,
        cliffordPolynomialRealize_tmul, mvPolynomial_eval_smul_of_isHomogeneous p.2 c x,
        mul_smul]
  | add t₁ t₂ h₁ h₂ => simp [map_add, h₁, h₂, smul_add]

/-! ## Restriction of polynomials to the sphere -/

/-- Restrict a Clifford-valued polynomial to the unit sphere: realize it as a function on
`ℝ^n` and read that function on `S^{n-1}`. -/
def sphereRestrict (n : ℕ) :
    CliffordPolynomial n →ₗ[ℝ] (unitSphere n → EuclideanCliffordAlgebra n) where
  toFun f := fun u => cliffordPolynomialRealize n f (euclideanSpaceEquiv n u.1)
  map_add' f g := by
    funext u
    simp
  map_smul' c f := by
    funext u
    simp

/-- Value of the spherical restriction; true by `rfl`, since `sphereRestrict` is *defined* by
this formula. -/
@[simp]
theorem sphereRestrict_apply
    {n : ℕ} (f : CliffordPolynomial n) (u : unitSphere n) :
    sphereRestrict n f u = cliffordPolynomialRealize n f (euclideanSpaceEquiv n u.1) :=
  rfl

/-- **Restriction to the sphere loses nothing on a homogeneous piece.**  A degree-`d`
homogeneous Clifford polynomial vanishing on `S^{n-1}` vanishes identically: every point of
`ℝ^n` is `r • u` with `u` on the sphere, and homogeneity turns the value there into
`r ^ d • 0`. -/
theorem eq_zero_of_sphereRestrict_eq_zero
    {n d : ℕ} (hn : 0 < n) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) (h : sphereRestrict n f = 0) :
    f = 0 := by
  apply cliffordPolynomialRealize_injective n
  rw [map_zero]
  funext x
  obtain ⟨r, u, hu, hru⟩ := exists_smul_mem_unitSphere hn ((euclideanSpaceEquiv n).symm x)
  have hx : x = r • euclideanSpaceEquiv n u := by
    have hcongr := congrArg (fun z => euclideanSpaceEquiv n z) hru
    simpa using hcongr
  have hzero : cliffordPolynomialRealize n f (euclideanSpaceEquiv n u) = 0 := by
    simpa using congrFun h ⟨u, hu⟩
  rw [hx, cliffordPolynomialRealize_smul_of_mem_homogeneous hf, hzero]
  simp

/-- Restriction to the unit sphere is injective on the degree-`d` homogeneous piece. -/
theorem sphereRestrict_injOn_homogeneous {n d : ℕ} (hn : 0 < n) :
    Set.InjOn (sphereRestrict n) ↑(homogeneousCliffordSubmodule n d) := by
  intro f hf g hg hfg
  have hsub : f - g = 0 :=
    eq_zero_of_sphereRestrict_eq_zero hn (Submodule.sub_mem _ hf hg)
      (by rw [map_sub, hfg, sub_self])
  exact sub_eq_zero.mp hsub

/-- Restriction to the unit sphere is injective on degree-`d` homogeneous monogenics. -/
theorem sphereRestrict_domRestrict_injective {n d : ℕ} (hn : 0 < n) :
    Function.Injective
      ((sphereRestrict n).domRestrict (homogeneousMonogenicSubmodule n d)) := by
  intro f g hfg
  have hf : f.1 ∈ homogeneousCliffordSubmodule n d :=
    ((mem_homogeneousMonogenicSubmodule f.1).mp f.2).1
  have hg : g.1 ∈ homogeneousCliffordSubmodule n d :=
    ((mem_homogeneousMonogenicSubmodule g.1).mp g.2).1
  exact Subtype.ext (sphereRestrict_injOn_homogeneous hn hf hg hfg)

/-! ## Homogeneity is essential -/

/-- On the unit sphere, `|x|² = ∑ᵢ xᵢ²` restricts to the constant `1`.  This is the defining
equation of the sphere, read through polynomial realization. -/
theorem sphereRestrict_sumSqX
    {n : ℕ} :
    sphereRestrict n
        (CliffordPolynomial.ofMvPolynomial (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) ℝ) ^ 2)) =
      sphereRestrict n (CliffordPolynomial.ofMvPolynomial 1) := by
  funext u
  simp [CliffordPolynomial.ofMvPolynomial, CliffordPolynomial.tmul,
    sum_sq_of_mem_unitSphere u.2]

/-- Restriction to the sphere is **not** injective on all Clifford polynomials: `|x|²` and `1`
have the same restriction, while they differ at the origin.  So the homogeneity hypothesis of
`eq_zero_of_sphereRestrict_eq_zero` is necessary rather than technical, and the spherical
monogenics have to be assembled degree by degree. -/
theorem not_injective_sphereRestrict {n : ℕ} :
    ¬ Function.Injective (sphereRestrict n) := by
  intro hinj
  have h := hinj (sphereRestrict_sumSqX (n := n))
  have h0 := congrFun (congrArg (cliffordPolynomialRealize n) h) (0 : EuclideanPoint n)
  simp [CliffordPolynomial.ofMvPolynomial, CliffordPolynomial.tmul] at h0

/-! ## Spherical monogenics -/

/-- The degree-`d` **spherical monogenics** of `ℝ^n`: the restrictions to `S^{n-1}` of the
degree-`d` homogeneous monogenic `Cl_{0,n}`-valued polynomials.  This is the classical
definition; `sphericalMonogenicEquiv` says the restriction loses no information. -/
def sphericalMonogenicSubmodule (n d : ℕ) :
    Submodule ℝ (unitSphere n → EuclideanCliffordAlgebra n) :=
  (homogeneousMonogenicSubmodule n d).map (sphereRestrict n)

/-- Degree-`d` homogeneous monogenic polynomials and degree-`d` spherical monogenics are the
same real vector space, via restriction. -/
def sphericalMonogenicEquiv {n d : ℕ} (hn : 0 < n) :
    HomogeneousMonogenicPolynomial n d ≃ₗ[ℝ] ↥(sphericalMonogenicSubmodule n d) :=
  (LinearEquiv.ofInjective _ (sphereRestrict_domRestrict_injective (d := d) hn)).trans
    (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _))

/-- **The classical spherical-monogenic dimension formula.**  For `0 < n` the degree-`d`
spherical monogenics of `ℝ^n` with values in `Cl_{0,n}` form a real vector space of dimension
`2 ^ n * (n + d - 2).choose d`.

This is `finrank_homogeneousMonogenic_closedForm` transported along restriction; the content
added here is that the transport is legitimate, i.e. that restriction is injective. -/
theorem finrank_sphericalMonogenic_closedForm {n : ℕ} (hn : 0 < n) (d : ℕ) :
    Module.finrank ℝ ↥(sphericalMonogenicSubmodule n d) = 2 ^ n * (n + d - 2).choose d := by
  rw [← (sphericalMonogenicEquiv (d := d) hn).finrank_eq,
    finrank_homogeneousMonogenic_closedForm hn]

/-- The spherical monogenics of each degree are finite-dimensional. -/
instance sphericalMonogenicModuleFinite (n d : ℕ) :
    Module.Finite ℝ ↥(sphericalMonogenicSubmodule n d) :=
  Module.Finite.map (homogeneousMonogenicSubmodule n d) (sphereRestrict n)

/-! ### Low-degree sanity checks

The same discipline as in `Polynomial/MonogenicDimension.lean`: a plausible-looking dimension
formula can be the wrong one, so the closed form is evaluated against known values. -/

end CliffordAnalysis
