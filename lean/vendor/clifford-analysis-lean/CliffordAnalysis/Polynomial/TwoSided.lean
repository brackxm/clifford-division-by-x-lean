/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.RightDirac

/-!
# Two-sided monogenic polynomials

`Polynomial/RightDirac.lean` supplies the right Dirac operator and the right monogenics, and its
docstring says that two-sided monogenicity — `D f = 0` and `D_r f = 0` together — is definable
but undeveloped.  This file makes the definition and proves the little that comes for free:

* `PolynomialTwoSidedMonogenic`, `homogeneousTwoSidedMonogenicSubmodule`: the predicate and the
  degree-`k` homogeneous space, a real submodule;
* `polynomialTwoSidedMonogenic_polynomialReverse_iff`,
  `map_polynomialReverse_homogeneousTwoSidedMonogenicSubmodule`: reversion exchanges the two
  one-sided conditions, so it preserves the two-sided one and the two-sided spaces;
* `PolynomialTwoSidedMonogenic.polynomialHarmonic`: two-sided monogenics are harmonic;
* `polynomialRightDirac_ofMvPolynomial`, `PolynomialMonogenic.twoSided_ofMvPolynomial`: on
  scalar-coefficient polynomials the two Dirac operators agree, so a scalar-coefficient
  polynomial is two-sided monogenic as soon as it is left monogenic.

## Scope

That is all.  No Fischer decomposition, dimension count or basis is proved for the two-sided
spaces.  The difference from the one-sided theory is real: `Examples/TwoSided.lean` exhibits
`x₀ + x₁e₁e₀`, left but not right monogenic, so the two-sided space is a proper subspace of the
left monogenic one.  The point of this file is to replace "definable but undeveloped" by a
definition with its invariances, so that later work has a fixed name to attach to.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- A polynomial is **two-sided monogenic** when both Dirac operators kill it. -/
def PolynomialTwoSidedMonogenic {n : ℕ} (f : CliffordPolynomial n) : Prop :=
  PolynomialMonogenic f ∧ PolynomialRightMonogenic f

/-- The degree-`k` homogeneous two-sided monogenic polynomials, a real submodule: the
intersection of the left and right monogenic spaces. -/
def homogeneousTwoSidedMonogenicSubmodule (n k : ℕ) : Submodule ℝ (CliffordPolynomial n) :=
  homogeneousMonogenicSubmodule n k ⊓ homogeneousRightMonogenicSubmodule n k

/-- Membership unfolding; true by unfolding the three definitions. -/
theorem mem_homogeneousTwoSidedMonogenicSubmodule
    {n k : ℕ} (f : CliffordPolynomial n) :
    f ∈ homogeneousTwoSidedMonogenicSubmodule n k ↔
      f ∈ homogeneousCliffordSubmodule n k ∧ PolynomialTwoSidedMonogenic f := by
  rw [homogeneousTwoSidedMonogenicSubmodule, Submodule.mem_inf, mem_homogeneousMonogenicSubmodule,
    mem_homogeneousRightMonogenicSubmodule, PolynomialTwoSidedMonogenic]
  tauto

/-- The two-sided space sits inside the left monogenic space. -/
theorem homogeneousTwoSidedMonogenicSubmodule_le_left (n k : ℕ) :
    homogeneousTwoSidedMonogenicSubmodule n k ≤ homogeneousMonogenicSubmodule n k :=
  inf_le_left

/-- Reversion turns left monogenicity into right monogenicity: the other half of the duality of
`Polynomial/RightDirac.lean`, by involutivity. -/
theorem polynomialMonogenic_polynomialReverse_iff
    {n : ℕ} (f : CliffordPolynomial n) :
    PolynomialMonogenic (polynomialReverse f) ↔ PolynomialRightMonogenic f := by
  rw [← polynomialRightMonogenic_polynomialReverse_iff, polynomialReverse_polynomialReverse]

/-- **Reversion preserves two-sided monogenicity**, exchanging the two one-sided conditions. -/
theorem polynomialTwoSidedMonogenic_polynomialReverse_iff
    {n : ℕ} (f : CliffordPolynomial n) :
    PolynomialTwoSidedMonogenic (polynomialReverse f) ↔ PolynomialTwoSidedMonogenic f := by
  rw [PolynomialTwoSidedMonogenic, PolynomialTwoSidedMonogenic,
    polynomialMonogenic_polynomialReverse_iff, polynomialRightMonogenic_polynomialReverse_iff,
    and_comm]

/-- Reversion preserves the degree-`k` two-sided monogenic space, as a submodule. -/
theorem map_polynomialReverse_homogeneousTwoSidedMonogenicSubmodule (n k : ℕ) :
    (homogeneousTwoSidedMonogenicSubmodule n k).map polynomialReverse =
      homogeneousTwoSidedMonogenicSubmodule n k := by
  ext f
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨g, hg, rfl⟩
    obtain ⟨hhom, hts⟩ := (mem_homogeneousTwoSidedMonogenicSubmodule g).mp hg
    exact (mem_homogeneousTwoSidedMonogenicSubmodule _).mpr
      ⟨polynomialReverse_mem_homogeneous hhom,
        (polynomialTwoSidedMonogenic_polynomialReverse_iff g).mpr hts⟩
  · intro hf
    obtain ⟨hhom, hts⟩ := (mem_homogeneousTwoSidedMonogenicSubmodule f).mp hf
    refine ⟨polynomialReverse f, ?_, polynomialReverse_polynomialReverse f⟩
    exact (mem_homogeneousTwoSidedMonogenicSubmodule _).mpr
      ⟨polynomialReverse_mem_homogeneous hhom,
        (polynomialTwoSidedMonogenic_polynomialReverse_iff f).mpr hts⟩

/-- Two-sided monogenics are harmonic, already by the left condition. -/
theorem PolynomialTwoSidedMonogenic.polynomialHarmonic
    {n : ℕ} {f : CliffordPolynomial n} (hf : PolynomialTwoSidedMonogenic f) :
    PolynomialHarmonic f :=
  PolynomialMonogenic.polynomialHarmonic f hf.1

/-- **On scalar-coefficient polynomials the two Dirac operators agree**: the generator can be
put on either side of `1`. -/
theorem polynomialRightDirac_ofMvPolynomial
    {n : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    polynomialRightDirac (CliffordPolynomial.ofMvPolynomial p) =
      polynomialDirac (CliffordPolynomial.ofMvPolynomial p) := by
  classical
  rw [polynomialRightDirac_eq_sum, polynomialDirac_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [CliffordPolynomial.ofMvPolynomial, polynomialPartialDerivative_tmul, polynomialRightMul_tmul,
    TensorProduct.smul_tmul']
  show CliffordPolynomial.tmul (1 * _) _ = CliffordPolynomial.tmul (_ • (1 : EuclideanCliffordAlgebra n)) _
  rw [one_mul, smul_eq_mul, mul_one]

/-- A scalar-coefficient polynomial is two-sided monogenic as soon as it is left monogenic. -/
theorem PolynomialMonogenic.twoSided_ofMvPolynomial
    {n : ℕ} {p : MvPolynomial (Fin n) ℝ}
    (hp : PolynomialMonogenic (CliffordPolynomial.ofMvPolynomial p)) :
    PolynomialTwoSidedMonogenic (CliffordPolynomial.ofMvPolynomial p) :=
  ⟨hp, by
    show polynomialRightDirac _ = 0
    rw [polynomialRightDirac_ofMvPolynomial]
    exact hp⟩

end CliffordAnalysis
