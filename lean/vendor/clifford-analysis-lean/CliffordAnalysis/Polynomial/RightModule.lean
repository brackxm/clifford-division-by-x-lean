/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.HarmonicProjection

/-!
# The right Clifford-module structure on monogenic polynomials

The Dirac operator of this library acts by **left** Clifford multiplication, `D = ∑ᵢ eᵢ ∂ᵢ`.
Right multiplication by a constant Clifford number therefore commutes with `D`, and the classical
consequence is that monogenic polynomials form a **right** `Cl_{0,n}`-module — which is why the
literature writes Fueter and spherical-monogenic expansions with Clifford coefficients on the
*right*.

The library previously had only the real vector-space structure: audit finding `R9`/`F10`
records that "the classical right-Clifford-module structure on monogenics is never defined".
This file defines it.

## What is here

* `polynomialRightMul a` — right multiplication by `a`, as a real-linear map, acting on the
  Clifford tensor factor;
* it commutes with coordinate differentiation, with left Clifford multiplication, and hence with
  `D` and `Δ` (`polynomialRightMul_polynomialDirac`, `…_polynomialLaplacian`), and preserves
  homogeneous degree;
* the resulting `Module (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n)` instance, which
  is mathlib's spelling of a right module, together with the bridge
  `polynomialRightMul_eq_mul_ofClifford` identifying it with multiplication in the tensor algebra
  so that "right multiplication" is not merely a name;
* the homogeneous, harmonic and monogenic spaces as `Submodule …ᵐᵒᵖ`, each carrier-equal to the
  real submodule already in the library.

## Sides, stated once

`D` and the position operator `X` both act on the left, so the right action commutes with both.
Nothing *here* gives a right Dirac operator: this file supplies only the right module structure
on the left-monogenic spaces, and unqualified "monogenic" continues to mean left monogenic
(`R9`, `F10`).  The operator itself came later and does exist — `polynomialRightDirac`,
`f Dᵣ = ∑ᵢ (∂ᵢ f) eᵢ`, in `Polynomial/RightDirac.lean`, together with the reversion duality and
a right Fischer decomposition.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

/-! ## Right multiplication -/

/-- Right multiplication by a constant Clifford number, acting on the Clifford tensor factor.
It is real-linear but not Clifford-linear for the left action, which is exactly why it is a
*right* action. -/
def polynomialRightMul {n : ℕ} (a : EuclideanCliffordAlgebra n) :
    CliffordPolynomial n →ₗ[ℝ] CliffordPolynomial n :=
  LinearMap.rTensor (MvPolynomial (Fin n) ℝ) (LinearMap.mulRight ℝ a)

/-- Value on a pure tensor; true by `rfl`, since `polynomialRightMul` is *defined* as `rTensor` of
multiplication on the right. -/
@[simp]
theorem polynomialRightMul_tmul
    {n : ℕ} (a b : EuclideanCliffordAlgebra n) (p : MvPolynomial (Fin n) ℝ) :
    polynomialRightMul a (CliffordPolynomial.tmul b p) =
      CliffordPolynomial.tmul (b * a) p :=
  rfl

/-- Right multiplication by `1` is the identity. -/
@[simp]
theorem polynomialRightMul_one {n : ℕ} (f : CliffordPolynomial n) :
    polynomialRightMul 1 f = f := by
  induction f using TensorProduct.inductionOn with
  | tmul b p => simp
  | add f g hf hg => simp [hf, hg]

/-- Right multiplications compose in the opposite order: this is the right-module law. -/
theorem polynomialRightMul_mul
    {n : ℕ} (a b : EuclideanCliffordAlgebra n) (f : CliffordPolynomial n) :
    polynomialRightMul (a * b) f = polynomialRightMul b (polynomialRightMul a f) := by
  induction f using TensorProduct.inductionOn with
  | tmul c p => simp [mul_assoc]
  | add f g hf hg => simp [hf, hg]

/-- Right multiplication is additive in the multiplier: the other half of the right-module laws. -/
theorem polynomialRightMul_add_left
    {n : ℕ} (a b : EuclideanCliffordAlgebra n) (f : CliffordPolynomial n) :
    polynomialRightMul (a + b) f = polynomialRightMul a f + polynomialRightMul b f := by
  induction f using TensorProduct.inductionOn with
  | tmul c p => simp [mul_add, TensorProduct.add_tmul]
  | add f g hf hg =>
      simp only [map_add, hf, hg]
      abel

/-- Right multiplication by `0` is `0`. -/
@[simp]
theorem polynomialRightMul_zero_left
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialRightMul (0 : EuclideanCliffordAlgebra n) f = 0 := by
  induction f using TensorProduct.inductionOn with
  | tmul c p => simp
  | add f g hf hg => simp [hf, hg]

/-- Right multiplication really is multiplication in the Clifford-polynomial algebra, on the
right by a constant.  Without this lemma `polynomialRightMul` would only be a name. -/
theorem polynomialRightMul_eq_mul_ofClifford
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (f : CliffordPolynomial n) :
    polynomialRightMul a f = f * CliffordPolynomial.ofClifford a := by
  induction f using TensorProduct.inductionOn with
  | tmul b p =>
      show CliffordPolynomial.tmul (b * a) p =
        (b ⊗ₜ[ℝ] p) * ((a ⊗ₜ[ℝ] 1) : CliffordPolynomial n)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  | add f g hf hg => simp [hf, hg, add_mul]

/-- The right action commutes with the left Clifford action: associativity, read as a
bimodule law. -/
theorem polynomialRightMul_smul
    {n : ℕ} (a c : EuclideanCliffordAlgebra n) (f : CliffordPolynomial n) :
    polynomialRightMul a (c • f) = c • polynomialRightMul a f := by
  induction f using TensorProduct.inductionOn with
  | tmul b p =>
      rw [TensorProduct.smul_tmul']
      show CliffordPolynomial.tmul (c • b * a) p = c • CliffordPolynomial.tmul (b * a) p
      rw [TensorProduct.smul_tmul']
      simp [smul_eq_mul, mul_assoc]
  | add f g hf hg => simp [smul_add, hf, hg]

/-! ## Commutation with the operators -/

/-- Right multiplication acts on the Clifford factor, differentiation on the polynomial factor,
so the two commute. -/
theorem polynomialRightMul_polynomialPartialDerivative
    {n : ℕ} (i : Fin n) (a : EuclideanCliffordAlgebra n) (f : CliffordPolynomial n) :
    polynomialRightMul a (polynomialPartialDerivative i f) =
      polynomialPartialDerivative i (polynomialRightMul a f) := by
  induction f using TensorProduct.inductionOn with
  | tmul b p => simp
  | add f g hf hg => simp [hf, hg]

/-- **Right multiplication commutes with the Dirac operator**, because `D` multiplies by the
generators on the left.  This is the reason monogenicity is preserved. -/
theorem polynomialRightMul_polynomialDirac
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (f : CliffordPolynomial n) :
    polynomialRightMul a (polynomialDirac f) =
      polynomialDirac (polynomialRightMul a f) := by
  classical
  rw [polynomialDirac_eq_sum, polynomialDirac_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polynomialRightMul_smul, polynomialRightMul_polynomialPartialDerivative]

/-- Right multiplication commutes with the Laplacian, which differentiates the polynomial factor
only. -/
theorem polynomialRightMul_polynomialLaplacian
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (f : CliffordPolynomial n) :
    polynomialRightMul a (polynomialLaplacian f) =
      polynomialLaplacian (polynomialRightMul a f) := by
  classical
  rw [polynomialLaplacian_eq_sum, polynomialLaplacian_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polynomialRightMul_polynomialPartialDerivative,
    polynomialRightMul_polynomialPartialDerivative]

/-- Right multiplication by a constant preserves homogeneous degree. -/
theorem polynomialRightMul_mem_homogeneous
    {n k : ℕ} (a : EuclideanCliffordAlgebra n) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n k) :
    polynomialRightMul a f ∈ homogeneousCliffordSubmodule n k := by
  obtain ⟨t, rfl⟩ : ∃ t, homogeneousCliffordInclusion n k t = f := hf
  induction t using TensorProduct.inductionOn with
  | tmul b p =>
      rw [homogeneousCliffordInclusion_tmul, polynomialRightMul_tmul]
      exact CliffordPolynomial.tmul_mem_homogeneous (b * a) p.2
  | add t₁ t₂ h₁ h₂ =>
      rw [map_add, map_add]
      exact Submodule.add_mem _ h₁ h₂

/-! ## The right module structure -/

/-- Monogenic and harmonic polynomials are closed under right multiplication, so the classical
right `Cl_{0,n}`-module structure exists.  mathlib spells a right module as a module over the
opposite ring. -/
instance polynomialRightModule (n : ℕ) :
    Module (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n) where
  smul a f := polynomialRightMul a.unop f
  one_smul f := polynomialRightMul_one f
  mul_smul a b f := polynomialRightMul_mul b.unop a.unop f
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _
  add_smul a b f := polynomialRightMul_add_left a.unop b.unop f
  zero_smul f := polynomialRightMul_zero_left f

/-- The right-module scalar action is right multiplication; true by `rfl`, since the instance is
*defined* by it. -/
@[simp]
theorem op_smul_eq_polynomialRightMul
    {n : ℕ} (a : EuclideanCliffordAlgebra n) (f : CliffordPolynomial n) :
    (MulOpposite.op a) • f = polynomialRightMul a f :=
  rfl

/-- The right action commutes with the real scalars. -/
instance polynomialRightSMulCommClass (n : ℕ) :
    SMulCommClass ℝ (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n) where
  smul_comm r a f := (map_smul (polynomialRightMul a.unop) r f).symm

/-- The degree-`k` homogeneous Clifford polynomials as a right `Cl_{0,n}`-module. -/
def homogeneousCliffordRightSubmodule (n k : ℕ) :
    Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n) where
  carrier := {f | f ∈ homogeneousCliffordSubmodule n k}
  add_mem' hf hg := (homogeneousCliffordSubmodule n k).add_mem hf hg
  zero_mem' := (homogeneousCliffordSubmodule n k).zero_mem
  smul_mem' a _ hf := polynomialRightMul_mem_homogeneous a.unop hf

/-- The degree-`k` homogeneous **harmonic** polynomials as a right `Cl_{0,n}`-module. -/
def homogeneousHarmonicRightSubmodule (n k : ℕ) :
    Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n) where
  carrier := {f | f ∈ homogeneousHarmonicSubmodule n k}
  add_mem' hf hg := (homogeneousHarmonicSubmodule n k).add_mem hf hg
  zero_mem' := (homogeneousHarmonicSubmodule n k).zero_mem
  smul_mem' a f hf := by
    obtain ⟨hhom, hharm⟩ := (mem_homogeneousHarmonicSubmodule f).mp hf
    refine (mem_homogeneousHarmonicSubmodule _).mpr
      ⟨polynomialRightMul_mem_homogeneous a.unop hhom, ?_⟩
    show polynomialLaplacian (polynomialRightMul a.unop f) = 0
    rw [← polynomialRightMul_polynomialLaplacian, hharm, map_zero]

/-- **The degree-`k` homogeneous monogenic polynomials as a right `Cl_{0,n}`-module.**  This is
the classical statement that the Clifford coefficients of a monogenic expansion belong on the
right. -/
def homogeneousMonogenicRightSubmodule (n k : ℕ) :
    Submodule (EuclideanCliffordAlgebra n)ᵐᵒᵖ (CliffordPolynomial n) where
  carrier := {f | f ∈ homogeneousMonogenicSubmodule n k}
  add_mem' hf hg := (homogeneousMonogenicSubmodule n k).add_mem hf hg
  zero_mem' := (homogeneousMonogenicSubmodule n k).zero_mem
  smul_mem' a f hf := by
    obtain ⟨hhom, hmono⟩ := (mem_homogeneousMonogenicSubmodule f).mp hf
    refine (mem_homogeneousMonogenicSubmodule _).mpr
      ⟨polynomialRightMul_mem_homogeneous a.unop hhom, ?_⟩
    show polynomialDirac (polynomialRightMul a.unop f) = 0
    rw [← polynomialRightMul_polynomialDirac, hmono, map_zero]

/-- The right submodules have the same elements as the real ones already in the library; only
the recorded scalars differ. -/
@[simp]
theorem mem_homogeneousMonogenicRightSubmodule
    {n k : ℕ} (f : CliffordPolynomial n) :
    f ∈ homogeneousMonogenicRightSubmodule n k ↔ f ∈ homogeneousMonogenicSubmodule n k :=
  Iff.rfl

/-- Membership unfolding, true by `rfl`: the right submodule is *defined* with the carrier of the
real one. -/
@[simp]
theorem mem_homogeneousHarmonicRightSubmodule
    {n k : ℕ} (f : CliffordPolynomial n) :
    f ∈ homogeneousHarmonicRightSubmodule n k ↔ f ∈ homogeneousHarmonicSubmodule n k :=
  Iff.rfl

/-- Membership unfolding, true by `rfl`: the right submodule is *defined* with the carrier of the
real one. -/
@[simp]
theorem mem_homogeneousCliffordRightSubmodule
    {n k : ℕ} (f : CliffordPolynomial n) :
    f ∈ homogeneousCliffordRightSubmodule n k ↔ f ∈ homogeneousCliffordSubmodule n k :=
  Iff.rfl

/-- Monogenicity is preserved by right multiplication, stated directly on the predicate. -/
theorem PolynomialMonogenic.polynomialRightMul
    {n : ℕ} {f : CliffordPolynomial n} (hf : PolynomialMonogenic f)
    (a : EuclideanCliffordAlgebra n) :
    PolynomialMonogenic (CliffordAnalysis.polynomialRightMul a f) := by
  show polynomialDirac (CliffordAnalysis.polynomialRightMul a f) = 0
  rw [← polynomialRightMul_polynomialDirac, hf, map_zero]

/-- Right multiplication commutes with the coordinate multiplications. -/
theorem polynomialRightMul_polynomialCoordinateMultiplication {n : ℕ} (i : Fin n)
    (a : EuclideanCliffordAlgebra n) (f : CliffordPolynomial n) :
    polynomialRightMul a (polynomialCoordinateMultiplication i f) =
      polynomialCoordinateMultiplication i (polynomialRightMul a f) := by
  induction f using TensorProduct.inductionOn with
  | tmul b p => rfl
  | add f g hf hg => simp only [map_add, hf, hg]

/-- Right multiplication commutes with `X`. -/
theorem polynomialRightMul_polynomialPosition {n : ℕ} (a : EuclideanCliffordAlgebra n)
    (f : CliffordPolynomial n) :
    polynomialRightMul a (polynomialPosition f) = polynomialPosition (polynomialRightMul a f) := by
  rw [polynomialPosition_eq_sum, polynomialPosition_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [polynomialRightMul_smul, polynomialRightMul_polynomialCoordinateMultiplication]

end CliffordAnalysis
