/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Euclidean.FrameMonogenic
public import CliffordAnalysis.Polynomial.Dirac

/-!
# Monogenic and harmonic Clifford-valued polynomials

The abstract implication from monogenicity to harmonicity is specialized to the
formal polynomial realization of the Euclidean Dirac operator.
-/

@[expose] public section

noncomputable section

namespace CliffordAnalysis

/-- A Clifford-valued polynomial annihilated by the polynomial Dirac operator. -/
def PolynomialMonogenic {n : ℕ} (f : CliffordPolynomial n) : Prop :=
  polynomialDirac f = 0

/-- A Clifford-valued polynomial annihilated by the polynomial Laplacian. -/
def PolynomialHarmonic {n : ℕ} (f : CliffordPolynomial n) : Prop :=
  polynomialLaplacian f = 0

/-- Every monogenic Clifford-valued polynomial is harmonic. -/
theorem PolynomialMonogenic.polynomialHarmonic
    {n : ℕ} (f : CliffordPolynomial n)
    (hf : PolynomialMonogenic f) :
    PolynomialHarmonic f := by
  have hf' :
      Monogenic
        (standardCliffordFrame n)
        (fun i => polynomialPartialDerivative (n := n) i)
        f := by
    simpa [PolynomialMonogenic, polynomialDirac, euclideanDirac, Monogenic] using hf
  have hh :=
    Monogenic.harmonic
      (standardCliffordFrame n)
      (fun i => polynomialPartialDerivative (n := n) i)
      (fun i j g => polynomialPartialDerivative_comm_apply i j g)
      f
      hf'
  simpa [PolynomialHarmonic, polynomialLaplacian, euclideanLaplacian, Harmonic] using hh

end CliffordAnalysis
