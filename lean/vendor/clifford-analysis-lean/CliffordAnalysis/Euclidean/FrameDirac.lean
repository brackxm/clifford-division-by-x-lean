/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Algebra.CliffordFrame

/-!
# The algebraic Dirac operator

This file deliberately separates the Clifford-algebra calculation from analysis.
The operators `d i` stand for commuting coordinate derivatives. Later they can be
instantiated by derivatives on smooth Clifford-valued functions or by polynomial
partial derivatives.

## References

For the Euclidean Dirac operator `∂ = ∑ eₐ ∂ₐ` and left monogenicity `∂f = 0` see [BDS10, §2],
[BCRS89, p. 299] and [DSS92, II.0.1.2–0.1.3, pp. 134–138]; all verified. [BDS82, 8.3,
pp. 45–46]'s `D` is a different operator, `∑_{i=0}^m eᵢ∂ᵢ` on `ℝ^{m+1}` with `e₀ = 1`: this
library's CK operator (`CK/ConjugateDirac.lean`), not this one. See `references.md`.
-/

@[expose] public section

open scoped BigOperators

namespace CliffordAnalysis

variable {M : Type*} [AddCommGroup M] [Module ℝ M]
variable {ι : Type*} [Fintype ι]
variable {Q : QuadraticForm ℝ M}
variable {X : Type*} [AddCommGroup X] [Module (CliffordAlgebra Q) X]

/-- The Dirac operator `D = ∑ i, eᵢ ∂ᵢ`. -/
def dirac
    (F : CliffordFrame Q ι)
    (d : ι → X →ₗ[CliffordAlgebra Q] X)
    (f : X) : X :=
  ∑ i, CliffordAlgebra.ι Q (F.vec i) • d i f

/-- The coordinate Laplacian `Δ = ∑ i, ∂ᵢ²`. -/
def coordinateLaplacian
    (d : ι → X →ₗ[CliffordAlgebra Q] X)
    (f : X) : X :=
  ∑ i, d i (d i f)

end CliffordAnalysis
