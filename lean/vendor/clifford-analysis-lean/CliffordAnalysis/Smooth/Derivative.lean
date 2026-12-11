/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Smooth.Basic
public import ClassicalAnalysis.Operator.MultiIndexIterate
public import ClassicalAnalysis.Calculus.PolynomialRealization

/-!
# Coordinate derivatives of Euclidean Clifford-valued functions

Coordinate differentiation is defined along the affine coordinate line through a point.
For Clifford-valued functions the operation is performed in the canonical finite real
coordinate space and then transported back through `euclideanCliffordCoordinateEquiv`.

For a smooth map this is the usual coordinate partial derivative.  Defining it this way
keeps all analytic differentiation in real normed spaces and introduces no norm on the
Clifford algebra itself.

The iterated derivatives `smoothPartialWord L f` along a word `L` of coordinates and
`smoothPartialMulti β f = ∂^β f` along the word `0^{β₀} ⋯ (m−1)^{β_{m−1}}` of a multi-index
(`multiIndexWord`, with the scalar `smoothScalarPartial` in
`ClassicalAnalysis/Calculus/PolynomialRealization.lean`) are defined here;
`smoothPartialMulti_eq_multiIndexIterate` reads `∂^β` as
the multi-index power `multiIndexIterate` of `ClassicalAnalysis/Operator/MultiIndexIterate.lean`.
-/

@[expose] public section

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

/-- The `i`th coordinate derivative of a Clifford-valued Euclidean function,
computed coordinatewise in the canonical finite Clifford basis. -/
def smoothPartial {n : ℕ} (i : Fin n)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x =>
    (euclideanCliffordCoordinateEquiv n).symm
      (fun s =>
        deriv
          (fun t : ℝ =>
            euclideanCliffordCoordinateEquiv n (f (Function.update x i t)) s)
          (x i))

/-- The iterated coordinate derivative `∂_{i₁} ∂_{i₂} ⋯ ∂_{i_k} f` along the word
`[i₁, …, i_k]`, the innermost derivative being the last letter. -/
def smoothPartialWord {m : ℕ} (L : List (Fin m))
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    EuclideanPoint m → EuclideanCliffordAlgebra m :=
  L.foldr (fun i g => smoothPartial i g) f

@[simp]
theorem smoothPartialWord_nil {m : ℕ} (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    smoothPartialWord [] f = f := rfl

@[simp]
theorem smoothPartialWord_cons {m : ℕ} (i : Fin m) (L : List (Fin m))
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    smoothPartialWord (i :: L) f = smoothPartial i (smoothPartialWord L f) := rfl

/-- A word given as a tuple `i : Fin (k + 1) → Fin m`: `∂_{i₀}` is applied last. -/
theorem smoothPartialWord_ofFn_succ {m k : ℕ} (i : Fin (k + 1) → Fin m)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    smoothPartialWord (List.ofFn i) f = smoothPartial (i 0) (smoothPartialWord (List.ofFn (Fin.tail i)) f) := by
  rw [List.ofFn_succ]; rfl

/-- `∂ᵢ` iterated `k` times is the word `(i, …, i)`. -/
theorem smoothPartialWord_ofFn_const {m : ℕ} (i : Fin m)
    (F : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    ∀ k : ℕ, smoothPartialWord (List.ofFn fun _ : Fin k => i) F = (smoothPartial i)^[k] F
  | 0 => rfl
  | k + 1 => by
    rw [smoothPartialWord_ofFn_succ, Function.iterate_succ_apply']
    exact congrArg (smoothPartial i) (smoothPartialWord_ofFn_const i F k)

/-- **The derivative `∂^β f = ∂₀^{β₀} ∂₁^{β₁} ⋯ f`** of a multi-index `β`
[BDS82, 22.6, p. 172]. -/
def smoothPartialMulti {m : ℕ} (β : Fin m → ℕ)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    EuclideanPoint m → EuclideanCliffordAlgebra m :=
  smoothPartialWord (multiIndexWord β) f

/-- `∂^β = ∂₀^{β₀} ∘ ⋯ ∘ ∂_{m−1}^{β_{m−1}}`, the multi-index power of the coordinate
derivatives. -/
theorem smoothPartialMulti_eq_multiIndexIterate {m : ℕ} (β : Fin m → ℕ)
    (f : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    smoothPartialMulti β f = ClassicalAnalysis.multiIndexIterate smoothPartial β f := by
  rw [ClassicalAnalysis.multiIndexIterate_eq_foldr_flatMap]
  rfl

end CliffordAnalysis
