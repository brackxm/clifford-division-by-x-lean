/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Data.List.FinRange

/-!
# Multi-index powers of a family of operators

For operators `D₀, …, D_{m−1}` on a type `X` and a multi-index `α ∈ ℕᵐ`,
`multiIndexIterate D α = D₀^{α₀} ∘ D₁^{α₁} ∘ ⋯ ∘ D_{m−1}^{α_{m−1}}`, the last operator applied
first. With `Dⱼ` the `j`-th partial derivative this is `∂^α`; the partial derivatives of real-,
Clifford- and `EuclideanSpace`-valued functions of the library are all built this way.

## Main results

* `multiIndexIterate D α` and `multiIndexIterate_zero` — `D^0 = id`;
* `multiIndexIterate_eq_foldr_flatMap` — `D^α` is the composition along the word
  `0^{α₀} 1^{α₁} ⋯ (m−1)^{α_{m−1}}`.
-/

@[expose] public section

namespace ClassicalAnalysis

variable {m : ℕ} {X : Type*}

/-- **`D^α = D₀^{α₀} ∘ ⋯ ∘ D_{m−1}^{α_{m−1}}`** for a family `D` of operators on `X` and a
multi-index `α`, the last operator applied first. -/
def multiIndexIterate (D : Fin m → X → X) (α : Fin m → ℕ) (f : X) : X :=
  (List.finRange m).foldr (fun j g => (D j)^[α j] g) f

/-- `D^0 = id`. -/
@[simp]
theorem multiIndexIterate_zero (D : Fin m → X → X) (f : X) :
    multiIndexIterate D 0 f = f := by
  rw [multiIndexIterate]
  induction (List.finRange m) with
  | nil => rfl
  | cons j l ih => simpa using ih

/-- Composing along the word `⋯ j^{αⱼ} ⋯` of a list of indices is iterating each `Dⱼ` `αⱼ`
times. -/
theorem foldr_flatMap_replicate (D : Fin m → X → X) (α : Fin m → ℕ) (l : List (Fin m))
    (f : X) :
    (l.flatMap fun i => List.replicate (α i) i).foldr D f =
      l.foldr (fun j g => (D j)^[α j] g) f := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.flatMap_cons, List.foldr_append, ih, List.foldr_cons]
    generalize l.foldr (fun j g => (D j)^[α j] g) f = g
    induction α j with
    | zero => rfl
    | succ k ihk => rw [List.replicate_succ, List.foldr_cons, ihk, Function.iterate_succ_apply']

/-- `D^α` is the composition along the word `0^{α₀} 1^{α₁} ⋯ (m−1)^{α_{m−1}}`. -/
theorem multiIndexIterate_eq_foldr_flatMap (D : Fin m → X → X) (α : Fin m → ℕ) (f : X) :
    multiIndexIterate D α f =
      ((List.finRange m).flatMap fun i => List.replicate (α i) i).foldr D f :=
  (foldr_flatMap_replicate D α _ f).symm

end ClassicalAnalysis
