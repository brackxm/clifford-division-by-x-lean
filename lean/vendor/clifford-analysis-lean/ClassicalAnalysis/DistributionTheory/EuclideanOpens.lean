/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module
public import ClassicalAnalysis.Sphere.EuclideanPoint
public import Mathlib.Analysis.Distribution.Distribution
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# The whole space as an open set, and a bump about the origin

The ambient open set of the distributions on `ℝⁿ`, `euclideanOpens n = ⊤` (with `Ω = ⊤` no
`tsupport ⊆ Ω` bookkeeping is needed), and a smooth bump `originBump n`, `1` on the unit ball, as a
test function `originBumpTest n`.  Split out of `CliffordAnalysis/Distribution/Basic.lean` on
2026-12-02 (decision D26): the scalar and Clifford-valued distributions are both defined on it.
-/

@[expose] public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped Distributions

namespace ClassicalAnalysis

variable {n : ℕ}

/-- Euclidean `n`-space as an open set: the whole space.  Fixing `Ω = ⊤` removes all
`tsupport ⊆ Ω` bookkeeping, and every instance mathlib's distribution API asks for
(`MeasurableSpace`, `BorelSpace`, `FiniteDimensional ℝ`, a Haar `volume`) is already
available on `EuclideanPoint n = Fin n → ℝ`. -/
abbrev euclideanOpens (n : ℕ) : Opens (EuclideanPoint n) := ⊤

variable (n) in
/-- A smooth bump about the origin, `1` on the unit ball. -/
def originBump : ContDiffBump (0 : EuclideanPoint n) := ⟨1, 2, one_pos, one_lt_two⟩

variable (n) in
/-- The bump as a test function. -/
def originBumpTest : 𝓓(euclideanOpens n, ℝ) :=
  ⟨originBump n, (originBump n).contDiff, (originBump n).hasCompactSupport, by simp⟩

theorem originBump_zero : originBump n 0 = 1 :=
  (originBump n).one_of_mem_closedBall (by simp [originBump])

theorem originBumpTest_zero : originBumpTest n 0 = 1 := originBump_zero

end ClassicalAnalysis
