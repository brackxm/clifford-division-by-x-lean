/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.HarmonicDirectness

/-!
# The iterated harmonic Fischer decomposition

Iterating the harmonic/radial splitting terminates after `d / 2 + 1` stages and
yields the finite reconstruction `f = ∑ j, |x|^(2j) Hⱼ f`, whose components are
harmonic of degree `d - 2j` for homogeneous `f`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-! ### Iterated homogeneous harmonic Fischer decomposition -/

/-- Radial powers preserve addition. -/
theorem polynomialRadiusPower_add
    {n : ℕ} (j : ℕ) (f g : CliffordPolynomial n) :
    polynomialRadiusPower j (f + g) =
      polynomialRadiusPower j f + polynomialRadiusPower j g := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [polynomialRadiusPower_succ, polynomialRadiusPower_succ,
        polynomialRadiusPower_succ, ih]
      change polynomialRadiusSqLinearMap
          (polynomialRadiusPower j f + polynomialRadiusPower j g) = _
      rw [map_add]
      rfl

/-- Applying a radial power after one squared-radius multiplication is the
next radial power. -/
private theorem polynomialRadiusPower_radiusSq
    {n : ℕ} (j : ℕ) (f : CliffordPolynomial n) :
    polynomialRadiusPower j (polynomialRadiusSq f) =
      polynomialRadiusPower (j + 1) f := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [polynomialRadiusPower_succ, polynomialRadiusPower_succ, ih]

/-- The recursive remainder chain obtained by repeatedly removing the
harmonic projection of the current homogeneous remainder. -/
def homogeneousHarmonicFischerRemainderChain
    (n d : ℕ) : ℕ → CliffordPolynomial n → CliffordPolynomial n
  | 0, f => f
  | j + 1, f =>
      homogeneousHarmonicProjectionRemainder n (d - 2 * j)
        (homogeneousHarmonicFischerRemainderChain n d j f)

/-- The `j`th harmonic component extracted from the recursive remainder
chain. -/
def homogeneousHarmonicFischerComponent
    (n d j : ℕ) (f : CliffordPolynomial n) : CliffordPolynomial n :=
  homogeneousHarmonicProjection n (d - 2 * j)
    (homogeneousHarmonicFischerRemainderChain n d j f)

/-- Defining equation of `homogeneousHarmonicFischerRemainderChain` at `0`; true by
`rfl`. -/
@[simp]
theorem homogeneousHarmonicFischerRemainderChain_zero
    (n d : ℕ) (f : CliffordPolynomial n) :
    homogeneousHarmonicFischerRemainderChain n d 0 f = f :=
  rfl

/-- Defining equation of `homogeneousHarmonicFischerRemainderChain` at a successor; true by
`rfl`. -/
@[simp]
theorem homogeneousHarmonicFischerRemainderChain_succ
    (n d j : ℕ) (f : CliffordPolynomial n) :
    homogeneousHarmonicFischerRemainderChain n d (j + 1) f =
      homogeneousHarmonicProjectionRemainder n (d - 2 * j)
        (homogeneousHarmonicFischerRemainderChain n d j f) :=
  rfl

/-- Each stage of the remainder chain is the sum of its harmonic component
and one squared-radius multiple of the next remainder. -/
private theorem homogeneousHarmonicFischerRemainderChain_eq_component_add_radiusSq
    {n d : ℕ} (j : ℕ) (f : CliffordPolynomial n) :
    homogeneousHarmonicFischerRemainderChain n d j f =
      homogeneousHarmonicFischerComponent n d j f +
        polynomialRadiusSq
          (homogeneousHarmonicFischerRemainderChain n d (j + 1) f) := by
  unfold homogeneousHarmonicFischerComponent
  rw [homogeneousHarmonicFischerRemainderChain_succ]
  exact homogeneous_eq_harmonicProjection_add_radiusSq_remainder
    (homogeneousHarmonicFischerRemainderChain n d j f)

/-- The `j`th recursive remainder has homogeneous degree `d - 2j` whenever
that degree has not yet passed below zero. -/
private theorem homogeneousHarmonicFischerRemainderChain_mem_homogeneous
    {n d j : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d)
    (hj : 2 * j ≤ d) :
    homogeneousHarmonicFischerRemainderChain n d j f ∈
      homogeneousCliffordSubmodule n (d - 2 * j) := by
  induction j with
  | zero => simpa using hf
  | succ j ih =>
      have hj' : 2 * j ≤ d := by omega
      have hCurrent :
          homogeneousHarmonicFischerRemainderChain n d j f ∈
            homogeneousCliffordSubmodule n (d - 2 * j) :=
        ih hj'
      have hDegree :
          d - 2 * j = (d - 2 * (j + 1)) + 2 := by
        omega
      change
        homogeneousHarmonicProjectionRemainder n (d - 2 * j)
            (homogeneousHarmonicFischerRemainderChain n d j f) ∈
          homogeneousCliffordSubmodule n (d - 2 * (j + 1))
      rw [hDegree]
      apply homogeneousHarmonicProjectionRemainder_mem_homogeneous
      rw [← hDegree]
      exact hCurrent

/-- Every extracted Fischer component is harmonic and has the expected
homogeneous degree. -/
private theorem homogeneousHarmonicFischerComponent_mem_harmonic
    {n d j : ℕ} (hn : 0 < n) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d)
    (hj : 2 * j ≤ d) :
    homogeneousHarmonicFischerComponent n d j f ∈
      homogeneousHarmonicSubmodule n (d - 2 * j) := by
  have hRem :
      homogeneousHarmonicFischerRemainderChain n d j f ∈
        homogeneousCliffordSubmodule n (d - 2 * j) :=
    homogeneousHarmonicFischerRemainderChain_mem_homogeneous hf hj
  apply (mem_homogeneousHarmonicSubmodule _).mpr
  constructor
  · exact homogeneousHarmonicProjection_mem_homogeneous hRem
  · exact homogeneousHarmonicProjection_harmonic hn hRem

/-- Partial reconstruction after `m` harmonic components, with the remaining
error represented by the `m`th radial power of the recursive remainder. -/
private theorem homogeneousHarmonicFischer_partial_reconstruction
    {n d : ℕ} (m : ℕ) (f : CliffordPolynomial n) :
    f =
      Finset.sum (Finset.range m)
        (fun j => polynomialRadiusPower j
          (homogeneousHarmonicFischerComponent n d j f)) +
      polynomialRadiusPower m
        (homogeneousHarmonicFischerRemainderChain n d m f) := by
  induction m with
  | zero =>
      simp [homogeneousHarmonicFischerRemainderChain]
  | succ m ih =>
      calc
        f =
            Finset.sum (Finset.range m)
                (fun j => polynomialRadiusPower j
                  (homogeneousHarmonicFischerComponent n d j f)) +
              polynomialRadiusPower m
                (homogeneousHarmonicFischerRemainderChain n d m f) := ih
        _ =
            Finset.sum (Finset.range m)
                (fun j => polynomialRadiusPower j
                  (homogeneousHarmonicFischerComponent n d j f)) +
              polynomialRadiusPower m
                (homogeneousHarmonicFischerComponent n d m f +
                  polynomialRadiusSq
                    (homogeneousHarmonicFischerRemainderChain n d (m + 1) f)) := by
              rw [homogeneousHarmonicFischerRemainderChain_eq_component_add_radiusSq]
        _ =
            Finset.sum (Finset.range m)
                (fun j => polynomialRadiusPower j
                  (homogeneousHarmonicFischerComponent n d j f)) +
              (polynomialRadiusPower m
                  (homogeneousHarmonicFischerComponent n d m f) +
                polynomialRadiusPower (m + 1)
                  (homogeneousHarmonicFischerRemainderChain n d (m + 1) f)) := by
              rw [polynomialRadiusPower_add, polynomialRadiusPower_radiusSq]
        _ =
            Finset.sum (Finset.range (m + 1))
                (fun j => polynomialRadiusPower j
                  (homogeneousHarmonicFischerComponent n d j f)) +
              polynomialRadiusPower (m + 1)
                (homogeneousHarmonicFischerRemainderChain n d (m + 1) f) := by
              rw [Finset.sum_range_succ]
              abel

/-- After `d/2 + 1` stages the recursive remainder vanishes, since the last
residual degree is either zero or one. -/
private theorem homogeneousHarmonicFischerRemainderChain_terminal_eq_zero
    {n d : ℕ} (f : CliffordPolynomial n) :
    homogeneousHarmonicFischerRemainderChain n d (d / 2 + 1) f = 0 := by
  rw [homogeneousHarmonicFischerRemainderChain_succ]
  unfold homogeneousHarmonicProjectionRemainder
  unfold homogeneousHarmonicProjectionTail
  have hmod : d % 2 < 2 := Nat.mod_lt d (by omega)
  have hsplit := Nat.mod_add_div d 2
  have hlow : (d - 2 * (d / 2)) / 2 = 0 := by
    omega
  rw [hlow]
  simp

/-- The finite reconstruction identity `f = ∑ j < d/2 + 1, |x|^(2j) Hⱼ f` for the
recursive harmonic Fischer components. This is a purely formal telescoping identity:
it holds for every `f` and every `d`, with no positivity, dimension or homogeneity
hypothesis, because the recursion terminates after `d / 2 + 1` stages. The analytic
content — that for homogeneous `f` of degree `d` the component `Hⱼ f` is harmonic of
degree `d - 2j`, so that this is the Fischer decomposition
`P_d = H_d + |x|² H_{d-2} + |x|⁴ H_{d-4} + ...` — is the separate statement
`homogeneousHarmonicFischer_reconstruction_components`. -/
theorem homogeneousHarmonicFischer_reconstruction
    {n d : ℕ} (f : CliffordPolynomial n) :
    f =
      Finset.sum (Finset.range (d / 2 + 1))
        (fun j => polynomialRadiusPower j
          (homogeneousHarmonicFischerComponent n d j f)) := by
  have hPartial :=
    homogeneousHarmonicFischer_partial_reconstruction (d := d) (d / 2 + 1) f
  rw [homogeneousHarmonicFischerRemainderChain_terminal_eq_zero,
    polynomialRadiusPower_zero_value, add_zero] at hPartial
  exact hPartial

/-- For a degree-`d` homogeneous input, every component appearing in the
finite reconstruction lies in the harmonic space of degree `d - 2j`. -/
theorem homogeneousHarmonicFischer_reconstruction_components
    {n d : ℕ} (hn : 0 < n) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) :
    ∀ j ∈ Finset.range (d / 2 + 1),
      homogeneousHarmonicFischerComponent n d j f ∈
        homogeneousHarmonicSubmodule n (d - 2 * j) := by
  intro j hj
  have hj' : j < d / 2 + 1 := Finset.mem_range.mp hj
  have hmod : d % 2 < 2 := Nat.mod_lt d (by omega)
  have hsplit := Nat.mod_add_div d 2
  have hbound : 2 * j ≤ d := by
    omega
  exact homogeneousHarmonicFischerComponent_mem_harmonic hn hf hbound

end CliffordAnalysis
