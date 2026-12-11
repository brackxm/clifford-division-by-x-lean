/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.Laplacian

/-!
# Iterated radial multiplication and iterated Laplacians

Powers of radial multiplication and of the Laplacian, their homogeneous degree
bookkeeping, and the vanishing of a high enough Laplacian power on a fixed
homogeneous degree.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-- Iterated multiplication by the squared Euclidean radius. -/
def polynomialRadiusPower {n : ℕ} :
    ℕ → CliffordPolynomial n → CliffordPolynomial n
  | 0, f => f
  | j + 1, f => polynomialRadiusSq (polynomialRadiusPower j f)

/-- Defining equation of `polynomialRadiusPower` at `0`; true by `rfl`. -/
@[simp]
theorem polynomialRadiusPower_zero
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialRadiusPower 0 f = f :=
  rfl

/-- Defining equation of `polynomialRadiusPower` at a successor; true by `rfl`. -/
@[simp]
theorem polynomialRadiusPower_succ
    {n : ℕ} (j : ℕ) (f : CliffordPolynomial n) :
    polynomialRadiusPower (j + 1) f =
      polynomialRadiusSq (polynomialRadiusPower j f) :=
  rfl

/-- Every radial power sends the zero polynomial to zero. -/
@[simp]
theorem polynomialRadiusPower_zero_value
    {n : ℕ} (j : ℕ) :
    polynomialRadiusPower j (0 : CliffordPolynomial n) = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [polynomialRadiusPower_succ, ih]
      change polynomialRadiusSqLinearMap 0 = 0
      rw [map_zero]

/-- The `j`th radial power raises homogeneous degree by `2j`. -/
theorem polynomialRadiusPower_mem_homogeneous
    {n d : ℕ} (j : ℕ) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) :
    polynomialRadiusPower j f ∈
      homogeneousCliffordSubmodule n (d + 2 * j) := by
  induction j with
  | zero =>
      simpa using hf
  | succ j ih =>
      rw [polynomialRadiusPower_succ]
      simpa [Nat.mul_succ, Nat.add_assoc] using
        polynomialRadiusSq_mem_homogeneous ih

/-- Iterated application of the polynomial Laplacian. -/
def polynomialLaplacianPower {n : ℕ} :
    ℕ → CliffordPolynomial n → CliffordPolynomial n
  | 0, f => f
  | j + 1, f => polynomialLaplacian (polynomialLaplacianPower j f)

/-- Defining equation of `polynomialLaplacianPower` at `0`; true by `rfl`. -/
@[simp]
theorem polynomialLaplacianPower_zero
    {n : ℕ} (f : CliffordPolynomial n) :
    polynomialLaplacianPower 0 f = f :=
  rfl

/-- Defining equation of `polynomialLaplacianPower` at a successor; true by `rfl`. -/
@[simp]
theorem polynomialLaplacianPower_succ
    {n : ℕ} (j : ℕ) (f : CliffordPolynomial n) :
    polynomialLaplacianPower (j + 1) f =
      polynomialLaplacian (polynomialLaplacianPower j f) :=
  rfl

/-- The `j`th Laplacian power lowers homogeneous degree by `2j`. -/
theorem polynomialLaplacianPower_mem_homogeneous
    {n d : ℕ} (j : ℕ) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) :
    polynomialLaplacianPower j f ∈
      homogeneousCliffordSubmodule n (d - 2 * j) := by
  induction j with
  | zero =>
      simpa using hf
  | succ j ih =>
      rw [polynomialLaplacianPower_succ]
      simpa [Nat.mul_succ, Nat.sub_sub] using
        polynomialLaplacian_mem_homogeneous ih

/-- The polynomial Laplacian vanishes on homogeneous pieces of degree below two. -/
theorem polynomialLaplacian_eq_zero_of_mem_degree_lt_two
    {n d : ℕ} {f : CliffordPolynomial n} (hd : d < 2)
    (hf : f ∈ homogeneousCliffordSubmodule n d) :
    polynomialLaplacian f = 0 := by
  rw [polynomialLaplacian_eq_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hDerivative :
      polynomialPartialDerivative i f ∈
        homogeneousCliffordSubmodule n (d - 1) :=
    polynomialPartialDerivative_mem_homogeneous i hf
  have hDegree : d - 1 = 0 := by
    omega
  exact polynomialPartialDerivative_eq_zero_of_mem_homogeneous_zero i
    (by simpa [hDegree] using hDerivative)

/-- More than half the homogeneous degree many Laplacians annihilate the
polynomial. This is the terminal vanishing needed by the finite harmonic
projector. -/
theorem polynomialLaplacianPower_half_add_one_eq_zero
    {n d : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) :
    polynomialLaplacianPower (d / 2 + 1) f = 0 := by
  rw [polynomialLaplacianPower_succ]
  have hHom :
      polynomialLaplacianPower (d / 2) f ∈
        homogeneousCliffordSubmodule n (d - 2 * (d / 2)) :=
    polynomialLaplacianPower_mem_homogeneous (d / 2) hf
  have hmod : d % 2 < 2 := Nat.mod_lt d (by omega)
  have hsplit := Nat.mod_add_div d 2
  have hlt : d - 2 * (d / 2) < 2 := by
    omega
  exact polynomialLaplacian_eq_zero_of_mem_degree_lt_two hlt hHom

/-- The general iterated radial-Laplacian commutation formula on a homogeneous
polynomial. The harmonic formula is obtained by setting `Δ f = 0`. -/
theorem polynomialLaplacian_radiusPower_succ_of_homogeneous
    {n d : ℕ} (j : ℕ) {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n d) :
    polynomialLaplacian (polynomialRadiusPower (j + 1) f) =
      polynomialRadiusPower (j + 1) (polynomialLaplacian f) +
        (2 * (j + 1) * (2 * d + n + 2 * j)) •
          polynomialRadiusPower j f := by
  induction j with
  | zero =>
      change
        polynomialLaplacian (polynomialRadiusSq f) =
          polynomialRadiusSq (polynomialLaplacian f) +
            (2 * (0 + 1) * (2 * d + n + 2 * 0)) • f
      rw [polynomialLaplacian_radiusSq_of_homogeneous hf]
      have hCoefficient :
          2 * (2 * d + n) =
            2 * (0 + 1) * (2 * d + n + 2 * 0) := by
        omega
      rw [← mul_nsmul', hCoefficient]
  | succ j ih =>
      have hDegree :
          polynomialRadiusPower (j + 1) f ∈
            homogeneousCliffordSubmodule n (d + 2 * (j + 1)) :=
        polynomialRadiusPower_mem_homogeneous (j + 1) hf
      change
        polynomialLaplacian
            (polynomialRadiusSq (polynomialRadiusPower (j + 1) f)) =
          polynomialRadiusSq
              (polynomialRadiusPower (j + 1) (polynomialLaplacian f)) +
            (2 * (j + 1 + 1) * (2 * d + n + 2 * (j + 1))) •
              polynomialRadiusPower (j + 1) f
      rw [polynomialLaplacian_radiusSq_of_homogeneous hDegree, ih]
      change
        polynomialRadiusSqLinearMap
              (polynomialRadiusPower (j + 1) (polynomialLaplacian f) +
                (2 * (j + 1) * (2 * d + n + 2 * j)) •
                  polynomialRadiusPower j f) +
            2 •
              ((2 * (d + 2 * (j + 1)) + n) •
                polynomialRadiusPower (j + 1) f) =
          polynomialRadiusSq
              (polynomialRadiusPower (j + 1) (polynomialLaplacian f)) +
            (2 * (j + 1 + 1) * (2 * d + n + 2 * (j + 1))) •
              polynomialRadiusPower (j + 1) f
      rw [map_add, map_nsmul]
      change
        polynomialRadiusSq
              (polynomialRadiusPower (j + 1) (polynomialLaplacian f)) +
            (2 * (j + 1) * (2 * d + n + 2 * j)) •
              polynomialRadiusPower (j + 1) f +
            2 •
              ((2 * (d + 2 * (j + 1)) + n) •
                polynomialRadiusPower (j + 1) f) =
          polynomialRadiusSq
              (polynomialRadiusPower (j + 1) (polynomialLaplacian f)) +
            (2 * (j + 1 + 1) * (2 * d + n + 2 * (j + 1))) •
              polynomialRadiusPower (j + 1) f
      rw [add_assoc, ← mul_nsmul', ← add_nsmul]
      have hCoefficient :
          2 * (j + 1) * (2 * d + n + 2 * j) +
              2 * (2 * (d + 2 * (j + 1)) + n) =
            2 * (j + 1 + 1) * (2 * d + n + 2 * (j + 1)) := by
        ring
      rw [hCoefficient]

end CliffordAnalysis
