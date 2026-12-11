/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.HarmonicProjection

/-!
# Harmonic/radial splitting of a homogeneous piece

Every homogeneous Clifford polynomial is the sum of its harmonic projection and a
radial multiple of a lower homogeneous piece.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

open ClassicalAnalysis

/-! ### Harmonic/radial splitting of a homogeneous piece -/

/-- The tail summand obtained after factoring one squared-radius operator out
of the `(j+1)`st harmonic-projection term. -/
def harmonicProjectionTailTerm
    (n d j : ℕ) (f : CliffordPolynomial n) : CliffordPolynomial n :=
  harmonicProjectionCoefficient n d (j + 1) •
    polynomialRadiusPower j (polynomialLaplacianPower (j + 1) f)

/-- The positive-index part of the harmonic projector after one factor of
`|x|²` has been removed. -/
def homogeneousHarmonicProjectionTail
    (n d : ℕ) (f : CliffordPolynomial n) : CliffordPolynomial n :=
  Finset.sum (Finset.range (d / 2))
    (fun j => harmonicProjectionTailTerm n d j f)

/-- The `(j+1)`st projector term factors through one multiplication by the
squared Euclidean radius. -/
private theorem harmonicProjectionTerm_succ_eq_radiusSq_tailTerm
    {n d : ℕ} (j : ℕ) (f : CliffordPolynomial n) :
    harmonicProjectionTerm n d (j + 1) f =
      polynomialRadiusSq (harmonicProjectionTailTerm n d j f) := by
  unfold harmonicProjectionTerm harmonicProjectionTailTerm
  rw [polynomialRadiusPower_succ]
  change
    harmonicProjectionCoefficient n d (j + 1) •
        polynomialRadiusSqLinearMap
          (polynomialRadiusPower j (polynomialLaplacianPower (j + 1) f)) =
      polynomialRadiusSqLinearMap
        (harmonicProjectionCoefficient n d (j + 1) •
          polynomialRadiusPower j (polynomialLaplacianPower (j + 1) f))
  rw [map_smul]

/-- A finite initial segment of the harmonic projector is its zeroth term
plus a squared-radius multiple of the corresponding tail. -/
private theorem harmonicProjection_partialSum_eq_add_radiusSq_tail
    {n d : ℕ} (m : ℕ) (f : CliffordPolynomial n) :
    Finset.sum (Finset.range (m + 1))
        (fun j => harmonicProjectionTerm n d j f) =
      f + polynomialRadiusSq
        (Finset.sum (Finset.range m)
          (fun j => harmonicProjectionTailTerm n d j f)) := by
  induction m with
  | zero =>
      simp [polynomialRadiusSq]
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ,
        harmonicProjectionTerm_succ_eq_radiusSq_tailTerm]
      change
        (f + polynomialRadiusSqLinearMap
            (Finset.sum (Finset.range m)
              (fun j => harmonicProjectionTailTerm n d j f))) +
            polynomialRadiusSqLinearMap
              (harmonicProjectionTailTerm n d m f) =
          f + polynomialRadiusSqLinearMap
            (Finset.sum (Finset.range m)
                (fun j => harmonicProjectionTailTerm n d j f) +
              harmonicProjectionTailTerm n d m f)
      rw [map_add]
      abel

/-- The finite harmonic projector differs from the original polynomial by a
single squared-radius multiple. -/
private theorem homogeneousHarmonicProjection_eq_add_radiusSq_tail
    {n d : ℕ} (f : CliffordPolynomial n) :
    homogeneousHarmonicProjection n d f =
      f + polynomialRadiusSq (homogeneousHarmonicProjectionTail n d f) := by
  unfold homogeneousHarmonicProjection homogeneousHarmonicProjectionTail
  exact harmonicProjection_partialSum_eq_add_radiusSq_tail (d / 2) f

/-- The radial remainder in the harmonic projection decomposition. -/
def homogeneousHarmonicProjectionRemainder
    (n d : ℕ) (f : CliffordPolynomial n) : CliffordPolynomial n :=
  -homogeneousHarmonicProjectionTail n d f

/-- The defining decomposition identity for the finite harmonic projector. -/
theorem homogeneous_eq_harmonicProjection_add_radiusSq_remainder
    {n d : ℕ} (f : CliffordPolynomial n) :
    f = homogeneousHarmonicProjection n d f +
      polynomialRadiusSq (homogeneousHarmonicProjectionRemainder n d f) := by
  rw [homogeneousHarmonicProjection_eq_add_radiusSq_tail]
  unfold homogeneousHarmonicProjectionRemainder
  have hneg :
      polynomialRadiusSq (-homogeneousHarmonicProjectionTail n d f) =
        -polynomialRadiusSq (homogeneousHarmonicProjectionTail n d f) := by
    change polynomialRadiusSqLinearMap
        (-homogeneousHarmonicProjectionTail n d f) =
      -polynomialRadiusSqLinearMap
        (homogeneousHarmonicProjectionTail n d f)
    rw [map_neg]
  rw [hneg]
  abel

/-- Every positive Laplacian power vanishes on a harmonic polynomial. -/
private theorem polynomialLaplacianPower_succ_eq_zero_of_harmonic
    {n : ℕ} (j : ℕ) {f : CliffordPolynomial n}
    (hf : PolynomialHarmonic f) :
    polynomialLaplacianPower (j + 1) f = 0 := by
  induction j with
  | zero =>
      simpa [PolynomialHarmonic] using hf
  | succ j ih =>
      rw [polynomialLaplacianPower_succ, ih]
      calc
        polynomialLaplacian (0 : CliffordPolynomial n) =
            polynomialLaplacianLinearMap 0 := by
              exact (polynomialLaplacianLinearMap_apply 0).symm
        _ = 0 := by
          rw [map_zero]

/-- The harmonic projector fixes harmonic inputs. -/
theorem homogeneousHarmonicProjection_eq_self_of_harmonic
    {n d : ℕ} {f : CliffordPolynomial n}
    (hf : PolynomialHarmonic f) :
    homogeneousHarmonicProjection n d f = f := by
  rw [homogeneousHarmonicProjection_eq_add_radiusSq_tail]
  have htail : homogeneousHarmonicProjectionTail n d f = 0 := by
    unfold homogeneousHarmonicProjectionTail
    apply Finset.sum_eq_zero
    intro j hj
    unfold harmonicProjectionTailTerm
    rw [polynomialLaplacianPower_succ_eq_zero_of_harmonic j hf,
      polynomialRadiusPower_zero_value, smul_zero]
  rw [htail]
  change f + polynomialRadiusSqLinearMap 0 = f
  rw [map_zero, add_zero]

/-- Each tail summand for a degree-`d+2` homogeneous polynomial has degree
`d`. -/
private theorem harmonicProjectionTailTerm_mem_homogeneous
    {n d j : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n (d + 2))
    (hj : j < (d + 2) / 2) :
    harmonicProjectionTailTerm n (d + 2) j f ∈
      homogeneousCliffordSubmodule n d := by
  have hLaplacian :=
    polynomialLaplacianPower_mem_homogeneous (j + 1) hf
  have hRadial :=
    polynomialRadiusPower_mem_homogeneous j hLaplacian
  have hmod : (d + 2) % 2 < 2 := Nat.mod_lt (d + 2) (by omega)
  have hsplit := Nat.mod_add_div (d + 2) 2
  have hbound : 2 * (j + 1) ≤ d + 2 := by
    omega
  have hDegree :
      (d + 2 - 2 * (j + 1)) + 2 * j = d := by
    omega
  have hRadial' :
      polynomialRadiusPower j (polynomialLaplacianPower (j + 1) f) ∈
        homogeneousCliffordSubmodule n d := by
    simpa only [hDegree] using hRadial
  change
    harmonicProjectionCoefficient n (d + 2) (j + 1) •
        polynomialRadiusPower j (polynomialLaplacianPower (j + 1) f) ∈
      (homogeneousCliffordSubmodule n d).restrictScalars ℝ
  exact
    ((homogeneousCliffordSubmodule n d).restrictScalars ℝ).smul_mem
      (harmonicProjectionCoefficient n (d + 2) (j + 1)) hRadial'

/-- The factored projector tail lowers homogeneous degree by exactly two. -/
private theorem homogeneousHarmonicProjectionTail_mem_homogeneous
    {n d : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n (d + 2)) :
    homogeneousHarmonicProjectionTail n (d + 2) f ∈
      homogeneousCliffordSubmodule n d := by
  unfold homogeneousHarmonicProjectionTail
  apply Submodule.sum_mem
  intro j hj
  exact harmonicProjectionTailTerm_mem_homogeneous hf (Finset.mem_range.mp hj)

/-- The radial remainder lowers homogeneous degree by exactly two. -/
theorem homogeneousHarmonicProjectionRemainder_mem_homogeneous
    {n d : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n (d + 2)) :
    homogeneousHarmonicProjectionRemainder n (d + 2) f ∈
      homogeneousCliffordSubmodule n d := by
  unfold homogeneousHarmonicProjectionRemainder
  exact (homogeneousCliffordSubmodule n d).neg_mem
    (homogeneousHarmonicProjectionTail_mem_homogeneous hf)

/-- Every degree-`d+2` homogeneous Clifford polynomial splits into a harmonic
piece of the same degree plus `|x|²` times a degree-`d` homogeneous polynomial. -/
theorem homogeneous_exists_harmonic_add_radiusSq
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n (d + 2)) :
    ∃ h : HomogeneousHarmonicPolynomial n (d + 2),
      ∃ q : HomogeneousCliffordPolynomial n d,
        f.1 = h.1 + polynomialRadiusSq q.1 := by
  have hhHom :
      homogeneousHarmonicProjection n (d + 2) f.1 ∈
        homogeneousCliffordSubmodule n (d + 2) :=
    homogeneousHarmonicProjection_mem_homogeneous f.2
  have hhHarm :
      PolynomialHarmonic (homogeneousHarmonicProjection n (d + 2) f.1) :=
    homogeneousHarmonicProjection_harmonic hn f.2
  let h : HomogeneousHarmonicPolynomial n (d + 2) :=
    ⟨homogeneousHarmonicProjection n (d + 2) f.1,
      (mem_homogeneousHarmonicSubmodule _).mpr ⟨hhHom, hhHarm⟩⟩
  have hqHom :
      homogeneousHarmonicProjectionRemainder n (d + 2) f.1 ∈
        homogeneousCliffordSubmodule n d :=
    homogeneousHarmonicProjectionRemainder_mem_homogeneous f.2
  let q : HomogeneousCliffordPolynomial n d :=
    ⟨homogeneousHarmonicProjectionRemainder n (d + 2) f.1, hqHom⟩
  refine ⟨h, q, ?_⟩
  exact homogeneous_eq_harmonicProjection_add_radiusSq_remainder f.1

end CliffordAnalysis
