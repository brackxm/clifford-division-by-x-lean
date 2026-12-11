/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.FischerHarmonic

/-!
# Uniqueness of the iterated harmonic Fischer decomposition

The harmonic Fischer expansion of a homogeneous Clifford polynomial is unique,
component by component.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-! ### Uniqueness of the iterated harmonic Fischer decomposition -/

/-- The one-step harmonic/radial splitting is unique. -/
private theorem homogeneousHarmonic_add_radiusSq_unique
    {n d : ℕ} (hn : 0 < n)
    {h h' q q' : CliffordPolynomial n}
    (hh : h ∈ homogeneousHarmonicSubmodule n (d + 2))
    (hh' : h' ∈ homogeneousHarmonicSubmodule n (d + 2))
    (hq : q ∈ homogeneousCliffordSubmodule n d)
    (hq' : q' ∈ homogeneousCliffordSubmodule n d)
    (heq : h + polynomialRadiusSq q =
      h' + polynomialRadiusSq q') :
    h = h' ∧ q = q' := by
  have hdiff : polynomialRadiusSq (q' - q) = h - h' :=
    (map_sub polynomialRadiusSqLinearMap q' q).trans
      (sub_eq_sub_iff_add_eq_add.2 (heq.trans (add_comm _ _)).symm)
  have hqq' : q = q' := (sub_eq_zero.mp (eq_zero_of_radiusSq_harmonic hn
    (Submodule.sub_mem _ hq' hq) (hdiff ▸ ((mem_homogeneousHarmonicSubmodule _).mp
      (Submodule.sub_mem _ hh hh')).2))).symm
  subst hqq'
  exact ⟨add_right_cancel heq, rfl⟩

/-- The tail of a candidate harmonic Fischer expansion after factoring out
one squared-radius multiplication from every positive-index term. -/
private def homogeneousHarmonicFischerExpansionTail
    {n : ℕ} (h : ℕ → CliffordPolynomial n) (m : ℕ) : CliffordPolynomial n :=
  Finset.sum (Finset.range m)
    (fun j => polynomialRadiusPower j (h (j + 1)))

/-- A finite harmonic Fischer sum separates into its degree-`d` head and one
squared-radius multiple of the shifted tail. -/
private theorem homogeneousHarmonicFischer_sum_eq_head_add_radiusSq_tail
    {n : ℕ} (h : ℕ → CliffordPolynomial n) (m : ℕ) :
    Finset.sum (Finset.range (m + 1))
        (fun j => polynomialRadiusPower j (h j)) =
      h 0 + polynomialRadiusSq
        (homogeneousHarmonicFischerExpansionTail h m) := by
  induction m with
  | zero => simp [homogeneousHarmonicFischerExpansionTail, polynomialRadiusSq]
  | succ m ih =>
      rw [Finset.sum_range_succ, ih, homogeneousHarmonicFischerExpansionTail,
        homogeneousHarmonicFischerExpansionTail, Finset.sum_range_succ, add_assoc]
      exact congrArg (h 0 + ·) (map_add polynomialRadiusSqLinearMap _ _).symm

/-- The shifted tail of a valid degree-`d` harmonic Fischer family is
homogeneous of degree `d-2`. -/
private theorem homogeneousHarmonicFischerExpansionTail_mem_homogeneous
    {n d : ℕ} (hd : 2 ≤ d) {h : ℕ → CliffordPolynomial n}
    (hh : ∀ j ∈ Finset.range (d / 2 + 1),
      h j ∈ homogeneousHarmonicSubmodule n (d - 2 * j)) :
    homogeneousHarmonicFischerExpansionTail h (d / 2) ∈
      homogeneousCliffordSubmodule n (d - 2) := by
  refine Submodule.sum_mem _ fun j hj => ?_
  have hj := Finset.mem_range.mp hj
  have := polynomialRadiusPower_mem_homogeneous j
    ((mem_homogeneousHarmonicSubmodule _).mp (hh (j + 1) (Finset.mem_range.mpr (by omega)))).1
  rwa [show d - 2 * (j + 1) + 2 * j = d - 2 by omega] at this

/-- Any two harmonic Fischer expansions of the same degree are equal
term-by-term. -/
theorem homogeneousHarmonicFischer_expansion_unique
    {n d : ℕ} (hn : 0 < n)
    {h h' : ℕ → CliffordPolynomial n}
    (hh : ∀ j ∈ Finset.range (d / 2 + 1),
      h j ∈ homogeneousHarmonicSubmodule n (d - 2 * j))
    (hh' : ∀ j ∈ Finset.range (d / 2 + 1),
      h' j ∈ homogeneousHarmonicSubmodule n (d - 2 * j))
    (heq :
      Finset.sum (Finset.range (d / 2 + 1))
          (fun j => polynomialRadiusPower j (h j)) =
        Finset.sum (Finset.range (d / 2 + 1))
          (fun j => polynomialRadiusPower j (h' j))) :
    ∀ j ∈ Finset.range (d / 2 + 1), h j = h' j := by
  induction d using Nat.strong_induction_on generalizing h h' with
  | ind d ih =>
    rcases lt_or_ge d 2 with hd | hd
    · rw [Nat.div_eq_of_lt hd] at heq ⊢
      intro j hj
      obtain rfl : j = 0 := by simpa using hj
      simpa using heq
    have hlen : (d - 2) / 2 + 1 = d / 2 := by omega
    have hhead : ∀ {g : ℕ → CliffordPolynomial n},
        (∀ j ∈ Finset.range (d / 2 + 1), g j ∈ homogeneousHarmonicSubmodule n (d - 2 * j)) →
          g 0 ∈ homogeneousHarmonicSubmodule n (d - 2 + 2) := fun hg => by
      simpa [show d - 2 + 2 = d by omega] using hg 0 (by simp)
    have hshift : ∀ {g : ℕ → CliffordPolynomial n},
        (∀ j ∈ Finset.range (d / 2 + 1), g j ∈ homogeneousHarmonicSubmodule n (d - 2 * j)) →
          ∀ j ∈ Finset.range ((d - 2) / 2 + 1),
            g (j + 1) ∈ homogeneousHarmonicSubmodule n (d - 2 - 2 * j) := fun hg j hj => by
      have hj := Finset.mem_range.mp hj
      simpa [show d - 2 * (j + 1) = d - 2 - 2 * j by omega] using
        hg (j + 1) (Finset.mem_range.mpr (by omega))
    rw [homogeneousHarmonicFischer_sum_eq_head_add_radiusSq_tail,
      homogeneousHarmonicFischer_sum_eq_head_add_radiusSq_tail] at heq
    obtain ⟨h0, htail⟩ := homogeneousHarmonic_add_radiusSq_unique hn (hhead hh) (hhead hh')
      (homogeneousHarmonicFischerExpansionTail_mem_homogeneous hd hh)
      (homogeneousHarmonicFischerExpansionTail_mem_homogeneous hd hh') heq
    have hrec := ih (d - 2) (by omega) (hshift hh) (hshift hh')
      (by simpa only [homogeneousHarmonicFischerExpansionTail, hlen] using htail)
    rintro (_ | j) hj
    · exact h0
    · exact hrec j (Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))

/-- The Dirac image of a degree-`k + 1` harmonic polynomial is degree-`k`
monogenic. -/
theorem polynomialDirac_mem_homogeneousMonogenic_of_harmonic
    {n k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousHarmonicSubmodule n (k + 1)) :
    polynomialDirac f ∈ homogeneousMonogenicSubmodule n k := by
  have hf' := (mem_homogeneousHarmonicSubmodule f).mp hf
  refine (mem_homogeneousMonogenicSubmodule _).2
    ⟨by simpa using polynomialDirac_mem_homogeneous (k := k + 1) hf'.1, ?_⟩
  rw [PolynomialMonogenic, polynomialDirac_sq, hf'.2, neg_zero]

end CliffordAnalysis
