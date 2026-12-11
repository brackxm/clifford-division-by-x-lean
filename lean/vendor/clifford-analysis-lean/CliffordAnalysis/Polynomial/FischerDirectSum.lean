/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.MonogenicDimension

/-!
# The Clifford Fischer decomposition as an internal direct sum

`CliffordAnalysis.Polynomial.FischerClassical` and `…FischerClassicalUnique` prove that every
degree-`d` homogeneous Clifford polynomial is `∑_{s ≤ d} X^s M_{d-s}` with monogenic
coefficients, and that the coefficients are unique.  `…MonogenicDimension` turns that into a
linear equivalence with the *product* of the monogenic spaces and counts it.

Neither is the graded direct-sum statement

`P_d = ⨁_{s ≤ d} X^s · M_{d-s}`

as a decomposition into **submodules**, which the audits record as the still-open remainder of
`R7`: the one-step splitting `H_{k+1} = M_{k+1} ⊕ X M_k` is exposed, the fully graded sum is
not.  This file proves it in mathlib's spelling — the family is `iSupIndep` and its supremum is
the degree-`d` homogeneous piece — and is the Clifford counterpart of
`ClassicalAnalysis.PolynomialFischer.FischerDirectSum`.

## What is and is not proved

Proved: independence, the supremum, and unique representability
(`positionMonogenicPiece_sum_injective`).  Everything rests on the classical uniqueness theorem;
the product isomorphism of `MonogenicDimension` does not give independence by itself, because
independence is a statement about the images `X^s · M_{d-s}` *inside* the polynomial space.

Also proved: the `DirectSum.IsInternal` packaging (`cliffordFischer_isInternal`), stated inside
the subtype `↥(homogeneousCliffordSubmodule n d)` because mathlib's predicate wants a family with
supremum `⊤`; the generic transport is `ClassicalAnalysis.Algebra.InternalDirectSum`.

Orthogonality is not this file's business: `Polynomial/FischerInner.lean` supplies the
Clifford-valued Fischer form and proves the pieces pairwise orthogonal for it
(`cliffordFischerInner_positionMonogenicPiece_eq_zero_of_ne`), so the decomposition is an
orthogonal direct sum; here it is a direct sum of submodules and nothing more.

## Scalars

The pieces are **real** submodules, matching `homogeneousMonogenicSubmodule`, which is a
`Submodule ℝ` because `ker polynomialDiracLinearMap` is: the Dirac operator is only real-linear,
since it multiplies by the generators `eᵢ` on the left.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace CliffordAnalysis

open ClassicalAnalysis

/-- The `s`-th **position-monogenic piece** `X^s · M_{d-s}` of the degree-`d` homogeneous
Clifford polynomials: the image of the monogenic polynomials of degree `d - s` under the `s`-th
power of the position operator. -/
def positionMonogenicPiece (n d : ℕ) (s : Fin (d + 1)) :
    Submodule ℝ (CliffordPolynomial n) :=
  (homogeneousMonogenicSubmodule n (d - (s : ℕ))).map
    (polynomialPositionPowerLinearMap (s : ℕ))

/-- Membership in a position-monogenic piece: the elements are exactly the position powers of
monogenic polynomials of the complementary degree. -/
theorem mem_positionMonogenicPiece
    {n d : ℕ} {s : Fin (d + 1)} {f : CliffordPolynomial n} :
    f ∈ positionMonogenicPiece n d s ↔
      ∃ M ∈ homogeneousMonogenicSubmodule n (d - (s : ℕ)),
        polynomialPositionPower (s : ℕ) M = f := by
  simp [positionMonogenicPiece, Submodule.mem_map]

/-- Each position-monogenic piece consists of polynomials homogeneous of degree `d`. -/
theorem positionMonogenicPiece_le (n d : ℕ) (s : Fin (d + 1)) :
    positionMonogenicPiece n d s ≤
      (homogeneousCliffordSubmodule n d).restrictScalars ℝ := by
  intro f hf
  obtain ⟨M, hM, rfl⟩ := mem_positionMonogenicPiece.mp hf
  have hmem : M ∈ homogeneousCliffordSubmodule n (d - (s : ℕ)) :=
    ((mem_homogeneousMonogenicSubmodule M).mp hM).1
  have hpow := polynomialPositionPower_mem_homogeneous (s : ℕ) hmem
  rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.mp s.2)] at hpow

/-- **The pieces span.**  Every degree-`d` homogeneous Clifford polynomial is a sum of position
powers of monogenic polynomials; this is existence of the classical Fischer expansion. -/
theorem iSup_positionMonogenicPiece {n : ℕ} (hn : 0 < n) (d : ℕ) :
    ⨆ s, positionMonogenicPiece n d s =
      (homogeneousCliffordSubmodule n d).restrictScalars ℝ := by
  refine le_antisymm (iSup_le fun s => positionMonogenicPiece_le n d s) ?_
  intro f hf
  obtain ⟨M, hMmem, hMsum⟩ :=
    homogeneousCliffordFischer_classical_exists hn ⟨f, hf⟩
  rw [show f = ∑ s ∈ Finset.range (d + 1), polynomialPositionPower s (M s) from hMsum,
    ← Fin.sum_univ_eq_sum_range (fun s => polynomialPositionPower s (M s)) (d + 1)]
  refine Submodule.sum_mem _ fun s _ => Submodule.mem_iSup_of_mem s ?_
  exact mem_positionMonogenicPiece.mpr
    ⟨M (s : ℕ), hMmem (s : ℕ) (Finset.mem_range.mpr s.2), rfl⟩

/-- Extend a `Fin`-indexed family of monogenic coefficients to the raw function
`ℕ → CliffordPolynomial n` used by the Fischer uniqueness statement. -/
private def positionCoeffExtend {n d : ℕ} (M : Fin (d + 1) → CliffordPolynomial n) :
    ℕ → CliffordPolynomial n :=
  fun s => if h : s < d + 1 then M ⟨s, h⟩ else 0

/-- The extended family still lands in the monogenic submodules the Fischer uniqueness statement
asks for. -/
private theorem positionCoeffExtend_mem
    {n d : ℕ} {M : Fin (d + 1) → CliffordPolynomial n}
    (hM : ∀ s : Fin (d + 1), M s ∈ homogeneousMonogenicSubmodule n (d - (s : ℕ))) :
    ∀ s ∈ Finset.range (d + 1),
      positionCoeffExtend M s ∈ homogeneousMonogenicSubmodule n (d - s) := by
  intro s hs
  have h := Finset.mem_range.mp hs
  simp only [positionCoeffExtend, h, ↓reduceDIte]
  exact hM ⟨s, h⟩

/-- Extending changes no value inside the range, so the two shapes of the Fischer sum agree. -/
private theorem positionCoeffExtend_sum
    {n d : ℕ} (M : Fin (d + 1) → CliffordPolynomial n) :
    ∑ s ∈ Finset.range (d + 1), polynomialPositionPower s (positionCoeffExtend M s) =
      ∑ s : Fin (d + 1), polynomialPositionPower (s : ℕ) (M s) := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun s => polynomialPositionPower s (positionCoeffExtend M s)) (d + 1)]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  simp only [positionCoeffExtend, s.2, ↓reduceDIte, Fin.eta]

/-- Over a finite index the `DFinsupp` sum map is the plain sum of the underlying elements. -/
private theorem lsum_positionMonogenicPiece_eq_sum
    {n d : ℕ} (v : Π₀ s : Fin (d + 1), ↥(positionMonogenicPiece n d s)) :
    DFinsupp.lsum ℕ (fun s => (positionMonogenicPiece n d s).subtype) v =
      ∑ s : Fin (d + 1), ((v s : CliffordPolynomial n)) := by
  classical
  simp [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]

/-- **The pieces are independent.**  This is uniqueness of the classical Fischer expansion,
transported to the submodule family. -/
theorem positionMonogenicPiece_iSupIndep {n : ℕ} (hn : 0 < n) (d : ℕ) :
    iSupIndep (positionMonogenicPiece n d) := by
  classical
  refine iSupIndep_of_dfinsupp_lsum_injective _ ?_
  intro f g hfg
  choose Mf hMf hMf' using fun s : Fin (d + 1) => mem_positionMonogenicPiece.mp (f s).2
  choose Mg hMg hMg' using fun s : Fin (d + 1) => mem_positionMonogenicPiece.mp (g s).2
  have hsums :
      ∑ s ∈ Finset.range (d + 1), polynomialPositionPower s (positionCoeffExtend Mf s) =
        ∑ s ∈ Finset.range (d + 1), polynomialPositionPower s (positionCoeffExtend Mg s) := by
    rw [positionCoeffExtend_sum, positionCoeffExtend_sum]
    have hf : ∑ s : Fin (d + 1), polynomialPositionPower (s : ℕ) (Mf s) =
        ∑ s : Fin (d + 1), ((f s : CliffordPolynomial n)) :=
      Finset.sum_congr rfl fun s _ => hMf' s
    have hg : ∑ s : Fin (d + 1), polynomialPositionPower (s : ℕ) (Mg s) =
        ∑ s : Fin (d + 1), ((g s : CliffordPolynomial n)) :=
      Finset.sum_congr rfl fun s _ => hMg' s
    rw [hf, hg, ← lsum_positionMonogenicPiece_eq_sum f,
      ← lsum_positionMonogenicPiece_eq_sum g, hfg]
  have hcoef := homogeneousCliffordFischer_classical_unique hn
    (positionCoeffExtend_mem hMf) (positionCoeffExtend_mem hMg) hsums
  refine DFinsupp.ext fun s => Subtype.ext ?_
  have hs := hcoef (s : ℕ) (Finset.mem_range.mpr s.2)
  simp only [positionCoeffExtend, s.2, ↓reduceDIte, Fin.eta] at hs
  rw [← hMf' s, ← hMg' s, hs]

/-- **The classical Clifford Fischer decomposition as an internal direct sum.**  For `0 < n`
the degree-`d` homogeneous Clifford polynomials are the internal direct sum of the pieces
`X^s · M_{d-s}`: the pieces are independent and they span.

This is the graded statement `P_d = ⨁_s X^s M_{d-s}` that the audits record as the open
remainder of `R7`, the one-step splitting having been exposed earlier. -/
theorem cliffordFischer_internal_directSum {n : ℕ} (hn : 0 < n) (d : ℕ) :
    iSupIndep (positionMonogenicPiece n d) ∧
      ⨆ s, positionMonogenicPiece n d s =
        (homogeneousCliffordSubmodule n d).restrictScalars ℝ :=
  ⟨positionMonogenicPiece_iSupIndep hn d, iSup_positionMonogenicPiece hn d⟩

/-- **The same as `DirectSum.IsInternal`**, read inside the degree-`d` homogeneous subtype, which
is where mathlib's predicate lives.  The transport is
`directSum_isInternal_comap_subtype`. -/
theorem cliffordFischer_isInternal {n : ℕ} (hn : 0 < n) (d : ℕ) :
    DirectSum.IsInternal fun s : Fin (d + 1) =>
      (positionMonogenicPiece n d s).comap
        ((homogeneousCliffordSubmodule n d).restrictScalars ℝ).subtype :=
  directSum_isInternal_comap_subtype
    (positionMonogenicPiece_iSupIndep hn d) (iSup_positionMonogenicPiece hn d)

/-- Reading the direct sum back as unique representability: a degree-`d` homogeneous Clifford
polynomial determines its Fischer pieces. -/
theorem positionMonogenicPiece_sum_injective
    {n : ℕ} (hn : 0 < n) (d : ℕ)
    {F G : ∀ s : Fin (d + 1), ↥(positionMonogenicPiece n d s)}
    (h : ∑ s, ((F s : CliffordPolynomial n)) = ∑ s, ((G s : CliffordPolynomial n))) :
    F = G := by
  classical
  have hinj := (positionMonogenicPiece_iSupIndep hn d).dfinsupp_lsum_injective
  have hsum : ∀ v : ∀ s : Fin (d + 1), ↥(positionMonogenicPiece n d s),
      DFinsupp.lsum ℕ (fun s => (positionMonogenicPiece n d s).subtype)
          (DFinsupp.equivFunOnFintype.symm v) =
        ∑ s : Fin (d + 1), ((v s : CliffordPolynomial n)) := by
    intro v
    rw [lsum_positionMonogenicPiece_eq_sum]
    rfl
  have hdf := hinj (by rw [hsum F, hsum G, h] :
    DFinsupp.lsum ℕ (fun s => (positionMonogenicPiece n d s).subtype)
        (DFinsupp.equivFunOnFintype.symm F) =
      DFinsupp.lsum ℕ (fun s => (positionMonogenicPiece n d s).subtype)
        (DFinsupp.equivFunOnFintype.symm G))
  exact DFinsupp.equivFunOnFintype.symm.injective hdf

end CliffordAnalysis
