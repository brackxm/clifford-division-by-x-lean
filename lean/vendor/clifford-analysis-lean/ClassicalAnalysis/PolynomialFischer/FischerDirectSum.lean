/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.PolynomialFischer.HarmonicDimension

/-!
# The scalar Fischer decomposition as an internal direct sum

`ClassicalAnalysis.PolynomialFischer.Fischer` proves that every homogeneous polynomial of degree `d` is
`∑_{2j ≤ d} |x|^{2j} H_{d-2j}` with harmonic components, and that the components are unique.
`ClassicalAnalysis.PolynomialFischer.HarmonicDimension` turns that into a linear equivalence with the
*product* of the harmonic spaces and counts it.  Neither is the classical statement

`P_d = ⨁_{2j ≤ d} |x|^{2j} H_{d-2j}`

as a decomposition of `P_d` into a family of **submodules**, which is what a reader expects
from the phrase "direct sum" and what the audits record as the open half of `S5`.  This file
proves it, in mathlib's spelling: the family

`radialHarmonicPiece n d j := |x|^{2j} · H_{d-2j}`

is `iSupIndep` and its supremum is the degree-`d` homogeneous submodule.

## Why this does not follow formally from the linear equivalence

`scalarFischerAssemblyEquiv` is an isomorphism onto a *product* of abstract harmonic spaces.
Independence is a statement about the *images* `|x|^{2j} · H_{d-2j}` inside the polynomial ring:
it additionally needs that each multiplication map is injective on its piece and that the images
meet only in zero.  Both come from the same uniqueness theorem, but neither is a consequence of
the product isomorphism alone — the isomorphism is compatible with the inclusions only because
uniqueness says so.

## What this does and does not give

Proved here: the family is `iSupIndep`, its supremum is the degree-`d` homogeneous submodule,
and — reading those back — a degree-`d` polynomial determines its radial-harmonic pieces
(`radialHarmonicPiece_sum_injective`).

Also proved: the `DirectSum.IsInternal` packaging (`scalarFischer_isInternal`).  mathlib's
predicate is about a family whose supremum is `⊤`, so it is stated inside the subtype
`↥(homogeneousSubmodule (Fin n) ℝ d)`, with the pieces pulled back along its inclusion; the
generic transport is `ClassicalAnalysis.Algebra.InternalDirectSum`.

Orthogonality is not this file's business: `PolynomialFischer/FischerInner.lean` supplies the Fischer inner
product and `PolynomialFischer/FischerOrthogonal.lean` proves the pieces pairwise orthogonal for it
(`fischerInner_radialHarmonicPiece_eq_zero_of_ne`), so the decomposition is an orthogonal direct
sum; here it is a direct sum of submodules and nothing more.
-/

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ClassicalAnalysis


/-- The `j`-th **radial-harmonic piece** `|x|^{2j} · H_{d-2j}` of the degree-`d` homogeneous
polynomials: the image of the harmonic polynomials of degree `d - 2j` under multiplication by
the `j`-th power of the squared radius. -/
def radialHarmonicPiece (n d : ℕ) (j : Fin (d / 2 + 1)) :
    Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  (scalarHarmonicSubmodule n (d - 2 * (j : ℕ))).map
    (LinearMap.mulLeft ℝ (scalarRadiusSq n ^ (j : ℕ)))

/-- Membership in a radial-harmonic piece: the elements are exactly the radial multiples of
harmonic polynomials of the complementary degree. -/
theorem mem_radialHarmonicPiece
    {n d : ℕ} {j : Fin (d / 2 + 1)} {p : MvPolynomial (Fin n) ℝ} :
    p ∈ radialHarmonicPiece n d j ↔
      ∃ H ∈ scalarHarmonicSubmodule n (d - 2 * (j : ℕ)),
        scalarRadiusSq n ^ (j : ℕ) * H = p := by
  simp [radialHarmonicPiece, Submodule.mem_map]

/-- Each radial-harmonic piece consists of polynomials homogeneous of degree `d`. -/
theorem radialHarmonicPiece_le (n d : ℕ) (j : Fin (d / 2 + 1)) :
    radialHarmonicPiece n d j ≤ MvPolynomial.homogeneousSubmodule (Fin n) ℝ d := by
  intro p hp
  obtain ⟨H, hH, rfl⟩ := mem_radialHarmonicPiece.mp hp
  have hj : (j : ℕ) ≤ d / 2 := Nat.lt_succ_iff.mp j.2
  exact scalarRadiusSq_pow_mul_mem (by omega) hH

/-- **The pieces span.**  Every homogeneous polynomial of degree `d` is a sum of radial
multiples of harmonic polynomials; this is existence of the Fischer expansion. -/
theorem iSup_radialHarmonicPiece {n : ℕ} (hn : 0 < n) (d : ℕ) :
    ⨆ j, radialHarmonicPiece n d j = MvPolynomial.homogeneousSubmodule (Fin n) ℝ d := by
  refine le_antisymm (iSup_le fun j => radialHarmonicPiece_le n d j) ?_
  intro p hp
  obtain ⟨H, hHmem, hHsum⟩ := exists_scalarHarmonicFischer_decomposition hn
    ((MvPolynomial.mem_homogeneousSubmodule d p).mp hp)
  rw [hHsum, ← Fin.sum_univ_eq_sum_range
    (fun j => scalarRadiusSq n ^ j * H j) (d / 2 + 1)]
  refine Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j ?_
  exact mem_radialHarmonicPiece.mpr
    ⟨H (j : ℕ),
      (mem_scalarHarmonicSubmodule _).mpr (hHmem (j : ℕ) (Finset.mem_range.mpr j.2)), rfl⟩

/-- Extend a `Fin`-indexed family of harmonic coefficients to the raw function
`ℕ → MvPolynomial (Fin n) ℝ` used by the Fischer uniqueness statement. -/
private def radialCoeffExtend {n d : ℕ} (K : Fin (d / 2 + 1) → MvPolynomial (Fin n) ℝ) :
    ℕ → MvPolynomial (Fin n) ℝ :=
  fun j => if h : j < d / 2 + 1 then K ⟨j, h⟩ else 0

/-- The extended family still satisfies the homogeneity and harmonicity conditions the Fischer
uniqueness statement asks for. -/
private theorem radialCoeffExtend_spec
    {n d : ℕ} {K : Fin (d / 2 + 1) → MvPolynomial (Fin n) ℝ}
    (hK : ∀ j : Fin (d / 2 + 1),
      K j ∈ scalarHarmonicSubmodule n (d - 2 * (j : ℕ))) :
    ∀ j ∈ Finset.range (d / 2 + 1),
      (radialCoeffExtend K j).IsHomogeneous (d - 2 * j) ∧
        ScalarHarmonic (radialCoeffExtend K j) := by
  intro j hj
  have h := Finset.mem_range.mp hj
  simp only [radialCoeffExtend, h, ↓reduceDIte]
  exact (mem_scalarHarmonicSubmodule _).mp (hK ⟨j, h⟩)

/-- Extending changes no value inside the range, so the two shapes of the Fischer sum agree. -/
private theorem radialCoeffExtend_sum
    {n d : ℕ} (K : Fin (d / 2 + 1) → MvPolynomial (Fin n) ℝ) :
    ∑ j ∈ Finset.range (d / 2 + 1), scalarRadiusSq n ^ j * radialCoeffExtend K j =
      ∑ j : Fin (d / 2 + 1), scalarRadiusSq n ^ (j : ℕ) * K j := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun j => scalarRadiusSq n ^ j * radialCoeffExtend K j) (d / 2 + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  simp only [radialCoeffExtend, j.2, ↓reduceDIte, Fin.eta]

/-- Over a finite index the `DFinsupp` sum map is the plain sum of the underlying elements. -/
private theorem lsum_radialHarmonicPiece_eq_sum
    {n d : ℕ} (v : Π₀ j : Fin (d / 2 + 1), ↥(radialHarmonicPiece n d j)) :
    DFinsupp.lsum ℕ (fun j => (radialHarmonicPiece n d j).subtype) v =
      ∑ j : Fin (d / 2 + 1), ((v j : MvPolynomial (Fin n) ℝ)) := by
  classical
  simp [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply]

/-- **The pieces are independent.**  If two families of radial-harmonic pieces have the same
sum, they agree piece by piece; this is uniqueness of the Fischer expansion, transported to the
submodule family. -/
theorem radialHarmonicPiece_iSupIndep {n : ℕ} (hn : 0 < n) (d : ℕ) :
    iSupIndep (radialHarmonicPiece n d) := by
  classical
  refine iSupIndep_of_dfinsupp_lsum_injective _ ?_
  intro f g hfg
  -- Both sums are finite sums over `Fin (d / 2 + 1)` of the underlying polynomials.
  -- Choose harmonic coefficients for each piece.
  choose Kf hKf hKf' using fun j : Fin (d / 2 + 1) =>
    mem_radialHarmonicPiece.mp (f j).2
  choose Kg hKg hKg' using fun j : Fin (d / 2 + 1) =>
    mem_radialHarmonicPiece.mp (g j).2
  have hsums :
      ∑ j ∈ Finset.range (d / 2 + 1),
          scalarRadiusSq n ^ j * radialCoeffExtend Kf j =
        ∑ j ∈ Finset.range (d / 2 + 1),
          scalarRadiusSq n ^ j * radialCoeffExtend Kg j := by
    rw [radialCoeffExtend_sum, radialCoeffExtend_sum]
    have hf : ∑ j : Fin (d / 2 + 1), scalarRadiusSq n ^ (j : ℕ) * Kf j =
        ∑ j : Fin (d / 2 + 1), ((f j : MvPolynomial (Fin n) ℝ)) :=
      Finset.sum_congr rfl fun j _ => hKf' j
    have hg : ∑ j : Fin (d / 2 + 1), scalarRadiusSq n ^ (j : ℕ) * Kg j =
        ∑ j : Fin (d / 2 + 1), ((g j : MvPolynomial (Fin n) ℝ)) :=
      Finset.sum_congr rfl fun j _ => hKg' j
    rw [hf, hg, ← lsum_radialHarmonicPiece_eq_sum f,
      ← lsum_radialHarmonicPiece_eq_sum g, hfg]
  have hcoef := scalarHarmonicFischer_expansion_unique hn
    (radialCoeffExtend_spec hKf) (radialCoeffExtend_spec hKg) hsums
  refine DFinsupp.ext fun j => Subtype.ext ?_
  have hj := hcoef (j : ℕ) (Finset.mem_range.mpr j.2)
  simp only [radialCoeffExtend, j.2, ↓reduceDIte, Fin.eta] at hj
  rw [← hKf' j, ← hKg' j, hj]

/-- **The scalar harmonic Fischer decomposition as an internal direct sum.**  For `0 < n` the
degree-`d` homogeneous polynomials are the internal direct sum of the radial-harmonic pieces
`|x|^{2j} · H_{d-2j}`: the pieces are independent and they span.

This is the classical statement `P_d = ⨁_j |x|^{2j} H_{d-2j}`, and it is the half of the audit
finding `S5` that the dimension formula did not close. The same statement over `ℝ` or `ℂ`, for
every `n`, is `ClassicalAnalysis.harmonicLayer_degree`
(`ClassicalAnalysis/PotentialTheory/HarmonicDirectSum.lean`). -/
theorem scalarFischer_internal_directSum {n : ℕ} (hn : 0 < n) (d : ℕ) :
    iSupIndep (radialHarmonicPiece n d) ∧
      ⨆ j, radialHarmonicPiece n d j =
        MvPolynomial.homogeneousSubmodule (Fin n) ℝ d :=
  ⟨radialHarmonicPiece_iSupIndep hn d, iSup_radialHarmonicPiece hn d⟩

/-- **The same as `DirectSum.IsInternal`**, read inside the degree-`d` homogeneous subtype, which
is where mathlib's predicate lives: its family must have supremum `⊤`, and ours has supremum the
degree-`d` piece.  The transport is `directSum_isInternal_comap_subtype`. -/
theorem scalarFischer_isInternal {n : ℕ} (hn : 0 < n) (d : ℕ) :
    DirectSum.IsInternal fun j : Fin (d / 2 + 1) =>
      (radialHarmonicPiece n d j).comap
        (MvPolynomial.homogeneousSubmodule (Fin n) ℝ d).subtype :=
  directSum_isInternal_comap_subtype
    (radialHarmonicPiece_iSupIndep hn d) (iSup_radialHarmonicPiece hn d)

/-- Reading the direct sum back as unique representability: a degree-`d` homogeneous polynomial
determines its radial-harmonic pieces. -/
theorem radialHarmonicPiece_sum_injective
    {n : ℕ} (hn : 0 < n) (d : ℕ)
    {F G : ∀ j : Fin (d / 2 + 1), ↥(radialHarmonicPiece n d j)}
    (h : ∑ j, ((F j : MvPolynomial (Fin n) ℝ)) =
      ∑ j, ((G j : MvPolynomial (Fin n) ℝ))) :
    F = G := by
  classical
  have hinj := (radialHarmonicPiece_iSupIndep hn d).dfinsupp_lsum_injective
  have hsum : ∀ v : ∀ j : Fin (d / 2 + 1), ↥(radialHarmonicPiece n d j),
      DFinsupp.lsum ℕ (fun j => (radialHarmonicPiece n d j).subtype)
          (DFinsupp.equivFunOnFintype.symm v) =
        ∑ j : Fin (d / 2 + 1), ((v j : MvPolynomial (Fin n) ℝ)) := by
    intro v
    rw [lsum_radialHarmonicPiece_eq_sum]
    rfl
  have := hinj (by rw [hsum F, hsum G, h] :
    DFinsupp.lsum ℕ (fun j => (radialHarmonicPiece n d j).subtype)
        (DFinsupp.equivFunOnFintype.symm F) =
      DFinsupp.lsum ℕ (fun j => (radialHarmonicPiece n d j).subtype)
        (DFinsupp.equivFunOnFintype.symm G))
  exact DFinsupp.equivFunOnFintype.symm.injective this

end ClassicalAnalysis
