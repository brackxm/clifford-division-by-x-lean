/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.FischerMonogenic

/-!
# The full homogeneous Clifford Fischer decomposition

Combining the harmonic Fischer expansion with the monogenic splitting of each
harmonic component gives the full Fischer decomposition of a homogeneous Clifford
polynomial, together with its uniqueness.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-! ### Full homogeneous Clifford Fischer decomposition -/

/-- A degree-zero homogeneous Clifford polynomial is monogenic. -/
theorem mem_homogeneousMonogenicSubmodule_zero
    {n : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousCliffordSubmodule n 0) :
    f ∈ homogeneousMonogenicSubmodule n 0 := by
  classical
  refine (mem_homogeneousMonogenicSubmodule f).2 ⟨hf, ?_⟩
  rw [PolynomialMonogenic, polynomialDirac_eq_sum]
  exact Finset.sum_eq_zero fun i _ => by
    rw [polynomialPartialDerivative_eq_zero_of_mem_homogeneous_zero i hf, smul_zero]

/-- `1` is a homogeneous monogenic polynomial of degree `0`. -/
theorem one_mem_homogeneousMonogenicSubmodule {n : ℕ} :
    (1 : CliffordPolynomial n) ∈ homogeneousMonogenicSubmodule n 0 := by
  refine mem_homogeneousMonogenicSubmodule_zero ⟨(1 : EuclideanCliffordAlgebra n) ⊗ₜ[ℝ]
    ⟨1, (MvPolynomial.mem_homogeneousSubmodule _ _).2 (MvPolynomial.isHomogeneous_one _ _)⟩, ?_⟩
  rfl

/-- Uniform form of the harmonic-to-monogenic Fischer splitting, including
its degree-zero endpoint. The second component is forced to vanish in degree
zero and otherwise has degree one less than the harmonic input. -/
theorem homogeneousHarmonic_exists_unique_monogenic_pair
    {n r : ℕ} (hn : 0 < n)
    (h : HomogeneousHarmonicPolynomial n r) :
    ∃! mp : CliffordPolynomial n × CliffordPolynomial n,
      mp.1 ∈ homogeneousMonogenicSubmodule n r ∧
        (r = 0 → mp.2 = 0) ∧
        (0 < r → mp.2 ∈ homogeneousMonogenicSubmodule n (r - 1)) ∧
        h.1 = mp.1 + polynomialPosition mp.2 := by
  cases r with
  | zero =>
      refine ⟨(h.1, 0), ⟨mem_homogeneousMonogenicSubmodule_zero
        ((mem_homogeneousHarmonicSubmodule h.1).mp h.2).1, fun _ => rfl, by omega,
          by simp [polynomialPosition]⟩, fun mp ⟨_, hp0, _, heq⟩ => ?_⟩
      rw [hp0 rfl] at heq
      exact Prod.ext (by simpa [polynomialPosition] using heq.symm) (hp0 rfl)
  | succ k =>
      obtain ⟨mp0, hmp0, -⟩ :=
        homogeneousHarmonic_exists_unique_monogenic_add_polynomialPosition hn h
      refine ⟨(mp0.1.1, mp0.2.1), ⟨mp0.1.2, by omega, fun _ => mp0.2.2, hmp0⟩,
        fun mp ⟨hm, _, hpPos, heq⟩ => ?_⟩
      obtain ⟨hmEq, hpEq⟩ := homogeneousHarmonic_monogenic_add_polynomialPosition_unique hn
        (m' := ⟨mp.1, hm⟩) (p' := ⟨mp.2, hpPos k.succ_pos⟩) (hmp0.symm.trans heq)
      exact Prod.ext (congrArg Subtype.val hmEq).symm (congrArg Subtype.val hpEq).symm

/-- The canonical monogenic pair attached to the `j`th harmonic coefficient
of a homogeneous polynomial. Outside the finite Fischer range it is defined
to be zero. -/
noncomputable def homogeneousCliffordFischerMonogenicPair
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d) (j : ℕ) :
    CliffordPolynomial n × CliffordPolynomial n :=
  if hj : j < d / 2 + 1 then
    let hmem :=
      homogeneousHarmonicFischer_reconstruction_components hn f.2 j
        (Finset.mem_range.mpr hj)
    let h : HomogeneousHarmonicPolynomial n (d - 2 * j) :=
      ⟨homogeneousHarmonicFischerComponent n d j f.1, hmem⟩
    Classical.choose
      (homogeneousHarmonic_exists_unique_monogenic_pair hn h).exists
  else
    (0, 0)

/-- Specification of the canonical monogenic pair on the finite Fischer
range. -/
theorem homogeneousCliffordFischerMonogenicPair_spec
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d)
    {j : ℕ} (hj : j ∈ Finset.range (d / 2 + 1)) :
    let mp := homogeneousCliffordFischerMonogenicPair hn f j
    mp.1 ∈ homogeneousMonogenicSubmodule n (d - 2 * j) ∧
      (d - 2 * j = 0 → mp.2 = 0) ∧
      (0 < d - 2 * j →
        mp.2 ∈ homogeneousMonogenicSubmodule n (d - 2 * j - 1)) ∧
      homogeneousHarmonicFischerComponent n d j f.1 =
        mp.1 + polynomialPosition mp.2 := by
  unfold homogeneousCliffordFischerMonogenicPair
  rw [dite_eq_left (Finset.mem_range.mp hj)]
  exact Classical.choose_spec
    (homogeneousHarmonic_exists_unique_monogenic_pair hn
      ⟨homogeneousHarmonicFischerComponent n d j f.1,
        homogeneousHarmonicFischer_reconstruction_components hn f.2 j hj⟩).exists

/-- Full homogeneous Clifford Fischer reconstruction into radial powers of a
monogenic term plus a position-vector monogenic term. -/
theorem homogeneousCliffordFischer_reconstruction
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d) :
    f.1 =
      Finset.sum (Finset.range (d / 2 + 1))
        (fun j =>
          let mp := homogeneousCliffordFischerMonogenicPair hn f j
          polynomialRadiusPower j
            (mp.1 + polynomialPosition mp.2)) :=
  (homogeneousHarmonicFischer_reconstruction f.1).trans <| Finset.sum_congr rfl fun _ hj => by
    rw [(homogeneousCliffordFischerMonogenicPair_spec hn f hj).2.2.2]

/-- A monogenic-plus-position candidate is harmonic in the degree dictated by
the Fischer index. -/
private theorem monogenic_add_polynomialPosition_mem_harmonic
    {n r : ℕ} {m p : CliffordPolynomial n}
    (hm : m ∈ homogeneousMonogenicSubmodule n r)
    (hp0 : r = 0 → p = 0)
    (hp : 0 < r → p ∈ homogeneousMonogenicSubmodule n (r - 1)) :
    m + polynomialPosition p ∈ homogeneousHarmonicSubmodule n r := by
  have hm' := (mem_homogeneousMonogenicSubmodule m).mp hm
  have hmH := (mem_homogeneousHarmonicSubmodule m).mpr
    ⟨hm'.1, PolynomialMonogenic.polynomialHarmonic m hm'.2⟩
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simpa [hp0 rfl, polynomialPosition] using hmH
  have hpMem := hp hr
  have hpos : polynomialPosition p ∈ homogeneousCliffordSubmodule n r := by
    simpa [Nat.sub_add_cancel hr] using
      polynomialPosition_mem_homogeneous ((mem_homogeneousMonogenicSubmodule p).mp hpMem).1
  refine Submodule.add_mem _ hmH ((mem_homogeneousHarmonicSubmodule _).mpr
    ⟨hpos, polynomialHarmonic_polynomialPosition hpMem⟩)

/-- Any two full homogeneous Clifford Fischer expansions are equal
term-by-term on their finite range. -/
theorem homogeneousCliffordFischer_expansion_unique
    {n d : ℕ} (hn : 0 < n)
    {m p m' p' : ℕ → CliffordPolynomial n}
    (hm : ∀ j ∈ Finset.range (d / 2 + 1),
      m j ∈ homogeneousMonogenicSubmodule n (d - 2 * j))
    (hp0 : ∀ j ∈ Finset.range (d / 2 + 1),
      d - 2 * j = 0 → p j = 0)
    (hp : ∀ j ∈ Finset.range (d / 2 + 1),
      0 < d - 2 * j →
        p j ∈ homogeneousMonogenicSubmodule n (d - 2 * j - 1))
    (hm' : ∀ j ∈ Finset.range (d / 2 + 1),
      m' j ∈ homogeneousMonogenicSubmodule n (d - 2 * j))
    (hp0' : ∀ j ∈ Finset.range (d / 2 + 1),
      d - 2 * j = 0 → p' j = 0)
    (hp' : ∀ j ∈ Finset.range (d / 2 + 1),
      0 < d - 2 * j →
        p' j ∈ homogeneousMonogenicSubmodule n (d - 2 * j - 1))
    (heq :
      Finset.sum (Finset.range (d / 2 + 1))
          (fun j => polynomialRadiusPower j
            (m j + polynomialPosition (p j))) =
        Finset.sum (Finset.range (d / 2 + 1))
          (fun j => polynomialRadiusPower j
            (m' j + polynomialPosition (p' j)))) :
    ∀ j ∈ Finset.range (d / 2 + 1),
      m j = m' j ∧ p j = p' j := by
  intro j hj
  have hEq := homogeneousHarmonicFischer_expansion_unique hn
    (fun j hj => monogenic_add_polynomialPosition_mem_harmonic (hm j hj) (hp0 j hj) (hp j hj))
    (fun j hj => monogenic_add_polynomialPosition_mem_harmonic (hm' j hj) (hp0' j hj)
      (hp' j hj)) heq j hj
  rcases Nat.eq_zero_or_pos (d - 2 * j) with hr | hr
  · have hpz := hp0 j hj hr
    have hpz' := hp0' j hj hr
    exact ⟨by simpa [hpz, hpz', polynomialPosition] using hEq, hpz.trans hpz'.symm⟩
  obtain ⟨r, hr'⟩ : ∃ r, d - 2 * j = r + 1 := ⟨_, (Nat.sub_add_cancel hr).symm⟩
  obtain ⟨hmm, hpp⟩ := homogeneousHarmonic_monogenic_add_polynomialPosition_unique hn
    (m := ⟨m j, hr' ▸ hm j hj⟩) (m' := ⟨m' j, hr' ▸ hm' j hj⟩)
    (p := ⟨p j, by simpa [hr'] using hp j hj hr⟩)
    (p' := ⟨p' j, by simpa [hr'] using hp' j hj hr⟩) hEq
  exact ⟨congrArg Subtype.val hmm, congrArg Subtype.val hpp⟩

/-- The canonical full Clifford Fischer expansion is termwise equal to every
valid competing monogenic expansion of the same homogeneous polynomial. -/
theorem homogeneousCliffordFischer_components_unique
    {n d : ℕ} (hn : 0 < n)
    (f : HomogeneousCliffordPolynomial n d)
    {m p : ℕ → CliffordPolynomial n}
    (hm : ∀ j ∈ Finset.range (d / 2 + 1),
      m j ∈ homogeneousMonogenicSubmodule n (d - 2 * j))
    (hp0 : ∀ j ∈ Finset.range (d / 2 + 1),
      d - 2 * j = 0 → p j = 0)
    (hp : ∀ j ∈ Finset.range (d / 2 + 1),
      0 < d - 2 * j →
        p j ∈ homogeneousMonogenicSubmodule n (d - 2 * j - 1))
    (hexp :
      f.1 = Finset.sum (Finset.range (d / 2 + 1))
        (fun j => polynomialRadiusPower j
          (m j + polynomialPosition (p j)))) :
    ∀ j ∈ Finset.range (d / 2 + 1),
      m j = (homogeneousCliffordFischerMonogenicPair hn f j).1 ∧
        p j = (homogeneousCliffordFischerMonogenicPair hn f j).2 :=
  homogeneousCliffordFischer_expansion_unique hn hm hp0 hp
    (fun _ hj => (homogeneousCliffordFischerMonogenicPair_spec hn f hj).1)
    (fun _ hj => (homogeneousCliffordFischerMonogenicPair_spec hn f hj).2.1)
    (fun _ hj => (homogeneousCliffordFischerMonogenicPair_spec hn f hj).2.2.1)
    (hexp.symm.trans (homogeneousCliffordFischer_reconstruction hn f))

end CliffordAnalysis
