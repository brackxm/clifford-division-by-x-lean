/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Polynomial.FischerHarmonicUnique

/-!
# The first harmonic Fischer splitting into monogenic pieces

A homogeneous harmonic polynomial of degree `k + 1` splits uniquely as a
homogeneous monogenic polynomial of the same degree plus the position operator
applied to a homogeneous monogenic polynomial of degree `k`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators

namespace CliffordAnalysis

/-! ### Existence of the first harmonic Fischer splitting -/

/-- `D(x p) = −(2k + n) p` gives `p = q` from `D(x p) = D(x q)`, `p, q ∈ M_k`, `n > 0`. -/
private theorem eq_of_polynomialDirac_polynomialPosition_eq {n k : ℕ} (hn : 0 < n)
    {p q : HomogeneousMonogenicPolynomial n k}
    (h : polynomialDirac (polynomialPosition p.1) = polynomialDirac (polynomialPosition q.1)) :
    p = q := by
  rw [polynomialDirac_polynomialPosition_homogeneousMonogenic,
    polynomialDirac_polynomialPosition_homogeneousMonogenic, neg_inj,
    ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at h
  exact Subtype.ext (smul_right_injective _ (by positivity) h)

/-- Every positive-dimensional harmonic homogeneous piece has a monogenic
component and a position-vector monogenic component. -/
theorem homogeneousHarmonic_exists_monogenic_add_polynomialPosition
    {n k : ℕ} (hn : 0 < n)
    (h : HomogeneousHarmonicPolynomial n (k + 1)) :
    ∃ m : HomogeneousMonogenicPolynomial n (k + 1),
      ∃ p : HomogeneousMonogenicPolynomial n k,
        h.1 = m.1 + polynomialPosition p.1 := by
  have ha : ((2 * k + n : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : 2 * k + n ≠ 0)
  let p : HomogeneousMonogenicPolynomial n k :=
    ⟨(-((2 * k + n : ℕ) : ℝ)⁻¹) • polynomialDirac h.1, Submodule.smul_mem _ _
      (polynomialDirac_mem_homogeneousMonogenic_of_harmonic h.2)⟩
  have hDp : polynomialDirac (polynomialPosition p.1) = polynomialDirac h.1 := by
    rw [polynomialDirac_polynomialPosition_homogeneousMonogenic, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, mul_neg, mul_inv_cancel₀ ha, neg_smul, one_smul, neg_neg]
  have hm : polynomialDirac (h.1 - polynomialPosition p.1) = 0 := by
    rw [← polynomialDiracLinearMap_apply, map_sub, polynomialDiracLinearMap_apply,
      polynomialDiracLinearMap_apply, hDp, sub_self]
  exact ⟨⟨h.1 - polynomialPosition p.1, (mem_homogeneousMonogenicSubmodule _).2
    ⟨Submodule.sub_mem _ ((mem_homogeneousHarmonicSubmodule _).1 h.2).1
      (polynomialPosition_mem_homogeneous ((mem_homogeneousMonogenicSubmodule _).1 p.2).1), hm⟩⟩,
    p, (sub_add_cancel _ _).symm⟩

/-- The position-vector map is injective on degree-k monogenic polynomials
in positive dimension. -/
private theorem homogeneousMonogenic_polynomialPosition_injective
    {n k : ℕ} (hn : 0 < n) :
    Function.Injective
      (fun p : HomogeneousMonogenicPolynomial n k => polynomialPosition p.1) := fun _ _ hpq =>
  eq_of_polynomialDirac_polynomialPosition_eq hn (congrArg polynomialDirac hpq)

/-- A positive-dimensional harmonic splitting is unique. -/
theorem homogeneousHarmonic_monogenic_add_polynomialPosition_unique
    {n k : ℕ} (hn : 0 < n)
    {m m' : HomogeneousMonogenicPolynomial n (k + 1)}
    {p p' : HomogeneousMonogenicPolynomial n k}
    (h :
      m.1 + polynomialPosition p.1 =
        m'.1 + polynomialPosition p'.1) :
    m = m' ∧ p = p' := by
  have hm : polynomialDirac m.1 = 0 := ((mem_homogeneousMonogenicSubmodule _).1 m.2).2
  have hm' : polynomialDirac m'.1 = 0 := ((mem_homogeneousMonogenicSubmodule _).1 m'.2).2
  have hD := congrArg polynomialDirac h
  rw [polynomialDirac_add, polynomialDirac_add, hm, hm', zero_add, zero_add] at hD
  obtain rfl := eq_of_polynomialDirac_polynomialPosition_eq hn hD
  exact ⟨Subtype.ext (add_right_cancel h), rfl⟩

/-- Every harmonic homogeneous polynomial has a unique pair of monogenic
components in the first Fischer splitting. -/
theorem homogeneousHarmonic_exists_unique_monogenic_add_polynomialPosition
    {n k : ℕ} (hn : 0 < n)
    (h : HomogeneousHarmonicPolynomial n (k + 1)) :
    ∃! mp :
        HomogeneousMonogenicPolynomial n (k + 1) ×
          HomogeneousMonogenicPolynomial n k,
      h.1 = mp.1.1 + polynomialPosition mp.2.1 := by
  obtain ⟨m, p, hmp⟩ := homogeneousHarmonic_exists_monogenic_add_polynomialPosition hn h
  refine ⟨(m, p), hmp, fun ⟨m', p'⟩ hmp' => ?_⟩
  obtain ⟨hm, hp⟩ :=
    homogeneousHarmonic_monogenic_add_polynomialPosition_unique hn (hmp.symm.trans hmp')
  exact Prod.ext hm.symm hp.symm

/-- The position-vector image of the degree-k monogenic piece. -/
def homogeneousMonogenicPositionSubmodule (n k : ℕ) :
    Submodule ℝ (CliffordPolynomial n) :=
  (homogeneousMonogenicSubmodule n k).map
    (polynomialPositionLinearMap (n := n))

/-- The monogenic summand and the position-vector monogenic summand have
trivial intersection in positive dimension. -/
theorem homogeneousMonogenic_disjoint_position
    {n k : ℕ} (hn : 0 < n) :
    Disjoint
      (homogeneousMonogenicSubmodule n (k + 1))
      (homogeneousMonogenicPositionSubmodule n k) := by
  rw [Submodule.disjoint_def]
  rintro _ hfMono ⟨p, hp, rfl⟩
  have := (homogeneousHarmonic_monogenic_add_polynomialPosition_unique hn
    (m := ⟨_, hfMono⟩) (p := 0) (m' := 0) (p' := ⟨p, hp⟩)
    (by simp [polynomialPosition])).1
  exact congrArg Subtype.val this

/-- The position-vector image of a homogeneous monogenic polynomial is harmonic. -/
theorem polynomialHarmonic_polynomialPosition
    {n k : ℕ} {f : CliffordPolynomial n}
    (hf : f ∈ homogeneousMonogenicSubmodule n k) :
    PolynomialHarmonic (polynomialPosition f) := by
  have hf' := (mem_homogeneousMonogenicSubmodule f).mp hf
  have hsq := polynomialDirac_sq (polynomialPosition f)
  rw [polynomialDirac_polynomialPosition_of_homogeneous_monogenic hf'.1 hf'.2,
    ← polynomialDiracLinearMap_apply, map_neg, map_nsmul, polynomialDiracLinearMap_apply,
    show polynomialDirac f = 0 from hf'.2, smul_zero, neg_zero] at hsq
  exact neg_eq_zero.mp hsq.symm

/-- The homogeneous harmonic piece is the sum of the monogenic piece and the
position-vector image of the preceding monogenic piece. -/
theorem homogeneousHarmonicSubmodule_eq_sup_monogenic_position
    {n k : ℕ} (hn : 0 < n) :
    homogeneousHarmonicSubmodule n (k + 1) =
      homogeneousMonogenicSubmodule n (k + 1) ⊔
        homogeneousMonogenicPositionSubmodule n k := by
  refine le_antisymm (fun f hf => ?_) (sup_le (fun f hf => ?_) ?_)
  · obtain ⟨m, p, hmp⟩ :=
      homogeneousHarmonic_exists_monogenic_add_polynomialPosition hn ⟨f, hf⟩
    rw [show f = m.1 + polynomialPosition p.1 from hmp]
    exact Submodule.add_mem_sup m.2 ⟨p.1, p.2, rfl⟩
  · have hf' := (mem_homogeneousMonogenicSubmodule f).mp hf
    exact (mem_homogeneousHarmonicSubmodule f).mpr
      ⟨hf'.1, PolynomialMonogenic.polynomialHarmonic f hf'.2⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (mem_homogeneousHarmonicSubmodule _).mpr
      ⟨polynomialPosition_mem_homogeneous ((mem_homogeneousMonogenicSubmodule p).mp hp).1,
        polynomialHarmonic_polynomialPosition hp⟩

/-- The first harmonic Fischer splitting as a direct sum: the harmonic piece
is the sum of the two indicated submodules, and that sum is direct. -/
theorem homogeneousHarmonic_fischer_directSum
    {n k : ℕ} (hn : 0 < n) :
    homogeneousHarmonicSubmodule n (k + 1) =
        homogeneousMonogenicSubmodule n (k + 1) ⊔
          homogeneousMonogenicPositionSubmodule n k ∧
      Disjoint
        (homogeneousMonogenicSubmodule n (k + 1))
        (homogeneousMonogenicPositionSubmodule n k) :=
  ⟨homogeneousHarmonicSubmodule_eq_sup_monogenic_position hn,
    homogeneousMonogenic_disjoint_position hn⟩

end CliffordAnalysis
