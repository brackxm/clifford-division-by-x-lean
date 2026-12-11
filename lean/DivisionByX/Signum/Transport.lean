/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import DivisionByX.Kernel.HomogeneousPoint
import DivisionByX.Existence.MomentObstruction
import DivisionByX.Uniqueness.SymmetryConditions

/-!
# Division of signumdistributions, through `T ↦ T^∨` (Theorem 8.1)

A signumdistribution is given by its pairing `φ ↦ ⟨ˢU, ωφ⟩`, and `T ↦ T^∨` (`vee`) is a linear
bijection from distributions onto signumdistributions with inverse `ˢU ↦ ˢU^∧` (`wedge`). An
operator `P` acts on signumdistributions through its signum-partner `P^∨ = ωP(−ω)`,
`P^∨ˢU = (P ˢU^∧)^∨` (`signumPartner`), and a division class through `[P, P^∨]`
(`signumPartnerSet`). Multiplication by `x`, by `r²` and the Euler operator commute with `ω`, so
their partners are the same operations, and the division problems for signumdistributions are the
images under `∨` of those for distributions. The symmetries are exchanged: a signumdistribution is
radial iff `ˢU^∧` is signum-radial, and signum-radial iff `ˢU^∧` is radial [Bra24a, Definition 10].

* `signumPartnerSet_filter`, `subsingleton_signumPartnerSet_filter_iff` — the members of a signum
  class with a property read off `ˢU^∧` are the images of the members of the distribution class
  with that property, and unique exactly when those are (`wedge_eq_iff`,
  `signumPartner_eq_zero_iff`);
* `signumPartner_vecMulD_eq_zero_iff`, `signumPartner_normSqMulD_eq_zero_iff` — the continuous
  null-solutions of `x` (`r²`) on signumdistributions are the `(P(∇)δ)^∨`, `P` left monogenic
  (harmonic);
* `subsingleton_signumPartnerSet_divX_isHomogeneousS_iff`,
  `subsingleton_signumPartnerSet_divNormSq_isHomogeneousS_iff` — Theorems 5.3 and 5.4 for
  signumdistributions;
* `subsingleton_signumPartnerSet_divX_isRadialSignum`,
  `subsingleton_signumPartnerSet_divNormSq_isSignumRadial_iff`,
  `subsingleton_signumPartnerSet_divNormSq_isRadialSignum_iff` — Theorem 5.9 for
  signumdistributions, with radial and signum-radial exchanged: the signum halves of
  [Bra24a, §6 (i), (iv), (v)].
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis

variable {m : ℕ}

/-- A signum-partner vanishes on `ˢU` iff the operator vanishes on `ˢU^∧`. -/
private theorem signumPartner_eq_zero_iff (P : CliffordDist m →ₗ[ℂ] CliffordDist m)
    (S : CliffordSignum m) : signumPartner P S = 0 ↔ P (wedge S) = 0 := by
  rw [signumPartner_apply, map_eq_zero_iff vee vee_injective]

private theorem wedge_eq_iff {S : CliffordSignum m}
    {T : CliffordDist m} : wedge S = T ↔ S = vee T :=
  ⟨fun h => by rw [← vee_wedge S, h], fun h => by rw [h, wedge_vee]⟩

/-- The members of a signum class `[P, P^∨]ˢT` with a property of `ˢU^∧` are the images of the
members of `P ˢT^∧` with that property. -/
theorem signumPartnerSet_filter (F : CliffordDist m → Set (CliffordDist m))
    (p : CliffordDist m → Prop) (S : CliffordSignum m) :
    {R ∈ signumPartnerSet F S | p (wedge R)} = vee '' {R ∈ F (wedge S) | p R} := by
  ext R
  constructor
  · rintro ⟨⟨R', hR', rfl⟩, hp⟩
    rw [wedge_vee] at hp
    exact ⟨R', ⟨hR', hp⟩, rfl⟩
  · rintro ⟨R', ⟨hR', hp⟩, rfl⟩
    exact ⟨⟨R', hR', rfl⟩, by rwa [wedge_vee]⟩

private theorem subsingleton_signumPartnerSet_filter_iff (F : CliffordDist m → Set (CliffordDist m))
    (p : CliffordDist m → Prop) (S : CliffordSignum m) :
    {R ∈ signumPartnerSet F S | p (wedge R)}.Subsingleton ↔
      {R ∈ F (wedge S) | p R}.Subsingleton := by
  rw [signumPartnerSet_filter]
  exact vee_injective.subsingleton_image_iff

/-- **The null-solutions of `x` on signumdistributions** (`ˢU^∧` continuous): the `(P(∇)δ)^∨`,
`P` left monogenic. -/
theorem signumPartner_vecMulD_eq_zero_iff {S : CliffordSignum m} (hS : IsContinuousD (wedge S)) :
    signumPartner vecMulD S = 0 ↔ ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
      (∀ β ∉ s, c β = 0) ∧ IsMonogenicCoeff c ∧ S = vee (pointD s c) := by
  rw [signumPartner_eq_zero_iff, vecMulD_eq_zero_iff hS]
  simp_rw [wedge_eq_iff]

/-- **The null-solutions of `r²` on signumdistributions**: the `(P(∇)δ)^∨`, `P` harmonic. -/
theorem signumPartner_normSqMulD_eq_zero_iff {S : CliffordSignum m} (hS : IsContinuousD (wedge S)) :
    signumPartner normSqMulD S = 0 ↔
      ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
        (∀ β ∉ s, c β = 0) ∧ IsHarmonicCoeff c ∧ S = vee (pointD s c) := by
  rw [signumPartner_eq_zero_iff, normSqMulD_eq_zero_iff hS]
  simp_rw [wedge_eq_iff]

/-- **Theorem 5.3 for signumdistributions** (`m ≥ 2`). -/
theorem subsingleton_signumPartnerSet_divX_isHomogeneousS_iff (hm : 2 ≤ m) (k : ℂ) :
    (∀ T : CliffordSignum m, IsHomogeneousS k T →
      {S ∈ signumPartnerSet divX T |
        IsContinuousD (wedge S) ∧ IsHomogeneousS (k - 1) S}.Subsingleton)
      ↔ ∀ j : ℕ, k ≠ 1 - m - j := by
  rw [← subsingleton_divX_isHomogeneousD_iff hm k]
  simp_rw [isHomogeneousS_iff, subsingleton_signumPartnerSet_filter_iff divX
    (fun R => IsContinuousD R ∧ IsHomogeneousD (k - 1) R)]
  exact ⟨fun h T hT => by simpa using h (vee T) (by simpa using hT),
    fun h T hT => h (wedge T) hT⟩

/-- **Theorem 5.4 for signumdistributions** (`m ≥ 2`). -/
theorem subsingleton_signumPartnerSet_divNormSq_isHomogeneousS_iff (hm : 2 ≤ m) (k : ℂ) :
    (∀ T : CliffordSignum m, IsHomogeneousS k T →
      {S ∈ signumPartnerSet divNormSq T |
        IsContinuousD (wedge S) ∧ IsHomogeneousS (k - 2) S}.Subsingleton)
      ↔ ∀ j : ℕ, k ≠ 2 - m - j := by
  rw [← subsingleton_divNormSq_isHomogeneousD_iff hm k]
  simp_rw [isHomogeneousS_iff, subsingleton_signumPartnerSet_filter_iff divNormSq
    (fun R => IsContinuousD R ∧ IsHomogeneousD (k - 2) R)]
  exact ⟨fun h T hT => by simpa using h (vee T) (by simpa using hT),
    fun h T hT => h (wedge T) hT⟩

/-- **Theorem 5.9 (i) for signumdistributions** (`m ≥ 2`): `[x⁻¹ˢT]` has at most one continuous
*radial* member. -/
theorem subsingleton_signumPartnerSet_divX_isRadialSignum (hm : 2 ≤ m) (T : CliffordSignum m) :
    {S ∈ signumPartnerSet divX T | IsContinuousD (wedge S) ∧ IsRadialSignum S}.Subsingleton :=
  (subsingleton_signumPartnerSet_filter_iff divX
    (fun R => IsContinuousD R ∧ IsSignumRadialD R) T).2 (subsingleton_divX_isSignumRadialD hm _)

/-- **Theorem 5.9 (iv) for signumdistributions** (`m ≥ 2`): signum-radial members of
`[r⁻²ˢT]` of degree `k − 2`, unique for every `ˢT` iff `k ≠ −m + 2`. -/
theorem subsingleton_signumPartnerSet_divNormSq_isSignumRadial_iff (hm : 2 ≤ m) (k : ℂ) :
    (∀ T : CliffordSignum m, {S ∈ signumPartnerSet divNormSq T | IsContinuousD (wedge S) ∧
      IsSignumRadial S ∧ IsHomogeneousS (k - 2) S}.Subsingleton) ↔ k ≠ -(m : ℂ) + 2 := by
  rw [← subsingleton_divNormSq_isRadialD_iff hm k]
  simp_rw [IsSignumRadial, isHomogeneousS_iff, subsingleton_signumPartnerSet_filter_iff divNormSq
    (fun R => IsContinuousD R ∧ IsRadialD R ∧ IsHomogeneousD (k - 2) R)]
  exact ⟨fun h T => by simpa using h (vee T), fun h T => h (wedge T)⟩

/-- **Theorem 5.9 (v) for signumdistributions** (`m ≥ 2`): radial members of `[r⁻²ˢT]` of
degree `k − 2`, unique for every `ˢT` iff `k ≠ −m + 1`. -/
theorem subsingleton_signumPartnerSet_divNormSq_isRadialSignum_iff (hm : 2 ≤ m) (k : ℂ) :
    (∀ T : CliffordSignum m, {S ∈ signumPartnerSet divNormSq T | IsContinuousD (wedge S) ∧
      IsRadialSignum S ∧ IsHomogeneousS (k - 2) S}.Subsingleton) ↔ k ≠ -(m : ℂ) + 1 := by
  rw [← subsingleton_divNormSq_isSignumRadialD_iff hm k]
  simp_rw [IsRadialSignum, isHomogeneousS_iff, subsingleton_signumPartnerSet_filter_iff divNormSq
    (fun R => IsContinuousD R ∧ IsSignumRadialD R ∧ IsHomogeneousD (k - 2) R)]
  exact ⟨fun h T => by simpa using h (vee T), fun h T => h (wedge T)⟩

end DivisionByX
