/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.DivisionProblems
import DivisionByX.Existence.CauchyCounterexample
import DivisionByX.Kernel.PredicateClosure
import DivisionByX.Powers.PowerSolutions
import DivisionByX.Powers.NullSolutions

/-!
# The radial derivative classes in full (Corollary 7.1)

The sources define the radial operators of [Bra24a, Proposition 2, Definition 6] through
division: `∂_rT = [x⁻¹ET]^∨`, `∂_r²T = [r⁻²E(E − 1)T]`, `r⁻¹∂_rT = [r⁻²ET]` and
`r⁻²Δ*T = [r⁻²Δ*T]`, and parametrize them as `S + δc`, respectively
`S + δc + ∑ⱼ ∂ⱼδ cⱼ`. For continuous `T`, the continuous members are one of them plus *every*
`P(∇)δ` with `P` left monogenic (for `∂_r`), respectively harmonic (for the other three):

* `continuous_mem_divNormSq_eq` — the general statement for `[r⁻²A]`, `A` continuous (that for
  `[x⁻¹A]` is the library's `exists_divX_isContinuousD_eq`);
* `continuous_mem_radialDerivD_eq`, `continuous_mem_radialSecondD_eq`,
  `continuous_mem_radialFirstOverRD_eq`, `continuous_mem_lapBeltramiOverR2D_eq` — the four
  radial classes;
* `not_exists_homogeneous_mem_divNormSq_distU` — a fact used in §7.2 on what the correction changes
  in the sources (the other, `eq_zero_of_vecMulD_eq_zero_of_isRadialD`, is in
  `DivisionByX.Uniqueness.SymmetryConditions`).
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis

variable {m : ℕ}

/-- **The continuous members of `[r⁻²A]`** (`m ≥ 1`, `A` continuous): one of them, `U₀`, plus
every `P(∇)δ` with `P` harmonic; Theorem 6.1 (2) with `n = 1`. -/
private theorem continuous_mem_divNormSq_eq (hm : 0 < m) {A : CliffordDist m}
    (hA : IsContinuousD A) :
    ∃ U₀ ∈ divNormSq A, IsContinuousD U₀ ∧ {U ∈ divNormSq A | IsContinuousD U} = {U | ∃
      (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m), (∀ β ∉ s, c β = 0) ∧
        IsHarmonicCoeff c ∧ U = U₀ + pointD s c} := by
  obtain ⟨U₀, hc₀, h₀, hiff⟩ := exists_isContinuousD_normSqMulD_iterate_eq_iff hm 1 hA
  refine ⟨U₀, h₀, hc₀, Set.ext fun U => ?_⟩
  have h := hiff U
  simp only [Function.iterate_one] at h
  refine ⟨fun hU => ?_, fun ⟨s, c, hcs, hh, hUeq⟩ => h.2 ⟨s, c, hcs, funext hh, hUeq⟩⟩
  obtain ⟨s, c, hcs, hk, hUeq⟩ := h.1 hU
  exact ⟨s, c, hcs, fun γ => congrFun hk γ, hUeq⟩

/-- **`∂_rT` in full** (`m ≥ 1`, `T` continuous): the members `S^∨` of `∂_rT = [x⁻¹ET]^∨` with `S`
continuous are the `(S₀ + P(∇)δ)^∨`, `P` left monogenic. -/
theorem continuous_mem_radialDerivD_eq (hm : 0 < m) {T : CliffordDist m} (hT : IsContinuousD T) :
    ∃ S₀ ∈ divX (eulerD T), IsContinuousD S₀ ∧
      vee '' {S ∈ divX (eulerD T) | IsContinuousD S} = {R | ∃
        (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m), (∀ β ∉ s, c β = 0) ∧
          IsMonogenicCoeff c ∧ R = vee (S₀ + pointD s c)} := by
  obtain ⟨S₀, h₀, hc₀, hE⟩ := exists_divX_isContinuousD_eq hm hT.eulerD
  refine ⟨S₀, h₀, hc₀, ?_⟩
  rw [hE]
  ext R
  constructor
  · rintro ⟨S, ⟨s, c, hcs, hmono, rfl⟩, rfl⟩
    exact ⟨s, c, hcs, hmono, rfl⟩
  · rintro ⟨s, c, hcs, hmono, rfl⟩
    exact ⟨_, ⟨s, c, hcs, hmono, rfl⟩, rfl⟩

/-- **`∂_r²T` in full** (`m ≥ 1`, `T` continuous): the continuous members of
`[r⁻²E(E − 1)T]` are one of them plus every `P(∇)δ`, `P` harmonic. -/
theorem continuous_mem_radialSecondD_eq (hm : 0 < m) {T : CliffordDist m}
    (hT : IsContinuousD T) :
    ∃ U₀ ∈ radialSecondD T, IsContinuousD U₀ ∧
      {U ∈ radialSecondD T | IsContinuousD U} = {U | ∃
        (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m), (∀ β ∉ s, c β = 0) ∧
          IsHarmonicCoeff c ∧ U = U₀ + pointD s c} :=
  continuous_mem_divNormSq_eq hm (hT.eulerD.eulerD.sub hT.eulerD)

/-- **`r⁻¹∂_rT` in full** (`m ≥ 1`, `T` continuous): the continuous members of `[r⁻²ET]`. -/
theorem continuous_mem_radialFirstOverRD_eq (hm : 0 < m) {T : CliffordDist m}
    (hT : IsContinuousD T) :
    ∃ U₀ ∈ radialFirstOverRD T, IsContinuousD U₀ ∧
      {U ∈ radialFirstOverRD T | IsContinuousD U} = {U | ∃
        (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m), (∀ β ∉ s, c β = 0) ∧
          IsHarmonicCoeff c ∧ U = U₀ + pointD s c} :=
  continuous_mem_divNormSq_eq hm hT.eulerD

/-- **`r⁻²Δ*T` in full** (`m ≥ 1`, `T` continuous): the continuous members of `[r⁻²Δ*T]`. -/
theorem continuous_mem_lapBeltramiOverR2D_eq (hm : 0 < m) {T : CliffordDist m}
    (hT : IsContinuousD T) :
    ∃ U₀ ∈ lapBeltramiOverR2D T, IsContinuousD U₀ ∧
      {U ∈ lapBeltramiOverR2D T | IsContinuousD U} = {U | ∃
        (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m), (∀ β ∉ s, c β = 0) ∧
          IsHarmonicCoeff c ∧ U = U₀ + pointD s c} :=
  continuous_mem_divNormSq_eq hm hT.lapBeltramiD

/-- **`[r⁻²U_{1−m}]` has no continuous member homogeneous of degree `−m − 1`** (`m ≥ 1`): for such
an `S`, `−xS` would be a continuous solution of `xS' = U_{1−m}` homogeneous of degree `−m`, which
Example 5.8 excludes. -/
theorem not_exists_homogeneous_mem_divNormSq_distU (hm : 0 < m) :
    ¬ ∃ S ∈ divNormSq (distU m (1 - m)), IsContinuousD S ∧
      IsHomogeneousD (-(m : ℂ) - 1) S := by
  rintro ⟨S, hS, hc, hh⟩
  refine (not_exists_homogeneous_mem_divX_distU hm).2.2 ⟨-vecMulD S, ?_, hc.vecMulD.neg, ?_⟩
  · rw [mem_divX, map_neg, vecMulD_vecMulD, neg_neg]
    exact hS
  · have h1 := hh.vecMulD_iterate 1
    rw [Function.iterate_one, show -(m : ℂ) - 1 + ((1 : ℕ) : ℂ) = -(m : ℂ) by push_cast; ring]
      at h1
    rw [IsHomogeneousD, map_neg, h1, smul_neg]

end DivisionByX
