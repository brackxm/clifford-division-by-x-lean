/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.DivisionProblems
import DivisionByX.Kernel.HomogeneousPoint

/-!
# Homogeneous solutions: Theorem 5.4 for `r²`, and all solutions (Corollary 5.2)

* `subsingleton_divNormSq_isHomogeneousD` — `[r⁻²T]` has at most one
  continuous member homogeneous of degree `k − 2` when `k ∉ {2 − m, 1 − m, −m, …}` (Theorem 5.4;
  the equivalence is `subsingleton_divNormSq_isHomogeneousD_iff` in
  `DivisionByX.Existence.MomentObstruction`);
* `homogeneous_eq_of_pointD_kernel`, `divX_homogeneous_eq`, `divNormSq_homogeneous_eq` — *all*
  continuous homogeneous solutions of `xS = T` and `r²S = T`, given one (Corollary 5.2).
-/

@[expose] public section

open scoped Distributions ContDiff

namespace DivisionByX

open CliffordAnalysis ClassicalAnalysis

variable {m : ℕ}

/-! ## Uniqueness of `r⁻²` off the exceptional degrees (Theorem 5.4, one direction) -/

/-- **`[r⁻²T]` has at most one continuous member homogeneous of degree `k − 2`** when
`k ∉ {2 − m, 1 − m, −m, …}`: two of them differ by a continuous null-solution of `r²`,
homogeneous of a degree `k − 2 ∉ {−m, −m − 1, …}`, which vanishes. -/
theorem subsingleton_divNormSq_isHomogeneousD {k : ℂ} (hk : ∀ j : ℕ, k ≠ 2 - m - j)
    (T : CliffordDist m) :
    {S ∈ divNormSq T | IsContinuousD S ∧ IsHomogeneousD (k - 2) S}.Subsingleton := by
  rintro S₁ ⟨h₁, hc₁, hh₁⟩ S₂ ⟨h₂, hc₂, hh₂⟩
  have hE : eulerD (S₁ - S₂) = (k - 2) • (S₁ - S₂) := by
    rw [map_sub, hh₁, hh₂, smul_sub]
  exact sub_eq_zero.1 (eq_zero_of_normSqMulD_eq_zero_of_eulerD (hc₁.sub hc₂)
    (sub_mem_divNormSq_zero h₁ h₂) hE fun j h => hk j (by linear_combination h))

/-! ## All homogeneous solutions -/

/-- **All continuous homogeneous solutions, for any operator** whose null-solutions are the `P(∇)δ`
with a coefficient condition `K`: given one, `S₁`, homogeneous of degree `μ`, they are the
`S₁ + P(∇)δ` with `P` satisfying `K` and homogeneous of degree `−m − μ`. -/
private theorem homogeneous_eq_of_pointD_kernel {L : CliffordDist m →ₗ[ℂ] CliffordDist m}
    {K : ((Fin m → ℕ) → ComplexClifford m) → Prop}
    (hker : ∀ S : CliffordDist m, IsContinuousD S → (L S = 0 ↔
      ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
        (∀ β ∉ s, c β = 0) ∧ K c ∧ S = pointD s c))
    {T S₁ : CliffordDist m} (h₁ : L S₁ = T) (hc₁ : IsContinuousD S₁) {μ : ℂ}
    (hh₁ : eulerD S₁ = μ • S₁) :
    {S | L S = T ∧ IsContinuousD S ∧ eulerD S = μ • S} =
      {S | ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
        (∀ β ∉ s, c β = 0) ∧ K c ∧
          (∀ β, c β ≠ 0 → μ = -(m : ℂ) - ∑ j, (β j : ℂ)) ∧ S = S₁ + pointD s c} := by
  ext S
  constructor
  · rintro ⟨hS, hc, hh⟩
    have hE : eulerD (S - S₁) = μ • (S - S₁) := by rw [map_sub, hh, hh₁, smul_sub]
    obtain ⟨s, c, hcs, hK, hdeg, hD⟩ :=
      (eq_zero_and_eulerD_iff_of_pointD_kernel (hker _ (hc.sub hc₁)) μ).1
        ⟨by rw [map_sub, hS, h₁, sub_self], hE⟩
    exact ⟨s, c, hcs, hK, hdeg, by rw [← hD]; abel⟩
  · rintro ⟨s, c, hcs, hK, hdeg, rfl⟩
    obtain ⟨hx, hE⟩ :=
      (eq_zero_and_eulerD_iff_of_pointD_kernel (hker _ (isContinuousD_pointD s c)) μ).2
        ⟨s, c, hcs, hK, hdeg, rfl⟩
    exact ⟨by rw [map_add, h₁, hx, add_zero], hc₁.add (isContinuousD_pointD s c),
      by rw [map_add, hh₁, hE, smul_add]⟩

/-- **All continuous homogeneous solutions of `xS = T`**: given one, `S₁`, homogeneous of degree
`μ`, they are the `S₁ + P(∇)δ` with `P` left monogenic and homogeneous of degree `−m − μ`. -/
theorem divX_homogeneous_eq {T S₁ : CliffordDist m} (h₁ : S₁ ∈ divX T)
    (hc₁ : IsContinuousD S₁) {μ : ℂ} (hh₁ : eulerD S₁ = μ • S₁) :
    {S ∈ divX T | IsContinuousD S ∧ eulerD S = μ • S} =
      {S | ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
        (∀ β ∉ s, c β = 0) ∧ IsMonogenicCoeff c ∧
          (∀ β, c β ≠ 0 → μ = -(m : ℂ) - ∑ j, (β j : ℂ)) ∧ S = S₁ + pointD s c} :=
  homogeneous_eq_of_pointD_kernel (fun _ hS => vecMulD_eq_zero_iff hS) (mem_divX.1 h₁) hc₁ hh₁

/-- **All continuous homogeneous solutions of `r²S = T`**: given one, `S₁`, homogeneous of degree
`μ`, they are the `S₁ + P(∇)δ` with `P` harmonic and homogeneous of degree `−m − μ`. -/
theorem divNormSq_homogeneous_eq {T S₁ : CliffordDist m} (h₁ : S₁ ∈ divNormSq T)
    (hc₁ : IsContinuousD S₁) {μ : ℂ} (hh₁ : eulerD S₁ = μ • S₁) :
    {S ∈ divNormSq T | IsContinuousD S ∧ eulerD S = μ • S} =
      {S | ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
        (∀ β ∉ s, c β = 0) ∧ IsHarmonicCoeff c ∧
          (∀ β, c β ≠ 0 → μ = -(m : ℂ) - ∑ j, (β j : ℂ)) ∧ S = S₁ + pointD s c} :=
  homogeneous_eq_of_pointD_kernel (fun _ hS => normSqMulD_eq_zero_iff hS) (mem_divNormSq.1 h₁) hc₁
    hh₁

end DivisionByX
