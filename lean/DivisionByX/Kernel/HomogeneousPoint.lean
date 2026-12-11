/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.DivisionProblems

/-!
# Homogeneous point distributions and the homogeneous null-solutions of `x` and `r²`

* `IsHomogeneousD.coordDerivD`, `IsHomogeneousD.coordDerivD_coordDerivD` — `∂ⱼ` lowers the degree
  by one, `∂ⱼ²` by two;
* `IsHomogeneousS`, `isHomogeneousS_iff` — homogeneity of a signumdistribution, `E^∨ˢU = kˢU`, is
  that of `ˢU^∧`;
* `eulerD_coordDerivPowD_deltaD`, `eulerD_pointD` — `∇^βδ` is homogeneous of degree `−m − |β|`,
  so `E P(∇)δ = −((m + E_ξ)P)(∇)δ`;
* `eq_of_eulerD_pointD`, `eulerD_pointD_eq_smul_iff` — `P(∇)δ` is homogeneous of degree `ν` iff
  every term `ξ^βc_β` with `c_β ≠ 0` has `ν = −m − |β|`;
* `pointD_eq_zero_iff`, `pointD_eq_zero_of_eulerD` — `P(∇)δ = 0` iff `P = 0`, and a `P(∇)δ`
  homogeneous of a degree outside `{−m − j}` vanishes;
* `eq_zero_and_eulerD_iff_of_pointD_kernel`, `vecMulD_eq_zero_and_eulerD_iff`,
  `normSqMulD_eq_zero_and_eulerD_iff` — Proposition 5.1: a
  continuous `S` solves `xS = 0` (`r²S = 0`) and is homogeneous of degree `μ` if and only if
  `S = P(∇)δ` with `P` left monogenic (harmonic) and every term of `P` of degree `|β| = −m − μ`;
* `eulerD_listProd_coordDerivD_pow`, `pointD_smul`, `momentD_smul`, `sum_add_single`,
  `pointD_sub_smul`, `eulerD_sub_smul_pointD`, `normSqMulD_eulerD`, `sub_mem_divNormSq_zero`,
  `momentD_sub`, `rmulD_zero_left` — helpers: `E` along a product of `∂ⱼ`-powers, `P(∇)δ` and
  the moments are `ℂ`-linear, `|α + tεᵢ| = |α| + t`, `E − ν` multiplies the coefficient `c_β` of
  `P(∇)δ` by `−m − |β| − ν`, `r²(ES) = E(r²S) − 2r²S`, two members of `[r⁻²T]` differ by a
  null-solution of `r²`, the moments are additive, and `T0 = 0`;
* `lmulD_cliffordE_lmulD_cliffordE`, `rmulD_cliffordE_rmulD_cliffordE`,
  `eq_zero_of_lmulD_cliffordE_eq_zero`, `eq_zero_of_rmulD_cliffordE_eq_zero`,
  `eq_zero_of_cliffordE_mul_eq_zero` — `eⱼ² = −1` cancels `eⱼ`.
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis

variable {m : ℕ}

/-- `∂ⱼ` lowers the degree by one: `E∂ⱼ = ∂ⱼE − ∂ⱼ`. -/
theorem _root_.CliffordAnalysis.IsHomogeneousD.coordDerivD {k : ℂ} {T : CliffordDist m}
    (hT : IsHomogeneousD k T) (j : Fin m) : IsHomogeneousD (k - 1) (coordDerivD j T) := by
  rw [IsHomogeneousD, eulerD_coordDerivD, hT, map_smul, sub_smul, one_smul]

/-- `∂ⱼ²` lowers the degree by two. -/
theorem _root_.CliffordAnalysis.IsHomogeneousD.coordDerivD_coordDerivD {k : ℂ}
    {T : CliffordDist m} (hT : IsHomogeneousD k T) (j : Fin m) :
    IsHomogeneousD (k - 2) (coordDerivD j (coordDerivD j T)) := by
  have := (hT.coordDerivD j).coordDerivD j
  rwa [show k - 1 - 1 = k - 2 by ring] at this

/-- `T0 = 0`. -/
theorem rmulD_zero_left (X : CliffordDist m) : rmulD (0 : ComplexClifford m) X = 0 := by
  ext φ; simp

/-- `E` lowers the degree by one per derivative along a list of `∂ⱼ`-powers. -/
private theorem eulerD_listProd_coordDerivD_pow (β : Fin m → ℕ) (L : List (Fin m))
    {T : CliffordDist m}
    {μ : ℂ} (hT : eulerD T = μ • T) :
    eulerD ((L.map fun j => coordDerivD j ^ β j).prod T) =
      (μ - ((L.map β).sum : ℂ)) • (L.map fun j => coordDerivD j ^ β j).prod T := by
  induction L with
  | nil => simpa using hT
  | cons a L ih =>
    have hpow : ∀ (n : ℕ) {U : CliffordDist m} {ν : ℂ}, IsHomogeneousD ν U →
        IsHomogeneousD (ν - n) ((coordDerivD a ^ n) U) := by
      intro n
      induction n with
      | zero => intro U ν hU; simpa using hU
      | succ n ihn =>
        intro U ν hU
        rw [pow_succ', mul_apply_eq_comp, Nat.cast_succ, ← sub_sub]
        exact (ihn hU).coordDerivD a
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, List.map_cons, List.sum_cons,
      show eulerD _ = _ from hpow (β a) ih]
    push_cast
    congr 1
    ring

/-- **`∇^βδ` is homogeneous of degree `−m − |β|`**. -/
theorem eulerD_coordDerivPowD_deltaD (β : Fin m → ℕ) :
    eulerD (coordDerivPowD β (deltaD m)) =
      (-(m : ℂ) - ∑ j, (β j : ℂ)) • coordDerivPowD β (deltaD m) := by
  rw [coordDerivPowD, eulerD_listProd_coordDerivD_pow β _ eulerD_deltaD, Fin.sum_univ_def,
    Nat.cast_list_sum, List.map_map]
  rfl

private theorem pointD_smul (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m) (μ : ℂ) :
    pointD s (fun β => μ • c β) = μ • pointD s c := by
  rw [pointD, pointD, Finset.smul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  ext φ
  simp

/-- **`E P(∇)δ = −((m + E_ξ)P)(∇)δ`**. -/
theorem eulerD_pointD (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m) :
    eulerD (pointD s c) = pointD s (fun β => (-(m : ℂ) - ∑ j, (β j : ℂ)) • c β) := by
  rw [pointD, pointD, map_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [eulerD_rmulD, eulerD_coordDerivPowD_deltaD]
  ext φ
  simp

theorem momentD_smul (γ : Fin m → ℕ) (μ : ℂ) (S : CliffordDist m) :
    momentD γ (μ • S) = μ • momentD γ S := by
  rw [momentD, momentD, map_smul, LinearMap.smul_apply]

/-- **A nonzero coefficient of a homogeneous `P(∇)δ` fixes the degree**: if
`E P(∇)δ = ν P(∇)δ` and `c_γ ≠ 0`, then `ν = −m − |γ|`. -/
theorem eq_of_eulerD_pointD {s : Finset (Fin m → ℕ)} {c : (Fin m → ℕ) → ComplexClifford m}
    (hc : ∀ β ∉ s, c β = 0) {ν : ℂ} (hE : eulerD (pointD s c) = ν • pointD s c)
    (γ : Fin m → ℕ) (hγ : c γ ≠ 0) : ν = -(m : ℂ) - ∑ j, (γ j : ℂ) := by
  have h1 := congrArg (momentD γ) hE
  rw [eulerD_pointD, momentD_pointD (fun β hβ => by simp [hc β hβ]), momentD_smul,
    momentD_pointD hc] at h1
  have h2 : momentCoeff γ • (((-(m : ℂ) - ∑ j, (γ j : ℂ)) - ν) • c γ) = 0 := by
    rw [sub_smul, smul_sub, h1, smul_comm (momentCoeff γ) ν, sub_self]
  rw [smul_eq_zero, smul_eq_zero] at h2
  rcases h2 with h2 | h2 | h2
  · exact absurd h2 (momentCoeff_ne_zero γ)
  · linear_combination -h2
  · exact absurd h2 hγ

/-- **`P(∇)δ` is homogeneous of degree `ν`** if and only if every term `ξ^βc_β` with `c_β ≠ 0`
has `ν = −m − |β|`. -/
theorem eulerD_pointD_eq_smul_iff {s : Finset (Fin m → ℕ)} {c : (Fin m → ℕ) → ComplexClifford m}
    (hc : ∀ β ∉ s, c β = 0) (ν : ℂ) :
    eulerD (pointD s c) = ν • pointD s c ↔
      ∀ β, c β ≠ 0 → ν = -(m : ℂ) - ∑ j, (β j : ℂ) := by
  refine ⟨fun hE => eq_of_eulerD_pointD hc hE, fun hdeg => ?_⟩
  rw [eulerD_pointD, ← pointD_smul]
  congr 1
  funext β
  by_cases hβ : c β = 0
  · simp [hβ]
  · rw [hdeg β hβ]

/-- `P(∇)δ` vanishes only with all its coefficients, read off the moments. -/
theorem pointD_eq_zero_iff {s : Finset (Fin m → ℕ)} {c : (Fin m → ℕ) → ComplexClifford m}
    (hc : ∀ β ∉ s, c β = 0) : pointD s c = 0 ↔ c = 0 := by
  constructor
  · intro h
    funext γ
    have h1 := momentD_pointD hc γ
    rw [h, show momentD γ (0 : CliffordDist m) = 0 by simp [momentD], eq_comm,
      smul_eq_zero] at h1
    exact h1.resolve_left (momentCoeff_ne_zero γ)
  · rintro rfl
    refine Finset.sum_eq_zero fun β _ => ?_
    ext φ
    simp

/-- A `P(∇)δ` homogeneous of a degree outside `{−m − j}` vanishes. -/
theorem pointD_eq_zero_of_eulerD {s : Finset (Fin m → ℕ)} {c : (Fin m → ℕ) → ComplexClifford m}
    (hc : ∀ β ∉ s, c β = 0) {ν : ℂ} (hE : eulerD (pointD s c) = ν • pointD s c)
    (hν : ∀ j : ℕ, ν ≠ -(m : ℂ) - j) : pointD s c = 0 := by
  rw [pointD_eq_zero_iff hc]
  funext γ
  by_contra hγ
  exact hν (∑ j, γ j) (by push_cast; exact eq_of_eulerD_pointD hc hE γ hγ)

/-- **Homogeneous null-solutions, for any operator** whose null-solutions are the `P(∇)δ` with a
coefficient condition `K`: those homogeneous of degree `μ` have every term of degree
`|β| = −m − μ`. -/
theorem eq_zero_and_eulerD_iff_of_pointD_kernel {L : CliffordDist m →ₗ[ℂ] CliffordDist m}
    {K : ((Fin m → ℕ) → ComplexClifford m) → Prop} {S : CliffordDist m}
    (hker : L S = 0 ↔ ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
      (∀ β ∉ s, c β = 0) ∧ K c ∧ S = pointD s c) (μ : ℂ) :
    (L S = 0 ∧ eulerD S = μ • S) ↔
      ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
        (∀ β ∉ s, c β = 0) ∧ K c ∧
          (∀ β, c β ≠ 0 → μ = -(m : ℂ) - ∑ j, (β j : ℂ)) ∧ S = pointD s c := by
  constructor
  · rintro ⟨hx, hE⟩
    obtain ⟨s, c, hc, hK, rfl⟩ := hker.1 hx
    exact ⟨s, c, hc, hK, (eulerD_pointD_eq_smul_iff hc μ).1 hE, rfl⟩
  · rintro ⟨s, c, hc, hK, hdeg, rfl⟩
    exact ⟨hker.2 ⟨s, c, hc, hK, rfl⟩, (eulerD_pointD_eq_smul_iff hc μ).2 hdeg⟩

/-- **The homogeneous null-solutions of `x`**: a continuous `S` solves `xS = 0` and is homogeneous
of degree `μ` if and only if `S = P(∇)δ` with `P` left monogenic and every term `ξ^βc_β` of `P`
with `c_β ≠ 0` of degree `|β| = −m − μ`. -/
theorem vecMulD_eq_zero_and_eulerD_iff {S : CliffordDist m} (hS : IsContinuousD S) (μ : ℂ) :
    (vecMulD S = 0 ∧ eulerD S = μ • S) ↔
      ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
        (∀ β ∉ s, c β = 0) ∧ IsMonogenicCoeff c ∧
          (∀ β, c β ≠ 0 → μ = -(m : ℂ) - ∑ j, (β j : ℂ)) ∧ S = pointD s c :=
  eq_zero_and_eulerD_iff_of_pointD_kernel (vecMulD_eq_zero_iff hS) μ

/-- **The homogeneous null-solutions of `r²`**: a continuous `S` solves `r²S = 0` and is
homogeneous of degree `μ` if and only if `S = P(∇)δ` with `P` harmonic and every term of `P` of
degree `|β| = −m − μ`. -/
theorem normSqMulD_eq_zero_and_eulerD_iff {S : CliffordDist m} (hS : IsContinuousD S) (μ : ℂ) :
    (normSqMulD S = 0 ∧ eulerD S = μ • S) ↔
      ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
        (∀ β ∉ s, c β = 0) ∧ IsHarmonicCoeff c ∧
          (∀ β, c β ≠ 0 → μ = -(m : ℂ) - ∑ j, (β j : ℂ)) ∧ S = pointD s c :=
  eq_zero_and_eulerD_iff_of_pointD_kernel (normSqMulD_eq_zero_iff hS) μ

/-! ## Helpers -/

section

open ClassicalAnalysis Finset

theorem sum_add_single (α : Fin m → ℕ) (i : Fin m) (t : ℕ) :
    ∑ k, (α + Pi.single i t : Fin m → ℕ) k = ∑ k, α k + t := by
  simp [Finset.sum_add_distrib]

private theorem pointD_sub_smul (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m)
    (d : (Fin m → ℕ) → ℂ) (μ : ℂ) :
    pointD s (fun β => d β • c β) - μ • pointD s c = pointD s (fun β => (d β - μ) • c β) := by
  rw [pointD, pointD, pointD, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  ext φ
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, rmulD_apply, sub_smul]
  rw [mul_sub, mul_smul_comm, mul_smul_comm]

/-- `E − ν` on `P(∇)δ`: the coefficient `c_β` times `−m − |β| − ν`. -/
theorem eulerD_sub_smul_pointD (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m)
    (ν : ℂ) :
    eulerD (pointD s c) - ν • pointD s c =
      pointD s (fun β => (-(m : ℂ) - ∑ j, (β j : ℂ) - ν) • c β) := by
  rw [eulerD_pointD, pointD_sub_smul]

theorem normSqMulD_eulerD (S : CliffordDist m) :
    normSqMulD (eulerD S) = eulerD (normSqMulD S) - (2 : ℂ) • normSqMulD S := by
  rw [normSqMulD_apply, normSqMulD_apply, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eulerD_coordMulD, eulerD_coordMulD, map_add]
  module

/-- Two members of `[r⁻²T]` differ by a null-solution of `r²`. -/
theorem sub_mem_divNormSq_zero {S₁ S₂ T : CliffordDist m} (h₁ : S₁ ∈ divNormSq T)
    (h₂ : S₂ ∈ divNormSq T) : normSqMulD (S₁ - S₂) = 0 := by
  rw [mem_divNormSq] at h₁ h₂
  rw [map_sub, h₁, h₂, sub_self]

theorem momentD_sub (γ : Fin m → ℕ) (A B : CliffordDist m) :
    momentD γ (A - B) = momentD γ A - momentD γ B := by
  simp [momentD, map_sub]

/-! ## Cancelling `eⱼ` -/

private theorem lmulD_cliffordE_lmulD_cliffordE (j : Fin m) (Y : CliffordDist m) :
    lmulD (cliffordE j) (lmulD (cliffordE j) Y) = -Y := by
  rw [lmulD_lmulD, cliffordE_mul_self, lmulD_neg, lmulD_one]

theorem rmulD_cliffordE_rmulD_cliffordE (j : Fin m) (Y : CliffordDist m) :
    rmulD (cliffordE j) (rmulD (cliffordE j) Y) = -Y := by
  rw [rmulD_rmulD, cliffordE_mul_self, rmulD_neg, rmulD_one]

theorem eq_zero_of_lmulD_cliffordE_eq_zero {j : Fin m} {Y : CliffordDist m}
    (h : lmulD (cliffordE j) Y = 0) : Y = 0 := by
  rw [← neg_eq_zero, ← lmulD_cliffordE_lmulD_cliffordE j Y, h, map_zero]

theorem eq_zero_of_rmulD_cliffordE_eq_zero {j : Fin m} {Y : CliffordDist m}
    (h : rmulD (cliffordE j) Y = 0) : Y = 0 := by
  rw [← neg_eq_zero, ← rmulD_cliffordE_rmulD_cliffordE j Y, h, map_zero]

theorem eq_zero_of_cliffordE_mul_eq_zero {j : Fin m} {a : ComplexClifford m}
    (h : cliffordE j * a = 0) : a = 0 := by
  rw [← neg_eq_zero, ← neg_one_mul, ← cliffordE_mul_self j, mul_assoc, h, mul_zero]

/-! ## Homogeneity of signumdistributions -/

/-- **Homogeneity of a signumdistribution**: `E^∨ˢU = kˢU`. -/
def IsHomogeneousS (k : ℂ) (S : CliffordSignum m) : Prop := signumPartner eulerD S = k • S

/-- `ˢU` is homogeneous of degree `k` iff `ˢU^∧` is. -/
theorem isHomogeneousS_iff {k : ℂ} {S : CliffordSignum m} :
    IsHomogeneousS k S ↔ IsHomogeneousD k (wedge S) := by
  rw [IsHomogeneousS, IsHomogeneousD, signumPartner_apply]
  constructor
  · intro h
    simpa using congrArg wedge h
  · intro h
    rw [h, map_smul, vee_wedge]

end

end DivisionByX
