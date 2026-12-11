/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.DivisionProblems
import DivisionByX.Kernel.HomogeneousPoint

/-!
# Lemma 3.1 as identities of distributions, and the coset reading

* `diracXiCoeff`, `lapXiCoeff`, `shiftOne`, `shiftTwo`, `diracXiCoeff_eq_zero`,
  `lapXiCoeff_eq_zero` — the coefficients of `∂_ξP` and `Δ_ξP` and finite sets carrying their
  supports;
* `vecMulD_pointD` — `x P(∇)δ = −(∂_ξP)(∇)δ`;
* `normSqMulD_pointD` — `r² P(∇)δ = (Δ_ξP)(∇)δ`;
* `add_kerVecMulWitness_mem_divX_and_ne` — for `m ≥ 2` and any solution `S` of `xS = T`, also
  `S + N₀` solves it, and the cosets `S + δc` and `S + N₀ + δc'` are disjoint: read as a definition,
  the printed `x⁻¹T = S + δc` would depend on the choice of `S`;
* `pointD_congr` — point distributions with the same coefficients agree;
* `isVanishingOn_add`, `isVanishingOn_neg` — sums and negatives of distributions supported at the
  origin are supported at the origin;
* `eq_and_isContinuousD_iff_of_pointD_kernel` — for an additive operator whose continuous
  null-solutions are point distributions, all continuous solutions are one of them plus such a point
  distribution.

The library proves the first two identities through their moments (`momentD_vecMulD_pointD`,
`momentD_normSqMulD_pointD`); here they are recovered as equalities of distributions, since a
continuous distribution supported at the origin is determined by its moments.
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis

variable {m : ℕ}

/-- The coefficients of `∂_ξP` for `P = ∑_β ξ^β c_β`: `γ ↦ ∑ⱼ (γⱼ + 1) eⱼ c_{γ+εⱼ}`. -/
noncomputable def diracXiCoeff (c : (Fin m → ℕ) → ComplexClifford m) :
    (Fin m → ℕ) → ComplexClifford m :=
  fun γ => ∑ j, ((γ j : ℂ) + 1) • (cliffordE j * c (γ + Pi.single j 1))

/-- The coefficients of `Δ_ξP`: `γ ↦ ∑ⱼ (γⱼ + 1)(γⱼ + 2) c_{γ+2εⱼ}`. -/
noncomputable def lapXiCoeff (c : (Fin m → ℕ) → ComplexClifford m) :
    (Fin m → ℕ) → ComplexClifford m :=
  fun γ => ∑ j, (((γ j : ℂ) + 1) * ((γ j : ℂ) + 2)) • c (γ + Pi.single j 1 + Pi.single j 1)

/-- A finite set carrying the support of `diracXiCoeff c`. -/
noncomputable def shiftOne (s : Finset (Fin m → ℕ)) : Finset (Fin m → ℕ) :=
  s.biUnion fun β => Finset.univ.image fun j => β - Pi.single j 1

/-- A finite set carrying the support of `lapXiCoeff c`. -/
noncomputable def shiftTwo (s : Finset (Fin m → ℕ)) : Finset (Fin m → ℕ) :=
  s.biUnion fun β => Finset.univ.image fun j => β - Pi.single j 1 - Pi.single j 1

private theorem add_single_sub_single (γ : Fin m → ℕ) (j : Fin m) :
    γ + Pi.single j 1 - Pi.single j 1 = γ := by
  funext k
  simp

theorem diracXiCoeff_eq_zero {s : Finset (Fin m → ℕ)} {c : (Fin m → ℕ) → ComplexClifford m}
    (hc : ∀ β ∉ s, c β = 0) (γ : Fin m → ℕ) (hγ : γ ∉ shiftOne s) : diracXiCoeff c γ = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have : γ + Pi.single j 1 ∉ s := fun h => hγ <| Finset.mem_biUnion.2
    ⟨_, h, Finset.mem_image.2 ⟨j, Finset.mem_univ _, add_single_sub_single γ j⟩⟩
  rw [hc _ this, mul_zero, smul_zero]

theorem lapXiCoeff_eq_zero {s : Finset (Fin m → ℕ)} {c : (Fin m → ℕ) → ComplexClifford m}
    (hc : ∀ β ∉ s, c β = 0) (γ : Fin m → ℕ) (hγ : γ ∉ shiftTwo s) : lapXiCoeff c γ = 0 := by
  refine Finset.sum_eq_zero fun j _ => ?_
  have : γ + Pi.single j 1 + Pi.single j 1 ∉ s := fun h => hγ <| Finset.mem_biUnion.2
    ⟨_, h, Finset.mem_image.2 ⟨j, Finset.mem_univ _, by
      rw [add_single_sub_single, add_single_sub_single]⟩⟩
  rw [hc _ this, smul_zero]

private theorem isVanishingOn_add {A B : CliffordDist m} (hA : Distribution.IsVanishingOn A {0}ᶜ)
    (hB : Distribution.IsVanishingOn B {0}ᶜ) : Distribution.IsVanishingOn (A + B) {0}ᶜ :=
  fun φ hφ => by rw [LinearMap.add_apply, hA φ hφ, hB φ hφ, add_zero]

theorem isVanishingOn_neg {A : CliffordDist m} (hA : Distribution.IsVanishingOn A {0}ᶜ) :
    Distribution.IsVanishingOn (-A) {0}ᶜ :=
  fun φ hφ => by rw [LinearMap.neg_apply, hA φ hφ, neg_zero]

/-- **Lemma 3.1, first identity**: `x P(∇)δ = −(∂_ξP)(∇)δ`. -/
theorem vecMulD_pointD {s : Finset (Fin m → ℕ)} {c : (Fin m → ℕ) → ComplexClifford m}
    (hc : ∀ β ∉ s, c β = 0) :
    vecMulD (pointD s c) = -pointD (shiftOne s) (diracXiCoeff c) := by
  rw [eq_neg_iff_add_eq_zero]
  refine eq_zero_of_momentD_eq_zero ((isContinuousD_pointD s c).vecMulD.add
    (isContinuousD_pointD _ _)) (isVanishingOn_add (isVanishingOn_vecMulD
    (isVanishingOn_pointD s c)) (isVanishingOn_pointD _ _)) fun γ => ?_
  rw [momentD_add, momentD_vecMulD_pointD hc, momentD_pointD (diracXiCoeff_eq_zero hc), neg_smul]
  exact neg_add_cancel _

/-- **Lemma 3.1, second identity**: `r² P(∇)δ = (Δ_ξP)(∇)δ`. -/
theorem normSqMulD_pointD {s : Finset (Fin m → ℕ)} {c : (Fin m → ℕ) → ComplexClifford m}
    (hc : ∀ β ∉ s, c β = 0) :
    normSqMulD (pointD s c) = pointD (shiftTwo s) (lapXiCoeff c) := by
  rw [← sub_eq_zero]
  have hnsq := normSqMulD_eq_neg_vecMulD_vecMulD (pointD s c)
  refine eq_zero_of_momentD_eq_zero ?_ ?_ fun γ => ?_
  · rw [hnsq, sub_eq_add_neg]
    exact ((isContinuousD_pointD s c).vecMulD.vecMulD.neg).add (isContinuousD_pointD _ _).neg
  · rw [hnsq, sub_eq_add_neg]
    exact isVanishingOn_add (isVanishingOn_neg (isVanishingOn_vecMulD (isVanishingOn_vecMulD
      (isVanishingOn_pointD s c)))) (isVanishingOn_neg (isVanishingOn_pointD _ _))
  · rw [momentD_sub, momentD_normSqMulD_pointD hc, momentD_pointD (lapXiCoeff_eq_zero hc)]
    exact sub_self _

/-- **The coset reading depends on the solution** (`m ≥ 2`): for every solution `S` of `xS = T`,
`S + N₀` is another one, and no `S + δc` equals any `S + N₀ + δc'`. -/
theorem add_kerVecMulWitness_mem_divX_and_ne (hm : 2 ≤ m) {T S : CliffordDist m} (hS : S ∈ divX T) :
    S + kerVecMulWitness (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ ∈ divX T ∧
      ∀ c c' : ComplexClifford m,
        S + rmulD c (deltaD m) ≠
          S + kerVecMulWitness (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ + rmulD c' (deltaD m) := by
  refine ⟨?_, fun c c' h => ?_⟩
  · rw [mem_divX] at hS ⊢
    rw [map_add, hS, vecMulD_kerVecMulWitness (by simp [Fin.ext_iff]), add_zero]
  · apply kerVecMulWitness_ne_rmulD_deltaD hm (c - c')
    rw [add_assoc, add_right_inj] at h
    rw [rmulD_sub_left, h]
    abel

/-- Two point distributions with the same coefficients agree. -/
theorem pointD_congr {s s' : Finset (Fin m → ℕ)} {c c' : (Fin m → ℕ) → ComplexClifford m}
    (hc : ∀ β ∉ s, c β = 0) (hc' : ∀ β ∉ s', c' β = 0) (h : ∀ γ, c γ = c' γ) :
    pointD s c = pointD s' c' := by
  rw [← sub_eq_zero]
  refine eq_zero_of_momentD_eq_zero ?_ ?_ fun γ => ?_
  · rw [sub_eq_add_neg]
    exact (isContinuousD_pointD _ _).add (isContinuousD_pointD _ _).neg
  · rw [sub_eq_add_neg]
    exact isVanishingOn_add (isVanishingOn_pointD _ _)
      (isVanishingOn_neg (isVanishingOn_pointD _ _))
  · rw [momentD_sub, momentD_pointD hc, momentD_pointD hc', h, sub_self]

/-! ## Operators with a point kernel -/

/-- **All solutions, for an operator with a point kernel**: if `L` is additive and its continuous
null-solutions are the `P(∇)δ` whose coefficients satisfy `K`, then for `S₁` continuous the
continuous solutions of `LS = LS₁` are the `S₁ + P(∇)δ` with `K` holding for `P`. -/
theorem eq_and_isContinuousD_iff_of_pointD_kernel {L : CliffordDist m → CliffordDist m}
    {K : ((Fin m → ℕ) → ComplexClifford m) → Prop} (hL : ∀ A B, L (A - B) = L A - L B)
    (hker : ∀ {S}, IsContinuousD S →
      (L S = 0 ↔ ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
        (∀ β ∉ s, c β = 0) ∧ K c ∧ S = pointD s c))
    {S₁ : CliffordDist m} (hc₁ : IsContinuousD S₁) (S : CliffordDist m) :
    (L S = L S₁ ∧ IsContinuousD S) ↔
      ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
        (∀ β ∉ s, c β = 0) ∧ K c ∧ S = S₁ + pointD s c := by
  constructor
  · rintro ⟨hS, hc⟩
    obtain ⟨s, c, hcs, hk, hD⟩ := (hker (hc.sub hc₁)).1 (by rw [hL, hS, sub_self])
    exact ⟨s, c, hcs, hk, by rw [← hD]; abel⟩
  · rintro ⟨s, c, hcs, hk, rfl⟩
    have h0 := (hker (isContinuousD_pointD s c)).2 ⟨s, c, hcs, hk, rfl⟩
    have h := hL (S₁ + pointD s c) (pointD s c)
    rw [add_sub_cancel_right, h0, sub_zero] at h
    exact ⟨h.symm, hc₁.add (isContinuousD_pointD s c)⟩

end DivisionByX
