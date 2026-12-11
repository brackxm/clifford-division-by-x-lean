/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import DivisionByX.Kernel.PointMultiplication
import DivisionByX.Kernel.HomogeneousPoint
import DivisionByX.Kernel.PredicateClosure
import DivisionByX.Powers.PowerSolutions
import DivisionByX.Powers.NullSolutions

/-!
# Existence of homogeneous solutions for `xⁿ` and `r^{2n}`, at every degree

Proposition 6.3, the power form of Proposition 5.6. With `S₀` a continuous solution of `xⁿS = T`,
`T` homogeneous of degree `μ`, put `ν = μ − n` and `R = (E − ν)S₀`. Since `xⁿ(ES) = E(xⁿS) − n xⁿS`,
`R` is a null-solution of `xⁿ`, some `P(∇)δ` with `∂_ξⁿP = 0`. `E − ν` multiplies the coefficient
`c_β` by `d_β = −m − |β| − ν`, which depends on `|β|` only, and rescaling the homogeneous parts of
`P` keeps `∂_ξⁿP = 0` (`iterate_diracXiCoeff_degScale`). So a homogeneous solution exists if and
only if the coefficients of `R` with `d_β = 0` vanish, that is, iff the moments `mom_β(R)` vanish
for `−m − |β| = ν` (`exists_homogeneous_vecMulD_iterate_iff`). Likewise for `r^{2n}`, with
`ν = μ − 2n` (`exists_homogeneous_normSqMulD_iterate_iff`). Both are instances of
`exists_isHomogeneousD_iff_momentD_eq_zero_of_pointD_kernel`, which takes the operator's point
kernel as a hypothesis.

Off the exceptional degrees the condition is vacuous, so a homogeneous solution exists and, with
Theorem 6.2, is unique (`exists_homogeneous_vecMulD_iterate`,
`exists_homogeneous_normSqMulD_iterate`, `existsUnique_homogeneous_vecMulD_iterate`,
`existsUnique_homogeneous_normSqMulD_iterate`); Proposition 5.6 and Proposition 5.5 are the case
`n = 1` (`DivisionByX.Existence.MomentObstruction`). The rescaling is `degScale`, with the weight
`invWeight` dividing `E − ν` away (`eulerD_sub_smul_pointD_invWeight`).
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis ClassicalAnalysis

variable {m : ℕ}

/-! ## Rescaling by degree -/

/-- Multiply each coefficient `c_β` by `w(|β|)`. -/
private noncomputable def degScale (w : ℕ → ℂ) (c : (Fin m → ℕ) → ComplexClifford m) :
    (Fin m → ℕ) → ComplexClifford m :=
  fun β => w (∑ j, β j) • c β

private theorem diracXiCoeff_degScale (w : ℕ → ℂ) (c : (Fin m → ℕ) → ComplexClifford m) :
    diracXiCoeff (degScale w c) = degScale (fun d => w (d + 1)) (diracXiCoeff c) := by
  funext γ
  simp only [diracXiCoeff, degScale, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_add_single, mul_smul_comm, smul_comm]

private theorem lapXiCoeff_degScale (w : ℕ → ℂ) (c : (Fin m → ℕ) → ComplexClifford m) :
    lapXiCoeff (degScale w c) = degScale (fun d => w (d + 2)) (lapXiCoeff c) := by
  funext γ
  simp only [lapXiCoeff, degScale, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_add_single, sum_add_single, smul_comm]

/-- **Rescaling the homogeneous parts commutes with `∂_ξⁿ`**. -/
private theorem iterate_diracXiCoeff_degScale (n : ℕ) (w : ℕ → ℂ)
    (c : (Fin m → ℕ) → ComplexClifford m) :
    diracXiCoeff^[n] (degScale w c) = degScale (fun d => w (d + n)) (diracXiCoeff^[n] c) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, diracXiCoeff_degScale, Function.iterate_succ_apply']
    congr 2
    funext d
    congr 1
    omega

/-- **Rescaling the homogeneous parts commutes with `Δ_ξⁿ`**. -/
private theorem iterate_lapXiCoeff_degScale (n : ℕ) (w : ℕ → ℂ)
    (c : (Fin m → ℕ) → ComplexClifford m) :
    lapXiCoeff^[n] (degScale w c) =
      degScale (fun d => w (d + 2 * n)) (lapXiCoeff^[n] c) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, lapXiCoeff_degScale, Function.iterate_succ_apply']
    congr 2
    funext d
    congr 1
    omega

private theorem degScale_zero (w : ℕ → ℂ) : degScale w
    (0 : (Fin m → ℕ) → ComplexClifford m) = 0 := by
  funext β; simp [degScale]

/-! ## The criteria -/

/-- The weight dividing `E − ν` away where possible. -/
private noncomputable def invWeight (m : ℕ) (ν : ℂ) : ℕ → ℂ :=
  fun d => (-(m : ℂ) - d - ν)⁻¹

/-- Dividing `R = P(∇)δ` by `E − ν`, given that `R` has no coefficients with `d_β = 0`. -/
private theorem eulerD_sub_smul_pointD_invWeight (s : Finset (Fin m → ℕ))
    {c : (Fin m → ℕ) → ComplexClifford m} {ν : ℂ}
    (hc : ∀ β, -(m : ℂ) - ∑ j, (β j : ℂ) = ν → c β = 0) :
    eulerD (pointD s (degScale (invWeight m ν) c)) - ν • pointD s (degScale (invWeight m ν) c) =
      pointD s c := by
  rw [eulerD_sub_smul_pointD]
  congr 1
  funext β
  simp only [degScale, invWeight, smul_smul]
  by_cases hβ : -(m : ℂ) - ∑ j, (β j : ℂ) = ν
  · rw [hc β hβ, smul_zero]
  · push_cast
    rw [mul_inv_cancel₀ (sub_ne_zero.2 hβ), one_smul]

/-- **The moment test for an operator with a point kernel**: let `L` be additive, with continuous
null-solutions the `P(∇)δ` whose coefficients satisfy `K`, and `K` stable under
rescaling by degree. If `S₀` is continuous and `L((E − ν)S₀) = 0`, then `LS = LS₀` has a continuous
solution homogeneous of degree `ν` iff `mom_β((E − ν)S₀) = 0` for every `β` with `−m − |β| = ν`. -/
private theorem exists_isHomogeneousD_iff_momentD_eq_zero_of_pointD_kernel
    {L : CliffordDist m → CliffordDist m}
    {K : ((Fin m → ℕ) → ComplexClifford m) → Prop}
    (hL : ∀ A B, L (A - B) = L A - L B)
    (hker : ∀ {S}, IsContinuousD S →
      (L S = 0 ↔ ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
        (∀ β ∉ s, c β = 0) ∧ K c ∧ S = pointD s c))
    (hK : ∀ w c, K c → K (degScale w c)) {ν : ℂ} {S₀ : CliffordDist m}
    (hc₀ : IsContinuousD S₀) (hR0 : L (eulerD S₀ - ν • S₀) = 0) :
    (∃ S, L S = L S₀ ∧ IsContinuousD S ∧ IsHomogeneousD ν S) ↔
      ∀ β : Fin m → ℕ, -(m : ℂ) - ∑ j, (β j : ℂ) = ν → momentD β (eulerD S₀ - ν • S₀) = 0 := by
  obtain ⟨s, c, hcs, hk, hR⟩ := (hker (hc₀.eulerD.sub (hc₀.smul _))).1 hR0
  constructor
  · rintro ⟨S, hS, hSc, hSh⟩ β hβ
    obtain ⟨s', c', hcs', -, hN⟩ :=
      (hker (hc₀.sub hSc)).1 (by rw [hL, hS, sub_self])
    have hRN : eulerD S₀ - ν • S₀ = eulerD (S₀ - S) - ν • (S₀ - S) := by
      rw [map_sub, smul_sub, hSh]
      abel
    rw [hRN, hN, eulerD_sub_smul_pointD,
      momentD_pointD (fun γ hγ => by simp [hcs' γ hγ]), hβ, sub_self, zero_smul, smul_zero]
  · intro hmom
    have hc0 : ∀ β, -(m : ℂ) - ∑ j, (β j : ℂ) = ν → c β = 0 := fun β hβ => by
      have h1 := hmom β hβ
      rw [hR, momentD_pointD hcs, smul_eq_zero] at h1
      exact h1.resolve_left (momentCoeff_ne_zero β)
    set Q := pointD s (degScale (invWeight m ν) c)
    have hQs : ∀ β ∉ s, degScale (invWeight m ν) c β = 0 := fun β hβ => by
      simp [degScale, hcs β hβ]
    have hQ : L Q = 0 := (hker (isContinuousD_pointD _ _)).2 ⟨s, _, hQs, hK _ c hk, rfl⟩
    refine ⟨S₀ - Q, by rw [hL, hQ, sub_zero], hc₀.sub (isContinuousD_pointD _ _), ?_⟩
    rw [IsHomogeneousD, map_sub, smul_sub, ← sub_eq_zero]
    have : eulerD S₀ - eulerD Q - (ν • S₀ - ν • Q) =
        eulerD S₀ - ν • S₀ - (eulerD Q - ν • Q) := by abel
    rw [this, eulerD_sub_smul_pointD_invWeight s hc0, ← hR, sub_self]

/-- **Proposition 6.3, `xⁿ`** (`m ≥ 1`): with `S₀` a continuous solution of `xⁿS = T`, `T`
homogeneous of degree `μ`, `xⁿS = T` has a continuous solution homogeneous of degree `μ − n` iff the
moments `mom_β((E − (μ − n))S₀)` vanish for every `β` with `−m − |β| = μ − n`. -/
theorem exists_homogeneous_vecMulD_iterate_iff (hm : 0 < m) (n : ℕ) {μ : ℂ}
    {T S₀ : CliffordDist m} (h₀ : vecMulD^[n] S₀ = T) (hc₀ : IsContinuousD S₀)
    (hT : IsHomogeneousD μ T) :
    (∃ S, vecMulD^[n] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (μ - n) S) ↔
      ∀ β : Fin m → ℕ, -(m : ℂ) - ∑ j, (β j : ℂ) = μ - n →
        momentD β (eulerD S₀ - (μ - n) • S₀) = 0 := by
  subst h₀
  refine exists_isHomogeneousD_iff_momentD_eq_zero_of_pointD_kernel (iterate_map_sub vecMulD n)
    (vecMulD_iterate_eq_zero_iff hm n) (fun w c hc => ?_) hc₀ ?_
  · rw [iterate_diracXiCoeff_degScale, hc, degScale_zero]
  · rw [iterate_map_sub vecMulD, linearMap_iterate_smul vecMulD, vecMulD_iterate_eulerD, hT]
    module

/-- **Proposition 6.3, `r^{2n}`** (`m ≥ 1`): with `S₀` a continuous solution of `r^{2n}S = T`, `T`
homogeneous of degree `μ`, a continuous solution homogeneous of degree `μ − 2n` exists iff the
moments `mom_β((E − (μ − 2n))S₀)` vanish for every `β` with `−m − |β| = μ − 2n`. -/
theorem exists_homogeneous_normSqMulD_iterate_iff (hm : 0 < m) (n : ℕ) {μ : ℂ}
    {T S₀ : CliffordDist m} (h₀ : normSqMulD^[n] S₀ = T) (hc₀ : IsContinuousD S₀)
    (hT : IsHomogeneousD μ T) :
    (∃ S, normSqMulD^[n] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (μ - 2 * n) S) ↔
      ∀ β : Fin m → ℕ, -(m : ℂ) - ∑ j, (β j : ℂ) = μ - 2 * n →
        momentD β (eulerD S₀ - (μ - 2 * n) • S₀) = 0 := by
  subst h₀
  refine exists_isHomogeneousD_iff_momentD_eq_zero_of_pointD_kernel (iterate_map_sub normSqMulD n)
    (normSqMulD_iterate_eq_zero_iff hm n) (fun w c hc => ?_) hc₀ ?_
  · rw [iterate_lapXiCoeff_degScale, hc, degScale_zero]
  · rw [iterate_map_sub normSqMulD, linearMap_iterate_smul normSqMulD, normSqMulD_iterate_eulerD,
    hT]
    module

/-! ## Existence off the exceptional degrees -/

/-- **Existence for `x⁻ⁿ` off `{n − m − j}`** (`m ≥ 1`): for `T` continuous and homogeneous of
degree `k ∉ {n − m − j}`, `xⁿS = T` has a continuous solution homogeneous of degree `k − n`; the
moment condition of `exists_homogeneous_vecMulD_iterate_iff` is vacuous. -/
private theorem exists_homogeneous_vecMulD_iterate (hm : 0 < m) (n : ℕ) {k : ℂ}
    (hk : ∀ j : ℕ, k ≠ n - m - j) {T : CliffordDist m} (hTc : IsContinuousD T)
    (hT : IsHomogeneousD k T) :
    ∃ S, vecMulD^[n] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (k - n) S := by
  obtain ⟨S₀, hc₀, h₀⟩ := exists_isContinuousD_vecMulD_iterate_eq hm n hTc
  exact (exists_homogeneous_vecMulD_iterate_iff hm n h₀ hc₀ hT).2 fun β hβ =>
    absurd (by push_cast; linear_combination -hβ) (hk (∑ j, β j))

/-- **Existence for `r^{−2n}` off `{2n − m − j}`** (`m ≥ 1`). -/
private theorem exists_homogeneous_normSqMulD_iterate (hm : 0 < m) (n : ℕ) {k : ℂ}
    (hk : ∀ j : ℕ, k ≠ 2 * n - m - j) {T : CliffordDist m} (hTc : IsContinuousD T)
    (hT : IsHomogeneousD k T) :
    ∃ S, normSqMulD^[n] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (k - 2 * n) S := by
  obtain ⟨S₀, hc₀, h₀⟩ := exists_isContinuousD_normSqMulD_iterate_eq hm n hTc
  exact (exists_homogeneous_normSqMulD_iterate_iff hm n h₀ hc₀ hT).2 fun β hβ =>
    absurd (by push_cast; linear_combination -hβ) (hk (∑ j, β j))

/-- **Exactly one homogeneous `x⁻ⁿT` off `{n − m − j}`** (`m ≥ 1`). -/
theorem existsUnique_homogeneous_vecMulD_iterate (hm : 0 < m) (n : ℕ) {k : ℂ}
    (hk : ∀ j : ℕ, k ≠ n - m - j) {T : CliffordDist m} (hTc : IsContinuousD T)
    (hT : IsHomogeneousD k T) :
    ∃! S, vecMulD^[n] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (k - n) S := by
  obtain ⟨S, hS⟩ := exists_homogeneous_vecMulD_iterate hm n hk hTc hT
  exact ⟨S, hS, fun S' hS' => subsingleton_vecMulD_iterate_isHomogeneousD hm n hk T hS' hS⟩

/-- **Exactly one homogeneous `r^{−2n}T` off `{2n − m − j}`** (`m ≥ 1`). -/
theorem existsUnique_homogeneous_normSqMulD_iterate (hm : 0 < m) (n : ℕ) {k : ℂ}
    (hk : ∀ j : ℕ, k ≠ 2 * n - m - j) {T : CliffordDist m} (hTc : IsContinuousD T)
    (hT : IsHomogeneousD k T) :
    ∃! S, normSqMulD^[n] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (k - 2 * n) S := by
  obtain ⟨S, hS⟩ := exists_homogeneous_normSqMulD_iterate hm n hk hTc hT
  exact ⟨S, hS, fun S' hS' => subsingleton_normSqMulD_iterate_isHomogeneousD hm n hk T hS' hS⟩

end DivisionByX
