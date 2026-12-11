/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.PointSupportClasses
import DivisionByX.DimensionOne.DeltaNullSolutions
import DivisionByX.Kernel.HomogeneousPoint
import DivisionByX.Kernel.DegreeOne
import DivisionByX.Uniqueness.SymmetryConditions

/-!
# [Bra24a, Definition 10] in dimension one (Proposition A.5)

[Bra24a, Definition 10] calls a distribution radial if it depends only on `r = |x|`, and
signum-radial if its associated signumdistribution `ωT` is radial. For `m = 1`, `r = |x|` and
`ω = sgn x`, so these read: `T` even (`IsEvenD`, `⟨T, φ(−·)⟩ = ⟨T, φ⟩`), respectively `T` odd
(`IsOddD`, `⟨T, φ(−·)⟩ = −⟨T, φ⟩`). Under this reading, with the symmetry imposed on the solution
(and, for (iv), (v), continuity), [Bra24a, §6 (i), (iv), (v)] hold for `m = 1` with exactly the
printed exceptions,
in contrast to Proposition A.3, where the symmetry conditions `L_jkT = 0`, `ΓT = (m − 1)T` of
Theorem 5.9 are void for `m = 1`. The null-solutions match Definition 10: every `δc` is even and
every `∂δc` is odd (`isEvenD_deltaD`, `isEvenD_rmulD_deltaD`, `isOddD_coordDerivD_deltaD`,
`isOddD_rmulD_coordDerivD_deltaD`, `isOddD_diracDeltaPow_one`); `∂ⱼ` exchanges the parities
(`IsEvenD.coordDerivD`, `IsOddD.coordDerivD`), both classes are closed under sums, differences and
scalars (`IsEvenD.add`, `IsOddD.add`, …) and meet only in `0` (`IsEvenD.eq_zero_of_isOddD`), and
`T_λ` is even, `U_λ` odd (`isEvenD_distT`, `isOddD_distU`).

* `exists_eq_add_of_normSqMulD_eq_zero_of_one`, `exists_sub_eq_of_mem_divNormSq_of_one` — for
  `m = 1` the continuous null-solutions of `r²` are the `δc + ∂₁δc'`, and two continuous members of
  `[r⁻²T]` differ by one of them;
* `eq_of_sub_eq_rmulD_deltaD_of_isOddD`, `eq_of_sub_eq_of_isEvenD_of_one`,
  `eq_of_sub_eq_of_isOddD_of_one` — two odd distributions differing by some `δc` agree, and so do
  two even (odd) ones homogeneous of a degree `μ ≠ −1` (`μ ≠ −2`) differing by some `δc + ∂₁δc'`;
* `subsingleton_divX_isOddD_of_one` — (i): `[x⁻¹T]` has at most one odd member, continuous or not,
  since every null-solution of `x` is some `δc` (Remark 3.5);
* `subsingleton_divNormSq_isEvenD_iff_of_one` — (iv): `[r⁻²T]` has at most one continuous even
  member homogeneous of degree `k − 2` for every `T` iff `k ≠ −m + 2 = 1`;
* `subsingleton_divNormSq_isOddD_iff_of_one` — (v): `[r⁻²T]` has at most one continuous odd
  member homogeneous of degree `k − 2` for every `T` iff `k ≠ −m + 1 = 0`.
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis ClassicalAnalysis

open scoped Distributions

variable {m : ℕ}

/-- **Even**: `⟨T, φ(−·)⟩ = ⟨T, φ⟩`; for `m = 1`, radial in the sense of [Bra24a, Definition 10]. -/
def IsEvenD (T : CliffordDist m) : Prop := ∀ φ, T (testReflect φ) = T φ

/-- **Odd**: `⟨T, φ(−·)⟩ = −⟨T, φ⟩`; for `m = 1`, signum-radial in the sense of
[Bra24a, Definition 10]. -/
def IsOddD (T : CliffordDist m) : Prop := ∀ φ, T (testReflect φ) = -T φ

private theorem testReflect_apply (φ : 𝓓(euclideanOpens m, ℝ)) (x : EuclideanPoint m) :
    testReflect φ x = φ (-x) := rfl

private theorem IsEvenD.sub {A B : CliffordDist m} (hA : IsEvenD A) (hB : IsEvenD B) :
    IsEvenD (A - B) := fun φ => by simp [hA φ, hB φ]

private theorem IsOddD.sub {A B : CliffordDist m} (hA : IsOddD A) (hB : IsOddD B) :
    IsOddD (A - B) := fun φ => by simp [hA φ, hB φ]; abel

/-- A distribution both even and odd vanishes. -/
theorem IsEvenD.eq_zero_of_isOddD {T : CliffordDist m} (he : IsEvenD T) (ho : IsOddD T) :
    T = 0 := by
  ext φ
  have h : T φ = -T φ := (he φ).symm.trans (ho φ)
  have h2 : (2 : ℂ) • T φ = 0 := by
    rw [two_smul]; nth_rewrite 1 [h]; exact neg_add_cancel _
  simpa using (smul_eq_zero.1 h2).resolve_left two_ne_zero

/-- **`δ` is even**: `δ(φ(−·)) = φ(0)`. -/
theorem isEvenD_deltaD : IsEvenD (deltaD m) :=
  fun φ => by simp [testReflect_apply, neg_zero]

/-- **`δc` is even**: `δ(φ(−·)) = φ(0)`. -/
theorem isEvenD_rmulD_deltaD (c : ComplexClifford m) : IsEvenD (rmulD c (deltaD m)) :=
  fun φ => by simp [testReflect_apply, neg_zero]

/-- `∂ⱼ(φ(−·)) = −(∂ⱼφ)(−·)`. -/
private theorem testCoordDeriv_testReflect (j : Fin m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    testCoordDeriv m j (testReflect φ) = -testReflect (testCoordDeriv m j φ) := by
  ext x
  have h := ((φ.contDiff.differentiable (by simp)) (-x)).hasFDerivAt.comp x
    (hasFDerivAt_id x).neg
  have hd : fderiv ℝ (testReflect φ) x = (fderiv ℝ φ (-x)).comp (-ContinuousLinearMap.id ℝ _) := by
    rw [show (⇑(testReflect φ)) = ⇑φ ∘ Neg.neg from rfl, h.fderiv]
  simp [coe_testCoordDeriv, coordDeriv, hd, testReflect_apply]

/-- `xⱼφ(−·) = −(xⱼφ)(−·)`. -/
private theorem testCoordMul_testReflect (j : Fin m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    testCoordMul m j (testReflect φ) = -testReflect (testCoordMul m j φ) := by
  ext x
  simp [coe_testCoordMul, testReflect_apply]

/-- **`∂ⱼ` maps even distributions to odd ones.** -/
theorem IsEvenD.coordDerivD {T : CliffordDist m} (h : IsEvenD T) (j : Fin m) :
    IsOddD (coordDerivD j T) := fun φ => by
  rw [coordDerivD_apply, coordDerivD_apply, testCoordDeriv_testReflect, map_neg, h]

/-- **`∂ⱼ` maps odd distributions to even ones.** -/
theorem IsOddD.coordDerivD {T : CliffordDist m} (h : IsOddD T) (j : Fin m) :
    IsEvenD (coordDerivD j T) := fun φ => by
  rw [coordDerivD_apply, coordDerivD_apply, testCoordDeriv_testReflect, map_neg, h, neg_neg]

theorem IsEvenD.add {A B : CliffordDist m} (hA : IsEvenD A) (hB : IsEvenD B) :
    IsEvenD (A + B) := fun φ => by simp [hA φ, hB φ]

theorem IsOddD.add {A B : CliffordDist m} (hA : IsOddD A) (hB : IsOddD B) :
    IsOddD (A + B) := fun φ => by simp [hA φ, hB φ]; abel

theorem IsEvenD.smul {A : CliffordDist m} (h : IsEvenD A) (k : ℂ) : IsEvenD (k • A) :=
  fun φ => by simp [h φ]

theorem IsOddD.smul {A : CliffordDist m} (h : IsOddD A) (k : ℂ) : IsOddD (k • A) :=
  fun φ => by simp [h φ]

/-- **`∂ⱼδ` is odd**, as `δ` is even. -/
private theorem isOddD_coordDerivD_deltaD (j : Fin m) : IsOddD (coordDerivD j (deltaD m)) :=
  isEvenD_deltaD.coordDerivD j

/-- **`∂ⱼδc` is odd**. -/
theorem isOddD_rmulD_coordDerivD_deltaD (c : ComplexClifford m) (j : Fin m) :
    IsOddD (rmulD c (coordDerivD j (deltaD m))) := fun φ => by
  rw [rmulD_apply, rmulD_apply, isOddD_coordDerivD_deltaD j φ, neg_mul]

/-- **`∂δ = Σⱼ eⱼ∂ⱼδ` is odd**. -/
private theorem isOddD_diracDeltaPow_one : IsOddD (diracDeltaPow m 1) := fun φ => by
  simp [diracDeltaPow, diracD_apply, isOddD_coordDerivD_deltaD _ φ]

/-- **`T_λ` is even** (radial in the sense of [Bra24a, Definition 10] for `m = 1`), for every `λ`:
the spherical mean `Σ⁰[φ]` is even in `r`. -/
theorem isEvenD_distT (s : ℂ) : IsEvenD (distT m s) := fun φ => by
  have : sphereIntegralRadial m ⇑(testReflect φ) = sphereIntegralRadial m ⇑φ :=
    funext fun r => by
      rw [← sphereIntegralRadial_neg φ r]
      simp only [sphereIntegralRadial, testReflect_apply, neg_smul]
  simp only [distT_apply, radialFamilyT, this]

/-- **`U_λ = Σₖ(xₖT_{λ−1})eₖ` is odd**, for every `λ`. -/
theorem isOddD_distU (s : ℂ) : IsOddD (distU m s) := fun φ => by
  rw [distU_eq_sum]
  simp only [LinearMap.sum_apply, rmulD_apply, coordMulD_apply,
    testCoordMul_testReflect, map_neg, isEvenD_distT _ _, neg_mul, Finset.sum_neg_distrib]

/-! ## Differences of null-solutions -/

/-- **Two odd distributions differing by some `δc` agree**: `δc` is even. -/
theorem eq_of_sub_eq_rmulD_deltaD_of_isOddD {S₁ S₂ : CliffordDist m} {c : ComplexClifford m}
    (hc : S₁ - S₂ = rmulD c (deltaD m)) (h₁ : IsOddD S₁) (h₂ : IsOddD S₂) : S₁ = S₂ := by
  rw [← sub_eq_zero, hc]
  exact (isEvenD_rmulD_deltaD c).eq_zero_of_isOddD (hc ▸ h₁.sub h₂)

/-- **Two even distributions homogeneous of degree `μ ≠ −1` differing by some `δc + ∂₁δc'`
agree** (`m = 1`): the odd part `∂₁δc'` vanishes, and `δc` has degree `−1`. -/
theorem eq_of_sub_eq_of_isEvenD_of_one {μ : ℂ} (hμ : μ ≠ -1) {S₁ S₂ : CliffordDist 1}
    {c c' : ComplexClifford 1}
    (hD : S₁ - S₂ = rmulD c (deltaD 1) + rmulD c' (coordDerivD 0 (deltaD 1)))
    (he₁ : IsEvenD S₁) (he₂ : IsEvenD S₂) (hh₁ : IsHomogeneousD μ S₁)
    (hh₂ : IsHomogeneousD μ S₂) : S₁ = S₂ := by
  have hB : rmulD c' (coordDerivD 0 (deltaD 1)) = 0 := by
    refine IsEvenD.eq_zero_of_isOddD ?_ (isOddD_rmulD_coordDerivD_deltaD c' 0)
    have := (he₁.sub he₂).sub (isEvenD_rmulD_deltaD c)
    rwa [hD, add_sub_cancel_left] at this
  rw [hB, add_zero] at hD
  have hX := hh₁.sub hh₂
  rw [← sub_eq_zero, hD]
  rw [hD] at hX
  exact rmulD_deltaD_eq_zero_of_eulerD (fun h => hμ (by push_cast at h; exact h)) hX

/-- **Two odd distributions homogeneous of degree `μ ≠ −2` differing by some `δc + ∂₁δc'`
agree** (`m = 1`): the even part `δc` vanishes, and `∂₁δc'` has degree `−2`. -/
theorem eq_of_sub_eq_of_isOddD_of_one {μ : ℂ} (hμ : μ ≠ -2) {S₁ S₂ : CliffordDist 1}
    {c c' : ComplexClifford 1}
    (hD : S₁ - S₂ = rmulD c (deltaD 1) + rmulD c' (coordDerivD 0 (deltaD 1)))
    (ho₁ : IsOddD S₁) (ho₂ : IsOddD S₂) (hh₁ : IsHomogeneousD μ S₁)
    (hh₂ : IsHomogeneousD μ S₂) : S₁ = S₂ := by
  have hA : rmulD c (deltaD 1) = 0 := by
    refine (isEvenD_rmulD_deltaD c).eq_zero_of_isOddD ?_
    have := (ho₁.sub ho₂).sub (isOddD_rmulD_coordDerivD_deltaD c' 0)
    rwa [hD, add_sub_cancel_right] at this
  rw [hA, zero_add] at hD
  have hX := hh₁.sub hh₂
  rw [← sub_eq_zero, hD]
  rw [hD, IsHomogeneousD, eulerD_rmulD_coordDerivD_deltaD] at hX
  have hk : (μ + 2) • rmulD c' (coordDerivD 0 (deltaD 1)) = 0 := by
    push_cast at hX
    linear_combination (norm := module) -hX
  exact (smul_eq_zero.1 hk).resolve_left (fun h => hμ (by linear_combination h))

/-! ## Proposition A.5 -/

/-- **The continuous null-solutions of `r²` for `m = 1`**: `δc + ∂δc'`. -/
theorem exists_eq_add_of_normSqMulD_eq_zero_of_one {S : CliffordDist 1} (hS : IsContinuousD S)
    (h : normSqMulD S = 0) : ∃ c c' : ComplexClifford 1,
      S = rmulD c (deltaD 1) + rmulD c' (coordDerivD 0 (deltaD 1)) := by
  classical
  obtain ⟨s, c, hc, hharm, rfl⟩ := (normSqMulD_eq_zero_iff hS).1 h
  set t : Finset (Fin 1 → ℕ) := {0, Pi.single 0 1}
  have ht : ∀ β ∉ t, c β = 0 := fun β hβ => by
    refine IsHarmonicCoeff.eq_zero_of_one hharm ?_
    by_contra h2
    refine hβ ?_
    rcases (by omega : β 0 = 0 ∨ β 0 = 1) with h0 | h0
    · exact Finset.mem_insert.2 (Or.inl (funext fun i => by
        rw [Subsingleton.elim i 0, h0, Pi.zero_apply]))
    · exact Finset.mem_insert_of_mem (Finset.mem_singleton.2
        (funext fun i => by rw [Subsingleton.elim i 0, h0, Pi.single_eq_same]))
  have hne : (0 : Fin 1 → ℕ) ≠ Pi.single 0 1 := fun h0 => by
    simpa using congrFun h0 0
  refine ⟨c 0, c (Pi.single 0 1), ?_⟩
  rw [pointD, Finset.sum_subset (Finset.subset_union_left (s₂ := t))
      (fun β _ hβ => by rw [hc β hβ]; ext φ; simp),
    ← Finset.sum_subset (Finset.subset_union_right (s₁ := s))
      (fun β _ hβ => by rw [ht β hβ]; ext φ; simp),
    Finset.sum_pair hne, coordDerivPowD_zero, coordDerivPowD_single, one_apply_eq_self]

/-- **Proposition A.5 (i)**: for `m = 1`, `[x⁻¹T]` has at most one odd member, continuous or not:
two members differ by a null-solution of `x`, some `δc` (`vecMulD_eq_zero_iff_of_one`), which is
even. -/
theorem subsingleton_divX_isOddD_of_one (T : CliffordDist 1) :
    {S ∈ divX T | IsOddD S}.Subsingleton := by
  rintro S₁ ⟨h₁, ho₁⟩ S₂ ⟨h₂, ho₂⟩
  obtain ⟨c, hc⟩ := vecMulD_eq_zero_iff_of_one.1 (sub_mem_divX_zero h₁ h₂)
  exact eq_of_sub_eq_rmulD_deltaD_of_isOddD hc ho₁ ho₂

/-- The difference of two continuous members of `[r⁻²T]`, `m = 1`, with its two parts. -/
private theorem exists_sub_eq_of_mem_divNormSq_of_one {T S₁ S₂ : CliffordDist 1}
    (h₁ : S₁ ∈ divNormSq T)
    (h₂ : S₂ ∈ divNormSq T) (hc₁ : IsContinuousD S₁) (hc₂ : IsContinuousD S₂) :
    ∃ c c' : ComplexClifford 1,
      S₁ - S₂ = rmulD c (deltaD 1) + rmulD c' (coordDerivD 0 (deltaD 1)) :=
  exists_eq_add_of_normSqMulD_eq_zero_of_one (hc₁.sub hc₂) (sub_mem_divNormSq_zero h₁ h₂)

/-- **Proposition A.5 (iv)**: for `m = 1`, `[r⁻²T]` has at most one continuous even member
homogeneous of degree `k − 2` for every `T` iff `k ≠ −m + 2 = 1`; at `k = 1`, `0` and `δ`. -/
theorem subsingleton_divNormSq_isEvenD_iff_of_one (k : ℂ) :
    (∀ T : CliffordDist 1, {S ∈ divNormSq T | IsContinuousD S ∧ IsEvenD S ∧
      IsHomogeneousD (k - 2) S}.Subsingleton) ↔ k ≠ 1 := by
  constructor
  · rintro h rfl
    exact not_subsingleton_divNormSq_zero_deltaD (fun φ => by simp)
      isEvenD_deltaD (by norm_num) (h 0)
  · rintro hk T S₁ ⟨h₁, hc₁, he₁, hh₁⟩ S₂ ⟨h₂, hc₂, he₂, hh₂⟩
    obtain ⟨c, c', hD⟩ := exists_sub_eq_of_mem_divNormSq_of_one h₁ h₂ hc₁ hc₂
    exact eq_of_sub_eq_of_isEvenD_of_one (fun h => hk (by linear_combination h)) hD he₁ he₂ hh₁ hh₂

/-- **Proposition A.5 (v)**: for `m = 1`, `[r⁻²T]` has at most one continuous odd member
homogeneous of degree `k − 2` for every `T` iff `k ≠ −m + 1 = 0`; at `k = 0`, `0` and `∂δ`. -/
theorem subsingleton_divNormSq_isOddD_iff_of_one (k : ℂ) :
    (∀ T : CliffordDist 1, {S ∈ divNormSq T | IsContinuousD S ∧ IsOddD S ∧
      IsHomogeneousD (k - 2) S}.Subsingleton) ↔ k ≠ 0 := by
  constructor
  · rintro h rfl
    exact not_subsingleton_divNormSq_zero_diracDeltaPow_one one_pos (fun φ => by simp)
      isOddD_diracDeltaPow_one (by norm_num) (h 0)
  · rintro hk T S₁ ⟨h₁, hc₁, ho₁, hh₁⟩ S₂ ⟨h₂, hc₂, ho₂, hh₂⟩
    obtain ⟨c, c', hD⟩ := exists_sub_eq_of_mem_divNormSq_of_one h₁ h₂ hc₁ hc₂
    exact eq_of_sub_eq_of_isOddD_of_one (fun h => hk (by linear_combination h)) hD ho₁ ho₂ hh₁ hh₂

end DivisionByX
