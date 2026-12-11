/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.RadialDerivativeDeltaAgreement
public import ClassicalAnalysis.DistributionTheory.NormSqDivision

/-!
# The division problem `xS = T`

The division problem `xS = T` for distributions with values in `ℂ ⊗ ℝ_{0,m}` (`CliffordDist m`,
real-linear functionals on `𝓓(ℝ^m)`), `x = ∑ⱼ eⱼxⱼ` acting from the left (`vecMulD`): the plan's
milestones `E4`–`E7`. [Bra24a, §3] and [Bra24c, §7, p. 5259] call division by `x` a cartesian
operation, "always defined, albeit, in general, not uniquely determined", and [Bra24a, Lemma 1]
parametrizes the class `[x⁻¹T] = {S : xS = T}` (`divX`) as `S + δc`; this file proves what holds.

* **`E4`, existence** — `testNormSqMul_injective`, `exists_normSqMulD_eq`, `divNormSq_nonempty`,
  `divX_nonempty`, `divXPow_nonempty`: for `m ≥ 1` every `T` has `r²U = T` (a left inverse of the
  injective multiplication by `r²` on test functions), hence `xS = T` with `S = −xU` (`x² = −r²`),
  and `xᵏS = T`; `divX_eq_add_divX_zero` — the class is `S₀ + [x⁻¹0]`.  The library's
  distributions carry no topology, and these solutions need not be continuous.
* **`E5`, the null-solutions** — `exists_eq_sum_rmulD_coordDerivPowD_deltaD`: a continuous
  distribution supported at the origin is `∑_{β ∈ s} ∂^βδ c_β`, the structure theorem
  `distribution_eq_sum_iteratedFDeriv_of_dsupport_subset` read through the functionals on the
  algebra and the coordinate derivatives (`coordDerivPowD_idxCount_apply`:
  `⟨∂^{idx I}T, φ⟩ = (−1)ᵏ⟨T, ∂^Iφ⟩`); the moments `momentD γ S = ⟨x^γS, χ⟩`, `χ = 1` near `0`,
  separate them (`momentD_rmulD_coordDerivPowD_deltaD`: `⟨x^γ∂^βδc, χ⟩ = [β = γ](−1)^{|γ|}γ!c`,
  `eq_zero_of_momentD_eq_zero`) and turn `x` and `r²` into shifts (`momentD_vecMulD`,
  `momentD_normSqMulD`).  **`vecMulD_eq_zero_iff`**: a continuous `S` solves `xS = 0` if and only
  if `S = ∑_β ∂^βδ c_β` with `c` the coefficients of a left monogenic polynomial
  `P(ξ) = ∑_β ξ^β c_β`, `∂_ξP = 0` (`IsMonogenicCoeff`: `∑ⱼ (γⱼ + 1)eⱼc_{γ+eⱼ} = 0`);
  `normSqMulD_eq_zero_iff`: `r²S = 0` if and only if `P` is harmonic (`IsHarmonicCoeff`);
  **`divX_isContinuousD_eq`** — the continuous members of `[x⁻¹T]` are `S₀ + ∑_β ∂^βδ c_β`, `c`
  monogenic: [Bra24a, Lemma 1] keeps only the degree `0`, `δc`
  (`exists_vecMulD_eq_zero_ne_deltaD` refutes it as printed).
* **`E6`, uniqueness** — `subsingleton_divX_isHomogeneousD`: for `T` homogeneous of degree `k`,
  `[x⁻¹T]` has at most one continuous member homogeneous of degree `k − 1` when
  `k ∉ {1 − m, −m, −m − 1, …}`; **`subsingleton_divX_isHomogeneousD_iff`** — for `m ≥ 2` exactly
  then: at `k = 1 − m − j` the class `[x⁻¹0]` holds `0` and `Wʲδ ≠ 0`, homogeneous of degree
  `−m − j`, where `W = ∂_{i₀} + (·)e_{i₁}e_{i₀}∂_{i₁}` (`fueterStepD`) is dual to the monogenic
  `ξ_{i₀} + ξ_{i₁}e_{i₁}e_{i₀}`: `x(WT) = W(xT) − AT` with `A` commuting with `W` and `Aδ = 0`
  (`vecMulD_fueterStepD_pow_deltaD`), `x_{i₀}Wⁿ⁺¹δ = −(n + 1)Wⁿδ`. [Bra24c, §7]'s "uniquely
  determined when … homogeneous with homogeneity degree different from `(−m + 1)`" holds for
  `k ∉ {1 − m − j}` only, which [Bra24a, §6 (ii)] on the full classes
  (`not_subsingleton_divX_homogeneous`) already shows at `k = −m`.

* **`E7`, continuous solutions** — `exists_isContinuousD_normSqMulD_eq`,
  `exists_isContinuousD_mem_divX`: for `m ≥ 1` a continuous `T` is `r²U` and `xS` with `U`, `S`
  continuous, from the Clifford-free division by `r²`
  (`ClassicalAnalysis/DistributionTheory/NormSqDivision.lean`) applied to the real and imaginary
  parts of the coordinates of `T`; `exists_divX_isContinuousD_eq` — the continuous solutions of
  `xS = T` exist and are `S₀ + ∑_β ∂^βδ c_β`, `c` monogenic.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Distributions ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-! ## Existence: `xS = T` always has a solution -/

/-- **`r²U = T` has a solution** (`m ≥ 1`): `U = T ∘ g` for a left inverse `g` of the injective
multiplication by `r²` on test functions. -/
theorem exists_normSqMulD_eq (hm : 0 < m) (T : CliffordDist m) : ∃ U, normSqMulD U = T := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (testNormSqMul m).toLinearMap
    (LinearMap.ker_eq_bot.2 (testNormSqMul_injective hm))
  refine ⟨T ∘ₗ g, LinearMap.ext fun φ => ?_⟩
  have h1 := LinearMap.congr_fun hg φ
  simp only [LinearMap.comp_apply, LinearMap.id_apply, ContinuousLinearMap.coe_coe] at h1
  rw [normSqMulD_apply_test, LinearMap.comp_apply, h1]

/-- **`[r⁻²T]` is not empty** (`m ≥ 1`). -/
theorem divNormSq_nonempty (hm : 0 < m) (T : CliffordDist m) : (divNormSq T).Nonempty :=
  exists_normSqMulD_eq hm T

/-- **`xS = T` has a solution** (`m ≥ 1`): `S = −xU` with `r²U = T`, as `x² = −r²`. -/
theorem divX_nonempty (hm : 0 < m) (T : CliffordDist m) : (divX T).Nonempty := by
  obtain ⟨U, hU⟩ := exists_normSqMulD_eq hm T
  exact ⟨-vecMulD U, by rw [mem_divX, map_neg, vecMulD_vecMulD, neg_neg, hU]⟩

/-- **`xᵏS = T` has a solution** (`m ≥ 1`). -/
theorem divXPow_nonempty (hm : 0 < m) (k : ℕ) (T : CliffordDist m) : (divXPow k T).Nonempty := by
  induction k generalizing T with
  | zero => exact ⟨T, rfl⟩
  | succ k ih =>
    obtain ⟨S', hS'⟩ := ih T
    obtain ⟨S, hS⟩ := divX_nonempty hm S'
    refine ⟨S, ?_⟩
    change vecMulD^[k + 1] S = T
    rw [Function.iterate_succ_apply, hS]
    exact hS'

/-- **The general solution**: with one solution `S₀` of `xS = T`, the class is `S₀ + [x⁻¹0]`. -/
theorem divX_eq_add_divX_zero {S₀ T : CliffordDist m} (h : S₀ ∈ divX T) :
    divX T = (S₀ + ·) '' divX 0 := by
  rw [divX_eq_image_add T S₀, h, sub_self]

/-! ## Distributions supported at the origin -/

private theorem isVanishingOn_deltaD : Distribution.IsVanishingOn (deltaD m) {0}ᶜ := fun φ hφ => by
  rw [deltaD_apply, image_eq_zero_of_notMem_tsupport fun h => hφ h rfl]
  simp

private theorem isVanishingOn_coordDerivD {T : CliffordDist m} (hT : Distribution.IsVanishingOn T {0}ᶜ)
    (j : Fin m) : Distribution.IsVanishingOn (coordDerivD j T) {0}ᶜ := fun φ hφ => by
  rw [coordDerivD_apply, hT, neg_zero]
  rw [coe_testCoordDeriv]
  exact (tsupport_fderiv_apply_subset ℝ _).trans hφ

private theorem isVanishingOn_coordMulD {T : CliffordDist m} (hT : Distribution.IsVanishingOn T {0}ᶜ)
    (j : Fin m) : Distribution.IsVanishingOn (coordMulD j T) {0}ᶜ := fun φ hφ => by
  rw [coordMulD_apply, hT]
  rw [coe_testCoordMul]
  exact (tsupport_mul_subset_right (f := fun y : EuclideanPoint m => y j)).trans hφ

private theorem isVanishingOn_rmulD {T : CliffordDist m} (hT : Distribution.IsVanishingOn T {0}ᶜ)
    (a : ComplexClifford m) : Distribution.IsVanishingOn (rmulD a T) {0}ᶜ := fun φ hφ => by
  rw [rmulD_apply, hT φ hφ, zero_mul]

private theorem isVanishingOn_lmulD {T : CliffordDist m} (hT : Distribution.IsVanishingOn T {0}ᶜ)
    (a : ComplexClifford m) : Distribution.IsVanishingOn (lmulD a T) {0}ᶜ := fun φ hφ => by
  rw [lmulD_apply, hT φ hφ, mul_zero]

private theorem isVanishingOn_sum {ι : Type*} (s : Finset ι) {T : ι → CliffordDist m}
    (hT : ∀ i ∈ s, Distribution.IsVanishingOn (T i) {0}ᶜ) :
    Distribution.IsVanishingOn (⇑(∑ i ∈ s, T i : CliffordDist m)) {0}ᶜ := fun φ hφ => by
  rw [LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun i hi => hT i hi φ hφ

-- Used downstream by brackxm/clifford-division-by-x-work; keep public.
theorem isVanishingOn_vecMulD {T : CliffordDist m} (hT : Distribution.IsVanishingOn T {0}ᶜ) :
    Distribution.IsVanishingOn (vecMulD T) {0}ᶜ := by
  rw [vecMulD_apply]
  exact isVanishingOn_sum (T := fun j => lmulD (cliffordE j) (coordMulD j T)) _
    fun j _ => isVanishingOn_lmulD (isVanishingOn_coordMulD hT j) _

/-- An operator built from `∂ⱼ`-powers along a list preserves a property preserved by each `∂ⱼ`. -/
private theorem list_prod_coordDerivD_pow_preserves (P : CliffordDist m → Prop)
    (hP : ∀ j T, P T → P (coordDerivD j T)) (β : Fin m → ℕ) (L : List (Fin m)) (T : CliffordDist m)
    (hT : P T) : P ((L.map fun j => coordDerivD j ^ β j).prod T) := by
  induction L generalizing T with
  | nil => simpa using hT
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    have hpow : ∀ n T, P T → P ((coordDerivD a ^ n) T) := by
      intro n
      induction n with
      | zero => intro T hT; simpa using hT
      | succ n ihn => intro T hT; rw [pow_succ', mul_apply_eq_comp]; exact hP a _ (ihn T hT)
    exact hpow _ _ (ih T hT)

private theorem isVanishingOn_coordDerivPowD {T : CliffordDist m}
    (hT : Distribution.IsVanishingOn T {0}ᶜ) (β : Fin m → ℕ) :
    Distribution.IsVanishingOn (coordDerivPowD β T) {0}ᶜ :=
  list_prod_coordDerivD_pow_preserves (fun T => Distribution.IsVanishingOn T {0}ᶜ)
    (fun j _ h => isVanishingOn_coordDerivD h j) β _ T hT

theorem IsContinuousD.coordDerivPowD {T : CliffordDist m} (hT : IsContinuousD T)
    (β : Fin m → ℕ) : IsContinuousD (coordDerivPowD β T) :=
  list_prod_coordDerivD_pow_preserves IsContinuousD (fun j _ h => h.coordDerivD j) β _ T hT

/-! ## Commutations -/

private theorem commute_coordDerivD_coordDerivPowD (a : Fin m) (β : Fin m → ℕ) :
    Commute (coordDerivD a) (coordDerivPowD β) :=
  Commute.list_prod_right _ _ fun _ h => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
    exact (commute_coordDerivD a j).pow_right _

private theorem commute_coordMulD (i j : Fin m) : Commute (coordMulD (m := m) i) (coordMulD j) :=
  LinearMap.ext fun T => coordMulD_comm i j T

-- Used downstream by brackxm/clifford-division-by-x-work; keep public.
theorem commute_coordMulD_coordMulPowD (a : Fin m) (γ : Fin m → ℕ) :
    Commute (coordMulD a) (coordMulPowD γ) :=
  Commute.list_prod_right _ _ fun _ h => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
    exact (commute_coordMulD a j).pow_right _

private theorem commute_rmulD_coordMulPowD (c : ComplexClifford m) (γ : Fin m → ℕ) :
    Commute (rmulD c) (coordMulPowD γ) :=
  Commute.list_prod_right _ _ fun _ h => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
    exact (show Commute (rmulD c) (coordMulD j) from LinearMap.ext fun T => rfl).pow_right _

private theorem commute_lmulD_coordMulPowD (c : ComplexClifford m) (γ : Fin m → ℕ) :
    Commute (lmulD c) (coordMulPowD γ) :=
  Commute.list_prod_right _ _ fun _ h => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 h
    exact (show Commute (lmulD c) (coordMulD j) from LinearMap.ext fun T => rfl).pow_right _

private theorem coordMulPowD_add_single (γ : Fin m → ℕ) (a : Fin m) :
    coordMulPowD (γ + Pi.single a 1) = coordMulD a * coordMulPowD γ := by
  have hs : ((List.finRange m).map fun i =>
      coordMulD (m := m) i ^ (Pi.single a 1 : Fin m → ℕ) i).prod = coordMulD a := by
    rw [ClassicalAnalysis.list_prod_map_eq_of_eq_one (List.nodup_finRange m)
      (List.mem_finRange a) _ fun i hi => by rw [Pi.single_eq_of_ne hi, pow_zero],
      Pi.single_eq_same, pow_one]
  rw [← hs, coordMulPowD, coordMulPowD, ClassicalAnalysis.list_prod_map_mul_prod_map
    (List.nodup_finRange m) _ _ fun i j _ => ((commute_coordMulD i j).pow_pow _ _)]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [Pi.add_apply, pow_add, ((commute_coordMulD i i).pow_pow _ _).eq]

/-! ## `∂^βδ` against test functions -/

/-- The partial derivative `∂^I φ` as a test function. -/
def testPartialDeriv (φ : 𝓓(euclideanOpens m, ℝ)) {k : ℕ} (I : Fin k → Fin m) :
    𝓓(euclideanOpens m, ℝ) :=
  ⟨partialDeriv φ I, contDiff_partialDeriv φ.contDiff I,
    hasCompactSupport_partialDeriv φ.hasCompactSupport I, by simp⟩

private theorem idxCount_cons_eq (c : Fin m) {k : ℕ} (J : Fin k → Fin m) :
    idxCount (Fin.cons c J : Fin (k + 1) → Fin m) = idxCount J + Pi.single c 1 := by
  funext c'
  rw [idxCount_cons, Pi.add_apply, Pi.single_apply]
  congr 1
  by_cases h : c = c' <;> simp [h, eq_comm]

/-- **`⟨∂^{idx I}T, φ⟩ = (−1)ᵏ⟨T, ∂^Iφ⟩`**. -/
theorem coordDerivPowD_idxCount_apply {k : ℕ} (I : Fin k → Fin m) (T : CliffordDist m)
    (φ : 𝓓(euclideanOpens m, ℝ)) :
    coordDerivPowD (idxCount I) T φ = ((-1 : ℂ) ^ k) • T (testPartialDeriv φ I) := by
  induction k generalizing T with
  | zero =>
    have h0 : idxCount I = 0 := funext fun c => by simp [idxCount]
    have hφ : testPartialDeriv φ I = φ := by
      ext y
      simp [testPartialDeriv, partialDeriv]
    rw [h0, coordDerivPowD_zero, one_apply_eq_self, hφ, pow_zero, one_smul]
  | succ k ih =>
    rw [← Fin.cons_self_tail I, idxCount_cons_eq, coordDerivPowD_add_single,
      (commute_coordDerivD_coordDerivPowD _ _).eq, mul_apply_eq_comp, ih, coordDerivD_apply]
    have hψ : testCoordDeriv m (I 0) (testPartialDeriv φ (Fin.tail I)) =
        testPartialDeriv φ (Fin.cons (I 0) (Fin.tail I) : Fin (k + 1) → Fin m) := by
      ext y
      rw [coe_testCoordDeriv]
      exact fderiv_partialDeriv φ.contDiff _ _ _
    rw [hψ, pow_succ, smul_neg, mul_neg_one, neg_smul]

private theorem originBump_eventuallyEq_one :
    (⇑(originBumpTest m)) =ᶠ[𝓝 0] fun _ => (1 : ℝ) := by
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanPoint m) one_pos] with y hy
  exact (originBump m).one_of_mem_closedBall (Metric.ball_subset_closedBall hy)

/-- **`⟨∂^βδ, χ⟩ = [β = 0]`** for the bump `χ = 1` near the origin. -/
theorem coordDerivPowD_deltaD_originBump (β : Fin m → ℕ) :
    coordDerivPowD β (deltaD m) (originBumpTest m) = if β = 0 then 1 else 0 := by
  split_ifs with hβ
  · subst hβ
    rw [coordDerivPowD_zero, one_apply_eq_self, deltaD_apply, originBumpTest_zero]
    simp
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 hβ
    have hsplit : β = (β - Pi.single a 1) + Pi.single a 1 := by
      funext i
      by_cases hi : i = a
      · subst hi; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
        have : β i ≠ 0 := ha
        omega
      · simp [Pi.single_eq_of_ne hi]
    rw [hsplit, coordDerivPowD_add_single, mul_apply_eq_comp, coordDerivD_apply,
      isVanishingOn_coordDerivPowD isVanishingOn_deltaD _ _, neg_zero]
    intro y hy hy0
    rw [Set.mem_singleton_iff] at hy0
    subst hy0
    refine (notMem_tsupport_iff_eventuallyEq.2 ?_) hy
    rw [coe_testCoordDeriv]
    filter_upwards [originBump_eventuallyEq_one.eventuallyEq_nhds] with z hz
    rw [coordDeriv, hz.fderiv_eq]
    simp


private theorem rmulD_finset_sum {ι : Type*} (s : Finset ι) (a : ι → ComplexClifford m)
    (T : CliffordDist m) : rmulD (∑ i ∈ s, a i) T = ∑ i ∈ s, rmulD (a i) T := by
  ext φ
  simp [LinearMap.sum_apply, Finset.mul_sum]

/-- **The structure of a continuous distribution supported at the origin**:
`S = ∑_{β ∈ s} ∂^βδ c_β` [Sch66, III §10, Théorème XXXV], read through the functionals on the
algebra and the coordinate derivatives. -/
theorem exists_eq_sum_rmulD_coordDerivPowD_deltaD {S : CliffordDist m} (hc : IsContinuousD S)
    (hv : Distribution.IsVanishingOn S {0}ᶜ) :
    ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
      S = ∑ β ∈ s, rmulD (c β) (coordDerivPowD β (deltaD m)) := by
  classical
  let b := Module.Free.chooseBasis ℂ (ComplexClifford m)
  let f : Module.Free.ChooseBasisIndex ℂ (ComplexClifford m) →
      𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℂ := fun i => ((b.coord i).restrictScalars ℝ) ∘ₗ S
  have hfc : ∀ i, Continuous (f i) := fun i => hc (b.coord i)
  have hfv : ∀ i, Distribution.IsVanishingOn (f i) {0}ᶜ := fun i φ hφ => by
    simp [f, hv φ hφ]
  choose N c hcf using fun i => exists_eq_sum_iteratedFDeriv_of_isVanishingOn
    (Pi.basisFun ℝ (Fin m)) (f i) (hfc i) (hfv i)
  let β : (Σ i, Σ k : Fin (N i + 1), (Fin k → Fin m)) → Fin m → ℕ := fun t => idxCount t.2.2
  let a : (Σ i, Σ k : Fin (N i + 1), (Fin k → Fin m)) → ComplexClifford m :=
    fun t => ((-1 : ℂ) ^ (t.2.1 : ℕ) * c t.1 t.2.1 t.2.2) • b t.1
  have hterm : ∀ (φ : 𝓓(euclideanOpens m, ℝ)) (i) (k : Fin (N i + 1)) (α : Fin k → Fin m),
      coordDerivPowD (idxCount α) (deltaD m) φ * (((-1 : ℂ) ^ (k : ℕ) * c i k α) • b i) =
        (iteratedFDeriv ℝ k φ 0 (fun j => Pi.basisFun ℝ (Fin m) (α j)) • c i k α) • b i := by
    intro φ i k α
    rw [coordDerivPowD_idxCount_apply, deltaD_apply, smul_mul_assoc, smul_mul_assoc, one_mul,
      smul_smul, smul_smul, Complex.real_smul]
    congr 1
    have h1 : ((testPartialDeriv φ α) 0 : ℝ) =
        iteratedFDeriv ℝ k φ 0 (fun j => Pi.basisFun ℝ (Fin m) (α j)) := by
      simp [testPartialDeriv, partialDeriv]
    rw [h1]
    have h2 : ((-1 : ℂ) ^ (k : ℕ)) * ((-1 : ℂ) ^ (k : ℕ)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination
      ((iteratedFDeriv ℝ k φ 0 (fun j => Pi.basisFun ℝ (Fin m) (α j)) : ℂ) * c i k α) * h2
  have key : S = ∑ t, rmulD (a t) (coordDerivPowD (β t) (deltaD m)) := by
    ext φ
    rw [LinearMap.sum_apply]
    conv_lhs => rw [← b.sum_repr (S φ)]
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_sigma]
    have hr : b.repr (S φ) i = f i φ := rfl
    rw [hr, hcf i φ, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [rmulD_apply]
    exact (hterm φ i k α).symm
  refine ⟨Finset.univ.image β, fun γ => ∑ t ∈ Finset.univ.filter (fun t => β t = γ), a t, ?_⟩
  rw [key]
  simp_rw [rmulD_finset_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image β) (g := β)
    (fun x _ => Finset.mem_image_of_mem β (Finset.mem_univ x))]
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun t ht => ?_
  rw [(Finset.mem_filter.1 ht).2]

/-! ## Moments -/

/-- **The moment** `⟨x^γS, χ⟩`, `χ = originBumpTest`, `1` near the origin. -/
def momentD (γ : Fin m → ℕ) (S : CliffordDist m) : ComplexClifford m :=
  coordMulPowD γ S (originBumpTest m)

/-- `(−1)^{|γ|}γ!`, `γ! = ∏ⱼ γⱼ!`. -/
def momentCoeff (γ : Fin m → ℕ) : ℂ := (-1) ^ (∑ j, γ j) * ∏ j, ((γ j).factorial : ℂ)

-- Used downstream by brackxm/clifford-division-by-x-work; keep public.
theorem momentCoeff_ne_zero (γ : Fin m → ℕ) : momentCoeff γ ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num))
    (Finset.prod_ne_zero_iff.2 fun j _ => by exact_mod_cast Nat.factorial_ne_zero _)

private theorem momentCoeff_add_single (γ : Fin m → ℕ) (j : Fin m) :
    momentCoeff (γ + Pi.single j 1) = -(((γ j : ℂ) + 1) * momentCoeff γ) := by
  classical
  have hs : ∑ i, (γ + Pi.single j 1 : Fin m → ℕ) i = ∑ i, γ i + 1 := by
    simp [Finset.sum_add_distrib]
  have hp : ∀ i, (((γ + Pi.single j 1 : Fin m → ℕ) i).factorial : ℂ) =
      (γ i).factorial * (if i = j then (γ j : ℂ) + 1 else 1) := by
    intro i
    by_cases h : i = j
    · subst h; simp [Nat.factorial_succ]; ring
    · simp [h]
  rw [momentCoeff, momentCoeff, hs, Finset.prod_congr rfl fun i _ => hp i,
    Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ j]
  simp only [Finset.mem_univ, ite_true, pow_succ]
  ring

-- Used downstream by brackxm/clifford-division-by-x-work; keep public.
theorem momentD_add (γ : Fin m → ℕ) (A B : CliffordDist m) :
    momentD γ (A + B) = momentD γ A + momentD γ B := by
  simp [momentD]

private theorem momentD_sum {ι : Type*} (s : Finset ι) (γ : Fin m → ℕ) (A : ι → CliffordDist m) :
    momentD γ (∑ i ∈ s, A i) = ∑ i ∈ s, momentD γ (A i) := by
  simp [momentD, map_sum, LinearMap.sum_apply]

/-- **`⟨x^γ∂^βδ c, χ⟩ = [β = γ](−1)^{|γ|}γ! c`**. -/
theorem momentD_rmulD_coordDerivPowD_deltaD (γ β : Fin m → ℕ) (a : ComplexClifford m) :
    momentD γ (rmulD a (coordDerivPowD β (deltaD m))) =
      if β = γ then momentCoeff γ • a else 0 := by
  rw [momentD, ← mul_apply_eq_comp (coordMulPowD γ), ← (commute_rmulD_coordMulPowD a γ).eq,
    mul_apply_eq_comp, rmulD_apply, coordMulPowD_coordDerivPowD_deltaD, LinearMap.smul_apply,
    coordDerivPowD_deltaD_originBump]
  by_cases hβγ : β = γ
  · subst hβγ
    simp [momentCoeff, Nat.descFactorial_self, show β - β = 0 from funext fun j => Nat.sub_self _]
  · rw [ite_eq_right hβγ]
    by_cases h0 : β - γ = 0
    · have hle : ∀ j, β j ≤ γ j := fun j => by
        have := congrFun h0 j; simp only [Pi.sub_apply, Pi.zero_apply] at this; omega
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hβγ
      have hlt : β j < γ j := lt_of_le_of_ne (hle j) hj
      rw [Finset.prod_eq_zero (Finset.mem_univ j)
        (by rw [Nat.descFactorial_eq_zero_iff_lt.2 hlt, Nat.cast_zero])]
      simp
    · simp [h0]

/-- **The point distribution** `∑_{β ∈ s} ∂^βδ c_β`. -/
def pointD (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m) : CliffordDist m :=
  ∑ β ∈ s, rmulD (c β) (coordDerivPowD β (deltaD m))

-- Used downstream by brackxm/clifford-division-by-x-work; keep public.
theorem momentD_pointD {s : Finset (Fin m → ℕ)} {c : (Fin m → ℕ) → ComplexClifford m}
    (hc : ∀ β ∉ s, c β = 0) (γ : Fin m → ℕ) : momentD γ (pointD s c) = momentCoeff γ • c γ := by
  classical
  rw [pointD, momentD_sum]
  simp_rw [momentD_rmulD_coordDerivPowD_deltaD]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [hc γ h, smul_zero]

-- Used downstream by brackxm/clifford-division-by-x-work; keep public.
theorem isContinuousD_pointD (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m) :
    IsContinuousD (pointD s c) :=
  IsContinuousD.sum s fun β _ => (isContinuousD_deltaD.coordDerivPowD β).rmulD (c β)

-- Used downstream by brackxm/clifford-division-by-x-work; keep public.
theorem isVanishingOn_pointD (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m) :
    Distribution.IsVanishingOn (pointD s c) {0}ᶜ :=
  isVanishingOn_sum s fun β _ =>
    isVanishingOn_rmulD (isVanishingOn_coordDerivPowD isVanishingOn_deltaD β) (c β)

private theorem coordMulPowD_coordMulD (γ : Fin m → ℕ) (j : Fin m) (S : CliffordDist m) :
    coordMulPowD γ (coordMulD j S) = coordMulPowD (γ + Pi.single j 1) S := by
  rw [coordMulPowD_add_single, (commute_coordMulD_coordMulPowD j γ).eq, mul_apply_eq_comp]

/-- **`⟨x^γ(xS), χ⟩ = ∑ⱼ eⱼ⟨x^{γ+eⱼ}S, χ⟩`**. -/
theorem momentD_vecMulD (γ : Fin m → ℕ) (S : CliffordDist m) :
    momentD γ (vecMulD S) = ∑ j, cliffordE j * momentD (γ + Pi.single j 1) S := by
  rw [momentD, vecMulD_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_apply_eq_comp (coordMulPowD γ), ← (commute_lmulD_coordMulPowD _ γ).eq,
    mul_apply_eq_comp, lmulD_apply, coordMulPowD_coordMulD]
  rfl

/-- **`⟨x^γ(r²S), χ⟩ = ∑ⱼ ⟨x^{γ+2eⱼ}S, χ⟩`**. -/
theorem momentD_normSqMulD (γ : Fin m → ℕ) (S : CliffordDist m) :
    momentD γ (normSqMulD S) = ∑ j, momentD (γ + Pi.single j 1 + Pi.single j 1) S := by
  rw [momentD, normSqMulD_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coordMulPowD_coordMulD, coordMulPowD_coordMulD]
  rfl

/-- **A continuous distribution supported at the origin with vanishing moments vanishes.** -/
theorem eq_zero_of_momentD_eq_zero {S : CliffordDist m} (hc : IsContinuousD S)
    (hv : Distribution.IsVanishingOn S {0}ᶜ) (h : ∀ γ, momentD γ S = 0) : S = 0 := by
  classical
  obtain ⟨s, c, rfl⟩ := exists_eq_sum_rmulD_coordDerivPowD_deltaD hc hv
  refine Finset.sum_eq_zero fun β hβ => ?_
  have h1 := h β
  rw [momentD_sum, Finset.sum_eq_single β (fun γ _ hγ => by
    rw [momentD_rmulD_coordDerivPowD_deltaD, ite_eq_right hγ]) (fun h' => absurd hβ h'),
    momentD_rmulD_coordDerivPowD_deltaD, ite_eq_left rfl] at h1
  rw [(smul_eq_zero.1 h1).resolve_left (momentCoeff_ne_zero β)]
  ext φ
  simp


/-! ## The null-solutions of `x` and of `r²` -/

theorem IsContinuousD.vecMulD {A : CliffordDist m} (hA : IsContinuousD A) :
    IsContinuousD (vecMulD A) := by
  rw [vecMulD_apply]
  exact IsContinuousD.sum _ fun j _ => (hA.coordMulD j).lmulD _

-- Used downstream by brackxm/clifford-division-by-x-work; keep public.
theorem normSqMulD_eq_zero_of_vecMulD_eq_zero {S : CliffordDist m} (hx : vecMulD S = 0) :
    normSqMulD S = 0 := by
  have := vecMulD_vecMulD S
  rw [hx, map_zero] at this
  exact neg_eq_zero.1 this.symm

/-- **The coefficients of a left monogenic polynomial**: `P(ξ) = ∑_β ξ^β c_β` has
`∂_ξP = ∑ⱼ eⱼ∂_{ξⱼ}P = 0`, i.e. `∑ⱼ (γⱼ + 1) eⱼ c_{γ+eⱼ} = 0` for every `γ`. -/
def IsMonogenicCoeff (c : (Fin m → ℕ) → ComplexClifford m) : Prop :=
  ∀ γ : Fin m → ℕ, ∑ j, ((γ j : ℂ) + 1) • (cliffordE j * c (γ + Pi.single j 1)) = 0

/-- **The coefficients of a harmonic polynomial**: `P(ξ) = ∑_β ξ^β c_β` has `Δ_ξP = 0`, i.e.
`∑ⱼ (γⱼ + 1)(γⱼ + 2) c_{γ+2eⱼ} = 0` for every `γ`. -/
def IsHarmonicCoeff (c : (Fin m → ℕ) → ComplexClifford m) : Prop :=
  ∀ γ : Fin m → ℕ,
    ∑ j, (((γ j : ℂ) + 1) * ((γ j : ℂ) + 2)) • c (γ + Pi.single j 1 + Pi.single j 1) = 0

-- Used downstream by brackxm/clifford-division-by-x-work; keep public.
theorem momentD_vecMulD_pointD {s : Finset (Fin m → ℕ)} {c : (Fin m → ℕ) → ComplexClifford m}
    (hc : ∀ β ∉ s, c β = 0) (γ : Fin m → ℕ) :
    momentD γ (vecMulD (pointD s c)) =
      -momentCoeff γ • ∑ j, ((γ j : ℂ) + 1) • (cliffordE j * c (γ + Pi.single j 1)) := by
  rw [momentD_vecMulD, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [momentD_pointD hc, momentCoeff_add_single, mul_smul_comm, smul_smul]
  congr 1
  ring

-- Used downstream by brackxm/clifford-division-by-x-work; keep public.
theorem momentD_normSqMulD_pointD {s : Finset (Fin m → ℕ)} {c : (Fin m → ℕ) → ComplexClifford m}
    (hc : ∀ β ∉ s, c β = 0) (γ : Fin m → ℕ) :
    momentD γ (normSqMulD (pointD s c)) = momentCoeff γ •
      ∑ j, (((γ j : ℂ) + 1) * ((γ j : ℂ) + 2)) • c (γ + Pi.single j 1 + Pi.single j 1) := by
  rw [momentD_normSqMulD, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [momentD_pointD hc, momentCoeff_add_single, momentCoeff_add_single, smul_smul]
  congr 1
  simp only [Pi.add_apply, Pi.single_eq_same]
  push_cast
  ring

/-- **The null-solutions of `x`** (E5): a continuous `S` solves `xS = 0` if and only if
`S = ∑_{β ∈ s} ∂^βδ c_β` with `c` the coefficients of a left monogenic polynomial
(`P(ξ) = ∑_β ξ^β c_β`, `∂_ξP = 0`). -/
theorem vecMulD_eq_zero_iff {S : CliffordDist m} (hS : IsContinuousD S) :
    vecMulD S = 0 ↔ ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
      (∀ β ∉ s, c β = 0) ∧ IsMonogenicCoeff c ∧ S = pointD s c := by
  classical
  constructor
  · intro hx
    obtain ⟨s, c₀, hS'⟩ := exists_eq_sum_rmulD_coordDerivPowD_deltaD hS
      (isVanishingOn_of_normSqMulD_eq_zero (normSqMulD_eq_zero_of_vecMulD_eq_zero hx))
    let c : (Fin m → ℕ) → ComplexClifford m := fun β => if β ∈ s then c₀ β else 0
    have hc : ∀ β ∉ s, c β = 0 := fun β hβ => ite_eq_right hβ
    have hSc : S = pointD s c := by
      rw [hS', pointD]
      exact Finset.sum_congr rfl fun β hβ => by simp [c, hβ]
    refine ⟨s, c, hc, fun γ => ?_, hSc⟩
    have h1 := momentD_vecMulD_pointD hc γ
    rw [← hSc, hx, show momentD γ (0 : CliffordDist m) = 0 by simp [momentD], eq_comm,
      smul_eq_zero] at h1
    exact h1.resolve_left (neg_ne_zero.2 (momentCoeff_ne_zero γ))
  · rintro ⟨s, c, hc, hmono, rfl⟩
    refine eq_zero_of_momentD_eq_zero (isContinuousD_pointD s c).vecMulD
      (isVanishingOn_vecMulD (isVanishingOn_pointD s c)) fun γ => ?_
    rw [momentD_vecMulD_pointD hc, hmono γ, smul_zero]

/-- **The null-solutions of `r²`**: a continuous `S` solves `r²S = 0` if and only if
`S = ∑_{β ∈ s} ∂^βδ c_β` with `c` the coefficients of a harmonic polynomial. -/
theorem normSqMulD_eq_zero_iff {S : CliffordDist m} (hS : IsContinuousD S) :
    normSqMulD S = 0 ↔ ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
      (∀ β ∉ s, c β = 0) ∧ IsHarmonicCoeff c ∧ S = pointD s c := by
  classical
  constructor
  · intro hr
    obtain ⟨s, c₀, hS'⟩ := exists_eq_sum_rmulD_coordDerivPowD_deltaD hS
      (isVanishingOn_of_normSqMulD_eq_zero hr)
    let c : (Fin m → ℕ) → ComplexClifford m := fun β => if β ∈ s then c₀ β else 0
    have hc : ∀ β ∉ s, c β = 0 := fun β hβ => ite_eq_right hβ
    have hSc : S = pointD s c := by
      rw [hS', pointD]
      exact Finset.sum_congr rfl fun β hβ => by simp [c, hβ]
    refine ⟨s, c, hc, fun γ => ?_, hSc⟩
    have h1 := momentD_normSqMulD_pointD hc γ
    rw [← hSc, hr, show momentD γ (0 : CliffordDist m) = 0 by simp [momentD], eq_comm,
      smul_eq_zero] at h1
    exact h1.resolve_left (momentCoeff_ne_zero γ)
  · rintro ⟨s, c, hc, harm, rfl⟩
    have hcont : IsContinuousD (normSqMulD (pointD s c)) := by
      rw [normSqMulD_apply]
      exact IsContinuousD.sum _ fun j _ => ((isContinuousD_pointD s c).coordMulD j).coordMulD j
    have hvan : Distribution.IsVanishingOn (normSqMulD (pointD s c)) {0}ᶜ := by
      rw [normSqMulD_apply]
      exact isVanishingOn_sum (T := fun j => coordMulD j (coordMulD j (pointD s c))) _
        fun j _ => isVanishingOn_coordMulD (isVanishingOn_coordMulD (isVanishingOn_pointD s c) j) j
    refine eq_zero_of_momentD_eq_zero hcont hvan fun γ => ?_
    rw [momentD_normSqMulD_pointD hc, harm γ, smul_zero]

/-- **The general continuous solution of `xS = T`** ([Bra24a, Lemma 1], corrected): with one
continuous solution `S₀`, the continuous solutions are `S₀ + ∑_{β ∈ s} ∂^βδ c_β`, `c` the
coefficients of a left monogenic polynomial; [Bra24a, Lemma 1] has only the constants `δc`. -/
theorem divX_isContinuousD_eq {S₀ T : CliffordDist m} (h₀ : S₀ ∈ divX T)
    (hc₀ : IsContinuousD S₀) :
    {S ∈ divX T | IsContinuousD S} = {S | ∃ (s : Finset (Fin m → ℕ))
      (c : (Fin m → ℕ) → ComplexClifford m), (∀ β ∉ s, c β = 0) ∧ IsMonogenicCoeff c ∧
        S = S₀ + pointD s c} := by
  ext S
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hS, hc⟩
    obtain ⟨s, c, hcs, hm, hD⟩ := (vecMulD_eq_zero_iff (hc.sub hc₀)).1 (sub_mem_divX_zero hS h₀)
    exact ⟨s, c, hcs, hm, by rw [← hD]; abel⟩
  · rintro ⟨s, c, hcs, hm, rfl⟩
    refine ⟨?_, hc₀.add (isContinuousD_pointD s c)⟩
    rw [mem_divX, map_add, h₀, (vecMulD_eq_zero_iff (isContinuousD_pointD s c)).2
      ⟨s, c, hcs, hm, rfl⟩, add_zero]

/-! ## Uniqueness among homogeneous solutions -/

/-- **`[x⁻¹T]` has at most one continuous member homogeneous of degree `k − 1`** when
`k ∉ {1 − m, −m, −m − 1, …}`: two of them differ by a continuous null-solution of `x`, hence of
`r²`, homogeneous of a degree `k − 1 ∉ {−m, −m − 1, …}`, which vanishes. -/
theorem subsingleton_divX_isHomogeneousD {k : ℂ} (hk : ∀ j : ℕ, k ≠ 1 - m - j)
    (T : CliffordDist m) :
    {S ∈ divX T | IsContinuousD S ∧ IsHomogeneousD (k - 1) S}.Subsingleton := by
  rintro S₁ ⟨h₁, hc₁, hh₁⟩ S₂ ⟨h₂, hc₂, hh₂⟩
  have hx : vecMulD (S₁ - S₂) = 0 := sub_mem_divX_zero h₁ h₂
  have hE : eulerD (S₁ - S₂) = (k - 1) • (S₁ - S₂) := by
    rw [map_sub, hh₁, hh₂, smul_sub]
  exact sub_eq_zero.1 (eq_zero_of_normSqMulD_eq_zero_of_eulerD (hc₁.sub hc₂)
    (normSqMulD_eq_zero_of_vecMulD_eq_zero hx) hE fun j h => hk j (by linear_combination h))

section Witness

variable (i₀ i₁ : Fin m)

/-- `W T = ∂_{i₀}T + ∂_{i₁}T e_{i₁}e_{i₀}`, the dual of multiplication by `ξ_{i₀} + ξ_{i₁}e_{i₁}e_{i₀}`,
a monogenic linear function of `ξ`. -/
def fueterStepD : Module.End ℂ (CliffordDist m) :=
  coordDerivD i₀ + rmulD (cliffordE i₁ * cliffordE i₀) * coordDerivD i₁

/-- The defect `A T = e_{i₀}T + e_{i₁}T e_{i₁}e_{i₀}` of `x` against `W`. -/
private def fueterDefectD (T : CliffordDist m) : CliffordDist m :=
  lmulD (cliffordE i₀) T + lmulD (cliffordE i₁) (rmulD (cliffordE i₁ * cliffordE i₀) T)

private theorem fueterStepD_apply (T : CliffordDist m) :
    fueterStepD i₀ i₁ T =
      coordDerivD i₀ T + rmulD (cliffordE i₁ * cliffordE i₀) (coordDerivD i₁ T) := rfl

private theorem vecMulD_fueterStepD (T : CliffordDist m) :
    vecMulD (fueterStepD i₀ i₁ T) = fueterStepD i₀ i₁ (vecMulD T) - fueterDefectD i₀ i₁ T := by
  rw [fueterStepD_apply, fueterStepD_apply, fueterDefectD, map_add, vecMulD_coordDerivD,
    vecMulD_rmulD, vecMulD_coordDerivD, map_sub, lmulD_rmulD]
  abel

private theorem fueterDefectD_fueterStepD (T : CliffordDist m) :
    fueterDefectD i₀ i₁ (fueterStepD i₀ i₁ T) = fueterStepD i₀ i₁ (fueterDefectD i₀ i₁ T) := by
  ext φ
  simp only [fueterDefectD, fueterStepD_apply, LinearMap.add_apply, lmulD_apply, rmulD_apply,
    coordDerivD_apply, map_add, mul_neg, neg_mul, mul_assoc]

private theorem fueterDefectD_deltaD : fueterDefectD i₀ i₁ (deltaD m) = 0 := by
  ext φ
  simp only [fueterDefectD, LinearMap.add_apply, lmulD_apply, rmulD_apply, deltaD_apply,
    LinearMap.zero_apply, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, ← mul_assoc,
    cliffordE_mul_self, neg_one_mul, ← smul_add, add_neg_cancel, smul_zero]

private theorem fueterDefectD_pow_deltaD (n : ℕ) :
    fueterDefectD i₀ i₁ ((fueterStepD i₀ i₁ ^ n) (deltaD m)) = 0 := by
  induction n with
  | zero => simpa using fueterDefectD_deltaD i₀ i₁
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, fueterDefectD_fueterStepD, ih, map_zero]

/-- **`x Wⁿδ = 0`**. -/
theorem vecMulD_fueterStepD_pow_deltaD (n : ℕ) :
    vecMulD ((fueterStepD i₀ i₁ ^ n) (deltaD m)) = 0 := by
  induction n with
  | zero => simpa using vecMulD_deltaD
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, vecMulD_fueterStepD, ih, map_zero,
      fueterDefectD_pow_deltaD, sub_zero]

/-- **`EWⁿδ = −(m + n)Wⁿδ`**. -/
theorem eulerD_fueterStepD_pow_deltaD (n : ℕ) :
    eulerD ((fueterStepD i₀ i₁ ^ n) (deltaD m)) =
      -((m : ℂ) + n) • (fueterStepD i₀ i₁ ^ n) (deltaD m) := by
  induction n with
  | zero => simpa using eulerD_deltaD
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, fueterStepD_apply, map_add, eulerD_coordDerivD, eulerD_rmulD,
      eulerD_coordDerivD, ih]
    simp only [map_smul, map_sub, smul_add]
    push_cast
    module

-- Used downstream by brackxm/clifford-division-by-x-work; keep public.
theorem IsContinuousD.fueterStepD_pow {T : CliffordDist m} (hT : IsContinuousD T) (n : ℕ) :
    IsContinuousD ((fueterStepD i₀ i₁ ^ n) T) := by
  induction n with
  | zero => simpa using hT
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, fueterStepD_apply]
    exact (ih.coordDerivD i₀).add ((ih.coordDerivD i₁).rmulD _)

/-- `x_{i₀}W T = W x_{i₀}T − T`. -/
private theorem coordMulD_fueterStepD (h : i₀ ≠ i₁) (T : CliffordDist m) :
    coordMulD i₀ (fueterStepD i₀ i₁ T) = fueterStepD i₀ i₁ (coordMulD i₀ T) - T := by
  rw [fueterStepD_apply, fueterStepD_apply, map_add, coordMulD_coordDerivD, ← rmulD_coordMulD,
    coordMulD_coordDerivD]
  simp [h]
  abel

-- Used downstream by brackxm/clifford-division-by-x-work; keep public.
theorem coordMulD_fueterStepD_pow_succ_deltaD (h : i₀ ≠ i₁) (n : ℕ) :
    coordMulD i₀ ((fueterStepD i₀ i₁ ^ (n + 1)) (deltaD m)) =
      -((n : ℂ) + 1) • (fueterStepD i₀ i₁ ^ n) (deltaD m) := by
  induction n with
  | zero =>
    rw [pow_one, coordMulD_fueterStepD i₀ i₁ h, coordMulD_deltaD, map_zero]
    simp
  | succ n ih =>
    rw [pow_succ' _ (n + 1), mul_apply_eq_comp, coordMulD_fueterStepD i₀ i₁ h, ih, map_smul,
      ← mul_apply_eq_comp, ← pow_succ']
    push_cast
    module

/-- **`Wⁿδ ≠ 0`**: `x_{i₀}Wⁿ⁺¹δ = −(n + 1)Wⁿδ`. -/
theorem fueterStepD_pow_deltaD_ne_zero (h : i₀ ≠ i₁) (n : ℕ) :
    (fueterStepD i₀ i₁ ^ n) (deltaD m) ≠ 0 := by
  induction n with
  | zero => simpa using deltaD_ne_zero
  | succ n ih =>
    intro h0
    have := coordMulD_fueterStepD_pow_succ_deltaD i₀ i₁ h n
    rw [h0, map_zero, eq_comm, smul_eq_zero] at this
    exact ih (this.resolve_left (neg_ne_zero.2 (by exact_mod_cast Nat.succ_ne_zero n)))

end Witness

/-- **Uniqueness among the homogeneous solutions, exactly** (E6, `m ≥ 2`): `[x⁻¹T]` has at most
one continuous member homogeneous of degree `k − 1` for every `T` homogeneous of degree `k` if
and only if `k ∉ {1 − m, −m, −m − 1, …}`; at `k = 1 − m − j` the class `[x⁻¹0]` holds `0` and
`Wʲδ ≠ 0`, `W = ∂₁ + (·)e₂e₁∂₂` dual to the monogenic `ξ₁ + ξ₂e₂e₁`. -/
theorem subsingleton_divX_isHomogeneousD_iff (hm : 2 ≤ m) (k : ℂ) :
    (∀ T : CliffordDist m, IsHomogeneousD k T →
      {S ∈ divX T | IsContinuousD S ∧ IsHomogeneousD (k - 1) S}.Subsingleton) ↔
      ∀ j : ℕ, k ≠ 1 - m - j := by
  refine ⟨fun h j hk => ?_, fun hk T _ => subsingleton_divX_isHomogeneousD hk T⟩
  set i₀ : Fin m := ⟨0, by omega⟩
  set i₁ : Fin m := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h0 : IsHomogeneousD k (0 : CliffordDist m) := by simp [IsHomogeneousD]
  have hmem0 : (0 : CliffordDist m) ∈
      {S ∈ divX 0 | IsContinuousD S ∧ IsHomogeneousD (k - 1) S} :=
    ⟨by simp [mem_divX], isContinuousD_zero, by simp [IsHomogeneousD]⟩
  have hmemW : (fueterStepD i₀ i₁ ^ j) (deltaD m) ∈
      {S ∈ divX 0 | IsContinuousD S ∧ IsHomogeneousD (k - 1) S} := by
    refine ⟨vecMulD_fueterStepD_pow_deltaD i₀ i₁ j,
      isContinuousD_deltaD.fueterStepD_pow i₀ i₁ j, ?_⟩
    rw [IsHomogeneousD, eulerD_fueterStepD_pow_deltaD, hk]
    congr 1
    ring
  exact fueterStepD_pow_deltaD_ne_zero i₀ i₁ h01 j (h 0 h0 hmemW hmem0)

/-! ## `E7`: continuous solutions -/

/-- **A continuous `T` is `r²U` for a continuous `U`** (`m ≥ 1`): the real and imaginary parts
of the coordinates of `T` along a basis of `ℂ ⊗ ℝ_{0,m}` are divided by `r²`
(`ClassicalAnalysis.exists_continuous_comp_testNormSqMul_eq`). -/
theorem exists_isContinuousD_normSqMulD_eq (hm : 0 < m) {T : CliffordDist m}
    (hT : IsContinuousD T) : ∃ U : CliffordDist m, IsContinuousD U ∧ normSqMulD U = T := by
  classical
  let b := Module.Free.chooseBasis ℂ (ComplexClifford m)
  have hre : ∀ i, ∃ U : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ, Continuous U ∧
      ∀ φ, U (testNormSqMul m φ) = (b.coord i (T φ)).re := fun i =>
    exists_continuous_comp_testNormSqMul_eq hm
      (Complex.reLm ∘ₗ ((b.coord i).restrictScalars ℝ) ∘ₗ T)
      (Complex.continuous_re.comp (hT (b.coord i)))
  have him : ∀ i, ∃ U : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ, Continuous U ∧
      ∀ φ, U (testNormSqMul m φ) = (b.coord i (T φ)).im := fun i =>
    exists_continuous_comp_testNormSqMul_eq hm
      (Complex.imLm ∘ₗ ((b.coord i).restrictScalars ℝ) ∘ₗ T)
      (Complex.continuous_im.comp (hT (b.coord i)))
  choose Ur hUrc hUr using hre
  choose Ui hUic hUi using him
  let z : Module.Free.ChooseBasisIndex ℂ (ComplexClifford m) →
      𝓓(euclideanOpens m, ℝ) → ℂ := fun i φ => (Ur i φ : ℂ) + (Ui i φ : ℂ) * Complex.I
  let U : CliffordDist m :=
    { toFun := fun φ => ∑ i, z i φ • b i
      map_add' := fun φ ψ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← add_smul]
        congr 1
        simp only [z, map_add, Complex.ofReal_add]
        ring
      map_smul' := fun a φ => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [RingHom.id_apply, ← Complex.coe_smul, smul_smul]
        congr 1
        simp only [z, map_smul, smul_eq_mul, Complex.ofReal_mul]
        ring }
  refine ⟨U, fun ℓ => ?_, LinearMap.ext fun φ => ?_⟩
  · have : (fun φ => ℓ (U φ)) = fun φ => ∑ i, z i φ * ℓ (b i) := by
      funext φ
      change ℓ (∑ i, z i φ • b i) = _
      simp [map_sum, map_smul]
    rw [this]
    exact continuous_finsetSum _ fun i _ =>
      ((Complex.continuous_ofReal.comp (hUrc i)).add
        ((Complex.continuous_ofReal.comp (hUic i)).mul continuous_const)).mul continuous_const
  · rw [normSqMulD_apply_test]
    change ∑ i, z i (testNormSqMul m φ) • b i = T φ
    conv_rhs => rw [← b.sum_repr (T φ)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [z, hUr, hUi, Module.Basis.coord_apply]
    rw [Complex.re_add_im]

/-- **`E7`: a continuous `T` has a continuous solution of `xS = T`** (`m ≥ 1`): `S = −xU` with
`r²U = T`, `U` continuous. -/
theorem exists_isContinuousD_mem_divX (hm : 0 < m) {T : CliffordDist m} (hT : IsContinuousD T) :
    ∃ S ∈ divX T, IsContinuousD S := by
  obtain ⟨U, hU, hUT⟩ := exists_isContinuousD_normSqMulD_eq hm hT
  exact ⟨-vecMulD U, by rw [mem_divX, map_neg, vecMulD_vecMulD, neg_neg, hUT], hU.vecMulD.neg⟩

/-- **The continuous solutions of `xS = T`, completely** (`m ≥ 1`, `T` continuous): one exists,
and they are `S₀ + ∑_β ∂^βδ c_β` with `c` the coefficients of a left monogenic polynomial. -/
theorem exists_divX_isContinuousD_eq (hm : 0 < m) {T : CliffordDist m} (hT : IsContinuousD T) :
    ∃ S₀ ∈ divX T, IsContinuousD S₀ ∧ {S ∈ divX T | IsContinuousD S} = {S | ∃
      (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m), (∀ β ∉ s, c β = 0) ∧
        IsMonogenicCoeff c ∧ S = S₀ + pointD s c} := by
  obtain ⟨S₀, h₀, hc₀⟩ := exists_isContinuousD_mem_divX hm hT
  exact ⟨S₀, h₀, hc₀, divX_isContinuousD_eq h₀ hc₀⟩

end CliffordAnalysis
