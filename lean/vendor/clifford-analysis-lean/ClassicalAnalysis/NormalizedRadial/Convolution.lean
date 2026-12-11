/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.TemperedProduct

/-!
# Convolutions and products of the normalized distributions `T*_λ`, `U*_λ`

[BDKDE04, §§3–5]: on an `m`-dimensional Euclidean space `V` (`m = d = dim V`), the convolutions
`T*_α ∗ T*_β`, `U*_α ∗ T*_β` and `U*_α ∗ U*_β` and the products `T*_α · T*_β`, … of the tempered
distributions `T*_λ = tStar V λ`, `U*_λ = uStar V v λ` of [BDeS04b]
(`ClassicalAnalysis/NormalizedRadial/Fourier.lean`), in the sense of
`ClassicalAnalysis/DistributionTheory/TemperedProduct.lean`: genuine products of functions, or of a smooth function of
temperate growth with a distribution, and genuine convolutions through the Fourier transform,
`F[T*_λ] = T*_{−λ−m}`, `F[U*_λ] = −iU*_{−λ−m}`.

* `isFunctionDist_tStar`, `isFunctionDist_uStar` — `T*_s`, `U*_s` are the functions
  `π^{(s+m)/2}/Γ((s+m)/2) |x|^s` and `π^{(s+m+1)/2}/Γ((s+m+1)/2) |x|^s ω` for `Re s > −m`;
  `isFunctionDist_tStar_two_mul`, `isFunctionDist_uStar_two_mul_add_one` — the polynomials
  `T*_{2k}`, `U*_{2k+1}`;
* `smulLeftCLM_normSqPowC_tStar`, `smulLeftCLM_normSqPowC_uStar` — `|x|^{2k} T*_s`, `|x|^{2k} U*_s`;
  `laplacian_tStar`, `laplacian_iterate_tStar`, `laplacian_uStar` — `ΔT*_λ = 2πλT*_{λ−2}`,
  `Δ^kT*_λ = (4π)^k (λ/2)(λ/2 − 1)⋯(λ/2 − k + 1) T*_{λ−2k}`, `ΔU*_λ = 2π(λ − 1)U*_{λ−2}`;
  `negLaplacian_iterate_tStar`, `negLaplacian_iterate_uStar`, `uStar_negLaplacian_iterate` —
  `(−Δ)ⁿT*_s = (4π)ⁿ(−s/2)_n T*_{s−2n}`, `(−Δ)ⁿU*_s = (4π)ⁿ((1 − s)/2)_n U*_{s−2n}`;
* `convConst`, `convConstUU` — `c_m(α, β) = π^{m/2}Γ(−(α + β + m)/2)/(Γ(−α/2)Γ(−β/2))` and
  `π^{m/2+1}Γ(−(α + β + m)/2)/(Γ((1 − α)/2)Γ((1 − β)/2))`;
* `isTemperedConvolution_tStar_tStar`, `isTemperedConvolution_uStar_tStar`,
  `isTemperedConvolutionSum_uStar_uStar` — **the convolution formulas** `T*_α ∗ T*_β =
  c_m(α, β)T*_{α+β+m}`, `U*_α ∗ T*_β = c_m(α − 1, β)U*_{α+β+m}`,
  `U*_α ∗ U*_β = π^{m/2+1}Γ(−(α + β + m)/2)/(Γ((1 − α)/2)Γ((1 − β)/2)) T*_{α+β+m}` (the Clifford
  product; scalar part `−∑ᵢ U*ᵢ ∗ U*ᵢ`), genuine on `Re α < 0`, `Re β < 0`, `Re (α + β) < −m`, and
  when a factor is a polynomial in frequency space (`α = −m − 2k`, resp. `−m − 2k − 1`).

Clifford-free: Clifford-valued identities are read through their coordinates.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology Module
open scoped SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]

/-! ## `T*_s` and `U*_s` as functions -/

omit [Nontrivial V] in
/-- **`T*_s` is the function `π^{(s+d)/2}/Γ((s+d)/2) |x|^s`** for `Re s > −d`. -/
theorem isFunctionDist_tStar {s : ℂ} (h : -(finrank ℝ V : ℝ) < s.re) :
    IsFunctionDist (tStar V s) (fun x => radialNormalizer V s * (‖x‖ : ℂ) ^ s) := fun φ => by
  have hi := integrable_weight_mul_schwartz (aestronglyMeasurable_cpow_norm s) h
    (norm_cpow_norm_le s) φ
  refine ⟨(hi.const_mul (radialNormalizer V s)).congr (Eventually.of_forall fun x => by
    simp only; ring), ?_⟩
  rw [tStar_apply_of_lt h, radialPowerFunctional_apply h, ← integral_const_mul]
  simp only [mul_assoc]

omit [Nontrivial V] in
/-- **`U*_s` is the function `π^{(s+d+1)/2}/Γ((s+d+1)/2) |x|^s ⟨ω, v⟩`** for `Re s > −d`. -/
theorem isFunctionDist_uStar (v : V) {s : ℂ} (h : -(finrank ℝ V : ℝ) < s.re) :
    IsFunctionDist (uStar V v s) (fun x => radialNormalizer V (s + 1) *
      ((‖x‖ : ℂ) ^ s * ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ))) := fun φ => by
  have hi := integrable_weight_mul_schwartz (aestronglyMeasurable_cpow_norm_mul_inner s v) h
    (norm_cpow_norm_mul_inner_le s v) φ
  refine ⟨(hi.const_mul (radialNormalizer V (s + 1))).congr (Eventually.of_forall fun x => by
    simp only; ring), ?_⟩
  rw [uStar_apply_of_lt v h, radialDirFunctional_apply v h, ← integral_const_mul]
  simp only [mul_assoc]

/-! ## The polynomials `|x|^{2k}` and the products with them -/

/-- `|x|^{2k}` as a complex function. -/
def normSqPowC (k : ℕ) (x : V) : ℂ := (((‖x‖ ^ 2) ^ k : ℝ) : ℂ)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem hasTemperateGrowth_normSqPowC (k : ℕ) : (normSqPowC (V := V) k).HasTemperateGrowth :=
  (Complex.ofRealCLM.hasTemperateGrowth).comp ((Function.hasTemperateGrowth_norm_sq V).pow k)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] [InnerProductSpace ℝ V] in
theorem normSqPowC_eq_cpow (k : ℕ) (x : V) :
    normSqPowC k x = (‖x‖ : ℂ) ^ (((2 * k : ℕ) : ℝ) : ℂ) := by
  rw [normSqPowC, Complex.ofReal_natCast, Complex.cpow_natCast, pow_mul]
  push_cast; ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] [InnerProductSpace ℝ V] in
theorem normSqPowC_add (k l : ℕ) :
    normSqPowC (V := V) k * normSqPowC l = normSqPowC (k + l) := by
  funext x; simp only [Pi.mul_apply, normSqPowC, pow_add]; push_cast; ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `|x|² = ∑ᵢ ⟨x, bᵢ⟩²` for an orthonormal basis. -/
theorem normSqPowC_one_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    normSqPowC (V := V) 1 = fun x => ∑ i, ((⟪x, b i⟫_ℝ : ℝ) : ℂ) * ((⟪x, b i⟫_ℝ : ℝ) : ℂ) := by
  funext x
  rw [normSqPowC, pow_one, ← b.sum_sq_inner_left x]
  push_cast; ring_nf

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- Multiplications by functions of temperate growth commute. -/
theorem smulLeftCLM_comm {f g : V → ℂ} (hf : f.HasTemperateGrowth) (hg : g.HasTemperateGrowth)
    (T : 𝓢'(V, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ f (TemperedDistribution.smulLeftCLM ℂ g T) =
      TemperedDistribution.smulLeftCLM ℂ g (TemperedDistribution.smulLeftCLM ℂ f T) := by
  rw [TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hg hf,
    TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hf hg, mul_comm]

/-- `|x|² T*_s = (s + d)/(2π) T*_{s+2}`: `x T* = (s + d)/(2π) U*`, `x U* = −T*`. -/
theorem smulLeftCLM_normSqPowC_one_tStar (s : ℂ) :
    TemperedDistribution.smulLeftCLM ℂ (normSqPowC 1) (tStar V s) =
      ((s + finrank ℝ V) / (2 * π)) • tStar V (s + 2) := by
  set b := stdOrthonormalBasis ℝ V
  have hi := fun i => hasTemperateGrowth_ofReal_inner (b i)
  rw [normSqPowC_one_eq_sum b, TemperedDistribution.smulLeftCLM_sum
    (g := fun i x => ((⟪x, b i⟫_ℝ : ℝ) : ℂ) * ((⟪x, b i⟫_ℝ : ℝ) : ℂ)) (s := Finset.univ)
    fun i _ => (hi i).mul (hi i)]
  have e : ∀ i (T : 𝓢'(V, ℂ)), TemperedDistribution.smulLeftCLM ℂ
      (fun x : V => ((⟪x, b i⟫_ℝ : ℝ) : ℂ) * ((⟪x, b i⟫_ℝ : ℝ) : ℂ)) T =
        innerCoordMul V (b i) (innerCoordMul V (b i) T) := fun i T =>
    (TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (hi i) (hi i) T).symm
  simp only [sum_apply]
  simp_rw [e]
  simp_rw [innerCoordMul_tStar, map_smul]
  rw [← Finset.smul_sum, sum_innerCoordMul_uStar, show s + 1 + 1 = s + 2 by ring]

/-- **`|x|^{2k} T*_s = ∏_{j<k} (s + d + 2j)/(2π) T*_{s+2k}`**. -/
theorem smulLeftCLM_normSqPowC_tStar (k : ℕ) (s : ℂ) :
    TemperedDistribution.smulLeftCLM ℂ (normSqPowC k) (tStar V s) =
      (∏ j ∈ Finset.range k, ((s + finrank ℝ V + 2 * j) / (2 * π))) • tStar V (s + 2 * k) := by
  induction k with
  | zero =>
    have : normSqPowC (V := V) 0 = fun _ => 1 := by funext x; simp [normSqPowC]
    rw [this, TemperedDistribution.smulLeftCLM_const]; simp
  | succ k ih =>
    rw [← normSqPowC_add, ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
      (hasTemperateGrowth_normSqPowC k) (hasTemperateGrowth_normSqPowC 1), ih, map_smul,
      smulLeftCLM_normSqPowC_one_tStar, smul_smul, Finset.prod_range_succ]
    congr 2 <;> push_cast <;> ring

/-- `|x|² U*_s = (s + d + 1)/(2π) U*_{s+2}`, in the direction `v`. -/
theorem smulLeftCLM_normSqPowC_one_uStar (v : V) (s : ℂ) :
    TemperedDistribution.smulLeftCLM ℂ (normSqPowC 1) (uStar V v s) =
      ((s + 1 + finrank ℝ V) / (2 * π)) • uStar V v (s + 2) := by
  set b := stdOrthonormalBasis ℝ V
  have hi := fun i => hasTemperateGrowth_ofReal_inner (b i)
  rw [normSqPowC_one_eq_sum b, TemperedDistribution.smulLeftCLM_sum
    (g := fun i x => ((⟪x, b i⟫_ℝ : ℝ) : ℂ) * ((⟪x, b i⟫_ℝ : ℝ) : ℂ)) (s := Finset.univ)
    fun i _ => (hi i).mul (hi i)]
  have e : ∀ i (T : 𝓢'(V, ℂ)), TemperedDistribution.smulLeftCLM ℂ
      (fun x : V => ((⟪x, b i⟫_ℝ : ℝ) : ℂ) * ((⟪x, b i⟫_ℝ : ℝ) : ℂ)) T =
        innerCoordMul V (b i) (innerCoordMul V (b i) T) := fun i T =>
    (TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (hi i) (hi i) T).symm
  simp only [sum_apply]
  simp_rw [e]
  simp_rw [innerCoordMul_uStar_comm _ v]
  have hc : ∀ i, innerCoordMul V (b i) (innerCoordMul V v (uStar V (b i) s)) =
      innerCoordMul V v (innerCoordMul V (b i) (uStar V (b i) s)) := fun i =>
    smulLeftCLM_comm (hi i) (hasTemperateGrowth_ofReal_inner v) _
  simp_rw [hc]
  rw [← map_sum, sum_innerCoordMul_uStar, innerCoordMul_tStar,
    show s + 1 + 1 = s + 2 by ring]

/-- **`|x|^{2k} U*_s = ∏_{j<k} (s + d + 1 + 2j)/(2π) U*_{s+2k}`**, in the direction `v`. -/
theorem smulLeftCLM_normSqPowC_uStar (k : ℕ) (v : V) (s : ℂ) :
    TemperedDistribution.smulLeftCLM ℂ (normSqPowC k) (uStar V v s) =
      (∏ j ∈ Finset.range k, ((s + 1 + finrank ℝ V + 2 * j) / (2 * π))) •
        uStar V v (s + 2 * k) := by
  induction k with
  | zero =>
    have : normSqPowC (V := V) 0 = fun _ => 1 := by funext x; simp [normSqPowC]
    rw [this, TemperedDistribution.smulLeftCLM_const]; simp
  | succ k ih =>
    rw [← normSqPowC_add, ← TemperedDistribution.smulLeftCLM_smulLeftCLM_apply
      (hasTemperateGrowth_normSqPowC k) (hasTemperateGrowth_normSqPowC 1), ih, map_smul,
      smulLeftCLM_normSqPowC_one_uStar, smul_smul, Finset.prod_range_succ]
    congr 2 <;> push_cast <;> ring

/-! ## The Laplacian -/

omit [Nontrivial V] in
/-- Directional derivatives of tempered distributions commute. -/
theorem lineDerivOp_lineDerivOp_comm (u v : V) (T : 𝓢'(V, ℂ)) :
    ∂_{u} (∂_{v} T) = ∂_{v} (∂_{u} T) := by
  apply tempered_eq_of_fourier_eq
  rw [fourier_lineDerivOp_eq_innerCoordMul, fourier_lineDerivOp_eq_innerCoordMul,
    fourier_lineDerivOp_eq_innerCoordMul, fourier_lineDerivOp_eq_innerCoordMul, map_smul, map_smul,
    smul_smul, smul_smul, smulLeftCLM_comm (hasTemperateGrowth_ofReal_inner u)
      (hasTemperateGrowth_ofReal_inner v)]

/-- **`ΔT*_λ = 2πλ T*_{λ−2}`** [BDKDE04b, §3 (iii)]. -/
theorem laplacian_tStar (s : ℂ) : Δ (tStar V s) = (2 * π * s) • tStar V (s - 2) := by
  set b := stdOrthonormalBasis ℝ V
  rw [TemperedDistribution.laplacian_eq_sum b]
  simp_rw [lineDerivOp_tStar, LineDeriv.lineDerivOp_smul]
  rw [← Finset.smul_sum, sum_lineDerivOp_uStar, smul_smul, show s - 1 - 1 = s - 2 by ring]
  congr 1; ring

/-- **`ΔU*_λ = 2π(λ − 1) U*_{λ−2}`** [BDKDE04b, §3 (iii)], in the direction `v`. -/
theorem laplacian_uStar (v : V) (s : ℂ) :
    Δ (uStar V v s) = (2 * π * (s - 1)) • uStar V v (s - 2) := by
  set b := stdOrthonormalBasis ℝ V
  rw [TemperedDistribution.laplacian_eq_sum b]
  simp_rw [lineDerivOp_uStar_comm _ v, lineDerivOp_lineDerivOp_comm _ v]
  rw [← LineDeriv.lineDerivOp_sum, sum_lineDerivOp_uStar, LineDeriv.lineDerivOp_smul,
    lineDerivOp_tStar, smul_smul,
    show s - 1 - 1 = s - 2 by ring]

/-- **`(−Δ)ⁿ T*_s = (4π)ⁿ (−s/2)_n T*_{s−2n}`** for every complex `s`. -/
theorem negLaplacian_iterate_tStar (n : ℕ) (s : ℂ) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[n] (tStar V s) =
      ((4 * π) ^ n * pochC (-s / 2) n) • tStar V (s - 2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, negLaplacian_smul, laplacian_tStar, smul_neg, smul_smul,
      ← neg_smul, pochC_succ, show s - 2 * n - 2 = s - 2 * ((n + 1 : ℕ) : ℂ) by push_cast; ring]
    congr 1
    rw [pow_succ]; ring

/-- **`(−Δ)ⁿU*_s = (4π)ⁿ((1 − s)/2)_n U*_{s−2n}`**, in the direction `v`. -/
theorem negLaplacian_iterate_uStar (n : ℕ) (v : V) (s : ℂ) :
    (fun S : 𝓢'(V, ℂ) => -Δ S)^[n] (uStar V v s) =
      ((4 * π) ^ n * pochC ((1 - s) / 2) n) • uStar V v (s - 2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, negLaplacian_smul, laplacian_uStar, smul_neg, smul_smul,
      ← neg_smul, pochC_succ, show s - 2 * n - 2 = s - 2 * ((n + 1 : ℕ) : ℂ) by push_cast; ring]
    congr 1
    rw [pow_succ]; ring

/-- `⟨U*_s, (−Δ)ⁿφ⟩_v = (4π)ⁿ((1 − s)/2)_n ⟨U*_{s−2n}, φ⟩_v`. -/
theorem uStar_negLaplacian_iterate (n : ℕ) (v : V) (s : ℂ) (φ : 𝓢(V, ℂ)) :
    uStar V v s ((fun ψ : 𝓢(V, ℂ) => -Δ ψ)^[n] φ) =
      (4 * π) ^ n * pochC ((1 - s) / 2) n * uStar V v (s - 2 * n) φ := by
  have := congrArg (fun T : 𝓢'(V, ℂ) => T φ) (negLaplacian_iterate_uStar (V := V) n v s)
  simp only [negLaplacian_iterate_apply, smul_apply, smul_eq_mul] at this
  exact this

/-- **[BDKDE04, (4.4)]: `Δᵏ T*_λ = (4π)ᵏ (λ/2)(λ/2 − 1)⋯(λ/2 − k + 1) T*_{λ−2k}`** for every complex
`λ`, the product being `Γ(λ/2 + 1)/Γ(λ/2 − k + 1)`; `(−1)ᵏ` times `negLaplacian_iterate_tStar`. -/
theorem laplacian_iterate_tStar (k : ℕ) (s : ℂ) :
    (fun T : 𝓢'(V, ℂ) => Δ T)^[k] (tStar V s) =
      ((4 * π) ^ k * ∏ j ∈ Finset.range k, (s / 2 - j)) • tStar V (s - 2 * k) := by
  rw [laplacian_iterate_eq, negLaplacian_iterate_tStar, smul_smul, prod_range_sub_natCast_eq,
    neg_div]
  congr 1; ring

/-! ## The constants -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `N(−a − d) = π^{−a/2}/Γ(−a/2)`. -/
theorem radialNormalizer_neg_sub (a : ℂ) :
    radialNormalizer V (-a - finrank ℝ V) = (π : ℂ) ^ (-a / 2) * (Complex.Gamma (-a / 2))⁻¹ := by
  rw [radialNormalizer, show (-a - (finrank ℝ V : ℂ) + finrank ℝ V) / 2 = -a / 2 by ring]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `N(2k) = π^{d/2} πᵏ/Γ(d/2 + k)`. -/
theorem radialNormalizer_two_mul (k : ℕ) :
    radialNormalizer V (2 * k) =
      (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * π ^ k * (Complex.Gamma (finrank ℝ V / 2 + k))⁻¹ := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [radialNormalizer, show (2 * (k : ℂ) + finrank ℝ V) / 2 = finrank ℝ V / 2 + k by ring,
    Complex.cpow_add _ _ hπ, Complex.cpow_natCast]

variable (V) in
/-- **`c_m(α, β) = π^{m/2} Γ(−(α + β + m)/2)/(Γ(−α/2) Γ(−β/2))`** [BDKDE04, Theorem 4.1],
`m = dim V`. -/
def convConst (α β : ℂ) : ℂ :=
  (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * Complex.Gamma (-(α + β + finrank ℝ V) / 2) *
    (Complex.Gamma (-α / 2))⁻¹ * (Complex.Gamma (-β / 2))⁻¹

variable (V) in
/-- **The constant of `U*_α ∗ U*_β`**,
`π^{m/2+1} Γ(−(α + β + m)/2)/(Γ((1 − α)/2) Γ((1 − β)/2))` [BDKDE04b, (4.4)]. -/
def convConstUU (α β : ℂ) : ℂ :=
  (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1) * Complex.Gamma (-(α + β + finrank ℝ V) / 2) *
    (Complex.Gamma ((1 - α) / 2))⁻¹ * (Complex.Gamma ((1 - β) / 2))⁻¹

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem convConst_comm (α β : ℂ) : convConst V α β = convConst V β α := by
  unfold convConst; rw [add_comm α β]; ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem convConstUU_comm (α β : ℂ) : convConstUU V α β = convConstUU V β α := by
  unfold convConstUU; rw [add_comm α β]; ring

variable (V) in
/-- The constant of a convolution with a polynomial in frequency space,
`π^{m/2} ∏_{j<k} (z + j)/Γ(m/2 + k)`; it is `c_m(−m − 2k, β)` for `z = −β/2`. -/
def pochConst (z : ℂ) (k : ℕ) : ℂ :=
  (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * pochC z k * (Complex.Gamma (finrank ℝ V / 2 + k))⁻¹

/-- `∏_{j<k} (2z + 2j)/(2π) = π^{−k} (z)_k`. -/
theorem prod_two_mul_div_two_pi (z : ℂ) (k : ℕ) :
    ∏ j ∈ Finset.range k, ((2 * z + 2 * j) / (2 * π)) = (π : ℂ)⁻¹ ^ k * pochC z k := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [pochC_eq_prod_range, ← Finset.card_range k, ← Finset.prod_const, Finset.card_range,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  field_simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `N(2k) ∏_{j<k} (2z + 2j)/(2π) = π^{m/2} ∏_{j<k}(z + j)/Γ(m/2 + k)`. -/
theorem radialNormalizer_two_mul_mul_prod (z : ℂ) (k : ℕ) :
    radialNormalizer V (2 * k) * ∏ j ∈ Finset.range k, ((2 * z + 2 * j) / (2 * π)) =
      pochConst V z k := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [prod_two_mul_div_two_pi, radialNormalizer_two_mul, pochConst, inv_pow]
  field_simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- **`c_m(−m − 2k, β) = π^{m/2} ∏_{j<k}(j − β/2)/Γ(m/2 + k)`** off the points where both
`Γ(k − β/2)` and `Γ(−β/2)` have poles. -/
theorem convConst_neg_finrank_sub_two_mul (k : ℕ) (β : ℂ)
    (h : ∀ n : ℕ, β - 2 * k ≠ 2 * n) :
    convConst V (-(finrank ℝ V : ℂ) - 2 * k) β = pochConst V (-β / 2) k := by
  rw [convConst, pochConst, pochC_eq_Gamma_mul_inv _ _ fun n hn => h n (by
    linear_combination -2 * hn),
    show -((-(finrank ℝ V : ℂ) - 2 * k) + β + finrank ℝ V) / 2 = -β / 2 + k by ring,
    show -(-(finrank ℝ V : ℂ) - 2 * k) / 2 = finrank ℝ V / 2 + k by ring]
  ring

variable (V) in
/-- The constant of `U*_α ∗ U*_β` with a polynomial factor in frequency space,
`π^{m/2+1} ∏_{j<k} (z + j)/Γ(m/2 + k + 1)`; it is the constant of `U*_{−m−2k−1} ∗ U*_β` for
`z = (1 − β)/2`. -/
def pochConstUU (z : ℂ) (k : ℕ) : ℂ :=
  (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1) * pochC z k *
    (Complex.Gamma (finrank ℝ V / 2 + k + 1))⁻¹

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem radialNormalizer_two_mul_succ_mul_prod (z : ℂ) (k : ℕ) :
    radialNormalizer V (2 * ((k + 1 : ℕ) : ℂ)) *
        ∏ j ∈ Finset.range k, ((2 * z + 2 * j) / (2 * π)) = pochConstUU V z k := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [prod_two_mul_div_two_pi, radialNormalizer_two_mul, pochConstUU, Complex.cpow_add _ _ hπ,
    Complex.cpow_one, pow_succ, inv_pow,
    show (finrank ℝ V : ℂ) / 2 + ((k + 1 : ℕ) : ℂ) = finrank ℝ V / 2 + k + 1 by push_cast; ring]
  field_simp

/-! ## The Fourier transforms of `T*`, `U*` as functions -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] [InnerProductSpace ℝ V] in
theorem cpow_norm_mul_cpow_norm {x : V} (hx : x ≠ 0) (a b : ℂ) :
    (‖x‖ : ℂ) ^ a * (‖x‖ : ℂ) ^ b = (‖x‖ : ℂ) ^ (a + b) :=
  (Complex.cpow_add _ _ (by exact_mod_cast norm_ne_zero_iff.2 hx)).symm

omit [Nontrivial V] in
/-- `|x|^e w φ` is integrable for `Re e > −d`, `w` bounded, `φ` Schwartz. -/
theorem integrable_cpow_norm_mul_bdd {e : ℂ} (he : -(finrank ℝ V : ℝ) < e.re) {w : V → ℂ}
    (hw : AEStronglyMeasurable w) {C : ℝ} (hb : ∀ x, ‖w x‖ ≤ C) (φ : 𝓢(V, ℂ)) :
    Integrable (fun x => (‖x‖ : ℂ) ^ e * w x * φ x) :=
  integrable_weight_mul_schwartz (w := fun x => (‖x‖ : ℂ) ^ e * w x)
    ((aestronglyMeasurable_cpow_norm e).mul hw) he (C := C)
    (fun x => by
      rw [norm_mul, mul_comm C]
      exact mul_le_mul (norm_cpow_norm_le e x |>.trans_eq (one_mul _)) (hb x) (norm_nonneg _)
        (by positivity)) φ

omit [Nontrivial V] in
theorem aestronglyMeasurable_inner_div_norm (v : V) :
    AEStronglyMeasurable (fun x : V => (((⟪x, v⟫_ℝ / ‖x‖ : ℝ)) : ℂ)) :=
  (Complex.continuous_ofReal.measurable.comp ((continuous_id.inner continuous_const).measurable.div
    measurable_norm)).aestronglyMeasurable

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem norm_inner_div_norm_le (x v : V) : ‖(((⟪x, v⟫_ℝ / ‖x‖ : ℝ)) : ℂ)‖ ≤ ‖v‖ := by
  rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_inner_div_norm_le x v

/-- `𝓕T*_α` is the function `N(−α−d) |ξ|^{−α−d}` for `Re α < 0`. -/
theorem isFunctionDist_fourier_tStar {α : ℂ} (h : α.re < 0) :
    IsFunctionDist (𝓕 (tStar V α)) (fun ξ => radialNormalizer V (-α - finrank ℝ V) *
      (‖ξ‖ : ℂ) ^ (-α - finrank ℝ V)) := by
  rw [fourier_tStar]
  exact isFunctionDist_tStar (by rw [re_neg_sub_finrank V]; linarith)

/-- `𝓕U*_α` is the function `−i N(−α−d+1) |ξ|^{−α−d} ⟨ω, v⟩` for `Re α < 0`. -/
theorem isFunctionDist_fourier_uStar (v : V) {α : ℂ} (h : α.re < 0) :
    IsFunctionDist (𝓕 (uStar V v α)) (fun ξ => -Complex.I * (radialNormalizer V
      (-α - finrank ℝ V + 1) * ((‖ξ‖ : ℂ) ^ (-α - finrank ℝ V) *
        ((⟪ξ, v⟫_ℝ / ‖ξ‖ : ℝ) : ℂ)))) := by
  rw [fourier_uStar]
  exact (isFunctionDist_uStar v (by rw [re_neg_sub_finrank V]; linarith)).smul _

/-- `T*_{2k}` is the polynomial `N(2k) |x|^{2k}`. -/
theorem isFunctionDist_tStar_two_mul (k : ℕ) :
    IsFunctionDist (tStar V (2 * k)) (fun x => radialNormalizer V (2 * k) * normSqPowC k x) := by
  have h := isFunctionDist_tStar (V := V) (s := 2 * k) (by
    have := finrank_pos_real (V := V); have hk : (0 : ℝ) ≤ k := k.cast_nonneg; simp; linarith)
  refine h.congr_ae (Eventually.of_forall fun x => ?_)
  simp only [normSqPowC_eq_cpow]; push_cast; ring_nf

/-- `U*_{2k+1}` is the polynomial `N(2k + 2) |x|^{2k} ⟨x, v⟩`. -/
theorem isFunctionDist_uStar_two_mul_add_one (v : V) (k : ℕ) :
    IsFunctionDist (uStar V v (2 * k + 1))
      (fun x => radialNormalizer V (2 * ((k + 1 : ℕ) : ℂ)) * (normSqPowC k x *
        ((⟪x, v⟫_ℝ : ℝ) : ℂ))) := by
  have h := isFunctionDist_uStar (V := V) v (s := 2 * k + 1) (by
    have := finrank_pos_real (V := V); have hk : (0 : ℝ) ≤ k := k.cast_nonneg; simp; linarith)
  refine h.congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [cpow_add_one_mul_inner_div, normSqPowC_eq_cpow]
  push_cast; ring_nf

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem hasTemperateGrowth_const_mul_normSqPowC (c : ℂ) (k : ℕ) :
    (fun x : V => c * normSqPowC k x).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const c).mul (hasTemperateGrowth_normSqPowC k)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem hasTemperateGrowth_const_mul_normSqPowC_inner (c : ℂ) (k : ℕ) (v : V) :
    (fun x : V => c * (normSqPowC k x * ((⟪x, v⟫_ℝ : ℝ) : ℂ))).HasTemperateGrowth :=
  (Function.HasTemperateGrowth.const c).mul
    ((hasTemperateGrowth_normSqPowC k).mul (hasTemperateGrowth_ofReal_inner v))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem smulLeftCLM_normSqPowC_mul_inner (k : ℕ) (v : V) (T : 𝓢'(V, ℂ)) :
    TemperedDistribution.smulLeftCLM ℂ (fun x => normSqPowC k x * ((⟪x, v⟫_ℝ : ℝ) : ℂ)) T =
      TemperedDistribution.smulLeftCLM ℂ (normSqPowC k) (innerCoordMul V v T) := by
  rw [show (fun x => normSqPowC k x * ((⟪x, v⟫_ℝ : ℝ) : ℂ)) =
    (fun x : V => ((⟪x, v⟫_ℝ : ℝ) : ℂ)) * normSqPowC k from funext fun x => mul_comm _ _]
  exact (TemperedDistribution.smulLeftCLM_smulLeftCLM_apply (hasTemperateGrowth_ofReal_inner v)
    (hasTemperateGrowth_normSqPowC k) T).symm

/-! ## The constants as products of normalizers -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- **`c_m(α, β) N(−α−β−2m) = N(−α−m) N(−β−m)`**, `Γ(−(α + β + m)/2) ≠ 0`. -/
theorem convConst_mul_radialNormalizer {α β : ℂ}
    (hz : Complex.Gamma (-(α + β + finrank ℝ V) / 2) ≠ 0) :
    convConst V α β * radialNormalizer V (-(α + β + finrank ℝ V) - finrank ℝ V) =
      radialNormalizer V (-α - finrank ℝ V) * radialNormalizer V (-β - finrank ℝ V) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [convConst, radialNormalizer_neg_sub, radialNormalizer_neg_sub, radialNormalizer_neg_sub]
  have e : (π : ℂ) ^ (-α / 2) * (π : ℂ) ^ (-β / 2) =
      (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * (π : ℂ) ^ (-(α + β + finrank ℝ V) / 2) := by
    rw [← Complex.cpow_add _ _ hπ, ← Complex.cpow_add _ _ hπ]; congr 1; ring
  calc _ = (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * (π : ℂ) ^ (-(α + β + finrank ℝ V) / 2) *
        (Complex.Gamma (-α / 2))⁻¹ * (Complex.Gamma (-β / 2))⁻¹ *
        (Complex.Gamma (-(α + β + finrank ℝ V) / 2) *
          (Complex.Gamma (-(α + β + finrank ℝ V) / 2))⁻¹) := by ring
    _ = _ := by rw [← e, mul_inv_cancel₀ hz]; ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `K_{UU}(α, β) N(−α−β−2m) = N(−α−m+1) N(−β−m+1)`, `Γ(−(α + β + m)/2) ≠ 0`. -/
theorem convConstUU_mul_radialNormalizer {α β : ℂ}
    (hz : Complex.Gamma (-(α + β + finrank ℝ V) / 2) ≠ 0) :
    convConstUU V α β * radialNormalizer V (-(α + β + finrank ℝ V) - finrank ℝ V) =
      radialNormalizer V (-α - finrank ℝ V + 1) * radialNormalizer V (-β - finrank ℝ V + 1) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [convConstUU, radialNormalizer_neg_sub, show -α - (finrank ℝ V : ℂ) + 1 =
    -(α - 1) - finrank ℝ V by ring, show -β - (finrank ℝ V : ℂ) + 1 = -(β - 1) - finrank ℝ V by ring,
    radialNormalizer_neg_sub, radialNormalizer_neg_sub, show -(α - 1) / 2 = (1 - α) / 2 by ring,
    show -(β - 1) / 2 = (1 - β) / 2 by ring]
  have e : (π : ℂ) ^ ((1 - α) / 2) * (π : ℂ) ^ ((1 - β) / 2) =
      (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1) * (π : ℂ) ^ (-(α + β + finrank ℝ V) / 2) := by
    rw [← Complex.cpow_add _ _ hπ, ← Complex.cpow_add _ _ hπ]; congr 1; ring
  calc _ = (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2 + 1) * (π : ℂ) ^ (-(α + β + finrank ℝ V) / 2) *
        (Complex.Gamma ((1 - α) / 2))⁻¹ * (Complex.Gamma ((1 - β) / 2))⁻¹ *
        (Complex.Gamma (-(α + β + finrank ℝ V) / 2) *
          (Complex.Gamma (-(α + β + finrank ℝ V) / 2))⁻¹) := by ring
    _ = _ := by rw [← e, mul_inv_cancel₀ hz]; ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem Gamma_neg_div_two_ne_zero {a : ℂ} (h : a.re < 0) : Complex.Gamma (-a / 2) ≠ 0 :=
  Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)

/-! ## The convolutions on the function region -/

/-- **[BDKDE04, Lemma 4.2, Theorem 4.1]: `T*_α ∗ T*_β = c_m(α, β) T*_{α+β+m}`**, a genuine
convolution for `Re α < 0`, `Re β < 0`, `Re (α + β) < −m`: `F` of both sides is
`N(−α−m)N(−β−m) |ξ|^{−α−β−2m}`. -/
theorem isTemperedConvolution_tStar_tStar {α β : ℂ} (hα : α.re < 0) (hβ : β.re < 0)
    (hαβ : (α + β).re < -(finrank ℝ V : ℝ)) :
    IsTemperedConvolution (tStar V α) (tStar V β)
      (convConst V α β • tStar V (α + β + finrank ℝ V)) := by
  set d := (finrank ℝ V : ℂ)
  set e := -(α + β + d) - d with he_def
  have he : -(finrank ℝ V : ℝ) < e.re := by
    simp only [he_def, d, Complex.sub_re, Complex.neg_re, Complex.add_re, Complex.natCast_re] at hαβ ⊢
    linarith
  have hz : Complex.Gamma (-(α + β + d) / 2) ≠ 0 := Gamma_neg_div_two_ne_zero (by
    simp only [d, Complex.add_re, Complex.natCast_re] at hαβ ⊢; linarith)
  unfold IsTemperedConvolution
  rw [show 𝓕 (convConst V α β • tStar V (α + β + d)) = convConst V α β • tStar V e by
    rw [FourierTransform.fourier_smul, fourier_tStar]]
  refine isTemperedProduct_of_functions (isFunctionDist_fourier_tStar hα)
    (isFunctionDist_fourier_tStar hβ) (fun φ => ?_) ?_
  · refine ((integrable_cpow_norm_mul_bdd he (aestronglyMeasurable_const (b := (1 : ℂ)))
      (fun _ => (norm_one (α := ℂ)).le) φ).const_mul
      (radialNormalizer V (-α - d) * radialNormalizer V (-β - d))).congr ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with x hx
    rw [show e = (-α - d) + (-β - d) by ring, ← cpow_norm_mul_cpow_norm hx]
    ring
  · refine ((isFunctionDist_tStar he).smul (convConst V α β)).congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with x hx
    rw [← mul_assoc, convConst_mul_radialNormalizer hz, show e = (-α - d) + (-β - d) by ring,
      ← cpow_norm_mul_cpow_norm hx]
    ring

/-- **[BDKDE04, Theorem 4.8 (i)]: `U*_α ∗ T*_β = c_m(α − 1, β) U*_{α+β+m}`**, in the direction `v`,
a genuine convolution for `Re α < 0`, `Re β < 0`, `Re (α + β) < −m`. -/
theorem isTemperedConvolution_uStar_tStar (v : V) {α β : ℂ} (hα : α.re < 0) (hβ : β.re < 0)
    (hαβ : (α + β).re < -(finrank ℝ V : ℝ)) :
    IsTemperedConvolution (uStar V v α) (tStar V β)
      (convConst V (α - 1) β • uStar V v (α + β + finrank ℝ V)) := by
  set d := (finrank ℝ V : ℂ)
  set e := -(α + β + d) - d with he_def
  have he : -(finrank ℝ V : ℝ) < e.re := by
    simp only [he_def, d, Complex.sub_re, Complex.neg_re, Complex.add_re, Complex.natCast_re] at hαβ ⊢
    linarith
  have hz : Complex.Gamma (-((α - 1) + β + d) / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp only [d, Complex.add_re] at hαβ ⊢
    norm_num; linarith)
  unfold IsTemperedConvolution
  rw [show 𝓕 (convConst V (α - 1) β • uStar V v (α + β + d)) =
    convConst V (α - 1) β • ((-Complex.I) • uStar V v e) by
    rw [FourierTransform.fourier_smul, fourier_uStar]]
  refine isTemperedProduct_of_functions (isFunctionDist_fourier_uStar v hα)
    (isFunctionDist_fourier_tStar hβ) (fun φ => ?_) ?_
  · refine ((integrable_cpow_norm_mul_bdd he (aestronglyMeasurable_inner_div_norm v)
      (fun x => norm_inner_div_norm_le x v) φ).const_mul
      (-Complex.I * radialNormalizer V (-α - d + 1) * radialNormalizer V (-β - d))).congr ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with x hx
    rw [show e = (-α - d) + (-β - d) by ring, ← cpow_norm_mul_cpow_norm hx]
    ring
  · refine (((isFunctionDist_uStar v he).smul (-Complex.I)).smul
      (convConst V (α - 1) β)).congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with x hx
    have hc := convConst_mul_radialNormalizer (V := V) hz
    rw [show -((α - 1) + β + d) - d = e + 1 by ring, show -(α - 1) - d = -α - d + 1 by ring] at hc
    have hxe : (‖x‖ : ℂ) ^ e = (‖x‖ : ℂ) ^ (-α - d) * (‖x‖ : ℂ) ^ (-β - d) := by
      rw [cpow_norm_mul_cpow_norm hx]; congr 1; ring
    rw [hxe]
    linear_combination (-Complex.I) * (‖x‖ : ℂ) ^ (-α - d) * (‖x‖ : ℂ) ^ (-β - d) *
      ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * hc

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `∑ᵢ ⟨ω, bᵢ⟩² = 1`, `ω = x/|x|`, `x ≠ 0`. -/
theorem sum_inner_div_norm_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) {x : V}
    (hx : x ≠ 0) : ∑ i, (((⟪x, b i⟫_ℝ / ‖x‖ : ℝ)) : ℂ) * (((⟪x, b i⟫_ℝ / ‖x‖ : ℝ)) : ℂ) = 1 := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h : ∑ i, (⟪x, b i⟫_ℝ / ‖x‖) * (⟪x, b i⟫_ℝ / ‖x‖) = 1 := by
    rw [show ∑ i, (⟪x, b i⟫_ℝ / ‖x‖) * (⟪x, b i⟫_ℝ / ‖x‖) = (∑ i, ⟪x, b i⟫_ℝ ^ 2) / ‖x‖ ^ 2 by
      rw [Finset.sum_div]; congr 1; funext i; ring, b.sum_sq_inner_left]
    field_simp
  exact_mod_cast h

/-- **[BDKDE04, Theorem 4.8 (ii)]: `U*_α ∗ U*_β = π^{m/2+1}Γ(−(α + β + m)/2)/(Γ((1 − α)/2)
Γ((1 − β)/2)) T*_{α+β+m}`**, the scalar part `−∑ᵢ U*_{α,bᵢ} ∗ U*_{β,bᵢ}` of the Clifford convolution
for an orthonormal basis `b`, a genuine convolution for `Re α < 0`, `Re β < 0`, `Re (α + β) < −m`. -/
theorem isTemperedConvolutionSum_uStar_uStar {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    {α β : ℂ} (hα : α.re < 0) (hβ : β.re < 0) (hαβ : (α + β).re < -(finrank ℝ V : ℝ)) :
    IsTemperedConvolutionSum (fun i => uStar V (b i) α) (fun i => uStar V (b i) β)
      ((-convConstUU V α β) • tStar V (α + β + finrank ℝ V)) := by
  set d := (finrank ℝ V : ℂ)
  set e := -(α + β + d) - d with he_def
  have he : -(finrank ℝ V : ℝ) < e.re := by
    simp only [he_def, d, Complex.sub_re, Complex.neg_re, Complex.add_re, Complex.natCast_re] at hαβ ⊢
    linarith
  have hz : Complex.Gamma (-(α + β + d) / 2) ≠ 0 := Gamma_neg_div_two_ne_zero (by
    simp only [d, Complex.add_re, Complex.natCast_re] at hαβ ⊢; linarith)
  unfold IsTemperedConvolutionSum
  rw [show 𝓕 ((-convConstUU V α β) • tStar V (α + β + d)) = (-convConstUU V α β) • tStar V e by
    rw [FourierTransform.fourier_smul, fourier_tStar]]
  refine isTemperedProductSum_of_functions (fun i => isFunctionDist_fourier_uStar (b i) hα)
    (fun i => isFunctionDist_fourier_uStar (b i) hβ) (fun i φ => ?_) ?_
  · have hb : ∀ x : V, ‖(((⟪x, b i⟫_ℝ / ‖x‖ : ℝ)) : ℂ) * (((⟪x, b i⟫_ℝ / ‖x‖ : ℝ)) : ℂ)‖ ≤
        ‖b i‖ * ‖b i‖ := fun x => by
      rw [norm_mul]
      exact mul_le_mul (norm_inner_div_norm_le x _) (norm_inner_div_norm_le x _) (norm_nonneg _)
        (norm_nonneg _)
    refine ((integrable_cpow_norm_mul_bdd he ((aestronglyMeasurable_inner_div_norm (b i)).mul
      (aestronglyMeasurable_inner_div_norm (b i))) hb φ).const_mul
      (-(radialNormalizer V (-α - d + 1) * radialNormalizer V (-β - d + 1)))).congr ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with x hx
    rw [show e = (-α - d) + (-β - d) by ring, ← cpow_norm_mul_cpow_norm hx]
    simp only [Pi.mul_apply, d]
    ring_nf; rw [Complex.I_sq]; ring
  · refine ((isFunctionDist_tStar he).smul (-convConstUU V α β)).congr_ae ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with x hx
    have hc := convConstUU_mul_radialNormalizer (V := V) hz
    have hs := sum_inner_div_norm_sq b hx
    have hsum : ∑ i, -Complex.I * (radialNormalizer V (-α - d + 1) * ((‖x‖ : ℂ) ^ (-α - d) *
        ((⟪x, b i⟫_ℝ / ‖x‖ : ℝ) : ℂ))) * (-Complex.I * (radialNormalizer V (-β - d + 1) *
          ((‖x‖ : ℂ) ^ (-β - d) * ((⟪x, b i⟫_ℝ / ‖x‖ : ℝ) : ℂ)))) =
        -(radialNormalizer V (-α - d + 1) * radialNormalizer V (-β - d + 1) * (‖x‖ : ℂ) ^ e) *
          ∑ i, (((⟪x, b i⟫_ℝ / ‖x‖ : ℝ)) : ℂ) * (((⟪x, b i⟫_ℝ / ‖x‖ : ℝ)) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show e = (-α - d) + (-β - d) by ring, ← cpow_norm_mul_cpow_norm hx]
      ring_nf; rw [Complex.I_sq]; ring
    rw [hsum, hs]
    linear_combination (-(‖x‖ : ℂ) ^ e) * hc

/-! ## The convolutions with a polynomial factor in frequency space -/

/-- `𝓕T*_{−d−2k} = T*_{2k}`. -/
theorem fourier_tStar_neg_sub_two_mul (k : ℕ) :
    𝓕 (tStar V (-(finrank ℝ V : ℂ) - 2 * k)) = tStar V (2 * k) := by
  rw [fourier_tStar]; congr 1; ring

/-- `𝓕U*_{−d−2k−1} = −i U*_{2k+1}`. -/
theorem fourier_uStar_neg_sub_two_mul_sub_one (v : V) (k : ℕ) :
    𝓕 (uStar V v (-(finrank ℝ V : ℂ) - 2 * k - 1)) = (-Complex.I) • uStar V v (2 * k + 1) := by
  rw [fourier_uStar]; congr 2; ring

/-- `𝓕U*_{−d−2k−1}` is the polynomial `−i N(2k + 2) |ξ|^{2k} ⟨ξ, v⟩`. -/
theorem isFunctionDist_fourier_uStar_neg_sub_two_mul_sub_one (v : V) (k : ℕ) :
    IsFunctionDist (𝓕 (uStar V v (-(finrank ℝ V : ℂ) - 2 * k - 1)))
      (fun x => (-Complex.I * radialNormalizer V (2 * ((k + 1 : ℕ) : ℂ))) *
        (normSqPowC k x * ((⟪x, v⟫_ℝ : ℝ) : ℂ))) := by
  rw [fourier_uStar_neg_sub_two_mul_sub_one]
  exact ((isFunctionDist_uStar_two_mul_add_one v k).smul _).congr_ae
    (Eventually.of_forall fun x => by simp only; ring)

/-- **[BDKDE04, Lemma 4.3]: `T*_{−m−2k} ∗ T*_β = c_m(−m − 2k, β) T*_{β−2k}`** for every complex
`β`, a genuine convolution (`F T*_{−m−2k} = T*_{2k}` is a polynomial), the constant
`c_m(−m − 2k, β) = π^{m/2} ∏_{j<k}(j − β/2)/Γ(m/2 + k)` read by continuity in `β`. -/
theorem isTemperedConvolution_tStar_neg_sub_two_mul (k : ℕ) (β : ℂ) :
    IsTemperedConvolution (tStar V (-(finrank ℝ V : ℂ) - 2 * k)) (tStar V β)
      (pochConst V (-β / 2) k • tStar V (β - 2 * k)) := by
  unfold IsTemperedConvolution
  have key : 𝓕 (pochConst V (-β / 2) k • tStar V (β - 2 * k)) =
      TemperedDistribution.smulLeftCLM ℂ (fun x => radialNormalizer V (2 * k) * normSqPowC k x)
        (𝓕 (tStar V β)) := by
    rw [smulLeftCLM_const_mul _ (hasTemperateGrowth_normSqPowC k), fourier_tStar,
      smulLeftCLM_normSqPowC_tStar, smul_smul, FourierTransform.fourier_smul, fourier_tStar,
      ← radialNormalizer_two_mul_mul_prod]
    congr 2
    · refine Finset.prod_congr rfl fun j _ => ?_; ring
    · ring
  rw [fourier_tStar_neg_sub_two_mul, key]
  exact isTemperedProduct_of_temperate_left (hasTemperateGrowth_const_mul_normSqPowC _ k)
    (isFunctionDist_tStar_two_mul k)

/-- **[BDKDE04, Theorem 4.8 (i)], `α = −m − 2k − 1`**: `U*_{−m−2k−1} ∗ T*_β =
c_m(−m − 2k − 2, β) U*_{β−2k−1}` for every complex `β`, a genuine convolution, the constant
`π^{m/2} ∏_{j≤k}(j − β/2)/Γ(m/2 + k + 1)`. -/
theorem isTemperedConvolution_uStar_neg_sub_two_mul_sub_one (v : V) (k : ℕ) (β : ℂ) :
    IsTemperedConvolution (uStar V v (-(finrank ℝ V : ℂ) - 2 * k - 1)) (tStar V β)
      (pochConst V (-β / 2) (k + 1) • uStar V v (β - 2 * k - 1)) := by
  unfold IsTemperedConvolution
  have hp := hasTemperateGrowth_const_mul_normSqPowC_inner
    (-Complex.I * radialNormalizer V (2 * ((k + 1 : ℕ) : ℂ))) k v
  have key : 𝓕 (pochConst V (-β / 2) (k + 1) • uStar V v (β - 2 * k - 1)) =
      TemperedDistribution.smulLeftCLM ℂ (fun x => (-Complex.I *
        radialNormalizer V (2 * ((k + 1 : ℕ) : ℂ))) * (normSqPowC k x * ((⟪x, v⟫_ℝ : ℝ) : ℂ)))
        (𝓕 (tStar V β)) := by
    rw [smulLeftCLM_const_mul _ (g := fun x => normSqPowC k x * ((⟪x, v⟫_ℝ : ℝ) : ℂ))
        ((hasTemperateGrowth_normSqPowC k).mul (hasTemperateGrowth_ofReal_inner v)),
      smulLeftCLM_normSqPowC_mul_inner, fourier_tStar,
      innerCoordMul_tStar, map_smul, smulLeftCLM_normSqPowC_uStar, smul_smul, smul_smul,
      FourierTransform.fourier_smul, fourier_uStar, smul_smul,
      ← radialNormalizer_two_mul_mul_prod, Finset.prod_range_succ']
    congr 1
    · have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
      rw [show ∏ j ∈ Finset.range k, ((2 * (-β / 2) + 2 * ((j + 1 : ℕ) : ℂ)) / (2 * π)) =
          ∏ j ∈ Finset.range k, ((-β - finrank ℝ V + 1 + 1 + finrank ℝ V + 2 * j) / (2 * π)) from
        Finset.prod_congr rfl fun j _ => by push_cast; ring]
      push_cast
      ring
    · congr 1; ring
  rw [key]
  exact isTemperedProduct_of_temperate_left hp
    (isFunctionDist_fourier_uStar_neg_sub_two_mul_sub_one v k)

/-- **[BDKDE04, Theorem 4.8 (i)], `β = −m − 2l`**: `U*_α ∗ T*_{−m−2l} = c_m(α − 1, −m − 2l)
U*_{α−2l}` for every complex `α`, a genuine convolution, the constant
`π^{m/2} ∏_{j<l}(j + (1 − α)/2)/Γ(m/2 + l)`. -/
theorem isTemperedConvolution_uStar_tStar_neg_sub_two_mul (v : V) (α : ℂ) (l : ℕ) :
    IsTemperedConvolution (uStar V v α) (tStar V (-(finrank ℝ V : ℂ) - 2 * l))
      (pochConst V ((1 - α) / 2) l • uStar V v (α - 2 * l)) := by
  refine IsTemperedProduct.symm ?_
  have key : 𝓕 (pochConst V ((1 - α) / 2) l • uStar V v (α - 2 * l)) =
      TemperedDistribution.smulLeftCLM ℂ (fun x => radialNormalizer V (2 * l) * normSqPowC l x)
        (𝓕 (uStar V v α)) := by
    rw [smulLeftCLM_const_mul _ (hasTemperateGrowth_normSqPowC l), fourier_uStar, map_smul,
      smulLeftCLM_normSqPowC_uStar, smul_smul, smul_smul, FourierTransform.fourier_smul,
      fourier_uStar, smul_smul, ← radialNormalizer_two_mul_mul_prod]
    congr 1
    · rw [show ∏ j ∈ Finset.range l, ((2 * ((1 - α) / 2) + 2 * j) / (2 * π)) =
          ∏ j ∈ Finset.range l, ((-α - finrank ℝ V + 1 + finrank ℝ V + 2 * j) / (2 * π)) from
        Finset.prod_congr rfl fun j _ => by ring]
      ring
    · congr 1; ring
  rw [fourier_tStar_neg_sub_two_mul, key]
  exact isTemperedProduct_of_temperate_left (hasTemperateGrowth_const_mul_normSqPowC _ l)
    (isFunctionDist_tStar_two_mul l)

/-- **[BDKDE04, Theorem 4.8 (ii)], `α = −m − 2k − 1`**: the scalar part of
`U*_{−m−2k−1} ∗ U*_β = π^{m/2+1} ∏_{j<k}(j + (1 − β)/2)/Γ(m/2 + k + 1) T*_{β−2k−1}`, for every
complex `β`, a genuine convolution. -/
theorem isTemperedConvolutionSum_uStar_neg_sub_two_mul_sub_one {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) (k : ℕ) (β : ℂ) :
    IsTemperedConvolutionSum (fun i => uStar V (b i) (-(finrank ℝ V : ℂ) - 2 * k - 1))
      (fun i => uStar V (b i) β) ((-pochConstUU V ((1 - β) / 2) k) • tStar V (β - 2 * k - 1)) := by
  unfold IsTemperedConvolutionSum
  set c := -Complex.I * radialNormalizer V (2 * ((k + 1 : ℕ) : ℂ))
  have key : 𝓕 ((-pochConstUU V ((1 - β) / 2) k) • tStar V (β - 2 * k - 1)) =
      ∑ i, TemperedDistribution.smulLeftCLM ℂ (fun x => c * (normSqPowC k x *
        ((⟪x, b i⟫_ℝ : ℝ) : ℂ))) (𝓕 (uStar V (b i) β)) := by
    have e : ∀ i, TemperedDistribution.smulLeftCLM ℂ (fun x => c * (normSqPowC k x *
        ((⟪x, b i⟫_ℝ : ℝ) : ℂ))) (𝓕 (uStar V (b i) β)) = (c * (-Complex.I)) •
          TemperedDistribution.smulLeftCLM ℂ (normSqPowC k)
            (innerCoordMul V (b i) (uStar V (b i) (-β - finrank ℝ V))) := fun i => by
      rw [smulLeftCLM_const_mul _ (g := fun x => normSqPowC k x * ((⟪x, b i⟫_ℝ : ℝ) : ℂ))
        ((hasTemperateGrowth_normSqPowC k).mul (hasTemperateGrowth_ofReal_inner (b i))),
        smulLeftCLM_normSqPowC_mul_inner, fourier_uStar,
        map_smul, map_smul, smul_smul]
    simp_rw [e]
    rw [← Finset.smul_sum, ← map_sum, sum_innerCoordMul_uStar,
      smulLeftCLM_normSqPowC_tStar, smul_smul, FourierTransform.fourier_smul, fourier_tStar,
      ← radialNormalizer_two_mul_succ_mul_prod]
    congr 1
    · rw [show ∏ j ∈ Finset.range k, ((2 * ((1 - β) / 2) + 2 * j) / (2 * π)) =
          ∏ j ∈ Finset.range k, ((-β - finrank ℝ V + 1 + finrank ℝ V + 2 * j) / (2 * π)) from
        Finset.prod_congr rfl fun j _ => by ring]
      simp only [c]
      linear_combination (-radialNormalizer V (2 * ((k + 1 : ℕ) : ℂ)) * ∏ j ∈ Finset.range k,
        ((-β - finrank ℝ V + 1 + finrank ℝ V + 2 * j) / (2 * π))) * Complex.I_mul_I
    · congr 1; ring
  rw [key]
  exact isTemperedProductSum_of_temperate_left
    (fun i => hasTemperateGrowth_const_mul_normSqPowC_inner c k (b i))
    (fun i => isFunctionDist_fourier_uStar_neg_sub_two_mul_sub_one (b i) k)

/-! ## The bivector part of `U*_α ∗ U*_β` -/

omit [Nontrivial V] in
variable (V) in
/-- The tempered distribution of a weight `w`, `|w| ≤ C|x|^σ`, `σ > −d`. -/
def weightDist {w : V → ℂ} (hw : AEStronglyMeasurable w) {σ C : ℝ}
    (hσ : -(finrank ℝ V : ℝ) < σ) (hb : ∀ x, ‖w x‖ ≤ C * ‖x‖ ^ σ) : 𝓢'(V, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(V, ℂ) ℂ (weightCLM hw hσ hb)

omit [Nontrivial V] in
theorem isFunctionDist_weightDist {w : V → ℂ} (hw : AEStronglyMeasurable w) {σ C : ℝ}
    (hσ : -(finrank ℝ V : ℝ) < σ) (hb : ∀ x, ‖w x‖ ≤ C * ‖x‖ ^ σ) :
    IsFunctionDist (weightDist V hw hσ hb) w := fun φ =>
  ⟨integrable_weight_mul_schwartz hw hσ hb φ, rfl⟩

/-- **The bivector part of `U*_α ∗ U*_β` vanishes**: `⟨U*_α⟩_u ∗ ⟨U*_β⟩_v = ⟨U*_α⟩_v ∗ ⟨U*_β⟩_u`, both
genuine, on `Re α < 0`, `Re β < 0`, `Re (α + β) < −m`. -/
theorem exists_isTemperedConvolution_uStar_uStar_comm (u v : V) {α β : ℂ} (hα : α.re < 0)
    (hβ : β.re < 0) (hαβ : (α + β).re < -(finrank ℝ V : ℝ)) :
    ∃ W, IsTemperedConvolution (uStar V u α) (uStar V v β) W ∧
      IsTemperedConvolution (uStar V v α) (uStar V u β) W := by
  set e := -(α + β + (finrank ℝ V : ℂ)) - (finrank ℝ V : ℂ) with he_def
  have he : -(finrank ℝ V : ℝ) < e.re := by
    simp only [he_def, Complex.sub_re, Complex.neg_re, Complex.add_re, Complex.natCast_re] at hαβ ⊢
    linarith
  set c := -(radialNormalizer V (-α - (finrank ℝ V : ℂ) + 1) * radialNormalizer V (-β - (finrank ℝ V : ℂ) + 1))
  set w : V → ℂ := fun x => c * ((‖x‖ : ℂ) ^ e * ((((⟪x, u⟫_ℝ / ‖x‖ : ℝ)) : ℂ) *
    (((⟪x, v⟫_ℝ / ‖x‖ : ℝ)) : ℂ)))
  have hw : AEStronglyMeasurable w := aestronglyMeasurable_const.mul
    ((aestronglyMeasurable_cpow_norm e).mul ((aestronglyMeasurable_inner_div_norm u).mul
      (aestronglyMeasurable_inner_div_norm v)))
  have hb : ∀ x, ‖w x‖ ≤ (‖c‖ * (‖u‖ * ‖v‖)) * ‖x‖ ^ e.re := fun x => by
    simp only [w, norm_mul]
    have h1 := norm_cpow_norm_le e x
    have h2 := norm_inner_div_norm_le x u
    have h3 := norm_inner_div_norm_le x v
    rw [one_mul] at h1
    calc ‖c‖ * (‖(‖x‖ : ℂ) ^ e‖ * (‖(((⟪x, u⟫_ℝ / ‖x‖ : ℝ)) : ℂ)‖ *
          ‖(((⟪x, v⟫_ℝ / ‖x‖ : ℝ)) : ℂ)‖)) ≤ ‖c‖ * (‖x‖ ^ e.re * (‖u‖ * ‖v‖)) := by gcongr
      _ = _ := by ring
  refine ⟨𝓕⁻ (weightDist V hw he hb), ?_, ?_⟩ <;>
  · unfold IsTemperedConvolution
    rw [FourierTransform.fourier_fourierInv_eq]
    refine isTemperedProduct_of_functions (isFunctionDist_fourier_uStar _ hα)
      (isFunctionDist_fourier_uStar _ hβ) (fun φ => ?_) ((isFunctionDist_weightDist hw he hb).congr_ae ?_)
    · refine (integrable_weight_mul_schwartz hw he hb φ).congr ?_
      filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with x hx
      simp only [w, c, he_def]
      rw [show -(α + β + (finrank ℝ V : ℂ)) - (finrank ℝ V : ℂ) = (-α - (finrank ℝ V : ℂ)) + (-β - (finrank ℝ V : ℂ)) by ring, ← cpow_norm_mul_cpow_norm hx]
      ring_nf; rw [Complex.I_sq]; ring
    · filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with x hx
      simp only [w, c, he_def]
      rw [show -(α + β + (finrank ℝ V : ℂ)) - (finrank ℝ V : ℂ) = (-α - (finrank ℝ V : ℂ)) + (-β - (finrank ℝ V : ℂ)) by ring, ← cpow_norm_mul_cpow_norm hx]
      ring_nf; rw [Complex.I_sq]; ring

/-- The bivector part with a polynomial factor `U*_{−m−2k−1}`. -/
theorem exists_isTemperedConvolution_uStar_neg_sub_two_mul_sub_one_comm (u v : V) (k : ℕ)
    (β : ℂ) :
    ∃ W, IsTemperedConvolution (uStar V u (-(finrank ℝ V : ℂ) - 2 * k - 1)) (uStar V v β) W ∧
      IsTemperedConvolution (uStar V v (-(finrank ℝ V : ℂ) - 2 * k - 1)) (uStar V u β) W := by
  set c := -Complex.I * radialNormalizer V (2 * ((k + 1 : ℕ) : ℂ))
  have e : ∀ u v : V, TemperedDistribution.smulLeftCLM ℂ (fun x => c * (normSqPowC k x *
      ((⟪x, u⟫_ℝ : ℝ) : ℂ))) (𝓕 (uStar V v β)) = (c * (-Complex.I)) •
        TemperedDistribution.smulLeftCLM ℂ (normSqPowC k)
          (innerCoordMul V u (uStar V v (-β - finrank ℝ V))) := fun u v => by
    rw [smulLeftCLM_const_mul _ (g := fun x => normSqPowC k x * ((⟪x, u⟫_ℝ : ℝ) : ℂ))
      ((hasTemperateGrowth_normSqPowC k).mul (hasTemperateGrowth_ofReal_inner u)),
      smulLeftCLM_normSqPowC_mul_inner, fourier_uStar, map_smul, map_smul, smul_smul]
  refine ⟨𝓕⁻ (TemperedDistribution.smulLeftCLM ℂ (fun x => c * (normSqPowC k x *
    ((⟪x, u⟫_ℝ : ℝ) : ℂ))) (𝓕 (uStar V v β))), ?_, ?_⟩
  · unfold IsTemperedConvolution
    rw [FourierTransform.fourier_fourierInv_eq]
    exact isTemperedProduct_of_temperate_left (hasTemperateGrowth_const_mul_normSqPowC_inner c k u)
      (isFunctionDist_fourier_uStar_neg_sub_two_mul_sub_one u k)
  · unfold IsTemperedConvolution
    rw [FourierTransform.fourier_fourierInv_eq, e, innerCoordMul_uStar_comm, ← e]
    exact isTemperedProduct_of_temperate_left (hasTemperateGrowth_const_mul_normSqPowC_inner c k v)
      (isFunctionDist_fourier_uStar_neg_sub_two_mul_sub_one v k)

/-! ## The set `Ω` and the convolution theorems of [BDKDE04, §4] -/

/-- `Φ_m = {Re α > −m, Re β > −m, Re (α + β) < −m}` [BDKDE04, §4]. -/
def convPhiSet (m : ℕ) : Set (ℂ × ℂ) :=
  {p | -(m : ℝ) < p.1.re ∧ -(m : ℝ) < p.2.re ∧ (p.1 + p.2).re < -(m : ℝ)}

/-- `S_m = {α = −m − 2k or β = −m − 2l}` [BDKDE04, §4]. -/
def convSSet (m : ℕ) : Set (ℂ × ℂ) :=
  {p | (∃ k : ℕ, p.1 = -(m : ℂ) - 2 * k) ∨ (∃ l : ℕ, p.2 = -(m : ℂ) - 2 * l)}

/-- `Ψ₃` [BDKDE04, §4]: `m ≥ 3`, `Re α ≤ −m`, `−2 > Re β > −m`, or the same with `α`, `β` swapped,
off `S_m`. -/
def convPsi3Set (m : ℕ) : Set (ℂ × ℂ) :=
  {p | p ∉ convSSet m ∧ 3 ≤ m ∧ ((p.1.re ≤ -(m : ℝ) ∧ p.2.re < -2 ∧ -(m : ℝ) < p.2.re) ∨
    (p.2.re ≤ -(m : ℝ) ∧ p.1.re < -2 ∧ -(m : ℝ) < p.1.re))}

/-- `Ψ₄` [BDKDE04, §4]: `m ≥ 4`, `Re α ≤ −m`, `Re β ≤ −m`, off `S_m`. -/
def convPsi4Set (m : ℕ) : Set (ℂ × ℂ) :=
  {p | p ∉ convSSet m ∧ 4 ≤ m ∧ p.1.re ≤ -(m : ℝ) ∧ p.2.re ≤ -(m : ℝ)}

/-- **`Ω = Φ_m ∪ S_m ∪ Ψ₃ ∪ Ψ₄`** [BDKDE04, §4]. -/
def convOmegaSet (m : ℕ) : Set (ℂ × ℂ) :=
  convPhiSet m ∪ convSSet m ∪ convPsi3Set m ∪ convPsi4Set m

/-- Every point of `Ω` lies in the function region or has a polynomial factor in frequency
space. -/
theorem mem_convOmegaSet_cases {m : ℕ} (hm : 0 < m) {p : ℂ × ℂ} (h : p ∈ convOmegaSet m) :
    (p.1.re < 0 ∧ p.2.re < 0 ∧ (p.1 + p.2).re < -(m : ℝ)) ∨ (∃ k : ℕ, p.1 = -(m : ℂ) - 2 * k) ∨
      (∃ l : ℕ, p.2 = -(m : ℂ) - 2 * l) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rcases h with ((h | h) | h) | h
  · obtain ⟨h1, h2, h3⟩ := h
    simp only [Complex.add_re] at h3
    exact Or.inl ⟨by linarith, by linarith, by simpa using h3⟩
  · exact Or.inr h
  · obtain ⟨-, -, h | h⟩ := h
    · refine Or.inl ⟨by linarith [h.1], by linarith [h.2.1], ?_⟩
      simp only [Complex.add_re]; linarith [h.1, h.2.1]
    · refine Or.inl ⟨by linarith [h.2.1], by linarith [h.1], ?_⟩
      simp only [Complex.add_re]; linarith [h.1, h.2.1]
  · obtain ⟨-, -, h1, h2⟩ := h
    refine Or.inl ⟨by linarith, by linarith, ?_⟩
    simp only [Complex.add_re]; linarith

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `c_m(α, −m − 2l) = π^{m/2} ∏_{j<l}(j − α/2)/Γ(m/2 + l)` off the double poles. -/
theorem convConst_neg_finrank_sub_two_mul_right (α : ℂ) (l : ℕ)
    (h : ∀ n : ℕ, α - 2 * l ≠ 2 * n) :
    convConst V α (-(finrank ℝ V : ℂ) - 2 * l) = pochConst V (-α / 2) l := by
  rw [convConst_comm, convConst_neg_finrank_sub_two_mul l α h]

/-- **[BDKDE04, Theorem 4.1]: for `(α, β) ∈ Ω`, `T*_α ∗ T*_β` is a genuine convolution and
`T*_α ∗ T*_β = c_m(α, β) T*_{α+β+m}`**, where `c_m(α, β)` is finite: `α + β + m ∉ 2ℕ`. -/
theorem isTemperedConvolution_tStar_tStar_of_mem {α β : ℂ}
    (h : (α, β) ∈ convOmegaSet (finrank ℝ V)) (hdef : ∀ n : ℕ, α + β + finrank ℝ V ≠ 2 * n) :
    IsTemperedConvolution (tStar V α) (tStar V β)
      (convConst V α β • tStar V (α + β + finrank ℝ V)) := by
  rcases mem_convOmegaSet_cases Module.finrank_pos h with ⟨h1, h2, h3⟩ | ⟨k, rfl⟩ | ⟨l, rfl⟩
  · exact isTemperedConvolution_tStar_tStar h1 h2 h3
  · rw [convConst_neg_finrank_sub_two_mul k β fun n hn => hdef n (by linear_combination hn),
      show -(finrank ℝ V : ℂ) - 2 * k + β + finrank ℝ V = β - 2 * k by ring]
    exact isTemperedConvolution_tStar_neg_sub_two_mul k β
  · rw [convConst_neg_finrank_sub_two_mul_right α l fun n hn => hdef n (by linear_combination hn),
      show α + (-(finrank ℝ V : ℂ) - 2 * l) + finrank ℝ V = α - 2 * l by ring]
    exact (isTemperedConvolution_tStar_neg_sub_two_mul l α).symm

/-- **[BDKDE04, Theorem 4.8 (i)]: for `(α + 1, β) ∈ Ω`, `U*_α ∗ T*_β = T*_β ∗ U*_α =
c_m(α − 1, β) U*_{α+β+m}`**, genuine convolutions, in the direction `v`, where `c_m(α − 1, β)` is
finite: `α + β + m ∉ 2ℕ + 1`. -/
theorem isTemperedConvolution_uStar_tStar_of_mem (v : V) {α β : ℂ}
    (h : (α + 1, β) ∈ convOmegaSet (finrank ℝ V))
    (hdef : ∀ n : ℕ, α + β + finrank ℝ V ≠ 2 * n + 1) :
    IsTemperedConvolution (uStar V v α) (tStar V β)
        (convConst V (α - 1) β • uStar V v (α + β + finrank ℝ V)) ∧
      IsTemperedConvolution (tStar V β) (uStar V v α)
        (convConst V (α - 1) β • uStar V v (α + β + finrank ℝ V)) := by
  suffices H : IsTemperedConvolution (uStar V v α) (tStar V β)
      (convConst V (α - 1) β • uStar V v (α + β + finrank ℝ V)) from ⟨H, H.symm⟩
  rcases mem_convOmegaSet_cases Module.finrank_pos h with ⟨h1, h2, h3⟩ | ⟨k, hk⟩ | ⟨l, rfl⟩
  · simp only [Complex.add_re, Complex.one_re] at h1 h3
    exact isTemperedConvolution_uStar_tStar v (by linarith) h2 (by simp only [Complex.add_re]; linarith)
  · have hα : α = -(finrank ℝ V : ℂ) - 2 * k - 1 := by simp only at hk; linear_combination hk
    subst hα
    rw [show -(finrank ℝ V : ℂ) - 2 * k - 1 - 1 = -(finrank ℝ V : ℂ) - 2 * ((k + 1 : ℕ) : ℂ) by
        push_cast; ring,
      convConst_neg_finrank_sub_two_mul (k + 1) β fun n hn => hdef n (by
        push_cast at hn; linear_combination hn),
      show -(finrank ℝ V : ℂ) - 2 * k - 1 + β + finrank ℝ V = β - 2 * k - 1 by ring]
    exact isTemperedConvolution_uStar_neg_sub_two_mul_sub_one v k β
  · rw [convConst_neg_finrank_sub_two_mul_right (α - 1) l fun n hn => hdef n (by
        linear_combination hn),
      show -(α - 1) / 2 = (1 - α) / 2 by ring,
      show α + (-(finrank ℝ V : ℂ) - 2 * l) + finrank ℝ V = α - 2 * l by ring]
    exact isTemperedConvolution_uStar_tStar_neg_sub_two_mul v α l

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `K_{UU}(−m − 2k − 1, β) = π^{m/2+1} ∏_{j<k}(j + (1 − β)/2)/Γ(m/2 + k + 1)` off the double
poles. -/
theorem convConstUU_neg_finrank_sub_two_mul_sub_one (k : ℕ) (β : ℂ)
    (h : ∀ n : ℕ, β - 2 * k - 1 ≠ 2 * n) :
    convConstUU V (-(finrank ℝ V : ℂ) - 2 * k - 1) β = pochConstUU V ((1 - β) / 2) k := by
  rw [convConstUU, pochConstUU, pochC_eq_Gamma_mul_inv _ _ fun n hn => h n (by
    linear_combination -2 * hn),
    show -((-(finrank ℝ V : ℂ) - 2 * k - 1) + β + finrank ℝ V) / 2 = (1 - β) / 2 + k by ring,
    show (1 - (-(finrank ℝ V : ℂ) - 2 * k - 1)) / 2 = finrank ℝ V / 2 + k + 1 by ring]
  ring

/-- **[BDKDE04, Theorem 4.8 (ii)]: for `(α + 1, β + 1) ∈ Ω`, `U*_α ∗ U*_β` is a genuine convolution
and `U*_α ∗ U*_β = π^{m/2+1}Γ(−(α + β + m)/2)/(Γ((1 − α)/2)Γ((1 − β)/2)) T*_{α+β+m}`**, the scalar
part `−∑ᵢ U*_{α,bᵢ} ∗ U*_{β,bᵢ}`, where the constant is finite: `α + β + m ∉ 2ℕ`. -/
theorem isTemperedConvolutionSum_uStar_uStar_of_mem {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {α β : ℂ} (h : (α + 1, β + 1) ∈ convOmegaSet (finrank ℝ V))
    (hdef : ∀ n : ℕ, α + β + finrank ℝ V ≠ 2 * n) :
    IsTemperedConvolutionSum (fun i => uStar V (b i) α) (fun i => uStar V (b i) β)
      ((-convConstUU V α β) • tStar V (α + β + finrank ℝ V)) := by
  rcases mem_convOmegaSet_cases Module.finrank_pos h with ⟨h1, h2, h3⟩ | ⟨k, hk⟩ | ⟨l, hl⟩
  · simp only [Complex.add_re, Complex.one_re] at h1 h2 h3
    exact isTemperedConvolutionSum_uStar_uStar b (by linarith) (by linarith)
      (by simp only [Complex.add_re]; linarith)
  · have hα : α = -(finrank ℝ V : ℂ) - 2 * k - 1 := by simp only at hk; linear_combination hk
    subst hα
    rw [convConstUU_neg_finrank_sub_two_mul_sub_one k β fun n hn => hdef n (by
        linear_combination hn),
      show -(finrank ℝ V : ℂ) - 2 * k - 1 + β + finrank ℝ V = β - 2 * k - 1 by ring]
    exact isTemperedConvolutionSum_uStar_neg_sub_two_mul_sub_one b k β
  · have hβ : β = -(finrank ℝ V : ℂ) - 2 * l - 1 := by simp only at hl; linear_combination hl
    subst hβ
    rw [convConstUU_comm, convConstUU_neg_finrank_sub_two_mul_sub_one l α fun n hn => hdef n (by
        linear_combination hn),
      show α + (-(finrank ℝ V : ℂ) - 2 * l - 1) + finrank ℝ V = α - 2 * l - 1 by ring]
    exact (isTemperedConvolutionSum_uStar_neg_sub_two_mul_sub_one b l α).symm

/-- **[BDKDE04, Theorem 4.8 (ii)], the bivector part**: for `(α + 1, β + 1) ∈ Ω`,
`⟨U*_α⟩_u ∗ ⟨U*_β⟩_v = ⟨U*_α⟩_v ∗ ⟨U*_β⟩_u`, both genuine convolutions. -/
theorem exists_isTemperedConvolution_uStar_uStar_comm_of_mem (u v : V) {α β : ℂ}
    (h : (α + 1, β + 1) ∈ convOmegaSet (finrank ℝ V)) :
    ∃ W, IsTemperedConvolution (uStar V u α) (uStar V v β) W ∧
      IsTemperedConvolution (uStar V v α) (uStar V u β) W := by
  rcases mem_convOmegaSet_cases Module.finrank_pos h with ⟨h1, h2, h3⟩ | ⟨k, hk⟩ | ⟨l, hl⟩
  · simp only [Complex.add_re, Complex.one_re] at h1 h2 h3
    exact exists_isTemperedConvolution_uStar_uStar_comm u v (by linarith) (by linarith)
      (by simp only [Complex.add_re]; linarith)
  · have hα : α = -(finrank ℝ V : ℂ) - 2 * k - 1 := by simp only at hk; linear_combination hk
    subst hα
    exact exists_isTemperedConvolution_uStar_neg_sub_two_mul_sub_one_comm u v k β
  · have hβ : β = -(finrank ℝ V : ℂ) - 2 * l - 1 := by simp only at hl; linear_combination hl
    subst hβ
    obtain ⟨W, h1, h2⟩ := exists_isTemperedConvolution_uStar_neg_sub_two_mul_sub_one_comm v u l α
    exact ⟨W, h1.symm, h2.symm⟩

/-! ## Products of `T*` and `U*`: [BDKDE04, §5] -/

/-- **[BDKDE04, Proposition 5.1], products of functions**: `T*_α · T*_β =
c_m(−α − m, −β − m) T*_{α+β}`, a genuine product for `Re α > −m`, `Re β > −m`,
`Re (α + β) > −m`. -/
theorem isTemperedProduct_tStar_tStar {α β : ℂ} (hα : -(finrank ℝ V : ℝ) < α.re)
    (hβ : -(finrank ℝ V : ℝ) < β.re) (hαβ : -(finrank ℝ V : ℝ) < (α + β).re) :
    IsTemperedProduct (tStar V α) (tStar V β)
      (convConst V (-α - finrank ℝ V) (-β - finrank ℝ V) • tStar V (α + β)) := by
  have hz : Complex.Gamma (-((-α - finrank ℝ V) + (-β - finrank ℝ V) + finrank ℝ V) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by
      simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.div_re,
        Complex.natCast_re] at hαβ ⊢
      norm_num; linarith)
  have hc := convConst_mul_radialNormalizer (V := V) hz
  simp only [show ∀ a : ℂ, -(-a - (finrank ℝ V : ℂ)) - finrank ℝ V = a from fun a => by ring,
    show -((-α - (finrank ℝ V : ℂ)) + (-β - finrank ℝ V) + finrank ℝ V) - finrank ℝ V = α + β by
      ring] at hc
  refine isTemperedProduct_of_functions (isFunctionDist_tStar hα) (isFunctionDist_tStar hβ)
    (fun φ => ?_) (((isFunctionDist_tStar hαβ).smul _).congr_ae ?_)
  · refine ((integrable_cpow_norm_mul_bdd hαβ (aestronglyMeasurable_const (b := (1 : ℂ)))
      (fun _ => (norm_one (α := ℂ)).le) φ).const_mul
      (radialNormalizer V α * radialNormalizer V β)).congr ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with x hx
    rw [← cpow_norm_mul_cpow_norm hx]; ring
  · filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with x hx
    rw [← cpow_norm_mul_cpow_norm hx]
    linear_combination (‖x‖ : ℂ) ^ α * (‖x‖ : ℂ) ^ β * hc

/-- **[BDKDE04, Proposition 5.1], products of functions**: `T*_α · U*_β =
c_m(−α − m, −β − m − 1) U*_{α+β}`, in the direction `v`, a genuine product for `Re α > −m`,
`Re β > −m`, `Re (α + β) > −m`. -/
theorem isTemperedProduct_tStar_uStar (v : V) {α β : ℂ} (hα : -(finrank ℝ V : ℝ) < α.re)
    (hβ : -(finrank ℝ V : ℝ) < β.re) (hαβ : -(finrank ℝ V : ℝ) < (α + β).re) :
    IsTemperedProduct (tStar V α) (uStar V v β)
      (convConst V (-α - finrank ℝ V) (-β - finrank ℝ V - 1) • uStar V v (α + β)) := by
  have hz : Complex.Gamma (-((-α - finrank ℝ V) + (-β - finrank ℝ V - 1) + finrank ℝ V) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by
      simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.div_re,
        Complex.natCast_re, Complex.one_re] at hαβ ⊢
      norm_num; linarith)
  have hc := convConst_mul_radialNormalizer (V := V) hz
  simp only [show ∀ a : ℂ, -(-a - (finrank ℝ V : ℂ)) - finrank ℝ V = a from fun a => by ring,
    show -(-β - (finrank ℝ V : ℂ) - 1) - finrank ℝ V = β + 1 by ring,
    show -((-α - (finrank ℝ V : ℂ)) + (-β - finrank ℝ V - 1) + finrank ℝ V) - finrank ℝ V =
      α + β + 1 by ring] at hc
  refine isTemperedProduct_of_functions (isFunctionDist_tStar hα) (isFunctionDist_uStar v hβ)
    (fun φ => ?_) (((isFunctionDist_uStar v hαβ).smul _).congr_ae ?_)
  · refine ((integrable_cpow_norm_mul_bdd hαβ (aestronglyMeasurable_inner_div_norm v)
      (fun x => norm_inner_div_norm_le x v) φ).const_mul
      (radialNormalizer V α * radialNormalizer V (β + 1))).congr ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with x hx
    rw [← cpow_norm_mul_cpow_norm hx]; ring
  · filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with x hx
    rw [← cpow_norm_mul_cpow_norm hx]
    linear_combination (‖x‖ : ℂ) ^ α * (‖x‖ : ℂ) ^ β * ((⟪x, v⟫_ℝ / ‖x‖ : ℝ) : ℂ) * hc

/-- **[BDKDE04, Proposition 5.1], products of functions**: the scalar part of the Clifford
product, `∑ᵢ U*_{α,bᵢ} · U*_{β,bᵢ} = π^{m/2+1}Γ((α + β + m)/2)/(Γ((α + m + 1)/2)Γ((β + m + 1)/2))
T*_{α+β}`, so `U*_α · U*_β = −π^{m/2+1}Γ((α + β + m)/2)/(Γ((α + m + 1)/2)Γ((β + m + 1)/2))
T*_{α+β}`, a genuine product for `Re α > −m`, `Re β > −m`, `Re (α + β) > −m`. -/
theorem isTemperedProductSum_uStar_uStar {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    {α β : ℂ} (hα : -(finrank ℝ V : ℝ) < α.re) (hβ : -(finrank ℝ V : ℝ) < β.re)
    (hαβ : -(finrank ℝ V : ℝ) < (α + β).re) :
    IsTemperedProductSum (fun i => uStar V (b i) α) (fun i => uStar V (b i) β)
      (convConstUU V (-α - finrank ℝ V) (-β - finrank ℝ V) • tStar V (α + β)) := by
  have hz : Complex.Gamma (-((-α - finrank ℝ V) + (-β - finrank ℝ V) + finrank ℝ V) / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by
      simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.div_re,
        Complex.natCast_re] at hαβ ⊢
      norm_num; linarith)
  have hc := convConstUU_mul_radialNormalizer (V := V) hz
  simp only [show ∀ a : ℂ, -(-a - (finrank ℝ V : ℂ)) - finrank ℝ V + 1 = a + 1 from fun a => by
      ring,
    show -((-α - (finrank ℝ V : ℂ)) + (-β - finrank ℝ V) + finrank ℝ V) - finrank ℝ V = α + β by
      ring] at hc
  refine isTemperedProductSum_of_functions (fun i => isFunctionDist_uStar (b i) hα)
    (fun i => isFunctionDist_uStar (b i) hβ) (fun i φ => ?_)
    (((isFunctionDist_tStar hαβ).smul _).congr_ae ?_)
  · have hb : ∀ x : V, ‖(((⟪x, b i⟫_ℝ / ‖x‖ : ℝ)) : ℂ) * (((⟪x, b i⟫_ℝ / ‖x‖ : ℝ)) : ℂ)‖ ≤
        ‖b i‖ * ‖b i‖ := fun x => by
      rw [norm_mul]
      exact mul_le_mul (norm_inner_div_norm_le x _) (norm_inner_div_norm_le x _) (norm_nonneg _)
        (norm_nonneg _)
    refine ((integrable_cpow_norm_mul_bdd hαβ ((aestronglyMeasurable_inner_div_norm (b i)).mul
      (aestronglyMeasurable_inner_div_norm (b i))) hb φ).const_mul
      (radialNormalizer V (α + 1) * radialNormalizer V (β + 1))).congr ?_
    filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with x hx
    rw [← cpow_norm_mul_cpow_norm hx]
    simp only [Pi.mul_apply]; ring
  · filter_upwards [MeasureTheory.Measure.ae_ne volume 0] with x hx
    have hs := sum_inner_div_norm_sq b hx
    have hsum : ∑ i, radialNormalizer V (α + 1) * ((‖x‖ : ℂ) ^ α *
        ((⟪x, b i⟫_ℝ / ‖x‖ : ℝ) : ℂ)) * (radialNormalizer V (β + 1) *
          ((‖x‖ : ℂ) ^ β * ((⟪x, b i⟫_ℝ / ‖x‖ : ℝ) : ℂ))) =
        radialNormalizer V (α + 1) * radialNormalizer V (β + 1) * (‖x‖ : ℂ) ^ (α + β) *
          ∑ i, (((⟪x, b i⟫_ℝ / ‖x‖ : ℝ)) : ℂ) * (((⟪x, b i⟫_ℝ / ‖x‖ : ℝ)) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← cpow_norm_mul_cpow_norm hx]; ring
    rw [hsum, hs]
    linear_combination (‖x‖ : ℂ) ^ (α + β) * hc

/-- `𝓕T*_{−a−d} = T*_a`. -/
theorem fourier_tStar_neg_sub (a : ℂ) : 𝓕 (tStar V (-a - finrank ℝ V)) = tStar V a := by
  rw [fourier_tStar]; congr 1; ring

/-- `𝓕U*_{−a−d} = −i U*_a`. -/
theorem fourier_uStar_neg_sub (v : V) (a : ℂ) :
    𝓕 (uStar V v (-a - finrank ℝ V)) = (-Complex.I) • uStar V v a := by
  rw [fourier_uStar]; congr 2; ring

/-- **[BDKDE04, Proposition 5.1], `T*_α · T*_β`**: for `(−α − m, −β − m) ∈ Ω`, `T*_α · T*_β` is a
genuine product, `T*_α · T*_β = c_m(−α − m, −β − m) T*_{α+β}`, where the constant is finite:
`−α − β − m ∉ 2ℕ`. -/
theorem isTemperedProduct_tStar_tStar_of_mem {α β : ℂ}
    (h : (-α - finrank ℝ V, -β - finrank ℝ V) ∈ convOmegaSet (finrank ℝ V))
    (hdef : ∀ n : ℕ, -α - β - finrank ℝ V ≠ 2 * n) :
    IsTemperedProduct (tStar V α) (tStar V β)
      (convConst V (-α - finrank ℝ V) (-β - finrank ℝ V) • tStar V (α + β)) := by
  have H := isTemperedConvolution_tStar_tStar_of_mem h fun n hn => hdef n (by
    linear_combination hn)
  unfold IsTemperedConvolution at H
  rwa [fourier_tStar_neg_sub, fourier_tStar_neg_sub, FourierTransform.fourier_smul,
    show -α - (finrank ℝ V : ℂ) + (-β - finrank ℝ V) + finrank ℝ V = -(α + β) - finrank ℝ V by
      ring, fourier_tStar_neg_sub] at H

/-- **[BDKDE04, Proposition 5.1], `T*_α · U*_β`**, under the hypothesis its proof gives:
`(−β − m + 1, −α − m) ∈ Ω` (the convolution `U*_{−β−m} ∗ T*_{−α−m}` genuine, Theorem 4.8 (i)),
`T*_α · U*_β = c_m(−α − m, −β − m − 1) U*_{α+β}`, in the direction `v`, the constant finite:
`−α − β − m ∉ 2ℕ + 1`. -/
theorem isTemperedProduct_tStar_uStar_of_mem (v : V) {α β : ℂ}
    (h : (-β - finrank ℝ V + 1, -α - finrank ℝ V) ∈ convOmegaSet (finrank ℝ V))
    (hdef : ∀ n : ℕ, -α - β - finrank ℝ V ≠ 2 * n + 1) :
    IsTemperedProduct (tStar V α) (uStar V v β)
      (convConst V (-α - finrank ℝ V) (-β - finrank ℝ V - 1) • uStar V v (α + β)) := by
  have H := (isTemperedConvolution_uStar_tStar_of_mem v h fun n hn => hdef n (by
    linear_combination hn)).1
  unfold IsTemperedConvolution at H
  rw [fourier_uStar_neg_sub, fourier_tStar_neg_sub, FourierTransform.fourier_smul,
    show -β - (finrank ℝ V : ℂ) + (-α - finrank ℝ V) + finrank ℝ V = -(α + β) - finrank ℝ V by
      ring, fourier_uStar_neg_sub] at H
  have H2 := (H.smul_left Complex.I).symm
  rw [smul_smul, show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg],
    one_smul] at H2
  convert H2 using 1
  rw [smul_smul, smul_smul]
  congr 1
  rw [convConst_comm]
  linear_combination (convConst V (-β - (finrank ℝ V : ℂ) - 1) (-α - finrank ℝ V)) *
    Complex.I_mul_I

/-- **[BDKDE04, Proposition 5.1], `U*_α · U*_β`**, under the hypothesis its proof gives,
`(−α − m + 1, −β − m + 1) ∈ Ω`: the scalar part `∑ᵢ U*_{α,bᵢ} · U*_{β,bᵢ} =
π^{m/2+1}Γ((α + β + m)/2)/(Γ((α + m + 1)/2)Γ((β + m + 1)/2)) T*_{α+β}` of
`U*_α · U*_β = −2π/(α + β + m) c_m(−α − m − 1, −β − m − 1) T*_{α+β}`, a genuine product, the
constant finite: `−α − β − m ∉ 2ℕ`. -/
theorem isTemperedProductSum_uStar_uStar_of_mem {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ V) {α β : ℂ}
    (h : (-α - finrank ℝ V + 1, -β - finrank ℝ V + 1) ∈ convOmegaSet (finrank ℝ V))
    (hdef : ∀ n : ℕ, -α - β - finrank ℝ V ≠ 2 * n) :
    IsTemperedProductSum (fun i => uStar V (b i) α) (fun i => uStar V (b i) β)
      (convConstUU V (-α - finrank ℝ V) (-β - finrank ℝ V) • tStar V (α + β)) := by
  have H := isTemperedConvolutionSum_uStar_uStar_of_mem b h fun n hn => hdef n (by
    linear_combination hn)
  unfold IsTemperedConvolutionSum at H
  simp only [fourier_uStar_neg_sub] at H
  rw [FourierTransform.fourier_smul,
    show -α - (finrank ℝ V : ℂ) + (-β - finrank ℝ V) + finrank ℝ V = -(α + β) - finrank ℝ V by
      ring, fourier_tStar_neg_sub] at H
  have H2 := (H.smul_left Complex.I).smul_right Complex.I
  simp only [smul_smul, show Complex.I * -Complex.I = 1 by
    rw [mul_neg, Complex.I_mul_I, neg_neg], one_smul] at H2
  convert H2 using 2
  linear_combination (convConstUU V (-α - (finrank ℝ V : ℂ)) (-β - finrank ℝ V)) *
    Complex.I_mul_I

/-! ## The convolutions defined off `Ω`: [BDKDE04, Definitions 4.6, 4.9, Corollary 4.10] -/

variable (V) in
/-- **[BDKDE04, Definition 4.6]**: `T*_α ∗ T*_β := c_m(α, β) T*_{α+β+m}`. -/
def ttConv (α β : ℂ) : 𝓢'(V, ℂ) := convConst V α β • tStar V (α + β + finrank ℝ V)

variable (V) in
/-- **[BDKDE04, Definition 4.9 (i)]**: `U*_α ∗ T*_β = T*_β ∗ U*_α := c_m(α − 1, β) U*_{α+β+m}`, in
the direction `v`. -/
def utConv (v : V) (α β : ℂ) : 𝓢'(V, ℂ) :=
  convConst V (α - 1) β • uStar V v (α + β + finrank ℝ V)

variable (V) in
/-- **[BDKDE04, Definition 4.9 (ii)]**: `U*_α ∗ U*_β := π^{m/2+1}Γ(−(α + β + m)/2)/
(Γ((1 − α)/2)Γ((1 − β)/2)) T*_{α+β+m}`, the Clifford convolution (scalar). -/
def uuConv (α β : ℂ) : 𝓢'(V, ℂ) := convConstUU V α β • tStar V (α + β + finrank ℝ V)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- **[BDKDE04, Definition 4.9 (ii)]**: `−2π/(α + β + m) c_m(α − 1, β − 1) =
π^{m/2+1}Γ(−(α + β + m)/2)/(Γ((1 − α)/2)Γ((1 − β)/2))` for `α + β + m ≠ 0`. -/
theorem convConstUU_eq (α β : ℂ) (h : α + β + finrank ℝ V ≠ 0) :
    convConstUU V α β = -2 * π / (α + β + finrank ℝ V) * convConst V (α - 1) (β - 1) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  set z := -(α + β + finrank ℝ V) / 2 with hz
  have hz0 : z ≠ 0 := by intro h0; apply h; linear_combination -2 * h0
  rw [convConstUU, convConst, show -(α - 1 + (β - 1) + finrank ℝ V) / 2 = z + 1 by
      rw [hz]; ring, Complex.Gamma_add_one z hz0, show -(α - 1) / 2 = (1 - α) / 2 by ring,
    show -(β - 1) / 2 = (1 - β) / 2 by ring, Complex.cpow_add _ _ hπ, Complex.cpow_one,
    show α + β + finrank ℝ V = -2 * z by rw [hz]; ring]
  field_simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
/-- `(α + β + m) c_m(α, β) = α c_m(α − 2, β)` for `α + β + m ≠ 0`. -/
theorem add_mul_convConst (α β : ℂ) (h : α + β + finrank ℝ V ≠ 0) :
    (α + β + finrank ℝ V) * convConst V α β = α * convConst V (α - 2) β := by
  set z := -(α + β + finrank ℝ V) / 2 with hz
  have hz0 : z ≠ 0 := by intro h0; apply h; linear_combination -2 * h0
  have hw := inv_Gamma_add_one_mul (-α / 2)
  rw [convConst, convConst, show -(α - 2 + β + finrank ℝ V) / 2 = z + 1 by rw [hz]; ring,
    Complex.Gamma_add_one z hz0, show -(α - 2) / 2 = -α / 2 + 1 by ring]
  linear_combination 2 * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * Complex.Gamma z *
      (Complex.Gamma (-α / 2))⁻¹ * (Complex.Gamma (-β / 2))⁻¹ * hz +
    2 * z * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * Complex.Gamma z * (Complex.Gamma (-β / 2))⁻¹ * hw

omit [Nontrivial V] in
/-- **[BDKDE04, Corollary 4.10 (i)]: commutativity**, `T*_α ∗ T*_β = T*_β ∗ T*_α`. -/
theorem ttConv_comm (α β : ℂ) : ttConv V α β = ttConv V β α := by
  rw [ttConv, ttConv, convConst_comm, add_comm α β]

omit [Nontrivial V] in
/-- **[BDKDE04, Corollary 4.10 (i)]: commutativity**, `U*_α ∗ U*_β = U*_β ∗ U*_α`. -/
theorem uuConv_comm (α β : ℂ) : uuConv V α β = uuConv V β α := by
  rw [uuConv, uuConv, convConstUU_comm, add_comm α β]

/-- **[BDKDE04, Corollary 4.10 (ii)] for `T*_α ∗ T*_β`**: `∂(T*_α ∗ T*_β) = (∂T*_α) ∗ T*_β =
T*_α ∗ (∂T*_β)`, in the direction `v`, with `∂T*_α = αU*_{α−1}`, for `α + β + m ≠ 0`. -/
theorem lineDerivOp_ttConv (v : V) {α β : ℂ} (h : α + β + finrank ℝ V ≠ 0) :
    ∂_{v} (ttConv V α β) = α • utConv V v (α - 1) β ∧
      ∂_{v} (ttConv V α β) = β • utConv V v (β - 1) α := by
  have key : ∀ a b : ℂ, a + b + finrank ℝ V ≠ 0 →
      ∂_{v} (ttConv V a b) = a • utConv V v (a - 1) b := fun a b hab => by
    rw [ttConv, utConv, LineDeriv.lineDerivOp_smul, lineDerivOp_tStar, smul_smul, smul_smul,
      show a - 1 - 1 = a - 2 by ring, mul_comm (convConst V a b), add_mul_convConst a b hab,
      show a - 1 + b + finrank ℝ V = a + b + finrank ℝ V - 1 by ring]
  refine ⟨key α β h, ?_⟩
  rw [ttConv_comm, key β α (by rwa [add_comm β α])]

/-- **[BDKDE04, Corollary 4.10 (ii)] for `U*_α ∗ T*_β`, the scalar part**: `∂(U*_α ∗ T*_β) =
(∂U*_α) ∗ T*_β = U*_α ∗ (∂T*_β)`: `∑ᵢ ∂_{bᵢ}(U*_α ∗ T*_β)_{bᵢ} = 2π T*_{α−1} ∗ T*_β =
−β U*_α ∗ U*_{β−1}`. -/
theorem sum_lineDerivOp_utConv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (α β : ℂ) :
    ∑ i, ∂_{b i} (utConv V (b i) α β) = (2 * π : ℂ) • ttConv V (α - 1) β ∧
      ∑ i, ∂_{b i} (utConv V (b i) α β) = (-β) • uuConv V α (β - 1) := by
  have hs : ∑ i, ∂_{b i} (utConv V (b i) α β) =
      (convConst V (α - 1) β * (2 * π)) • tStar V (α + β + finrank ℝ V - 1) := by
    simp_rw [utConv, LineDeriv.lineDerivOp_smul]
    rw [← Finset.smul_sum, sum_lineDerivOp_uStar, smul_smul]
  refine ⟨?_, ?_⟩
  · rw [hs, ttConv, smul_smul, mul_comm, show α - 1 + β + finrank ℝ V = α + β + finrank ℝ V - 1 by
      ring]
  · rw [hs, uuConv, smul_smul, show α + (β - 1) + finrank ℝ V = α + β + finrank ℝ V - 1 by ring]
    congr 1
    have hw := inv_Gamma_add_one_mul (-β / 2)
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    rw [convConst, convConstUU, show -(α + (β - 1) + finrank ℝ V) / 2 =
      -(α - 1 + β + finrank ℝ V) / 2 by ring, show (1 - (β - 1)) / 2 = -β / 2 + 1 by ring,
      show -(α - 1) / 2 = (1 - α) / 2 by ring, Complex.cpow_add _ _ hπ, Complex.cpow_one]
    linear_combination (-2) * (π : ℂ) ^ ((finrank ℝ V : ℂ) / 2) * π *
      Complex.Gamma (-(α - 1 + β + finrank ℝ V) / 2) * (Complex.Gamma ((1 - α) / 2))⁻¹ * hw

/-- **[BDKDE04, Corollary 4.10 (ii)] for `U*_α ∗ T*_β`, the bivector part**:
`∂_u(U*_α ∗ T*_β)_v = ∂_v(U*_α ∗ T*_β)_u`. -/
theorem lineDerivOp_utConv_comm (u v : V) (α β : ℂ) :
    ∂_{u} (utConv V v α β) = ∂_{v} (utConv V u α β) := by
  rw [utConv, utConv, LineDeriv.lineDerivOp_smul, LineDeriv.lineDerivOp_smul,
    lineDerivOp_uStar_comm]

/-- **[BDKDE04, Corollary 4.10 (ii)] for `U*_α ∗ U*_β`**: `∂(U*_α ∗ U*_β) = (∂U*_α) ∗ U*_β =
U*_α ∗ (∂U*_β)`, `∂U* = −2πT*`: `∂_v(U*_α ∗ U*_β) = −2π (U*_β ∗ T*_{α−1})_v = −2π (U*_α ∗ T*_{β−1})_v`,
for `α + β + m ≠ 0`. -/
theorem lineDerivOp_uuConv (v : V) {α β : ℂ} (h : α + β + finrank ℝ V ≠ 0) :
    ∂_{v} (uuConv V α β) = (-2 * π : ℂ) • utConv V v β (α - 1) ∧
      ∂_{v} (uuConv V α β) = (-2 * π : ℂ) • utConv V v α (β - 1) := by
  have hd : ∂_{v} (uuConv V α β) = (-2 * π * convConst V (α - 1) (β - 1)) •
      uStar V v (α + β + finrank ℝ V - 1) := by
    rw [uuConv, LineDeriv.lineDerivOp_smul, lineDerivOp_tStar, smul_smul, convConstUU_eq α β h]
    congr 1
    field_simp
  refine ⟨?_, ?_⟩
  · rw [hd, utConv, smul_smul, convConst_comm (α - 1),
      show β + (α - 1) + finrank ℝ V = α + β + finrank ℝ V - 1 by ring]
  · rw [hd, utConv, smul_smul, show α + (β - 1) + finrank ℝ V = α + β + finrank ℝ V - 1 by ring]

/-- **[BDKDE04, Theorem 4.1] and Definition 4.6 agree on `Ω`**: the genuine convolution is the
defined one. -/
theorem isTemperedConvolution_tStar_tStar_ttConv {α β : ℂ}
    (h : (α, β) ∈ convOmegaSet (finrank ℝ V)) (hdef : ∀ n : ℕ, α + β + finrank ℝ V ≠ 2 * n) :
    IsTemperedConvolution (tStar V α) (tStar V β) (ttConv V α β) :=
  isTemperedConvolution_tStar_tStar_of_mem h hdef

/-- **[BDKDE04, §5]**: `F[T*_{−α−m} ∗ T*_{−β−m}] = c_m(−α − m, −β − m) T*_{α+β}` for the defined
convolution, every `α`, `β`. -/
theorem fourier_ttConv (α β : ℂ) :
    𝓕 (ttConv V (-α - finrank ℝ V) (-β - finrank ℝ V)) =
      convConst V (-α - finrank ℝ V) (-β - finrank ℝ V) • tStar V (α + β) := by
  rw [ttConv, FourierTransform.fourier_smul,
    show -α - (finrank ℝ V : ℂ) + (-β - finrank ℝ V) + finrank ℝ V = -(α + β) - finrank ℝ V by
      ring, fourier_tStar_neg_sub]

end ClassicalAnalysis
