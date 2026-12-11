/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.RadialFamiliesCartesian

/-!
# Products of the delta distribution and its derivatives by powers of `x` and of `xⱼ`

[Bra24c, §§2, 4–7]. In the setting of `Distribution/ComplexCliffordDistribution.lean` (distributions with
values in `ℂ ⊗ ℝ_{0,m}`, `δ` is `deltaD m`, `∂ᵏδ` is `diracDeltaPow m k`):

* §2 — `vecDotDiracD`, `vecWedgeDiracD`, `diracDotVecD`, `diracWedgeVecD`: the scalar and bivector
  parts `x·∂ = −E`, `x∧∂ = −Γ`, `∂·x = −m − E`, `∂∧x = Γ`; `vecMulD_diracD_sub_diracD_vecMulD` —
  `[x, ∂] = m − 2Γ`;
* §4 — `compD`, `⟨T(Ax), φ⟩ = |det A|⁻¹⟨T, φ(A⁻¹x)⟩`, and `compD_deltaD`: `δ(Ax) = |det A|⁻¹δ(x)`
  (rotation invariance, evenness, homogeneity of degree `−m`); `coordDerivD_iterate_deltaD_apply` —
  `⟨∂ⱼˢδ, φ⟩ = (−1)ˢ∂ⱼˢφ(0)`;
* §5 — `deltaMulCoeff`, `vecMulD_diracDeltaPow_eq` (`x∂ⁿδ = cₙ∂ⁿ⁻¹δ`, `c_{2l+1} = m + 2l`,
  `c_{2l} = 2l`) and `vecMulD_iterate_diracDeltaPow` (`xᵏ∂ⁿδ = cₙcₙ₋₁⋯cₙ₋ₖ₊₁∂ⁿ⁻ᵏδ`), with the four
  closed forms of `x^{2k}∂^{2l}δ`, `x^{2k+1}∂^{2l}δ`, `x^{2k}∂^{2l+1}δ`, `x^{2k+1}∂^{2l+1}δ`
  and `cmlCoeff_eq_prod_mul_prod`, `C(m, l) = (m + 2l)⋯m (2l)⋯2`;
* §6 — `coordMulPowD α`, `coordDerivPowD β` (`x^α`, `∂^β`) and `coordMulPowD_coordDerivPowD_deltaD`:
  **`x^α∂^βδ = (−1)^{|α|} ∏ⱼ βⱼ(βⱼ − 1)⋯(βⱼ − αⱼ + 1) ∂^{β−α}δ`**, which vanishes when some
  `αⱼ > βⱼ`; `coordMulD_diracDeltaPow_two_mul`, `coordMulD_diracDeltaPow_two_mul_add_one` —
  `xⱼ∂^{2l}δ = 2l ∂ⱼ∂^{2l−2}δ`, `xⱼ∂^{2l+1}δ = −eⱼ∂^{2l}δ + 2l ∂ⱼ∂^{2l−1}δ`;
* §7 — `divXPow k T`, the class `x⁻ᵏT` of the solutions of `xᵏS = T`, and
  `mem_divXPow_diracDeltaPow`: `x⁻ᵏ∂ⁿδ ∋ ∂ⁿ⁺ᵏδ/(cₙ₊ₖ⋯cₙ₊₁)`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-! ## §2: the scalar and bivector parts of `x∂` and `∂x` -/

/-- **`x·∂ = −∑ⱼ xⱼ∂ⱼ`**, the scalar part of `x∂`. -/
def vecDotDiracD : CliffordDist m →ₗ[ℂ] CliffordDist m := -∑ j, coordMulD j ∘ₗ coordDerivD j

/-- **`x∧∂ = ∑_{j<k} eⱼeₖ(xⱼ∂ₖ − xₖ∂ⱼ)`**, the bivector part of `x∂`. -/
def vecWedgeDiracD : CliffordDist m →ₗ[ℂ] CliffordDist m :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
    lmulD (cliffordE p.1 * cliffordE p.2) ∘ₗ angMomD p.1 p.2

/-- **`∂·x = −∑ⱼ ∂ⱼxⱼ`**, the scalar part of `∂x`. -/
def diracDotVecD : CliffordDist m →ₗ[ℂ] CliffordDist m := -∑ j, coordDerivD j ∘ₗ coordMulD j

/-- **`∂∧x = ∑_{j<k} eⱼeₖ(∂ⱼxₖ − ∂ₖxⱼ)`**, the bivector part of `∂x`. -/
def diracWedgeVecD : CliffordDist m →ₗ[ℂ] CliffordDist m :=
  ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
    lmulD (cliffordE p.1 * cliffordE p.2) ∘ₗ
      (coordDerivD p.1 ∘ₗ coordMulD p.2 - coordDerivD p.2 ∘ₗ coordMulD p.1)

/-- **`x·∂ = −E`**. -/
theorem vecDotDiracD_eq (T : CliffordDist m) : vecDotDiracD T = -eulerD T := by
  simp [vecDotDiracD, eulerD_apply]

/-- **`x∧∂ = −Γ`**. -/
theorem vecWedgeDiracD_eq (T : CliffordDist m) : vecWedgeDiracD T = -gammaD T := by
  simp [vecWedgeDiracD, gammaD_apply]

/-- **`x∂ = x·∂ + x∧∂`**. -/
theorem vecMulD_diracD_eq_add (T : CliffordDist m) :
    vecMulD (diracD T) = vecDotDiracD T + vecWedgeDiracD T := by
  rw [vecMulD_diracD, vecDotDiracD_eq, vecWedgeDiracD_eq]; abel

/-- **`∂·x = −m − E`**. -/
theorem diracDotVecD_eq (T : CliffordDist m) : diracDotVecD T = -(m : ℂ) • T - eulerD T := by
  simp only [diracDotVecD, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    coordDerivD_coordMulD, ↓reduceIte, Finset.sum_add_distrib, eulerD_apply, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ]; module

/-- **`∂∧x = Γ`**. -/
theorem diracWedgeVecD_eq (T : CliffordDist m) : diracWedgeVecD T = gammaD T := by
  rw [diracWedgeVecD, gammaD_apply, LinearMap.sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hne : p.1 ≠ p.2 := (Finset.mem_filter.1 hp).2.ne
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, coordDerivD_coordMulD, hne.symm, hne,
    ↓reduceIte, add_zero, angMomD, ← map_neg]
  congr 1; abel

/-- **`∂x = ∂·x + ∂∧x`**. -/
theorem diracD_vecMulD_eq_add (T : CliffordDist m) :
    diracD (vecMulD T) = diracDotVecD T + diracWedgeVecD T := by
  rw [diracD_vecMulD, diracDotVecD_eq, diracWedgeVecD_eq]; module

/-- **`[x, ∂] = x∂ − ∂x = m − 2Γ`**. -/
theorem vecMulD_diracD_sub_diracD_vecMulD (T : CliffordDist m) :
    vecMulD (diracD T) - diracD (vecMulD T) = (m : ℂ) • T - (2 : ℂ) • gammaD T := by
  rw [vecMulD_diracD, diracD_vecMulD]; module

/-! ## §4: the symmetries of `δ` -/

/-- The test function `φ ∘ A`, `A` a linear automorphism of `ℝ^m`. -/
def testCompCLE (A : EuclideanPoint m ≃L[ℝ] EuclideanPoint m) :
    𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] 𝓓(euclideanOpens m, ℝ) where
  toFun φ := ⟨fun y => φ (A y), φ.contDiff.comp A.contDiff,
    φ.hasCompactSupport.comp_homeomorph A.toHomeomorph, by simp⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem testCompCLE_apply (A : EuclideanPoint m ≃L[ℝ] EuclideanPoint m)
    (φ : 𝓓(euclideanOpens m, ℝ)) (y : EuclideanPoint m) : testCompCLE A φ y = φ (A y) := rfl

/-- **The distribution `T(Ax)`**: `⟨T(Ax), φ⟩ = |det A|⁻¹⟨T, φ(A⁻¹x)⟩`, the change of variables
of a function. -/
def compD (A : EuclideanPoint m ≃L[ℝ] EuclideanPoint m) (T : CliffordDist m) : CliffordDist m :=
  (((|LinearMap.det (A : EuclideanPoint m →ₗ[ℝ] EuclideanPoint m)|⁻¹ : ℝ) : ℂ)) •
    (T ∘ₗ testCompCLE A.symm)

theorem compD_apply (A : EuclideanPoint m ≃L[ℝ] EuclideanPoint m) (T : CliffordDist m)
    (φ : 𝓓(euclideanOpens m, ℝ)) :
    compD A T φ = (((|LinearMap.det (A : EuclideanPoint m →ₗ[ℝ] EuclideanPoint m)|⁻¹ : ℝ) : ℂ)) •
      T (testCompCLE A.symm φ) := rfl

/-- **`δ(Ax) = |det A|⁻¹δ(x)`**. -/
theorem compD_deltaD (A : EuclideanPoint m ≃L[ℝ] EuclideanPoint m) :
    compD A (deltaD m) =
      (((|LinearMap.det (A : EuclideanPoint m →ₗ[ℝ] EuclideanPoint m)|⁻¹ : ℝ) : ℂ)) • deltaD m := by
  ext φ; simp [compD_apply]

/-- **`δ` is rotation invariant**: `δ(Ax) = δ(x)` for `det A = 1`. -/
theorem compD_deltaD_of_det_eq_one {A : EuclideanPoint m ≃L[ℝ] EuclideanPoint m}
    (hA : LinearMap.det (A : EuclideanPoint m →ₗ[ℝ] EuclideanPoint m) = 1) :
    compD A (deltaD m) = deltaD m := by
  rw [compD_deltaD, hA]; simp

/-- **`δ` is even**: `δ(−x) = δ(x)`. -/
theorem compD_neg_deltaD : compD (ContinuousLinearEquiv.neg ℝ) (deltaD m) = deltaD m := by
  rw [compD_deltaD]
  have : ((ContinuousLinearEquiv.neg ℝ : EuclideanPoint m ≃L[ℝ] EuclideanPoint m) :
      EuclideanPoint m →ₗ[ℝ] EuclideanPoint m) = -LinearMap.id := rfl
  rw [this, show (-LinearMap.id : EuclideanPoint m →ₗ[ℝ] EuclideanPoint m) =
    (-1 : ℝ) • LinearMap.id from (neg_one_smul ℝ _).symm, LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow]
  simp

/-- **`δ` is homogeneous of degree `−m`**: `δ(ax) = |a|^{−m}δ(x)`. -/
theorem compD_smul_deltaD {a : ℝ} (ha : a ≠ 0) :
    compD (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha)) (deltaD m) =
      (((|a| ^ m)⁻¹ : ℝ) : ℂ) • deltaD m := by
  rw [compD_deltaD]
  have : ((ContinuousLinearEquiv.smulLeft (Units.mk0 a ha) : EuclideanPoint m ≃L[ℝ]
      EuclideanPoint m) : EuclideanPoint m →ₗ[ℝ] EuclideanPoint m) = a • LinearMap.id := rfl
  rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one,
    show Module.finrank ℝ (EuclideanPoint m) = m by simp, abs_pow]

/-- **`δ` is of order zero**: `⟨δ, φ⟩` depends on `φ(0)` only. -/
theorem deltaD_apply_eq_of_apply_zero {φ ψ : 𝓓(euclideanOpens m, ℝ)} (h : φ 0 = ψ 0) :
    deltaD m φ = deltaD m ψ := by
  simp [h]

/-- **`⟨∂ⱼˢδ, φ⟩ = (−1)ˢ∂ⱼˢφ(0)`**. -/
theorem coordDerivD_iterate_deltaD_apply (j : Fin m) (s : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    (coordDerivD j)^[s] (deltaD m) φ =
      ((((-1) ^ s * (coordDeriv j)^[s] ⇑φ 0 : ℝ)) : ℂ) • (1 : ComplexClifford m) := by
  induction s generalizing φ with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', coordDerivD_apply, ih, coe_testCoordDeriv,
      ← Function.iterate_succ_apply, ← neg_smul]
    congr 2; push_cast; ring

/-! ## §5: products by powers of `x` -/

variable (m) in
/-- **The constant of `x∂ⁿδ = cₙ∂ⁿ⁻¹δ`**: `c_{2l} = 2l`, `c_{2l+1} = m + 2l`. -/
def deltaMulCoeff (n : ℕ) : ℂ := if Even n then (n : ℂ) else (m : ℂ) + n - 1

theorem deltaMulCoeff_two_mul (l : ℕ) : deltaMulCoeff m (2 * l) = 2 * l := by
  simp [deltaMulCoeff]

theorem deltaMulCoeff_two_mul_add_one (l : ℕ) :
    deltaMulCoeff m (2 * l + 1) = (m : ℂ) + 2 * l := by
  simp only [deltaMulCoeff, Nat.not_even_iff_odd.2 (odd_two_mul_add_one l), ↓reduceIte]
  push_cast; ring

theorem deltaMulCoeff_ne_zero (hm : 0 < m) {n : ℕ} (hn : n ≠ 0) : deltaMulCoeff m n ≠ 0 := by
  rcases Nat.even_or_odd n with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · rw [← two_mul, deltaMulCoeff_two_mul]
    exact mul_ne_zero two_ne_zero (by exact_mod_cast (by omega : l ≠ 0))
  · rw [deltaMulCoeff_two_mul_add_one]
    exact_mod_cast (by omega : m + 2 * l ≠ 0)

/-- **`x∂ⁿδ = cₙ∂ⁿ⁻¹δ`**, `c₀ = 0` (`xδ = 0`). -/
theorem vecMulD_diracDeltaPow_eq (n : ℕ) :
    vecMulD (diracDeltaPow m n) = deltaMulCoeff m n • diracDeltaPow m (n - 1) := by
  rcases n with _ | n
  · simp [diracDeltaPow_zero, vecMulD_deltaD, deltaMulCoeff]
  · rw [vecMulD_diracDeltaPow_succ, Nat.add_sub_cancel, deltaMulCoeff]
    rcases Nat.even_or_odd n with h | h
    · simp only [h, ↓reduceIte, Nat.not_even_iff_odd.2 h.add_one]; push_cast; ring_nf
    · simp only [Nat.not_even_iff_odd.2 h, ↓reduceIte, h.add_one]; push_cast; rfl

/-- **`xᵏ∂ⁿδ = cₙcₙ₋₁⋯cₙ₋ₖ₊₁ ∂ⁿ⁻ᵏδ`**, `0` for `k > n`. -/
theorem vecMulD_iterate_diracDeltaPow (k n : ℕ) :
    vecMulD^[k] (diracDeltaPow m n) =
      (∏ i ∈ Finset.range k, deltaMulCoeff m (n - i)) • diracDeltaPow m (n - k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, vecMulD_diracDeltaPow_eq, smul_smul,
      Finset.prod_range_succ, Nat.sub_sub]

/-- The product of the constants over `2k` consecutive steps from `2l`. -/
theorem prod_deltaMulCoeff_two_mul_even {k l : ℕ} (hk : k ≤ l) :
    ∏ i ∈ Finset.range (2 * k), deltaMulCoeff m (2 * l - i) =
      (∏ i ∈ Finset.range k, (2 * (l : ℂ) - 2 * i)) *
        ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l - 2 - 2 * i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih (by omega), Finset.prod_range_succ, Finset.prod_range_succ,
      show 2 * l - 2 * k = 2 * (l - k) by omega,
      show 2 * l - (2 * k + 1) = 2 * (l - k - 1) + 1 by omega, deltaMulCoeff_two_mul,
      deltaMulCoeff_two_mul_add_one, Nat.cast_sub (by omega : k ≤ l),
      Nat.cast_sub (by omega : 1 ≤ l - k), Nat.cast_sub (by omega : k ≤ l)]
    push_cast; ring

/-- The product of the constants over `2k` consecutive steps from `2l + 1`. -/
theorem prod_deltaMulCoeff_two_mul_odd {k l : ℕ} (hk : k ≤ l) :
    ∏ i ∈ Finset.range (2 * k), deltaMulCoeff m (2 * l + 1 - i) =
      (∏ i ∈ Finset.range k, (2 * (l : ℂ) - 2 * i)) *
        ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l - 2 * i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.prod_range_succ, Finset.prod_range_succ,
      ih (by omega), Finset.prod_range_succ, Finset.prod_range_succ,
      show 2 * l + 1 - 2 * k = 2 * (l - k) + 1 by omega,
      show 2 * l + 1 - (2 * k + 1) = 2 * (l - k) by omega, deltaMulCoeff_two_mul,
      deltaMulCoeff_two_mul_add_one, Nat.cast_sub (by omega : k ≤ l)]
    ring

/-- **`x^{2k}∂^{2l}δ = (2l)(2l − 2)⋯(2l − 2k + 2)(m + 2l − 2)(m + 2l − 4)⋯(m + 2l − 2k)∂^{2l−2k}δ`**,
`k ≤ l`. -/
theorem vecMulD_iterate_even_diracDeltaPow_even {k l : ℕ} (hk : k ≤ l) :
    vecMulD^[2 * k] (diracDeltaPow m (2 * l)) =
      ((∏ i ∈ Finset.range k, (2 * (l : ℂ) - 2 * i)) *
        ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l - 2 - 2 * i)) •
        diracDeltaPow m (2 * l - 2 * k) := by
  rw [vecMulD_iterate_diracDeltaPow, prod_deltaMulCoeff_two_mul_even hk]

/-- **`x^{2k+1}∂^{2l}δ = (2l)(2l − 2)⋯(2l − 2k)(m + 2l − 2)⋯(m + 2l − 2k)∂^{2l−2k−1}δ`**, `k ≤ l`. -/
theorem vecMulD_iterate_odd_diracDeltaPow_even {k l : ℕ} (hk : k ≤ l) :
    vecMulD^[2 * k + 1] (diracDeltaPow m (2 * l)) =
      ((∏ i ∈ Finset.range (k + 1), (2 * (l : ℂ) - 2 * i)) *
        ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l - 2 - 2 * i)) •
        diracDeltaPow m (2 * l - 2 * k - 1) := by
  rw [vecMulD_iterate_diracDeltaPow, Finset.prod_range_succ, prod_deltaMulCoeff_two_mul_even hk,
    show 2 * l - 2 * k = 2 * (l - k) by omega, deltaMulCoeff_two_mul, Finset.prod_range_succ,
    Nat.cast_sub hk, show 2 * (l - k) - 1 = 2 * l - (2 * k + 1) by omega]
  congr 1; ring

/-- **`x^{2k}∂^{2l+1}δ = (2l)⋯(2l − 2k + 2)(m + 2l)(m + 2l − 2)⋯(m + 2l − 2k + 2)∂^{2l−2k+1}δ`**,
`k ≤ l`. -/
theorem vecMulD_iterate_even_diracDeltaPow_odd {k l : ℕ} (hk : k ≤ l) :
    vecMulD^[2 * k] (diracDeltaPow m (2 * l + 1)) =
      ((∏ i ∈ Finset.range k, (2 * (l : ℂ) - 2 * i)) *
        ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l - 2 * i)) •
        diracDeltaPow m (2 * l - 2 * k + 1) := by
  rw [vecMulD_iterate_diracDeltaPow, prod_deltaMulCoeff_two_mul_odd hk,
    show 2 * l + 1 - 2 * k = 2 * l - 2 * k + 1 by omega]

/-- **`x^{2k+1}∂^{2l+1}δ = (2l)⋯(2l − 2k + 2)(m + 2l)(m + 2l − 2)⋯(m + 2l − 2k)∂^{2l−2k}δ`**,
`k ≤ l`. -/
theorem vecMulD_iterate_odd_diracDeltaPow_odd {k l : ℕ} (hk : k ≤ l) :
    vecMulD^[2 * k + 1] (diracDeltaPow m (2 * l + 1)) =
      ((∏ i ∈ Finset.range k, (2 * (l : ℂ) - 2 * i)) *
        ∏ i ∈ Finset.range (k + 1), ((m : ℂ) + 2 * l - 2 * i)) •
        diracDeltaPow m (2 * l - 2 * k) := by
  rw [vecMulD_iterate_diracDeltaPow, Finset.prod_range_succ, prod_deltaMulCoeff_two_mul_odd hk,
    show 2 * l + 1 - 2 * k = 2 * (l - k) + 1 by omega, deltaMulCoeff_two_mul_add_one,
    Finset.prod_range_succ, Nat.cast_sub hk, show 2 * l + 1 - (2 * k + 1) = 2 * l - 2 * k by omega]
  congr 1; ring

/-- **`C(m, l) = (m + 2l)(m + 2l − 2)⋯m (2l)(2l − 2)⋯2`**. -/
theorem cmlCoeff_eq_prod_mul_prod (hm : 0 < m) (l : ℕ) :
    cmlCoeff m l = (∏ i ∈ Finset.range (l + 1), ((m : ℝ) + 2 * i)) *
      ∏ i ∈ Finset.range l, (2 * (i : ℝ) + 2) := by
  rw [cmlCoeff_eq_prod hm]
  have h : ∏ i ∈ Finset.range l, (2 * (i : ℝ) + 2) = 2 ^ l * l.factorial := by
    induction l with
    | zero => simp
    | succ l ih => rw [Finset.prod_range_succ, ih, pow_succ, Nat.factorial_succ]; push_cast; ring
  rw [h]; ring

/-- **`x^{2l+1}∂^{2l+1}δ = C(m, l)δ`**. -/
theorem vecMulD_iterate_diracDeltaPow_odd_self (hm : 0 < m) (l : ℕ) :
    vecMulD^[2 * l + 1] (diracDeltaPow m (2 * l + 1)) = ((cmlCoeff m l : ℝ) : ℂ) • deltaD m := by
  rw [vecMulD_iterate_odd_diracDeltaPow_odd le_rfl, Nat.sub_self, diracDeltaPow_zero,
    cmlCoeff_eq_prod_mul_prod hm, ClassicalAnalysis.prod_two_mul_sub_reflect (R := ℂ),
    show ∏ i ∈ Finset.range (l + 1), ((m : ℂ) + 2 * l - 2 * i) =
      ∏ i ∈ Finset.range (l + 1), ((m : ℂ) + 2 * ((l + 1 : ℕ) : ℂ) - 2 - 2 * i) from
      Finset.prod_congr rfl fun i _ => by push_cast; ring,
    ClassicalAnalysis.prod_add_two_mul_sub_reflect]
  congr 1; push_cast
  rw [mul_comm]; congr 1
  exact Finset.prod_congr rfl fun i _ => by ring

/-- **`x^{2l}∂^{2l}δ = C(m, l)/(m + 2l) δ`**. -/
theorem vecMulD_iterate_diracDeltaPow_even_self (hm : 0 < m) (l : ℕ) :
    vecMulD^[2 * l] (diracDeltaPow m (2 * l)) =
      ((cmlCoeff m l / (m + 2 * l) : ℝ) : ℂ) • deltaD m := by
  rw [vecMulD_iterate_even_diracDeltaPow_even le_rfl, Nat.sub_self, diracDeltaPow_zero,
    cmlCoeff_eq_prod_mul_prod hm, ClassicalAnalysis.prod_two_mul_sub_reflect (R := ℂ), ClassicalAnalysis.prod_add_two_mul_sub_reflect,
    Finset.prod_range_succ]
  have hm' : (m : ℂ) + 2 * l ≠ 0 := by exact_mod_cast (by positivity : (m : ℝ) + 2 * l ≠ 0)
  congr 1; push_cast
  rw [Finset.prod_congr rfl (fun i _ => by ring : ∀ i ∈ Finset.range l,
    ((m : ℂ) + 2 - 2 + 2 * i) = m + 2 * i)]
  field_simp

/-! ## §6: products by the cartesian variables -/

/-- **`[xⱼ, ∂ₖ] = xⱼ∂ₖ − ∂ₖxⱼ = −δⱼₖ`** [Bra24c, Lemma 3]. -/
theorem coordMulD_coordDerivD_sub (j k : Fin m) (T : CliffordDist m) :
    coordMulD j (coordDerivD k T) - coordDerivD k (coordMulD j T) = -(if j = k then T else 0) := by
  rw [coordMulD_coordDerivD]; abel

/-- `xⱼ∂_{k₁}⋯∂_{k_q}T = ∂_{k₁}⋯∂_{k_q}xⱼT − ∑ᵢ δ_{j kᵢ} ∂_{k₁}⋯∂̂_{kᵢ}⋯∂_{k_q}T`, the step of the
proof of [Bra24c, Proposition 3], p. 5253. -/
theorem coordMulD_list_prod_coordDerivD (j : Fin m) (L : List (Fin m)) (T : CliffordDist m) :
    coordMulD j ((L.map coordDerivD).prod T) =
      (L.map coordDerivD).prod (coordMulD j T) -
        ∑ i : Fin L.length, if j = L[i] then ((L.eraseIdx i).map coordDerivD).prod T else 0 := by
  induction L with
  | nil => simp
  | cons a L ih =>
    erw [Fin.sum_univ_succ]
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, Fin.val_zero,
      List.eraseIdx_cons_zero, Fin.val_succ, List.eraseIdx_cons_succ]
    have h := coordMulD_coordDerivD_sub j a ((L.map coordDerivD).prod T)
    rw [sub_eq_iff_eq_add] at h
    rw [h, ih, map_sub, map_sum]
    simp only [apply_ite (coordDerivD a), map_zero, Fin.getElem_fin, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ]
    rw [neg_add_eq_sub, sub_add_eq_sub_sub, sub_right_comm]
    exact rfl

/-- **`x_{j₁}∂_{k₁}⋯∂_{k_q}δ = −∑ᵢ δ_{j₁kᵢ} ∂_{k₁}⋯∂̂_{kᵢ}⋯∂_{k_q}δ`** [Bra24c, Proposition 3, p. 5253]:
the step by which (3) is proved by induction on `p`. -/
theorem coordMulD_list_prod_coordDerivD_deltaD (j : Fin m) (L : List (Fin m)) :
    coordMulD j ((L.map coordDerivD).prod (deltaD m)) =
      -∑ i : Fin L.length, if j = L[i] then ((L.eraseIdx i).map coordDerivD).prod (deltaD m)
        else 0 := by
  rw [coordMulD_list_prod_coordDerivD, coordMulD_deltaD, map_zero, zero_sub]

/-- `xⱼ∂ⱼᵇT = −b ∂ⱼᵇ⁻¹T` when `xⱼT = 0`. -/
theorem coordMulD_coordDerivD_pow_of_coordMulD_eq_zero {j : Fin m} {T : CliffordDist m}
    (hT : coordMulD j T = 0) (b : ℕ) :
    coordMulD j ((coordDerivD j ^ b) T) = -(b : ℂ) • (coordDerivD j ^ (b - 1)) T := by
  induction b with
  | zero => simp [hT]
  | succ b ih =>
    rw [pow_succ', mul_apply_eq_comp, coordMulD_coordDerivD, ih, map_smul, ite_eq_left_iff.2 (fun h => absurd rfl h),
      Nat.add_sub_cancel]
    rcases b with _ | b
    · simp
    · rw [Nat.add_sub_cancel, ← mul_apply_eq_comp (coordDerivD j), ← pow_succ']
      push_cast; module

/-- **`xⱼᵃ∂ⱼᵇT = (−1)ᵃ b(b − 1)⋯(b − a + 1) ∂ⱼᵇ⁻ᵃT`** when `xⱼT = 0`. -/
theorem coordMulD_pow_coordDerivD_pow_of_coordMulD_eq_zero {j : Fin m} {T : CliffordDist m}
    (hT : coordMulD j T = 0) (a b : ℕ) :
    (coordMulD j ^ a) ((coordDerivD j ^ b) T) =
      ((-1) ^ a * (b.descFactorial a : ℂ)) • (coordDerivD j ^ (b - a)) T := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul]
    rcases Nat.lt_or_ge a b with h | h
    · have hT' : coordMulD j ((coordDerivD j ^ 0) T) = 0 := by simpa using hT
      rw [coordMulD_coordDerivD_pow_of_coordMulD_eq_zero hT, smul_smul, Nat.sub_sub,
        Nat.descFactorial_succ]
      congr 1
      rw [Nat.cast_mul, Nat.cast_sub h.le]; ring
    · rw [show b - a = 0 by omega, pow_zero, one_apply_eq_self, hT, smul_zero,
        Nat.descFactorial_eq_zero_iff_lt.2 (by omega)]
      simp

/-- **`xⱼⁿ∂ⱼⁿδ = (−1)ⁿ n! δ`** [Bra24c, Lemma 4]. -/
theorem coordMulD_pow_coordDerivD_pow_deltaD (j : Fin m) (n : ℕ) :
    (coordMulD j ^ n) ((coordDerivD j ^ n) (deltaD m)) =
      ((-1) ^ n * (n.factorial : ℂ)) • deltaD m := by
  rw [coordMulD_pow_coordDerivD_pow_of_coordMulD_eq_zero (coordMulD_deltaD j), Nat.sub_self,
    pow_zero, one_apply_eq_self, Nat.descFactorial_self]

/-- `xᵢ` and `∂ⱼ` commute for `i ≠ j`. -/
theorem commute_coordMulD_coordDerivD {i j : Fin m} (h : i ≠ j) :
    Commute (coordMulD i) (coordDerivD j) := by
  refine LinearMap.ext fun T => ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, coordMulD_coordDerivD]
  simp [h]

theorem commute_coordDerivD (i j : Fin m) : Commute (coordDerivD (m := m) i) (coordDerivD j) :=
  LinearMap.ext fun T => coordDerivD_comm i j T

/-- **`x^α = x₁^{α₁}⋯x_m^{α_m}`**. -/
def coordMulPowD (α : Fin m → ℕ) : Module.End ℂ (CliffordDist m) :=
  ((List.finRange m).map fun j => coordMulD j ^ α j).prod

/-- **`∂^β = ∂₁^{β₁}⋯∂_m^{β_m}`**. -/
def coordDerivPowD (β : Fin m → ℕ) : Module.End ℂ (CliffordDist m) :=
  ((List.finRange m).map fun j => coordDerivD j ^ β j).prod

theorem coordMulPowD_mul_coordDerivPowD (α β : Fin m → ℕ) :
    coordMulPowD α * coordDerivPowD β =
      ((List.finRange m).map fun j => coordMulD j ^ α j * coordDerivD j ^ β j).prod :=
  ClassicalAnalysis.list_prod_map_mul_prod_map (List.nodup_finRange m) _ _ fun _ _ h =>
    (commute_coordMulD_coordDerivD h).pow_pow _ _

/-- The blocks `xⱼ^{αⱼ}∂ⱼ^{βⱼ}` along a list of distinct indices, applied to `δ`. -/
theorem list_prod_blocks_deltaD (α β : Fin m → ℕ) {L : List (Fin m)} (hL : L.Nodup) :
    ((L.map fun j => coordMulD j ^ α j * coordDerivD j ^ β j).prod) (deltaD m) =
      (L.map fun j => (-1) ^ α j * ((β j).descFactorial (α j) : ℂ)).prod •
        ((L.map fun j => coordDerivD j ^ (β j - α j)).prod) (deltaD m) ∧
      ∀ i ∉ L, coordMulD i (((L.map fun j => coordDerivD j ^ (β j - α j)).prod) (deltaD m)) = 0 := by
  induction L with
  | nil => exact ⟨by simp, fun i _ => by simp [coordMulD_deltaD]⟩
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    obtain ⟨h1, h2⟩ := ih hL.2
    refine ⟨?_, fun i hi => ?_⟩
    · simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
      rw [h1, map_smul, map_smul, coordMulD_pow_coordDerivD_pow_of_coordMulD_eq_zero (h2 a hL.1),
        smul_smul, mul_comm]
    · rw [List.mem_cons, not_or] at hi
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
      rw [← mul_apply_eq_comp (coordMulD i), ((commute_coordMulD_coordDerivD hi.1).pow_right
        _).eq, mul_apply_eq_comp, h2 i hi.2, map_zero]

/-- **`x^α∂^βδ = (−1)^{|α|} ∏ⱼ βⱼ(βⱼ − 1)⋯(βⱼ − αⱼ + 1) ∂^{β−α}δ`** [Bra24c, Propositions 1–2]: the
product vanishes as soon as some `αⱼ > βⱼ`. -/
theorem coordMulPowD_coordDerivPowD_deltaD (α β : Fin m → ℕ) :
    coordMulPowD α (coordDerivPowD β (deltaD m)) =
      ((-1) ^ (∑ j, α j) * ∏ j, ((β j).descFactorial (α j) : ℂ)) •
        coordDerivPowD (β - α) (deltaD m) := by
  rw [← mul_apply_eq_comp, coordMulPowD_mul_coordDerivPowD,
    (list_prod_blocks_deltaD α β (List.nodup_finRange m)).1, coordDerivPowD]
  congr 1
  rw [List.prod_map_mul, ← Fin.prod_univ_def, ← Fin.prod_univ_def, Finset.prod_pow_eq_pow_sum]

/-- **`xⱼ∂^{2l}δ = 2l ∂ⱼ∂^{2l−2}δ`** [Bra24c, Proposition 4]. -/
theorem coordMulD_diracDeltaPow_two_mul (j : Fin m) (l : ℕ) :
    coordMulD j (diracDeltaPow m (2 * l)) =
      (2 * (l : ℂ)) • coordDerivD j (diracDeltaPow m (2 * l - 2)) := by
  rcases l with _ | l
  · simp [diracDeltaPow_zero, coordMulD_deltaD]
  · rw [show 2 * (l + 1) = 2 * l + 2 by ring, coordMulD_diracDeltaPow_even, Nat.add_sub_cancel]
    push_cast; ring_nf

/-- **`xⱼ∂^{2l+1}δ = −eⱼ∂^{2l}δ + 2l ∂ⱼ∂^{2l−1}δ`** [Bra24c, Proposition 4]. -/
theorem coordMulD_diracDeltaPow_two_mul_add_one (j : Fin m) (l : ℕ) :
    coordMulD j (diracDeltaPow m (2 * l + 1)) =
      -lmulD (cliffordE j) (diracDeltaPow m (2 * l)) +
        (2 * (l : ℂ)) • coordDerivD j (diracDeltaPow m (2 * l - 1)) := by
  rcases l with _ | l
  · simp [coordMulD_diracDeltaPow_one, diracDeltaPow_zero]
  · rw [show 2 * (l + 1) + 1 = 2 * l + 3 by ring, coordMulD_diracDeltaPow_odd,
      show 2 * (l + 1) = 2 * l + 2 by ring, show 2 * l + 2 - 1 = 2 * l + 1 by omega]
    push_cast
    rw [show (2 * ((l : ℂ) + 1)) = 2 * l + 2 by ring]; abel

/-- **`xⱼ∂ₖ∂^{2l}δ = 2l ∂ⱼ∂ₖ∂^{2l−2}δ − δⱼₖ∂^{2l}δ`** [Bra24c, Proposition 5]. -/
theorem coordMulD_coordDerivD_diracDeltaPow_two_mul (j k : Fin m) (l : ℕ) :
    coordMulD j (coordDerivD k (diracDeltaPow m (2 * l))) =
      (2 * (l : ℂ)) • coordDerivD j (coordDerivD k (diracDeltaPow m (2 * l - 2))) -
        if j = k then diracDeltaPow m (2 * l) else 0 := by
  rw [coordMulD_coordDerivD, coordMulD_diracDeltaPow_two_mul, map_smul, coordDerivD_comm]

/-- **`xⱼ∂ₖ∂^{2l+1}δ = −eⱼ∂ₖ∂^{2l}δ + 2l ∂ⱼ∂ₖ∂^{2l−1}δ − δⱼₖ∂^{2l+1}δ`** [Bra24c,
Proposition 5]. -/
theorem coordMulD_coordDerivD_diracDeltaPow_two_mul_add_one (j k : Fin m) (l : ℕ) :
    coordMulD j (coordDerivD k (diracDeltaPow m (2 * l + 1))) =
      -lmulD (cliffordE j) (coordDerivD k (diracDeltaPow m (2 * l))) +
        (2 * (l : ℂ)) • coordDerivD j (coordDerivD k (diracDeltaPow m (2 * l - 1))) -
          if j = k then diracDeltaPow m (2 * l + 1) else 0 := by
  rw [coordMulD_coordDerivD, coordMulD_diracDeltaPow_two_mul_add_one, map_add, map_neg, map_smul,
    coordDerivD_comm, lmulD_coordDerivD]

/-- **`xⱼ∂ₖ∂ₐ²δ = −2δⱼₐ∂ₖ∂ₐδ − δⱼₖ∂ₐ²δ`** [Bra24c, Example 5]. -/
theorem coordMulD_coordDerivD_coordDerivD_sq_deltaD (j k a : Fin m) :
    coordMulD j (coordDerivD k (coordDerivD a (coordDerivD a (deltaD m)))) =
      -(2 : ℂ) • (if j = a then coordDerivD k (coordDerivD a (deltaD m)) else 0) -
        if j = k then coordDerivD a (coordDerivD a (deltaD m)) else 0 := by
  rw [coordMulD_coordDerivD, coordMulD_coordDerivD_coordDerivD_deltaD]
  split_ifs <;> simp [two_smul] <;> abel

/-- **`xⱼxₖ∂ₐ²δ = 2δⱼₐδₖₐδ`** [Bra24c, Example 4]. -/
theorem coordMulD_coordMulD_coordDerivD_sq_deltaD (j k a : Fin m) :
    coordMulD j (coordMulD k (coordDerivD a (coordDerivD a (deltaD m)))) =
      if j = a ∧ k = a then (2 : ℂ) • deltaD m else 0 := by
  rw [coordMulD_coordDerivD_coordDerivD_deltaD]
  by_cases hk : k = a
  · subst hk
    simp only [↓reduceIte, map_sub, map_neg, coordMulD_coordDerivD_deltaD]
    split_ifs <;> simp_all [two_smul]
  · simp [hk]

theorem coordDerivPowD_zero : coordDerivPowD (m := m) 0 = 1 := by
  simp [coordDerivPowD]

/-- **`x^α∂^αδ = (−1)^{|α|}α!δ`** [Bra24c, Proposition 2], `α! = α₁!⋯α_m!`. -/
theorem coordMulPowD_coordDerivPowD_self_deltaD (α : Fin m → ℕ) :
    coordMulPowD α (coordDerivPowD α (deltaD m)) =
      ((-1) ^ (∑ j, α j) * ∏ j, ((α j).factorial : ℂ)) • deltaD m := by
  rw [coordMulPowD_coordDerivPowD_deltaD, show α - α = 0 from funext fun j => Nat.sub_self (α j), coordDerivPowD_zero,
    one_apply_eq_self]
  simp only [Nat.descFactorial_self]

/-- **Proposition 1**: `x^α∂^βδ = 0` as soon as some `αⱼ > βⱼ`. -/
theorem coordMulPowD_coordDerivPowD_deltaD_eq_zero {α β : Fin m → ℕ} {j : Fin m}
    (h : β j < α j) : coordMulPowD α (coordDerivPowD β (deltaD m)) = 0 := by
  rw [coordMulPowD_coordDerivPowD_deltaD, Finset.prod_eq_zero (Finset.mem_univ j)
    (by rw [Nat.descFactorial_eq_zero_iff_lt.2 h, Nat.cast_zero]), mul_zero, zero_smul]

/-- **`x²∂²δ = 2mδ`**. -/
theorem vecMulD_vecMulD_diracDeltaPow_two :
    vecMulD (vecMulD (diracDeltaPow m 2)) = (2 * (m : ℂ)) • deltaD m := by
  have h := vecMulD_iterate_diracDeltaPow (m := m) 2 2
  simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.sub_self,
    diracDeltaPow_zero] at h
  rw [show vecMulD (vecMulD (diracDeltaPow m 2)) = vecMulD^[2] (diracDeltaPow m 2) from rfl, h]
  congr 1
  simp [deltaMulCoeff]

/-- **`x∂ⱼδ = −eⱼδ`** [Bra24c, Example 2]. -/
theorem vecMulD_coordDerivD_deltaD (j : Fin m) :
    vecMulD (coordDerivD j (deltaD m)) = -lmulD (cliffordE j) (deltaD m) := by
  rw [vecMulD_coordDerivD, vecMulD_deltaD, map_zero, zero_sub]

/-! ## §7: quotients by powers of `x` -/

/-- **The class `x⁻ᵏT`**: the solutions `S` of `xᵏS = T`. -/
def divXPow (k : ℕ) (T : CliffordDist m) : Set (CliffordDist m) := {S | vecMulD^[k] S = T}

theorem divXPow_one (T : CliffordDist m) : divXPow 1 T = divX T := rfl

/-- **`x⁻ᵏ∂ⁿδ ∋ ∂ⁿ⁺ᵏδ/(cₙ₊ₖcₙ₊ₖ₋₁⋯cₙ₊₁)`**. -/
theorem mem_divXPow_diracDeltaPow (hm : 0 < m) (k n : ℕ) :
    (∏ i ∈ Finset.range k, deltaMulCoeff m (n + k - i))⁻¹ • diracDeltaPow m (n + k) ∈
      divXPow k (diracDeltaPow m n) := by
  rw [divXPow, Set.mem_ofPred_eq, ← pow_apply_eq_iterate, map_smul, pow_apply_eq_iterate,
    vecMulD_iterate_diracDeltaPow, smul_smul, Nat.add_sub_cancel, inv_mul_cancel₀, one_smul]
  exact Finset.prod_ne_zero_iff.2 fun i hi => deltaMulCoeff_ne_zero hm (by
    rw [Finset.mem_range] at hi; omega)

theorem mem_divXPow_of_eq {k : ℕ} {S T : CliffordDist m} {c : ℂ} (hc : c ≠ 0)
    (h : vecMulD^[k] S = c • T) : c⁻¹ • S ∈ divXPow k T := by
  rw [divXPow, Set.mem_ofPred_eq, ← pow_apply_eq_iterate, map_smul, pow_apply_eq_iterate, h,
    smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- **`x^{−2k}∂^{2l}δ = ∂^{2l+2k}δ/(2ᵏ(l + 1)⋯(l + k)(m + 2l)(m + 2l + 2)⋯(m + 2l + 2k − 2))`**. -/
theorem mem_divXPow_even_diracDeltaPow_even (hm : 0 < m) (k l : ℕ) :
    ((2 : ℂ) ^ k * (∏ i ∈ Finset.range k, ((l : ℂ) + 1 + i)) *
        ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 * i))⁻¹ • diracDeltaPow m (2 * l + 2 * k) ∈
      divXPow (2 * k) (diracDeltaPow m (2 * l)) := by
  refine mem_divXPow_of_eq ?_ ?_
  · refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (Finset.prod_ne_zero_iff.2
      fun i _ => ?_)) (Finset.prod_ne_zero_iff.2 fun i _ => ?_) <;> exact_mod_cast (by omega)
  · rw [show 2 * l + 2 * k = 2 * (l + k) by ring, vecMulD_iterate_even_diracDeltaPow_even
      (by omega), show 2 * (l + k) - 2 * k = 2 * l by omega, ClassicalAnalysis.prod_two_mul_add_sub_reflect (R := ℂ),
      show ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * ((l + k : ℕ) : ℂ) - 2 - 2 * i) =
        ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 * ((k : ℕ) : ℂ) - 2 - 2 * i) from
        Finset.prod_congr rfl fun i _ => by push_cast; ring]
    congr 1
    rw [show ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 * ((k : ℕ) : ℂ) - 2 - 2 * i) =
      ∏ i ∈ Finset.range k, ((m + 2 * l : ℕ) + 2 * ((k : ℕ) : ℂ) - 2 - 2 * i) from
        Finset.prod_congr rfl fun i _ => by push_cast; ring]
    rw [ClassicalAnalysis.prod_add_two_mul_sub_reflect]
    push_cast; ring_nf

/-- **`x^{−2k−1}∂^{2l}δ = ∂^{2l+2k+1}δ/(2ᵏ(l + 1)⋯(l + k)(m + 2l)(m + 2l + 2)⋯(m + 2l + 2k))`**. -/
theorem mem_divXPow_odd_diracDeltaPow_even (hm : 0 < m) (k l : ℕ) :
    ((2 : ℂ) ^ k * (∏ i ∈ Finset.range k, ((l : ℂ) + 1 + i)) *
        ∏ i ∈ Finset.range (k + 1), ((m : ℂ) + 2 * l + 2 * i))⁻¹ •
        diracDeltaPow m (2 * l + 2 * k + 1) ∈
      divXPow (2 * k + 1) (diracDeltaPow m (2 * l)) := by
  refine mem_divXPow_of_eq ?_ ?_
  · refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (Finset.prod_ne_zero_iff.2
      fun i _ => ?_)) (Finset.prod_ne_zero_iff.2 fun i _ => ?_) <;> exact_mod_cast (by omega)
  · rw [show 2 * l + 2 * k + 1 = 2 * (l + k) + 1 by ring, vecMulD_iterate_odd_diracDeltaPow_odd
      (by omega), show 2 * (l + k) - 2 * k = 2 * l by omega, ClassicalAnalysis.prod_two_mul_add_sub_reflect (R := ℂ)]
    congr 1
    have h := ClassicalAnalysis.prod_add_sub_two_mul_reflect ((m : ℂ) + 2 * l - 2) (k + 1)
    rw [show ∏ i ∈ Finset.range (k + 1), ((m : ℂ) + 2 * ((l + k : ℕ) : ℂ) - 2 * i) =
      ∏ i ∈ Finset.range (k + 1), ((m : ℂ) + 2 * l - 2 + 2 * ((k + 1 : ℕ) : ℂ) - 2 * i) from
        Finset.prod_congr rfl fun i _ => by push_cast; ring, h]
    rw [show ∏ i ∈ Finset.range (k + 1), ((m : ℂ) + 2 * l - 2 + 2 + 2 * i) =
      ∏ i ∈ Finset.range (k + 1), ((m : ℂ) + 2 * l + 2 * i) from
        Finset.prod_congr rfl fun i _ => by ring]

/-- **`x^{−2k}∂^{2l+1}δ = ∂^{2l+2k+1}δ/(2ᵏ(l + 1)⋯(l + k)(m + 2l + 2)⋯(m + 2l + 2k))`**. -/
theorem mem_divXPow_even_diracDeltaPow_odd (hm : 0 < m) (k l : ℕ) :
    ((2 : ℂ) ^ k * (∏ i ∈ Finset.range k, ((l : ℂ) + 1 + i)) *
        ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 + 2 * i))⁻¹ •
        diracDeltaPow m (2 * l + 2 * k + 1) ∈
      divXPow (2 * k) (diracDeltaPow m (2 * l + 1)) := by
  refine mem_divXPow_of_eq ?_ ?_
  · refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (Finset.prod_ne_zero_iff.2
      fun i _ => ?_)) (Finset.prod_ne_zero_iff.2 fun i _ => ?_) <;> exact_mod_cast (by omega)
  · rw [show 2 * l + 2 * k + 1 = 2 * (l + k) + 1 by ring, vecMulD_iterate_even_diracDeltaPow_odd
      (by omega), show 2 * (l + k) - 2 * k + 1 = 2 * l + 1 by omega, ClassicalAnalysis.prod_two_mul_add_sub_reflect (R := ℂ)]
    congr 1
    have h := ClassicalAnalysis.prod_add_sub_two_mul_reflect ((m : ℂ) + 2 * l) k
    rw [show ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * ((l + k : ℕ) : ℂ) - 2 * i) =
      ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 * (k : ℂ) - 2 * i) from
        Finset.prod_congr rfl fun i _ => by push_cast; ring, h]

/-- **`x^{−2k−1}∂^{2l+1}δ = ∂^{2l+2k+2}δ/(2^{k+1}(l + 1)⋯(l + k + 1)(m + 2l + 2)⋯(m + 2l + 2k))`**. -/
theorem mem_divXPow_odd_diracDeltaPow_odd (hm : 0 < m) (k l : ℕ) :
    ((2 : ℂ) ^ (k + 1) * (∏ i ∈ Finset.range (k + 1), ((l : ℂ) + 1 + i)) *
        ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 + 2 * i))⁻¹ •
        diracDeltaPow m (2 * l + 2 * k + 2) ∈
      divXPow (2 * k + 1) (diracDeltaPow m (2 * l + 1)) := by
  refine mem_divXPow_of_eq ?_ ?_
  · refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (Finset.prod_ne_zero_iff.2
      fun i _ => ?_)) (Finset.prod_ne_zero_iff.2 fun i _ => ?_) <;> exact_mod_cast (by omega)
  · rw [show 2 * l + 2 * k + 2 = 2 * (l + 1 + k) by ring, vecMulD_iterate_odd_diracDeltaPow_even
      (by omega), show 2 * (l + 1 + k) - 2 * k - 1 = 2 * l + 1 by omega,
      show l + 1 + k = l + (k + 1) by ring, ClassicalAnalysis.prod_two_mul_add_sub_reflect (R := ℂ)]
    congr 1
    have h := ClassicalAnalysis.prod_add_sub_two_mul_reflect ((m : ℂ) + 2 * l) k
    rw [show ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * ((l + (k + 1) : ℕ) : ℂ) - 2 - 2 * i) =
      ∏ i ∈ Finset.range k, ((m : ℂ) + 2 * l + 2 * (k : ℂ) - 2 * i) from
        Finset.prod_congr rfl fun i _ => by push_cast; ring, h]

/-! ## Proposition 3 in its index form -/

theorem coordMulPowD_single (j : Fin m) : coordMulPowD (Pi.single j 1) = coordMulD j := by
  rw [coordMulPowD, ClassicalAnalysis.list_prod_map_eq_of_eq_one (List.nodup_finRange m) (List.mem_finRange j) _
    fun i hi => by rw [Pi.single_eq_of_ne hi, pow_zero], Pi.single_eq_same, pow_one]

theorem coordDerivPowD_add_single (β : Fin m → ℕ) (a : Fin m) :
    coordDerivPowD (β + Pi.single a 1) = coordDerivD a * coordDerivPowD β := by
  have hs : ((List.finRange m).map fun i => coordDerivD (m := m) i ^ (Pi.single a 1 : Fin m → ℕ) i).prod =
      coordDerivD a := by
    rw [ClassicalAnalysis.list_prod_map_eq_of_eq_one (List.nodup_finRange m) (List.mem_finRange a) _
      fun i hi => by rw [Pi.single_eq_of_ne hi, pow_zero], Pi.single_eq_same, pow_one]
  rw [← hs, coordDerivPowD, coordDerivPowD, ClassicalAnalysis.list_prod_map_mul_prod_map (List.nodup_finRange m) _ _
    fun i j _ => ((commute_coordDerivD i j).pow_pow _ _)]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [Pi.add_apply, pow_add, ((commute_coordDerivD i i).pow_pow _ _).eq]

/-- **`xⱼ∂^βδ = −βⱼ ∂^{β−eⱼ}δ`**. -/
theorem coordMulD_coordDerivPowD_deltaD (j : Fin m) (β : Fin m → ℕ) :
    coordMulD j (coordDerivPowD β (deltaD m)) =
      -((β j : ℂ) • coordDerivPowD (β - Pi.single j 1) (deltaD m)) := by
  rw [← coordMulPowD_single, coordMulPowD_coordDerivPowD_deltaD]
  have h1 : ∑ i, (Pi.single j 1 : Fin m → ℕ) i = 1 := by simp
  have h2 : ∏ i, ((β i).descFactorial ((Pi.single j 1 : Fin m → ℕ) i) : ℂ) = β j := by
    rw [Finset.prod_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; simp) (by simp),
      Pi.single_eq_same, Nat.descFactorial_one]
  rw [h1, h2, pow_one, neg_one_mul, neg_smul]

variable {q : ℕ} (k : Fin q → Fin m)

/-- The orders `#{l ∈ S : k_l = i}` of `∂_{k_l}`, `l ∈ S`. -/
def indexCount (S : Finset (Fin q)) (i : Fin m) : ℕ := (S.filter fun l => k l = i).card

/-- `∏_{l ∈ L} ∂_{k_l} = ∂^β` with `β` the orders of the indices in `L`. -/
theorem list_prod_coordDerivD_eq {L : List (Fin q)} (hL : L.Nodup) :
    (L.map fun l => coordDerivD (k l)).prod = coordDerivPowD (indexCount k L.toFinset) := by
  induction L with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.toFinset_nil, show indexCount k (∅ : Finset (Fin q)) = 0 from
      funext fun i => by simp [indexCount], coordDerivPowD_zero]
  | cons a L ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.prod_cons, ih hL.2, ← coordDerivPowD_add_single]
    congr 1
    funext i
    simp only [indexCount, List.toFinset_cons, Pi.add_apply]
    rw [Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (fun h' => hL.1 (List.mem_toFinset.1
        (Finset.mem_filter.1 h').1)), h, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne (Ne.symm h), add_zero]

/-- The derivatives `∂_{k_l}`, `l ∈ S`, applied to `δ`. -/
def indexDerivDelta (S : Finset (Fin q)) : CliffordDist m :=
  coordDerivPowD (indexCount k S) (deltaD m)

theorem indexCount_erase {S : Finset (Fin q)} {l : Fin q} (hl : l ∈ S) :
    indexCount k (S.erase l) = indexCount k S - Pi.single (k l) 1 := by
  funext i
  simp only [indexCount, Pi.sub_apply, Finset.filter_erase]
  by_cases h : k l = i
  · subst h
    rw [Finset.card_erase_of_mem (s := S.filter fun l' => k l' = k l)
      (Finset.mem_filter.2 ⟨hl, rfl⟩), Pi.single_eq_same]
  · rw [Finset.erase_eq_of_notMem (s := S.filter fun l' => k l' = i)
      fun h' => h (Finset.mem_filter.1 h').2,
      Pi.single_eq_of_ne (Ne.symm h), Nat.sub_zero]

/-- **The step of Proposition 3 on a set of indices**:
`x_j ∏_{l∈S} ∂_{k_l}δ = −∑_{l∈S} δ_{j k_l} ∏_{l'∈S∖{l}} ∂_{k_{l'}}δ`. -/
theorem coordMulD_indexDerivDelta (j : Fin m) (S : Finset (Fin q)) :
    coordMulD j (indexDerivDelta k S) =
      -∑ l ∈ S, if j = k l then indexDerivDelta k (S.erase l) else 0 := by
  rw [indexDerivDelta, coordMulD_coordDerivPowD_deltaD, ← Finset.sum_filter]
  congr 1
  have : ∀ l ∈ S.filter (fun l => j = k l), indexDerivDelta k (S.erase l) =
      coordDerivPowD (indexCount k S - Pi.single j 1) (deltaD m) := fun l hl => by
    obtain ⟨hlS, rfl⟩ := Finset.mem_filter.1 hl
    rw [indexDerivDelta, indexCount_erase k hlS]
  rw [Finset.sum_congr rfl this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
  congr 2
  simp only [indexCount]
  congr 1
  ext l
  simp [eq_comm]

/-- **[Bra24c, Proposition 3], the injection form**:
`x_{j₁}⋯x_{j_p} ∏_{l∈S} ∂_{k_l}δ = (−1)^p ∑_ι δ_{j₁k_{ι₁}}⋯δ_{j_pk_{ι_p}} ∏_{l∈S∖ι(Fin p)} ∂_{k_l}δ`,
the sum over the injections `ι : Fin p → S`. -/
theorem list_prod_coordMulD_indexDerivDelta {p : ℕ} (j : Fin p → Fin m) (S : Finset (Fin q)) :
    (List.ofFn fun i => coordMulD (j i)).prod (indexDerivDelta k S) =
      ((-1 : ℂ) ^ p) • ∑ ι : Fin p → Fin q,
        if Function.Injective ι ∧ ∀ i, ι i ∈ S ∧ j i = k (ι i) then
          indexDerivDelta k (S \ Finset.univ.image ι) else 0 := by
  induction p generalizing S with
  | zero =>
    rw [List.ofFn_zero, List.prod_nil, pow_zero, one_smul, Fintype.sum_unique]
    simp [Function.injective_of_subsingleton]
  | succ p ih =>
    rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp, ih (fun i => j i.succ), map_smul,
      map_sum, pow_succ, mul_neg_one, neg_smul, ← smul_neg, ← Finset.sum_neg_distrib]
    congr 1
    rw [← (Fin.consEquiv fun _ : Fin (p + 1) => Fin q).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun ι _ => ?_
    simp only [Fin.consEquiv_apply, Fin.cons_injective_iff, Fin.forall_fin_succ, Fin.cons_zero,
      Fin.cons_succ, ClassicalAnalysis.image_fin_cons, Finset.sdiff_insert]
    by_cases hι : Function.Injective ι ∧ ∀ i, ι i ∈ S ∧ j i.succ = k (ι i)
    · rw [ite_eq_left hι, coordMulD_indexDerivDelta, ← Finset.sum_neg_distrib,
        ← Finset.univ_inter (S \ Finset.univ.image ι), ← Finset.sum_ite_mem]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l ∈ S \ Finset.univ.image ι
      · obtain ⟨hlS, hlι⟩ := Finset.mem_sdiff.1 hl
        have hlr : l ∉ Set.range ι := fun ⟨i, hi⟩ => hlι (Finset.mem_image.2 ⟨i, by simp, hi⟩)
        rw [ite_eq_left hl]
        by_cases hj : j 0 = k l
        · rw [ite_eq_left (show (l ∉ Set.range ι ∧ Function.Injective ι) ∧ (l ∈ S ∧ j 0 = k l) ∧
            ∀ i, ι i ∈ S ∧ j i.succ = k (ι i) from ⟨⟨hlr, hι.1⟩, ⟨hlS, hj⟩, hι.2⟩), ite_eq_left hj]
        · rw [ite_eq_right hj, ite_eq_right fun h => hj h.2.1.2]
      · rw [ite_eq_right hl, ite_eq_right, neg_zero]
        rintro ⟨⟨hlr, -⟩, ⟨hlS, -⟩, -⟩
        exact hl (Finset.mem_sdiff.2 ⟨hlS, fun h => by
          obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
          exact hlr ⟨i, hi⟩⟩)
    · rw [ite_eq_right hι, map_zero]
      exact (Finset.sum_eq_zero fun l _ => by
        rw [ite_eq_right fun h => hι ⟨h.1.2, h.2.2⟩, neg_zero]).symm

/-- **[Bra24c, Proposition 3, (3)]**, as the paper states it: for `p + s = q`,
`x_{j₁}⋯x_{j_p}∂_{k₁}⋯∂_{k_q}δ = (−1)^p ∑_{(k_{p+1}…k_{p+s})} ∑_π δ_{j₁k_{π1}}⋯δ_{j_pk_{πp}}
∂_{k_{p+1}}⋯∂_{k_{p+s}}δ`, the first sum over the combinations `C` of `s` of the indices
`{1, …, q}` (the derivatives kept, in their order), the second over the bijections `π` of
`{1, …, p}` onto the other `p` indices. -/
theorem list_prod_coordMulD_list_prod_coordDerivD_deltaD {p s : ℕ} (h : p + s = q)
    (j : Fin p → Fin m) :
    (List.ofFn fun i => coordMulD (j i)).prod
        ((List.ofFn fun l => coordDerivD (k l)).prod (deltaD m)) =
      ((-1 : ℂ) ^ p) • ∑ C ∈ Finset.univ.powersetCard s, ∑ σ : Fin p ≃ ↥(Finset.univ \ C),
        (∏ i, if j i = k (σ i) then (1 : ℂ) else 0) •
          (((List.finRange q).filter (· ∈ C)).map fun l => coordDerivD (k l)).prod (deltaD m) := by
  have e1 : (List.ofFn fun l => coordDerivD (k l)).prod (deltaD m) =
      indexDerivDelta k Finset.univ := by
    rw [List.ofFn_eq_map, list_prod_coordDerivD_eq k (List.nodup_finRange q),
      List.toFinset_finRange, indexDerivDelta]
  have e2 : ∀ C : Finset (Fin q),
      (((List.finRange q).filter (· ∈ C)).map fun l => coordDerivD (k l)).prod (deltaD m) =
        indexDerivDelta k C := fun C => by
    rw [list_prod_coordDerivD_eq k ((List.nodup_finRange q).filter _), indexDerivDelta]
    congr 2
    ext x
    simp
  rw [e1, list_prod_coordMulD_indexDerivDelta]
  simp_rw [e2]
  congr 1
  rw [← ClassicalAnalysis.sum_injective_eq_sum_powersetCard h
    (fun ι C => (∏ i, if j i = k (ι i) then (1 : ℂ) else 0) • indexDerivDelta k C)]
  refine Finset.sum_congr rfl fun ι _ => ?_
  simp only [Finset.mem_univ, true_and]
  by_cases hι : Function.Injective ι
  · by_cases hj : ∀ i, j i = k (ι i)
    · rw [ite_eq_left ⟨hι, hj⟩, ite_eq_left hι, Finset.prod_eq_one fun i _ => ite_eq_left (hj i),
        one_smul]
    · obtain ⟨i, hi⟩ := not_forall.1 hj
      rw [ite_eq_right fun h => hi (h.2 i), ite_eq_left hι,
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi), zero_smul]
  · rw [ite_eq_right fun h => hι h.1, ite_eq_right hι]

/-- `if P then X else 0 = [P] • X`. -/
theorem ite_eq_indicator_smul (P : Prop) [Decidable P] (X : CliffordDist m) :
    (if P then X else 0) = (if P then (1 : ℂ) else 0) • X := by
  split_ifs <;> simp

/-- **[Bra24c, Proposition 3], the case `p = 2`, `q = 4` of its proof** (p. 5252):
`xⱼxₖ∂ₐ∂_b∂_c∂_dδ = (δⱼ_cδₖ_d + δⱼ_dδₖ_c)∂ₐ∂_bδ + (δⱼ_bδₖ_d + δⱼ_dδₖ_b)∂ₐ∂_cδ
+ (δⱼ_bδₖ_c + δⱼ_cδₖ_b)∂ₐ∂_dδ + (δⱼₐδₖ_d + δⱼ_dδₖₐ)∂_b∂_cδ + (δⱼₐδₖ_c + δⱼ_cδₖₐ)∂_b∂_dδ
+ (δⱼₐδₖ_b + δⱼ_bδₖₐ)∂_c∂_dδ`, with `δⱼ_c = [j = c]`. -/
theorem coordMulD_coordMulD_four_coordDerivD_deltaD (j k a b c d : Fin m) :
    coordMulD j (coordMulD k (coordDerivD a (coordDerivD b (coordDerivD c (coordDerivD d
      (deltaD m)))))) =
      ((if j = c then (1 : ℂ) else 0) * (if k = d then 1 else 0) +
          (if j = d then 1 else 0) * (if k = c then 1 else 0)) •
        coordDerivD a (coordDerivD b (deltaD m)) +
      ((if j = b then (1 : ℂ) else 0) * (if k = d then 1 else 0) +
          (if j = d then 1 else 0) * (if k = b then 1 else 0)) •
        coordDerivD a (coordDerivD c (deltaD m)) +
      ((if j = b then (1 : ℂ) else 0) * (if k = c then 1 else 0) +
          (if j = c then 1 else 0) * (if k = b then 1 else 0)) •
        coordDerivD a (coordDerivD d (deltaD m)) +
      ((if j = a then (1 : ℂ) else 0) * (if k = d then 1 else 0) +
          (if j = d then 1 else 0) * (if k = a then 1 else 0)) •
        coordDerivD b (coordDerivD c (deltaD m)) +
      ((if j = a then (1 : ℂ) else 0) * (if k = c then 1 else 0) +
          (if j = c then 1 else 0) * (if k = a then 1 else 0)) •
        coordDerivD b (coordDerivD d (deltaD m)) +
      ((if j = a then (1 : ℂ) else 0) * (if k = b then 1 else 0) +
          (if j = b then 1 else 0) * (if k = a then 1 else 0)) •
        coordDerivD c (coordDerivD d (deltaD m)) := by
  simp only [coordMulD_coordDerivD, coordMulD_deltaD, map_sub, map_zero, zero_sub,
    apply_ite (coordDerivD _), apply_ite (coordMulD _), map_neg]
  simp only [ite_eq_indicator_smul]
  module

end CliffordAnalysis
