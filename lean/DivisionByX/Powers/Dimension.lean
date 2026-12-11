/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import DivisionByX.Powers.CoeffKernels
import DivisionByX.Kernel.HomogeneousPoint
import DivisionByX.Powers.NullSolutions
import DivisionByX.Powers.Surjectivity
import Mathlib.Tactic.Linter.Style

/-!
# The dimensions of the homogeneous null-solutions of `xⁿ` and of `r^{2n}`

* `homKerPow`, `homKerXPow`, `homKerR2Pow` — the continuous null-solutions of `Lⁿ`, of `xⁿ`,
  resp. `r^{2n}`, homogeneous of degree `−m − j`, as complex subspaces;
* `momentCoeffMap`, `injective_momentCoeffMap_of_forall_eq_pointD`,
  `momentCoeffMap_homKerPow_of_pointD_kernel`, `injective_momentCoeffMap_homKerXPow`,
  `injective_momentCoeffMap_homKerR2Pow`, `range_momentCoeffMap_homKerXPow`,
  `range_momentCoeffMap_homKerR2Pow` — through the normalized moments `S = P(∇)δ ↦ (c_β)_β` they are
  the kernels of `∂_ξⁿ`, resp. `Δ_ξⁿ`, on the polynomials homogeneous of degree `j`
  (`vecMulD_iterate_eq_zero_iff`, `normSqMulD_iterate_eq_zero_iff` in
  `DivisionByX.Powers.NullSolutions`);
* `finrank_homKerXPow_add`, `finrank_homKerR2Pow_add`, `finrank_homKerXPow`, `finrank_homKerR2Pow`
  — their dimensions,
  `2^m (C(m + j − 1, j) − C(m + j − n − 1, j − n))` for `j ≥ n`, resp.
  `2^m (C(m + j − 1, j) − C(m + j − 2n − 1, j − 2n))` for `j ≥ 2n`, by rank–nullity from the
  surjectivity of `∂_ξ` and `Δ_ξ` (`DivisionByX.Powers.Surjectivity`); `finrank_homKerXPow_of_lt`,
  `finrank_homKerR2Pow_of_lt` — below those degrees, all of `𝒫_j`, `2^m C(m + j − 1, j)`;
* `homKerXPow_one`, `homKerR2Pow_one`, `finrank_homKerXPow_one`, `finrank_homKerR2Pow_one` —
  for `n = 1` the spaces and counts are those of Theorem 5.10;
* `homKerX`, `homKerR2` (the case `n = 1`), `finrank_homKerX`, `finrank_homKerR2`,
  `finrank_homKerR2_zero`, `finrank_homKerX_one` — the dimensions of Theorem 5.10 (4), in every
  degree;
* `homogeneous_iterate_eq_image`, `homogeneous_vecMulD_iterate_eq_image`,
  `homogeneous_normSqMulD_iterate_eq_image` — at an exceptional degree `−m − j`, the continuous
  homogeneous solutions of `xⁿS = T` (of `r^{2n}S = T`) are `S₀ + homKerXPow m n j`
  (`S₀ + homKerR2Pow m n j`) for any one of them, `S₀`: an affine space of the dimension above.
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis Finset

variable {m : ℕ}

variable (m) in
/-- The continuous null-solutions of `Lⁿ` homogeneous of degree `−m − j`. -/
def homKerPow (L : CliffordDist m →ₗ[ℂ] CliffordDist m) (n j : ℕ) :
    Submodule ℂ (CliffordDist m) where
  carrier := {S | IsContinuousD S ∧ L^[n] S = 0 ∧ eulerD S = (-(m : ℂ) - j) • S}
  add_mem' := by
    rintro S T ⟨hS, hSx, hSE⟩ ⟨hT, hTx, hTE⟩
    exact ⟨hS.add hT, by rw [iterate_map_add L, hSx, hTx, add_zero],
      by rw [map_add, hSE, hTE, smul_add]⟩
  zero_mem' := ⟨isContinuousD_zero, iterate_map_zero L n, by simp⟩
  smul_mem' := by
    rintro c S ⟨hS, hSx, hSE⟩
    exact ⟨hS.smul c, by rw [linearMap_iterate_smul L, hSx, smul_zero],
      by rw [map_smul, hSE, smul_comm]⟩

theorem mem_homKerPow {L : CliffordDist m →ₗ[ℂ] CliffordDist m} {n j : ℕ} {S : CliffordDist m} :
    S ∈ homKerPow m L n j ↔ IsContinuousD S ∧ L^[n] S = 0 ∧ eulerD S = (-(m : ℂ) - j) • S :=
  Iff.rfl

variable (m) in
/-- The continuous null-solutions of `xⁿ` homogeneous of degree `−m − j`. -/
noncomputable abbrev homKerXPow (n j : ℕ) : Submodule ℂ (CliffordDist m) := homKerPow m vecMulD n j

variable (m) in
/-- The continuous null-solutions of `r^{2n}` homogeneous of degree `−m − j`. -/
noncomputable abbrev homKerR2Pow (n j : ℕ) : Submodule ℂ (CliffordDist m) :=
  homKerPow m normSqMulD n j

variable (m) in
/-- The continuous null-solutions of `x` homogeneous of degree `−m − j` (Theorem 5.10). -/
noncomputable abbrev homKerX (j : ℕ) : Submodule ℂ (CliffordDist m) := homKerXPow m 1 j

variable (m) in
/-- The continuous null-solutions of `r²` homogeneous of degree `−m − j` (Theorem 5.10). -/
noncomputable abbrev homKerR2 (j : ℕ) : Submodule ℂ (CliffordDist m) := homKerR2Pow m 1 j

theorem homKerXPow_one (j : ℕ) : homKerXPow m 1 j = homKerX m j := rfl

theorem homKerR2Pow_one (j : ℕ) : homKerR2Pow m 1 j = homKerR2 m j := rfl

/-- All the normalized coefficients `c_β = momentCoeff β⁻¹ • ⟨x^β S, χ⟩`. -/
noncomputable def momentCoeffMap (K : Submodule ℂ (CliffordDist m)) :
    K →ₗ[ℂ] ((Fin m → ℕ) → ComplexClifford m) where
  toFun S β := (momentCoeff β)⁻¹ • momentD β S.1
  map_add' S T := by
    funext β
    simp only [Submodule.coe_add, Pi.add_apply, momentD_add, smul_add]
  map_smul' c S := by
    funext β
    simp only [Submodule.coe_smul, momentD_smul, Pi.smul_apply, RingHom.id_apply, smul_comm c]

private theorem momentCoeffMap_pointD {K : Submodule ℂ (CliffordDist m)} (S : K)
    {s : Finset (Fin m → ℕ)} {c : (Fin m → ℕ) → ComplexClifford m} (hc : ∀ β ∉ s, c β = 0)
    (hS : S.1 = pointD s c) : momentCoeffMap K S = c := by
  funext β
  simp [momentCoeffMap, hS, momentD_pointD hc, smul_smul,
    inv_mul_cancel₀ (momentCoeff_ne_zero β)]

/-- Coefficients of a `P(∇)δ` homogeneous of degree `−m − j` live in degree `j`. -/
private theorem mem_homCoeff_of_eulerD {s : Finset (Fin m → ℕ)}
    {c : (Fin m → ℕ) → ComplexClifford m}
    (hc : ∀ β ∉ s, c β = 0) {j : ℕ} (hE : eulerD (pointD s c) = (-(m : ℂ) - j) • pointD s c) :
    c ∈ homCoeff m j := fun β hβ => by
  by_contra h
  have h1 := eq_of_eulerD_pointD hc hE β h
  have h2 : ((∑ k, β k : ℕ) : ℂ) = j := by push_cast; linear_combination h1
  exact hβ (by exact_mod_cast h2)

private theorem eulerD_pointD_of_mem_homCoeff {c : (Fin m → ℕ) → ComplexClifford m} {j : ℕ}
    (hc : c ∈ homCoeff m j) :
    eulerD (pointD (Finset.Nat.antidiagonalTuple m j) c) =
      (-(m : ℂ) - j) • pointD (Finset.Nat.antidiagonalTuple m j) c := by
  refine (eulerD_pointD_eq_smul_iff (fun β hβ => hc β fun h =>
    hβ (Finset.Nat.mem_antidiagonalTuple.2 h)) _).2 fun β hβ => ?_
  have h : ∑ k, β k = j := by by_contra h; exact hβ (hc β h)
  rw [← h]
  push_cast
  rfl

private theorem pointD_antidiagonalTuple_of_mem_homCoeff {c : (Fin m → ℕ) → ComplexClifford m}
    {j : ℕ}
    (hc : c ∈ homCoeff m j) : ∀ β ∉ Finset.Nat.antidiagonalTuple m j, c β = 0 :=
  fun β hβ => hc β fun h => hβ (Finset.Nat.mem_antidiagonalTuple.2 h)

/-- **The coefficient map is injective** on a space of point distributions. -/
private theorem injective_momentCoeffMap_of_forall_eq_pointD {K : Submodule ℂ (CliffordDist m)}
    (hK : ∀ S ∈ K, ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
      (∀ β ∉ s, c β = 0) ∧ S = pointD s c) :
    Function.Injective (momentCoeffMap K) := by
  intro S T hST
  obtain ⟨s, c, hc, hS⟩ := hK S.1 S.2
  obtain ⟨t, d, hd, hT⟩ := hK T.1 T.2
  rw [momentCoeffMap_pointD S hc hS, momentCoeffMap_pointD T hd hT] at hST
  exact Subtype.ext (by rw [hS, hT]; exact pointD_congr hc hd fun γ => congrFun hST γ)

/-- **`homKerPow` through its coefficients**, for an operator `L` whose continuous null-solutions
of `Lⁿ` are the `P(∇)δ` with `C c = 0`, `C` the linear map `M`: the coefficient map is injective
and its range is the kernel of `M` on `𝒫_j`. -/
private theorem momentCoeffMap_homKerPow_of_pointD_kernel {L : CliffordDist m →ₗ[ℂ] CliffordDist m}
    {C : ((Fin m → ℕ) → ComplexClifford m) → ((Fin m → ℕ) → ComplexClifford m)}
    {M : ((Fin m → ℕ) → ComplexClifford m) →ₗ[ℂ] ((Fin m → ℕ) → ComplexClifford m)} (n j : ℕ)
    (hM : ∀ c, M c = C c)
    (hker : ∀ S, IsContinuousD S → (L^[n] S = 0 ↔ ∃ (s : Finset (Fin m → ℕ))
      (c : (Fin m → ℕ) → ComplexClifford m), (∀ β ∉ s, c β = 0) ∧ C c = 0 ∧ S = pointD s c)) :
    Function.Injective (momentCoeffMap (homKerPow m L n j)) ∧
      LinearMap.range (momentCoeffMap (homKerPow m L n j)) = homCoeff m j ⊓ LinearMap.ker M := by
  refine ⟨injective_momentCoeffMap_of_forall_eq_pointD fun _ hS => ?_, ?_⟩
  · obtain ⟨s, c, hc, -, h⟩ := (hker _ hS.1).1 hS.2.1
    exact ⟨s, c, hc, h⟩
  ext c
  constructor
  · rintro ⟨S, rfl⟩
    obtain ⟨s, c, hc, hk, hS⟩ := (hker _ S.2.1).1 S.2.2.1
    rw [momentCoeffMap_pointD S hc hS]
    exact ⟨mem_homCoeff_of_eulerD hc (hS ▸ S.2.2.2), LinearMap.mem_ker.2 (by rw [hM, hk])⟩
  · rintro ⟨hc, hk⟩
    replace hk : C c = 0 := by rw [← hM]; exact hk
    have hcs := pointD_antidiagonalTuple_of_mem_homCoeff hc
    exact ⟨⟨_, isContinuousD_pointD _ c, (hker _ (isContinuousD_pointD _ c)).2 ⟨_, c, hcs, hk, rfl⟩,
      eulerD_pointD_of_mem_homCoeff hc⟩, momentCoeffMap_pointD _ hcs rfl⟩

/-! ## `xⁿ` -/

theorem injective_momentCoeffMap_homKerXPow (hm : 0 < m) (n j : ℕ) :
    Function.Injective (momentCoeffMap (homKerXPow m n j)) :=
  (momentCoeffMap_homKerPow_of_pointD_kernel n j (diracXiLin_pow_apply n)
    fun _ hS => vecMulD_iterate_eq_zero_iff hm n hS).1

/-- **The null-solutions of `xⁿ` of degree `−m − j` are the kernel of `∂_ξⁿ` on `𝒫_j`** (`m ≥ 1`),
read through their coefficients. -/
theorem range_momentCoeffMap_homKerXPow (hm : 0 < m) (n j : ℕ) :
    LinearMap.range (momentCoeffMap (homKerXPow m n j)) =
      homCoeff m j ⊓ LinearMap.ker (diracXiLin ^ n) :=
  (momentCoeffMap_homKerPow_of_pointD_kernel n j (diracXiLin_pow_apply n)
    fun _ hS => vecMulD_iterate_eq_zero_iff hm n hS).2

/-- **The dimension for `xⁿ` in degree `−m − j − n`** (`m ≥ 1`):
`2^m (C(m + j + n − 1, j + n) − C(m + j − 1, j))`. -/
private theorem finrank_homKerXPow_add (hm : 0 < m) (n j : ℕ) :
    Module.finrank ℂ (homKerXPow m n (j + n)) =
      2 ^ m * ((m + (j + n) - 1).choose (j + n) - (m + j - 1).choose j) := by
  rw [← LinearMap.finrank_range_of_inj (injective_momentCoeffMap_homKerXPow hm n (j + n)),
    range_momentCoeffMap_homKerXPow hm, finrank_kerDiracPow hm]

/-- **The dimension for `xⁿ`** (`m ≥ 1`, `n ≤ j`): the continuous null-solutions of `xⁿ`
homogeneous of degree `−m − j` form a space of dimension
`2^m (C(m + j − 1, j) − C(m + j − n − 1, j − n))`. -/
theorem finrank_homKerXPow (hm : 0 < m) {n j : ℕ} (hnj : n ≤ j) :
    Module.finrank ℂ (homKerXPow m n j) =
      2 ^ m * ((m + j - 1).choose j - (m + j - n - 1).choose (j - n)) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + n := ⟨j - n, by omega⟩
  rw [finrank_homKerXPow_add hm, Nat.add_sub_cancel, show m + (k + n) - n - 1 = m + k - 1 by omega]

/-- **The dimension for `xⁿ` below degree `−m − n`** (`m ≥ 1`, `j < n`): every continuous `S`
homogeneous of degree `−m − j` with `j < n` solves `xⁿS = 0` once it is some `P(∇)δ`; the space
has dimension `2^m C(m + j − 1, j)`. -/
theorem finrank_homKerXPow_of_lt (hm : 0 < m) {n j : ℕ} (hj : j < n) :
    Module.finrank ℂ (homKerXPow m n j) = 2 ^ m * (m + j - 1).choose j := by
  rw [← LinearMap.finrank_range_of_inj (injective_momentCoeffMap_homKerXPow hm n j),
    range_momentCoeffMap_homKerXPow hm, inf_ker_diracPow_of_lt hj, finrank_homCoeff]

/-- **For `n = 1` the count is that of Theorem 5.10** (`m, j ≥ 1`): `2^m (C(m + j − 1, j) −
C(m + j − 2, j − 1)) = 2^m C(m + j − 2, j)`, the dimension `finrank_homKerX` of `homKerX m j`. -/
theorem finrank_homKerXPow_one (hm : 0 < m) {j : ℕ} (hj : 1 ≤ j) :
    Module.finrank ℂ (homKerXPow m 1 j) =
        2 ^ m * ((m + j - 1).choose j - (m + j - 1 - 1).choose (j - 1)) ∧
      2 ^ m * ((m + j - 1).choose j - (m + j - 1 - 1).choose (j - 1)) =
        2 ^ m * (m - 1 + j - 1).choose j := by
  refine ⟨finrank_homKerXPow hm hj, ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  rw [show m' + 1 + (k + 1) - 1 = m' + k + 1 by omega, show m' + k + 1 - 1 = m' + k by omega,
    show m' + 1 - 1 + (k + 1) - 1 = m' + k by omega, Nat.add_sub_cancel, Nat.choose_succ_succ,
    Nat.add_sub_cancel_left]

/-! ## `r^{2n}` -/

theorem injective_momentCoeffMap_homKerR2Pow (hm : 0 < m) (n j : ℕ) :
    Function.Injective (momentCoeffMap (homKerR2Pow m n j)) :=
  (momentCoeffMap_homKerPow_of_pointD_kernel n j (lapXiLin_pow_apply n)
    fun _ hS => normSqMulD_iterate_eq_zero_iff hm n hS).1

/-- **The null-solutions of `r^{2n}` of degree `−m − j` are the kernel of `Δ_ξⁿ` on `𝒫_j`**
(`m ≥ 1`). -/
theorem range_momentCoeffMap_homKerR2Pow (hm : 0 < m) (n j : ℕ) :
    LinearMap.range (momentCoeffMap (homKerR2Pow m n j)) =
      homCoeff m j ⊓ LinearMap.ker (lapXiLin ^ n) :=
  (momentCoeffMap_homKerPow_of_pointD_kernel n j (lapXiLin_pow_apply n)
    fun _ hS => normSqMulD_iterate_eq_zero_iff hm n hS).2

/-- **The dimension for `r^{2n}` in degree `−m − j − 2n`** (`m ≥ 1`). -/
private theorem finrank_homKerR2Pow_add (hm : 0 < m) (n j : ℕ) :
    Module.finrank ℂ (homKerR2Pow m n (j + 2 * n)) =
      2 ^ m * ((m + (j + 2 * n) - 1).choose (j + 2 * n) - (m + j - 1).choose j) := by
  rw [← LinearMap.finrank_range_of_inj (injective_momentCoeffMap_homKerR2Pow hm n (j + 2 * n)),
    range_momentCoeffMap_homKerR2Pow hm, finrank_kerLapPow hm]

/-- **The dimension for `r^{2n}`** (`m ≥ 1`, `2n ≤ j`): the continuous null-solutions of
`r^{2n}` homogeneous of degree `−m − j` form a space of dimension
`2^m (C(m + j − 1, j) − C(m + j − 2n − 1, j − 2n))`. -/
theorem finrank_homKerR2Pow (hm : 0 < m) {n j : ℕ} (hnj : 2 * n ≤ j) :
    Module.finrank ℂ (homKerR2Pow m n j) =
      2 ^ m * ((m + j - 1).choose j - (m + j - 2 * n - 1).choose (j - 2 * n)) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 * n := ⟨j - 2 * n, by omega⟩
  rw [finrank_homKerR2Pow_add hm, Nat.add_sub_cancel,
    show m + (k + 2 * n) - 2 * n - 1 = m + k - 1 by omega]

/-- **The dimension for `r^{2n}` below degree `−m − 2n`** (`m ≥ 1`, `j < 2n`):
`2^m C(m + j − 1, j)`. -/
theorem finrank_homKerR2Pow_of_lt (hm : 0 < m) {n j : ℕ} (hj : j < 2 * n) :
    Module.finrank ℂ (homKerR2Pow m n j) = 2 ^ m * (m + j - 1).choose j := by
  rw [← LinearMap.finrank_range_of_inj (injective_momentCoeffMap_homKerR2Pow hm n j),
    range_momentCoeffMap_homKerR2Pow hm, inf_ker_lapPow_of_lt hj, finrank_homCoeff]

/-- **For `n = 1` the count is that of Theorem 5.10**: for `j = k + 2`,
`2^m (C(m + k + 1, k + 2) − C(m + k − 1, k)) = 2^m (C(m + k, k + 2) + C(m + k − 1, k + 1))`, the
dimension `finrank_homKerR2` of `homKerR2 m (k + 2)` (`m ≥ 1`). -/
theorem finrank_homKerR2Pow_one (hm : 0 < m) (k : ℕ) :
    Module.finrank ℂ (homKerR2Pow m 1 (k + 2)) =
        2 ^ m * ((m + (k + 2) - 1).choose (k + 2) - (m + k - 1).choose k) ∧
      2 ^ m * ((m + (k + 2) - 1).choose (k + 2) - (m + k - 1).choose k) =
        2 ^ m * ((m - 1 + (k + 1 + 1) - 1).choose (k + 1 + 1) +
          (m - 1 + (k + 1) - 1).choose (k + 1)) := by
  refine ⟨finrank_homKerR2Pow_add hm 1 k, ?_⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [show m' + 1 + (k + 2) - 1 = m' + k + 1 + 1 by omega, show m' + 1 + k - 1 = m' + k by omega,
    show m' + 1 - 1 + (k + 1 + 1) - 1 = m' + k + 1 by omega,
    show m' + 1 - 1 + (k + 1) - 1 = m' + k by omega, Nat.choose_succ_succ (m' + k + 1),
    Nat.choose_succ_succ (m' + k) k]
  congr 1
  simp only [Nat.succ_eq_add_one]
  omega

/-! ## `n = 1`: the dimensions of Theorem 5.10 -/

/-- **The dimension for `x`** (`m ≥ 1`): `2^m · C(m + j − 2, j)`. -/
theorem finrank_homKerX (hm : 0 < m) (j : ℕ) :
    Module.finrank ℂ (homKerX m j) = 2 ^ m * (m - 1 + j - 1).choose j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [homKerX, finrank_homKerXPow_of_lt hm one_pos]
    simp
  · obtain ⟨h1, h2⟩ := finrank_homKerXPow_one hm hj
    rw [homKerX, h1, h2]

/-- **The dimension for `r²`** (`m ≥ 1`): `2^m (C(m + j − 2, j) + C(m + j − 3, j − 1))` in degree
`j = k + 1 ≥ 1`. -/
theorem finrank_homKerR2 (hm : 0 < m) (k : ℕ) :
    Module.finrank ℂ (homKerR2 m (k + 1)) =
      2 ^ m * ((m - 1 + (k + 1) - 1).choose (k + 1) + (m - 1 + k - 1).choose k) := by
  rcases k with _ | k
  · rw [homKerR2, finrank_homKerR2Pow_of_lt hm (by norm_num)]
    congr 1
    simp only [zero_add, Nat.choose_one_right, Nat.choose_zero_right]
    omega
  · obtain ⟨h1, h2⟩ := finrank_homKerR2Pow_one hm k
    rw [homKerR2, h1, h2]

/-- **The dimension for `r²` in degree `−m`** (`m ≥ 1`): the `δc`, `2^m`. -/
theorem finrank_homKerR2_zero (hm : 0 < m) : Module.finrank ℂ (homKerR2 m 0) = 2 ^ m := by
  rw [homKerR2, finrank_homKerR2Pow_of_lt hm (by norm_num)]
  simp

/-- **The dimension for `x` in degree `−m − 1`** (`m ≥ 1`): `(m − 1)2^m`. -/
theorem finrank_homKerX_one (hm : 0 < m) : Module.finrank ℂ (homKerX m 1) = 2 ^ m * (m - 1) := by
  rw [finrank_homKerX hm 1, Nat.choose_one_right, Nat.sub_add_cancel hm]

/-! ## The affine space of homogeneous solutions at an exceptional degree -/

/-- **The continuous solutions of `LⁿS = T` homogeneous of degree `−m − j`** are, given one of
them, `S₀`, the translate `S₀ + homKerPow m L n j`. -/
private theorem homogeneous_iterate_eq_image {L : CliffordDist m →ₗ[ℂ] CliffordDist m} {n j : ℕ}
    {T S₀ : CliffordDist m} (h₀ : L^[n] S₀ = T) (hc₀ : IsContinuousD S₀)
    (hh₀ : IsHomogeneousD (-(m : ℂ) - j) S₀) :
    {S | L^[n] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - j) S} =
      (S₀ + ·) '' (homKerPow m L n j : Set (CliffordDist m)) := by
  ext S
  constructor
  · rintro ⟨h, hc, hh⟩
    refine ⟨S - S₀, ⟨hc.sub hc₀, by rw [iterate_map_sub L, h, h₀, sub_self], ?_⟩,
      add_sub_cancel S₀ S⟩
    rw [map_sub, hh, hh₀, smul_sub]
  · rintro ⟨K, ⟨hc, hK, hE⟩, rfl⟩
    exact ⟨by rw [iterate_map_add L, h₀, hK, add_zero], hc₀.add hc,
      by show eulerD _ = _; rw [map_add, hh₀, hE, smul_add]⟩

/-- **The homogeneous solutions of `xⁿS = T` at an exceptional degree** (`m ≥ 1`): given a
continuous solution `S₀` homogeneous of degree `−m − j`, the continuous solutions homogeneous of
that degree are `S₀ + homKerXPow m n j`, a space of dimension
`2^m (C(m + j − 1, j) − C(m + j − n − 1, j − n))` for `j ≥ n` and `2^m C(m + j − 1, j)` for
`j < n`. -/
theorem homogeneous_vecMulD_iterate_eq_image (hm : 0 < m) {n j : ℕ} {T S₀ : CliffordDist m}
    (h₀ : vecMulD^[n] S₀ = T) (hc₀ : IsContinuousD S₀)
    (hh₀ : IsHomogeneousD (-(m : ℂ) - j) S₀) :
    {S | vecMulD^[n] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - j) S} =
        (S₀ + ·) '' (homKerXPow m n j : Set (CliffordDist m)) ∧
      (n ≤ j → Module.finrank ℂ (homKerXPow m n j) =
        2 ^ m * ((m + j - 1).choose j - (m + j - n - 1).choose (j - n))) ∧
      (j < n → Module.finrank ℂ (homKerXPow m n j) = 2 ^ m * (m + j - 1).choose j) :=
  ⟨homogeneous_iterate_eq_image h₀ hc₀ hh₀, fun h => finrank_homKerXPow hm h,
    fun h => finrank_homKerXPow_of_lt hm h⟩

/-- **The homogeneous solutions of `r^{2n}S = T` at an exceptional degree** (`m ≥ 1`): given a
continuous solution `S₀` homogeneous of degree `−m − j`, the continuous solutions homogeneous of
that degree are `S₀ + homKerR2Pow m n j`, a space of dimension
`2^m (C(m + j − 1, j) − C(m + j − 2n − 1, j − 2n))` for `j ≥ 2n` and `2^m C(m + j − 1, j)` for
`j < 2n`. -/
theorem homogeneous_normSqMulD_iterate_eq_image (hm : 0 < m) {n j : ℕ} {T S₀ : CliffordDist m}
    (h₀ : normSqMulD^[n] S₀ = T) (hc₀ : IsContinuousD S₀)
    (hh₀ : IsHomogeneousD (-(m : ℂ) - j) S₀) :
    {S | normSqMulD^[n] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - j) S} =
        (S₀ + ·) '' (homKerR2Pow m n j : Set (CliffordDist m)) ∧
      (2 * n ≤ j → Module.finrank ℂ (homKerR2Pow m n j) =
        2 ^ m * ((m + j - 1).choose j - (m + j - 2 * n - 1).choose (j - 2 * n))) ∧
      (j < 2 * n → Module.finrank ℂ (homKerR2Pow m n j) = 2 ^ m * (m + j - 1).choose j) :=
  ⟨homogeneous_iterate_eq_image h₀ hc₀ hh₀, fun h => finrank_homKerR2Pow hm h,
    fun h => finrank_homKerR2Pow_of_lt hm h⟩

end DivisionByX
