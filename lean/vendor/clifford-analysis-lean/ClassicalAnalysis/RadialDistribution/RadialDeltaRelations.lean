/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.RadialDelta
public import ClassicalAnalysis.RadialDistribution.Signum

/-!
# The relations of [BSV17, §3] on `δ`, as identities of distributions

[BSV17, §3] never defines `∂_r` on distributions: it derives "legal" actions on `δ` by formal
rules, from `E δ = (r∂_r)δ = −mδ`, `∂_ω δ = 0`, `Δ = ∂_r² + (m − 1)r⁻¹∂_r + r⁻²Δ*` and
`∂ = ω∂_r + r⁻¹∂_ω`. `ClassicalAnalysis/RadialDistribution/RadialDelta.lean` proves the identities behind its formulas
pointwise, on smooth functions; this file states them as identities of real distributions on
`ℝ^m` (linear functionals on `𝓓(euclideanOpens m, ℝ)`, `δ = deltaLinear m`, tested against
`r²φ`, `xⱼφ`, `∂ₖφ`, `Δφ`) and adds the uniqueness the relations give: the values the source
finds are the only ones its relations allow, and they satisfy them.

* `testCoordMul`, `testNormSqMul`, `testCoordDeriv`, `testLaplacian` — `xⱼφ`, `r²φ`, `∂ₖφ`, `Δφ`
  on test functions, and their transposes `distCoordMul`, `distNormSqMul`, `distCoordDeriv`
  (with the sign), `distLaplacian` on distributions; `distEuler = ∑ₖ xₖ∂ₖ`;
* `distLaplacian_iterate_delta_apply` — `⟨Δʲδ, φ⟩ = Δʲφ(0)`;
* `distEuler_laplacian_iterate_delta` — **`E Δʲδ = −(m + 2j) Δʲδ`**, and `E δ = −mδ`
  (`distEuler_delta`);
* `distNormSqMul_laplacian_iterate_succ_delta` — **`r² Δʲ⁺¹δ = 2(j + 1)(m + 2j) Δʲδ`**, and its
  iterate `r^{2l} Δᵏδ = (2k)(2k − 2)⋯(2k − 2l + 2)(m + 2k − 2)⋯(m + 2k − 2l) Δᵏ⁻ˡδ`
  (`distNormSqMul_iterate_laplacian_iterate_delta`), which with `x² = −r²` and `∂² = −Δ` is the
  identity (i) before [BSV17, Proposition 3] (`coordSq_pow_dirac_pow_delta`);
* `distCoordMul_distCoordDeriv_delta`, `distCoordMul_delta` — `xⱼ∂ₖδ = −δⱼₖδ`, `xⱼδ = 0`;
  `coordMul_coordDeriv_delta_division` — **[BSV17, Proposition 2]**: `∂δ` solves `x S = −Eδ`;
* `radial_relations_unique`, `radial_relations_laplacian_iterate_delta` — **the relations
  determine the values**: on `T` homogeneous of degree `−m − 2j`, the relations
  `B + A = −(m + 2j)B` (from `r⁻¹∂_r(r∂_r)T = −(m + 2j) r⁻¹∂_r T`) and `ΔT = A + (m − 1)B` (from
  `Δ = ∂_r² + (m − 1)r⁻¹∂_r + r⁻²Δ*` with `Δ*T = 0`) force `A = (m + 2j + 1)/(2(j + 1)) ΔT`,
  `B = −ΔT/(2(j + 1))`; on `T = Δʲδ` these satisfy them, `r²A = E(ET) − ET` and `r²B = ET`;
* `radialSecond_radialFirstOverR_delta_unique`, `radialSecond_radialFirstOverR_delta_relations`,
  `radialSecond_add_radialFirstOverR_delta_dist` — **[BSV17, Proposition 1, Remark 1]**, `j = 0`:
  `(∂_r²)δ = ½(m + 1)Δδ`, `(r⁻¹∂_r)δ = −½Δδ`, `r²(∂_r²)δ = m(m + 1)δ`, `r²(r⁻¹∂_r)δ = −mδ`;
* `eq_prod_smul_laplacian_iterate_delta` — a sequence with `X₀ = δ`, `Xₖ₊₁ = aₖ ΔXₖ` is
  `(∏_{j<k} aⱼ) Δᵏδ`;
* `radialFirstOverR_pow_delta_unique`, `radialFirstOverR_pow_delta_relations` —
  **[BSV17, Corollary 2]**: the iterated relations force `(r⁻¹∂_r)ᵏδ = (−1)ᵏ Δᵏδ/(2ᵏ k!)`, which
  satisfies them and `r²(r⁻¹∂_r)ᵏ⁺¹δ = E(r⁻¹∂_r)ᵏδ`;
* `radialSecond_pow_delta_eq`, `radialSecond_pow_delta_unique`, `radialSecond_pow_delta_relations`
  — **[BSV17, Corollary 1]**, its scalar formula: the iterated relations force
  `∂_r^{2k}δ = (m + 1)(m + 3)⋯(m + 2k − 1)/(2ᵏ k!) Δᵏδ`, which satisfies them and
  `r²∂_r^{2k+2}δ = E(E∂_r^{2k}δ) − E∂_r^{2k}δ`;
* `normSq_pow_radialSecond_pow_delta` — **[BSV17, Proposition 3 (i)]**, `r^{2l}∂_r^{2k}δ`.

The division problems of [Bra18] determine their solutions only up to distributions that `r²`
(or `x`) annihilates (`distCoordMul_delta`); the relations here pin them down.

## Deviations from the source

* The distributions are real linear functionals on test functions, without topology; [BSV17]'s
  Clifford-valued `∂δ` and `x ∂δ` of Proposition 2 are stated through their components.
* The uniqueness is read off the two linear relations; the source's route through the general
  solution `½(m + 1)Δδ + S₁` of `r²S = m(m + 1)δ`, `S₁ = c₀δ + ∑ⱼ cⱼ∂ⱼδ`, which needs the structure
  of distributions supported at the origin, is not followed.
* The relation `B + A = −(m + 2j)B` is the source's `r⁻¹∂_r(r∂_r)T = −(m + 2j) r⁻¹∂_r T` with
  `r⁻¹∂_r(r∂_r) = r⁻¹∂_r + ∂_r²` and `ET = −(m + 2j)T` already applied, `r⁻¹∂_r` not being an
  operator here; that the values are homogeneous of the degree used is proved
  (`distEuler_laplacian_iterate_delta`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions ContDiff

namespace ClassicalAnalysis

variable {m : ℕ}

/-! ### Operators on test functions -/

variable (m) in
/-- Multiplication of a test function by the coordinate `xⱼ`. -/
def testCoordMul (j : Fin m) : 𝓓(euclideanOpens m, ℝ) →L[ℝ] 𝓓(euclideanOpens m, ℝ) :=
  TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) (contDiff_apply ℝ (fun _ => ℝ) j)

theorem coe_testCoordMul (j : Fin m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    ⇑(testCoordMul m j φ) = fun y => y j * φ y := by
  funext y
  exact mul_comm _ _

theorem contDiff_normSq_sum : ContDiff ℝ ∞ (fun y : EuclideanPoint m => ∑ k, y k * y k) :=
  ContDiff.sum fun k _ => (contDiff_apply ℝ (fun _ => ℝ) k).mul (contDiff_apply ℝ (fun _ => ℝ) k)

variable (m) in
/-- Multiplication of a test function by `r² = ∑ₖ xₖ²`. -/
def testNormSqMul : 𝓓(euclideanOpens m, ℝ) →L[ℝ] 𝓓(euclideanOpens m, ℝ) :=
  TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) contDiff_normSq_sum

theorem coe_testNormSqMul (φ : 𝓓(euclideanOpens m, ℝ)) :
    ⇑(testNormSqMul m φ) = normSqMul ⇑φ := by
  funext y
  change φ y * ∑ k, y k * y k = ∑ k, y k * (y k * φ y)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

variable (m) in
/-- The partial derivative `∂ₖ` of test functions. -/
def testCoordDeriv (k : Fin m) : 𝓓(euclideanOpens m, ℝ) →L[ℝ] 𝓓(euclideanOpens m, ℝ) :=
  TestFunction.lineDerivCLM ℝ (Pi.single k 1)

theorem coe_testCoordDeriv (k : Fin m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    ⇑(testCoordDeriv m k φ) = coordDeriv k ⇑φ := by
  funext y
  rw [testCoordDeriv, TestFunction.lineDerivCLM_apply_of_le le_top]
  exact ((φ.contDiff.differentiable (by simp)) y).lineDeriv_eq_fderiv

variable (m) in
/-- The Laplacian `Δ = ∑ₖ ∂ₖ²` of test functions. -/
def testLaplacian : 𝓓(euclideanOpens m, ℝ) →L[ℝ] 𝓓(euclideanOpens m, ℝ) :=
  ∑ k, testCoordDeriv m k ∘L testCoordDeriv m k

theorem coe_testLaplacian (φ : 𝓓(euclideanOpens m, ℝ)) :
    ⇑(testLaplacian m φ) = hessianTrace ⇑φ := by
  rw [hessianTrace_eq_sum_coordDeriv φ.contDiff]
  funext y
  simp only [testLaplacian, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coe_testCoordDeriv, coe_testCoordDeriv]

theorem coe_testLaplacian_iterate (j : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    ⇑((testLaplacian m)^[j] φ) = hessianTrace^[j] ⇑φ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_testLaplacian, ih]

/-! ### Operators on distributions -/

variable (m) in
/-- `xⱼT`: `⟨xⱼT, φ⟩ = ⟨T, xⱼφ⟩`. -/
def distCoordMul (j : Fin m) :
    (𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ :=
  (testCoordMul m j).toLinearMap.dualMap

variable (m) in
/-- `r²T`: `⟨r²T, φ⟩ = ⟨T, r²φ⟩`. -/
def distNormSqMul : (𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ :=
  (testNormSqMul m).toLinearMap.dualMap

variable (m) in
/-- `∂ₖT`: `⟨∂ₖT, φ⟩ = −⟨T, ∂ₖφ⟩`. -/
def distCoordDeriv (k : Fin m) :
    (𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ :=
  -(testCoordDeriv m k).toLinearMap.dualMap

variable (m) in
/-- `ΔT`: `⟨ΔT, φ⟩ = ⟨T, Δφ⟩`. -/
def distLaplacian : (𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ :=
  (testLaplacian m).toLinearMap.dualMap

variable (m) in
/-- The Euler operator `E = ∑ₖ xₖ∂ₖ` on distributions. -/
def distEuler : (𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) →ₗ[ℝ] 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ :=
  ∑ k, distCoordMul m k ∘ₗ distCoordDeriv m k

theorem distCoordMul_apply (j : Fin m) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ)
    (φ : 𝓓(euclideanOpens m, ℝ)) : distCoordMul m j T φ = T (testCoordMul m j φ) := rfl

theorem distNormSqMul_apply (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    distNormSqMul m T φ = T (testNormSqMul m φ) := rfl

theorem distCoordDeriv_apply (k : Fin m) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ)
    (φ : 𝓓(euclideanOpens m, ℝ)) : distCoordDeriv m k T φ = -T (testCoordDeriv m k φ) := rfl

theorem distLaplacian_apply (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    distLaplacian m T φ = T (testLaplacian m φ) := rfl

/-- `⟨E T, φ⟩ = −⟨T, ∑ₖ ∂ₖ(xₖφ)⟩`. -/
theorem distEuler_apply (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    distEuler m T φ = -T (∑ k, testCoordDeriv m k (testCoordMul m k φ)) := by
  rw [distEuler, LinearMap.sum_apply, LinearMap.sum_apply, map_sum, ← Finset.sum_neg_distrib]
  rfl

/-- `∑ₖ ∂ₖ(xₖφ) = mφ + Eφ`. -/
theorem coe_sum_testCoordDeriv_testCoordMul (φ : 𝓓(euclideanOpens m, ℝ)) :
    ⇑(∑ k, testCoordDeriv m k (testCoordMul m k φ)) = fun y => (m : ℝ) * φ y + eulerOp φ y := by
  funext y
  simp only [FunLike.coe_sum, Finset.sum_apply, coe_testCoordDeriv, coe_testCoordMul,
    coordDeriv_coord_mul φ.contDiff, ite_true, one_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, eulerOp]

/-! ### `δ` and its Laplacians -/

/-- **`⟨Δʲδ, φ⟩ = Δʲφ(0)`**. -/
theorem distLaplacian_iterate_delta_apply (j : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    (distLaplacian m)^[j] (deltaLinear m) φ = hessianTrace^[j] ⇑φ 0 := by
  rw [← coe_testLaplacian_iterate]
  induction j generalizing φ with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', distLaplacian_apply, ih, ← Function.iterate_succ_apply,
      Function.iterate_succ_apply']

theorem coe_testCoordDeriv_iterate (j : Fin m) (s : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    ⇑((testCoordDeriv m j)^[s] φ) = (coordDeriv j)^[s] ⇑φ := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', coe_testCoordDeriv, ih]

/-- `⟨∂ˢⱼT, φ⟩ = (−1)ˢ⟨T, ∂ˢⱼφ⟩`. -/
theorem distCoordDeriv_iterate_apply (j : Fin m) (s : ℕ) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ)
    (φ : 𝓓(euclideanOpens m, ℝ)) :
    (distCoordDeriv m j)^[s] T φ = (-1) ^ s * T ((testCoordDeriv m j)^[s] φ) := by
  induction s generalizing φ with
  | zero => simp
  | succ s ih =>
    rw [Function.iterate_succ_apply', distCoordDeriv_apply, ih, ← Function.iterate_succ_apply,
      pow_succ]
    ring

/-- **The cartesian derivatives of `δ`** [BSV17, §2, p. 2]: `⟨∂ˢⱼδ, φ⟩ = (−1)ˢ ∂ˢⱼφ(0)`. -/
theorem distCoordDeriv_iterate_delta_apply (j : Fin m) (s : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    (distCoordDeriv m j)^[s] (deltaLinear m) φ = (-1) ^ s * (coordDeriv j)^[s] ⇑φ 0 := by
  rw [distCoordDeriv_iterate_apply, ← coe_testCoordDeriv_iterate]
  rfl

/-- `r²φ = ∑ₖ xₖ(xₖφ)` on test functions. -/
theorem testNormSqMul_eq_sum (φ : 𝓓(euclideanOpens m, ℝ)) :
    testNormSqMul m φ = ∑ k, testCoordMul m k (testCoordMul m k φ) := by
  ext y
  rw [coe_testNormSqMul]
  simp [coe_testCoordMul, normSqMul]

/-- **`r²δ = 0`** [BSV17, proof of Proposition 1, p. 4]. -/
theorem distNormSqMul_delta : distNormSqMul m (deltaLinear m) = 0 := by
  ext φ
  change ⇑(testNormSqMul m φ) 0 = 0
  rw [coe_testNormSqMul]
  simp [normSqMul]

/-- **`r²∂ⱼδ = 0`** [BSV17, proof of Proposition 1, p. 4]. -/
theorem distNormSqMul_coordDeriv_delta (j : Fin m) :
    distNormSqMul m (distCoordDeriv m j (deltaLinear m)) = 0 := by
  ext φ
  rw [distNormSqMul_apply, distCoordDeriv_apply, LinearMap.zero_apply, neg_eq_zero]
  change ⇑(testCoordDeriv m j (testNormSqMul m φ)) 0 = 0
  rw [testNormSqMul_eq_sum, map_sum, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [coe_testCoordDeriv, coe_testCoordMul, coordDeriv_coord_mul (testCoordMul m k φ).contDiff]
  simp [coe_testCoordMul]

/-- **`E Δʲδ = −(m + 2j) Δʲδ`**: `Δʲδ` is homogeneous of degree `−m − 2j`. -/
theorem distEuler_laplacian_iterate_delta (j : ℕ) :
    distEuler m ((distLaplacian m)^[j] (deltaLinear m)) =
      (-((m : ℝ) + 2 * j)) • (distLaplacian m)^[j] (deltaLinear m) := by
  ext φ
  rw [distEuler_apply, distLaplacian_iterate_delta_apply, coe_sum_testCoordDeriv_testCoordMul,
    LinearMap.smul_apply, distLaplacian_iterate_delta_apply, smul_eq_mul]
  exact euler_hessianTrace_iterate_delta φ.contDiff j

/-- **`E δ = −mδ`** [BSV17, §§2–3]. -/
theorem distEuler_delta : distEuler m (deltaLinear m) = (-(m : ℝ)) • deltaLinear m := by
  simpa using distEuler_laplacian_iterate_delta (m := m) 0

/-- **`r² Δʲ⁺¹δ = 2(j + 1)(m + 2j) Δʲδ`**. -/
theorem distNormSqMul_laplacian_iterate_succ_delta (j : ℕ) :
    distNormSqMul m ((distLaplacian m)^[j + 1] (deltaLinear m)) =
      (2 * (j + 1 : ℕ) * ((m : ℝ) + 2 * j)) • (distLaplacian m)^[j] (deltaLinear m) := by
  ext φ
  rw [distNormSqMul_apply, distLaplacian_iterate_delta_apply, coe_testNormSqMul,
    LinearMap.smul_apply, distLaplacian_iterate_delta_apply, smul_eq_mul]
  exact hessianTrace_iterate_normSqMul_zero φ.contDiff j

/-- **`r^{2l} Δᵏδ = (2k)(2k − 2)⋯(2k − 2l + 2) (m + 2k − 2)(m + 2k − 4)⋯(m + 2k − 2l) Δᵏ⁻ˡδ`**
for `l ≤ k`, the iterate of `distNormSqMul_laplacian_iterate_succ_delta`. -/
theorem distNormSqMul_iterate_laplacian_iterate_delta {k l : ℕ} (hl : l ≤ k) :
    (distNormSqMul m)^[l] ((distLaplacian m)^[k] (deltaLinear m)) =
      ((∏ i ∈ Finset.range l, (2 * (k : ℝ) - 2 * i)) *
          ∏ i ∈ Finset.range l, ((m : ℝ) + 2 * k - 2 - 2 * i)) •
        (distLaplacian m)^[k - l] (deltaLinear m) := by
  induction l generalizing k with
  | zero => simp
  | succ l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [Function.iterate_succ_apply, distNormSqMul_laplacian_iterate_succ_delta,
      ← FunLike.coe_pow_eq_iterate, map_smul, FunLike.coe_pow_eq_iterate, ih (by omega), smul_smul,
      Finset.prod_range_succ', Finset.prod_range_succ', show k + 1 - (l + 1) = k - l by omega]
    congr 1
    have e₁ : ∀ i ∈ Finset.range l, (2 * ((k + 1 : ℕ) : ℝ) - 2 * ((i + 1 : ℕ) : ℝ)) =
        2 * (k : ℝ) - 2 * (i : ℝ) := fun i _ => by push_cast; ring
    have e₂ : ∀ i ∈ Finset.range l, ((m : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) - 2 - 2 * ((i + 1 : ℕ) : ℝ)) =
        (m : ℝ) + 2 * (k : ℝ) - 2 - 2 * (i : ℝ) := fun i _ => by push_cast; ring
    rw [Finset.prod_congr rfl e₁, Finset.prod_congr rfl e₂]
    push_cast
    ring

/-! ### `x ∂δ` -/

/-- **`xⱼ∂ₖδ = −δⱼₖδ`**. -/
theorem distCoordMul_distCoordDeriv_delta (j k : Fin m) :
    distCoordMul m j (distCoordDeriv m k (deltaLinear m)) =
      (-(if j = k then 1 else 0 : ℝ)) • deltaLinear m := by
  ext φ
  rw [distCoordMul_apply, distCoordDeriv_apply, LinearMap.smul_apply]
  change -(⇑(testCoordDeriv m k (testCoordMul m j φ)) 0) = _
  rw [coe_testCoordDeriv, coe_testCoordMul, coord_mul_coordDeriv_delta φ.contDiff, smul_eq_mul]
  ring_nf
  rfl

/-- **`xⱼδ = 0`**: the division problem `x S = −Eδ` determines `S` only up to multiples of `δ`. -/
theorem distCoordMul_delta (j : Fin m) : distCoordMul m j (deltaLinear m) = 0 := by
  ext φ
  change ⇑(testCoordMul m j φ) 0 = 0
  rw [coe_testCoordMul]
  simp

/-- **[BSV17, Proposition 2], the scalar part of `x ∂δ = −Eδ`**: with `x = ∑ⱼ eⱼxⱼ`,
`∂δ = ∑ₖ eₖ∂ₖδ` and `eⱼ² = −1`, `−∑ⱼ xⱼ∂ⱼδ = −Eδ`; the bivector parts `xⱼ∂ₖδ − xₖ∂ⱼδ`, `j ≠ k`,
vanish by `distCoordMul_distCoordDeriv_delta`. -/
theorem scalar_coordMul_coordDeriv_delta :
    -∑ j, distCoordMul m j (distCoordDeriv m j (deltaLinear m)) = -distEuler m (deltaLinear m) := by
  rw [distEuler_delta]
  simp only [distCoordMul_distCoordDeriv_delta, ite_true, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  ring_nf

/-- **[BSV17, Proposition 2], `∂δ` solves `x S = −Eδ`**: with `x = ∑ⱼ eⱼxⱼ`, `∂δ = ∑ₖ eₖ∂ₖδ`
and `eⱼeₖ + eₖeⱼ = −2δⱼₖ`, `x ∂δ = −∑ⱼ xⱼ∂ⱼδ + ∑_{j<k} eⱼeₖ(xⱼ∂ₖδ − xₖ∂ⱼδ)`: the scalar part is
`−Eδ`, the bivector parts vanish. -/
theorem coordMul_coordDeriv_delta_division :
    -∑ j, distCoordMul m j (distCoordDeriv m j (deltaLinear m)) = -distEuler m (deltaLinear m) ∧
      ∀ j k : Fin m, j ≠ k → distCoordMul m j (distCoordDeriv m k (deltaLinear m)) -
        distCoordMul m k (distCoordDeriv m j (deltaLinear m)) = 0 :=
  ⟨scalar_coordMul_coordDeriv_delta, fun j k hjk => by
    simp [distCoordMul_distCoordDeriv_delta, hjk, hjk.symm]⟩

/-! ### The relations of [BSV17, Proposition 1] -/

/-- **The relations determine the values**: for `T` homogeneous of degree `−m − 2j`, the
relations `B + A = −(m + 2j)B` (`r⁻¹∂_r(r∂_r)T = −(m + 2j) r⁻¹∂_r T`) and `ΔT = A + (m − 1)B`
(`Δ = ∂_r² + (m − 1)r⁻¹∂_r + r⁻²Δ*` with `Δ*T = 0`) force `A = (m + 2j + 1)/(2(j + 1)) ΔT` and
`B = −ΔT/(2(j + 1))`. -/
theorem radial_relations_unique (j : ℕ) {T A B : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ}
    (h₁ : B + A = (-((m : ℝ) + 2 * j)) • B) (h₂ : distLaplacian m T = A + ((m : ℝ) - 1) • B) :
    A = (((m : ℝ) + 2 * j + 1) / (2 * (j + 1))) • distLaplacian m T ∧
      B = (-(1 / (2 * ((j : ℝ) + 1)))) • distLaplacian m T := by
  have hj : (2 * ((j : ℝ) + 1)) ≠ 0 := by positivity
  have hA : A = (-((m : ℝ) + 2 * j + 1)) • B := by
    rw [← sub_eq_zero]
    calc A - (-((m : ℝ) + 2 * j + 1)) • B = B + A - (-((m : ℝ) + 2 * j)) • B := by module
      _ = 0 := by rw [h₁, sub_self]
  have h : (-(2 * ((j : ℝ) + 1))) • B = distLaplacian m T := by
    rw [h₂, hA]
    module
  have hB : B = (-(1 / (2 * ((j : ℝ) + 1)))) • distLaplacian m T := by
    rw [← h, smul_smul, show -(1 / (2 * ((j : ℝ) + 1))) * -(2 * ((j : ℝ) + 1)) = 1 by
      field_simp, one_smul]
  refine ⟨?_, hB⟩
  rw [hA, hB, smul_smul]
  congr 1
  field_simp

/-- **The values satisfy the relations**: on `T = Δʲδ`, `A = (m + 2j + 1)/(2(j + 1)) Δʲ⁺¹δ` and
`B = −Δʲ⁺¹δ/(2(j + 1))` satisfy `B + A = −(m + 2j)B`, `ΔT = A + (m − 1)B`, the division problems
`r²A = E(ET) − ET` and `r²B = ET`, and `ET = −(m + 2j)T`. -/
theorem radial_relations_laplacian_iterate_delta (j : ℕ) :
    (-(1 / (2 * ((j : ℝ) + 1)))) • (distLaplacian m)^[j + 1] (deltaLinear m) +
        (((m : ℝ) + 2 * j + 1) / (2 * (j + 1))) • (distLaplacian m)^[j + 1] (deltaLinear m) =
      (-((m : ℝ) + 2 * j)) •
        (-(1 / (2 * ((j : ℝ) + 1)))) • (distLaplacian m)^[j + 1] (deltaLinear m) ∧
    distLaplacian m ((distLaplacian m)^[j] (deltaLinear m)) =
      (((m : ℝ) + 2 * j + 1) / (2 * (j + 1))) • (distLaplacian m)^[j + 1] (deltaLinear m) +
        ((m : ℝ) - 1) • (-(1 / (2 * ((j : ℝ) + 1)))) • (distLaplacian m)^[j + 1] (deltaLinear m) ∧
    distNormSqMul m ((((m : ℝ) + 2 * j + 1) / (2 * (j + 1))) •
        (distLaplacian m)^[j + 1] (deltaLinear m)) =
      distEuler m (distEuler m ((distLaplacian m)^[j] (deltaLinear m))) -
        distEuler m ((distLaplacian m)^[j] (deltaLinear m)) ∧
    distNormSqMul m ((-(1 / (2 * ((j : ℝ) + 1)))) • (distLaplacian m)^[j + 1] (deltaLinear m)) =
      distEuler m ((distLaplacian m)^[j] (deltaLinear m)) ∧
    distEuler m ((distLaplacian m)^[j] (deltaLinear m)) =
      (-((m : ℝ) + 2 * j)) • (distLaplacian m)^[j] (deltaLinear m) := by
  have hj : (2 * ((j : ℝ) + 1)) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_, distEuler_laplacian_iterate_delta j⟩
  · rw [smul_smul, ← add_smul]
    congr 1
    field_simp
    ring
  · rw [← Function.iterate_succ_apply' (distLaplacian m), smul_smul, ← add_smul]
    nth_rw 1 [← one_smul ℝ ((distLaplacian m)^[j + 1] (deltaLinear m))]
    congr 1
    field_simp
    ring
  · rw [map_smul, distNormSqMul_laplacian_iterate_succ_delta, distEuler_laplacian_iterate_delta,
      map_smul, distEuler_laplacian_iterate_delta, smul_smul, smul_smul, ← sub_smul]
    congr 1
    push_cast
    field_simp
    ring
  · rw [map_smul, distNormSqMul_laplacian_iterate_succ_delta, distEuler_laplacian_iterate_delta,
      smul_smul]
    congr 1
    push_cast
    field_simp

/-- **[BSV17, Proposition 1], the relations determine the values**: distributions `A`, `B` with
`B + A = −mB` and `Δδ = A + (m − 1)B` are `A = ½(m + 1)Δδ` and `B = −½Δδ`. -/
theorem radialSecond_radialFirstOverR_delta_unique {A B : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ}
    (h₁ : B + A = (-(m : ℝ)) • B)
    (h₂ : distLaplacian m (deltaLinear m) = A + ((m : ℝ) - 1) • B) :
    A = (1 / 2 * ((m : ℝ) + 1)) • distLaplacian m (deltaLinear m) ∧
      B = (-(1 / 2 : ℝ)) • distLaplacian m (deltaLinear m) := by
  have h := radial_relations_unique (T := deltaLinear m) 0 (by simpa using h₁) h₂
  simp only [CharP.cast_eq_zero, mul_zero, add_zero, zero_add, mul_one] at h
  refine ⟨h.1.trans (by congr 1; ring), h.2⟩

/-- **[BSV17, Proposition 1], the values satisfy the relations**: `A = ½(m + 1)Δδ` and
`B = −½Δδ` satisfy `B + A = −mB`, `Δδ = A + (m − 1)B`, `r²A = m(m + 1)δ` and `r²B = −mδ`. -/
theorem radialSecond_radialFirstOverR_delta_relations :
    (-(1 / 2 : ℝ)) • distLaplacian m (deltaLinear m) +
        (1 / 2 * ((m : ℝ) + 1)) • distLaplacian m (deltaLinear m) =
      (-(m : ℝ)) • (-(1 / 2 : ℝ)) • distLaplacian m (deltaLinear m) ∧
    distLaplacian m (deltaLinear m) =
      (1 / 2 * ((m : ℝ) + 1)) • distLaplacian m (deltaLinear m) +
        ((m : ℝ) - 1) • (-(1 / 2 : ℝ)) • distLaplacian m (deltaLinear m) ∧
    distNormSqMul m ((1 / 2 * ((m : ℝ) + 1)) • distLaplacian m (deltaLinear m)) =
      ((m : ℝ) * (m + 1)) • deltaLinear m ∧
    distNormSqMul m ((-(1 / 2 : ℝ)) • distLaplacian m (deltaLinear m)) =
      (-(m : ℝ)) • deltaLinear m := by
  have h := distNormSqMul_laplacian_iterate_succ_delta (m := m) 0
  simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, Nat.cast_one,
    CharP.cast_eq_zero, mul_zero, add_zero, mul_one] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [smul_smul, ← add_smul]; congr 1; ring
  · rw [smul_smul, ← add_smul]
    nth_rw 1 [← one_smul ℝ (distLaplacian m (deltaLinear m))]
    congr 1; ring
  · rw [map_smul, h, smul_smul]; congr 1; ring
  · rw [map_smul, h, smul_smul]; congr 1; ring

/-- **[BSV17, Remark 1]**: `½(m + 1)Δδ + (m − 1)(−½Δδ) = Δδ`, as
`Δ = ∂_r² + (m − 1)r⁻¹∂_r + r⁻²Δ*` requires. -/
theorem radialSecond_add_radialFirstOverR_delta_dist :
    (1 / 2 * ((m : ℝ) + 1)) • distLaplacian m (deltaLinear m) +
        ((m : ℝ) - 1) • (-(1 / 2 : ℝ)) • distLaplacian m (deltaLinear m) =
      distLaplacian m (deltaLinear m) :=
  radialSecond_radialFirstOverR_delta_relations.2.1.symm

/-! ### Iterating the relations: [BSV17, Corollaries 1–2, Proposition 3 (i)] -/

/-- A sequence with `X₀ = δ` and `Xₖ₊₁ = aₖ ΔXₖ` is `Xₖ = (∏_{j<k} aⱼ) Δᵏδ`. -/
theorem eq_prod_smul_laplacian_iterate_delta {X : ℕ → 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ}
    {a : ℕ → ℝ} (h₀ : X 0 = deltaLinear m) (h : ∀ k, X (k + 1) = a k • distLaplacian m (X k))
    (k : ℕ) : X k = (∏ j ∈ Finset.range k, a j) • (distLaplacian m)^[k] (deltaLinear m) := by
  induction k with
  | zero => simpa using h₀
  | succ k ih =>
    rw [h, ih, map_smul, smul_smul, Function.iterate_succ_apply', Finset.prod_range_succ, mul_comm]

/-- `∏_{j<k} 2(j + 1) = 2ᵏ k!`. -/
theorem prod_two_mul_succ (k : ℕ) :
    ∏ j ∈ Finset.range k, (2 * ((j : ℝ) + 1)) = 2 ^ k * (k.factorial : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

/-- **[BSV17, Corollary 2], the iterated relations determine `(r⁻¹∂_r)ᵏδ`**: if `S₀ = δ` and, for
each `k`, `Sₖ₊₁ = r⁻¹∂_r Sₖ` and `Aₖ = ∂_r² Sₖ` satisfy the relations of Proposition 1 on
`Sₖ`, homogeneous of degree `−m − 2k`, then `Sₖ = (−1)ᵏ Δᵏδ/(2ᵏ k!)`. -/
theorem radialFirstOverR_pow_delta_unique {S A : ℕ → 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ}
    (h₀ : S 0 = deltaLinear m) (h₁ : ∀ k, S (k + 1) + A k = (-((m : ℝ) + 2 * k)) • S (k + 1))
    (h₂ : ∀ k, distLaplacian m (S k) = A k + ((m : ℝ) - 1) • S (k + 1)) (k : ℕ) :
    S k = ((-1) ^ k / (2 ^ k * (k.factorial : ℝ))) • (distLaplacian m)^[k] (deltaLinear m) := by
  rw [eq_prod_smul_laplacian_iterate_delta h₀ fun k => (radial_relations_unique k (h₁ k) (h₂ k)).2]
  congr 1
  rw [Finset.prod_neg, ← prod_two_mul_succ, Finset.prod_div_distrib, Finset.prod_const_one,
    Finset.card_range]
  ring

/-- **[BSV17, Corollary 2], the values satisfy the iterated relations**: `Sₖ = (−1)ᵏ Δᵏδ/(2ᵏ k!)`
satisfies `ESₖ = −(m + 2k)Sₖ`, the division problem `r²Sₖ₊₁ = ESₖ`, and with
`Aₖ = −(m + 2k + 1)Sₖ₊₁` the relations of Proposition 1 on `Sₖ`. -/
theorem radialFirstOverR_pow_delta_relations (k : ℕ) :
    distEuler m (((-1) ^ k / (2 ^ k * (k.factorial : ℝ))) • (distLaplacian m)^[k] (deltaLinear m)) =
      (-((m : ℝ) + 2 * k)) •
        ((-1) ^ k / (2 ^ k * (k.factorial : ℝ))) • (distLaplacian m)^[k] (deltaLinear m) ∧
    distNormSqMul m (((-1) ^ (k + 1) / (2 ^ (k + 1) * ((k + 1).factorial : ℝ))) •
        (distLaplacian m)^[k + 1] (deltaLinear m)) =
      distEuler m (((-1) ^ k / (2 ^ k * (k.factorial : ℝ))) • (distLaplacian m)^[k] (deltaLinear m)) ∧
    distLaplacian m (((-1) ^ k / (2 ^ k * (k.factorial : ℝ))) • (distLaplacian m)^[k] (deltaLinear m)) =
      (-((m : ℝ) + 2 * k + 1)) • ((-1) ^ (k + 1) / (2 ^ (k + 1) * ((k + 1).factorial : ℝ))) •
          (distLaplacian m)^[k + 1] (deltaLinear m) +
        ((m : ℝ) - 1) • ((-1) ^ (k + 1) / (2 ^ (k + 1) * ((k + 1).factorial : ℝ))) •
          (distLaplacian m)^[k + 1] (deltaLinear m) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [map_smul, distEuler_laplacian_iterate_delta, smul_comm]
  · rw [map_smul, map_smul, distNormSqMul_laplacian_iterate_succ_delta,
      distEuler_laplacian_iterate_delta, smul_smul, smul_smul, Nat.factorial_succ]
    congr 1
    push_cast
    field_simp
    ring
  · rw [map_smul, ← Function.iterate_succ_apply' (distLaplacian m), smul_smul, smul_smul,
      ← add_smul, Nat.factorial_succ]
    congr 1
    push_cast
    field_simp
    ring

/-- `∏_{j<k} (m + 2j + 1)/(2(j + 1)) = (m + 1)(m + 3)⋯(m + 2k − 1)/(2ᵏ k!)`. -/
theorem prod_radialSecond_coeff (k : ℕ) :
    ∏ j ∈ Finset.range k, (((m : ℝ) + 2 * j + 1) / (2 * (j + 1))) =
      1 / (2 ^ k * (k.factorial : ℝ)) * ∏ j ∈ Finset.range k, ((m : ℝ) + 2 * j + 1) := by
  rw [Finset.prod_div_distrib, prod_two_mul_succ, div_eq_mul_one_div, mul_comm]

/-- **The iterated relations determine `∂_r^{2k}δ`**: if `P₀ = δ` and, for each `k`,
`Pₖ₊₁ = ∂_r² Pₖ` and `Bₖ = r⁻¹∂_r Pₖ` satisfy the relations of Proposition 1 on `Pₖ`,
homogeneous of degree `−m − 2k`, then `Pₖ = (m + 1)(m + 3)⋯(m + 2k − 1)/(2ᵏ k!) Δᵏδ`. -/
theorem radialSecond_pow_delta_eq {P B : ℕ → 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ}
    (h₀ : P 0 = deltaLinear m) (h₁ : ∀ k, B k + P (k + 1) = (-((m : ℝ) + 2 * k)) • B k)
    (h₂ : ∀ k, distLaplacian m (P k) = P (k + 1) + ((m : ℝ) - 1) • B k) (k : ℕ) :
    P k = (1 / (2 ^ k * (k.factorial : ℝ)) * ∏ j ∈ Finset.range k, ((m : ℝ) + 2 * j + 1)) •
      (distLaplacian m)^[k] (deltaLinear m) := by
  rw [eq_prod_smul_laplacian_iterate_delta h₀ fun k => (radial_relations_unique k (h₁ k) (h₂ k)).1,
    prod_radialSecond_coeff]

/-- **[BSV17, Corollary 1], the scalar formula, the relations determine the values**: under the
iterated relations, `(−1)ᵏ ∂_r^{2k}δ = (m + 1)(m + 3)⋯(m + 2k − 1)/(2ᵏ k!) ∂^{2k}δ`, with
`∂^{2k}δ = (−1)ᵏ Δᵏδ`. -/
theorem radialSecond_pow_delta_unique {P B : ℕ → 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ}
    (h₀ : P 0 = deltaLinear m) (h₁ : ∀ k, B k + P (k + 1) = (-((m : ℝ) + 2 * k)) • B k)
    (h₂ : ∀ k, distLaplacian m (P k) = P (k + 1) + ((m : ℝ) - 1) • B k) (k : ℕ) :
    ((-1 : ℝ) ^ k) • P k =
      (1 / (2 ^ k * (k.factorial : ℝ)) * ∏ j ∈ Finset.range k, ((m : ℝ) + 2 * j + 1)) •
        ((-1 : ℝ) ^ k) • (distLaplacian m)^[k] (deltaLinear m) := by
  rw [radialSecond_pow_delta_eq h₀ h₁ h₂, smul_comm]

/-- **[BSV17, Corollary 1], the values satisfy the iterated relations**:
`Pₖ = (m + 1)(m + 3)⋯(m + 2k − 1)/(2ᵏ k!) Δᵏδ` satisfies `EPₖ = −(m + 2k)Pₖ`, the division problem
`r²Pₖ₊₁ = E(EPₖ) − EPₖ`, and with `Bₖ = −Pₖ₊₁/(m + 2k + 1)` the relations of Proposition 1
on `Pₖ`. -/
theorem radialSecond_pow_delta_relations (k : ℕ) :
    distEuler m ((1 / (2 ^ k * (k.factorial : ℝ)) *
        ∏ j ∈ Finset.range k, ((m : ℝ) + 2 * j + 1)) • (distLaplacian m)^[k] (deltaLinear m)) =
      (-((m : ℝ) + 2 * k)) • (1 / (2 ^ k * (k.factorial : ℝ)) *
        ∏ j ∈ Finset.range k, ((m : ℝ) + 2 * j + 1)) • (distLaplacian m)^[k] (deltaLinear m) ∧
    distNormSqMul m ((1 / (2 ^ (k + 1) * ((k + 1).factorial : ℝ)) *
        ∏ j ∈ Finset.range (k + 1), ((m : ℝ) + 2 * j + 1)) •
          (distLaplacian m)^[k + 1] (deltaLinear m)) =
      distEuler m (distEuler m ((1 / (2 ^ k * (k.factorial : ℝ)) *
          ∏ j ∈ Finset.range k, ((m : ℝ) + 2 * j + 1)) • (distLaplacian m)^[k] (deltaLinear m))) -
        distEuler m ((1 / (2 ^ k * (k.factorial : ℝ)) *
          ∏ j ∈ Finset.range k, ((m : ℝ) + 2 * j + 1)) • (distLaplacian m)^[k] (deltaLinear m)) ∧
    distLaplacian m ((1 / (2 ^ k * (k.factorial : ℝ)) *
        ∏ j ∈ Finset.range k, ((m : ℝ) + 2 * j + 1)) • (distLaplacian m)^[k] (deltaLinear m)) =
      (1 / (2 ^ (k + 1) * ((k + 1).factorial : ℝ)) *
          ∏ j ∈ Finset.range (k + 1), ((m : ℝ) + 2 * j + 1)) •
          (distLaplacian m)^[k + 1] (deltaLinear m) +
        ((m : ℝ) - 1) • (-(1 / ((m : ℝ) + 2 * k + 1))) •
          (1 / (2 ^ (k + 1) * ((k + 1).factorial : ℝ)) *
            ∏ j ∈ Finset.range (k + 1), ((m : ℝ) + 2 * j + 1)) •
            (distLaplacian m)^[k + 1] (deltaLinear m) := by
  have hm : ((m : ℝ) + 2 * k + 1) ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [map_smul, distEuler_laplacian_iterate_delta, smul_comm]
  · simp only [map_smul, distNormSqMul_laplacian_iterate_succ_delta,
      distEuler_laplacian_iterate_delta, smul_smul, ← sub_smul, Finset.prod_range_succ,
      Nat.factorial_succ]
    congr 1
    push_cast
    field_simp
    ring
  · rw [map_smul, ← Function.iterate_succ_apply' (distLaplacian m), smul_smul, smul_smul,
      ← add_smul, Finset.prod_range_succ, Nat.factorial_succ]
    congr 1
    push_cast
    field_simp
    ring

/-- `(2k)(2k − 2)⋯(2k − 2l + 2) · 2^{k−l}(k − l)! = 2ᵏ k!` for `l ≤ k`. -/
theorem prod_two_mul_sub_mul_two_pow_factorial {k l : ℕ} (hl : l ≤ k) :
    (∏ i ∈ Finset.range l, (2 * (k : ℝ) - 2 * i)) * (2 ^ (k - l) * ((k - l).factorial : ℝ)) =
      2 ^ k * (k.factorial : ℝ) := by
  induction l generalizing k with
  | zero => simp
  | succ l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have e : ∀ i ∈ Finset.range l, (2 * ((k + 1 : ℕ) : ℝ) - 2 * ((i + 1 : ℕ) : ℝ)) =
        2 * (k : ℝ) - 2 * (i : ℝ) := fun i _ => by push_cast; ring
    rw [Finset.prod_range_succ', Finset.prod_congr rfl e, show k + 1 - (l + 1) = k - l by omega,
      mul_comm _ (2 * ((k + 1 : ℕ) : ℝ) - _), mul_assoc, ih (by omega), Nat.factorial_succ]
    push_cast
    ring

/-- **The identity (i) before [BSV17, Proposition 3]**: for `l ≤ k`, with `x^{2l} = (−r²)ˡ` and
`∂^{2k} = (−Δ)ᵏ`, `x^{2l} ∂^{2k}δ = (2k)(2k − 2)⋯(2k − 2l + 2)(m + 2k − 2)(m + 2k − 4)⋯(m + 2k − 2l)
∂^{2k−2l}δ`. -/
theorem coordSq_pow_dirac_pow_delta {k l : ℕ} (hl : l ≤ k) :
    ((-1 : ℝ) ^ l) • (distNormSqMul m)^[l] (((-1 : ℝ) ^ k) • (distLaplacian m)^[k] (deltaLinear m)) =
      ((∏ i ∈ Finset.range l, (2 * (k : ℝ) - 2 * i)) *
          ∏ i ∈ Finset.range l, ((m : ℝ) + 2 * k - 2 - 2 * i)) •
        ((-1 : ℝ) ^ (k - l)) • (distLaplacian m)^[k - l] (deltaLinear m) := by
  rw [← FunLike.coe_pow_eq_iterate, map_smul, FunLike.coe_pow_eq_iterate,
    distNormSqMul_iterate_laplacian_iterate_delta hl, smul_smul, smul_smul, smul_smul]
  congr 1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hs : (-1 : ℝ) ^ l * (-1) ^ (l + n) = (-1) ^ n := by
    rw [← pow_add, show l + (l + n) = 2 * l + n by ring, pow_add, pow_mul, neg_one_sq, one_pow,
      one_mul]
  rw [Nat.add_sub_cancel_left]
  linear_combination ((∏ i ∈ Finset.range l, (2 * ((l + n : ℕ) : ℝ) - 2 * i)) *
    ∏ i ∈ Finset.range l, ((m : ℝ) + 2 * ((l + n : ℕ) : ℝ) - 2 - 2 * i)) * hs

/-! ### The identities (ii)–(iv) before [BSV17, Proposition 3] -/

/-- `∂ⱼΔφ = Δ∂ⱼφ` on test functions. -/
theorem testCoordDeriv_testLaplacian (j : Fin m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    testCoordDeriv m j (testLaplacian m φ) = testLaplacian m (testCoordDeriv m j φ) := by
  ext y
  rw [coe_testCoordDeriv, coe_testLaplacian, coe_testLaplacian, coe_testCoordDeriv,
    coordDeriv_hessianTrace φ.contDiff]

/-- `∂ᵢ∂ⱼφ = ∂ⱼ∂ᵢφ` on test functions. -/
theorem testCoordDeriv_comm (i j : Fin m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    testCoordDeriv m i (testCoordDeriv m j φ) = testCoordDeriv m j (testCoordDeriv m i φ) := by
  ext y
  rw [coe_testCoordDeriv, coe_testCoordDeriv, coe_testCoordDeriv, coe_testCoordDeriv,
    coordDeriv_comm φ.contDiff]

/-- `Δ(xⱼφ) = xⱼΔφ + 2∂ⱼφ` on test functions. -/
theorem testLaplacian_testCoordMul (j : Fin m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    testLaplacian m (testCoordMul m j φ) =
      testCoordMul m j (testLaplacian m φ) + (2 : ℝ) • testCoordDeriv m j φ := by
  ext y
  have h := congrFun (hessianTrace_coord_mul φ.contDiff j) y
  simp only [coe_testLaplacian, coe_testCoordMul] at h ⊢
  rw [h]
  simp [coe_testCoordMul, coe_testLaplacian, coe_testCoordDeriv]

/-- `∂ⱼ(xᵢφ) = xᵢ∂ⱼφ + δᵢⱼφ` on test functions. -/
theorem testCoordDeriv_testCoordMul (i j : Fin m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    testCoordDeriv m j (testCoordMul m i φ) =
      testCoordMul m i (testCoordDeriv m j φ) + if i = j then φ else 0 := by
  ext y
  have h := congrFun (coordDeriv_coord_mul φ.contDiff j i) y
  rw [coe_testCoordDeriv, coe_testCoordMul, h]
  by_cases hij : i = j <;> simp [hij, coe_testCoordMul, coe_testCoordDeriv, add_comm]

/-- `∂ⱼ(r²φ) = r²∂ⱼφ + 2xⱼφ` on test functions. -/
theorem testCoordDeriv_testNormSqMul (j : Fin m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    testCoordDeriv m j (testNormSqMul m φ) =
      testNormSqMul m (testCoordDeriv m j φ) + (2 : ℝ) • testCoordMul m j φ := by
  have hs : ∀ ψ : 𝓓(euclideanOpens m, ℝ),
      ∑ x, testCoordMul m x (if x = j then ψ else 0) = testCoordMul m j ψ := fun ψ => by
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [testNormSqMul_eq_sum, testNormSqMul_eq_sum, map_sum]
  simp only [testCoordDeriv_testCoordMul, map_add, Finset.sum_add_distrib]
  simp [hs, Finset.sum_ite_eq', two_smul, add_assoc]

/-- `Δ∂ⱼT = ∂ⱼΔT`. -/
theorem distLaplacian_distCoordDeriv (j : Fin m) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) :
    distLaplacian m (distCoordDeriv m j T) = distCoordDeriv m j (distLaplacian m T) := by
  ext φ
  rw [distLaplacian_apply, distCoordDeriv_apply, distCoordDeriv_apply, distLaplacian_apply,
    testCoordDeriv_testLaplacian]

/-- `Δⁿ∂ⱼT = ∂ⱼΔⁿT`. -/
theorem distLaplacian_iterate_distCoordDeriv (j : Fin m) (n : ℕ)
    (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) :
    (distLaplacian m)^[n] (distCoordDeriv m j T) = distCoordDeriv m j ((distLaplacian m)^[n] T) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, distLaplacian_distCoordDeriv, Function.iterate_succ_apply']

/-- `∂ᵢ∂ⱼT = ∂ⱼ∂ᵢT`. -/
theorem distCoordDeriv_comm (i j : Fin m) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) :
    distCoordDeriv m i (distCoordDeriv m j T) = distCoordDeriv m j (distCoordDeriv m i T) := by
  ext φ
  simp only [distCoordDeriv_apply, neg_neg, testCoordDeriv_comm j i φ]

/-- `xⱼΔT = Δ(xⱼT) − 2∂ⱼT`. -/
theorem distCoordMul_distLaplacian (j : Fin m) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) :
    distCoordMul m j (distLaplacian m T) =
      distLaplacian m (distCoordMul m j T) - (2 : ℝ) • distCoordDeriv m j T := by
  ext φ
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, distCoordMul_apply, distLaplacian_apply,
    distCoordDeriv_apply, testLaplacian_testCoordMul, map_add, map_smul, smul_eq_mul]
  ring

/-- `r²∂ⱼT = ∂ⱼ(r²T) − 2xⱼT`. -/
theorem distNormSqMul_distCoordDeriv (j : Fin m) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) :
    distNormSqMul m (distCoordDeriv m j T) =
      distCoordDeriv m j (distNormSqMul m T) - (2 : ℝ) • distCoordMul m j T := by
  ext φ
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, distNormSqMul_apply, distCoordDeriv_apply,
    distCoordMul_apply, testCoordDeriv_testNormSqMul, map_add, map_smul, smul_eq_mul]
  ring

/-- `xᵢ∂ⱼT = ∂ⱼ(xᵢT)` for `i ≠ j`. -/
theorem distCoordMul_distCoordDeriv_of_ne {i j : Fin m} (hij : i ≠ j)
    (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) :
    distCoordMul m i (distCoordDeriv m j T) = distCoordDeriv m j (distCoordMul m i T) := by
  ext φ
  simp only [distCoordMul_apply, distCoordDeriv_apply, testCoordDeriv_testCoordMul, hij,
    ↓reduceIte, add_zero]

/-- `xⱼΔᵏ⁺¹T = Δᵏ⁺¹(xⱼT) − 2(k + 1)Δᵏ∂ⱼT`. -/
theorem distCoordMul_laplacian_iterate_succ (j : Fin m) (k : ℕ)
    (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) :
    distCoordMul m j ((distLaplacian m)^[k + 1] T) =
      (distLaplacian m)^[k + 1] (distCoordMul m j T) -
        (2 * ((k + 1 : ℕ) : ℝ)) • (distLaplacian m)^[k] (distCoordDeriv m j T) := by
  induction k with
  | zero => simpa using distCoordMul_distLaplacian j T
  | succ k ih =>
    rw [Function.iterate_succ_apply' (distLaplacian m) (k + 1), distCoordMul_distLaplacian, ih,
      map_sub, map_smul, ← Function.iterate_succ_apply' (distLaplacian m) k (distCoordDeriv m j T),
      ← distLaplacian_iterate_distCoordDeriv j (k + 1) T,
      ← Function.iterate_succ_apply' (distLaplacian m) (k + 1) (distCoordMul m j T)]
    push_cast
    module

/-- **`xⱼΔᵏ⁺¹δ = −2(k + 1)Δᵏ∂ⱼδ`**. -/
theorem distCoordMul_laplacian_iterate_succ_delta (j : Fin m) (k : ℕ) :
    distCoordMul m j ((distLaplacian m)^[k + 1] (deltaLinear m)) =
      (-(2 * ((k + 1 : ℕ) : ℝ))) • (distLaplacian m)^[k] (distCoordDeriv m j (deltaLinear m)) := by
  rw [distCoordMul_laplacian_iterate_succ, distCoordMul_delta, ← FunLike.coe_pow_eq_iterate,
      map_zero,
    zero_sub]
  module

/-- **`r²Δᵏ⁺¹∂ⱼδ = 2(k + 1)(m + 2k + 2)Δᵏ∂ⱼδ`**. -/
theorem distNormSqMul_laplacian_iterate_succ_coordDeriv_delta (j : Fin m) (k : ℕ) :
    distNormSqMul m ((distLaplacian m)^[k + 1] (distCoordDeriv m j (deltaLinear m))) =
      (2 * ((k + 1 : ℕ) : ℝ) * ((m : ℝ) + 2 * ((k + 1 : ℕ) : ℝ))) •
        (distLaplacian m)^[k] (distCoordDeriv m j (deltaLinear m)) := by
  rw [distLaplacian_iterate_distCoordDeriv, distNormSqMul_distCoordDeriv,
    distNormSqMul_laplacian_iterate_succ_delta, map_smul, distCoordMul_laplacian_iterate_succ_delta,
    ← distLaplacian_iterate_distCoordDeriv, smul_smul]
  push_cast
  module

/-- **`r^{2l}Δᵏ∂ⱼδ = (2k)(2k − 2)⋯(2k − 2l + 2)(m + 2k)(m + 2k − 2)⋯(m + 2k − 2l + 2)Δᵏ⁻ˡ∂ⱼδ`**
for `l ≤ k + 1`; at `l = k + 1` both sides vanish. -/
theorem distNormSqMul_iterate_laplacian_iterate_coordDeriv_delta (j : Fin m) {k l : ℕ}
    (hl : l ≤ k + 1) :
    (distNormSqMul m)^[l] ((distLaplacian m)^[k] (distCoordDeriv m j (deltaLinear m))) =
      ((∏ i ∈ Finset.range l, (2 * (k : ℝ) - 2 * i)) *
          ∏ i ∈ Finset.range l, ((m : ℝ) + 2 * k - 2 * i)) •
        (distLaplacian m)^[k - l] (distCoordDeriv m j (deltaLinear m)) := by
  induction l generalizing k with
  | zero => simp
  | succ l ih =>
    rw [Function.iterate_succ_apply]
    cases k with
    | zero =>
      rw [Function.iterate_zero_apply, distNormSqMul_coordDeriv_delta, ← FunLike.coe_pow_eq_iterate,
        map_zero, Finset.prod_range_succ']
      simp
    | succ k =>
      rw [distNormSqMul_laplacian_iterate_succ_coordDeriv_delta, ← FunLike.coe_pow_eq_iterate,
          map_smul,
        FunLike.coe_pow_eq_iterate, ih (by omega), smul_smul, Finset.prod_range_succ',
        Finset.prod_range_succ', show k + 1 - (l + 1) = k - l by omega]
      congr 1
      have e₁ : ∀ i ∈ Finset.range l, (2 * ((k + 1 : ℕ) : ℝ) - 2 * ((i + 1 : ℕ) : ℝ)) =
          2 * (k : ℝ) - 2 * (i : ℝ) := fun i _ => by push_cast; ring
      have e₂ : ∀ i ∈ Finset.range l, ((m : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) - 2 * ((i + 1 : ℕ) : ℝ)) =
          (m : ℝ) + 2 * (k : ℝ) - 2 * (i : ℝ) := fun i _ => by push_cast; ring
      rw [Finset.prod_congr rfl e₁, Finset.prod_congr rfl e₂]
      push_cast
      ring

/-- **The identity (iii) before [BSV17, Proposition 3]**: for `l ≤ k`, with `x^{2l} = (−r²)ˡ` and
`∂^{2k+1}δ = ∑ⱼ eⱼ(−1)ᵏΔᵏ∂ⱼδ`, in the components `j`:
`x^{2l} ∂^{2k+1}δ = (2k)(2k − 2)⋯(2k − 2l + 2)(m + 2k)(m + 2k − 2)⋯(m + 2k − 2l + 2) ∂^{2k−2l+1}δ`. -/
theorem coordSq_pow_dirac_pow_coordDeriv_delta {k l : ℕ} (hl : l ≤ k) (j : Fin m) :
    ((-1 : ℝ) ^ l) • (distNormSqMul m)^[l]
        (((-1 : ℝ) ^ k) • (distLaplacian m)^[k] (distCoordDeriv m j (deltaLinear m))) =
      ((∏ i ∈ Finset.range l, (2 * (k : ℝ) - 2 * i)) *
          ∏ i ∈ Finset.range l, ((m : ℝ) + 2 * k - 2 * i)) •
        ((-1 : ℝ) ^ (k - l)) • (distLaplacian m)^[k - l] (distCoordDeriv m j (deltaLinear m)) := by
  rw [← FunLike.coe_pow_eq_iterate, map_smul, FunLike.coe_pow_eq_iterate,
    distNormSqMul_iterate_laplacian_iterate_coordDeriv_delta j (by omega : l ≤ k + 1), smul_smul,
    smul_smul, smul_smul]
  congr 1
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hs : (-1 : ℝ) ^ l * (-1) ^ (l + n) = (-1) ^ n := by
    rw [← pow_add, show l + (l + n) = 2 * l + n by ring, pow_add, pow_mul, neg_one_sq, one_pow,
      one_mul]
  rw [Nat.add_sub_cancel_left]
  linear_combination ((∏ i ∈ Finset.range l, (2 * ((l + n : ℕ) : ℝ) - 2 * i)) *
    ∏ i ∈ Finset.range l, ((m : ℝ) + 2 * ((l + n : ℕ) : ℝ) - 2 * i)) * hs

/-- **The identity (ii) before [BSV17, Proposition 3]**: for `l ≤ k`, with `x^{2l+1} =
(−r²)ˡ x` and `∂^{2k}δ = (−1)ᵏΔᵏδ`, in the components `j`: `x^{2l+1} ∂^{2k}δ =
(2k)(2k − 2)⋯(2k − 2l)(m + 2k − 2)(m + 2k − 4)⋯(m + 2k − 2l) ∂^{2k−2l−1}δ`; at `k = l` both sides
vanish. -/
theorem coordSq_pow_coordMul_dirac_pow_delta {k l : ℕ} (hl : l ≤ k) (j : Fin m) :
    ((-1 : ℝ) ^ l) • (distNormSqMul m)^[l]
        (distCoordMul m j (((-1 : ℝ) ^ k) • (distLaplacian m)^[k] (deltaLinear m))) =
      ((∏ i ∈ Finset.range (l + 1), (2 * (k : ℝ) - 2 * i)) *
          ∏ i ∈ Finset.range l, ((m : ℝ) + 2 * k - 2 - 2 * i)) •
        ((-1 : ℝ) ^ (k - l - 1)) •
          (distLaplacian m)^[k - l - 1] (distCoordDeriv m j (deltaLinear m)) := by
  rw [map_smul]
  cases k with
  | zero =>
    obtain rfl : l = 0 := by omega
    simp [distCoordMul_delta]
  | succ k =>
    rw [distCoordMul_laplacian_iterate_succ_delta, smul_smul, ← FunLike.coe_pow_eq_iterate,
      map_smul, FunLike.coe_pow_eq_iterate,
      distNormSqMul_iterate_laplacian_iterate_coordDeriv_delta j hl, smul_smul, smul_smul,
      smul_smul, show k + 1 - l - 1 = k - l by omega, Finset.prod_range_succ']
    congr 1
    have e₁ : ∀ i ∈ Finset.range l, (2 * ((k + 1 : ℕ) : ℝ) - 2 * ((i + 1 : ℕ) : ℝ)) =
        2 * (k : ℝ) - 2 * (i : ℝ) := fun i _ => by push_cast; ring
    have e₂ : ∀ i ∈ Finset.range l, ((m : ℝ) + 2 * ((k + 1 : ℕ) : ℝ) - 2 - 2 * (i : ℝ)) =
        (m : ℝ) + 2 * (k : ℝ) - 2 * (i : ℝ) := fun i _ => by push_cast; ring
    rw [Finset.prod_congr rfl e₁, Finset.prod_congr rfl e₂]
    set A := ∏ i ∈ Finset.range l, (2 * (k : ℝ) - 2 * i)
    set B := ∏ i ∈ Finset.range l, ((m : ℝ) + 2 * k - 2 * i)
    by_cases h : l ≤ k
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
      have hs : (-1 : ℝ) ^ l * (-1) ^ (l + n + 1) * -1 = (-1) ^ n := by
        rw [show l + n + 1 = 2 * l + n + 1 - l by omega]
        rw [← pow_add, show l + (2 * l + n + 1 - l) = 2 * l + (n + 1) by omega, pow_add, pow_mul,
          neg_one_sq, one_pow, one_mul, pow_succ]
        ring
      rw [Nat.add_sub_cancel_left]
      push_cast
      linear_combination (2 * ((l : ℝ) + n) + 2) * A * B * hs
    · have hA : A = 0 := Finset.prod_eq_zero (i := k) (Finset.mem_range.mpr (by omega)) (by ring)
      rw [hA]
      ring

/-- `E T = ∑ⱼ xⱼ∂ⱼT`. -/
theorem distEuler_eq_sum (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) :
    distEuler m T = ∑ j, distCoordMul m j (distCoordDeriv m j T) := by
  rw [distEuler, LinearMap.sum_apply]
  rfl

/-- **The identity (iv) before [BSV17, Proposition 3]**: for `l ≤ k`, with `x^{2l+1} = (−r²)ˡ x`
and `∂^{2k+1}δ = ∑ⱼ eⱼ(−1)ᵏΔᵏ∂ⱼδ`: `x^{2l+1} ∂^{2k+1}δ = (2k)(2k − 2)⋯(2k − 2l + 2)
(m + 2k)(m + 2k − 2)⋯(m + 2k − 2l) ∂^{2k−2l}δ`, the scalar part `−∑ⱼ xⱼ(∂^{2k+1}δ)ⱼ`, while the
bivector parts `xᵢ(∂^{2k+1}δ)ⱼ − xⱼ(∂^{2k+1}δ)ᵢ` vanish. -/
theorem coordSq_pow_coordMul_dirac_pow_coordDeriv_delta {k l : ℕ} (hl : l ≤ k) :
    ((-1 : ℝ) ^ l) • (distNormSqMul m)^[l] (-∑ j, distCoordMul m j
        (((-1 : ℝ) ^ k) • (distLaplacian m)^[k] (distCoordDeriv m j (deltaLinear m)))) =
      ((∏ i ∈ Finset.range l, (2 * (k : ℝ) - 2 * i)) *
          ∏ i ∈ Finset.range (l + 1), ((m : ℝ) + 2 * k - 2 * i)) •
        ((-1 : ℝ) ^ (k - l)) • (distLaplacian m)^[k - l] (deltaLinear m) ∧
    ∀ i j : Fin m, i ≠ j →
      (distNormSqMul m)^[l] (distCoordMul m i ((distLaplacian m)^[k] (distCoordDeriv m j (deltaLinear m))) -
        distCoordMul m j ((distLaplacian m)^[k] (distCoordDeriv m i (deltaLinear m)))) = 0 := by
  refine ⟨?_, fun i j hij => ?_⟩
  · have hsum : -∑ j, distCoordMul m j
        (((-1 : ℝ) ^ k) • (distLaplacian m)^[k] (distCoordDeriv m j (deltaLinear m))) =
        (((-1 : ℝ) ^ k) * ((m : ℝ) + 2 * k)) • (distLaplacian m)^[k] (deltaLinear m) := by
      simp_rw [map_smul, distLaplacian_iterate_distCoordDeriv]
      rw [← Finset.smul_sum, ← distEuler_eq_sum, distEuler_laplacian_iterate_delta, smul_smul,
        ← neg_smul]
      congr 1
      ring
    rw [hsum, ← FunLike.coe_pow_eq_iterate, map_smul, FunLike.coe_pow_eq_iterate,
      distNormSqMul_iterate_laplacian_iterate_delta hl, smul_smul, smul_smul, smul_smul,
      Finset.prod_range_succ']
    congr 1
    have e : ∀ i ∈ Finset.range l, ((m : ℝ) + 2 * k - 2 * ((i + 1 : ℕ) : ℝ)) =
        (m : ℝ) + 2 * k - 2 - 2 * (i : ℝ) := fun i _ => by push_cast; ring
    rw [Finset.prod_congr rfl e]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hl
    have hs : (-1 : ℝ) ^ l * (-1) ^ (l + n) = (-1) ^ n := by
      rw [← pow_add, show l + (l + n) = 2 * l + n by ring, pow_add, pow_mul, neg_one_sq, one_pow,
        one_mul]
    rw [Nat.add_sub_cancel_left]
    linear_combination ((∏ i ∈ Finset.range l, (2 * ((l + n : ℕ) : ℝ) - 2 * i)) *
      ∏ i ∈ Finset.range l, ((m : ℝ) + 2 * ((l + n : ℕ) : ℝ) - 2 - 2 * i)) *
        ((m : ℝ) + 2 * ((l + n : ℕ) : ℝ)) * hs
  · have h0 : distCoordMul m i ((distLaplacian m)^[k] (distCoordDeriv m j (deltaLinear m))) -
        distCoordMul m j ((distLaplacian m)^[k] (distCoordDeriv m i (deltaLinear m))) = 0 := by
      cases k with
      | zero => exact coordMul_coordDeriv_delta_division.2 i j hij
      | succ k =>
        rw [distLaplacian_iterate_distCoordDeriv, distLaplacian_iterate_distCoordDeriv,
          distCoordMul_distCoordDeriv_of_ne hij, distCoordMul_distCoordDeriv_of_ne hij.symm,
          distCoordMul_laplacian_iterate_succ_delta, distCoordMul_laplacian_iterate_succ_delta,
          map_smul, map_smul, ← distLaplacian_iterate_distCoordDeriv,
          ← distLaplacian_iterate_distCoordDeriv, distCoordDeriv_comm j i, sub_self]
    rw [h0, ← FunLike.coe_pow_eq_iterate, map_zero]

/-- **[BSV17, Proposition 3 (i)]**: under the iterated relations of Corollary 1, for `l ≤ k`,
`r^{2l} ∂_r^{2k}δ = (−1)^{k+l} (m + 1)(m + 3)⋯(m + 2k − 1)(m + 2k − 2)(m + 2k − 4)⋯(m + 2k − 2l)
∂^{2k−2l}δ/(2^{k−l}(k − l)!)`, with `∂^{2k−2l}δ = (−1)^{k−l} Δ^{k−l}δ`. -/
theorem normSq_pow_radialSecond_pow_delta {P B : ℕ → 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ}
    (h₀ : P 0 = deltaLinear m) (h₁ : ∀ k, B k + P (k + 1) = (-((m : ℝ) + 2 * k)) • B k)
    (h₂ : ∀ k, distLaplacian m (P k) = P (k + 1) + ((m : ℝ) - 1) • B k) {k l : ℕ} (hl : l ≤ k) :
    (distNormSqMul m)^[l] (P k) =
      ((-1 : ℝ) ^ (k + l) * (1 / (2 ^ (k - l) * ((k - l).factorial : ℝ))) *
          (∏ j ∈ Finset.range k, ((m : ℝ) + 2 * j + 1)) *
          ∏ i ∈ Finset.range l, ((m : ℝ) + 2 * k - 2 - 2 * i)) •
        ((-1 : ℝ) ^ (k - l)) • (distLaplacian m)^[k - l] (deltaLinear m) := by
  have hf := prod_two_mul_sub_mul_two_pow_factorial (k := k) hl
  rw [radialSecond_pow_delta_eq h₀ h₁ h₂, ← FunLike.coe_pow_eq_iterate, map_smul,
      FunLike.coe_pow_eq_iterate,
    distNormSqMul_iterate_laplacian_iterate_delta hl, smul_smul, smul_smul]
  congr 1
  have hs : (-1 : ℝ) ^ (k + l) * (-1) ^ (k - l) = 1 := by
    rw [← pow_add, show k + l + (k - l) = 2 * k by omega, pow_mul]; simp
  have hQ : ∏ i ∈ Finset.range l, (2 * (k : ℝ) - 2 * i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => by
      have : (i : ℝ) < k := by exact_mod_cast lt_of_lt_of_le (Finset.mem_range.mp hi) hl
      linarith
  have h2 : (2 : ℝ) ^ (k - l) * ((k - l).factorial : ℝ) ≠ 0 := by positivity
  set Q := ∏ i ∈ Finset.range l, (2 * (k : ℝ) - 2 * i)
  set P₁ := ∏ j ∈ Finset.range k, ((m : ℝ) + 2 * j + 1)
  set P₂ := ∏ i ∈ Finset.range l, ((m : ℝ) + 2 * k - 2 - 2 * i)
  set D := (2 : ℝ) ^ (k - l) * ((k - l).factorial : ℝ)
  have e : (-1 : ℝ) ^ (k + l) * (1 / D) * P₁ * P₂ * (-1) ^ (k - l) =
      ((-1 : ℝ) ^ (k + l) * (-1) ^ (k - l)) * (1 / D * P₁ * P₂) := by ring
  rw [← hf, e, hs, one_mul]
  field_simp

end ClassicalAnalysis
