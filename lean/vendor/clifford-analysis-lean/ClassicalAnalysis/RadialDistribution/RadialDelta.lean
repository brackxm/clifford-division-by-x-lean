/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.HessianTraceCoordMul

/-!
# The radial actions on `δ`

[BSV17, §3, Propositions 1–2, Corollaries 1–2] (plan item 10, `F4`). The operators `∂_r²`, `r⁻¹∂_r`
and `ω∂_r` are not cartesian with smooth coefficients, and on a distribution they are defined
through division problems [Bra18, Definition 1, Proposition 4]: `(ω∂_r)T` solves `x S = −E T`,
`∂_r² T` solves `r² S = E(E − 1) T` and `r⁻¹∂_r T` solves `r² S = E T`, `E = ∑ₖ xₖ∂ₖ` the Euler
operator. [BSV17] identifies the solutions on `δ`: `(ω∂_r)δ = ∂δ`, `(∂_r²)δ = ½(m + 1)Δδ`,
`(r⁻¹∂_r)δ = −½Δδ`, and `(r⁻¹∂_r)ᵏδ = (−1)ᵏ Δᵏδ/(2ᵏ k!)`. This file proves that these distributions
solve the division problems, on smooth test functions `φ` on `ℝ^m`, with `⟨Δʲδ, φ⟩ = Δʲφ(0)`,
`⟨∂ₖδ, φ⟩ = −∂ₖφ(0)`, `⟨xₖ T, φ⟩ = ⟨T, xₖ φ⟩` and `⟨E T, φ⟩ = −⟨T, mφ + Eφ⟩`:

* `eulerOp`, `eulerOp_zero` — `Eφ = ∑ₖ xₖ ∂ₖφ`, which vanishes at `0`;
* `hessianTrace_iterate_eulerOp_zero` — `Δʲ(Eφ)(0) = 2j Δʲφ(0)`, so
  **`E Δʲδ = −(m + 2j) Δʲδ`** (`euler_hessianTrace_iterate_delta`), `δ` homogeneous of degree `−m`;
* `hessianTrace_iterate_normSq_mul_zero` — **`r² Δʲ⁺¹δ = 2(j + 1)(m + 2j) Δʲδ`**:
  `Δʲ⁺¹(r²φ)(0) = 2(j + 1)(m + 2j) Δʲφ(0)`;
* `coord_mul_coordDeriv_delta` — `xⱼ ∂ₖδ = −δⱼₖ δ`, so `x ∂δ = m δ = −Eδ`: **`∂δ` solves the
  division problem of `(ω∂_r)δ`** [BSV17, Proposition 2];
* `normSq_mul_radialSecond_delta`, `normSq_mul_radialFirstOverR_delta`,
  `radialSecond_add_radialFirstOverR_delta` — **[BSV17, Proposition 1]**: `½(m + 1)Δδ` solves
  `r² S = E(E − 1)δ`, `−½Δδ` solves `r² S = Eδ`, and they add up to `Δδ` as
  `Δ = ∂_r² + (m − 1) r⁻¹∂_r + r⁻²Δ*` with `Δ*δ = 0` requires;
* `normSq_mul_radialFirstOverR_pow_delta` — **[BSV17, Corollary 2]**: `Sₖ = (−1)ᵏ Δᵏδ/(2ᵏ k!)`
  solves `r² Sₖ₊₁ = E Sₖ`, `S₀ = δ`.

The division problems determine their solutions only up to distributions supported at `0` that
`r²` (or `x`) annihilates; [BSV17] fixes them by the decomposition of `Δ` in spherical coordinates,
which is the last identity of Proposition 1 here. That no other choice is consistent with the
source's relations is proved in `ClassicalAnalysis/RadialDistribution/RadialDeltaRelations.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped ContDiff

namespace ClassicalAnalysis

variable {m : ℕ} {φ : EuclideanPoint m → ℝ}

/-- The Euler operator `Eφ = ∑ₖ xₖ ∂ₖφ`. -/
def eulerOp (φ : EuclideanPoint m → ℝ) (y : EuclideanPoint m) : ℝ :=
  ∑ k, y k * coordDeriv k φ y

@[simp] theorem eulerOp_zero (φ : EuclideanPoint m → ℝ) : eulerOp φ 0 = 0 := by
  simp [eulerOp]

/-- `|y|² φ(y) = ∑ₖ yₖ (yₖ φ(y))`. -/
def normSqMul (φ : EuclideanPoint m → ℝ) (y : EuclideanPoint m) : ℝ :=
  ∑ k, y k * (y k * φ y)

theorem hessianTrace_zero_fun : hessianTrace (fun _ : EuclideanPoint m => (0 : ℝ)) = fun _ => 0 := by
  funext y
  simp [hessianTrace, iteratedFDeriv_fun_zero]

theorem hessianTrace_const_mul {g : EuclideanPoint m → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ) :
    hessianTrace (fun y => c * g y) = fun y => c * hessianTrace g y := by
  have h := hessianTrace_add_const_mul (f := fun _ => (0 : ℝ)) contDiff_const hg c
  simp only [zero_add, hessianTrace_zero_fun] at h
  exact h

theorem hessianTrace_iterate_const_mul {g : EuclideanPoint m → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ)
    (j : ℕ) : hessianTrace^[j] (fun y => c * g y) = fun y => c * hessianTrace^[j] g y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, hessianTrace_const_mul (contDiff_hessianTrace_iterate hg j)]
    funext y
    rw [Function.iterate_succ_apply']

/-- `Δ` of a finite sum. -/
theorem hessianTrace_sum {ι : Type*} (I : Finset ι) {f : ι → EuclideanPoint m → ℝ}
    (hf : ∀ i ∈ I, ContDiff ℝ ∞ (f i)) :
    hessianTrace (fun y => ∑ i ∈ I, f i y) = fun y => ∑ i ∈ I, hessianTrace (f i) y := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact hessianTrace_zero_fun
  | insert a I ha ih =>
    have hs : ContDiff ℝ ∞ (fun y => ∑ i ∈ I, f i y) :=
      ContDiff.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    have h := hessianTrace_add_const_mul (hf a (Finset.mem_insert_self a I)) hs 1
    simp only [one_mul] at h
    rw [h, ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- `Δʲ` of a finite sum. -/
theorem hessianTrace_iterate_sum {ι : Type*} (I : Finset ι) {f : ι → EuclideanPoint m → ℝ}
    (hf : ∀ i ∈ I, ContDiff ℝ ∞ (f i)) (j : ℕ) :
    hessianTrace^[j] (fun y => ∑ i ∈ I, f i y) = fun y => ∑ i ∈ I, hessianTrace^[j] (f i) y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih,
      hessianTrace_sum I fun i hi => contDiff_hessianTrace_iterate (hf i hi) j]
    funext y
    simp only [Function.iterate_succ_apply']

/-- `Δʲ` commutes with `∂ₖ`. -/
theorem coordDeriv_hessianTrace_iterate (hφ : ContDiff ℝ ∞ φ) (k : Fin m) (j : ℕ) :
    coordDeriv k (hessianTrace^[j] φ) = hessianTrace^[j] (coordDeriv k φ) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      coordDeriv_hessianTrace (contDiff_hessianTrace_iterate hφ j), ih]

/-- `∑ₖ ∂ₖ∂ₖ Δʲφ = Δʲ⁺¹φ`. -/
theorem sum_coordDeriv_coordDeriv_hessianTrace_iterate (hφ : ContDiff ℝ ∞ φ) (j : ℕ)
    (y : EuclideanPoint m) :
    ∑ k, coordDeriv k (coordDeriv k (hessianTrace^[j] φ)) y = hessianTrace^[j + 1] φ y := by
  rw [Function.iterate_succ_apply', hessianTrace_eq_sum_coordDeriv (contDiff_hessianTrace_iterate hφ j)]

theorem contDiff_eulerOp (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (eulerOp φ) :=
  ContDiff.sum fun k _ => (contDiff_apply ℝ (fun _ => ℝ) k).mul (contDiff_coordDeriv hφ k)

/-- **`Δʲ(Eφ)(0) = 2j Δʲφ(0)`**. -/
theorem hessianTrace_iterate_eulerOp_zero (hφ : ContDiff ℝ ∞ φ) (j : ℕ) :
    hessianTrace^[j] (eulerOp φ) 0 = 2 * j * hessianTrace^[j] φ 0 := by
  rcases j with _ | j
  · simp
  have he : eulerOp φ = fun y => ∑ k, y k * coordDeriv k φ y := rfl
  rw [he, hessianTrace_iterate_sum _ (fun k _ =>
    (contDiff_apply ℝ (fun _ => ℝ) k).mul (contDiff_coordDeriv hφ k))]
  beta_reduce
  simp_rw [hessianTrace_iterate_coord_mul_zero (contDiff_coordDeriv hφ _),
    ← coordDeriv_hessianTrace_iterate hφ]
  rw [← Finset.mul_sum, sum_coordDeriv_coordDeriv_hessianTrace_iterate hφ]

/-- **`E Δʲδ = −(m + 2j) Δʲδ`**: `⟨Δʲδ, −(mφ + Eφ)⟩ = −(m + 2j) Δʲφ(0)`. -/
theorem euler_hessianTrace_iterate_delta (hφ : ContDiff ℝ ∞ φ) (j : ℕ) :
    -(hessianTrace^[j] (fun y => (m : ℝ) * φ y + eulerOp φ y) 0) =
      -((m : ℝ) + 2 * j) * hessianTrace^[j] φ 0 := by
  have h := congrFun (hessianTrace_iterate_sum (Finset.univ : Finset (Fin 2))
    (f := fun i => if i = 0 then fun y => (m : ℝ) * φ y else eulerOp φ)
    (fun i _ => by fin_cases i <;> simp [contDiff_const.mul hφ, contDiff_eulerOp hφ]) j) 0
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero] at h
  rw [h, hessianTrace_iterate_eulerOp_zero hφ, hessianTrace_iterate_const_mul hφ]
  ring

/-- **`r² Δʲ⁺¹δ = 2(j + 1)(m + 2j) Δʲδ`**: `Δʲ⁺¹(r²φ)(0) = 2(j + 1)(m + 2j) Δʲφ(0)`. -/
theorem hessianTrace_iterate_normSqMul_zero (hφ : ContDiff ℝ ∞ φ) (j : ℕ) :
    hessianTrace^[j + 1] (normSqMul φ) 0 = 2 * (j + 1 : ℕ) * ((m : ℝ) + 2 * j) * hessianTrace^[j] φ 0 := by
  have hk : ∀ k : Fin m, ContDiff ℝ ∞ (fun y : EuclideanPoint m => y k * φ y) := fun k =>
    (contDiff_apply ℝ (fun _ => ℝ) k).mul hφ
  have hn : normSqMul φ = fun y => ∑ k, y k * (y k * φ y) := rfl
  rw [hn, hessianTrace_iterate_sum _ (fun k _ => (contDiff_apply ℝ (fun _ => ℝ) k).mul (hk k))]
  beta_reduce
  simp_rw [hessianTrace_iterate_coord_mul_zero (hk _)]
  -- `∂ₖ Δʲ(yₖ φ)(0) = Δʲφ(0) + 2j ∂ₖ∂ₖ Δʲ⁻¹φ(0)`
  have hstep : ∀ k : Fin m, coordDeriv k (hessianTrace^[j] (fun y => y k * φ y)) 0 =
      hessianTrace^[j] φ 0 + if j = 0 then 0 else
        2 * j * coordDeriv k (coordDeriv k (hessianTrace^[j - 1] φ)) 0 := fun k => by
    rcases j with _ | i
    · simp only [Function.iterate_zero, id_eq, ↓reduceIte, add_zero]
      rw [coordDeriv_coord_mul hφ k k]
      simp
    · rw [hessianTrace_iterate_coord_mul hφ k i]
      rw [coordDeriv_add_const_mul (f := fun y => y k * hessianTrace^[i + 1] φ y)
        ((contDiff_apply ℝ (fun _ => ℝ) k).mul (contDiff_hessianTrace_iterate hφ (i + 1)))
        (contDiff_coordDeriv (contDiff_hessianTrace_iterate hφ i) k),
        coordDeriv_coord_mul (contDiff_hessianTrace_iterate hφ (i + 1)) k k]
      simp
  simp_rw [hstep]
  rcases j with _ | i
  · simp only [Function.iterate_zero, id_eq, ↓reduceIte, add_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, CharP.cast_eq_zero]
    ring
  · simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
      sum_coordDeriv_coordDeriv_hessianTrace_iterate hφ]
    push_cast
    ring

/-- **`xⱼ ∂ₖδ = −δⱼₖ δ`**: `⟨∂ₖδ, xⱼφ⟩ = −∂ₖ(xⱼφ)(0) = −δⱼₖ φ(0)`; so `x ∂δ = ∑ⱼₖ eⱼeₖ xⱼ∂ₖδ = m δ`,
which is `−Eδ`: **`∂δ` solves the division problem `x S = −Eδ` of `(ω∂_r)δ`** [BSV17, Proposition 2]. -/
theorem coord_mul_coordDeriv_delta (hφ : ContDiff ℝ ∞ φ) (j k : Fin m) :
    -coordDeriv k (fun y => y j * φ y) 0 = -((if j = k then 1 else 0) * φ 0) := by
  rw [coordDeriv_coord_mul hφ k j]
  simp

/-- **[BSV17, Proposition 1], `(∂_r²)δ = ½(m + 1)Δδ`**: `½(m + 1)Δδ` solves `r² S = E(E − 1)δ`,
`⟨½(m + 1)Δδ, r²φ⟩ = m(m + 1)φ(0) = ⟨E(E − 1)δ, φ⟩`. -/
theorem normSq_mul_radialSecond_delta (hφ : ContDiff ℝ ∞ φ) :
    ((m : ℝ) + 1) / 2 * hessianTrace (normSqMul φ) 0 = (m : ℝ) * (m + 1) * φ 0 := by
  have h := hessianTrace_iterate_normSqMul_zero hφ 0
  simp only [Function.iterate_one, zero_add, Nat.cast_one, Function.iterate_zero, id_eq,
    CharP.cast_eq_zero, mul_zero, add_zero] at h
  rw [h]
  ring

/-- **[BSV17, Proposition 1], `(r⁻¹∂_r)δ = −½Δδ`**: `−½Δδ` solves `r² S = Eδ`,
`⟨−½Δδ, r²φ⟩ = −m φ(0) = ⟨Eδ, φ⟩`. -/
theorem normSq_mul_radialFirstOverR_delta (hφ : ContDiff ℝ ∞ φ) :
    -(1 / 2) * hessianTrace (normSqMul φ) 0 = -((m : ℝ) * φ 0 + eulerOp φ 0) := by
  have h := hessianTrace_iterate_normSqMul_zero hφ 0
  simp only [Function.iterate_one, zero_add, Nat.cast_one, Function.iterate_zero, id_eq,
    CharP.cast_eq_zero, mul_zero, add_zero] at h
  rw [h, eulerOp_zero]
  ring

/-- **[BSV17, Proposition 1, Remark 1], the consistency with `Δ = ∂_r² + (m − 1) r⁻¹∂_r + r⁻²Δ*`**:
`½(m + 1)Δδ + (m − 1)(−½Δδ) = Δδ`. -/
theorem radialSecond_add_radialFirstOverR_delta (φ : EuclideanPoint m → ℝ) :
    ((m : ℝ) + 1) / 2 * hessianTrace φ 0 + ((m : ℝ) - 1) * (-(1 / 2) * hessianTrace φ 0) =
      hessianTrace φ 0 := by
  ring

/-- **[BSV17, Corollary 2], `(r⁻¹∂_r)ᵏδ = (−1)ᵏ Δᵏδ/(2ᵏ k!)`**: `Sₖ = (−1)ᵏ Δᵏδ/(2ᵏ k!)` solves
`r² Sₖ₊₁ = E Sₖ`, `⟨Sₖ₊₁, r²φ⟩ = ⟨Sₖ, −(mφ + Eφ)⟩`; `S₀ = δ`. -/
theorem normSq_mul_radialFirstOverR_pow_delta (hφ : ContDiff ℝ ∞ φ) (k : ℕ) :
    (-1) ^ (k + 1) / (2 ^ (k + 1) * ((k + 1).factorial : ℝ)) *
        hessianTrace^[k + 1] (normSqMul φ) 0 =
      (-1) ^ k / (2 ^ k * (k.factorial : ℝ)) *
        -(hessianTrace^[k] (fun y => (m : ℝ) * φ y + eulerOp φ y) 0) := by
  rw [hessianTrace_iterate_normSqMul_zero hφ, euler_hessianTrace_iterate_delta hφ,
    Nat.factorial_succ]
  push_cast
  field_simp
  ring

/-- `Eφ(y) = ∑ₖ yₖ∂ₖφ(y) = Dφ(y)y`. -/
theorem eulerOp_eq_fderiv (φ : EuclideanPoint m → ℝ) (y : EuclideanPoint m) :
    eulerOp φ y = fderiv ℝ φ y y := by
  have hy : (∑ k, y k • (Pi.single k (1 : ℝ) : EuclideanPoint m)) = y := by
    ext j; simp [Pi.single_apply]
  symm
  calc fderiv ℝ φ y y = fderiv ℝ φ y (∑ k, y k • (Pi.single k (1 : ℝ) : EuclideanPoint m)) := by
        rw [hy]
    _ = eulerOp φ y := by simp [eulerOp, coordDeriv, map_sum, map_smul]

end ClassicalAnalysis
