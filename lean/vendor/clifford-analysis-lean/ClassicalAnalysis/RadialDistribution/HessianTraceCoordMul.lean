/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.RadialPowerResidueLaplacianIterate

/-!
# `Δ^j(y_k φ) = y_k Δ^jφ + 2j ∂_k Δ^{j−1}φ`

[DSS92, III.5.2, (5.12), p. 351] rewrites the vector part `(−iy) Δ^jδ` of the residues (5.10) as
`(−2j)(−i∂)^{2j−1}δ`, "an `m`-dimensional analogue of `x δ^{(j)} = c(j) δ^{(j−1)}`". Componentwise
this is the commutation of `Δ^j` with the multiplication by a coordinate:
`⟨y_k Δ^jδ, φ⟩ = Δ^j(y_k φ)(0) = 2j ∂_k Δ^{j−1}φ(0)`.

* `coordDeriv` — the partial derivative `∂_i ψ(y) = Dψ(y)(e_i)`.
* `coordDeriv_comm` — `∂_a ∂_b ψ = ∂_b ∂_a ψ`, from the symmetry of `D²ψ`.
* `hessianTrace_eq_sum_coordDeriv` — `Δψ = ∑_i ∂_i² ψ`.
* `coordDeriv_hessianTrace` — `∂_k Δψ = Δ ∂_k ψ`.
* `hessianTrace_add_const_mul` — `Δ(f + c g) = Δf + c Δg`.
* `hessianTrace_coord_mul` — `Δ(y_k ψ) = y_k Δψ + 2 ∂_k ψ`.
* `hessianTrace_iterate_coord_mul` — **`Δ^{j+1}(y_k φ) = y_k Δ^{j+1}φ + 2(j + 1) ∂_k Δ^jφ`**.
* `hessianTrace_iterate_coord_mul_zero` — at the origin,
  `Δ^{j+1}(y_k φ)(0) = 2(j + 1) ∂_k Δ^jφ(0)`, and `(y_k φ)(0) = 0` for `j = 0`
  (`coord_mul_zero`).

## Deviations from the source

The source states (5.12) for distributions, `(−iy) Δ^jδ = (−2j)(−i∂)^{2j−1}δ`; here it is the
identity of the test functions behind it, coordinate by coordinate, for `φ` of class `C^∞`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set
open scoped ContDiff

namespace ClassicalAnalysis

variable {m : ℕ}

/-- **The partial derivative** `∂_i ψ(y) = Dψ(y)(e_i)`. -/
def coordDeriv (i : Fin m) (ψ : EuclideanPoint m → ℝ) (y : EuclideanPoint m) : ℝ :=
  fderiv ℝ ψ y (Pi.single i 1)

theorem contDiff_coordDeriv {ψ : EuclideanPoint m → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i : Fin m) :
    ContDiff ℝ ∞ (coordDeriv i ψ) :=
  contDiff_fderiv_apply_const hψ _

/-- `∂_a ∂_b ψ = ∂_b ∂_a ψ`. -/
theorem coordDeriv_comm {ψ : EuclideanPoint m → ℝ} (hψ : ContDiff ℝ ∞ ψ) (a b : Fin m) :
    coordDeriv a (coordDeriv b ψ) = coordDeriv b (coordDeriv a ψ) := by
  funext y
  have h : ∀ a b : Fin m, coordDeriv a (coordDeriv b ψ) y =
      iteratedFDeriv ℝ 2 ψ y (Fin.cons (Pi.single b 1) fun _ => Pi.single a 1) := fun a b => by
    rw [← iteratedFDeriv_fderiv_apply_const hψ 1 y, iteratedFDeriv_one_apply]
    rfl
  rw [h, h, ← iteratedFDeriv_comp_perm_of_contDiff hψ y (Equiv.swap 0 1)]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- `Δψ = ∑_i ∂_i² ψ`. -/
theorem hessianTrace_eq_sum_coordDeriv {ψ : EuclideanPoint m → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    hessianTrace ψ = fun y => ∑ i, coordDeriv i (coordDeriv i ψ) y := by
  funext y
  unfold hessianTrace
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrFun (iteratedFDeriv_two_apply_const_eq hψ _) y

/-- `∂_k ∑_i f_i = ∑_i ∂_k f_i`. -/
theorem coordDeriv_sum {ι : Type*} [Fintype ι] {f : ι → EuclideanPoint m → ℝ}
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (k : Fin m) : coordDeriv k (fun y => ∑ i, f i y) = fun y => ∑ i, coordDeriv k (f i) y := by
  funext y
  rw [coordDeriv, fderiv_fun_sum fun i _ => ((hf i).differentiable (by simp)) y,
    _root_.sum_apply]
  rfl

/-- `∂_k Δψ = Δ ∂_k ψ`. -/
theorem coordDeriv_hessianTrace {ψ : EuclideanPoint m → ℝ} (hψ : ContDiff ℝ ∞ ψ) (k : Fin m) :
    coordDeriv k (hessianTrace ψ) = hessianTrace (coordDeriv k ψ) := by
  rw [hessianTrace_eq_sum_coordDeriv hψ, hessianTrace_eq_sum_coordDeriv (contDiff_coordDeriv hψ k),
    coordDeriv_sum fun i => contDiff_coordDeriv (contDiff_coordDeriv hψ i) i]
  funext y
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordDeriv_comm (contDiff_coordDeriv hψ i) k i, coordDeriv_comm hψ k i]

/-- `∂_i (f + c g) = ∂_i f + c ∂_i g`. -/
theorem coordDeriv_add_const_mul {f g : EuclideanPoint m → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (c : ℝ) (i : Fin m) :
    coordDeriv i (fun y => f y + c * g y) = fun y => coordDeriv i f y + c * coordDeriv i g y := by
  funext y
  have hf' := (hf.differentiable (by simp)) y
  have hg' := (hg.differentiable (by simp)) y
  rw [coordDeriv, fderiv_fun_add hf' (hg'.const_mul c), fderiv_const_mul hg']
  rfl

/-- `Δ(f + c g) = Δf + c Δg`. -/
theorem hessianTrace_add_const_mul {f g : EuclideanPoint m → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (c : ℝ) :
    hessianTrace (fun y => f y + c * g y) = fun y => hessianTrace f y + c * hessianTrace g y := by
  rw [hessianTrace_eq_sum_coordDeriv (hf.add (contDiff_const.mul hg)),
    hessianTrace_eq_sum_coordDeriv hf, hessianTrace_eq_sum_coordDeriv hg]
  funext y
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coordDeriv_add_const_mul hf hg c i,
    coordDeriv_add_const_mul (contDiff_coordDeriv hf i) (contDiff_coordDeriv hg i) c i]

/-- `∂_i (y_k ψ) = δ_{ki} ψ + y_k ∂_i ψ`. -/
theorem coordDeriv_coord_mul {ψ : EuclideanPoint m → ℝ} (hψ : ContDiff ℝ ∞ ψ) (i k : Fin m) :
    coordDeriv i (fun y => y k * ψ y) =
      fun y => (if k = i then 1 else 0) * ψ y + y k * coordDeriv i ψ y := by
  funext y
  have hc : DifferentiableAt ℝ (fun y : EuclideanPoint m => y k) y :=
    (hasFDerivAt_apply k y).differentiableAt
  rw [coordDeriv, fderiv_fun_mul hc ((hψ.differentiable (by simp)) y),
    (hasFDerivAt_apply k y).fderiv]
  simp only [_root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, coordDeriv]
  ring

/-- `Δ(y_k ψ) = y_k Δψ + 2 ∂_k ψ`. -/
theorem hessianTrace_coord_mul {ψ : EuclideanPoint m → ℝ} (hψ : ContDiff ℝ ∞ ψ) (k : Fin m) :
    hessianTrace (fun y => y k * ψ y) = fun y => y k * hessianTrace ψ y + 2 * coordDeriv k ψ y := by
  have hc : ContDiff ℝ ∞ fun y : EuclideanPoint m => y k := contDiff_apply ℝ (fun _ => ℝ) k
  rw [hessianTrace_eq_sum_coordDeriv (hc.mul hψ), hessianTrace_eq_sum_coordDeriv hψ]
  funext y
  have hi : ∀ i, coordDeriv i (coordDeriv i fun y => y k * ψ y) y =
      y k * coordDeriv i (coordDeriv i ψ) y +
        (if k = i then 1 else 0) * (2 * coordDeriv i ψ y) := fun i => by
    have e : (fun y => (if k = i then (1 : ℝ) else 0) * ψ y + y k * coordDeriv i ψ y) =
        fun y => y k * coordDeriv i ψ y + (if k = i then (1 : ℝ) else 0) * ψ y := by
      funext y
      ring
    rw [coordDeriv_coord_mul hψ i k, e,
      coordDeriv_add_const_mul (hc.mul (contDiff_coordDeriv hψ i)) hψ _ i,
      coordDeriv_coord_mul (contDiff_coordDeriv hψ i) i k]
    ring
  simp only [hi, Finset.sum_add_distrib, Finset.mul_sum, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- `Δ^j φ` is `C^∞` with `φ`. -/
theorem contDiff_hessianTrace_iterate {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∀ j : ℕ, ContDiff ℝ ∞ (hessianTrace^[j] φ)
  | 0 => hφ
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    exact contDiff_hessianTrace (contDiff_hessianTrace_iterate hφ j)

/-- **`Δ^{j+1}(y_k φ) = y_k Δ^{j+1}φ + 2(j + 1) ∂_k Δ^jφ`**. -/
theorem hessianTrace_iterate_coord_mul {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (k : Fin m) : ∀ j : ℕ, hessianTrace^[j + 1] (fun y => y k * φ y) =
      fun y => y k * hessianTrace^[j + 1] φ y +
        2 * (j + 1 : ℕ) * coordDeriv k (hessianTrace^[j] φ) y
  | 0 => by
    simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq,
      hessianTrace_coord_mul hφ k, Nat.cast_one, mul_one]
  | j + 1 => by
    have hc : ContDiff ℝ ∞ fun y : EuclideanPoint m => y k := contDiff_apply ℝ (fun _ => ℝ) k
    have hA := contDiff_hessianTrace_iterate hφ (j + 1)
    have hB := contDiff_coordDeriv (contDiff_hessianTrace_iterate hφ j) k
    rw [Function.iterate_succ_apply', hessianTrace_iterate_coord_mul hφ k j,
      hessianTrace_add_const_mul (hc.mul hA) hB, hessianTrace_coord_mul hA k,
      ← coordDeriv_hessianTrace (contDiff_hessianTrace_iterate hφ j) k,
      ← Function.iterate_succ_apply' hessianTrace j φ,
      ← Function.iterate_succ_apply' hessianTrace (j + 1) φ]
    funext y
    push_cast
    ring

/-- `(y_k φ)(0) = 0`. -/
theorem coord_mul_zero (φ : EuclideanPoint m → ℝ) (k : Fin m) :
    (fun y : EuclideanPoint m => y k * φ y) 0 = 0 := by
  simp

/-- **At the origin**: `Δ^{j+1}(y_k φ)(0) = 2(j + 1) ∂_k Δ^jφ(0)`. -/
theorem hessianTrace_iterate_coord_mul_zero {φ : EuclideanPoint m → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (k : Fin m) (j : ℕ) :
    hessianTrace^[j + 1] (fun y => y k * φ y) 0 =
      2 * (j + 1 : ℕ) * coordDeriv k (hessianTrace^[j] φ) 0 := by
  rw [hessianTrace_iterate_coord_mul hφ k j]
  simp

end ClassicalAnalysis
