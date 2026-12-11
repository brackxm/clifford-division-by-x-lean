/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The coordinate model of `ℝⁿ`: Euclidean norm and Gaussian

`EuclideanPoint n = Fin n → ℝ` is the coordinate model of `ℝⁿ` that the analysis on the sphere
and the smooth layer of `CliffordAnalysis` are written in.  It carries the sup norm, so the
Euclidean norm is a function of its own:

* `euclideanNormSq`, `euclideanNorm` — `|x|² = ∑ᵢ xᵢ²` and `|x| = √(∑ᵢ xᵢ²)`, with their
  scaling, positivity, continuity and smoothness off the origin, and a `positivity` extension;
* `gaussian` — `γ(x) = e^{−|x|²/2}`, smooth, with `∂ᵢγ = −xᵢγ` along the coordinate lines.

The identification `euclideanSpaceEquiv` with mathlib's inner product space
`EuclideanSpace ℝ (Fin n)` is `ClassicalAnalysis/Sphere/UnitSphere.lean`.
-/

@[expose] public section

open scoped ContDiff

noncomputable section

namespace ClassicalAnalysis

/-- Euclidean points in dimension `n`, written in coordinates. -/
abbrev EuclideanPoint (n : ℕ) := Fin n → ℝ

/-- `∑ᵢ xᵢ²`, the squared Euclidean norm in coordinates.  `EuclideanPoint n` carries the sup norm,
so this is not `‖x‖ ^ 2`.  The one definition of `|x|²` on `EuclideanPoint n`: the smooth layer,
the axial calculus and the sphere all use it. -/
def euclideanNormSq {n : ℕ} (x : EuclideanPoint n) : ℝ :=
  ∑ i, x i ^ 2

/-- `|x|²` is smooth. -/
theorem contDiff_euclideanNormSq {n : ℕ} {k : WithTop ℕ∞} : ContDiff ℝ k (euclideanNormSq (n := n)) :=
  ContDiff.sum fun i _ => (contDiff_apply ℝ (fun _ => ℝ) i).pow 2

@[fun_prop]
theorem continuous_euclideanNormSq {n : ℕ} : Continuous (euclideanNormSq (n := n)) :=
  (contDiff_euclideanNormSq (k := 0)).continuous

theorem euclideanNormSq_nonneg {n : ℕ} (x : EuclideanPoint n) : 0 ≤ euclideanNormSq x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

/-- `|t y|² = t² |y|²`. -/
theorem euclideanNormSq_smul {n : ℕ} (t : ℝ) (y : EuclideanPoint n) :
    euclideanNormSq (t • y) = t ^ 2 * euclideanNormSq y := by
  simp only [euclideanNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

/-- `|−x|² = |x|²`. -/
theorem euclideanNormSq_neg {n : ℕ} (x : EuclideanPoint n) :
    euclideanNormSq (-x) = euclideanNormSq x := by
  simp [euclideanNormSq]

/-- `|u|² > 0` for `u ≠ 0`. -/
theorem euclideanNormSq_pos {n : ℕ} {u : EuclideanPoint n} (hu : u ≠ 0) : 0 < euclideanNormSq u := by
  refine lt_of_le_of_ne (euclideanNormSq_nonneg u) fun h => hu ?_
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (u j)).mp h.symm i
    (Finset.mem_univ i)
  simpa using this

/-- `|x|² ≠ 0` for `x ≠ 0`. -/
theorem euclideanNormSq_ne_zero {n : ℕ} {x : EuclideanPoint n} (hx : x ≠ 0) :
    euclideanNormSq x ≠ 0 := by
  intro h
  refine hx (funext fun i => ?_)
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i))).mp h i
    (Finset.mem_univ i)
  simpa using this

/-- `|x/|x|²|² = 1/|x|²`. -/
theorem euclideanNormSq_normSq_inv_smul {n : ℕ} (x : EuclideanPoint n) :
    euclideanNormSq ((euclideanNormSq x)⁻¹ • x) = (euclideanNormSq x)⁻¹ := by
  rcases eq_or_ne (euclideanNormSq x) 0 with h0 | h0
  · rw [h0, inv_zero, zero_smul]; simp [euclideanNormSq]
  rw [euclideanNormSq_smul, inv_pow, sq, mul_inv, mul_assoc, inv_mul_cancel₀ h0, mul_one]

/-! ## The Euclidean norm -/

/-- The Euclidean norm `|x| = √(∑ᵢ xᵢ²)` of a coordinate point.  Not `‖x‖`, which on
`EuclideanPoint n = Fin n → ℝ` is the sup norm. -/
def euclideanNorm {n : ℕ} (x : EuclideanPoint n) : ℝ :=
  Real.sqrt (euclideanNormSq x)

/-- `|x|² = ∑ᵢ xᵢ²`. -/
theorem sq_euclideanNorm {n : ℕ} (x : EuclideanPoint n) : euclideanNorm x ^ 2 = euclideanNormSq x :=
  Real.sq_sqrt (euclideanNormSq_nonneg x)

theorem euclideanNorm_nonneg {n : ℕ} (x : EuclideanPoint n) : 0 ≤ euclideanNorm x :=
  Real.sqrt_nonneg _

/-- `(|z|²)^{−k/2} = |z|^{−k}`. -/
theorem euclideanNormSq_rpow_neg_natCast_div_two {n : ℕ} (z : EuclideanPoint n) (k : ℕ) :
    euclideanNormSq z ^ (-(k : ℝ) / 2) = (euclideanNorm z ^ k)⁻¹ := by
  rw [euclideanNorm, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul
    (euclideanNormSq_nonneg z), neg_div, Real.rpow_neg (euclideanNormSq_nonneg z)]
  ring_nf

/-- `|t y| = |t| |y|`. -/
theorem euclideanNorm_smul {n : ℕ} (t : ℝ) (y : EuclideanPoint n) :
    euclideanNorm (t • y) = |t| * euclideanNorm y := by
  rw [euclideanNorm, euclideanNormSq_smul, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs,
    euclideanNorm]

/-- `|−x| = |x|`. -/
theorem euclideanNorm_neg {n : ℕ} (x : EuclideanPoint n) : euclideanNorm (-x) = euclideanNorm x := by
  rw [euclideanNorm, euclideanNormSq_neg, euclideanNorm]

/-- A coordinate is bounded by the norm: `|xᵢ| ≤ |x|`. -/
theorem abs_apply_le_euclideanNorm {n : ℕ} (x : EuclideanPoint n) (i : Fin n) :
    |x i| ≤ euclideanNorm x :=
  Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j))
    (Finset.mem_univ i))

/-- The sup norm of `ℝⁿ` is at most the Euclidean one. -/
theorem norm_le_euclideanNorm {n : ℕ} (x : EuclideanPoint n) : ‖x‖ ≤ euclideanNorm x :=
  (pi_norm_le_iff_of_nonneg (euclideanNorm_nonneg x)).2 fun i => by
    rw [Real.norm_eq_abs]
    exact abs_apply_le_euclideanNorm x i

/-- `x ≠ 0` has positive Euclidean norm. -/
theorem euclideanNorm_pos_of_ne_zero {n : ℕ} {x : EuclideanPoint n} (hx : x ≠ 0) :
    0 < euclideanNorm x :=
  Real.sqrt_pos.2 (euclideanNormSq_pos hx)

theorem euclideanNorm_ne_zero {n : ℕ} {x : EuclideanPoint n} (hx : x ≠ 0) : euclideanNorm x ≠ 0 :=
  (euclideanNorm_pos_of_ne_zero hx).ne'

/-- `|x|` is continuous. -/
@[fun_prop]
theorem continuous_euclideanNorm {n : ℕ} : Continuous (euclideanNorm (n := n)) :=
  continuous_euclideanNormSq.sqrt

/-- `|x|` is smooth off the origin. -/
theorem contDiffAt_euclideanNorm {n : ℕ} {x : EuclideanPoint n} (hx : x ≠ 0) {k : WithTop ℕ∞} :
    ContDiffAt ℝ k euclideanNorm x :=
  contDiff_euclideanNormSq.contDiffAt.sqrt (euclideanNormSq_pos hx).ne'

/-- `|x|` is smooth on the complement of the origin. -/
theorem contDiffOn_euclideanNorm {n : ℕ} {k : WithTop ℕ∞} :
    ContDiffOn ℝ k (euclideanNorm (n := n)) {x | x ≠ 0} :=
  fun _ hx => (contDiffAt_euclideanNorm hx).contDiffWithinAt

/-- `|x|²` along the `i`th coordinate line has derivative `2 xᵢ`. -/
theorem hasDerivAt_euclideanNormSq_update {n : ℕ} (x : EuclideanPoint n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => euclideanNormSq (Function.update x i t)) (2 * x i) (x i) := by
  classical
  have hfun : (fun t : ℝ => euclideanNormSq (Function.update x i t)) =
      fun t => t ^ 2 + ∑ j ∈ Finset.univ \ {i}, x j ^ 2 := by
    funext t
    rw [euclideanNormSq]
    have hupd : (fun j => Function.update x i t j ^ 2) =
        Function.update (fun j => x j ^ 2) i (t ^ 2) := by
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    rw [show (∑ j, Function.update x i t j ^ 2) = ∑ j, Function.update (fun j => x j ^ 2) i
      (t ^ 2) j from congrArg (fun g => ∑ j, g j) hupd,
      Finset.sum_update_of_mem (Finset.mem_univ i)]
  rw [hfun]
  exact (HasDerivAt.add_const (∑ j ∈ Finset.univ \ {i}, x j ^ 2) (hasDerivAt_pow 2 (x i))).congr_deriv
    (by norm_num)

/-! ## The Gaussian -/

/-- The Gaussian `γ(x) = e^{−|x|²/2}`; with `x² = −|x|²` in a Clifford algebra this is the
sources' `e^{x²/2}`. -/
def gaussian {n : ℕ} (x : EuclideanPoint n) : ℝ :=
  Real.exp (-euclideanNormSq x / 2)

/-- The Gaussian is positive. -/
theorem gaussian_pos {n : ℕ} (x : EuclideanPoint n) : 0 < gaussian x := Real.exp_pos _

/-- The Gaussian is smooth. -/
theorem contDiff_gaussian {n : ℕ} : ContDiff ℝ ∞ (gaussian (n := n)) := by
  unfold gaussian
  exact Real.contDiff_exp.comp ((contDiff_euclideanNormSq.neg).div_const 2)

/-- `∂ᵢ γ = −xᵢ γ` along the coordinate line. -/
theorem hasDerivAt_gaussian_update {n : ℕ} (x : EuclideanPoint n) (i : Fin n) :
    HasDerivAt (fun t : ℝ => gaussian (Function.update x i t)) (-(x i) * gaussian x) (x i) := by
  have h := (((hasDerivAt_euclideanNormSq_update x i).neg).div_const 2).exp
  convert h using 1
  · funext t; rfl
  · simp only [Pi.neg_apply, Function.update_eq_self, gaussian]
    ring

open Filter Topology Set in
theorem nhdsWithin_fst_pos_neBot {n : ℕ} (x : EuclideanPoint n) :
    (𝓝[{p : ℝ × EuclideanPoint n | 0 < p.1}] (0, x)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have : {p : ℝ × EuclideanPoint n | 0 < p.1} = Ioi 0 ×ˢ univ := by ext; simp
  rw [this, closure_prod_eq, closure_Ioi, closure_univ]
  exact ⟨Set.mem_Ici.2 le_rfl, mem_univ _⟩

open Filter Topology Set in
theorem nhdsWithin_fst_neg_neBot {n : ℕ} (x : EuclideanPoint n) :
    (𝓝[{p : ℝ × EuclideanPoint n | p.1 < 0}] (0, x)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 ?_
  have : {p : ℝ × EuclideanPoint n | p.1 < 0} = Iio 0 ×ˢ univ := by ext; simp
  rw [this, closure_prod_eq, closure_Iio, closure_univ]
  exact ⟨Set.mem_Iic.2 le_rfl, mem_univ _⟩


/-- The `i`th standard coordinate vector in `Fin n → ℝ`. -/
def standardBasisVector {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  Pi.single i 1

theorem euclideanNorm_standardBasisVector {d : ℕ} (i : Fin d) :
    euclideanNorm (standardBasisVector i) = 1 := by
  classical
  simp only [euclideanNorm, euclideanNormSq, standardBasisVector]
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

theorem euclideanNorm_le_one_of_euclideanNormSq_lt_one {m : ℕ} {x : EuclideanPoint m}
    (hx : euclideanNormSq x < 1) : euclideanNorm x ≤ 1 := by
  rw [euclideanNorm, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt hx.le

/-- `∑ₖ yₖ² = 0` only at the origin. -/
theorem sum_mul_self_eq_zero_iff {m : ℕ} (y : EuclideanPoint m) : ∑ k, y k * y k = 0 ↔ y = 0 := by
  refine ⟨fun hy => funext fun k => ?_, fun hy => by simp [hy]⟩
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (y k))).1 hy k
    (Finset.mem_univ _)
  simpa using mul_self_eq_zero.1 this

end ClassicalAnalysis

namespace Mathlib.Meta.Positivity

open Lean Qq ClassicalAnalysis

/-- Extension for the `positivity` tactic: the Euclidean norm `|x|` is nonnegative. -/
@[positivity euclideanNorm _]
meta def evalEuclideanNorm : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@euclideanNorm $n $x) =>
    assertInstancesCommute
    pure (.nonnegative q(euclideanNorm_nonneg $x))
  | _, _, _ => throwError "not euclideanNorm"

end Mathlib.Meta.Positivity
