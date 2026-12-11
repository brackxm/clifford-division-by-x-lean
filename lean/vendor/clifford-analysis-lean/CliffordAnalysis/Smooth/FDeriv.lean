/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Smooth.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Coordinate derivatives as Fréchet derivatives

`smoothPartial` differentiates along an affine coordinate line, one Clifford basis
coordinate at a time.  This file identifies that elementary operation with the standard
Fréchet derivative of the coordinate representation,

`(∂ᵢ f)♭ x = fderiv ℝ f♭ x eᵢ`,

where `f♭ = cliffordCoordinates f` is the finite real coordinate map of `f`
(`cliffordCoordinates_smoothPartial_apply`; in Clifford values, `smoothPartial_eq_fderiv`).

Everything the smooth layer needs about coordinate derivatives follows: they lower the
regularity by one, they commute with real-linear operations on the Clifford coefficient — in
particular with left Clifford multiplication — and, by the symmetry of the second Fréchet
derivative, they commute with each other.

## Regularity

Each of these facts is proved at the regularity it classically needs, through
`CliffordContDiff k`: linearity of `∂ᵢ` for `C¹` functions, and Clairaut's theorem
`∂ᵢ∂ⱼ f = ∂ⱼ∂ᵢ f` for `C²` functions (`smoothPartial_comm_of_cliffordContDiff`), which is what
mathlib's `ContDiffAt.isSymmSndFDerivAt` needs.  The `CliffordSmooth` (`C^∞`) statements the
rest of the library uses keep their names and are the special case.  This closes the
derivative half of finding `F5` of `docs/audit-smooth.md`.
-/

@[expose] public section

open scoped ContDiff

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ}

/-! ## The coordinate representation -/

/-- The canonical finite real coordinate representation of a Clifford-valued function. -/
def cliffordCoordinates (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordCoordinates n :=
  fun x => euclideanCliffordCoordinateEquiv n (f x)

/-- Value of the coordinate representation; true by `rfl`, since `cliffordCoordinates` is
*defined* pointwise by this formula. -/
@[simp]
theorem cliffordCoordinates_apply
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (x : EuclideanPoint n) :
    cliffordCoordinates f x = euclideanCliffordCoordinateEquiv n (f x) :=
  rfl

/-- Smoothness is smoothness of the coordinate representation, by definition. -/
theorem cliffordSmooth_iff {f : EuclideanPoint n → EuclideanCliffordAlgebra n} :
    CliffordSmooth f ↔ ContDiff ℝ ∞ (cliffordCoordinates f) :=
  Iff.rfl

/-- `C^k` regularity is `C^k` regularity of the coordinate representation, by definition. -/
theorem cliffordContDiff_iff {k : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n} :
    CliffordContDiff k f ↔ ContDiff ℝ k (cliffordCoordinates f) :=
  Iff.rfl

/-- `C^k` regularity is monotone in `k`. -/
theorem CliffordContDiff.of_le {k m : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordContDiff k f) (hmk : m ≤ k) : CliffordContDiff m f :=
  ContDiff.of_le hf (by exact_mod_cast hmk)

/-- A smooth function is `C^k` for every finite `k`. -/
theorem CliffordSmooth.cliffordContDiff {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (k : ℕ) : CliffordContDiff k f :=
  ContDiff.of_le hf (by exact_mod_cast le_top)

/-- A Clifford-valued function is determined by its coordinate representation. -/
theorem cliffordCoordinates_injective :
    Function.Injective (cliffordCoordinates (n := n)) := by
  intro f g h
  funext x
  exact (euclideanCliffordCoordinateEquiv n).injective (congrFun h x)

/-- Real-linear maps of the Clifford coefficient act on coordinates through a continuous
linear map of the finite coordinate space. -/
def cliffordCoordinateMap
    (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n) :
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  LinearMap.toContinuousLinearMap
    (((euclideanCliffordCoordinateEquiv n).toLinearMap.comp L).comp
      (euclideanCliffordCoordinateEquiv n).symm.toLinearMap)

@[simp]
theorem cliffordCoordinateMap_apply
    (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n)
    (a : EuclideanCliffordAlgebra n) :
    cliffordCoordinateMap L (euclideanCliffordCoordinateEquiv n a) =
      euclideanCliffordCoordinateEquiv n (L a) := by
  simp [cliffordCoordinateMap]

/-- Left multiplication by a constant, in the coordinates of `ℝ_{0,n}`. -/
def cliffordCoordMulLeft (a : EuclideanCliffordAlgebra n) :
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  cliffordCoordinateMap (LinearMap.mulLeft ℝ a)

/-- Right multiplication by a constant, in the coordinates of `ℝ_{0,n}`. -/
def cliffordCoordMulRight (a : EuclideanCliffordAlgebra n) :
    EuclideanCliffordCoordinates n →L[ℝ] EuclideanCliffordCoordinates n :=
  cliffordCoordinateMap (LinearMap.mulRight ℝ a)

@[simp]
theorem cliffordCoordMulLeft_apply (a b : EuclideanCliffordAlgebra n) :
    cliffordCoordMulLeft a (euclideanCliffordCoordinateEquiv n b) =
      euclideanCliffordCoordinateEquiv n (a * b) := by
  simp [cliffordCoordMulLeft]

@[simp]
theorem cliffordCoordMulRight_apply (a b : EuclideanCliffordAlgebra n) :
    cliffordCoordMulRight a (euclideanCliffordCoordinateEquiv n b) =
      euclideanCliffordCoordinateEquiv n (b * a) := by
  simp [cliffordCoordMulRight]

/-- Left multiplication in coordinates, at any coordinate vector; true by `rfl`. -/
theorem cliffordCoordMulLeft_eq (a : EuclideanCliffordAlgebra n)
    (v : EuclideanCliffordCoordinates n) :
    cliffordCoordMulLeft a v =
      euclideanCliffordCoordinateEquiv n (a * (euclideanCliffordCoordinateEquiv n).symm v) :=
  rfl

/-- Right multiplication in coordinates, at any coordinate vector; true by `rfl`. -/
theorem cliffordCoordMulRight_eq (a : EuclideanCliffordAlgebra n)
    (v : EuclideanCliffordCoordinates n) :
    cliffordCoordMulRight a v =
      euclideanCliffordCoordinateEquiv n ((euclideanCliffordCoordinateEquiv n).symm v * a) :=
  rfl

/-- Postcomposing with a real-linear map of the Clifford coefficient acts on coordinates
through `cliffordCoordinateMap`. -/
theorem cliffordCoordinates_comp_linearMap
    (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    cliffordCoordinates (fun x => L (f x)) =
      fun x => cliffordCoordinateMap L (cliffordCoordinates f x) := by
  funext x
  simp

/-! ## Regularity is preserved by the pointwise algebraic operations -/

/-- The coordinate representation of a pointwise sum. -/
theorem cliffordCoordinates_add
    (f g : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    cliffordCoordinates (fun x => f x + g x) =
      cliffordCoordinates f + cliffordCoordinates g := by
  funext x
  simp

/-- The coordinate representation of a pointwise negative. -/
theorem cliffordCoordinates_neg (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    cliffordCoordinates (fun x => -f x) = -cliffordCoordinates f := by
  funext x
  simp

/-- Constant functions are `C^k`. -/
theorem cliffordContDiff_const (k : ℕ) (a : EuclideanCliffordAlgebra n) :
    CliffordContDiff k (fun _ : EuclideanPoint n => a) :=
  contDiff_const

/-- `C^k` regularity is preserved by pointwise addition. -/
theorem CliffordContDiff.add {k : ℕ} {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordContDiff k f) (hg : CliffordContDiff k g) :
    CliffordContDiff k (fun x => f x + g x) := by
  rw [cliffordContDiff_iff, cliffordCoordinates_add]
  exact ContDiff.add hf hg

/-- `C^k` regularity is preserved by a real-linear map of the Clifford coefficient. -/
theorem CliffordContDiff.comp_linearMap {k : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff k f)
    (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n) :
    CliffordContDiff k (fun x => L (f x)) := by
  rw [cliffordContDiff_iff, cliffordCoordinates_comp_linearMap]
  exact (cliffordCoordinateMap L).contDiff.comp hf

/-- Left Clifford multiplication by a constant preserves `C^k` regularity. -/
theorem CliffordContDiff.clifford_smul {k : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff k f)
    (a : EuclideanCliffordAlgebra n) :
    CliffordContDiff k (fun x => a • f x) :=
  hf.comp_linearMap (LinearMap.mulLeft ℝ a)

/-- Constant functions are smooth. -/
theorem cliffordSmooth_const (a : EuclideanCliffordAlgebra n) :
    CliffordSmooth (fun _ : EuclideanPoint n => a) :=
  contDiff_const

/-- Smoothness is preserved by pointwise addition. -/
theorem CliffordSmooth.add {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (hg : CliffordSmooth g) :
    CliffordSmooth (fun x => f x + g x) := by
  rw [cliffordSmooth_iff, cliffordCoordinates_add]
  exact ContDiff.add hf hg

/-- Smoothness is preserved by a real-linear map of the Clifford coefficient. -/
theorem CliffordSmooth.comp_linearMap
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f)
    (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n) :
    CliffordSmooth (fun x => L (f x)) := by
  rw [cliffordSmooth_iff, cliffordCoordinates_comp_linearMap]
  exact (cliffordCoordinateMap L).contDiff.comp hf

/-- Left Clifford multiplication by a constant preserves smoothness. -/
theorem CliffordSmooth.clifford_smul
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f)
    (a : EuclideanCliffordAlgebra n) :
    CliffordSmooth (fun x => a • f x) :=
  hf.comp_linearMap (LinearMap.mulLeft ℝ a)

/-- `C^k` regularity is preserved by finite pointwise sums. -/
theorem CliffordContDiff.sum {k : ℕ} {ι : Type*} (s : Finset ι)
    {g : ι → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ∀ j ∈ s, CliffordContDiff k (g j)) :
    CliffordContDiff k (fun x => ∑ j ∈ s, g j x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using cliffordContDiff_const k (0 : EuclideanCliffordAlgebra n)
  | insert j s hj ih =>
      have hsum : (fun x => ∑ k ∈ insert j s, g k x) =
          fun x => g j x + ∑ k ∈ s, g k x := by
        funext x
        rw [Finset.sum_insert hj]
      rw [hsum]
      exact (hg j (Finset.mem_insert_self j s)).add
        (ih fun k hk => hg k (Finset.mem_insert_of_mem hk))

/-- Smoothness is preserved by finite pointwise sums. -/
theorem CliffordSmooth.sum {ι : Type*} (s : Finset ι)
    {g : ι → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ∀ j ∈ s, CliffordSmooth (g j)) :
    CliffordSmooth (fun x => ∑ j ∈ s, g j x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using cliffordSmooth_const (0 : EuclideanCliffordAlgebra n)
  | insert j s hj ih =>
      have hjs : CliffordSmooth (g j) := hg j (Finset.mem_insert_self j s)
      have hrest : CliffordSmooth (fun x => ∑ k ∈ s, g k x) :=
        ih fun k hk => hg k (Finset.mem_insert_of_mem hk)
      have hsum : (fun x => ∑ k ∈ insert j s, g k x) =
          fun x => g j x + ∑ k ∈ s, g k x := by
        funext x
        rw [Finset.sum_insert hj]
      rw [hsum]
      exact hjs.add hrest

/-! ## Coordinate derivatives are directional Fréchet derivatives -/

/-- The defining identity of this file: the `i`th coordinate derivative is the Fréchet
derivative of the coordinate representation in the direction of the `i`th standard basis
vector. -/
theorem cliffordCoordinates_smoothPartial_apply (i : Fin n)
    (f : EuclideanPoint n → EuclideanCliffordAlgebra n) (x : EuclideanPoint n)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    cliffordCoordinates (smoothPartial i f) x =
      fderiv ℝ (cliffordCoordinates f) x (standardBasisVector i) := by
  have hupdate : HasDerivAt (Function.update x i) (standardBasisVector i) (x i) :=
    hasDerivAt_update x i (x i)
  have hx : Function.update x i (x i) = x := Function.update_eq_self i x
  have hg : HasFDerivAt (cliffordCoordinates f) (fderiv ℝ (cliffordCoordinates f) x)
      (Function.update x i (x i)) := by
    rw [hx]
    exact hf.hasFDerivAt
  have hcomp :
      HasDerivAt (fun t : ℝ => cliffordCoordinates f (Function.update x i t))
        (fderiv ℝ (cliffordCoordinates f) x (standardBasisVector i)) (x i) :=
    hg.comp_hasDerivAt (x i) hupdate
  funext s
  have hs :
      HasDerivAt (fun t : ℝ => cliffordCoordinates f (Function.update x i t) s)
        (fderiv ℝ (cliffordCoordinates f) x (standardBasisVector i) s) (x i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Finset (Fin n) => ℝ)
      s).hasFDerivAt.comp_hasDerivAt (x i) hcomp
  simp only [cliffordCoordinates_apply, smoothPartial, LinearEquiv.apply_symm_apply]
  exact hs.deriv

/-- **The coordinate derivative is the Fréchet derivative along `e_i`.** -/
theorem smoothPartial_eq_fderiv (i : Fin n) {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n}
    (hf : DifferentiableAt ℝ (fun y => euclideanCliffordCoordinateEquiv n (f y)) x) :
    smoothPartial i f x = (euclideanCliffordCoordinateEquiv n).symm
      (fderiv ℝ (fun y => euclideanCliffordCoordinateEquiv n (f y)) x (Pi.single i 1)) := by
  have h := cliffordCoordinates_smoothPartial_apply i f x hf
  rw [cliffordCoordinates_apply] at h
  apply (euclideanCliffordCoordinateEquiv n).injective
  rw [h, LinearEquiv.apply_symm_apply]
  rfl

/-- The coordinate representation of a `C¹` Clifford-valued function is differentiable. -/
theorem CliffordContDiff.differentiable_cliffordCoordinates
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 1 f) :
    Differentiable ℝ (cliffordCoordinates f) :=
  ContDiff.differentiable hf one_ne_zero

/-- The coordinate representation of a smooth Clifford-valued function is differentiable. -/
theorem CliffordSmooth.differentiable_cliffordCoordinates
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f) :
    Differentiable ℝ (cliffordCoordinates f) :=
  (hf.cliffordContDiff 1).differentiable_cliffordCoordinates

/-- The Fréchet derivative of the coordinate representation of a smooth function is smooth. -/
theorem CliffordSmooth.contDiff_fderiv_cliffordCoordinates
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f) :
    ContDiff ℝ ∞ (fderiv ℝ (cliffordCoordinates f)) :=
  ContDiff.fderiv_right hf (by simp)

theorem cliffordCoordinates_smoothPartial_of_cliffordContDiff (i : Fin n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 1 f) :
    cliffordCoordinates (smoothPartial i f) =
      fun x => fderiv ℝ (cliffordCoordinates f) x (standardBasisVector i) := by
  funext x
  exact cliffordCoordinates_smoothPartial_apply i f x
    (hf.differentiable_cliffordCoordinates x)

theorem cliffordCoordinates_smoothPartial (i : Fin n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f) :
    cliffordCoordinates (smoothPartial i f) =
      fun x => fderiv ℝ (cliffordCoordinates f) x (standardBasisVector i) :=
  cliffordCoordinates_smoothPartial_of_cliffordContDiff i (hf.cliffordContDiff 1)

/-- Coordinate differentiation lowers the regularity by one: it sends `C^(k+1)` functions to
`C^k` functions. -/
theorem CliffordContDiff.smoothPartial {k : ℕ}
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff (k + 1) f)
    (i : Fin n) : CliffordContDiff k (smoothPartial i f) := by
  rw [cliffordContDiff_iff, cliffordCoordinates_smoothPartial_of_cliffordContDiff i
    (hf.of_le (by omega))]
  have hfd : ContDiff ℝ k (fderiv ℝ (cliffordCoordinates f)) :=
    ContDiff.fderiv_right hf (by push_cast; exact le_rfl)
  exact (ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n)
    (standardBasisVector i)).contDiff.comp hfd

/-- Coordinate differentiation preserves smoothness. -/
theorem CliffordSmooth.smoothPartial
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f) (i : Fin n) :
    CliffordSmooth (smoothPartial i f) := by
  rw [cliffordSmooth_iff, cliffordCoordinates_smoothPartial i hf]
  exact (ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n)
    (standardBasisVector i)).contDiff.comp hf.contDiff_fderiv_cliffordCoordinates

/-! ## Linearity of coordinate differentiation -/

@[simp]
theorem smoothPartial_const (i : Fin n) (a : EuclideanCliffordAlgebra n) :
    smoothPartial i (fun _ : EuclideanPoint n => a) = fun _ => 0 := by
  funext x
  simp only [smoothPartial, deriv_const]
  exact map_zero _

/-- Coordinate derivatives commute with negation, for any function. -/
theorem smoothPartial_neg {m : ℕ} (i : Fin m)
    (g : EuclideanPoint m → EuclideanCliffordAlgebra m) :
    smoothPartial i (fun x => -g x) = fun x => -smoothPartial i g x := by
  funext x
  simp only [smoothPartial, map_neg, Pi.neg_apply]
  rw [← map_neg]
  congr 1
  funext s
  exact deriv.neg

theorem smoothPartial_comp_linearMap_of_cliffordContDiff (i : Fin n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 1 f)
    (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n) :
    smoothPartial i (fun x => L (f x)) = fun x => L (smoothPartial i f x) := by
  apply cliffordCoordinates_injective
  rw [cliffordCoordinates_smoothPartial_of_cliffordContDiff i (hf.comp_linearMap L),
    cliffordCoordinates_comp_linearMap, cliffordCoordinates_comp_linearMap,
    cliffordCoordinates_smoothPartial_of_cliffordContDiff i hf]
  funext x
  have hchain :
      fderiv ℝ (fun y => cliffordCoordinateMap L (cliffordCoordinates f y)) x =
        (cliffordCoordinateMap L).comp (fderiv ℝ (cliffordCoordinates f) x) :=
    ((cliffordCoordinateMap L).hasFDerivAt.comp x
      (hf.differentiable_cliffordCoordinates x).hasFDerivAt).fderiv
  rw [hchain]
  rfl

theorem smoothPartial_comp_linearMap (i : Fin n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f)
    (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n) :
    smoothPartial i (fun x => L (f x)) = fun x => L (smoothPartial i f x) :=
  smoothPartial_comp_linearMap_of_cliffordContDiff i (hf.cliffordContDiff 1) L

/-- Coordinate differentiation commutes with left Clifford multiplication by a constant, for
`C¹` functions. -/
theorem smoothPartial_clifford_smul_of_cliffordContDiff (i : Fin n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 1 f)
    (a : EuclideanCliffordAlgebra n) :
    smoothPartial i (fun x => a • f x) = fun x => a • smoothPartial i f x :=
  smoothPartial_comp_linearMap_of_cliffordContDiff i hf (LinearMap.mulLeft ℝ a)

/-- Coordinate differentiation commutes with left Clifford multiplication by a constant. -/
theorem smoothPartial_clifford_smul (i : Fin n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f)
    (a : EuclideanCliffordAlgebra n) :
    smoothPartial i (fun x => a • f x) = fun x => a • smoothPartial i f x :=
  smoothPartial_clifford_smul_of_cliffordContDiff i (hf.cliffordContDiff 1) a

/-- Coordinate differentiation is additive on `C¹` functions. -/
theorem smoothPartial_add_of_cliffordContDiff (i : Fin n)
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordContDiff 1 f) (hg : CliffordContDiff 1 g) :
    smoothPartial i (fun x => f x + g x) =
      fun x => smoothPartial i f x + smoothPartial i g x := by
  apply cliffordCoordinates_injective
  rw [cliffordCoordinates_smoothPartial_of_cliffordContDiff i (hf.add hg),
    cliffordCoordinates_add]
  funext x
  rw [fderiv_add (hf.differentiable_cliffordCoordinates x)
    (hg.differentiable_cliffordCoordinates x)]
  have hfp := congrFun (cliffordCoordinates_smoothPartial_of_cliffordContDiff i hf) x
  have hgp := congrFun (cliffordCoordinates_smoothPartial_of_cliffordContDiff i hg) x
  simp only [cliffordCoordinates_apply] at hfp hgp
  simp [hfp, hgp]

/-- Coordinate differentiation is additive on smooth functions. -/
theorem smoothPartial_add (i : Fin n)
    {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hf : CliffordSmooth f) (hg : CliffordSmooth g) :
    smoothPartial i (fun x => f x + g x) =
      fun x => smoothPartial i f x + smoothPartial i g x :=
  smoothPartial_add_of_cliffordContDiff i (hf.cliffordContDiff 1) (hg.cliffordContDiff 1)

/-- Coordinate differentiation commutes with finite pointwise sums of `C¹` functions. -/
theorem smoothPartial_sum_of_cliffordContDiff (i : Fin n) {ι : Type*} (s : Finset ι)
    {g : ι → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ∀ j ∈ s, CliffordContDiff 1 (g j)) :
    smoothPartial i (fun x => ∑ j ∈ s, g j x) =
      fun x => ∑ j ∈ s, smoothPartial i (g j) x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert j s hj ih =>
      have hsum : (fun x => ∑ k ∈ insert j s, g k x) =
          fun x => g j x + ∑ k ∈ s, g k x := by
        funext x
        rw [Finset.sum_insert hj]
      rw [hsum, smoothPartial_add_of_cliffordContDiff i (hg j (Finset.mem_insert_self j s))
          (CliffordContDiff.sum s fun k hk => hg k (Finset.mem_insert_of_mem hk)),
        ih fun k hk => hg k (Finset.mem_insert_of_mem hk)]
      funext x
      rw [Finset.sum_insert hj]

/-- Coordinate differentiation commutes with finite pointwise sums of smooth functions. -/
theorem smoothPartial_sum (i : Fin n) {ι : Type*} (s : Finset ι)
    {g : ι → EuclideanPoint n → EuclideanCliffordAlgebra n}
    (hg : ∀ j ∈ s, CliffordSmooth (g j)) :
    smoothPartial i (fun x => ∑ j ∈ s, g j x) =
      fun x => ∑ j ∈ s, smoothPartial i (g j) x :=
  smoothPartial_sum_of_cliffordContDiff i s fun j hj => (hg j hj).cliffordContDiff 1

/-! ## The second coordinate derivative -/

/-- Iterating the identification: for a `C²` function, two coordinate derivatives are the
second Fréchet derivative evaluated at the two corresponding basis directions. -/
theorem cliffordCoordinates_smoothPartial_smoothPartial_of_cliffordContDiff (i j : Fin n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 2 f)
    (x : EuclideanPoint n) :
    cliffordCoordinates (smoothPartial i (smoothPartial j f)) x =
      fderiv ℝ (fderiv ℝ (cliffordCoordinates f)) x
        (standardBasisVector i) (standardBasisVector j) := by
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ (cliffordCoordinates f)) x :=
    ((ContDiff.fderiv_right (m := 1) hf (by norm_num)).differentiable one_ne_zero) x
  have hchain :
      fderiv ℝ (fun y => fderiv ℝ (cliffordCoordinates f) y (standardBasisVector j)) x =
        (ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n)
          (standardBasisVector j)).comp
          (fderiv ℝ (fderiv ℝ (cliffordCoordinates f)) x) :=
    ((ContinuousLinearMap.apply ℝ (EuclideanCliffordCoordinates n)
      (standardBasisVector j)).hasFDerivAt.comp x hfderiv.hasFDerivAt).fderiv
  rw [cliffordCoordinates_smoothPartial_apply i _ x
      ((CliffordContDiff.smoothPartial (k := 1) hf j).differentiable_cliffordCoordinates x),
    cliffordCoordinates_smoothPartial_of_cliffordContDiff j (hf.of_le (by norm_num)), hchain]
  rfl

/-- Iterating the identification: two coordinate derivatives are the second Fréchet
derivative evaluated at the two corresponding basis directions. -/
theorem cliffordCoordinates_smoothPartial_smoothPartial (i j : Fin n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f)
    (x : EuclideanPoint n) :
    cliffordCoordinates (smoothPartial i (smoothPartial j f)) x =
      fderiv ℝ (fderiv ℝ (cliffordCoordinates f)) x
        (standardBasisVector i) (standardBasisVector j) :=
  cliffordCoordinates_smoothPartial_smoothPartial_of_cliffordContDiff i j
    (hf.cliffordContDiff 2) x

/-- **Clairaut's theorem at its classical regularity**: coordinate derivatives commute on `C²`
functions.  This is the symmetry of the second Fréchet derivative,
`ContDiffAt.isSymmSndFDerivAt`, which needs exactly `C²` over `ℝ`. -/
theorem smoothPartial_comm_of_cliffordContDiff (i j : Fin n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordContDiff 2 f) :
    smoothPartial i (smoothPartial j f) = smoothPartial j (smoothPartial i f) := by
  apply cliffordCoordinates_injective
  funext x
  have hfc : ContDiff ℝ 2 (cliffordCoordinates f) := hf
  have hsymm : IsSymmSndFDerivAt ℝ (cliffordCoordinates f) x :=
    hfc.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [cliffordCoordinates_smoothPartial_smoothPartial_of_cliffordContDiff i j hf x,
    cliffordCoordinates_smoothPartial_smoothPartial_of_cliffordContDiff j i hf x]
  exact hsymm.eq _ _

/-- Coordinate derivatives commute on smooth functions: the `C^∞` case of
`smoothPartial_comm_of_cliffordContDiff`. -/
theorem smoothPartial_comm (i j : Fin n)
    {f : EuclideanPoint n → EuclideanCliffordAlgebra n} (hf : CliffordSmooth f) :
    smoothPartial i (smoothPartial j f) = smoothPartial j (smoothPartial i f) :=
  smoothPartial_comm_of_cliffordContDiff i j (hf.cliffordContDiff 2)

end CliffordAnalysis
