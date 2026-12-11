/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Smooth.Local
public import CliffordAnalysis.Polynomial.RightDirac

/-!
# The smooth right Dirac operator, and left/right duality

`Polynomial/RightDirac.lean` supplies the right Dirac operator on polynomials,
`D_r f = ∑ᵢ (∂ᵢ f) eᵢ`, and derives everything about it from one identity: grade reversion
intertwines the two operators.  This file does the same on smooth functions, **pointwise and
locally**, so that it applies to functions smooth only near a point, such as the Cauchy kernel.

* `smoothRightDirac f x = ∑ᵢ (∂ᵢ f)(x) eᵢ`;
* `reverse_smoothDirac_apply`: `reverse (D f)(x) = D_r (reverse ∘ f)(x)` wherever the
  coordinates of `f` are differentiable at `x`;
* `SmoothRightMonogenicAt`, `SmoothRightMonogenicOnNhd`: the right analogues of the local
  predicates of `Smooth/Local.lean`, with the same smoothness conjunct and the same germ locality;
* `smoothRightMonogenicAt_smoothReverse_iff`: reversion is a bijection between the left and the
  right monogenic functions at a point — the classical left/right duality;
* `SmoothRightMonogenicOnNhd.harmonicOnNhd`: right monogenic functions on an open set are
  harmonic there, obtained through the duality from the left theorem rather than reproved.

The polynomial and smooth operators agree under realization
(`smoothRightDirac_cliffordPolynomialRealize`), so the polynomial witness that the two Dirac
operators differ (`Examples/RightDirac.lean`) transfers: `smoothDirac ≠ smoothRightDirac`.

The one pointwise ingredient is `smoothPartial_comp_linearMap_apply`: a coordinate derivative
commutes with a real-linear map of the Clifford coefficient at any point where the coordinates are
differentiable.  `Smooth/FDeriv.lean` has the global version, which needs `CliffordSmooth`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ContDiff

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
  {Ω : Set (EuclideanPoint n)} {x : EuclideanPoint n}

/-- Pointwise form of `smoothPartial_comp_linearMap`: only differentiability at `x` is needed. -/
theorem smoothPartial_comp_linearMap_apply (i : Fin n)
    (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n)
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothPartial i (fun y => L (f y)) x = L (smoothPartial i f x) := by
  have hLf : DifferentiableAt ℝ (cliffordCoordinates (fun y => L (f y))) x := by
    rw [cliffordCoordinates_comp_linearMap]
    exact (cliffordCoordinateMap L).differentiableAt.comp x hf
  apply (euclideanCliffordCoordinateEquiv n).injective
  have h1 := cliffordCoordinates_smoothPartial_apply i (fun y => L (f y)) x hLf
  have h2 := cliffordCoordinates_smoothPartial_apply i f x hf
  simp only [cliffordCoordinates_apply] at h1 h2
  rw [h1, ← cliffordCoordinateMap_apply, h2, cliffordCoordinates_comp_linearMap]
  have hchain :
      fderiv ℝ (fun y => cliffordCoordinateMap L (cliffordCoordinates f y)) x =
        (cliffordCoordinateMap L).comp (fderiv ℝ (cliffordCoordinates f) x) :=
    ((cliffordCoordinateMap L).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  rw [hchain]
  rfl

/-- `D(−h) = −D h` where `h` is differentiable. -/
theorem smoothDirac_neg_apply {h : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hd : DifferentiableAt ℝ (cliffordCoordinates h) x) :
    smoothDirac (fun y => -h y) x = -smoothDirac h x := by
  simp only [smoothDirac, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := smoothPartial_comp_linearMap_apply j (-LinearMap.id) hd
  simp only [LinearMap.neg_apply, LinearMap.id_apply] at this
  rw [this, smul_neg]

/-- `D (f c) = (D f) c` for a constant `c`, at a point where the coordinates are differentiable. -/
theorem smoothDirac_mul_const_apply {m : ℕ} {f : EuclideanPoint m → EuclideanCliffordAlgebra m}
    {x : EuclideanPoint m} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x)
    (c : EuclideanCliffordAlgebra m) :
    smoothDirac (fun z => f z * c) x = smoothDirac f x * c := by
  simp only [smoothDirac, Finset.sum_mul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun z => f z * c) = fun z => LinearMap.mulRight ℝ c (f z) from rfl,
    smoothPartial_comp_linearMap_apply i _ hf, LinearMap.mulRight_apply, mul_assoc]

/-- `D (c f) = c D f` at a point where the coordinates are differentiable. -/
theorem smoothDirac_const_smul_apply {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {x : EuclideanPoint n} (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) (c : ℝ) :
    smoothDirac (fun y => c • f y) x = c • smoothDirac f x := by
  simp only [smoothDirac, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show (fun y => c • f y) = fun y => (c • LinearMap.id : EuclideanCliffordAlgebra n →ₗ[ℝ] _) (f y)
    from rfl, smoothPartial_comp_linearMap_apply i _ hf]
  simp

/-- `c f` is monogenic where `f` is, `c` real. -/
theorem SmoothMonogenicOnNhd.const_smul {n : ℕ} {f : EuclideanPoint n → EuclideanCliffordAlgebra n}
    {Ω : Set (EuclideanPoint n)} (hΩ : IsOpen Ω) (hf : SmoothMonogenicOnNhd f Ω) (c : ℝ) :
    SmoothMonogenicOnNhd (fun x => c • f x) Ω := by
  rw [smoothMonogenicOnNhd_iff_of_isOpen hΩ] at hf ⊢
  refine ⟨?_, fun x hx => ?_⟩
  · have h : cliffordCoordinates (fun x => c • f x) = c • cliffordCoordinates f := by
      funext x; simp [cliffordCoordinates_apply]
    unfold CliffordSmoothOn at hf ⊢
    rw [h]; exact hf.1.const_smul c
  · have hd : DifferentiableAt ℝ (cliffordCoordinates f) x :=
      ((hf.1 x hx).contDiffAt (hΩ.mem_nhds hx)).differentiableAt (by simp)
    rw [smoothDirac_const_smul_apply hd, hf.2 hx, Pi.zero_apply, smul_zero]

/-- The smooth right Dirac operator `D_r f = ∑ᵢ (∂ᵢ f) eᵢ`, generators on the right. -/
def smoothRightDirac (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => ∑ i : Fin n,
    smoothPartial i f x * CliffordAlgebra.ι (euclideanQuadraticForm n) (standardBasisVector i)

/-- Grade reversion applied pointwise to the values of a function. -/
def smoothReverse (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    EuclideanPoint n → EuclideanCliffordAlgebra n :=
  fun x => CliffordAlgebra.reverse (f x)

@[simp]
theorem smoothReverse_smoothReverse (f : EuclideanPoint n → EuclideanCliffordAlgebra n) :
    smoothReverse (smoothReverse f) = f := by
  funext x
  simp [smoothReverse]

/-- Reversion preserves differentiability of the coordinates. -/
theorem differentiableAt_cliffordCoordinates_smoothReverse
    (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    DifferentiableAt ℝ (cliffordCoordinates (smoothReverse f)) x := by
  change DifferentiableAt ℝ (cliffordCoordinates (fun y => CliffordAlgebra.reverse (f y))) x
  rw [cliffordCoordinates_comp_linearMap]
  exact (cliffordCoordinateMap _).differentiableAt.comp x hf

/-- Reversion preserves smoothness at a point. -/
theorem CliffordSmoothAt.smoothReverse (hf : CliffordSmoothAt f x) :
    CliffordSmoothAt (smoothReverse f) x := by
  change ContDiffAt ℝ ∞ (cliffordCoordinates (fun y => CliffordAlgebra.reverse (f y))) x
  rw [cliffordCoordinates_comp_linearMap]
  exact (cliffordCoordinateMap _).contDiff.contDiffAt.comp x hf

@[simp]
theorem cliffordSmoothAt_smoothReverse_iff :
    CliffordSmoothAt (smoothReverse f) x ↔ CliffordSmoothAt f x :=
  ⟨fun h => by simpa using h.smoothReverse, fun h => h.smoothReverse⟩

/-- **Reversion intertwines the two Dirac operators**, pointwise: `reverse (D f)(x) =
D_r (reverse ∘ f)(x)` wherever the coordinates of `f` are differentiable at `x`. -/
theorem reverse_smoothDirac_apply (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    CliffordAlgebra.reverse (smoothDirac f x) = smoothRightDirac (smoothReverse f) x := by
  simp only [smoothDirac, smoothRightDirac, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show smoothReverse f = fun y => CliffordAlgebra.reverse (f y) from rfl,
    smoothPartial_comp_linearMap_apply i _ hf, smul_eq_mul,
    CliffordAlgebra.reverse.map_mul, CliffordAlgebra.reverse_ι]

/-- The right Dirac operator is reversion-conjugate to the left one. -/
theorem smoothRightDirac_apply_eq_reverse (hf : DifferentiableAt ℝ (cliffordCoordinates f) x) :
    smoothRightDirac f x = CliffordAlgebra.reverse (smoothDirac (smoothReverse f) x) := by
  rw [reverse_smoothDirac_apply (differentiableAt_cliffordCoordinates_smoothReverse hf),
    smoothReverse_smoothReverse]

/-! ## Realization and right multiplication by a constant -/

/-- Realization intertwines right multiplication by a constant: `(P a)(x) = P(x) a`. -/
theorem cliffordPolynomialRealize_polynomialRightMul (a : EuclideanCliffordAlgebra n)
    (P : CliffordPolynomial n) (x : EuclideanPoint n) :
    cliffordPolynomialRealize n (polynomialRightMul a P) x =
      cliffordPolynomialRealize n P x * a := by
  induction P using TensorProduct.inductionOn with
  | tmul b p =>
      change cliffordPolynomialRealize n (polynomialRightMul a (CliffordPolynomial.tmul b p)) x =
        cliffordPolynomialRealize n (CliffordPolynomial.tmul b p) x * a
      rw [polynomialRightMul_tmul, cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul,
        smul_mul_assoc]
  | add P Q hP hQ => simp only [map_add, Pi.add_apply, hP, hQ, add_mul]

/-! ## Agreement with the polynomial right Dirac operator -/

/-- Realization commutes with reversion of the Clifford coefficient. -/
theorem smoothReverse_cliffordPolynomialRealize (P : CliffordPolynomial n) :
    smoothReverse (cliffordPolynomialRealize n P) =
      cliffordPolynomialRealize n (polynomialReverse P) := by
  funext x
  induction P using TensorProduct.inductionOn with
  | tmul a p =>
      rw [polynomialReverse_tmul]
      change CliffordAlgebra.reverse
        (cliffordPolynomialRealize n (CliffordPolynomial.tmul a p) x) = _
      rw [cliffordPolynomialRealize_tmul, cliffordPolynomialRealize_tmul, map_smul]
  | add P Q hP hQ =>
      change CliffordAlgebra.reverse (cliffordPolynomialRealize n (P + Q) x) = _
      rw [map_add, map_add]
      change CliffordAlgebra.reverse (cliffordPolynomialRealize n P x +
        cliffordPolynomialRealize n Q x) = _
      rw [map_add]
      rw [show CliffordAlgebra.reverse (cliffordPolynomialRealize n P x) =
          smoothReverse (cliffordPolynomialRealize n P) x from rfl,
        show CliffordAlgebra.reverse (cliffordPolynomialRealize n Q x) =
          smoothReverse (cliffordPolynomialRealize n Q) x from rfl, hP, hQ, map_add]
      rfl

/-- **Realization intertwines the polynomial and smooth right Dirac operators**, as
`smoothDirac_cliffordPolynomialRealize` does on the left. -/
theorem smoothRightDirac_cliffordPolynomialRealize (P : CliffordPolynomial n) :
    smoothRightDirac (cliffordPolynomialRealize n P) =
      cliffordPolynomialRealize n (polynomialRightDirac P) := by
  funext x
  rw [smoothRightDirac_apply_eq_reverse
      ((cliffordPolynomialRealize_smooth P).differentiable_cliffordCoordinates x),
    smoothReverse_cliffordPolynomialRealize, smoothDirac_cliffordPolynomialRealize,
    polynomialRightDirac_eq_reverse_conj]
  exact congrFun (smoothReverse_cliffordPolynomialRealize _) x

/-! ## Right monogenicity -/

/-- `f` is **right monogenic at `x`**: smooth at `x`, and `D_r f (x) = 0`.  The right analogue of
`SmoothMonogenicAt`, with the same load-bearing smoothness conjunct. -/
def SmoothRightMonogenicAt (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint n) : Prop :=
  CliffordSmoothAt f x ∧ smoothRightDirac f x = 0

/-- `f` is right monogenic at every point of `Ω`; a germ condition, as `SmoothMonogenicOnNhd`. -/
def SmoothRightMonogenicOnNhd (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (Ω : Set (EuclideanPoint n)) : Prop :=
  ∀ x ∈ Ω, SmoothRightMonogenicAt f x

/-- **Left/right duality at a point**: `reverse ∘ f` is right monogenic at `x` iff `f` is
(left) monogenic at `x`. -/
theorem smoothRightMonogenicAt_smoothReverse_iff :
    SmoothRightMonogenicAt (smoothReverse f) x ↔ SmoothMonogenicAt f x := by
  constructor
  · rintro ⟨hs, hD⟩
    have hf : CliffordSmoothAt f x := cliffordSmoothAt_smoothReverse_iff.mp hs
    refine ⟨hf, ?_⟩
    have hdiff : DifferentiableAt ℝ (cliffordCoordinates f) x :=
      hf.differentiableAt (by simp)
    rw [← reverse_smoothDirac_apply hdiff] at hD
    simpa using congrArg CliffordAlgebra.reverse hD
  · rintro ⟨hf, hD⟩
    refine ⟨hf.smoothReverse, ?_⟩
    rw [← reverse_smoothDirac_apply (hf.differentiableAt (by simp)), hD, map_zero]

/-- The duality read the other way: `f` is right monogenic at `x` iff `reverse ∘ f` is left
monogenic there. -/
theorem smoothRightMonogenicAt_iff_smoothMonogenicAt_smoothReverse :
    SmoothRightMonogenicAt f x ↔ SmoothMonogenicAt (smoothReverse f) x := by
  simpa using (smoothRightMonogenicAt_smoothReverse_iff (f := smoothReverse f) (x := x))

theorem smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse :
    SmoothRightMonogenicOnNhd f Ω ↔ SmoothMonogenicOnNhd (smoothReverse f) Ω :=
  forall₂_congr fun _ _ => smoothRightMonogenicAt_iff_smoothMonogenicAt_smoothReverse

/-- **Right monogenic functions on an open set are harmonic there**, through the duality. -/
theorem SmoothRightMonogenicOnNhd.harmonicOnNhd (hf : SmoothRightMonogenicOnNhd f Ω)
    (hΩ : IsOpen Ω) :
    InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 f) ((euclideanSpaceEquiv n) ⁻¹' Ω) := by
  have h := (smoothRightMonogenicOnNhd_iff_smoothMonogenicOnNhd_smoothReverse.mp hf).harmonicOnNhd
    hΩ
  intro y hy
  have hL := (h y hy).comp_CLM (cliffordCoordinateMap CliffordAlgebra.reverse)
  convert hL using 1
  funext z
  simp [cliffordCoordinatesL2, smoothReverse]

end CliffordAnalysis
