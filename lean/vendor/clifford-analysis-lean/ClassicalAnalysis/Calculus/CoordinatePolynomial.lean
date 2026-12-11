/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Polynomials in coordinates: density, homogeneity and smoothness

* `aeval_range_separatesPoints`, `aeval_range_topologicalClosure_eq_top`,
  `denseRange_aeval_of_injective` — **Stone–Weierstrass for polynomials in coordinates**: on a
  compact space, real polynomials in finitely or infinitely many continuous coordinate functions
  that together separate points are dense in `C(X, ℝ)`.  The sphere (`SphericalHarmonics/Completeness.lean`)
  and the closed ball (`Ball/CliffordGegenbauerCompleteness.lean`) are the two instances.
* `eval_smul_of_isHomogeneous` — `R(cz) = cᵏ R(z)` for `R` homogeneous of degree `k`.
* `multilinearPoly`, `eval_multilinearPoly`, `isHomogeneous_multilinearPoly` — a `k`-linear form
  on `𝕜ⁿ` on the diagonal, `x ↦ f(x, …, x)`, as a polynomial homogeneous of degree `k`: the
  homogeneous terms of a power series, real (`ClassicalAnalysis/Forms/HomogeneousExpansion.lean`) or complex
  (`ClassicalAnalysis/LieBall/Taylor.lean`).
* `contDiff_eval_mvPolynomial`, `differentiable_eval_mvPolynomial` — a polynomial function on
  `𝕜^σ` is smooth, over any nontrivially normed field.

Clifford-free; stated so that they can be offered to mathlib as they stand.
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

/-! ## Stone–Weierstrass for polynomials in coordinates -/

section StoneWeierstrass

variable {X : Type*} [TopologicalSpace X] {ι : Type*}

/-- Polynomials in coordinate functions that jointly separate points separate points. -/
theorem aeval_range_separatesPoints (c : ι → C(X, ℝ))
    (hc : Function.Injective fun x i => c i x) :
    (MvPolynomial.aeval c : MvPolynomial ι ℝ →ₐ[ℝ] C(X, ℝ)).range.SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (fun h => hxy (hc h))
  exact ⟨c i, ⟨c i, ⟨MvPolynomial.X i, by simp⟩, rfl⟩, hi⟩

variable [CompactSpace X]

/-- **Stone–Weierstrass in coordinates**: on a compact space, the polynomials in continuous
coordinate functions that jointly separate points form a dense subalgebra of `C(X, ℝ)`. -/
theorem aeval_range_topologicalClosure_eq_top (c : ι → C(X, ℝ))
    (hc : Function.Injective fun x i => c i x) :
    (MvPolynomial.aeval c : MvPolynomial ι ℝ →ₐ[ℝ] C(X, ℝ)).range.topologicalClosure = ⊤ :=
  ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _
    (aeval_range_separatesPoints c hc)

/-- The same density, as a `DenseRange`. -/
theorem denseRange_aeval_of_injective (c : ι → C(X, ℝ))
    (hc : Function.Injective fun x i => c i x) :
    DenseRange (MvPolynomial.aeval c : MvPolynomial ι ℝ →ₐ[ℝ] C(X, ℝ)) := by
  have h := congrArg (fun A : Subalgebra ℝ C(X, ℝ) => (A : Set C(X, ℝ)))
    (aeval_range_topologicalClosure_eq_top c hc)
  simp only [Subalgebra.topologicalClosure_coe, Algebra.coe_top] at h
  rw [DenseRange, dense_iff_closure_eq, ← AlgHom.coe_range, h]

end StoneWeierstrass

/-- **Homogeneity**: `R(cz) = cᵏ R(z)` for `R` homogeneous of degree `k`. -/
theorem eval_smul_of_isHomogeneous {K : Type*} [CommSemiring K] {m : ℕ} {R : MvPolynomial (Fin m) K}
    {k : ℕ} (hR : R.IsHomogeneous k) (c : K) (z : Fin m → K) :
    MvPolynomial.eval (c • z) R = c ^ k * MvPolynomial.eval z R := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdeg : k = ∑ i ∈ s.support, s i := hR.degree_eq_sum_deg_support hs
  have hprod : ∏ i ∈ s.support, (c • z) i ^ s i =
      c ^ (∑ i ∈ s.support, s i) * ∏ i ∈ s.support, z i ^ s i := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [hprod, ← hdeg]
  ring

/-! ## Multilinear maps on the diagonal as polynomials -/

section MultilinearPoly

open MvPolynomial

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n k : ℕ}

/-- **The polynomial `x ↦ f(x, …, x)`** of a `k`-linear form `f` on `𝕜ⁿ`:
`∑_{g : Fin k → Fin n} f(e_{g 1}, …, e_{g k}) x_{g 1} ⋯ x_{g k}`. -/
def multilinearPoly (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin k => Fin n → 𝕜) 𝕜) :
    MvPolynomial (Fin n) 𝕜 :=
  ∑ g : Fin k → Fin n, C (f fun i => Pi.single (g i) 1) * ∏ i, X (g i)

theorem eval_multilinearPoly (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin k => Fin n → 𝕜) 𝕜)
    (x : Fin n → 𝕜) : eval x (multilinearPoly f) = f fun _ => x := by
  classical
  have hx : x = ∑ j, x j • (Pi.single j 1 : Fin n → 𝕜) := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx]
  rw [f.map_sum]
  simp only [multilinearPoly, map_sum, map_mul, eval_C, map_prod, eval_X]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [f.map_smul_univ, smul_eq_mul, mul_comm]

theorem isHomogeneous_multilinearPoly
    (f : ContinuousMultilinearMap 𝕜 (fun _ : Fin k => Fin n → 𝕜) 𝕜) :
    (multilinearPoly f).IsHomogeneous k := by
  refine IsHomogeneous.sum _ _ _ fun g _ => ?_
  have h := (isHomogeneous_C (Fin n) (f fun i => Pi.single (g i) 1)).mul
    (IsHomogeneous.prod Finset.univ (fun i => X (g i)) (fun _ => 1) fun i _ =>
      isHomogeneous_X 𝕜 (g i))
  simpa using h

end MultilinearPoly

/-! ## Polynomial functions are smooth -/

section PolynomialSmooth

variable {𝕜 σ : Type*} [NontriviallyNormedField 𝕜] [Fintype σ]

/-- **A polynomial function on `𝕜^σ` is smooth**, of every order. -/
theorem contDiff_eval_mvPolynomial (p : MvPolynomial σ 𝕜) {k : WithTop ℕ∞} :
    ContDiff 𝕜 k fun x : σ → 𝕜 => MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (contDiff_apply 𝕜 (fun _ => 𝕜) i)

/-- A polynomial function on `𝕜^σ` is differentiable. -/
theorem differentiable_eval_mvPolynomial (p : MvPolynomial σ 𝕜) :
    Differentiable 𝕜 fun x : σ → 𝕜 => MvPolynomial.eval x p :=
  (contDiff_eval_mvPolynomial p (k := 1)).differentiable one_ne_zero

end PolynomialSmooth

end ClassicalAnalysis
