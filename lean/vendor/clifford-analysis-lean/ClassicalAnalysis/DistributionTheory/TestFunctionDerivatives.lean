/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Distribution.TestFunction

/-!
# The derivatives of a test function

Clifford-free, on a real normed space `E`.

* `testIteratedDeriv` — `x ↦ Dⁱφ(x)(w)`, the derivative of a test function in the directions
  `w : Fin i → E`, as a test function;
* `testIterDeriv` — `∂_{v₁} ⋯ ∂_{v_j} φ`, the derivative of a test function along a list of
  directions, by iterated line derivatives; `testIterDeriv_ofFn` — the two agree,
  `∂_{w₀} ⋯ ∂_{w_{i−1}} φ = Dⁱφ(·)(w)`;
* `locallyIntegrable_clm_comp` — a continuous linear image of a locally integrable function is
  locally integrable.

Moved here on 2026-12-07 from `ClassicalAnalysis/DistributionTheory/SingularWeakDerivative.lean`
(`testIteratedDeriv`) and `ClassicalAnalysis/DistributionTheory/ValueMapsDerivatives.lean`
(`testIterDeriv`, `locallyIntegrable_clm_comp`), which both import this module.
-/

@[expose] public section

noncomputable section

open MeasureTheory TopologicalSpace
open scoped ContDiff Distributions

namespace ClassicalAnalysis

/-- A continuous linear image of a locally integrable function is locally integrable. -/
theorem locallyIntegrable_clm_comp {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
    {μ : Measure X} {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] (A : F₁ →L[ℝ] F₂) {h : X → F₁}
    (hh : LocallyIntegrable h μ) : LocallyIntegrable (fun x => A (h x)) μ := fun x => by
  obtain ⟨s, hs, hi⟩ := hh x
  exact ⟨s, hs, A.integrable_comp hi⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem tsupport_iteratedFDeriv_apply_subset {φ : E → ℝ} (i : ℕ) (w : Fin i → E) :
    tsupport (fun x => iteratedFDeriv ℝ i φ x w) ⊆ tsupport φ :=
  (tsupport_comp_subset (g := fun A : E [×i]→L[ℝ] ℝ => A w) (by simp)
    (iteratedFDeriv ℝ i φ)).trans (tsupport_iteratedFDeriv_subset i)

/-- **`x ↦ Dⁱφ(x)(w)` as a test function on `Ω`.** -/
def testIteratedDeriv {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) (i : ℕ) (w : Fin i → E) : 𝓓(Ω, ℝ) :=
  ⟨fun x => iteratedFDeriv ℝ i φ x w,
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin i => E) ℝ w).contDiff.comp
      (ContDiff.iteratedFDeriv_right (m := ∞) (i := i) φ.contDiff (by simp)),
    φ.hasCompactSupport.mono' ((subset_tsupport _).trans (tsupport_iteratedFDeriv_apply_subset i w)),
    (tsupport_iteratedFDeriv_apply_subset i w).trans φ.tsupport_subset⟩

@[simp]
theorem testIteratedDeriv_apply {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) (i : ℕ) (w : Fin i → E) (x : E) :
    testIteratedDeriv φ i w x = iteratedFDeriv ℝ i φ x w := rfl

variable {Ω : Opens E}

/-- The derivative `∂_{v₁} ⋯ ∂_{v_j}` of a test function along a list of directions. -/
def testIterDeriv (l : List E) (φ : 𝓓(Ω, ℝ)) : 𝓓(Ω, ℝ) :=
  l.foldr (fun v ψ => TestFunction.lineDerivCLM ℝ v ψ) φ

/-- **The iterated line derivatives are the iterated Fréchet derivative**:
`∂_{w₀} ⋯ ∂_{w_{i−1}} φ = Dⁱφ(·)(w)`. -/
theorem testIterDeriv_ofFn (φ : 𝓓(Ω, ℝ)) {i : ℕ} (w : Fin i → E) :
    testIterDeriv (List.ofFn w) φ = testIteratedDeriv φ i w := by
  induction i generalizing φ with
  | zero => ext x; simp [testIterDeriv]
  | succ i ih =>
    ext x
    rw [List.ofFn_succ]
    have hd : Differentiable ℝ (iteratedFDeriv ℝ i (⇑φ)) :=
      φ.contDiff.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top i)
    change (TestFunction.lineDerivCLM ℝ (w 0)
      (testIterDeriv (List.ofFn fun j => w j.succ) φ) : 𝓓(Ω, ℝ)) x = _
    rw [ih, TestFunction.lineDerivCLM_apply_of_le le_top, testIteratedDeriv_apply,
      iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply (hd x)]
    exact ((testIteratedDeriv φ i fun j => w j.succ).contDiff.differentiable
      (by simp) x).lineDeriv_eq_fderiv

end ClassicalAnalysis
