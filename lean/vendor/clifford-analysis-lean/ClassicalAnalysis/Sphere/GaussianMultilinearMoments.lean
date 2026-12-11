/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Sphere.Moments
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Integration by parts against the Gaussian for multilinear forms

Towards [DSS92, III.5.2, (5.8), p. 350] for all `j`: for a multilinear form `A` on `ℝ^m`, the
polynomial `x ↦ A(x, …, x)` times the Gaussian `e^{−|x|²/2}` is integrable, and integration by
parts in the direction `e_k`, with `∂_k e^{−|x|²/2} = −x_k e^{−|x|²/2}`, gives

`∫ x_k A(x, …, x) e^{−|x|²/2} dx = ∑_i ∫ A(x, …, e_k, …, x) e^{−|x|²/2} dx`  (`e_k` in slot `i`).

* `diag_eq_sum` — `A(x, …, x) = ∑_r (∏_l x_{r_l}) A(e_{r_1}, …, e_{r_n})`.
* `integrable_diag_mul_gaussian`, `integrable_coord_mul_diag_mul_gaussian` — integrability.
* `fderiv_gaussian_single` — `∂_k e^{−|x|²/2} = −x_k e^{−|x|²/2}`.
* `integral_coord_mul_diag_mul_gaussian` — **the integration by parts**.
* `multTrace`, `multTrace_apply` — `(tr B)(v) = ∑_k B(e_k, e_k, v)`.
* `diag_eq_sum_coord_mul`, `symm_update_eq` — `B(x, …, x) = ∑_k x_k B(e_k, x, …, x)`, and for
  symmetric `B` a vector in any later slot moves to the second one.
* `integral_diag_mul_gaussian_eq_trace` — **for symmetric `B` of order `n + 2`**,
  `∫ B(x, …, x) e^{−|x|²/2} = (n + 1) ∫ (tr B)(x, …, x) e^{−|x|²/2}`.
* `gaussianRadialConst`, `gaussianRadialConst_add_two`, `integral_diag_mul_gaussian_eq_sphere` —
  `∫ A(x, …, x) e^{−|x|²/2} = c(p) ∫_S A(ω, …, ω) dσ`, `c(p + 2) = (m + p) c(p)`.
* `sphere_diag_eq_trace` — **the trace recursion on the sphere**:
  `S_{n+2}(B) = (n + 1)/(n + m) S_n(tr B)`, `S_p(A) = ∫_{S^{m−1}} A(ω, …, ω) dσ`.
* `traceIter`, `sphere_diag_eq_traceIter`, `sphere_diag_eq_gamma_traceIter` — **iterating**: for
  every symmetric `A` of order `2j`,
  `∫_S A(ω, …, ω) dσ = σ (2j)! Γ(m/2)/(4^j j! Γ(m/2 + j)) tr^j A`.

## Deviations from the source

The source states (5.8) for `Δ^jδ`; here the sphere integral is computed for symmetric multilinear
forms, through the Gaussian rather than through spherical moments. Applying it to `A = D^{2j}φ(0)`
needs the symmetry of iterated derivatives of a smooth `φ`; with it, (5.8) for general `j` is
`ClassicalAnalysis/RadialDistribution/RadialPowerResidueLaplacianIterate.lean`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter

namespace ClassicalAnalysis

variable {m n : ℕ}

/-- **The expansion of `A(u_1, …, u_n)` in coordinates**. -/
theorem apply_eq_sum (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanPoint m) ℝ)
    (u : Fin n → EuclideanPoint m) :
    A u = ∑ r : Fin n → Fin m, (∏ l, u l (r l)) * A (fun l => Pi.single (r l) 1) := by
  classical
  conv_lhs => rw [show u = fun l => ∑ j, u l j • (Pi.single j 1 : EuclideanPoint m) from
    funext fun l => pi_eq_sum_univ' (u l)]
  rw [ContinuousMultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul]

/-- **The expansion of `A(x, …, x)` in coordinates**. -/
theorem diag_eq_sum (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanPoint m) ℝ)
    (x : EuclideanPoint m) :
    A (fun _ => x) = ∑ r : Fin n → Fin m, (∏ l, x (r l)) * A (fun l => Pi.single (r l) 1) :=
  apply_eq_sum A fun _ => x

/-- `A(x, …, x) e^{−|x|²/2}` is integrable. -/
theorem integrable_diag_mul_gaussian
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanPoint m) ℝ) :
    Integrable fun x : EuclideanPoint m => A (fun _ => x) * gaussian x := by
  simp only [diag_eq_sum, Finset.sum_mul]
  refine integrable_finsetSum _ fun r _ => ?_
  have h := (integrable_eval_mul_gaussian (n := m) (∏ l, MvPolynomial.X (r l))).const_mul
    (A (fun l => Pi.single (r l) 1))
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [MvPolynomial.eval_prod, MvPolynomial.eval_X]
  ring

/-- `x_k A(x, …, x) e^{−|x|²/2}` is integrable. -/
theorem integrable_coord_mul_diag_mul_gaussian
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanPoint m) ℝ) (k : Fin m) :
    Integrable fun x : EuclideanPoint m => x k * A (fun _ => x) * gaussian x := by
  simp only [diag_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine integrable_finsetSum _ fun r _ => ?_
  have h := (integrable_eval_mul_gaussian (n := m)
    (MvPolynomial.X k * ∏ l, MvPolynomial.X (r l))).const_mul (A (fun l => Pi.single (r l) 1))
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only [MvPolynomial.eval_mul, MvPolynomial.eval_prod, MvPolynomial.eval_X]
  ring

theorem differentiable_gaussian : Differentiable ℝ (gaussian : EuclideanPoint m → ℝ) := by
  unfold gaussian euclideanNormSq
  fun_prop

/-- `∂_k e^{−|x|²/2} = −x_k e^{−|x|²/2}`. -/
theorem fderiv_gaussian_single (x : EuclideanPoint m) (k : Fin m) :
    fderiv ℝ gaussian x (Pi.single k 1) = -(x k) * gaussian x := by
  classical
  have hl : HasDerivAt (fun t : ℝ => Function.update x k t) (Pi.single k 1) (x k) := by
    have hfun : (fun t : ℝ => Function.update x k t) =
        fun t => x + (t - x k) • (Pi.single k 1 : EuclideanPoint m) := by
      funext t i
      rcases eq_or_ne i k with rfl | hi <;> simp [*]
    rw [hfun]
    simpa using ((hasDerivAt_id (x k)).sub_const (x k)).smul_const
      (Pi.single k 1 : EuclideanPoint m) |>.const_add x
  have h1 := (differentiable_gaussian (Function.update x k (x k))).hasFDerivAt.comp_hasDerivAt
    (x k) hl
  rw [Function.update_eq_self] at h1
  exact h1.unique (hasDerivAt_gaussian_update x k)

/-- The derivative of `x ↦ A(x, …, x)` in the direction `v`:
`∑_i A(x, …, v, …, x)`. -/
theorem hasFDerivAt_diag (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanPoint m) ℝ)
    (x : EuclideanPoint m) :
    HasFDerivAt (fun y : EuclideanPoint m => A (fun _ => y))
      ((A.linearDeriv fun _ => x).comp
        (ContinuousLinearMap.pi fun _ : Fin n => ContinuousLinearMap.id ℝ (EuclideanPoint m)))
      x :=
  (A.hasFDerivAt (fun _ => x)).comp x (ContinuousLinearMap.hasFDerivAt
    (ContinuousLinearMap.pi fun _ : Fin n => ContinuousLinearMap.id ℝ (EuclideanPoint m)))

theorem fderiv_multilinearDiag_apply
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanPoint m) ℝ)
    (x v : EuclideanPoint m) :
    fderiv ℝ (fun y : EuclideanPoint m => A (fun _ => y)) x v =
      ∑ i, A (Function.update (fun _ => x) i v) := by
  classical
  rw [(hasFDerivAt_diag A x).fderiv]
  simp

/-- **Integration by parts against the Gaussian**:
`∫ x_k A(x, …, x) e^{−|x|²/2} dx = ∑_i ∫ A(x, …, e_k, …, x) e^{−|x|²/2} dx`. -/
theorem integral_coord_mul_diag_mul_gaussian
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanPoint m) ℝ) (k : Fin m) :
    ∫ x, x k * A (fun _ => x) * gaussian x =
      ∫ x, (∑ i, A (Function.update (fun _ => x) i (Pi.single k 1))) * gaussian x := by
  classical
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := gaussian) (g := fun y : EuclideanPoint m => A (fun _ => y))
    (v := (Pi.single k 1 : EuclideanPoint m)) ?_ ?_ (integrable_diag_mul_gaussian A |>.congr
      (Eventually.of_forall fun x => mul_comm _ _))
    (fun x _ => differentiable_gaussian x)
    (fun x _ => (hasFDerivAt_diag A x).differentiableAt)
  · simp only [fderiv_gaussian_single, fderiv_multilinearDiag_apply] at hibp
    rw [show (∫ x, x k * A (fun _ => x) * gaussian x) =
        -∫ x, -x k * gaussian x * A (fun _ => x) by
      rw [← integral_neg]; congr 1; funext x; ring, ← hibp]
    congr 1; funext x; ring
  · simp only [fderiv_gaussian_single]
    refine ((integrable_coord_mul_diag_mul_gaussian A k).neg).congr
      (Eventually.of_forall fun x => ?_)
    simp only [Pi.neg_apply]
    ring
  · simp only [fderiv_multilinearDiag_apply, Finset.mul_sum]
    refine integrable_finsetSum _ fun i _ => ?_
    have hfun : (fun x : EuclideanPoint m => gaussian x *
        A (Function.update (fun _ => x) i (Pi.single k 1))) = fun x => ∑ r : Fin n → Fin m,
          gaussian x * ((∏ l, Function.update (fun _ => x) i
            (Pi.single k 1 : EuclideanPoint m) l (r l)) * A (fun l => Pi.single (r l) 1)) :=
      funext fun x => by rw [apply_eq_sum, Finset.mul_sum]
    rw [hfun]
    refine integrable_finsetSum _ fun r _ => ?_
    have h := (integrable_eval_mul_gaussian (n := m) (∏ l, if l = i then
      MvPolynomial.C ((Pi.single k 1 : EuclideanPoint m) (r l)) else
        MvPolynomial.X (r l))).const_mul (A (fun l => Pi.single (r l) 1))
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [MvPolynomial.eval_prod, apply_ite (MvPolynomial.eval x), MvPolynomial.eval_C,
      MvPolynomial.eval_X, Function.update_apply, ite_apply]
    ring

/-! ## Symmetric forms: the trace recursion -/

/-- **The trace** `(tr B)(v_1, …, v_n) = ∑_k B(e_k, e_k, v_1, …, v_n)`. -/
def multTrace (B : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 2) => EuclideanPoint m) ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin n => EuclideanPoint m) ℝ :=
  ∑ k : Fin m, (B.curryLeft (Pi.single k 1)).curryLeft (Pi.single k 1)

theorem multTrace_apply
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 2) => EuclideanPoint m) ℝ)
    (v : Fin n → EuclideanPoint m) :
    multTrace B v = ∑ k : Fin m,
      B (Fin.cons (Pi.single k 1) (Fin.cons (Pi.single k 1) v)) := by
  simp [multTrace]

theorem cons_const {E : Type*} (x : E) : (Fin.cons x (fun _ : Fin n => x) : Fin (n + 1) → E) =
    fun _ => x := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp

theorem cons_const_apply {E : Type*} (b x : E) (j : Fin (n + 1)) :
    (Fin.cons b (fun _ : Fin n => x) : Fin (n + 1) → E) j = if j = 0 then b else x := by
  refine Fin.cases ?_ (fun j => ?_) j <;> simp [Fin.succ_ne_zero]

/-- The first slot of the diagonal: `B(x, …, x) = ∑_k x_k B(e_k, x, …, x)`. -/
theorem diag_eq_sum_coord_mul
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => EuclideanPoint m) ℝ)
    (x : EuclideanPoint m) :
    B (fun _ => x) = ∑ k : Fin m, x k * B.curryLeft (Pi.single k 1) (fun _ => x) := by
  classical
  have h : B (fun _ => x) = B.curryLeft x (fun _ => x) := by
    rw [ContinuousMultilinearMap.curryLeft_apply, cons_const]
  have hc : B.curryLeft x = ∑ k : Fin m, x k • B.curryLeft (Pi.single k 1) := by
    conv_lhs => rw [pi_eq_sum_univ' x]
    simp [map_sum, map_smul]
  rw [h, hc]
  simp

/-- For symmetric `B`, a vector in any later slot can be moved to the second slot. -/
theorem symm_update_eq
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 2) => EuclideanPoint m) ℝ)
    (hB : ∀ (σ : Equiv.Perm (Fin (n + 2))) (v : Fin (n + 2) → EuclideanPoint m),
      B (v ∘ σ) = B v)
    (a b x : EuclideanPoint m) (i : Fin (n + 1)) :
    B (Fin.cons a (Function.update (fun _ => x) i b)) =
      B (Fin.cons a (Fin.cons b (fun _ => x))) := by
  classical
  rw [← hB (Equiv.swap 1 i.succ)]
  congr 1
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · have h1 : (0 : Fin (n + 2)) ≠ 1 := by simp
    have h2 : (0 : Fin (n + 2)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.cons_zero]
  · simp only [Function.comp_apply, Fin.cons_succ, cons_const_apply]
    by_cases hj0 : j = 0
    · subst hj0
      rw [show (Fin.succ (0 : Fin (n + 1)) : Fin (n + 2)) = 1 from rfl, Equiv.swap_apply_left,
        Fin.cons_succ]
      simp
    · by_cases hji : j = i
      · subst hji
        rw [Equiv.swap_apply_right, show (1 : Fin (n + 2)) = Fin.succ 0 from rfl, Fin.cons_succ]
        simp [hj0, Ne.symm hj0]
      · have h1 : j.succ ≠ 1 := fun h => hj0 (Fin.succ_injective _ (by rw [h]; rfl))
        have h2 : j.succ ≠ i.succ := fun h => hji (Fin.succ_injective _ h)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Fin.cons_succ]
        simp [hj0, hji]

/-- **The Gaussian trace identity**: for symmetric `B` of order `n + 2`,
`∫ B(x, …, x) e^{−|x|²/2} dx = (n + 1) ∫ (tr B)(x, …, x) e^{−|x|²/2} dx`. -/
theorem integral_diag_mul_gaussian_eq_trace
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 2) => EuclideanPoint m) ℝ)
    (hB : ∀ (σ : Equiv.Perm (Fin (n + 2))) (v : Fin (n + 2) → EuclideanPoint m),
      B (v ∘ σ) = B v) :
    ∫ x, B (fun _ => x) * gaussian x =
      (n + 1) * ∫ x, multTrace B (fun _ => x) * gaussian x := by
  classical
  have hstep : ∀ k : Fin m, ∫ x, x k * B.curryLeft (Pi.single k 1) (fun _ => x) * gaussian x =
      (n + 1) * ∫ x, (B.curryLeft (Pi.single k 1)).curryLeft (Pi.single k 1) (fun _ => x) *
        gaussian x := by
    intro k
    rw [integral_coord_mul_diag_mul_gaussian, ← integral_const_mul]
    congr 1
    funext x
    have hs : ∑ i : Fin (n + 1), B.curryLeft (Pi.single k 1)
        (Function.update (fun _ => x) i (Pi.single k 1)) =
        (n + 1) * (B.curryLeft (Pi.single k 1)).curryLeft (Pi.single k 1) (fun _ => x) := by
      simp only [ContinuousMultilinearMap.curryLeft_apply, symm_update_eq B hB]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [hs]
    ring
  calc ∫ x, B (fun _ => x) * gaussian x =
        ∫ x, ∑ k : Fin m, x k * B.curryLeft (Pi.single k 1) (fun _ => x) * gaussian x := by
        congr 1
        funext x
        rw [diag_eq_sum_coord_mul, Finset.sum_mul]
    _ = ∑ k : Fin m, ∫ x, x k * B.curryLeft (Pi.single k 1) (fun _ => x) * gaussian x :=
        integral_finsetSum _ fun k _ => integrable_coord_mul_diag_mul_gaussian _ k
    _ = ∑ k : Fin m, (n + 1) * ∫ x, (B.curryLeft (Pi.single k 1)).curryLeft (Pi.single k 1)
          (fun _ => x) * gaussian x := Finset.sum_congr rfl fun k _ => hstep k
    _ = (n + 1) * ∫ x, multTrace B (fun _ => x) * gaussian x := by
        rw [← Finset.mul_sum, ← integral_finsetSum _ fun k _ => integrable_diag_mul_gaussian _]
        congr 2
        funext x
        simp only [multTrace_apply, Finset.sum_mul, ContinuousMultilinearMap.curryLeft_apply]

/-- The radial constant `c(p) = 2^{(m+p)/2−1} Γ((m+p)/2)` of the Gaussian. -/
def gaussianRadialConst (m p : ℕ) : ℝ :=
  2 ^ (((m : ℝ) + p) / 2 - 1) * Real.Gamma (((m : ℝ) + p) / 2)

theorem gaussianRadialConst_pos (hm : 0 < m) (p : ℕ) : 0 < gaussianRadialConst m p :=
  mul_pos (Real.rpow_pos_of_pos two_pos _) (Real.Gamma_pos_of_pos (by positivity))

theorem gaussianRadialConst_add_two (hm : 0 < m) (p : ℕ) :
    gaussianRadialConst m (p + 2) = ((m : ℝ) + p) * gaussianRadialConst m p := by
  rw [gaussianRadialConst, gaussianRadialConst,
    show ((m : ℝ) + ((p + 2 : ℕ) : ℝ)) / 2 - 1 = (((m : ℝ) + p) / 2 - 1) + 1 by push_cast; ring,
    show ((m : ℝ) + ((p + 2 : ℕ) : ℝ)) / 2 = ((m : ℝ) + p) / 2 + 1 by push_cast; ring,
    Real.rpow_add two_pos, Real.rpow_one, Real.Gamma_add_one (by positivity)]
  ring

/-- **Polar coordinates for a diagonal**: `∫ A(x, …, x) e^{−|x|²/2} dx = c(p) ∫_S A(ω, …, ω) dσ`. -/
theorem integral_diag_mul_gaussian_eq_sphere (hm : 0 < m) {p : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin p => EuclideanPoint m) ℝ) :
    ∫ x, A (fun _ => x) * gaussian x =
      gaussianRadialConst m p * ∫ w, A (fun _ => euclideanSpaceEquiv m w) ∂sphereMeasure m := by
  have h := integral_gaussian_smul_homogeneous hm (fun x => A (fun _ => x)) p
    (fun w r _ => by
      simpa [Finset.prod_const] using
        A.map_smul_univ (fun _ => r) (fun _ => euclideanSpaceEquiv m w))
  simp only [smul_eq_mul] at h
  rw [gaussianRadialConst, ← h]
  congr 1
  funext x
  ring

/-- **The trace recursion on the sphere**: for symmetric `B` of order `n + 2`,
`S_{n+2}(B) = (n + 1)/(n + m) S_n(tr B)`, `S_p(A) = ∫_{S^{m−1}} A(ω, …, ω) dσ`. -/
theorem sphere_diag_eq_trace (hm : 0 < m)
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 2) => EuclideanPoint m) ℝ)
    (hB : ∀ (σ : Equiv.Perm (Fin (n + 2))) (v : Fin (n + 2) → EuclideanPoint m),
      B (v ∘ σ) = B v) :
    ∫ w, B (fun _ => euclideanSpaceEquiv m w) ∂sphereMeasure m =
      ((n : ℝ) + 1) / ((n : ℝ) + m) *
        ∫ w, multTrace B (fun _ => euclideanSpaceEquiv m w) ∂sphereMeasure m := by
  have h := integral_diag_mul_gaussian_eq_trace B hB
  rw [integral_diag_mul_gaussian_eq_sphere hm, integral_diag_mul_gaussian_eq_sphere hm,
    gaussianRadialConst_add_two hm] at h
  have hc := gaussianRadialConst_pos hm n
  have hnm : (0 : ℝ) < (n : ℝ) + m := by positivity
  have h' : ((n : ℝ) + m) * ∫ w, B (fun _ => euclideanSpaceEquiv m w) ∂sphereMeasure m =
      ((n : ℝ) + 1) * ∫ w, multTrace B (fun _ => euclideanSpaceEquiv m w) ∂sphereMeasure m := by
    apply mul_left_cancel₀ hc.ne'
    linear_combination h
  field_simp
  linear_combination h'

/-! ## The iteration -/

/-- `Fin.cons a (v ∘ σ) = (Fin.cons a v) ∘ σ'` with `σ'` fixing `0`. -/
theorem cons_comp_perm {E : Type*} (a : E) (v : Fin n → E) (σ : Equiv.Perm (Fin n)) :
    (Fin.cons a (v ∘ σ) : Fin (n + 1) → E) =
      (Fin.cons a v : Fin (n + 1) → E) ∘ Equiv.Perm.decomposeFin.symm (0, σ) := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [Equiv.Perm.decomposeFin_symm_apply_zero]
  · simp [Equiv.Perm.decomposeFin_symm_apply_succ]

/-- **The trace of a symmetric form is symmetric**. -/
theorem multTrace_symm
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 2) => EuclideanPoint m) ℝ)
    (hB : ∀ (σ : Equiv.Perm (Fin (n + 2))) (v : Fin (n + 2) → EuclideanPoint m),
      B (v ∘ σ) = B v)
    (σ : Equiv.Perm (Fin n)) (v : Fin n → EuclideanPoint m) :
    multTrace B (v ∘ σ) = multTrace B v := by
  rw [multTrace_apply, multTrace_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cons_comp_perm, cons_comp_perm]
  exact hB _ _

/-- **The iterated trace** `tr^j A` of a form of order `2j`. -/
def traceIter : (j : ℕ) →
    ContinuousMultilinearMap ℝ (fun _ : Fin (2 * j) => EuclideanPoint m) ℝ → ℝ
  | 0, A => A (fun _ => 0)
  | j + 1, A => traceIter j (multTrace A)

/-- **The sphere integral of a symmetric form of order `2j`**:
`∫_{S^{m−1}} A(ω, …, ω) dσ = σ(S^{m−1}) ∏_{i<j} (2i + 1)/(2i + m) · tr^j A`. -/
theorem sphere_diag_eq_traceIter (hm : 0 < m) :
    ∀ (j : ℕ) (A : ContinuousMultilinearMap ℝ (fun _ : Fin (2 * j) => EuclideanPoint m) ℝ),
      (∀ (σ : Equiv.Perm (Fin (2 * j))) (v : Fin (2 * j) → EuclideanPoint m),
        A (v ∘ σ) = A v) →
      ∫ w, A (fun _ => euclideanSpaceEquiv m w) ∂sphereMeasure m =
        (sphereMeasure m).real univ *
          (∏ i ∈ Finset.range j, ((2 * i + 1 : ℝ) / (2 * i + m))) * traceIter j A
  | 0, A, _ => by
    have h : ∀ w : unitSphere m, A (fun _ => euclideanSpaceEquiv m w) = A (fun _ => 0) :=
      fun w => by congr 1; funext i; exact Fin.elim0 i
    simp only [h, integral_const, smul_eq_mul, Finset.range_zero, Finset.prod_empty, mul_one,
      traceIter]
  | j + 1, A, hA => by
    refine (sphere_diag_eq_trace (n := 2 * j) hm A hA).trans ?_
    rw [sphere_diag_eq_traceIter hm j (multTrace A) (multTrace_symm A hA),
      Finset.prod_range_succ]
    simp only [traceIter]
    push_cast
    ring

/-- `∏_{i<j} (2i + 1)/(2i + m) = (2j)! Γ(m/2) / (4^j j! Γ(m/2 + j))`. -/
theorem prod_odd_div_eq_gamma (hm : 0 < m) (j : ℕ) :
    ∏ i ∈ Finset.range j, ((2 * i + 1 : ℝ) / (2 * i + m)) =
      (2 * j).factorial * Real.Gamma (m / 2) / (4 ^ j * j.factorial * Real.Gamma (m / 2 + j)) := by
  induction j with
  | zero => simp [(Real.Gamma_pos_of_pos (by positivity : (0 : ℝ) < m / 2)).ne']
  | succ j ih =>
    rw [Finset.prod_range_succ, ih]
    have hΓ : Real.Gamma ((m : ℝ) / 2 + (j + 1 : ℕ)) =
        ((m : ℝ) / 2 + j) * Real.Gamma ((m : ℝ) / 2 + j) := by
      rw [show (m : ℝ) / 2 + ((j + 1 : ℕ) : ℝ) = ((m : ℝ) / 2 + j) + 1 by push_cast; ring,
        Real.Gamma_add_one (by positivity)]
    rw [hΓ, show 2 * (j + 1) = (2 * j + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ]
    have h1 : Real.Gamma ((m : ℝ) / 2 + j) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have h2 : (2 * (j : ℝ) + m) ≠ 0 := by positivity
    have h3 : ((m : ℝ) / 2 + j) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- **(5.8) at the level of forms** ([DSS92, III.5.2, (5.8), p. 350]): for a symmetric form `A`
of order `2j`, `∫_{S^{m−1}} A(ω, …, ω) dσ = σ(S^{m−1}) (2j)! Γ(m/2)/(4^j j! Γ(m/2 + j)) tr^j A`. -/
theorem sphere_diag_eq_gamma_traceIter (hm : 0 < m) (j : ℕ)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin (2 * j) => EuclideanPoint m) ℝ)
    (hA : ∀ (σ : Equiv.Perm (Fin (2 * j))) (v : Fin (2 * j) → EuclideanPoint m),
      A (v ∘ σ) = A v) :
    ∫ w, A (fun _ => euclideanSpaceEquiv m w) ∂sphereMeasure m =
      (sphereMeasure m).real univ * ((2 * j).factorial * Real.Gamma (m / 2) /
        (4 ^ j * j.factorial * Real.Gamma (m / 2 + j))) * traceIter j A := by
  rw [sphere_diag_eq_traceIter hm j A hA, prod_odd_div_eq_gamma hm]

end ClassicalAnalysis
