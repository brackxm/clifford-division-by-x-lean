/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Calculus.IteratedFDerivSymmetric
public import ClassicalAnalysis.Sphere.GaussianMultilinearMoments
public import ClassicalAnalysis.Sphere.SphereIntegralRadialTaylor

/-!
# The residue of `ρ^α` at `−m − 2j` is `A_m Γ(m/2) Δ^jδ/(2^{2j} j! Γ(m/2 + j))`

[DSS92, III.5.2, (5.8), p. 350], for every `j`:
`Res(ρ^α, −m − 2j) = A_m Γ(m/2)/(2^{2j} j! Γ(m/2 + j)) Δ^jδ`, `A_m = σ(S^{m−1})`. The residue is
`(1/(2j)!) ∫_{S^{m−1}} D^{2j}φ(0)(ω, …, ω) dσ` (`tendsto_mul_radialPowerCont_eq_integral`); the
derivative `D^{2j}φ(0)` is symmetric (`iteratedFDeriv_comp_perm_of_contDiff`), so the sphere
integral is `σ (2j)! Γ(m/2)/(4^j j! Γ(m/2 + j)) tr^j D^{2j}φ(0)`
(`sphere_diag_eq_gamma_traceIter`), and the iterated trace of the derivative is `Δ^jφ(0)`.

* `hessianTrace` — the Laplacian of a real function as the trace of its Hessian,
  `Δφ(x) = ∑_k D²φ(x)(e_k, e_k)`.
* `iteratedFDeriv_two_apply_const_eq` — `D²φ(y)(e, e) = D(y ↦ Dφ(y)(e))(y)(e)`.
* `contDiff_hessianTrace` — `Δφ` is `C^∞` with `φ`.
* `iteratedFDeriv_hessianTrace_apply` — **`D^n(Δφ)(x) = tr D^{n+2}φ(x)`**: the trace of the
  first two slots of `D^{n+2}φ(x)` is the `n`-th derivative of the Laplacian.
* `traceIter_iteratedFDeriv` — **`tr^j D^{2j}φ(0) = Δ^jφ(0)`**.
* `sphereDirIntegral_two_mul` — `∫_{S^{m−1}} D^{2j}φ(0)(ω, …, ω) dσ =
  σ (2j)! Γ(m/2)/(4^j j! Γ(m/2 + j)) Δ^jφ(0)`.
* `iteratedDeriv_two_mul_sphereIntegralRadial_zero` — the Taylor coefficients of the spherical
  mean, `M^{(2j)}(0)/(2j)! = σ Γ(m/2) Δ^jφ(0)/(2^{2j} j! Γ(m/2 + j))`, the expansion
  `M φ(0, ρ) = Γ(m/2) ∑ ρ^{2l} Δ^lφ(0)/(2^{2l} l! Γ(l + m/2))` quoted by the source from [45].
* `tendsto_mul_radialPowerCont_hessianTrace_iterate` — **(5.8)**: for `φ` smooth with compact
  support and `2j < N`, `(α + m + 2j) ⟨ρ^α, φ⟩ → σ Γ(m/2)/(4^j j! Γ(m/2 + j)) Δ^jφ(0)` as
  `α → −m − 2j`.
* `iteratedDeriv_sphereIntegralRadial_zero_of_odd`,
  `iteratedDeriv_two_mul_sphereIntegralRadial_zero_eq_div`,
  `tendsto_mul_radialPowerCont_two_mul` — the same in the form of [BDKS05, Proposition 3.3 (i)
  and Theorem 5.1 at `p = 0`]: `M^{(k)}(0) = 0` for odd `k`, `M^{(2l)}(0) = σ Δ^lφ(0)/C(l)` and
  the residue `σ Δ^lφ(0)/((2l)! C(l))` at `α = −m − 2l`, with the source's constant
  `C(l) = 2^{2l} l!/(2l)! · Γ(m/2 + l)/Γ(m/2)`.

## Deviations from the source

The source quotes the expansion of the spherical mean in powers of `ρ` from [45]; here the
coefficients are computed from the sphere integrals of the symmetric derivatives of `φ`, through
the Gaussian moments of `ClassicalAnalysis/Sphere/GaussianMultilinearMoments.lean`. The residue is stated as the
limit of `(α − α₀) ⟨ρ^α, φ⟩` for one test function at a time, and the Laplacian is the trace of
the Hessian, `Δ^j` its `j`-th iterate (`hessianTrace^[j]`); `A_m` is `σ(S^{m−1})` and
`2^{2j} = 4^j`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ClassicalAnalysis

variable {m : ℕ}

/-- **The Laplacian of a real function** as the trace of its Hessian,
`Δφ(x) = ∑_k D²φ(x)(e_k, e_k)`. -/
def hessianTrace (φ : EuclideanPoint m → ℝ) (x : EuclideanPoint m) : ℝ :=
  ∑ k : Fin m, iteratedFDeriv ℝ 2 φ x (fun _ => Pi.single k 1)

variable {φ : EuclideanPoint m → ℝ}

/-- `D²φ(y)(e, e) = D(y ↦ Dφ(y)(e))(y)(e)`. -/
theorem iteratedFDeriv_two_apply_const_eq (hφ : ContDiff ℝ ∞ φ) (e : EuclideanPoint m) :
    (fun y => iteratedFDeriv ℝ 2 φ y (fun _ => e)) =
      fun y => fderiv ℝ (fun y' => fderiv ℝ φ y' e) y e := by
  funext y
  have h := iteratedFDeriv_fderiv_apply_const hφ 1 y e (fun _ => e)
  rw [iteratedFDeriv_one_apply, cons_const] at h
  exact h.symm

/-- `y ↦ D²φ(y)(e, e)` is `C^∞` with `φ`. -/
theorem contDiff_iteratedFDeriv_two_apply_const (hφ : ContDiff ℝ ∞ φ) (e : EuclideanPoint m) :
    ContDiff ℝ ∞ fun y => iteratedFDeriv ℝ 2 φ y (fun _ => e) := by
  rw [iteratedFDeriv_two_apply_const_eq hφ]
  exact contDiff_fderiv_apply_const (contDiff_fderiv_apply_const hφ e) e

/-- `Δφ` is `C^∞` with `φ`. -/
theorem contDiff_hessianTrace (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (hessianTrace φ) := by
  unfold hessianTrace
  exact ContDiff.sum fun k _ => contDiff_iteratedFDeriv_two_apply_const hφ _

/-- **`D^n(Δφ)(x) = tr D^{n+2}φ(x)`**: `D^n(Δφ)(x)(v) = ∑_k D^{n+2}φ(x)(e_k, e_k, v)`. -/
theorem iteratedFDeriv_hessianTrace_apply (hφ : ContDiff ℝ ∞ φ) (n : ℕ) (x : EuclideanPoint m)
    (v : Fin n → EuclideanPoint m) :
    iteratedFDeriv ℝ n (hessianTrace φ) x v = multTrace (iteratedFDeriv ℝ (n + 2) φ x) v := by
  have hfun : hessianTrace φ =
      fun y => ∑ k ∈ Finset.univ, (fun k y => iteratedFDeriv ℝ 2 φ y
        (fun _ => (Pi.single k 1 : EuclideanPoint m))) k y := rfl
  rw [hfun, iteratedFDeriv_fun_sum_apply fun k _ =>
      (contDiff_iteratedFDeriv_two_apply_const hφ _).contDiffAt.of_le (by simp),
    _root_.sum_apply, multTrace_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [iteratedFDeriv_two_apply_const_eq hφ,
    iteratedFDeriv_fderiv_apply_const (contDiff_fderiv_apply_const hφ _) n x _ v,
    iteratedFDeriv_fderiv_apply_const hφ (n + 1) x _ _]

/-- **`tr^j D^{2j}φ(0) = Δ^jφ(0)`**. -/
theorem traceIter_iteratedFDeriv : ∀ (j : ℕ) {φ : EuclideanPoint m → ℝ}, ContDiff ℝ ∞ φ →
    traceIter j (iteratedFDeriv ℝ (2 * j) φ 0) = (hessianTrace^[j] φ) 0
  | 0, φ, _ => by simp [traceIter]
  | j + 1, φ, hφ => by
    have h : multTrace (iteratedFDeriv ℝ (2 * (j + 1)) φ 0) =
        iteratedFDeriv ℝ (2 * j) (hessianTrace φ) 0 := by
      ext v
      exact (iteratedFDeriv_hessianTrace_apply hφ (2 * j) 0 v).symm
    simp only [traceIter]
    rw [h, traceIter_iteratedFDeriv j (contDiff_hessianTrace hφ), Function.iterate_succ_apply]

/-- **The sphere integral of `D^{2j}φ(0)`**: `∫_{S^{m−1}} D^{2j}φ(0)(ω, …, ω) dσ =
σ(S^{m−1}) (2j)! Γ(m/2)/(4^j j! Γ(m/2 + j)) Δ^jφ(0)`. -/
theorem sphereDirIntegral_two_mul (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (j : ℕ) :
    sphereDirIntegral m φ (2 * j) = (sphereMeasure m).real univ *
      ((2 * j).factorial * Real.Gamma (m / 2) / (4 ^ j * j.factorial * Real.Gamma (m / 2 + j))) *
        (hessianTrace^[j] φ) 0 := by
  rw [sphereDirIntegral, sphere_diag_eq_gamma_traceIter hm j _
    fun σ v => iteratedFDeriv_comp_perm_of_contDiff hφ 0 σ v, traceIter_iteratedFDeriv j hφ]

/-- **The Taylor coefficients of the spherical mean**:
`M^{(2j)}(0)/(2j)! = σ(S^{m−1}) Γ(m/2) Δ^jφ(0)/(4^j j! Γ(m/2 + j))`, the expansion
`M φ(0, ρ) = Γ(m/2) ∑ ρ^{2l} Δ^lφ(0)/(2^{2l} l! Γ(l + m/2))` of [DSS92, III.5.2, p. 350], with
the mean normalized by `σ(S^{m−1})`. -/
theorem iteratedDeriv_two_mul_sphereIntegralRadial_zero (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (j : ℕ) :
    iteratedDeriv (2 * j) (sphereIntegralRadial m φ) 0 / (2 * j).factorial =
      (sphereMeasure m).real univ * Real.Gamma (m / 2) /
        (4 ^ j * j.factorial * Real.Gamma (m / 2 + j)) * (hessianTrace^[j] φ) 0 := by
  rw [iteratedDeriv_sphereIntegralRadial_zero hφ, sphereDirIntegral_two_mul hm hφ]
  have h : ((2 * j).factorial : ℝ) ≠ 0 := by positivity
  field_simp

/-- **(5.8)** ([DSS92, III.5.2, (5.8), p. 350]): for `φ` smooth with compact support and
`2j < N`, `(α + m + 2j) ⟨ρ^α, φ⟩ → σ(S^{m−1}) Γ(m/2)/(4^j j! Γ(m/2 + j)) Δ^jφ(0)` as
`α → −m − 2j`; the source's `Res(ρ^α, −m − 2j) = A_m Γ(m/2) Δ^jδ/(2^{2j} j! Γ(m/2 + j))`. -/
theorem tendsto_mul_radialPowerCont_hessianTrace_iterate (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) {N j : ℕ} (hN : 2 * j < N) :
    Tendsto (fun α : ℂ => (α + m + 2 * j) * radialPowerCont m φ N α)
      (𝓝[≠] (-((m : ℂ) + 2 * j)))
      (𝓝 (((sphereMeasure m).real univ * Real.Gamma (m / 2) /
        (4 ^ j * j.factorial * Real.Gamma (m / 2 + j)) * (hessianTrace^[j] φ) 0 : ℝ) : ℂ)) := by
  have h := tendsto_mul_radialPowerCont_eq_integral hφ hcs hN
  rw [← iteratedDeriv_sphereIntegralRadial_zero hφ] at h
  have e : ((iteratedDeriv (2 * j) (sphereIntegralRadial m φ) 0 : ℝ) : ℂ) /
      ((2 * j).factorial : ℂ) = ((iteratedDeriv (2 * j) (sphereIntegralRadial m φ) 0 /
        (2 * j).factorial : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [e, iteratedDeriv_two_mul_sphereIntegralRadial_zero hm hφ] at h
  push_cast at h ⊢
  exact h

/-- **The odd derivatives of the spherical mean vanish at `0`** [BDKS05, Proposition 3.3 (i) at
`p = 0`]: `M^{(k)}(0) = 0` for odd `k`, `M` being even (`sphereIntegralRadial_neg`). -/
theorem iteratedDeriv_sphereIntegralRadial_zero_of_odd (hφ : ContDiff ℝ ∞ φ) {k : ℕ}
    (hk : Odd k) : iteratedDeriv k (sphereIntegralRadial m φ) 0 = 0 := by
  have h := halfLineTaylorCoeff_sphereIntegralRadial_of_odd φ hk
  rw [halfLineTaylorCoeff, iteratedDeriv_ofReal_comp (contDiff_sphereIntegralRadial hφ),
    div_eq_zero_iff] at h
  rcases h with h | h
  · exact_mod_cast h
  · exact absurd h (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k))

/-- **The even derivatives of the spherical mean at `0`** in the form of [BDKS05,
Proposition 3.3 (i) at `p = 0`]: `M^{(2l)}(0) = σ(S^{m−1}) Δ^lφ(0)/C(l)`, with
`C(l) = 2^{2l} l!/(2l)! · Γ(m/2 + l)/Γ(m/2)`. -/
theorem iteratedDeriv_two_mul_sphereIntegralRadial_zero_eq_div (hm : 0 < m)
    (hφ : ContDiff ℝ ∞ φ) (l : ℕ) :
    iteratedDeriv (2 * l) (sphereIntegralRadial m φ) 0 =
      (sphereMeasure m).real univ * (hessianTrace^[l] φ) 0 /
        (2 ^ (2 * l) * l.factorial / (2 * l).factorial *
          (Real.Gamma (m / 2 + l) / Real.Gamma (m / 2))) := by
  have h := iteratedDeriv_two_mul_sphereIntegralRadial_zero hm hφ l
  have hm' : (0 : ℝ) < m / 2 := div_pos (by exact_mod_cast hm) two_pos
  have hg0 : Real.Gamma (m / 2) ≠ 0 := (Real.Gamma_pos_of_pos hm').ne'
  have hg : Real.Gamma (m / 2 + l) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg hm' (Nat.cast_nonneg l))).ne'
  have hf : ((2 * l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hl : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  rw [div_eq_iff hf] at h
  rw [h, pow_mul]
  field_simp
  ring

/-- **The residue of `T_λ` at `λ = −m − 2l`** in the form of [BDKS05, Theorem 5.1 at `p = 0`]:
`(α + m + 2l) ⟨ρ^α, φ⟩ → σ(S^{m−1}) Δ^lφ(0)/((2l)! C(l))` as `α → −m − 2l`, with
`C(l) = 2^{2l} l!/(2l)! · Γ(m/2 + l)/Γ(m/2)`. -/
theorem tendsto_mul_radialPowerCont_two_mul (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) {N l : ℕ} (hN : 2 * l < N) :
    Tendsto (fun α : ℂ => (α + m + 2 * l) * radialPowerCont m φ N α)
      (𝓝[≠] (-((m : ℂ) + 2 * l)))
      (𝓝 (((sphereMeasure m).real univ / ((2 * l).factorial *
        (2 ^ (2 * l) * l.factorial / (2 * l).factorial *
          (Real.Gamma (m / 2 + l) / Real.Gamma (m / 2)))) * (hessianTrace^[l] φ) 0 : ℝ) : ℂ)) := by
  have hm' : (0 : ℝ) < m / 2 := div_pos (by exact_mod_cast hm) two_pos
  have hg0 : Real.Gamma (m / 2) ≠ 0 := (Real.Gamma_pos_of_pos hm').ne'
  have hg : Real.Gamma (m / 2 + l) ≠ 0 :=
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg hm' (Nat.cast_nonneg l))).ne'
  have hf : ((2 * l).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hl : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have e : (sphereMeasure m).real univ / ((2 * l).factorial *
      (2 ^ (2 * l) * l.factorial / (2 * l).factorial *
        (Real.Gamma (m / 2 + l) / Real.Gamma (m / 2)))) * (hessianTrace^[l] φ) 0 =
      (sphereMeasure m).real univ * Real.Gamma (m / 2) /
        (4 ^ l * l.factorial * Real.Gamma (m / 2 + l)) * (hessianTrace^[l] φ) 0 := by
    rw [pow_mul]
    field_simp
    ring
  rw [e]
  exact tendsto_mul_radialPowerCont_hessianTrace_iterate hm hφ hcs hN

end ClassicalAnalysis
