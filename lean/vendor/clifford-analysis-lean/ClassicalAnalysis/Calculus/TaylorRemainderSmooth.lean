/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.TaylorIntegral
public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# Taylor's formula in one variable with a smooth remainder

Clifford-free: for `ψ` smooth on `ℝ × E`, `E` finite dimensional, and every `d`,
`ψ(r, ω) = ∑_{k<d} rᵏ/k! ∂_rᵏψ(0, ω) + r^d R(r, ω)` with `R` smooth on `ℝ × E`
(`exists_contDiff_taylor_remainder`): Hadamard's division by `r^d` with parameters.

## The argument

Mathlib's integral form of Taylor's theorem (`map_add_eq_sum_add_integral_iteratedFDeriv`) along
`(0, ω) + t (r, 0)` gives the remainder `r^d (d − 1)!⁻¹ ∫₀¹ (1 − t)^{d−1} DᵈΨ(tr, ω)((1, 0), …) dt`,
the powers of `r` coming out of the multilinear maps, and the integral over `[0, 1]` of a smooth
kernel is smooth (mathlib's `ContDiff.parametric_intervalIntegral`). The `r`-derivatives at `0` are
the full derivatives on `(1, 0)` (`iteratedDeriv_eq_iteratedFDeriv_inl`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff unitInterval

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `∫ u : I, g u = ∫₀¹ g`. -/
theorem integral_unitInterval_eq_intervalIntegral' (g : ℝ → ℝ) :
    ∫ u : I, g u = ∫ u in (0 : ℝ)..1, g u := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc,
    ← integral_subtype_comap measurableSet_Icc]
  rfl

/-- The `r`-derivatives of `ψ(r, w)` are the full derivatives on `(1, 0)`. -/
theorem iteratedDeriv_eq_iteratedFDeriv_inl {ψ : ℝ × E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (w : E)
    (k : ℕ) (s : ℝ) :
    iteratedDeriv k (fun r => ψ (r, w)) s =
      iteratedFDeriv ℝ k ψ ((0, w) + s • ((1 : ℝ), (0 : E))) (fun _ => ((1 : ℝ), (0 : E))) := by
  have hpt : ∀ r : ℝ, (r, w) = (0, w) + r • ((1 : ℝ), (0 : E)) := fun r => by
    ext <;> simp
  have hfun : (fun r => ψ (r, w)) = fun r => ψ ((0, w) + r • ((1 : ℝ), (0 : E))) :=
    funext fun r => by rw [← hpt]
  rw [hfun]
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, funext ih]
    exact (hψ.contDiffAt.of_le (by exact_mod_cast le_top)).deriv_fderiv_add_smul

variable [FiniteDimensional ℝ E]

-- `[FiniteDimensional ℝ E]` is no longer used, and is kept so that the released statement stands.
set_option linter.unusedSectionVars false in
/-- **Taylor's formula in `r` with a smooth remainder**: for `ψ` smooth on `ℝ × E` and every `d`,
`ψ(r, w) = ∑_{k<d} rᵏ/k! ∂_rᵏψ(0, w) + r^d R(r, w)` with `R` smooth on `ℝ × E`. -/
@[nolint unusedArguments]
theorem exists_contDiff_taylor_remainder {ψ : ℝ × E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (d : ℕ) :
    ∃ R : ℝ × E → ℝ, ContDiff ℝ ∞ R ∧ ∀ r w, ψ (r, w) =
      ∑ k ∈ Finset.range d, r ^ k / (k.factorial : ℝ) * iteratedDeriv k (fun s => ψ (s, w)) 0 +
        r ^ d * R (r, w) := by
  rcases d with _ | n
  · exact ⟨ψ, hψ, fun r w => by simp⟩
  set e : ℝ × E := ((1 : ℝ), (0 : E)) with he
  set D : ℝ × E → ℝ := fun p => iteratedFDeriv ℝ (n + 1) ψ p (fun _ => e) with hD
  have hDs : ContDiff ℝ ∞ D :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin (n + 1) => ℝ × E) ℝ (fun _ => e)).contDiff.comp
      (hψ.iteratedFDeriv_right (by exact_mod_cast le_top))
  set R : ℝ × E → ℝ := fun q =>
    ((n.factorial : ℝ))⁻¹ * ∫ t in (0 : ℝ)..1, (1 - t) ^ n * D ((0, q.2) + t • (q.1, (0 : E)))
    with hR
  refine ⟨R, ?_, fun r w => ?_⟩
  · -- smoothness under the integral: mathlib's `ContDiff.parametric_intervalIntegral`
    exact contDiff_const.mul (ContDiff.parametric_intervalIntegral (μ := volume)
      (f := fun p : (ℝ × E) × ℝ => (1 - p.2) ^ n * D ((0, p.1.2) + p.2 • (p.1.1, (0 : E))))
      ((contDiff_const.sub contDiff_snd).pow n |>.mul (hDs.comp (by fun_prop))))
  · have hpt : ((0 : ℝ), w) + (r, (0 : E)) = (r, w) := by ext <;> simp
    have hT := map_add_eq_sum_add_integral_iteratedFDeriv (n := n) (x := ((0 : ℝ), w))
      (y := (r, (0 : E))) (f := ψ) fun t _ => hψ.contDiffAt.of_le (by exact_mod_cast le_top)
    rw [hpt] at hT
    have hry : ((r : ℝ), (0 : E)) = r • e := by ext <;> simp [he]
    rw [hT]
    simp only [hry, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    have hsum : ∀ k, ((k.factorial : ℝ))⁻¹ * (r ^ k * iteratedFDeriv ℝ k ψ ((0 : ℝ), w)
        (fun _ => e)) = r ^ k / (k.factorial : ℝ) * iteratedDeriv k (fun s => ψ (s, w)) 0 :=
      fun k => by
        rw [iteratedDeriv_eq_iteratedFDeriv_inl hψ w k 0, zero_smul, add_zero]
        ring
    rw [Finset.sum_congr rfl fun k _ => hsum k]
    congr 1
    simp only [hR, hD]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [hry, smul_smul, mul_comm t r]
    ring

end ClassicalAnalysis
