/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.DivisionProblems
import DivisionByX.Kernel.HomogeneousPoint
import DivisionByX.Kernel.Continuity

/-!
# The null-solutions in one variable (Corollary A.1)

* `eq_zero_of_monogenic_step_of_one`, `eq_zero_of_harmonic_step_of_one`,
  `IsMonogenicCoeff.eq_zero_of_one`, `IsHarmonicCoeff.eq_zero_of_one` — in one variable a left
  monogenic polynomial is constant and a harmonic one has degree at most one;
* `vecMulD_eq_zero_iff_of_one` — for `m = 1` the null-solutions of `x`, continuous or not, are
  the `δc` (from `exists_eq_rmulD_deltaD_of_vecMulD_eq_zero_of_one` in
  `DivisionByX.Kernel.Continuity`);
* `forall_vecMulD_eq_zero_eq_rmulD_deltaD_iff` — for `m ≥ 1`, the continuous null-solutions of
  `x` are the `δc` if and only if `m = 1`.
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis

variable {m : ℕ}

/-- **One step down in one variable, `x`**: if `∑ⱼ (γⱼ + 1)eⱼc_{γ+εⱼ} = 0` for all `γ` of degree
`≥ k`, then `c_β = 0` for `β` of degree `≥ k + 1`. -/
theorem eq_zero_of_monogenic_step_of_one {c : (Fin 1 → ℕ) → ComplexClifford 1} {k : ℕ}
    (h : ∀ γ : Fin 1 → ℕ, k ≤ γ 0 →
      ∑ j, ((γ j : ℂ) + 1) • (cliffordE j * c (γ + Pi.single j 1)) = 0)
    {β : Fin 1 → ℕ} (hβ : k + 1 ≤ β 0) : c β = 0 := by
  set γ : Fin 1 → ℕ := fun _ => β 0 - 1
  have hγ : γ + Pi.single 0 1 = β := funext fun i => by
    rw [Subsingleton.elim i 0]; simp [γ]; omega
  have h1 := h γ (by simp [γ]; omega)
  rw [Fin.sum_univ_one, hγ, smul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 (by norm_cast)
  · exact eq_zero_of_cliffordE_mul_eq_zero h1

/-- **One step down in one variable, `r²`**: two degrees at a time. -/
theorem eq_zero_of_harmonic_step_of_one {c : (Fin 1 → ℕ) → ComplexClifford 1} {k : ℕ}
    (h : ∀ γ : Fin 1 → ℕ, k ≤ γ 0 →
      ∑ j, (((γ j : ℂ) + 1) * ((γ j : ℂ) + 2)) • c (γ + Pi.single j 1 + Pi.single j 1) = 0)
    {β : Fin 1 → ℕ} (hβ : k + 2 ≤ β 0) : c β = 0 := by
  set γ : Fin 1 → ℕ := fun _ => β 0 - 2
  have hγ : γ + Pi.single 0 1 + Pi.single 0 1 = β := funext fun i => by
    rw [Subsingleton.elim i 0]; simp [γ]; omega
  have h1 := h γ (by simp [γ]; omega)
  rw [Fin.sum_univ_one, hγ, smul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact absurd h1 (by norm_cast)
  · exact h1

/-- In one variable a left monogenic polynomial is constant. -/
theorem _root_.CliffordAnalysis.IsMonogenicCoeff.eq_zero_of_one
    {c : (Fin 1 → ℕ) → ComplexClifford 1} (hmono : IsMonogenicCoeff c) {β : Fin 1 → ℕ}
    (hβ : β 0 ≠ 0) : c β = 0 :=
  eq_zero_of_monogenic_step_of_one (k := 0) (fun γ _ => hmono γ) (by omega)

/-- In one variable a harmonic polynomial has degree at most one. -/
theorem _root_.CliffordAnalysis.IsHarmonicCoeff.eq_zero_of_one {c : (Fin 1 → ℕ) → ComplexClifford 1}
    (hharm : IsHarmonicCoeff c) {β : Fin 1 → ℕ} (hβ : 2 ≤ β 0) : c β = 0 :=
  eq_zero_of_harmonic_step_of_one (k := 0) (fun γ _ => hharm γ) (by omega)

/-- **For `m = 1` the null-solutions of `x` are the `δc`**, continuous or not
(`exists_eq_rmulD_deltaD_of_vecMulD_eq_zero_of_one`). -/
theorem vecMulD_eq_zero_iff_of_one {S : CliffordDist 1} :
    vecMulD S = 0 ↔ ∃ c : ComplexClifford 1, S = rmulD c (deltaD 1) :=
  ⟨exists_eq_rmulD_deltaD_of_vecMulD_eq_zero_of_one, by
    rintro ⟨c, rfl⟩
    rw [vecMulD_rmulD, vecMulD_deltaD, map_zero]⟩

/-- **[Bra24a, Lemma 1] holds exactly for `m = 1`** (`m ≥ 1`): every continuous null-solution of
`x` is a `δc` if and only if `m = 1`; for `m ≥ 2`, `Wδ` is homogeneous of degree `−m − 1`, while
`δc` is homogeneous of degree `−m`. -/
theorem forall_vecMulD_eq_zero_eq_rmulD_deltaD_iff (hm : 1 ≤ m) :
    (∀ S : CliffordDist m, IsContinuousD S → vecMulD S = 0 →
      ∃ c : ComplexClifford m, S = rmulD c (deltaD m)) ↔ m = 1 := by
  constructor
  · intro h
    by_contra h1
    have hm2 : 2 ≤ m := by omega
    set i₀ : Fin m := ⟨0, by omega⟩
    set i₁ : Fin m := ⟨1, by omega⟩
    have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
    set W := (fueterStepD i₀ i₁ ^ 1) (deltaD m)
    obtain ⟨c, hc⟩ := h W (isContinuousD_deltaD.fueterStepD_pow i₀ i₁ 1)
      (vecMulD_fueterStepD_pow_deltaD i₀ i₁ 1)
    have hE : eulerD W = -((m : ℂ) + ((1 : ℕ) : ℂ)) • W :=
      eulerD_fueterStepD_pow_deltaD i₀ i₁ 1
    rw [hc, eulerD_rmulD, eulerD_deltaD, map_smul] at hE
    have h2 : (1 : ℂ) • rmulD c (deltaD m) = 0 := by
      rw [← sub_eq_zero.2 hE]; push_cast; module
    have : W = 0 := by rw [hc]; simpa using h2
    exact fueterStepD_pow_deltaD_ne_zero i₀ i₁ h01 1 this
  · rintro rfl S - hx
    exact vecMulD_eq_zero_iff_of_one.1 hx

end DivisionByX
