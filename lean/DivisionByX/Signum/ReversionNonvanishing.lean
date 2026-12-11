/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.RadialFamilies
import CliffordAnalysis.Distribution.TemperedRadialFamilies
import DivisionByX.Kernel.PredicateClosure
import Mathlib.Tactic.TypeStar

/-!
# Reversion of Clifford-valued distributions, and `T_t ≠ 0`

* `revD` — the reversion `a ↦ ã` of `ℂ ⊗ ℝ_{0,m}` applied to the values of a distribution; it
  fixes scalars and vectors and reverses products, so `(aT)~ = T̃ã` (`revD_lmulD`, `revD_rmulD`;
  `ẽⱼ = eⱼ`, `reverse_cliffordE`), a scalar
  distribution is fixed (`IsScalarD.revD_eq`), `Ũ_λ = U_λ` (`revD_distU`), and `Γ` of a scalar
  distribution, a sum of bivectors `eₚe_q` times scalars, changes sign (`revD_gammaD_of_isScalarD`);
* `tStar_ne_zero_of_lt`, `distT_ne_zero_of_lt`, `distT_ne_zero` — `T_t ≠ 0` for every `t ∈ ℂ`:
  for `Re t > −m`, `T_t` is integration against a nonzero multiple of `|x|^t`, which a locally
  integrable function vanishing against every test function cannot be; below by
  `r^{2k}T_t = T_{t+2k}`;
* `coordMulD_distT_ne_zero` — `xⱼT_t ≠ 0` for every `t`: else `L_{jk}(xⱼT_t) = −x_kT_t`
  gives `x_kT_t = 0` for all `k`, and `r²T_t = T_{t+2} = 0`.
-/

@[expose] public section

open scoped Distributions SchwartzMap ContDiff

namespace DivisionByX

open CliffordAnalysis ClassicalAnalysis MeasureTheory Filter Topology Module

variable {m : ℕ}

/-- **Reversion of the values** of a distribution. -/
noncomputable def revD : CliffordDist m →ₗ[ℂ] CliffordDist m where
  toFun T := ((CliffordAlgebra.reverse : ComplexClifford m →ₗ[ℂ] ComplexClifford m).restrictScalars
    ℝ).comp T
  map_add' T T' := by ext φ; simp
  map_smul' c T := by ext φ; simp

@[simp] private theorem revD_apply (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    revD T φ = CliffordAlgebra.reverse (T φ) := rfl

private theorem revD_lmulD (a : ComplexClifford m) (T : CliffordDist m) :
    revD (lmulD a T) = rmulD (CliffordAlgebra.reverse a) (revD T) := by
  ext φ; simp [CliffordAlgebra.reverse.map_mul]

theorem revD_rmulD (a : ComplexClifford m) (T : CliffordDist m) :
    revD (rmulD a T) = lmulD (CliffordAlgebra.reverse a) (revD T) := by
  ext φ; simp [CliffordAlgebra.reverse.map_mul]

theorem reverse_cliffordE (j : Fin m) : CliffordAlgebra.reverse (cliffordE j) = cliffordE j :=
  CliffordAlgebra.reverse_ι _

theorem _root_.CliffordAnalysis.IsScalarD.revD_eq {T : CliffordDist m} (hT : IsScalarD T) :
    revD T = T := by
  obtain ⟨f, rfl⟩ := hT
  ext φ; simp [scalarD, CliffordAlgebra.reverse.map_one]

/-- **`Ũ_λ = U_λ`**: `U_λ` is vector-valued. -/
theorem revD_distU (s : ℂ) : revD (distU m s) = distU m s := by
  ext φ
  rw [revD_apply, distU_apply, map_sum]
  simp only [map_smul, reverse_cliffordE]

/-- **`Γ` of a scalar distribution changes sign under reversion**: it is `−Σ eₚe_q L_{pq}S` with
`L_{pq}S` scalar, and `(eₚe_q)~ = e_qeₚ = −eₚe_q`. -/
theorem revD_gammaD_of_isScalarD {S : CliffordDist m} (hS : IsScalarD S) :
    revD (gammaD S) = -gammaD S := by
  rw [gammaD_apply, map_neg, map_sum, neg_neg, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpq : p.1 ≠ p.2 := ne_of_lt (Finset.mem_filter.1 hp).2
  rw [revD_lmulD, CliffordAlgebra.reverse.map_mul, reverse_cliffordE, reverse_cliffordE,
    (hS.angMomD _ _).revD_eq, ← (hS.angMomD _ _).lmulD_eq, cliffordE_mul_comm_of_ne hpq.symm,
    lmulD_neg, neg_neg]

/-- **`T*_s ≠ 0` for `Re s > −dim V`**: `T*_s` is integration against `N(s)|x|^s` with `N(s) ≠ 0`,
and a locally integrable function that integrates to zero against every test function vanishes
almost everywhere, while `|x|^s ≠ 0` for `x ≠ 0`. -/
private theorem tStar_ne_zero_of_lt {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Nontrivial V] {s : ℂ}
    (h : -(finrank ℝ V : ℝ) < s.re) : tStar V s ≠ 0 := by
  intro h0
  have hF := isFunctionDist_tStar (V := V) h
  have hN : radialNormalizer V s ≠ 0 :=
    radialNormalizer_ne_zero_of_re_pos (by simp; linarith)
  set f : V → ℂ := fun x => (‖x‖ : ℂ) ^ s
  -- `f` is locally integrable
  have hloc : LocallyIntegrable f volume := fun x₀ => by
    let b : ContDiffBump x₀ := ⟨1, 2, one_pos, one_lt_two⟩
    have hb : HasCompactSupport (fun x => ((b x : ℝ) : ℂ)) :=
      b.hasCompactSupport.comp_left Complex.ofReal_zero
    have hbc : ContDiff ℝ ∞ (fun x => ((b x : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp b.contDiff
    have hi := (hF (hb.toSchwartzMap hbc)).1
    refine ⟨Metric.ball x₀ 1, Metric.ball_mem_nhds x₀ one_pos, ?_⟩
    have hi' : IntegrableOn (fun x => (radialNormalizer V s)⁻¹ *
        (radialNormalizer V s * f x * ((b x : ℝ) : ℂ))) (Metric.ball x₀ 1) :=
      (hi.const_mul _).integrableOn
    refine hi'.congr_fun (fun x hx => ?_) measurableSet_ball
    have h1 : b x = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx)
    simp only [h1, Complex.ofReal_one, mul_one]
    field_simp
  have hae : ∀ᵐ x ∂(volume : Measure V), f x = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgs => ?_
    have hgc : HasCompactSupport (fun x => ((g x : ℝ) : ℂ)) := hgs.comp_left Complex.ofReal_zero
    have hgd : ContDiff ℝ ∞ (fun x => ((g x : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp hg
    have := (hF (hgc.toSchwartzMap hgd)).2
    rw [h0] at this
    simp only [zero_apply, HasCompactSupport.toSchwartzMap_toFun] at this
    have e : ∫ x, g x • f x = (radialNormalizer V s)⁻¹ *
        ∫ x, radialNormalizer V s * f x * ((g x : ℝ) : ℂ) := by
      rw [← integral_const_mul]; congr 1; ext x; rw [Complex.real_smul]; field_simp
    rw [e, ← this, mul_zero]
  have hne : ∀ᵐ x ∂(volume : Measure V), x ≠ 0 := by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (μ := (volume : Measure V)) 0)] with x hx
    exact hx
  obtain ⟨x, hx, hx0⟩ := (hae.and hne).exists
  simp only [f] at hx
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast norm_ne_zero_iff.2 hx0)] at hx
  exact Complex.exp_ne_zero _ hx

/-- **`T_t ≠ 0` for `Re t > −m`** (`m ≥ 1`): `T_t` is the restriction of the tempered `T*_t/N(t)`,
and `T*_t ≠ 0` (`tStar_ne_zero_of_lt`). -/
private theorem distT_ne_zero_of_lt (hm : 0 < m) {t : ℂ}
    (ht : -(m : ℝ) < t.re) : distT m t ≠ 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hs : ∀ l : ℕ, t ≠ -(m : ℂ) - 2 * l := fun l h => by
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.neg_re, Complex.natCast_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero] at this
    linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  have hN : radialNormalizer (EuclideanSpace ℝ (Fin m)) t ≠ 0 := by
    rw [radialNormalizer_eq_piCpowGammaInv]
    exact piCpowGammaInv_ne_zero (ClassicalAnalysis.half_ne_neg_natCast hs)
  intro h
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual ℂ (ComplexClifford m), ℓ 1 ≠ 0 := by
    by_contra h'
    push Not at h'
    exact one_ne_zero ((Module.forall_dual_apply_eq_zero_iff ℂ (1 : ComplexClifford m)).1 h')
  have h0 : tempT (m := m) t = 0 :=
    restrictT_injective (by rw [restrictT_tempT hm hs, h, map_zero])
  have h1 := LinearMap.congr_fun h0 ℓ
  rw [tempT, ofCoordT_apply, LinearMap.zero_apply] at h1
  have ht' : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) : ℝ) < t.re := by
    rw [finrank_euclideanSpace_fin]; exact ht
  refine tStar_ne_zero_of_lt ht' (ContinuousLinearMap.ext fun ψ => ?_)
  have h3 : ℓ 1 * ((radialNormalizer (EuclideanSpace ℝ (Fin m)) t)⁻¹ *
      tStar (EuclideanSpace ℝ (Fin m)) t ψ) = 0 := by
    have := congrArg (fun S : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ) => S ψ) h1
    simpa using this
  rcases mul_eq_zero.1 h3 with h3 | h3
  · exact absurd h3 hℓ
  rcases mul_eq_zero.1 h3 with h3 | h3
  · exact absurd h3 (inv_ne_zero hN)
  · exact h3

/-- **`T_t ≠ 0` for every `t`** (`m ≥ 1`), by `r^{2k}T_t = T_{t+2k}` with `Re t + 2k > −m`. -/
private theorem distT_ne_zero (hm : 0 < m) (t : ℂ) : distT m t ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((-(m : ℝ) - t.re) / 2)
  intro h
  have h1 := (normSqMulD_iterate_distT_distU (m := m) k t).1
  rw [h, iterate_map_zero] at h1
  exact distT_ne_zero_of_lt hm (t := t + 2 * k) (by simp; linarith) h1.symm

/-- **`xⱼT_t ≠ 0` for every `t`** (`m ≥ 1`). -/
theorem coordMulD_distT_ne_zero (j : Fin m) (t : ℂ) :
    coordMulD j (distT m t) ≠ 0 := by
  have hm : 0 < m := j.pos
  intro h
  have hall : ∀ k, coordMulD k (distT m t) = 0 := fun k => by
    by_cases hk : k = j
    · rw [hk, h]
    · have h1 := angMomD_coordMulD j k j (distT m t)
      rw [h, map_zero, angMomD_distT, map_zero, zero_add] at h1
      simp only [Ne.symm hk, ↓reduceIte, zero_sub] at h1
      exact neg_eq_zero.1 h1.symm
  have h2 := normSqMulD_distT (m := m) t
  rw [normSqMulD_apply] at h2
  simp only [hall, map_zero, Finset.sum_const_zero] at h2
  exact distT_ne_zero hm (t + 2) h2.symm

end DivisionByX
