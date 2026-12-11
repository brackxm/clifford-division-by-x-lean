/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.NormalizedRadial.KernelConstants
public import ClassicalAnalysis.RadialDistribution.FinitePartRadialPseudofunction

/-!
# `T*_λ` and `U*_λ` as normalizations of the finite parts `T_λ`, `U_λ`

[BDeS04b, §3]: `T*_λ = π^{(λ+m)/2}/Γ((λ+m)/2) T_λ` and `U*_λ = π^{(λ+m+1)/2}/Γ((λ+m+1)/2) U_λ`, with
`T_λ = a_m⟨Fp r₊^{λ+m−1}, Σ⁰[φ]⟩`, `U_λ = a_m⟨Fp r₊^{λ+m−1}, Σ¹[φ]⟩` of [BDS04]
(`ClassicalAnalysis/RadialDistribution/FinitePartRadial.lean`), on a real test function `φ` with compact support, read as a
complex Schwartz function (`testSchwartz`):

* `tStar_testSchwartz_eq_finitePartCont`, `uStar_testSchwartz_eq_finitePartCont` — for complex `λ`
  off `{−m − k}`, with `T_λ`, `U_λ` the continuations `finitePartCont` in `λ`, by the identity theorem
  on the complement of a countable set (`eqOn_compl_of_eqOn_real_Ioo`, with
  `eq_mul_pseudofunction_of_removable` in `ClassicalAnalysis/DistributionTheory/FinitePartRemovable.lean`);
* `tStar_testSchwartz_eq_radialFinitePart`, `uStar_testSchwartz_eq_radialFinitePartCoord` — for every
  real `λ` off `{−m − 2l}`, resp. `{−m − 2l − 1}`; at the removable points `λ = −m − 2l − 1`, resp.
  `−m − 2l`, the source's limits are the monomial pseudofunctions (`eq_mul_pseudofunction_of_removable`);
* `integral_coord_div_norm_mul_fourier_testSchwartz` — Example 1 in its finite-part and principal-value
  forms; `rieszStar_testSchwartz` — Riesz's `R_α` against `Fp r^{α−m}`;
* `tendsto_principalValue_uStar` — `U*_{−m} = Pv ω/r^m`, coordinatewise, on test functions (from
  `CliffordAnalysis/Spherical/HarmonicSphericalMeans.lean`, 2026-12-02).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory Module
open scoped ContDiff SchwartzMap InnerProductSpace FourierTransform

namespace ClassicalAnalysis

variable {m : ℕ} {φ : EuclideanPoint m → ℝ}

/-- A real test function `φ` on `EuclideanPoint m`, as a complex Schwartz function on
`EuclideanSpace ℝ (Fin m)`. -/
def testSchwartz (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
  realTestSchwartz (hφ.comp (euclideanSpaceEquiv m).contDiff)
    (hcs.comp_homeomorph (euclideanSpaceEquiv m).toHomeomorph)

theorem testSchwartz_apply (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (x : EuclideanSpace ℝ (Fin m)) :
    testSchwartz hφ hcs x = (φ (euclideanSpaceEquiv m x) : ℂ) := rfl

/-- Near a pole `s₀ = −m − k₀`, the other poles stay away. -/
theorem eventually_ne_neg_sub_natCast (k₀ : ℕ) :
    ∀ᶠ s in 𝓝[≠] (-(m : ℂ) - k₀), ∀ k : ℕ, s ≠ -(m : ℂ) - k := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds _ one_pos)] with
    s hne hb k hk
  subst hk
  rcases eq_or_ne k k₀ with rfl | hkk
  · exact hne rfl
  · rw [Metric.mem_ball, Complex.dist_eq, show -(m : ℂ) - k - (-(m : ℂ) - k₀) = ((k₀ - k : ℤ) : ℂ) by
      push_cast; ring, Complex.norm_intCast] at hb
    have : (k₀ : ℤ) - k ≠ 0 := by omega
    have h1 : (1 : ℝ) ≤ |((k₀ - k : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs this
    linarith

variable (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
include hm hφ hcs

omit hm in
/-- `∫ |x|^s φ` on `EuclideanSpace ℝ (Fin m)` is the integral on `EuclideanPoint m`, `s` real. -/
theorem integral_cpow_testSchwartz (s : ℝ) :
    ∫ x, (‖x‖ : ℂ) ^ (s : ℂ) * testSchwartz hφ hcs x =
      ((∫ y, euclideanNorm y ^ s * φ y : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal, ← integral_euclideanSpaceEquiv]
  congr 1; funext x
  rw [testSchwartz_apply, euclideanNorm_euclideanSpaceEquiv, ← Complex.ofReal_cpow (norm_nonneg x)]
  push_cast; ring

omit hm in
/-- The same with the weight `⟨x, eⱼ⟩/|x| = ωⱼ`. -/
theorem integral_cpow_inner_testSchwartz (j : Fin m) (s : ℝ) :
    ∫ x, (‖x‖ : ℂ) ^ (s : ℂ) * ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ / ‖x‖ : ℝ) : ℂ) *
        testSchwartz hφ hcs x =
      ((∫ y, y j / euclideanNorm y * (euclideanNorm y ^ s * φ y) : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal, ← integral_euclideanSpaceEquiv]
  congr 1; funext x
  rw [testSchwartz_apply, euclideanNorm_euclideanSpaceEquiv, ← Complex.ofReal_cpow (norm_nonneg x),
    EuclideanSpace.inner_single_right, euclideanSpaceEquiv_apply_coord]
  simp only [one_mul, conj_trivial]
  push_cast; ring

omit hm hφ hcs in
theorem not_mem_range_neg_sub_natCast_of_lt {x : ℝ} (hx : -(m : ℝ) < x) :
    (x : ℂ) ∉ Set.range fun k : ℕ => -(m : ℂ) - k := by
  rintro ⟨k, hk⟩
  have := congrArg Complex.re hk
  simp at this
  have : (0 : ℝ) ≤ k := k.cast_nonneg
  linarith

/-- **[BDeS04b, §3]: `T*_s = π^{(s+m)/2}/Γ((s+m)/2) T_s`** off the poles `s = −m − k` of `T_s`, `T_s`
the continuation `a_m ⟨Fp r₊^{s+m−1}, Σ⁰[φ]⟩` of [BDS04] in the complex `s`, for a real test
function `φ`. -/
theorem tStar_testSchwartz_eq_finitePartCont {s : ℂ} (hs : ∀ k : ℕ, s ≠ -(m : ℂ) - k) :
    tStar (EuclideanSpace ℝ (Fin m)) s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) s *
        finitePartCont (fun r => (sphereIntegralRadial m φ r : ℂ)) (s + m - 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hMc : ContDiff ℝ ∞ (fun r => (sphereIntegralRadial m φ r : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_sphereIntegralRadial hφ)
  have hMd := isBigO_rpow_of_hasCompactSupport
    ((hasCompactSupport_sphereIntegralRadial (m := m) hcs).comp_left Complex.ofReal_zero)
  have hnot : s ∉ Set.range fun k : ℕ => -(m : ℂ) - k := fun ⟨k, hk⟩ => hs k hk.symm
  refine eqOn_compl_of_eqOn_real_Ioo (Set.countable_range _)
    (f := fun s => tStar (EuclideanSpace ℝ (Fin m)) s (testSchwartz hφ hcs))
    (g := fun s => radialNormalizer (EuclideanSpace ℝ (Fin m)) s *
      finitePartCont (fun r => (sphereIntegralRadial m φ r : ℂ)) (s + m - 1))
    (fun s _ => (differentiable_tStar _).analyticAt s)
    (fun s hs => (differentiable_radialNormalizer.analyticAt s).mul
      ((analyticAt_finitePartCont hMc hMd (fun n h => hs ⟨n, by linear_combination -h⟩)).comp
        ((analyticAt_id.add analyticAt_const).sub analyticAt_const)))
    (a := 0) (b := 1) one_pos
    (fun x hx _ => not_mem_range_neg_sub_natCast_of_lt (by linarith)) (fun x hx1 _ => ?_) hnot
  simp only
  rw [tStar_apply_of_lt (by simp; linarith), radialPowerFunctional_apply (by simp; linarith),
    integral_cpow_testSchwartz hφ hcs, ← radialFinitePart_eq_integral hm hφ hcs (by linarith),
    show (x : ℂ) + m - 1 = ((x + m - 1 : ℝ) : ℂ) by push_cast; ring,
    (finitePartCont_ofReal (contDiff_sphereIntegralRadial hφ)
      (hasCompactSupport_sphereIntegralRadial hcs)).2.2.2.1 0 _ (by simp; linarith) (Or.inl rfl),
    radialFinitePart, finitePartIndex_of_lt (by linarith)]

/-- **[BDeS04b, §3]: `U*_s = π^{(s+m+1)/2}/Γ((s+m+1)/2) U_s`** off the poles `s = −m − k`, in each
coordinate `j`, `U_s` the continuation `a_m ⟨Fp r₊^{s+m−1}, Σ¹[φ]⟩` of [BDS04] in the complex `s`. -/
theorem uStar_testSchwartz_eq_finitePartCont (j : Fin m) {s : ℂ}
    (hs : ∀ k : ℕ, s ≠ -(m : ℂ) - k) :
    uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 1) *
        finitePartCont (fun r => (sphereIntegralRadialCoord m j φ r : ℂ)) (s + m - 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hMc : ContDiff ℝ ∞ (fun r => (sphereIntegralRadialCoord m j φ r : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_sphereIntegralRadialCoord hφ j)
  have hMd := isBigO_rpow_of_hasCompactSupport
    ((hasCompactSupport_sphereIntegralRadialCoord (m := m) hcs j).comp_left Complex.ofReal_zero)
  have hnot : s ∉ Set.range fun k : ℕ => -(m : ℂ) - k := fun ⟨k, hk⟩ => hs k hk.symm
  refine eqOn_compl_of_eqOn_real_Ioo (Set.countable_range _)
    (f := fun s => uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) s
      (testSchwartz hφ hcs))
    (g := fun s => radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 1) *
      finitePartCont (fun r => (sphereIntegralRadialCoord m j φ r : ℂ)) (s + m - 1))
    (fun s _ => (differentiable_uStar _ _).analyticAt s)
    (fun s hs => ((differentiable_radialNormalizer.comp
        (differentiable_id.add_const (1 : ℂ))).analyticAt s).mul
      ((analyticAt_finitePartCont hMc hMd (fun n h => hs ⟨n, by linear_combination -h⟩)).comp
        ((analyticAt_id.add analyticAt_const).sub analyticAt_const)))
    (a := 0) (b := 1) one_pos
    (fun x hx _ => not_mem_range_neg_sub_natCast_of_lt (by linarith)) (fun x hx1 _ => ?_) hnot
  simp only
  rw [uStar_apply_of_lt _ (by simp; linarith), radialDirFunctional_apply _ (by simp; linarith),
    integral_cpow_inner_testSchwartz hφ hcs,
    ← radialFinitePartCoord_eq_integral hm hφ hcs j (by linarith),
    show (x : ℂ) + m - 1 = ((x + m - 1 : ℝ) : ℂ) by push_cast; ring,
    (finitePartCont_ofReal (contDiff_sphereIntegralRadialCoord hφ j)
      (hasCompactSupport_sphereIntegralRadialCoord hcs j)).2.2.2.1 0 _ (by simp; linarith)
        (Or.inl rfl),
    radialFinitePartCoord, finitePartIndex_of_lt (by linarith)]

/-- **[BDeS04b, §3]: `T*_s = π^{(s+m)/2}/Γ((s+m)/2) T_s` for every real `s ≠ −m − 2l`**, `T_s` the
finite part `radialFinitePart` of [BDS04]; at `s = −m − 2l − 1` the finite part is the monomial
pseudofunction, the limit of [BDeS04b, §3]. -/
theorem tStar_testSchwartz_eq_radialFinitePart {s : ℝ} (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * l) :
    tStar (EuclideanSpace ℝ (Fin m)) s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) s * (radialFinitePart m s φ : ℂ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  by_cases hk : ∀ k : ℕ, (s : ℂ) ≠ -(m : ℂ) - k
  · rw [tStar_testSchwartz_eq_finitePartCont hm hφ hcs hk,
      show (s : ℂ) + m - 1 = ((s + m - 1 : ℝ) : ℂ) by push_cast; ring]
    have hstrip := finitePartIndex_strip (μ := s + m - 1) fun k hk0 h => hk (k - 1) (by
      have : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        ← Complex.ofReal_sub, Complex.ofReal_inj, this]
      linarith)
    rw [(finitePartCont_ofReal (contDiff_sphereIntegralRadial hφ)
      (hasCompactSupport_sphereIntegralRadial hcs)).2.2.2.1 _ _ hstrip.1 hstrip.2, radialFinitePart]
  · simp only [not_forall, not_not] at hk
    obtain ⟨k, hk⟩ := hk
    have hsk : s = -(m : ℝ) - k := by exact_mod_cast hk
    obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' k
    · exact absurd (by rw [hsk]; push_cast; ring : s = -(m : ℝ) - 2 * l) (hs l)
    · have hval := eq_mul_pseudofunction_of_removable (F := fun s =>
          tStar (EuclideanSpace ℝ (Fin m)) s (testSchwartz hφ hcs))
        (c := radialNormalizer (EuclideanSpace ℝ (Fin m))) (s₀ := (s : ℂ)) (a := (m : ℂ) - 1)
        ((differentiable_tStar _).continuous.continuousAt)
        (differentiable_radialNormalizer.continuous.continuousAt)
        (contDiff_sphereIntegralRadial hφ) (hasCompactSupport_sphereIntegralRadial hcs)
        (k := 2 * l + 1) (iteratedDeriv_sphereIntegralRadial_zero_of_odd hφ ⟨l, rfl⟩)
        (by rw [hk]; push_cast; ring) (by
          rw [hk]
          filter_upwards [eventually_ne_neg_sub_natCast (m := m) (2 * l + 1)] with z hz
          refine ⟨fun n h => hz n (by linear_combination h), ?_⟩
          rw [tStar_testSchwartz_eq_finitePartCont hm hφ hcs hz]; ring_nf)
      rw [hval, radialFinitePart_eq_pseudofunction hφ hcs (l := l + 1) (by rw [hsk]; push_cast; ring),
        show 2 * l + 1 + 1 = 2 * (l + 1) by ring]

/-- **[BDeS04b, §3]: `U*_s = π^{(s+m+1)/2}/Γ((s+m+1)/2) U_s` for every real `s ≠ −m − 2l − 1`**, in
each coordinate, `U_s` the finite part `radialFinitePartCoord` of [BDS04]; at `s = −m − 2l` the finite
part is the monomial pseudofunction, the limit of [BDeS04b, §3]. -/
theorem uStar_testSchwartz_eq_radialFinitePartCoord (j : Fin m) {s : ℝ}
    (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * l - 1) :
    uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) s (testSchwartz hφ hcs) =
      radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 1) * (radialFinitePartCoord m j s φ : ℂ) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  by_cases hk : ∀ k : ℕ, (s : ℂ) ≠ -(m : ℂ) - k
  · rw [uStar_testSchwartz_eq_finitePartCont hm hφ hcs j hk,
      show (s : ℂ) + m - 1 = ((s + m - 1 : ℝ) : ℂ) by push_cast; ring]
    have hstrip := finitePartIndex_strip (μ := s + m - 1) fun k hk0 h => hk (k - 1) (by
      have : ((k - 1 : ℕ) : ℝ) = k - 1 := by rw [Nat.cast_sub (by omega)]; simp
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        ← Complex.ofReal_sub, Complex.ofReal_inj, this]
      linarith)
    rw [(finitePartCont_ofReal (contDiff_sphereIntegralRadialCoord hφ j)
      (hasCompactSupport_sphereIntegralRadialCoord hcs j)).2.2.2.1 _ _ hstrip.1 hstrip.2,
      radialFinitePartCoord]
  · simp only [not_forall, not_not] at hk
    obtain ⟨k, hk⟩ := hk
    have hsk : s = -(m : ℝ) - k := by exact_mod_cast hk
    obtain ⟨l, rfl | rfl⟩ := Nat.even_or_odd' k
    · have hval := eq_mul_pseudofunction_of_removable (F := fun s =>
          uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) s (testSchwartz hφ hcs))
        (c := fun s => radialNormalizer (EuclideanSpace ℝ (Fin m)) (s + 1)) (s₀ := (s : ℂ))
        (a := (m : ℂ) - 1)
        ((differentiable_uStar _ _).continuous.continuousAt)
        ((differentiable_radialNormalizer.comp (differentiable_id.add_const 1)).continuous.continuousAt)
        (contDiff_sphereIntegralRadialCoord hφ j) (hasCompactSupport_sphereIntegralRadialCoord hcs j)
        (k := 2 * l) (iteratedDeriv_sphereIntegralRadialCoord_zero_of_even j φ ⟨l, by ring⟩)
        (by rw [hk]; push_cast; ring) (by
          rw [hk]
          filter_upwards [eventually_ne_neg_sub_natCast (m := m) (2 * l)] with z hz
          refine ⟨fun n h => hz n (by linear_combination h), ?_⟩
          rw [uStar_testSchwartz_eq_finitePartCont hm hφ hcs j hz]; ring_nf)
      rw [hval, radialFinitePartCoord_eq_pseudofunction hφ hcs j (l := l)
        (by rw [hsk]; push_cast; ring)]
    · exact absurd (by rw [hsk]; push_cast; ring : s = -(m : ℝ) - 2 * l - 1) (hs l)

/-- **[BDeS04b, Example 1]: `F[ω] = −i Γ((m+1)/2)/π^{(m+1)/2} U*_{−m} = −(2i/a_{m+1}) Fp ω/r^m`**, in
each coordinate, on a real test function: `∫ ωⱼ 𝓕φ = −i Γ((m+1)/2)/π^{(m+1)/2} ⟨U_{−m}, φ⟩ⱼ`, and
`⟨U_{−m}, φ⟩ⱼ = lim_{ε→0⁺} ∫_{|y|>ε} (yⱼ/|y|) φ(y)/|y|^m`, so `U_{−m} = −Pv ω̄/r^m` and
`F[ω] = (2i/a_{m+1}) Pv ω̄/r^m`. -/
theorem integral_coord_div_norm_mul_fourier_testSchwartz (j : Fin m) :
    ∫ x, ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ / ‖x‖ : ℝ) : ℂ) * 𝓕 (testSchwartz hφ hcs) x =
      -Complex.I * ((Real.Gamma ((m + 1) / 2) / Real.pi ^ (((m : ℝ) + 1) / 2) : ℝ) : ℂ) *
        (radialFinitePartCoord m j (-(m : ℝ)) φ : ℂ) ∧
    Tendsto (fun ε : ℝ => ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        y j / euclideanNorm y * (euclideanNorm y ^ (-(m : ℝ)) * φ y))
      (𝓝[>] 0) (𝓝 (radialFinitePartCoord m j (-(m : ℝ)) φ)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa using hm)
  refine ⟨?_, tendsto_setIntegral_coord_div_rpow_neg hm hφ hcs j⟩
  have h := integral_inner_div_norm_mul_fourier (V := EuclideanSpace ℝ (Fin m))
    (EuclideanSpace.single j 1) (testSchwartz hφ hcs)
  simp only [finrank_euclideanSpace_fin] at h
  rw [h, show -(m : ℂ) = ((-(m : ℝ) : ℝ) : ℂ) by push_cast; ring,
    uStar_testSchwartz_eq_radialFinitePartCoord hm hφ hcs j (fun l h => by
      have : (0 : ℝ) ≤ l := l.cast_nonneg
      linarith),
    show ((-(m : ℝ) : ℝ) : ℂ) + 1 = (((1 : ℝ) - m : ℝ) : ℂ) by push_cast; ring,
    radialNormalizer_ofReal]
  simp only [finrank_euclideanSpace_fin]
  rw [show ((1 : ℝ) - m + m) / 2 = 1 / 2 by ring,
    Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, div_self (Real.sqrt_ne_zero'.2 Real.pi_pos),
    Complex.ofReal_one, one_mul]

/-- **[BDeS04b, §6], Riesz's kernels**: for `α ∉ {0, −2, −4, …}`,
`R_α = Γ((m − α)/2)/(2^α π^{m/2} Γ(α/2)) Fp r^{α−m} = Γ((m − α)/2)/(2^α π^{(α+m)/2}) T*_{α−m}`, on a
real test function, `Fp r^{α−m}` the finite part `radialFinitePart` of [BDS04]. -/
theorem rieszStar_testSchwartz {α : ℝ} (hα : ∀ l : ℕ, α ≠ -(2 * l : ℝ)) :
    rieszStar (V := EuclideanSpace ℝ (Fin m)) α (testSchwartz hφ hcs) =
      ((Real.Gamma ((m - α) / 2) / (2 ^ α * Real.pi ^ ((m : ℝ) / 2) * Real.Gamma (α / 2)) : ℝ) :
        ℂ) * (radialFinitePart m (α - m) φ : ℂ) := by
  rw [rieszStar, smul_apply, smul_eq_mul]
  simp only [finrank_euclideanSpace_fin]
  rw [show (α : ℂ) - m = ((α - m : ℝ) : ℂ) by push_cast; ring,
    tStar_testSchwartz_eq_radialFinitePart hm hφ hcs (fun l h => hα l (by linarith)),
    radialNormalizer_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
  simp only [finrank_euclideanSpace_fin]
  congr 2
  have hG : Real.Gamma (α / 2) ≠ 0 := Real.Gamma_ne_zero fun n h => hα n (by linarith)
  have hπ := Real.pi_pos
  rw [show (α - m + (m : ℝ)) / 2 = α / 2 by ring, show (α + (m : ℝ)) / 2 = (m : ℝ) / 2 + α / 2 by
    ring, Real.rpow_add hπ]
  field_simp

end ClassicalAnalysis

namespace ClassicalAnalysis

/-! ## `U*_{−m} = Pv ω/r^m` on test functions -/

/-- **`U*_{−m}` is the principal value `Pv ω/r^m`** in each coordinate:
`⟨U*_{−m}, φ⟩ⱼ = lim_{ε→0⁺} ∫_{|x|>ε} (xⱼ/|x|) φ(x)/|x|^m dx` (for `m = 1`, `Pv 1/x`). -/
theorem tendsto_principalValue_uStar (hm : 0 < m) {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) (j : Fin m) :
    Tendsto (fun ε : ℝ => ((∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        y j / euclideanNorm y * (euclideanNorm y ^ (-(m : ℝ)) * φ y) : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 (uStar (EuclideanSpace ℝ (Fin m)) (EuclideanSpace.single j 1) (-(m : ℂ))
        (testSchwartz hφ hcs))) := by
  have h := uStar_testSchwartz_eq_radialFinitePartCoord hm hφ hcs j (s := -(m : ℝ))
    (fun l h => by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
  rw [show ((-(m : ℝ) : ℝ) : ℂ) = -(m : ℂ) by push_cast; ring,
    show (-(m : ℂ)) + 1 = (((1 : ℝ) - m : ℝ) : ℂ) by push_cast; ring, radialNormalizer_ofReal,
    finrank_euclideanSpace_fin, show ((1 : ℝ) - m + m) / 2 = 1 / 2 by ring,
    Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, div_self (Real.sqrt_pos.2 Real.pi_pos).ne',
    Complex.ofReal_one, one_mul] at h
  rw [h]
  exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_setIntegral_coord_div_rpow_neg hm hφ hcs j)

end ClassicalAnalysis
