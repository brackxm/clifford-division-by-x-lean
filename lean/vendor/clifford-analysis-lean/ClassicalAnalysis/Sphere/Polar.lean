/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import ClassicalAnalysis.Sphere.UnitSphere
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Polar integration on `ℝⁿ` and the surface measure of `S^{n−1}`

The shared foundation of the analysis on the sphere: the surface measure `σ` of the unit sphere
`S^{n−1}`, its total mass, and the polar integration formula on the library's coordinate model
`EuclideanPoint n`,

`∫_{ℝⁿ} f(x) dx = ∫₀^∞ ∫_{S^{n−1}} f(rω) r^{n−1} dσ(ω) dr`,

with its radial and homogeneous special cases.  Nothing here is Clifford-specific: every
statement is for functions with values in an arbitrary real normed space.

## Main results

* `measurePreserving_euclideanSpaceEquiv` — the identification of `EuclideanSpace ℝ (Fin n)`
  with `EuclideanPoint n` is measure preserving, and `norm_euclideanSpaceEquiv_symm` — it carries
  mathlib's Euclidean norm to `euclideanNorm x = √(∑ᵢ xᵢ²)`.
* `sphereMeasure`, `sphereMeasure_apply` — the measure on `unitSphere n`, and its defining
  property `σ(A) = n · vol((0, 1) · A)`.
* `sphereMeasure_real_univ`, `sphereMeasure_real_univ_eq_two_mul` — its total mass
  `n π^{n/2} / Γ(n/2 + 1) = 2 π^{n/2} / Γ(n/2)`, for every `n` (both sides vanish at `n = 0`).
* `sphereArea` — `a_n = σ(S^{n−1})`, with `sphereArea_pos` and `sphereArea_three` (`a₃ = 4π`).
* `integral_eq_integral_unitSphere_prod`, `integrable_iff_integrable_unitSphere_prod` — for
  `0 < n`, integration and integrability on `ℝⁿ` are those on `S^{n−1} × (0, ∞)` for
  `σ ⊗ r^{n−1} dr`; the integral statement needs no integrability hypothesis.
* `integral_eq_integral_Ioi_integral_unitSphere`, `integral_eq_integral_unitSphere_integral_Ioi`
  — **the polar integration formula**, in both orders, for integrable `f`.
* `integral_radial`, `integrable_radial_iff` — `∫ g(|x|) dx = σ(S^{n−1}) ∫₀^∞ g(r) r^{n−1} dr`.
* `integral_radial_smul_homogeneous` — for `f` homogeneous of degree `k` along rays and any radial
  weight `g`, `∫ g(|x|) f(x) dx = (∫₀^∞ r^{n−1+k} g(r) dr) · ∫_{S^{n−1}} f dσ`, with no
  integrability hypothesis; `integral_gaussian_smul_homogeneous` is the Gaussian weight
  `e^{−|x|²/2}` (`gaussian`), where the radial factor is `2^{(n+k)/2−1} Γ((n+k)/2)`, the half-line
  moment `∫₀^∞ e^{−r²/2} r^N dr = 2^{(N+1)/2−1} Γ((N+1)/2)` (`integral_Ioi_pow_mul_exp_neg_sq_div_two`,
  `integral_exp_mul_pow`).
* `integral_gaussian_eq_sqrt_two_pi_pow` — the check on the normalization: the polar route gives
  `∫ e^{−|x|²/2} dx = (2π)^{n/2}`, the value `integral_gaussian_eq` computes independently as a
  product of one-variable integrals.
* `sphereMeasure.instIsOpenPosMeasure`, `integrable_sphereMeasure_of_continuous` — `σ` has full
  support, and continuous functions on the sphere are integrable.
* `linearIsometrySphereHomeomorph`, `measurePreserving_linearIsometrySphereHomeomorph`,
  `integral_comp_linearIsometrySphereHomeomorph` — a linear isometry of `ℝⁿ` acts on the sphere
  and preserves `σ`.
* `euclideanBall`, `euclideanClosedBall` — the balls `|x − c| < r`, `|x − c| ≤ r` of
  `EuclideanPoint n` for `euclideanNorm`, open, measurable, closed and compact, and read in
  `EuclideanSpace` (`mem_euclideanBall_iff`, `mem_euclideanClosedBall_iff`).

## The two models, again

`EuclideanPoint n = Fin n → ℝ` carries the sup norm, and mathlib's polar decomposition
(`MeasureTheory.Measure.toSphere`, `Measure.measurePreserving_homeomorphUnitSphereProd`) is for
the norm of the space it is applied to, so on `EuclideanPoint n` it would decompose along cubes.
Everything is therefore done in `EuclideanSpace ℝ (Fin n)` and transported by
`euclideanSpaceEquiv`, through which `Sphere/UnitSphere.lean` defines `unitSphere n` (and
`Spherical/Restriction.lean` of `CliffordAnalysis` the restriction `sphereRestrict` of a
polynomial): the sphere here is that round sphere, and a restricted polynomial is a function on
the space `sphereMeasure` measures.  The transport is measure preserving
because it is `WithLp.ofLp`, for which the pinned mathlib proves `PiLp.volume_preserving_ofLp`.

## What `σ` is

`sphereMeasure n` is mathlib's `Measure.toSphere` of Lebesgue measure: the cone measure,
`σ(A) = n · vol{rω : 0 < r < 1, ω ∈ A}`.  On the round sphere this is the classical surface
measure, and the formulas above — the total mass `2π^{n/2}/Γ(n/2)` and polar integration — are
the ones the sources use.  That it coincides with the `(n−1)`-dimensional Hausdorff measure on
`S^{n−1}` is not proved here, and nothing below needs it.

## What is not here

No `L²(S^{n−1})` here (see `Spherical/SphereIntegral.lean`, `Spherical/Orthogonality.lean` of
`CliffordAnalysis`), no
completeness on the sphere, no `DE = δ`, no Gegenbauer orthogonality and no closed-form
Clifford–Hermite norms: this module is the integration those items share (`docs/plan.md` §4,
items 1–4).  The hypothesis `0 < n` of the integration formulas is genuine: for `n = 0`, `ℝ⁰` is
a point of mass `1` while the sphere `S^{−1}` is empty.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Pointwise
open MeasureTheory Set Metric

namespace ClassicalAnalysis

variable {n : ℕ}

/-! ## The Euclidean norm and the measure-preserving identification -/

/-- **The metric compatibility of the two models.**  Mathlib's Euclidean norm, read on
`EuclideanPoint n` through `euclideanSpaceEquiv`, is `euclideanNorm`. -/
theorem norm_euclideanSpaceEquiv_symm (x : EuclideanPoint n) :
    ‖(euclideanSpaceEquiv n).symm x‖ = euclideanNorm x := by
  rw [EuclideanSpace.norm_eq, euclideanNorm, euclideanNormSq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [euclideanSpaceEquiv, sq_abs]

/-- `‖x‖² = |x|²` through `euclideanSpaceEquiv`. -/
theorem norm_sq_euclideanSpaceEquiv_symm (x : EuclideanPoint n) :
    ‖(euclideanSpaceEquiv n).symm x‖ ^ 2 = euclideanNormSq x := by
  rw [norm_euclideanSpaceEquiv_symm, sq_euclideanNorm]

/-- `euclideanNorm` of a transported point is mathlib's Euclidean norm. -/
theorem euclideanNorm_euclideanSpaceEquiv (y : EuclideanSpace ℝ (Fin n)) :
    euclideanNorm (euclideanSpaceEquiv n y) = ‖y‖ := by
  rw [← norm_euclideanSpaceEquiv_symm, ContinuousLinearEquiv.symm_apply_apply]

/-- The coordinates of a point of the sphere have squares summing to one. -/
theorem sum_sq_euclideanSpaceEquiv (u : unitSphere n) :
    ∑ k, euclideanSpaceEquiv n u.1 k ^ 2 = 1 :=
  sum_sq_of_mem_unitSphere u.2

/-- A point of the unit sphere has norm `1`. -/
theorem euclideanNorm_unitSphere (ω : unitSphere n) :
    euclideanNorm (euclideanSpaceEquiv n ω) = 1 := by
  rw [euclideanNorm_euclideanSpaceEquiv, mem_unitSphere_iff.1 ω.2]

/-- The identification `EuclideanSpace ℝ (Fin n) ≃ EuclideanPoint n` is measure preserving for
the two volumes: it is `WithLp.ofLp`, and this is mathlib's `PiLp.volume_preserving_ofLp`. -/
theorem measurePreserving_euclideanSpaceEquiv :
    MeasurePreserving (euclideanSpaceEquiv n) volume volume :=
  PiLp.volume_preserving_ofLp (Fin n)

/-- The inverse identification is measure preserving. -/
theorem measurePreserving_euclideanSpaceEquiv_symm :
    MeasurePreserving (euclideanSpaceEquiv n).symm volume volume :=
  PiLp.volume_preserving_toLp (Fin n)

/-- Integrals on `EuclideanPoint n` may be computed on `EuclideanSpace ℝ (Fin n)`. -/
theorem integral_euclideanSpaceEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EuclideanPoint n → F) :
    ∫ y, f (euclideanSpaceEquiv n y) = ∫ x, f x :=
  measurePreserving_euclideanSpaceEquiv.integral_comp
    (euclideanSpaceEquiv n).toHomeomorph.measurableEmbedding f

/-! ## The surface measure -/

/-- The surface measure `σ` of the unit sphere `S^{n−1}`: mathlib's `Measure.toSphere` of
Lebesgue measure on `EuclideanSpace ℝ (Fin n)`, on the round sphere `unitSphere n` of
`Sphere/UnitSphere.lean`. -/
def sphereMeasure (n : ℕ) : Measure (unitSphere n) :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- `σ` is finite. -/
instance : IsFiniteMeasure (sphereMeasure n) := by
  unfold sphereMeasure; infer_instance

/-- The defining property of `σ`: `σ(A) = n · vol((0, 1) · A)`, `n` times the volume of the
cone of height one over `A`. -/
theorem sphereMeasure_apply {A : Set (unitSphere n)} (hA : MeasurableSet A) :
    sphereMeasure n A =
      n * volume (Ioo (0 : ℝ) 1 • ((↑) '' A : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [sphereMeasure, Measure.toSphere_apply' _ hA, finrank_euclideanSpace_fin]

/-- The total mass of `σ` is `n` times the volume of the unit ball. -/
theorem sphereMeasure_univ :
    sphereMeasure n univ = n * volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rw [sphereMeasure, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin]

/-- **The area of `S^{n−1}`**, `n π^{n/2} / Γ(n/2 + 1)`, through mathlib's volume of the
Euclidean ball.  True for every `n`: at `n = 0` both sides are `0`. -/
theorem sphereMeasure_real_univ :
    (sphereMeasure n).real univ = n * (Real.sqrt Real.pi ^ n / Real.Gamma (n / 2 + 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sphereMeasure, Measure.toSphere_real_apply_univ]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [sphereMeasure, Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin,
    measureReal_def, EuclideanSpace.volume_ball]
  simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
  rw [ENNReal.toReal_ofReal (by positivity)]

/-- The area of `S^{n−1}` in its usual form, `2 π^{n/2} / Γ(n/2)`.  Also true at `n = 0`,
where mathlib's `Γ(0) = 0` makes the right side `0`. -/
theorem sphereMeasure_real_univ_eq_two_mul :
    (sphereMeasure n).real univ = 2 * Real.sqrt Real.pi ^ n / Real.Gamma (n / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sphereMeasure_real_univ]
  have h : (n : ℝ) / 2 ≠ 0 := by positivity
  rw [sphereMeasure_real_univ, Real.Gamma_add_one h]
  field_simp

open Real in
/-- `A₂ = 4π`, the area of `S²`. -/
theorem sphereMeasure_real_univ_three : (sphereMeasure 3).real univ = 4 * π := by
  rw [sphereMeasure_real_univ_eq_two_mul]
  have hG : Real.Gamma ((3 : ℕ) / 2 : ℝ) = √π / 2 := by
    rw [show ((3 : ℕ) / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  rw [hG]
  have hπ : √π ^ 3 = π * √π := by
    rw [pow_succ, sq, Real.mul_self_sqrt Real.pi_pos.le]
  rw [hπ]
  have : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  ring

/-- For `n ≥ 1` the sphere has positive area. -/
theorem sphereMeasure_real_univ_pos (hn : 0 < n) : 0 < (sphereMeasure n).real univ := by
  rw [sphereMeasure_real_univ_eq_two_mul]
  have : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  positivity

variable (n) in
/-- **`a_n`**, the area `σ(S^{n−1})` of the unit sphere of `ℝⁿ`. -/
abbrev sphereArea : ℝ := (sphereMeasure n).real univ

/-- For `n ≥ 1`, `a_n > 0`. -/
theorem sphereArea_pos (hn : 0 < n) : 0 < sphereArea n := sphereMeasure_real_univ_pos hn

/-- `a₃ = 4π`. -/
theorem sphereArea_three : sphereArea 3 = 4 * Real.pi := sphereMeasure_real_univ_three

/-! ## Polar integration -/

section Polar

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Integration against `r^k dr` on `(0, ∞)`, mathlib's `Measure.volumeIoiPow k`, as a set
integral.  The last step of mathlib's `integral_fun_norm_addHaar`, for an arbitrary integrand. -/
theorem integral_volumeIoiPow (k : ℕ) (g : ℝ → F) :
    ∫ r : Ioi (0 : ℝ), g r ∂Measure.volumeIoiPow k = ∫ r in Ioi (0 : ℝ), r ^ k • g r := by
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul,
    integral_subtype_comap measurableSet_Ioi fun a ↦ Real.toNNReal (a ^ k) • g a,
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_]
  · rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg hx.out.le _)]
  · exact (measurable_subtype_coe.pow_const _).real_toNNReal

/-- **Polar coordinates, as a change of variables.**  For `0 < n`, the integral of any `f` over
`ℝⁿ` is the integral of `(ω, r) ↦ f(rω)` over `S^{n−1} × (0, ∞)` for `σ ⊗ r^{n−1} dr`.  No
integrability is needed: both sides are the same Bochner integral, transported by a
measure-preserving homeomorphism off the null set `{0}`. -/
theorem integral_eq_integral_unitSphere_prod (hn : 0 < n) (f : EuclideanPoint n → F) :
    ∫ x, f x = ∫ p, f (p.2.1 • euclideanSpaceEquiv n p.1)
      ∂(sphereMeasure n).prod (Measure.volumeIoiPow (n - 1)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))
  have h := μ.measurePreserving_homeomorphUnitSphereProd.integral_comp
    (Homeomorph.measurableEmbedding _)
    (fun p : unitSphere n × Ioi (0 : ℝ) => f (p.2.1 • euclideanSpaceEquiv n p.1))
  rw [finrank_euclideanSpace_fin] at h
  rw [sphereMeasure, ← h, ← integral_euclideanSpaceEquiv]
  have h0 : ∫ y, f (euclideanSpaceEquiv n y) ∂μ =
      ∫ y in ({0}ᶜ : Set _), f (euclideanSpaceEquiv n y) ∂μ := by
    rw [restrict_compl_singleton]
  rw [h0, ← integral_subtype_comap (measurableSet_singleton _).compl]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe,
    ← map_smul, smul_inv_smul₀ (norm_ne_zero_iff.2 x.2)]

omit [NormedSpace ℝ F] in
/-- Integrability on `ℝⁿ` is integrability on `S^{n−1} × (0, ∞)` for `σ ⊗ r^{n−1} dr`. -/
theorem integrable_iff_integrable_unitSphere_prod (hn : 0 < n) {f : EuclideanPoint n → F} :
    Integrable f ↔ Integrable (fun p : unitSphere n × Ioi (0 : ℝ) =>
      f (p.2.1 • euclideanSpaceEquiv n p.1))
      ((sphereMeasure n).prod (Measure.volumeIoiPow (n - 1))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))
  have h := μ.measurePreserving_homeomorphUnitSphereProd.integrable_comp_emb
    (Homeomorph.measurableEmbedding _)
    (g := fun p : unitSphere n × Ioi (0 : ℝ) => f (p.2.1 • euclideanSpaceEquiv n p.1))
  rw [finrank_euclideanSpace_fin] at h
  rw [sphereMeasure, ← h,
    ← measurePreserving_euclideanSpaceEquiv.integrable_comp_emb
      (euclideanSpaceEquiv n).toHomeomorph.measurableEmbedding]
  have h0 : Integrable (f ∘ euclideanSpaceEquiv n) μ ↔
      IntegrableOn (f ∘ euclideanSpaceEquiv n) ({0}ᶜ : Set _) μ := by
    rw [IntegrableOn, restrict_compl_singleton]
  rw [h0, integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
  refine integrable_congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, homeomorphUnitSphereProd_apply_snd_coe,
    homeomorphUnitSphereProd_apply_fst_coe, ← map_smul,
    smul_inv_smul₀ (norm_ne_zero_iff.2 x.2)]

/-- **The polar integration formula**: for `0 < n` and `f` integrable on `ℝⁿ`,
`∫ f(x) dx = ∫₀^∞ r^{n−1} ∫_{S^{n−1}} f(rω) dσ(ω) dr`. -/
theorem integral_eq_integral_Ioi_integral_unitSphere (hn : 0 < n) {f : EuclideanPoint n → F}
    (hf : Integrable f) :
    ∫ x, f x = ∫ r in Ioi (0 : ℝ), r ^ (n - 1) •
      ∫ ω, f (r • euclideanSpaceEquiv n ω) ∂sphereMeasure n := by
  rw [integral_eq_integral_unitSphere_prod hn,
    integral_prod_symm _ ((integrable_iff_integrable_unitSphere_prod hn).1 hf)]
  exact integral_volumeIoiPow (n - 1) fun r =>
    ∫ ω, f (r • euclideanSpaceEquiv n ω) ∂sphereMeasure n

/-- The polar integration formula in the other order,
`∫ f(x) dx = ∫_{S^{n−1}} ∫₀^∞ r^{n−1} f(rω) dr dσ(ω)`. -/
theorem integral_eq_integral_unitSphere_integral_Ioi (hn : 0 < n) {f : EuclideanPoint n → F}
    (hf : Integrable f) :
    ∫ x, f x = ∫ ω, (∫ r in Ioi (0 : ℝ), r ^ (n - 1) • f (r • euclideanSpaceEquiv n ω))
      ∂sphereMeasure n := by
  rw [integral_eq_integral_unitSphere_prod hn,
    integral_prod _ ((integrable_iff_integrable_unitSphere_prod hn).1 hf)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
    integral_volumeIoiPow (n - 1) fun r => f (r • euclideanSpaceEquiv n ω))

/-! ## Radial and homogeneous integrands -/

/-- **Radial functions.**  For `0 < n`, `∫ g(|x|) dx = σ(S^{n−1}) ∫₀^∞ r^{n−1} g(r) dr`;
mathlib's `integral_fun_norm_addHaar`, transported. -/
theorem integral_radial (hn : 0 < n) (g : ℝ → F) :
    ∫ x : EuclideanPoint n, g (euclideanNorm x) =
      (sphereMeasure n).real univ • ∫ r in Ioi (0 : ℝ), r ^ (n - 1) • g r := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← integral_euclideanSpaceEquiv]
  simp only [euclideanNorm_euclideanSpaceEquiv]
  rw [integral_fun_norm_addHaar, sphereMeasure, Measure.toSphere_real_apply_univ,
    finrank_euclideanSpace_fin, mul_smul, Nat.cast_smul_eq_nsmul]

/-- Integrability of a radial function: `g(|x|)` is integrable on `ℝⁿ` exactly when
`r^{n−1} g(r)` is integrable on `(0, ∞)`; mathlib's `integrable_fun_norm_addHaar`, transported. -/
theorem integrable_radial_iff (hn : 0 < n) {g : ℝ → F} :
    Integrable (fun x : EuclideanPoint n => g (euclideanNorm x)) ↔
      IntegrableOn (fun r : ℝ => r ^ (n - 1) • g r) (Ioi 0) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← measurePreserving_euclideanSpaceEquiv.integrable_comp_emb
    (euclideanSpaceEquiv n).toHomeomorph.measurableEmbedding]
  simp only [Function.comp_def, euclideanNorm_euclideanSpaceEquiv]
  rw [integrable_fun_norm_addHaar, finrank_euclideanSpace_fin]

/-- **Homogeneous functions against a radial weight.**  For `0 < n`, a real weight `g` and `f`
homogeneous of degree `k` along each ray from the origin,

`∫ g(|x|) f(x) dx = (∫₀^∞ r^{n−1+k} g(r) dr) · ∫_{S^{n−1}} f dσ`.

The integral factors on the product `S^{n−1} × (0, ∞)` (mathlib's `integral_prod_smul`), so no
integrability hypothesis is needed: if either factor is not integrable, both sides are `0`.
This is the form in which sphere integrals of homogeneous polynomials arise from integrals over
`ℝⁿ`, and conversely. -/
theorem integral_radial_smul_homogeneous (hn : 0 < n) (g : ℝ → ℝ) (f : EuclideanPoint n → F)
    (k : ℕ) (hf : ∀ ω : unitSphere n, ∀ r : ℝ, 0 < r →
      f (r • euclideanSpaceEquiv n ω) = r ^ k • f (euclideanSpaceEquiv n ω)) :
    ∫ x, g (euclideanNorm x) • f x =
      (∫ r in Ioi (0 : ℝ), r ^ (n - 1 + k) * g r) •
        ∫ ω, f (euclideanSpaceEquiv n ω) ∂sphereMeasure n := by
  rw [integral_eq_integral_unitSphere_prod hn]
  have h : ∀ p : unitSphere n × Ioi (0 : ℝ),
      g (euclideanNorm (p.2.1 • euclideanSpaceEquiv n p.1)) •
          f (p.2.1 • euclideanSpaceEquiv n p.1) =
        (g p.2.1 * p.2.1 ^ k) • f (euclideanSpaceEquiv n p.1) := by
    rintro ⟨ω, r, hr⟩
    have hr' : (0 : ℝ) < r := hr
    rw [← map_smul, euclideanNorm_euclideanSpaceEquiv, norm_smul, mem_unitSphere_iff.1 ω.2,
      mul_one, Real.norm_eq_abs, abs_of_pos hr', map_smul, hf ω r hr', smul_smul]
  simp only [h]
  rw [← integral_prod_swap]
  simp only [Prod.fst_swap, Prod.snd_swap]
  rw [integral_prod_smul (fun r : Ioi (0 : ℝ) => g r.1 * r.1 ^ k)
    (fun ω : unitSphere n => f (euclideanSpaceEquiv n ω)),
    integral_volumeIoiPow (n - 1) fun r => g r * r ^ k]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  simp only [smul_eq_mul]
  ring

/-! ## The Gaussian weight -/

/-- The Gaussian moments on the half-line, `∫₀^∞ r^m e^{−r²/2} dr = 2^{(m+1)/2−1} Γ((m+1)/2)`,
from mathlib's `integral_rpow_mul_exp_neg_mul_rpow`. -/
theorem integral_Ioi_pow_mul_exp_neg_sq_div_two (m : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ m * Real.exp (-r ^ 2 / 2) =
      2 ^ (((m : ℝ) + 1) / 2 - 1) * Real.Gamma (((m : ℝ) + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := m) (b := 1 / 2) (by norm_num)
    (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith) (by norm_num)
  have hc : ∫ r in Ioi (0 : ℝ), r ^ m * Real.exp (-r ^ 2 / 2) =
      ∫ r in Ioi (0 : ℝ), r ^ (m : ℝ) * Real.exp (-(1 / 2) * r ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [Real.rpow_natCast, Real.rpow_two]
    ring_nf
  rw [hc, h, one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_div,
    neg_neg, Real.rpow_sub (by norm_num), Real.rpow_one]
  ring

open Real in
/-- `∫₀^∞ e^{−r²/2} r^N dr = 2^{(N+1)/2 − 1} Γ((N + 1)/2)`. -/
theorem integral_exp_mul_pow (N : ℕ) :
    ∫ r in Ioi (0 : ℝ), Real.exp (-r ^ 2 / 2) * r ^ N =
      2 ^ (((N : ℝ) + 1) / 2 - 1) * Gamma (((N : ℝ) + 1) / 2) := by
  rw [← integral_Ioi_pow_mul_exp_neg_sq_div_two N]
  congr 1; funext r; ring

/-- **Homogeneous functions against the Gaussian.**  For `0 < n` and `f` homogeneous of degree
`k` along rays, `∫ e^{−|x|²/2} f(x) dx = 2^{(n+k)/2−1} Γ((n+k)/2) · ∫_{S^{n−1}} f dσ`.  With
`f = M̄ M` for a homogeneous `M` this is the shape of the Clifford–Hermite norms
([DSS92, III.1.2.3, Theorem 6]), which are not derived here. -/
theorem integral_gaussian_smul_homogeneous (hn : 0 < n) (f : EuclideanPoint n → F)
    (k : ℕ) (hf : ∀ ω : unitSphere n, ∀ r : ℝ, 0 < r →
      f (r • euclideanSpaceEquiv n ω) = r ^ k • f (euclideanSpaceEquiv n ω)) :
    ∫ x, gaussian x • f x =
      (2 ^ (((n : ℝ) + k) / 2 - 1) * Real.Gamma (((n : ℝ) + k) / 2)) •
        ∫ ω, f (euclideanSpaceEquiv n ω) ∂sphereMeasure n := by
  have hg : ∀ x : EuclideanPoint n,
      gaussian x = (fun r : ℝ => Real.exp (-r ^ 2 / 2)) (euclideanNorm x) := by
    intro x
    simp only [gaussian, sq_euclideanNorm]
  simp only [hg]
  rw [integral_radial_smul_homogeneous hn (fun r : ℝ => Real.exp (-r ^ 2 / 2)) f k hf,
    integral_Ioi_pow_mul_exp_neg_sq_div_two]
  have : ((n - 1 + k : ℕ) : ℝ) + 1 = (n : ℝ) + k := by
    rw [Nat.cast_add, Nat.cast_sub hn]
    push_cast
    ring
  rw [this]

/-- **The normalization check.**  The polar route reproduces
`∫_{ℝⁿ} e^{−|x|²/2} dx = (2π)^{n/2}`: the area `2π^{n/2}/Γ(n/2)` times the radial factor
`2^{n/2−1} Γ(n/2)`.  A wrong constant in `σ` or in the radial density would break it. -/
theorem integral_gaussian_eq_sqrt_two_pi_pow (hn : 0 < n) :
    ∫ x : EuclideanPoint n, gaussian x = Real.sqrt (2 * Real.pi) ^ n := by
  have h := integral_gaussian_smul_homogeneous hn (fun _ : EuclideanPoint n => (1 : ℝ)) 0
    (fun _ r _ => by simp)
  simp only [smul_eq_mul, mul_one, integral_const, Nat.cast_zero, add_zero] at h
  rw [h, sphereMeasure_real_univ_eq_two_mul]
  have hΓ : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have h2 : (2 : ℝ) ^ ((n : ℝ) / 2) = Real.sqrt 2 ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    ring_nf
  rw [Real.rpow_sub (by norm_num), Real.rpow_one, h2, Real.sqrt_mul (by norm_num), mul_pow]
  field_simp

end Polar

/-- **`a_{2n} = 2πⁿ/(n − 1)!`**, the area of `S^{2n−1} ⊂ ℝ^{2n}`, `n ≥ 1`. -/
theorem sphereArea_add_self {k : ℕ} (hk : 0 < k) :
    sphereArea (k + k) = 2 * Real.pi ^ k / (k - 1).factorial := by
  rw [sphereArea, sphereMeasure_real_univ_eq_two_mul]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [show ((j + 1 + (j + 1) : ℕ) : ℝ) / 2 = (j : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, show j + 1 + (j + 1) = 2 * (j + 1) by ring, pow_mul,
    Real.sq_sqrt Real.pi_pos.le, Nat.add_sub_cancel]

/-! ## Support, integrability and invariance of `σ` -/

/-- **The surface measure has full support**: `σ` charges every nonempty open subset of
`S^{n−1}`.  Mathlib's `Measure.toSphere` inherits this from Lebesgue measure. -/
instance sphereMeasure.instIsOpenPosMeasure : (sphereMeasure n).IsOpenPosMeasure := by
  unfold sphereMeasure; infer_instance

/-- **Continuous functions on the sphere are integrable**: `S^{n−1}` is compact and `σ` is
finite, so a continuous function is bounded and hence `σ`-integrable. -/
theorem integrable_sphereMeasure_of_continuous {E : Type*} [NormedAddCommGroup E]
    {φ : unitSphere n → E} (hφ : Continuous φ) : Integrable φ (sphereMeasure n) :=
  hφ.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace φ)

/-- The action of a linear isometry `e` of `ℝⁿ` on the unit sphere, `ω ↦ e ω`, as a
homeomorphism. -/
def linearIsometrySphereHomeomorph (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    unitSphere n ≃ₜ unitSphere n where
  toFun ω := ⟨e ω, mem_unitSphere_iff.2
    ((LinearIsometryEquiv.norm_map _ _).trans (mem_unitSphere_iff.1 ω.2))⟩
  invFun ω := ⟨e.symm ω, mem_unitSphere_iff.2
    ((LinearIsometryEquiv.norm_map _ _).trans (mem_unitSphere_iff.1 ω.2))⟩
  left_inv ω := Subtype.ext (e.symm_apply_apply ω.1)
  right_inv ω := Subtype.ext (e.apply_symm_apply ω.1)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The point `e ω`; true by `rfl`. -/
@[simp]
theorem coe_linearIsometrySphereHomeomorph
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (ω : unitSphere n) :
    (linearIsometrySphereHomeomorph e ω : EuclideanSpace ℝ (Fin n)) = e ω :=
  rfl

/-- **The surface measure is invariant under linear isometries**.  From
`σ(E) = n · vol((0, 1) · E)` (`sphereMeasure_apply`): the cone over `e⁻¹ E` is the preimage under
`e` of the cone over `E`, and mathlib's `LinearIsometryEquiv.measurePreserving` says that Lebesgue
measure is invariant under linear isometries. -/
theorem measurePreserving_linearIsometrySphereHomeomorph
    (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    MeasurePreserving (linearIsometrySphereHomeomorph e) (sphereMeasure n) (sphereMeasure n) := by
  set g := linearIsometrySphereHomeomorph e
  have hg : Measurable g := g.continuous.measurable
  refine ⟨hg, ?_⟩
  ext s hs
  rw [Measure.map_apply hg hs, sphereMeasure_apply hs, sphereMeasure_apply (hg hs)]
  congr 1
  have hset : Ioo (0 : ℝ) 1 • ((↑) '' (g ⁻¹' s) : Set (EuclideanSpace ℝ (Fin n))) =
      e ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext x
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨ω, hω, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨g ω, hω, rfl⟩, by rw [map_smul]; rfl⟩
    · rintro ⟨r, hr, _, ⟨ω, hω, rfl⟩, hx⟩
      refine ⟨r, hr, _, ⟨g.symm ω, by
        rw [Homeomorph.apply_symm_apply]; exact hω, rfl⟩, ?_⟩
      apply e.injective
      rw [map_smul, ← hx]
      exact congrArg (r • ·) (congrArg Subtype.val (g.apply_symm_apply ω))
  rw [hset]
  have hmp : MeasurePreserving e.toHomeomorph.toMeasurableEquiv volume volume :=
    e.measurePreserving
  exact hmp.measure_preimage_equiv _

/-- **Invariance of the sphere integral under linear isometries**:
`∫_{S^{n−1}} f(e ω) dσ = ∫_{S^{n−1}} f dσ`; no integrability is needed. -/
theorem integral_comp_linearIsometrySphereHomeomorph {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (f : unitSphere n → E) :
    ∫ ω, f (linearIsometrySphereHomeomorph e ω) ∂sphereMeasure n = ∫ ω, f ω ∂sphereMeasure n :=
  (measurePreserving_linearIsometrySphereHomeomorph e).integral_comp
    (linearIsometrySphereHomeomorph e).measurableEmbedding f

end ClassicalAnalysis

namespace ClassicalAnalysis

variable {n : ℕ}

/-- The closed Euclidean ball `|x − c| ≤ r` of the coordinate model is compact. -/
theorem isCompact_euclideanNorm_sub_le (c : EuclideanPoint n) (r : ℝ) :
    IsCompact {x : EuclideanPoint n | euclideanNorm (x - c) ≤ r} := by
  have h : {x : EuclideanPoint n | euclideanNorm (x - c) ≤ r} =
      euclideanSpaceEquiv n '' closedBall ((euclideanSpaceEquiv n).symm c) r := by
    ext x
    simp only [mem_ofPred_eq, mem_image, mem_closedBall, dist_eq_norm]
    constructor
    · intro hx
      refine ⟨(euclideanSpaceEquiv n).symm x, ?_, by simp⟩
      rw [← map_sub, norm_euclideanSpaceEquiv_symm]; exact hx
    · rintro ⟨y, hy, rfl⟩
      rw [← euclideanNorm_euclideanSpaceEquiv, map_sub, ContinuousLinearEquiv.apply_symm_apply] at hy
      exact hy
  rw [h]
  exact (isCompact_closedBall _ _).image (euclideanSpaceEquiv n).continuous

/-- **Polar coordinates on `S^m` over `θ ∈ [−π, π]` fail** ([DSS92, III.2.2, proof of
Theorem 2.2.3 (ii), p. 316], as printed): with `ω = (cos θ, sin θ ω̲)`, `ω̲ ∈ S^{m−1}`, the formula
`∫_{S^m} f dσ = ∫_{−π}^{π} sin^{m−1} θ ∫_{S^{m−1}} f(cos θ, sin θ ω̲) dσ(ω̲) dθ` fails for every
even `m ≥ 2`, at `f = 1`: `sin^{m−1}` is odd, so the right side is `0`, while `σ(S^m) > 0`.  The
range is `[0, π]`. -/
theorem not_forall_integral_unitSphere_eq_printedPolar {m : ℕ} (hm : Even m) (hm0 : 0 < m) :
    ¬ ∀ f : EuclideanPoint (m + 1) → ℝ, Continuous f →
      ∫ ω, f (euclideanSpaceEquiv (m + 1) ω) ∂sphereMeasure (m + 1) =
        ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ (m - 1) *
          ∫ ω, f (Fin.cons (Real.cos θ) (Real.sin θ • euclideanSpaceEquiv m ω))
            ∂sphereMeasure m := by
  intro H
  have h := H (fun _ => 1) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one, intervalIntegral.integral_mul_const] at h
  have hodd : Odd (m - 1) := by
    obtain ⟨j, rfl⟩ := hm
    exact ⟨j - 1, by omega⟩
  have h0 : ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ (m - 1) = 0 := by
    have hc := intervalIntegral.integral_comp_neg (a := -Real.pi) (b := Real.pi)
      (fun θ => Real.sin θ ^ (m - 1))
    simp only [Real.sin_neg, hodd.neg_pow, neg_neg, intervalIntegral.integral_neg] at hc
    linarith
  rw [h0, zero_mul] at h
  exact (sphereMeasure_real_univ_pos (Nat.succ_pos m)).ne' h

/-! ### Euclidean balls -/

/-- The open Euclidean ball `B(c, r) = {x : |x − c| < r}` of `EuclideanPoint n`, for the
Euclidean norm (not the sup norm of `EuclideanPoint n`). -/
def euclideanBall (c : EuclideanPoint n) (r : ℝ) : Set (EuclideanPoint n) :=
  {x | euclideanNorm (x - c) < r}

/-- Euclidean balls are measurable. -/
theorem measurableSet_euclideanBall (c : EuclideanPoint n) (r : ℝ) :
    MeasurableSet (euclideanBall c r) :=
  measurableSet_lt ((continuous_euclideanNorm.comp (continuous_id.sub continuous_const)).measurable)
    measurable_const

/-- The closed Euclidean ball `|x − c| ≤ R`. -/
def euclideanClosedBall (c : EuclideanPoint n) (R : ℝ) : Set (EuclideanPoint n) :=
  {x | euclideanNorm (x - c) ≤ R}

theorem mem_euclideanBall_iff {c : EuclideanPoint n} {R : ℝ} {y : EuclideanSpace ℝ (Fin n)} :
    euclideanSpaceEquiv n y ∈ euclideanBall c R ↔ y ∈ ball ((euclideanSpaceEquiv n).symm c) R := by
  change euclideanNorm _ < R ↔ _
  rw [mem_ball, dist_eq_norm, ← norm_euclideanSpaceEquiv_symm, map_sub,
    ContinuousLinearEquiv.symm_apply_apply]

theorem mem_euclideanClosedBall_iff {c : EuclideanPoint n} {R : ℝ} {y : EuclideanSpace ℝ (Fin n)} :
    euclideanSpaceEquiv n y ∈ euclideanClosedBall c R ↔
      y ∈ closedBall ((euclideanSpaceEquiv n).symm c) R := by
  change euclideanNorm _ ≤ R ↔ _
  rw [mem_closedBall, dist_eq_norm, ← norm_euclideanSpaceEquiv_symm, map_sub,
    ContinuousLinearEquiv.symm_apply_apply]

theorem euclideanBall_subset_euclideanClosedBall (c : EuclideanPoint n) (R : ℝ) :
    euclideanBall c R ⊆ euclideanClosedBall c R := fun _ hx => show euclideanNorm _ ≤ R from le_of_lt hx

theorem isCompact_euclideanClosedBall (c : EuclideanPoint n) (R : ℝ) :
    IsCompact (euclideanClosedBall c R) := by
  have h : euclideanClosedBall c R =
      euclideanSpaceEquiv n '' closedBall ((euclideanSpaceEquiv n).symm c) R := by
    ext x
    constructor
    · intro hx
      refine ⟨(euclideanSpaceEquiv n).symm x, mem_euclideanClosedBall_iff.1 ?_, by simp⟩
      simpa using hx
    · rintro ⟨y, hy, rfl⟩
      exact mem_euclideanClosedBall_iff.2 hy
  rw [h]
  exact (isCompact_closedBall _ _).image (euclideanSpaceEquiv n).continuous

theorem isOpen_euclideanBall (c : EuclideanPoint n) (R : ℝ) : IsOpen (euclideanBall c R) :=
  isOpen_lt (continuous_euclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

theorem isClosed_euclideanClosedBall (c : EuclideanPoint (n + 1)) (R : ℝ) :
    IsClosed (euclideanClosedBall c R) :=
  isClosed_le (continuous_euclideanNorm.comp (continuous_id.sub continuous_const)) continuous_const

end ClassicalAnalysis
