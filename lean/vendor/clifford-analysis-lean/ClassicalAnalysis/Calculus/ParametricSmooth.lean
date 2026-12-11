/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.PoissonKernel
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Smoothness of parametric integrals

Clifford-free: over a compact parameter space with a finite measure, integrating a kernel that is
`C^∞` on an open subset of `H × P` against a continuous weight gives a `C^∞` function
(`contDiffOn_integral_of_contDiffOn`), and the derivative is taken under the integral
(`fderiv_integral_apply_of_contDiffOn`).  Both are read off mathlib's parametric-integral lemmas
`ContDiffOn.parametric_integral` and `hasFDerivAt_integral_of_contDiffOn`, which integrate over a
compact subset of a normed space: the measure is pushed forward along `a ↦ (c a, j a)` into
`ℝ × P`, where `∫ c(a) K(x, j a) dμ` is the integral of `(t, p) ↦ t K(x, p)` over the compact image
(`integral_eq_setIntegral_map`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace ClassicalAnalysis
variable {α H P : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
  [OpensMeasurableSpace α] [SecondCountableTopology α] {μ : Measure α} [IsFiniteMeasure μ]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

omit [SecondCountableTopology α] [IsFiniteMeasure μ] in
/-- The integral of `G(g a)` for `g` continuous is the integral of `G` over the compact `range g`
against the image measure: the form in which mathlib's parametric-integral lemmas take it. -/
theorem integral_eq_setIntegral_map {Q L : Type*} [TopologicalSpace Q] [T2Space Q]
    [MeasurableSpace Q] [BorelSpace Q] [NormedAddCommGroup L] [NormedSpace ℝ L] {g : α → Q}
    (hg : Continuous g) {G : Q → L} (hG : ContinuousOn G (Set.range g)) :
    ∫ a, G (g a) ∂μ = ∫ q in Set.range g, G q ∂μ.map g := by
  have hk := isCompact_range hg
  have hkm : MeasurableSet (Set.range g) := hk.isClosed.measurableSet
  have hres : (μ.map g).restrict (Set.range g) = μ.map g :=
    Measure.restrict_eq_self_of_ae_mem
      ((ae_map_iff hg.aemeasurable (by rwa [Set.ofPred_mem_eq])).2 (ae_of_all _ Set.mem_range_self))
  rw [hres, integral_map hg.aemeasurable (hres ▸ hG.aestronglyMeasurable_of_isCompact hk hkm)]

-- `[FiniteDimensional ℝ H]` is no longer used, and is kept so that the released statement stands.
set_option linter.unusedSectionVars false in
/-- **Smoothness under the integral**: over a compact parameter space `α` with a finite measure, if
`K` is `C^∞` on an open `W ⊆ H × P` containing `(x, j a)` for `x ∈ U` open and every `a`, then
`x ↦ ∫ c(a) K(x, j a) dμ(a)` is `C^∞` on `U`, `c` and `j` continuous.  Mathlib's
`ContDiffOn.parametric_integral` for `(t, p) ↦ t K(x, p)` over the image of `a ↦ (c a, j a)`. -/
@[nolint unusedArguments]
theorem contDiffOn_integral_of_contDiffOn {K : H × P → ℝ} {W : Set (H × P)} (_hW : IsOpen W)
    (hK : ContDiffOn ℝ ∞ K W) {j : α → P} (hj : Continuous j) {c : α → ℝ} (hc : Continuous c)
    {U : Set H} (hU : IsOpen U) (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W) :
    ContDiffOn ℝ ∞ (fun x => ∫ a, c a * K (x, j a) ∂μ) U := by
  let _ : MeasurableSpace (ℝ × P) := borel _
  have _ : BorelSpace (ℝ × P) := ⟨rfl⟩
  have hg : Continuous fun a => (c a, j a) := hc.prodMk hj
  have hf : ContDiffOn ℝ ∞ (Function.uncurry fun (x : H) (q : ℝ × P) => q.1 * K (x, q.2))
      (U ×ˢ Set.range fun a => (c a, j a)) := by
    refine (contDiffOn_snd.fst.mul (hK.comp (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn
      (Set.mapsTo_preimage _ _))).mono ?_
    rintro ⟨x, _⟩ ⟨hx, a, rfl⟩
    exact hUW x hx a
  refine (hf.parametric_integral hU (isCompact_range hg) subset_rfl (measure_ne_top _ _)).congr
    fun x hx => integral_eq_setIntegral_map (G := fun q : ℝ × P => q.1 * K (x, q.2)) hg ?_
  refine continuous_fst.continuousOn.mul (hK.continuousOn.comp (by fun_prop) ?_)
  rintro _ ⟨a, rfl⟩
  exact hUW x hx a

set_option linter.unusedSectionVars false in
/-- **Differentiation under the integral**: in the setting of `contDiffOn_integral_of_contDiffOn`,
`D(∫ c(a) K(·, j a) dμ)(x) y = ∫ c(a) DK(x, j a)(y, 0) dμ`.  Mathlib's
`hasFDerivAt_integral_of_contDiffOn` over the same image. -/
@[nolint unusedArguments]
theorem fderiv_integral_apply_of_contDiffOn {K : H × P → ℝ} {W : Set (H × P)} (hW : IsOpen W)
    (hK : ContDiffOn ℝ ∞ K W) {j : α → P} (hj : Continuous j) {c : α → ℝ} (hc : Continuous c)
    {U : Set H} (hU : IsOpen U) (hUW : ∀ x ∈ U, ∀ a, (x, j a) ∈ W) {x : H} (hx : x ∈ U) (y : H) :
    fderiv ℝ (fun x => ∫ a, c a * K (x, j a) ∂μ) x y = ∫ a, c a * fderiv ℝ K (x, j a) (y, 0) ∂μ := by
  let _ : MeasurableSpace (ℝ × P) := borel _
  have _ : BorelSpace (ℝ × P) := ⟨rfl⟩
  set g : α → ℝ × P := fun a => (c a, j a)
  have hg : Continuous g := hc.prodMk hj
  set k := Set.range g
  set f : H → ℝ × P → ℝ := fun x q => q.1 * K (x, q.2)
  have hkW : ∀ x ∈ U, ∀ q ∈ k, (x, q.2) ∈ W := by
    rintro x hx _ ⟨a, rfl⟩
    exact hUW x hx a
  have hf : ContDiffOn ℝ ∞ (Function.uncurry f) (U ×ˢ k) :=
    (contDiffOn_snd.fst.mul (hK.comp (contDiff_fst.prodMk contDiff_snd.snd).contDiffOn
      (Set.mapsTo_preimage _ _))).mono fun z hz => hkW z.1 hz.1 z.2 hz.2
  have hcont : ∀ x ∈ U, ∀ {G : H × P → ℝ}, ContinuousOn G W →
      ContinuousOn (fun q : ℝ × P => q.1 * G (x, q.2)) k :=
    fun x hx _ hG => continuous_fst.continuousOn.mul
      (hG.comp (continuous_const.prodMk continuous_snd).continuousOn fun q hq => hkW x hx q hq)
  -- the integral is that of mathlib's lemma near `x`, and its derivative is computed there
  have hD := hasFDerivAt_integral_of_contDiffOn (μ := μ.map g) (hU.mem_nhds hx)
    (isCompact_range hg) (measure_ne_top _ _) subset_rfl (hf.of_le (by exact_mod_cast le_top))
  have heq : (fun x => ∫ a, c a * K (x, j a) ∂μ) =ᶠ[𝓝 x] fun x => ∫ q in k, f x q ∂μ.map g := by
    filter_upwards [hU.mem_nhds hx] with x' hx'
    exact integral_eq_setIntegral_map hg (hcont x' hx' hK.continuousOn)
  have hderiv : ∀ q ∈ k, fderiv ℝ (fun x => f x q) x y = q.1 * fderiv ℝ K (x, q.2) (y, 0) :=
    fun q hq => by
      have hd : HasFDerivAt K (fderiv ℝ K (x, q.2)) (x, q.2) :=
        ((hK.contDiffAt (hW.mem_nhds (hkW x hx q hq))).differentiableAt (by simp)).hasFDerivAt
      have h := (hd.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x q.2)).const_mul q.1
      rw [show (fun x => f x q) = fun y => q.1 * (K ∘ fun e => (e, q.2)) y from rfl, h.fderiv]
      simp
  have hint : IntegrableOn (fun q => fderiv ℝ (fun x => f x q) x) k (μ.map g) :=
    (((hf.of_le (by exact_mod_cast le_top)).fderiv_left hU (n := 0)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      fun q hq => ⟨hx, hq⟩).integrableOn_compact (isCompact_range hg)
  rw [heq.fderiv_eq, hD.fderiv, ContinuousLinearMap.integral_apply hint,
    setIntegral_congr_fun (isCompact_range hg).isClosed.measurableSet hderiv]
  exact (integral_eq_setIntegral_map hg (hcont x hx ((hK.continuousOn_fderiv_of_isOpen hW
    (by simp)).clm_apply (continuousOn_const (c := ((y, (0 : P)) : H × P)))))).symm

end ClassicalAnalysis
