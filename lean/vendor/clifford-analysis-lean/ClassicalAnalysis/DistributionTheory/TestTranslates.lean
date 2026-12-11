/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.PointSupport
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# A distribution applied to the translates of a test function

For a distribution `S` on a finite-dimensional real space `E` and a test function `φ`, the function
`y ↦ ⟨S, φ(· + y)⟩` is smooth, differentiated under the distribution sign
[Sch66, VI §3, Théorème XI, p. 166]; it is the inner function of the convolution of distributions
(`ClassicalAnalysis/DistributionTheory/CompactConvolution.lean`).

* `iteratedFDeriv_lineDeriv_comm` — **derivatives commute with a directional derivative**:
  `Dʲ(x ↦ Df(x) h) = (z ↦ D(Dʲf)(z) h)` for `f` smooth (symmetry of the second derivative), with
  `‖Dʲ(∂_h f)(z)‖ ≤ ‖h‖ ‖D^{j+1}f(z)‖` (`norm_iteratedFDeriv_fderiv_apply_le`) and the Taylor bound
  `‖Dʲf(z + h) − Dʲf(z) − D(Dʲf)(z) h‖ ≤ M ‖h‖²` (`norm_iteratedFDeriv_taylor_le`);
* `exists_bound_of_continuous` — **the order on a compact set**: a continuous linear map on
  `𝓓(Ω)` is bounded on the test functions supported in a compact `K` by the sup norms of their
  derivatives of order `≤ N`; `continuous_of_bound`, `testFunction_continuous_of_bound` — the
  converse criteria, for maps to a normed space and to test functions;
* `exists_testCutoff` — a test function `1` near a compact set, supported in a given open set;
  `apply_eq_of_eqOn_nhds` — a distribution sees a test function only near its support;
* `testTranslate` — `φ(· + y)`; `translateApply S φ y = ⟨S, φ(· + y)⟩`, smooth
  (`contDiff_translateApply`) with `D(translateApply S φ)(y) v = translateApply S (∂ᵥφ) y`
  (`fderiv_translateApply_apply`), bounded with its derivatives through the order of `S`
  (`norm_iteratedFDeriv_translateApply_le`), and supported in `supp φ − supp S`
  (`support_translateApply_subset`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric TopologicalSpace
open scoped Distributions ContDiff Pointwise

namespace ClassicalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Derivatives commute with a directional derivative -/

/-- **`Dʲ(∂_h f) = ∂_h(Dʲf)`** for a smooth `f`: by induction on `j`, the symmetry of the second
derivative of `Dʲf` exchanging the new direction with `h`. -/
theorem iteratedFDeriv_lineDeriv_comm {f : E → F} (hf : ContDiff ℝ ∞ f) (h : E) (j : ℕ) :
    iteratedFDeriv ℝ j (fun x => fderiv ℝ f x h) =
      fun z => fderiv ℝ (iteratedFDeriv ℝ j f) z h := by
  induction j with
  | zero =>
    funext z
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp,
      LinearIsometryEquiv.comp_fderiv]
    rfl
  | succ j ih =>
    funext z
    ext m
    set G := iteratedFDeriv ℝ j f
    have hG : ContDiff ℝ ∞ G := hf.iteratedFDeriv_right (by simp)
    have hG2 : Differentiable ℝ (fderiv ℝ G) :=
      (hG.fderiv_right (m := ∞) le_rfl).differentiable (by simp)
    have hc2 : DifferentiableAt ℝ (fun w => fderiv ℝ G w (m 0)) z :=
      (hG2 z).clm_apply (differentiableAt_const _)
    have hc3 : DifferentiableAt ℝ (iteratedFDeriv ℝ (j + 1) f) z :=
      ((hf.iteratedFDeriv_right (m := ∞) (i := j + 1) (by simp)).differentiable (by simp)) z
    have hsym := (hG.contDiffAt (x := z)).isSymmSndFDerivAt
      (by simp)
    rw [iteratedFDeriv_succ_apply_left, ih,
      ← fderiv_continuousMultilinear_apply_const_apply hc3]
    have he : (fun y => iteratedFDeriv ℝ (j + 1) f y m) =
        fun y => fderiv ℝ G y (m 0) (Fin.tail m) :=
      funext fun y => iteratedFDeriv_succ_apply_left m
    rw [he, fderiv_continuousMultilinear_apply_const_apply hc2,
      fderiv_clm_apply (hG2 z) (differentiableAt_const _),
      fderiv_clm_apply (hG2 z) (differentiableAt_const _)]
    rw [fderiv_const_apply, fderiv_const_apply]
    simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
    rw [hsym (m 0) h]

/-- `‖Dʲ(∂_h f)(z)‖ ≤ ‖h‖ ‖D^{j+1}f(z)‖`. -/
theorem norm_iteratedFDeriv_fderiv_apply_le {f : E → F} (hf : ContDiff ℝ ∞ f) (h : E) (j : ℕ)
    (z : E) :
    ‖iteratedFDeriv ℝ j (fun x => fderiv ℝ f x h) z‖ ≤ ‖h‖ * ‖iteratedFDeriv ℝ (j + 1) f z‖ := by
  rw [iteratedFDeriv_lineDeriv_comm hf h j, ← norm_fderiv_iteratedFDeriv, mul_comm]
  exact (fderiv ℝ (iteratedFDeriv ℝ j f) z).le_opNorm h

/-- **Taylor's bound for `Dʲf`**: `‖Dʲf(z + h) − Dʲf(z) − D(Dʲf)(z) h‖ ≤ M ‖h‖²` when
`‖D^{j+2}f‖ ≤ M`. -/
theorem norm_iteratedFDeriv_taylor_le {f : E → F} (hf : ContDiff ℝ ∞ f) (j : ℕ) {M : ℝ}
    (hM : ∀ w, ‖iteratedFDeriv ℝ (j + 2) f w‖ ≤ M) (z h : E) :
    ‖iteratedFDeriv ℝ j f (z + h) - iteratedFDeriv ℝ j f z -
        fderiv ℝ (iteratedFDeriv ℝ j f) z h‖ ≤ M * ‖h‖ ^ 2 := by
  set ψ := iteratedFDeriv ℝ j f
  have hψ : ContDiff ℝ ∞ ψ := hf.iteratedFDeriv_right (by simp)
  have hψ1 : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hD1 : ContDiff ℝ ∞ (iteratedFDeriv ℝ (j + 1) f) := hf.iteratedFDeriv_right (by simp)
  -- `‖Dψ(w) − Dψ(z)‖ ≤ M ‖w − z‖`
  have hlip : ∀ w, ‖fderiv ℝ ψ w - fderiv ℝ ψ z‖ ≤ M * ‖w - z‖ := by
    intro w
    have hrep : ∀ x, fderiv ℝ ψ x = continuousMultilinearCurryLeftEquiv ℝ
        (fun _ : Fin (j + 1) => E) F (iteratedFDeriv ℝ (j + 1) f x) := by
      intro x
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
        LinearIsometryEquiv.apply_symm_apply]
    rw [hrep, hrep, ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map]
    refine Convex.norm_image_sub_le_of_norm_fderiv_le (s := univ)
      (fun x _ => (hD1.differentiable (by simp)) x) (fun x _ => ?_) convex_univ trivial trivial
    rw [norm_fderiv_iteratedFDeriv]
    exact hM x
  set Γ : E → (E[×j]→L[ℝ] F) := fun w => ψ w - fderiv ℝ ψ z w
  have hΓ : ∀ w, HasFDerivAt Γ (fderiv ℝ ψ w - fderiv ℝ ψ z) w := fun w =>
    (hψ1 w).hasFDerivAt.sub (fderiv ℝ ψ z).hasFDerivAt
  have hmv := (convex_segment z (z + h)).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := Γ) (C := M * ‖h‖) (fun w _ => (hΓ w).hasFDerivWithinAt) (fun w hw => ?_)
    (left_mem_segment ℝ z (z + h)) (right_mem_segment ℝ z (z + h))
  · have heq : Γ (z + h) - Γ z = ψ (z + h) - ψ z - fderiv ℝ ψ z h := by
      simp only [Γ, map_add]; abel
    rw [← heq]
    calc ‖Γ (z + h) - Γ z‖ ≤ M * ‖h‖ * ‖z + h - z‖ := hmv
      _ = M * ‖h‖ ^ 2 := by rw [add_sub_cancel_left]; ring
  · refine (hlip w).trans ?_
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    refine mul_le_mul_of_nonneg_left ?_ hM0
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := (segment_eq_image_lineMap ℝ z (z + h)) ▸ hw
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, add_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ht0]
    exact mul_le_of_le_one_left (norm_nonneg _) ht1

/-! ## The order of a continuous functional on a compact set, and the converse criteria -/

section Order

variable {Ω : Opens E}

/-- **A continuous linear map on `𝓓(Ω)` has finite order on each compact set**: for `K ⊆ Ω`
compact there are `N`, `C` with `‖Sφ‖ ≤ C M` whenever `supp φ ⊆ K` and `‖Dʲφ‖ ≤ M`, `j ≤ N`. -/
theorem exists_bound_of_continuous (S : 𝓓(Ω, ℝ) →ₗ[ℝ] F) (hS : Continuous S) {K : Set E}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ K → ∀ M : ℝ, 0 ≤ M →
      (∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j φ x‖ ≤ M) → ‖S φ‖ ≤ C * M := by
  let K' : Compacts E := ⟨K, hK⟩
  have hK' : (K' : Set E) ⊆ Ω := hKΩ
  let T' : 𝓓_{K'}(E, ℝ) →ₗ[ℝ] F := S ∘ₗ (TestFunction.ofSupportedInCLM ℝ hK').toLinearMap
  let q : Seminorm ℝ 𝓓_{K'}(E, ℝ) := (normSeminorm ℝ F).comp T'
  have hq : Continuous q :=
    continuous_norm.comp (hS.comp (TestFunction.continuous_ofSupportedIn hK'))
  obtain ⟨s, C, -, hqC⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K') q hq
  refine ⟨s.sup id, C, C.2, fun φ hφ M hM hφM => ?_⟩
  have hsupp : Function.support φ ⊆ K' := subset_tsupport φ |>.trans hφ
  let ψ : 𝓓_{K'}(E, ℝ) := ContDiffMapSupportedIn.of_support_subset φ.contDiff hsupp
  have hφψ : φ = TestFunction.ofSupportedIn hK' ψ := by ext x; rfl
  have h1 : ‖S φ‖ = q ψ := by rw [hφψ]; rfl
  rw [h1]
  refine (hqC ψ).trans ?_
  rw [smul_apply, NNReal.smul_def, smul_eq_mul]
  refine mul_le_mul_of_nonneg_left ?_ C.2
  refine Seminorm.finset_sup_apply_le hM fun j hj => ?_
  rw [ContDiffMapSupportedIn.seminorm_top_le_iff ℝ hM]
  intro x _
  exact hφM j (Finset.le_sup (f := id) hj) x

/-- **The converse criterion for functionals**: a linear map from `𝓓(Ω)` to a normed space is
continuous if it has finite order on each compact `K ⊆ Ω`. -/
theorem continuous_of_bound (S : 𝓓(Ω, ℝ) →ₗ[ℝ] F)
    (h : ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ N : ℕ, ∃ C : ℝ, ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ K →
      ∀ M : ℝ, 0 ≤ M → (∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j φ x‖ ≤ M) → ‖S φ‖ ≤ C * M) :
    Continuous S := by
  rw [TestFunction.continuous_iff_continuous_comp]
  intro K hK
  obtain ⟨N, C, hC⟩ := h K K.isCompact hK
  let L : 𝓓_{K}(E, ℝ) →ₗ[ℝ] F := S ∘ₗ (TestFunction.ofSupportedInCLM ℝ hK).toLinearMap
  have hL : Continuous L := by
    refine WithSeminorms.continuous_normedSpace_rng F
      (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K) L ⟨Finset.range (N + 1), ⟨|C|, abs_nonneg _⟩,
        fun ψ => ?_⟩
    simp only [Seminorm.comp_apply, coe_normSeminorm]
    set M := (Finset.range (N + 1)).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K) ψ
    have hM : 0 ≤ M := apply_nonneg _ _
    have hb : ∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j (TestFunction.ofSupportedIn hK ψ) x‖ ≤ M :=
      fun j hj x => (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
        (Seminorm.le_finset_sup_apply (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
    refine (hC _ ψ.tsupport_subset M hM hb).trans ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self C) hM
  exact hL

/-- **The converse criterion for maps to test functions**: a linear map `𝓓(Ω) → 𝓓(Ω')` is
continuous if it maps the test functions supported in each compact `K ⊆ Ω` to test functions
supported in one compact `K' ⊆ Ω'`, each derivative of the image bounded by finitely many of the
argument. -/
theorem testFunction_continuous_of_bound {Ω' : Opens E} (L : 𝓓(Ω, ℝ) →ₗ[ℝ] 𝓓(Ω', ℝ))
    (h : ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ K' : Set E, IsCompact K' ∧ K' ⊆ Ω' ∧
      (∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ K → tsupport (L φ) ⊆ K') ∧
      ∀ i : ℕ, ∃ N : ℕ, ∃ C : ℝ, ∀ φ : 𝓓(Ω, ℝ), tsupport φ ⊆ K → ∀ M : ℝ, 0 ≤ M →
        (∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j φ x‖ ≤ M) →
          ∀ x, ‖iteratedFDeriv ℝ i (L φ) x‖ ≤ C * M) :
    Continuous L := by
  rw [TestFunction.continuous_iff_continuous_comp]
  intro K hK
  obtain ⟨K', hK'c, hK'Ω, hsupp, hbd⟩ := h K K.isCompact hK
  let K'' : Compacts E := ⟨K', hK'c⟩
  have hK'' : (K'' : Set E) ⊆ Ω' := hK'Ω
  have hsub : ∀ ψ : 𝓓_{K}(E, ℝ),
      Function.support (L (TestFunction.ofSupportedIn hK ψ)) ⊆ K'' := fun ψ =>
    (subset_tsupport _).trans (hsupp _ fun x hx => ψ.tsupport_subset hx)
  let L' : 𝓓_{K}(E, ℝ) →ₗ[ℝ] 𝓓_{K''}(E, ℝ) :=
    { toFun := fun ψ => ContDiffMapSupportedIn.of_support_subset
        (L (TestFunction.ofSupportedIn hK ψ)).contDiff (hsub ψ)
      map_add' := fun ψ₁ ψ₂ => by
        ext x
        change L (TestFunction.ofSupportedIn hK (ψ₁ + ψ₂)) x =
          L (TestFunction.ofSupportedIn hK ψ₁) x + L (TestFunction.ofSupportedIn hK ψ₂) x
        rw [show TestFunction.ofSupportedIn hK (ψ₁ + ψ₂) = TestFunction.ofSupportedIn hK ψ₁ +
          TestFunction.ofSupportedIn hK ψ₂ by ext; rfl, map_add]
        rfl
      map_smul' := fun c ψ => by
        ext x
        change L (TestFunction.ofSupportedIn hK (c • ψ)) x =
          c • L (TestFunction.ofSupportedIn hK ψ) x
        rw [show TestFunction.ofSupportedIn hK (c • ψ) = c • TestFunction.ofSupportedIn hK ψ by
          ext; rfl, map_smul]
        rfl }
  have hL' : Continuous L' := by
    refine WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K)
      (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ ⊤ K'') L' fun i => ?_
    obtain ⟨N, C, hC⟩ := hbd i
    refine ⟨Finset.range (N + 1), ⟨|C|, abs_nonneg _⟩, fun ψ => ?_⟩
    set M := (Finset.range (N + 1)).sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K) ψ
    have hM : 0 ≤ M := apply_nonneg _ _
    change ContDiffMapSupportedIn.seminorm ℝ E ℝ ⊤ K'' i (L' ψ) ≤ |C| * M
    have hb : ∀ j ≤ N, ∀ x, ‖iteratedFDeriv ℝ j (TestFunction.ofSupportedIn hK ψ) x‖ ≤ M :=
      fun j hj x => (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ).trans
        (Seminorm.le_finset_sup_apply (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
    rw [ContDiffMapSupportedIn.seminorm_top_le_iff ℝ (mul_nonneg (abs_nonneg _) hM)]
    intro x _
    refine (hC _ (fun y hy => ψ.tsupport_subset hy) M hM hb x).trans ?_
    exact mul_le_mul_of_nonneg_right (le_abs_self C) hM
  have heq : (L ∘ TestFunction.ofSupportedIn hK) =
      TestFunction.ofSupportedIn hK'' ∘ L' := by
    funext ψ
    ext x
    rfl
  rw [heq]
  exact (TestFunction.continuous_ofSupportedIn hK'').comp hL'

end Order

/-! ## Cut-offs and localization -/

section Cutoff

variable [FiniteDimensional ℝ E] {Ω : Opens E}

/-- **A cut-off**: for `K` compact in an open `U`, a test function supported in `U`, equal to `1`
on an open neighbourhood of `K`, with values in `[0, 1]`. -/
theorem exists_testCutoff {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hUΩ : U ⊆ Ω) :
    ∃ χ : 𝓓(Ω, ℝ), tsupport χ ⊆ U ∧ (∃ V, IsOpen V ∧ K ⊆ V ∧ ∀ x ∈ V, χ x = 1) ∧
      ∀ x, χ x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨f, hf, hfr, hfs, hf1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (isOpen_thickening (δ := δ) (E := K)) (isClosed_cthickening (δ := δ / 2) (E := K))
    (cthickening_subset_thickening' hδ (half_lt_self hδ) K)
  have hts : tsupport f ⊆ cthickening δ K := by
    rw [tsupport, hfs]; exact closure_thickening_subset_cthickening δ K
  refine ⟨⟨f, hf, ?_, hts.trans (hδU.trans hUΩ)⟩, hts.trans hδU, ⟨thickening (δ / 2) K,
    isOpen_thickening, self_subset_thickening (half_pos hδ) K, fun x hx =>
      (hf1 x).1 (thickening_subset_cthickening _ _ hx)⟩, fun x => hfr ⟨x, rfl⟩⟩
  exact (hK.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport f) hts

/-- **A distribution sees a test function only near its support**: if `φ₁ = φ₂` on an open set
containing the support of `T`, then `Tφ₁ = Tφ₂`. -/
theorem apply_eq_of_eqOn_nhds {V : Type*} [AddCommGroup V] [Module ℝ V]
    (T : 𝓓(Ω, ℝ) →ₗ[ℝ] V) {φ₁ φ₂ : 𝓓(Ω, ℝ)} {W : Set E} (hW : IsOpen W)
    (hTW : Distribution.dsupport T ⊆ W) (h : ∀ x ∈ W, φ₁ x = φ₂ x) : T φ₁ = T φ₂ := by
  rw [← sub_eq_zero, ← map_sub]
  refine isVanishingOn_compl_dsupport T _ fun x hx hxs => ?_
  have hxW : x ∉ W := by
    intro hxW
    have : x ∉ tsupport (φ₁ - φ₂) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      filter_upwards [hW.mem_nhds hxW] with y hy
      simp [h y hy]
    exact this hx
  exact hxW (hTW hxs)

end Cutoff

/-! ## Translates -/

section Translate

omit [NormedSpace ℝ E] in
/-- `K − Y` is compact for `K`, `Y` compact. -/
theorem isCompact_sub {K Y : Set E} (hK : IsCompact K) (hY : IsCompact Y) : IsCompact (K - Y) := by
  rw [← Set.image2_sub, ← Set.image_prod]
  exact (hK.prod hY).image continuous_sub

/-- The derivative of a test function along `v`, `∂ᵥφ(x) = Dφ(x) v`. -/
theorem lineDerivCLM_apply_eq {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) (v x : E) :
    (TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) x = fderiv ℝ φ x v := by
  rw [TestFunction.lineDerivCLM_apply_of_le le_top,
    ((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv]

theorem coe_lineDerivCLM {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) (v : E) :
    ((TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) : E → ℝ) = fun x => fderiv ℝ φ x v :=
  funext fun x => lineDerivCLM_apply_eq φ v x

theorem tsupport_lineDerivCLM_subset {Ω : Opens E} (φ : 𝓓(Ω, ℝ)) (v : E) :
    tsupport (TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) ⊆ tsupport φ := by
  rw [coe_lineDerivCLM]
  exact tsupport_fderiv_apply_subset ℝ v

/-- **The translate** `φ(· + y)` of a test function on `E`. -/
def testTranslate (y : E) (φ : 𝓓((⊤ : Opens E), ℝ)) : 𝓓((⊤ : Opens E), ℝ) :=
  ⟨fun x => φ (x + y), φ.contDiff.comp (contDiff_id.add contDiff_const),
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight y), by simp⟩

@[simp]
theorem testTranslate_apply (y : E) (φ : 𝓓((⊤ : Opens E), ℝ)) (x : E) :
    testTranslate y φ x = φ (x + y) := rfl

theorem testTranslate_add (y : E) (φ ψ : 𝓓((⊤ : Opens E), ℝ)) :
    testTranslate y (φ + ψ) = testTranslate y φ + testTranslate y ψ := by
  ext x; simp

theorem testTranslate_smul (y : E) (c : ℝ) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    testTranslate y (c • φ) = c • testTranslate y φ := by
  ext x; simp

theorem testTranslate_testTranslate (y z : E) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    testTranslate z (testTranslate y φ) = testTranslate (z + y) φ := by
  ext x; simp [add_assoc]

theorem testTranslate_zero (φ : 𝓓((⊤ : Opens E), ℝ)) : testTranslate 0 φ = φ := by
  ext x; simp

theorem tsupport_testTranslate (y : E) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    tsupport (testTranslate y φ) = (fun x => x + y) ⁻¹' tsupport φ :=
  tsupport_comp_eq_preimage φ (Homeomorph.addRight y)

theorem iteratedFDeriv_testTranslate (y : E) (φ : 𝓓((⊤ : Opens E), ℝ)) (j : ℕ) (x : E) :
    iteratedFDeriv ℝ j (testTranslate y φ) x = iteratedFDeriv ℝ j φ (x + y) :=
  iteratedFDeriv_comp_add_right j y x

theorem testTranslate_lineDeriv (y v : E) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    testTranslate y (TestFunction.lineDerivCLM ℝ v φ) =
      TestFunction.lineDerivCLM ℝ v (testTranslate y φ) := by
  ext x
  rw [testTranslate_apply, lineDerivCLM_apply_eq, lineDerivCLM_apply_eq]
  change fderiv ℝ φ (x + y) v = fderiv ℝ (fun x => φ (x + y)) x v
  rw [fderiv_comp_add_right]

/-- `y ↦ ⟨S, φ(· + y)⟩`. -/
def translateApply (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] F) (φ : 𝓓((⊤ : Opens E), ℝ)) (y : E) : F :=
  S (testTranslate y φ)

theorem translateApply_add (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] F) (φ ψ : 𝓓((⊤ : Opens E), ℝ)) :
    translateApply S (φ + ψ) = translateApply S φ + translateApply S ψ := by
  funext y; simp [translateApply, testTranslate_add]

theorem translateApply_smul (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] F) (c : ℝ)
    (φ : 𝓓((⊤ : Opens E), ℝ)) : translateApply S (c • φ) = c • translateApply S φ := by
  funext y; simp [translateApply, testTranslate_smul]

/-- **The support of `y ↦ ⟨S, φ(· + y)⟩`** lies in `supp φ − supp S`. -/
theorem support_translateApply_subset [FiniteDimensional ℝ E] (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] F)
    (φ : 𝓓((⊤ : Opens E), ℝ)) :
    Function.support (translateApply S φ) ⊆ tsupport φ - Distribution.dsupport S := by
  intro y hy
  by_contra hns
  apply hy
  refine isVanishingOn_compl_dsupport S _ fun x hx hxS => hns ?_
  rw [tsupport_testTranslate] at hx
  exact ⟨x + y, hx, x, hxS, add_sub_cancel_left x y⟩

/-- The translate of a test function supported in `K`, for `y ∈ Y`, is supported in `K − Y`. -/
theorem tsupport_testTranslate_subset {K Y : Set E} {φ : 𝓓((⊤ : Opens E), ℝ)}
    (hφ : tsupport φ ⊆ K) {y : E} (hy : y ∈ Y) : tsupport (testTranslate y φ) ⊆ K - Y := by
  rw [tsupport_testTranslate]
  intro x hx
  exact ⟨x + y, hφ hx, y, hy, add_sub_cancel_right x y⟩

/-- The candidate derivative `v ↦ ⟨S, (∂ᵥφ)(· + y)⟩` of `translateApply S φ` at `y`. -/
def translateApplyDeriv [FiniteDimensional ℝ E] (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] F)
    (φ : 𝓓((⊤ : Opens E), ℝ)) (y : E) : E →L[ℝ] F :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun v => translateApply S (TestFunction.lineDerivCLM ℝ v φ) y
       map_add' := fun v w => by
         simp [translateApply, TestFunction.lineDerivCLM_add, testTranslate_add]
       map_smul' := fun c v => by
         simp [translateApply, TestFunction.lineDerivCLM_smul, testTranslate_smul] } :
      E →ₗ[ℝ] F)

theorem translateApplyDeriv_apply [FiniteDimensional ℝ E] (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] F)
    (φ : 𝓓((⊤ : Opens E), ℝ)) (y v : E) :
    translateApplyDeriv S φ y v = translateApply S (TestFunction.lineDerivCLM ℝ v φ) y := rfl

variable (S : 𝓓((⊤ : Opens E), ℝ) →ₗ[ℝ] F) (hS : Continuous S)
include hS

/-- **Differentiation under the distribution sign**: `y ↦ ⟨S, φ(· + y)⟩` has the derivative
`v ↦ ⟨S, (∂ᵥφ)(· + y)⟩`, the remainder `φ(· + y + h) − φ(· + y) − ∂ₕφ(· + y)` being `O(‖h‖²)` in
each derivative (`norm_iteratedFDeriv_taylor_le`) and `S` of finite order near `supp φ − y`. -/
theorem hasFDerivAt_translateApply [FiniteDimensional ℝ E] (φ : 𝓓((⊤ : Opens E), ℝ)) (y : E) :
    HasFDerivAt (translateApply S φ) (translateApplyDeriv S φ y) y := by
  set K := tsupport φ - closedBall y 1
  have hK : IsCompact K := isCompact_sub φ.hasCompactSupport.isCompact (isCompact_closedBall y 1)
  obtain ⟨N, C, hC0, hC⟩ := exists_bound_of_continuous S hS hK (subset_univ _)
  -- uniform bound on the derivatives of order `≤ N + 2`
  have hM : ∀ i : ℕ, ∃ M, 0 ≤ M ∧ ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ M := fun i => by
    obtain ⟨M, hM⟩ := (φ.contDiff.continuous_iteratedFDeriv (m := i)
      (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (φ.hasCompactSupport.iteratedFDeriv i)
    exact ⟨max M 0, le_max_right _ _, fun x => (hM x).trans (le_max_left _ _)⟩
  choose M hM0 hM using hM
  set B := ∑ i ∈ Finset.range (N + 1), M (i + 2)
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i _ => hM0 _
  have hBi : ∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ (i + 2) φ x‖ ≤ B := fun i hi x =>
    (hM _ x).trans (Finset.single_le_sum (f := fun i => M (i + 2)) (fun _ _ => hM0 _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hi)))
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : E => ‖h‖ ^ 2) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound (C * B) ?_
    filter_upwards [closedBall_mem_nhds (0 : E) one_pos] with h hh
    rw [mem_closedBall_zero_iff] at hh
    -- the remainder as a test function
    let ρ : 𝓓((⊤ : Opens E), ℝ) := testTranslate (y + h) φ - testTranslate y φ -
      testTranslate y (TestFunction.lineDerivCLM ℝ h φ)
    have hρ : translateApply S φ (y + h) - translateApply S φ y -
        translateApply S (TestFunction.lineDerivCLM ℝ h φ) y = S ρ := by
      simp [ρ, translateApply, map_sub]
    rw [translateApplyDeriv_apply, hρ, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), mul_assoc]
    have hsupp : tsupport ρ ⊆ K := by
      have h1 := tsupport_testTranslate_subset (subset_refl (tsupport φ))
        (mem_closedBall.2 (by simpa [dist_eq_norm] using hh) : y + h ∈ closedBall y 1)
      have h2 := tsupport_testTranslate_subset (subset_refl (tsupport φ))
        (mem_closedBall_self zero_le_one : y ∈ closedBall y 1)
      have h3 := tsupport_testTranslate_subset (Y := closedBall y 1)
        (φ := TestFunction.lineDerivCLM ℝ h φ)
        (tsupport_lineDerivCLM_subset φ h) (mem_closedBall_self zero_le_one)
      refine (tsupport_sub _ _).trans (union_subset ((tsupport_sub _ _).trans
        (union_subset h1 h2)) h3)
    refine hC ρ hsupp (B * ‖h‖ ^ 2) (by positivity) fun j hj x => ?_
    have hφs : ContDiff ℝ ∞ φ := φ.contDiff
    have e1 : iteratedFDeriv ℝ j ρ x = iteratedFDeriv ℝ j φ (x + (y + h)) -
        iteratedFDeriv ℝ j φ (x + y) -
        fderiv ℝ (iteratedFDeriv ℝ j φ) (x + y) h := by
      have hd1 : ContDiff ℝ j (testTranslate (y + h) φ) := (testTranslate (y + h) φ).contDiff.of_le
        (by exact_mod_cast le_top)
      have hd2 : ContDiff ℝ j (testTranslate y φ) := (testTranslate y φ).contDiff.of_le
        (by exact_mod_cast le_top)
      have hd3 : ContDiff ℝ j (testTranslate y (TestFunction.lineDerivCLM ℝ h φ)) :=
        (testTranslate y _).contDiff.of_le (by exact_mod_cast le_top)
      change iteratedFDeriv ℝ j (⇑(testTranslate (y + h) φ) - ⇑(testTranslate y φ) -
        ⇑(testTranslate y (TestFunction.lineDerivCLM ℝ h φ))) x = _
      have hd12 : ContDiff ℝ j (⇑(testTranslate (y + h) φ) - ⇑(testTranslate y φ)) := hd1.sub hd2
      rw [iteratedFDeriv_sub_apply hd12.contDiffAt hd3.contDiffAt,
        iteratedFDeriv_sub_apply hd1.contDiffAt hd2.contDiffAt,
        iteratedFDeriv_testTranslate, iteratedFDeriv_testTranslate, iteratedFDeriv_testTranslate]
      congr 1
      rw [coe_lineDerivCLM, iteratedFDeriv_lineDeriv_comm hφs h j]
    rw [e1, ← add_assoc]
    exact norm_iteratedFDeriv_taylor_le hφs j (hBi j hj) (x + y) h
  · exact (Asymptotics.isLittleO_norm_pow_id one_lt_two).congr_left fun h => rfl

/-- `D(translateApply S φ)(y) v = translateApply S (∂ᵥφ) y`. -/
theorem fderiv_translateApply_apply [FiniteDimensional ℝ E] (φ : 𝓓((⊤ : Opens E), ℝ)) (y v : E) :
    fderiv ℝ (translateApply S φ) y v = translateApply S (TestFunction.lineDerivCLM ℝ v φ) y := by
  rw [(hasFDerivAt_translateApply S hS φ y).fderiv, translateApplyDeriv_apply]

/-- **`y ↦ ⟨S, φ(· + y)⟩` is smooth.** -/
theorem contDiff_translateApply [FiniteDimensional ℝ E] (φ : 𝓓((⊤ : Opens E), ℝ)) :
    ContDiff ℝ ∞ (translateApply S φ) := by
  rw [contDiff_infty]
  intro N
  induction N generalizing φ with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun y =>
      (hasFDerivAt_translateApply S hS φ y).continuousAt
  | succ N ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv_apply]
    refine ⟨fun y => (hasFDerivAt_translateApply S hS φ y).differentiableAt, fun h => absurd h
      (by simp), fun v => ?_⟩
    have he : (fun y => fderiv ℝ (translateApply S φ) y v) =
        translateApply S (TestFunction.lineDerivCLM ℝ v φ) := by
      funext y; exact fderiv_translateApply_apply S hS φ y v
    rw [he]
    exact ih _

/-- **Bounds on the derivatives of `y ↦ ⟨S, φ(· + y)⟩`** through the order of `S`: for `K`, `Y`
compact there are `N`, `C` with `‖Dʲ(translateApply S φ)(y)‖ ≤ C M` for `y ∈ Y` whenever
`supp φ ⊆ K` and `‖Dⁱφ‖ ≤ M`, `i ≤ N + j`. -/
theorem norm_iteratedFDeriv_translateApply_le [FiniteDimensional ℝ E] {K Y : Set E} (hK : IsCompact K) (hY : IsCompact Y) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ j : ℕ, ∀ φ : 𝓓((⊤ : Opens E), ℝ), tsupport φ ⊆ K →
      ∀ M : ℝ, 0 ≤ M → (∀ i ≤ N + j, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ M) →
        ∀ y ∈ Y, ‖iteratedFDeriv ℝ j (translateApply S φ) y‖ ≤ C * M := by
  obtain ⟨N, C, hC0, hC⟩ := exists_bound_of_continuous S hS (isCompact_sub hK hY) (subset_univ _)
  refine ⟨N, C, hC0, fun j => ?_⟩
  induction j with
  | zero =>
    intro φ hφ M hM hφM y hy
    rw [norm_iteratedFDeriv_zero]
    exact hC _ (tsupport_testTranslate_subset hφ hy) M hM fun i hi x => by
      rw [iteratedFDeriv_testTranslate]; exact hφM i (by omega) _
  | succ j ih =>
    intro φ hφ M hM hφM y hy
    refine ContinuousMultilinearMap.opNorm_le_bound (mul_nonneg hC0 hM) fun m => ?_
    have hφc := contDiff_translateApply S hS φ
    rw [iteratedFDeriv_succ_apply_right, ← iteratedFDeriv_clm_apply_const_apply
      (hφc.fderiv_right (m := ∞) le_rfl) (by exact_mod_cast le_top)]
    have he : (fun y => fderiv ℝ (translateApply S φ) y (m (Fin.last j))) =
        translateApply S (TestFunction.lineDerivCLM ℝ (m (Fin.last j)) φ) := by
      funext y; exact fderiv_translateApply_apply S hS φ y _
    rw [he]
    set u := m (Fin.last j)
    have hsupp : tsupport (TestFunction.lineDerivCLM ℝ u φ : 𝓓((⊤ : Opens E), ℝ)) ⊆ K :=
      (tsupport_lineDerivCLM_subset φ u).trans hφ
    have hb : ∀ i ≤ N + j, ∀ x,
        ‖iteratedFDeriv ℝ i (TestFunction.lineDerivCLM ℝ u φ : 𝓓((⊤ : Opens E), ℝ)) x‖ ≤
          ‖u‖ * M := by
      intro i hi x
      rw [coe_lineDerivCLM]
      refine (norm_iteratedFDeriv_fderiv_apply_le φ.contDiff u i x).trans ?_
      exact mul_le_mul_of_nonneg_left (hφM (i + 1) (by omega) x) (norm_nonneg _)
    have h1 := ih _ hsupp (‖u‖ * M) (mul_nonneg (norm_nonneg _) hM) hb y hy
    calc ‖iteratedFDeriv ℝ j (translateApply S (TestFunction.lineDerivCLM ℝ u φ)) y
          (Fin.init m)‖
        ≤ ‖iteratedFDeriv ℝ j (translateApply S (TestFunction.lineDerivCLM ℝ u φ)) y‖ *
            ∏ i, ‖Fin.init m i‖ := ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ C * (‖u‖ * M) * ∏ i, ‖Fin.init m i‖ :=
          mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      _ = C * M * ∏ i, ‖m i‖ := by
          rw [Fin.prod_univ_castSucc]
          simp only [Fin.init, u]
          ring

end Translate

end ClassicalAnalysis
