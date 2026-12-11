/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.SingularWeakDerivative
public import ClassicalAnalysis.Lp.TranslationContinuity
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The local structure of a distribution

Clifford-free, on `ℝᴺ` with the sup norm: **a distribution is, on the test functions supported in
a compact set `K`, a derivative `∂^{(k,…,k)}` of a continuous function**, for every `k ≥ m + 2`,
`m` its order on a cube about `K` (`exists_eq_integral_iteratedFDeriv_cubeDirs`, with values in
`ℝ^ι`: `exists_eq_integral_iteratedFDeriv_cubeDirs_pi`) [Sch66, III §6, Théorème XXI, pp. 82–84];
and, conversely, `φ ↦ ∫ Dⁱφ(x)(v) h(x) dx` is a distribution for `h` integrable, supported where
`h` is (`derivDist`, `dsupport_derivDist_subset`).

## The argument

Schwartz's, with `L²` and Riesz's theorem for `L¹` and Hahn–Banach, and the cube `[0, L]ᴺ` for
the orthant.

* `∂^I φ` (`partialDeriv`) depends only on the multi-index of `I` (`partialDeriv_eq_of_idxCount_eq`,
  by the symmetry of the iterated derivatives); on the cube `B̄(c, R)`, `L > 2R`, one integration in
  a coordinate direction gives `sup |∂^I φ| ≤ L^d sup |∂^J φ|` for `J ⊇ I` with `d` more directions
  (`abs_partialDeriv_le_of_idxCount_le`) [Sch66, (III, 6; 2)–(III, 6; 3)], and
  `‖Dʲφ(x)‖ ≤ ∑_I |∂^I φ(x)|` (`multilinear_norm_le_sum_abs_apply_single`).
* **The fundamental theorem of calculus over a cube**: for `χ` supported in `B̄(c, R)` and `y` in it,
  `∫_{[0,L]ᴺ} ∂₀⋯∂_{N−1}χ(y + s) ds = (−1)ᴺ χ(y)` (`integral_mixDeriv_cubeMeasure`), by induction on
  the partial cubes `[0, L]ᵏ × {0}^{N−k}` (`cubeMeasure`), one coordinate split off by Fubini
  (`integral_cubeMeasure_succ`). So `sup |∂^{(j,…,j)}φ| ≤ ∫ |∂^{(j+1,…,j+1)}φ|`.
* With the order `m ≤ j` of `T` on the cube, `|Tφ| ≤ C ‖∂^{(j+1,…,j+1)}φ‖_{L²}`; by Hahn–Banach and
  Riesz's theorem, `Tφ = ∫ w ∂^{(j+1,…,j+1)}φ` with `w ∈ L²`, vanishing off the cube.
* The primitive over a cube `h(x) = ∫_{[0,L]ᴺ} w(x − s) ds` is continuous, by the continuity of
  translation in `L¹` (`continuous_cubePrimitive`), and by Fubini and the fundamental theorem
  `Tφ = (−1)ᴺ ∫ h ∂^{(j+2,…,j+2)}φ` (`integral_cubePrimitive_mul`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped ContDiff ENNReal Distributions

namespace ClassicalAnalysis

variable {N : ℕ}

/-! ## Partial derivatives along coordinate directions, and their symmetry -/

/-- `∂^I φ(x) = Dᵐφ(x)(e_{I₀}, …, e_{I_{m−1}})`, the partial derivative of `φ` in the coordinate
directions listed by `I`. -/
def partialDeriv (φ : EuclideanPoint N → ℝ) {m : ℕ} (I : Fin m → Fin N) (x : EuclideanPoint N) :
    ℝ :=
  iteratedFDeriv ℝ m φ x (fun k => Pi.single (I k) 1)

/-- How often the direction `c` occurs in `I`: the multi-index of `∂^I`. -/
def idxCount {m : ℕ} (I : Fin m → Fin N) (c : Fin N) : ℕ :=
  (Finset.univ.filter fun k => I k = c).card

theorem sum_idxCount {m : ℕ} (I : Fin m → Fin N) : ∑ c, idxCount I c = m := by
  classical
  have := Finset.card_eq_sum_card_fiberwise (f := I) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => by simp)
  simpa [idxCount] using this.symm

theorem idxCount_cons {m : ℕ} (I : Fin m → Fin N) (c c' : Fin N) :
    idxCount (Fin.cons c I : Fin (m + 1) → Fin N) c' = idxCount I c' + if c = c' then 1 else 0 := by
  classical
  simp only [idxCount, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

/-- **Only the multi-index counts**: `∂^I φ = ∂^J φ` when `I` and `J` list each direction equally
often, by the symmetry of the iterated derivatives of a `C^∞` function. -/
theorem partialDeriv_eq_of_idxCount_eq {φ : EuclideanPoint N → ℝ} (hφ : ContDiff ℝ ∞ φ) {m : ℕ}
    {I J : Fin m → Fin N} (h : ∀ c, idxCount I c = idxCount J c) (x : EuclideanPoint N) :
    partialDeriv φ I x = partialDeriv φ J x := by
  classical
  have e : ∀ c, {k // I k = c} ≃ {k // J k = c} := fun c => Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype, Fintype.card_subtype]; exact h c)
  have hσ : ∀ a, J (Equiv.ofFiberEquiv e a) = I a := Equiv.ofFiberEquiv_map e
  have : (fun k => Pi.single (I k) (1 : ℝ) : Fin m → EuclideanPoint N) =
      (fun k => Pi.single (J k) 1) ∘ (Equiv.ofFiberEquiv e) := by
    funext k; simp only [Function.comp_apply]; rw [hσ]
  rw [partialDeriv, partialDeriv, this, iteratedFDeriv_comp_perm_of_contDiff hφ x]

theorem contDiff_partialDeriv {φ : EuclideanPoint N → ℝ} (hφ : ContDiff ℝ ∞ φ) {m : ℕ}
    (I : Fin m → Fin N) : ContDiff ℝ ∞ (partialDeriv φ I) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => EuclideanPoint N) ℝ _).contDiff.comp
    (hφ.iteratedFDeriv_right (m := ∞) (i := m) (by simp))

theorem tsupport_partialDeriv_subset (φ : EuclideanPoint N → ℝ) {m : ℕ} (I : Fin m → Fin N) :
    tsupport (partialDeriv φ I) ⊆ tsupport φ :=
  tsupport_iteratedFDeriv_apply_subset m _

theorem hasCompactSupport_partialDeriv {φ : EuclideanPoint N → ℝ} (hφ : HasCompactSupport φ)
    {m : ℕ} (I : Fin m → Fin N) : HasCompactSupport (partialDeriv φ I) :=
  hφ.mono' ((subset_tsupport _).trans (tsupport_partialDeriv_subset φ I))

/-- `∂_c ∂^I φ = ∂^{(c, I)} φ`. -/
theorem fderiv_partialDeriv {φ : EuclideanPoint N → ℝ} (hφ : ContDiff ℝ ∞ φ) {m : ℕ}
    (I : Fin m → Fin N) (c : Fin N) (x : EuclideanPoint N) :
    fderiv ℝ (partialDeriv φ I) x (Pi.single c 1) =
      partialDeriv φ (Fin.cons c I : Fin (m + 1) → Fin N) x := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ m φ) x :=
    (hφ.differentiable_iteratedFDeriv (by exact_mod_cast WithTop.coe_lt_top _)).differentiableAt
  rw [partialDeriv, iteratedFDeriv_succ_apply_left]
  unfold partialDeriv
  rw [fderiv_continuousMultilinear_apply_const_apply hd]
  rfl

/-! ## Bounding a derivative by a higher one, on a box -/

/-- **One integration in a coordinate direction** [Sch66, III §6, (III, 6; 2), p. 83]: a `C¹`
function supported in the cube `B̄(c, R)` (sup norm) is bounded by `L sup |∂ᵢχ|`, `L > 2R`. -/
theorem abs_le_mul_of_abs_fderiv_le {c : EuclideanPoint N} {R L : ℝ} (hR : 0 ≤ R) (hRL : 2 * R < L)
    {χ : EuclideanPoint N → ℝ} (hχ : ContDiff ℝ 1 χ) (hs : tsupport χ ⊆ closedBall c R) (i : Fin N)
    {A : ℝ} (hA : ∀ y, |fderiv ℝ χ y (Pi.single i 1)| ≤ A) (x : EuclideanPoint N) :
    |χ x| ≤ L * A := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA x)
  have hL : 0 ≤ L := by linarith
  by_cases hx : x ∈ closedBall c R
  swap
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hs h)), abs_zero]
    positivity
  set v : EuclideanPoint N := Pi.single i 1
  have hout : χ (x + L • v) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    have h1 := hs h
    rw [mem_closedBall, dist_eq_norm] at h1 hx
    have h2 := (norm_le_pi_norm (x + L • v - c) i).trans h1
    have h3 := (norm_le_pi_norm (x - c) i).trans hx
    simp only [v, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
      mul_one, Real.norm_eq_abs] at h2 h3
    rw [abs_le] at h2 h3
    linarith
  set g : ℝ → ℝ := fun t => χ (x + t • v)
  have hg : ∀ t, HasDerivAt g (fderiv ℝ χ (x + t • v) v) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => x + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    exact ((hχ.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t h1
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (a := 0) (b := L)
    (f' := fun t => fderiv ℝ χ (x + t • v) v) (C := A)
    (fun t _ => (hg t).hasDerivWithinAt) (fun t _ => by rw [Real.norm_eq_abs]; exact hA _) L
    ⟨hL, le_rfl⟩
  simp only [g, zero_smul, add_zero, hout, zero_sub, norm_neg, Real.norm_eq_abs, sub_zero] at hmv
  linarith

/-- **Raising a multi-index** [Sch66, III §6, (III, 6; 3), p. 83]: for `φ` smooth with support in
the cube `B̄(c, R)`, `|∂^I φ| ≤ L^d sup |∂^J φ|` when `J` lists each direction at least as often as
`I` and `d` more directions in all. -/
theorem abs_partialDeriv_le_of_idxCount_le {φ : EuclideanPoint N → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {c : EuclideanPoint N} {R L : ℝ} (hR : 0 ≤ R) (hRL : 2 * R < L)
    (hs : tsupport φ ⊆ closedBall c R) {m' : ℕ} (J : Fin m' → Fin N) {A : ℝ} (hA : ∀ y, |partialDeriv φ J y| ≤ A) :
    ∀ d m (I : Fin m → Fin N), m + d = m' → (∀ c, idxCount I c ≤ idxCount J c) →
      ∀ x, |partialDeriv φ I x| ≤ L ^ d * A := by
  intro d
  induction d with
  | zero =>
    intro m I hm hI x
    obtain rfl : m = m' := by omega
    have heq : ∀ c, idxCount I c = idxCount J c := by
      by_contra hne
      push Not at hne
      obtain ⟨c₀, hc₀⟩ := hne
      have hlt : ∑ c, idxCount I c < ∑ c, idxCount J c :=
        Finset.sum_lt_sum (fun c _ => hI c) ⟨c₀, Finset.mem_univ _, lt_of_le_of_ne (hI c₀) hc₀⟩
      rw [sum_idxCount, sum_idxCount] at hlt
      exact lt_irrefl _ hlt
    rw [partialDeriv_eq_of_idxCount_eq hφ heq x, pow_zero, one_mul]
    exact hA x
  | succ d ih =>
    intro m I hm hI x
    have hex : ∃ c, idxCount I c < idxCount J c := by
      by_contra hne
      push Not at hne
      have hle : ∑ c, idxCount J c ≤ ∑ c, idxCount I c := Finset.sum_le_sum fun c _ => hne c
      rw [sum_idxCount, sum_idxCount] at hle
      omega
    obtain ⟨c₀, hc₀⟩ := hex
    have hI' : ∀ c, idxCount (Fin.cons c₀ I : Fin (m + 1) → Fin N) c ≤ idxCount J c := fun c => by
      rw [idxCount_cons]
      split_ifs with h
      · subst h; omega
      · simpa using hI c
    have hb := ih (m + 1) (Fin.cons c₀ I) (by omega) hI'
    have h1 := abs_le_mul_of_abs_fderiv_le hR hRL ((contDiff_partialDeriv hφ I).of_le (by simp))
      ((tsupport_partialDeriv_subset φ I).trans hs) c₀ (A := L ^ d * A)
      (fun y => by rw [fderiv_partialDeriv hφ]; exact hb y) x
    rw [pow_succ]
    linarith [h1, show L * (L ^ d * A) = L ^ d * L * A by ring]

/-- **The norm of a multilinear map on `ℝᴺ` (sup norm)** is at most the sum of its values on the
coordinate directions. -/
theorem multilinear_norm_le_sum_abs_apply_single {j : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin j => EuclideanPoint N) ℝ) :
    ‖M‖ ≤ ∑ I : Fin j → Fin N, |M (fun k => Pi.single (I k) 1)| := by
  classical
  refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun v => ?_
  have hv : v = fun k => ∑ c, v k c • (Pi.single c 1 : EuclideanPoint N) := by
    funext k
    conv_lhs => rw [← Finset.univ_sum_single (v k)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_lhs => rw [hv, M.map_sum]
  simp only [M.map_smul_univ]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun I _ => ?_
  rw [norm_smul, Real.norm_eq_abs, mul_comm, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun k _ => ?_)
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm (v k) (I k)

/-! ## The mixed derivative `∂₀∂₁⋯∂_{N−1}` and its primitive over a cube -/

/-- The `k`-th coordinate direction of `ℝᴺ` (`0` for `k ≥ N`). -/
def coordDir (N k : ℕ) : EuclideanPoint N := fun i => if (i : ℕ) = k then 1 else 0

theorem coordDir_eq_single (i : Fin N) : coordDir N i = Pi.single i 1 := by
  funext j
  simp only [coordDir, Pi.single_apply, Fin.val_inj]

/-- `∂₀∂₁⋯∂_{k−1}χ`, the derivative in the first `k` coordinate directions, `∂_{k−1}` innermost. -/
def mixDeriv : ℕ → (EuclideanPoint N → ℝ) → EuclideanPoint N → ℝ
  | 0, χ => χ
  | k + 1, χ => mixDeriv k (fun x => fderiv ℝ χ x (coordDir N k))

theorem mixDeriv_succ (k : ℕ) (χ : EuclideanPoint N → ℝ) :
    mixDeriv (k + 1) χ = mixDeriv k (fun x => fderiv ℝ χ x (coordDir N k)) := rfl

theorem contDiff_mixDeriv (k : ℕ) : ∀ {χ : EuclideanPoint N → ℝ}, ContDiff ℝ ∞ χ →
    ContDiff ℝ ∞ (mixDeriv k χ) := by
  induction k with
  | zero => exact fun h => h
  | succ k ih => exact fun h => ih (contDiff_fderiv_apply_const h _)

theorem tsupport_mixDeriv_subset (k : ℕ) : ∀ (χ : EuclideanPoint N → ℝ),
    tsupport (mixDeriv k χ) ⊆ tsupport χ := by
  induction k with
  | zero => exact fun _ => le_rfl
  | succ k ih => exact fun χ => (ih _).trans (_root_.tsupport_fderiv_apply_subset ℝ _)

theorem hasCompactSupport_mixDeriv (k : ℕ) {χ : EuclideanPoint N → ℝ}
    (hχ : HasCompactSupport χ) : HasCompactSupport (mixDeriv k χ) :=
  hχ.mono' ((subset_tsupport _).trans (tsupport_mixDeriv_subset k χ))

/-- **The mixed derivative of a partial derivative** raises each of the first `k` counts by one. -/
theorem exists_mixDeriv_partialDeriv {φ : EuclideanPoint N → ℝ} (hφ : ContDiff ℝ ∞ φ) (k : ℕ)
    (hk : k ≤ N) : ∀ {m : ℕ} (I : Fin m → Fin N), ∃ m' : ℕ, ∃ J : Fin m' → Fin N,
      (∀ c, idxCount J c = idxCount I c + if (c : ℕ) < k then 1 else 0) ∧
        mixDeriv k (partialDeriv φ I) = partialDeriv φ J := by
  induction k with
  | zero => exact fun I => ⟨_, I, fun c => by simp, rfl⟩
  | succ k ih =>
    intro m I
    have hk' : k < N := by omega
    obtain ⟨m', J, hJ, hJeq⟩ := ih (by omega) (Fin.cons ⟨k, hk'⟩ I : Fin (m + 1) → Fin N)
    refine ⟨m', J, fun c => ?_, ?_⟩
    · rw [hJ, idxCount_cons]
      have : ((⟨k, hk'⟩ : Fin N) = c) ↔ (c : ℕ) = k := by
        rw [Fin.ext_iff]; exact eq_comm
      by_cases h1 : (c : ℕ) = k
      · simp [this.2 h1, h1]
      · have h2 : ¬ ((⟨k, hk'⟩ : Fin N) = c) := fun h => h1 (this.1 h)
        by_cases h3 : (c : ℕ) < k
        · simp [h2, h3, show (c : ℕ) < k + 1 by omega]
        · simp [h2, h3, show ¬ (c : ℕ) < k + 1 by omega]
    · rw [mixDeriv_succ, ← hJeq]
      congr 1
      funext x
      rw [show coordDir N k = Pi.single (⟨k, hk'⟩ : Fin N) 1 from coordDir_eq_single ⟨k, hk'⟩,
        fderiv_partialDeriv hφ]

/-- The measure on `ℝ` of the `i`-th coordinate of the partial cube: Lebesgue measure on
`[0, L]` for `i < k`, the Dirac measure at `0` otherwise. -/
def sliceMeasure (L : ℝ) (k : ℕ) (i : Fin N) : Measure ℝ :=
  if (i : ℕ) < k then volume.restrict (Icc 0 L) else Measure.dirac 0

instance (L : ℝ) (k : ℕ) (i : Fin N) : IsFiniteMeasure (sliceMeasure L k i) := by
  unfold sliceMeasure
  split_ifs
  · exact isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  · infer_instance

/-- **The partial cube** `[0, L]ᵏ × {0}^{N−k}` as a product measure on `ℝᴺ`. -/
def cubeMeasure (L : ℝ) (k : ℕ) : Measure (EuclideanPoint N) := Measure.pi (sliceMeasure L k)

instance (L : ℝ) (k : ℕ) : IsFiniteMeasure (cubeMeasure (N := N) L k) := by
  unfold cubeMeasure; infer_instance

theorem cubeMeasure_zero (L : ℝ) : cubeMeasure (N := N) L 0 = Measure.dirac 0 := by
  classical
  refine Measure.pi_eq fun s hs => ?_
  simp only [sliceMeasure, Nat.not_lt_zero, ↓reduceIte]
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp_rw [Measure.dirac_apply' _ (hs _)]
  by_cases h : ∀ i, (0 : ℝ) ∈ s i
  · have h' : (0 : EuclideanPoint N) ∈ univ.pi s := fun i _ => h i
    simp [indicator_of_mem h', indicator_of_mem (h _)]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have h' : (0 : EuclideanPoint N) ∉ univ.pi s := fun h0 => hi (h0 i (mem_univ i))
    rw [indicator_of_notMem h', eq_comm]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [indicator_of_notMem hi])

theorem cubeMeasure_self (L : ℝ) :
    cubeMeasure (N := N) L N = volume.restrict (univ.pi fun _ : Fin N => Icc 0 L) := by
  rw [cubeMeasure, volume_pi, Measure.restrict_pi_pi]
  congr 1
  funext i
  simp [sliceMeasure, i.isLt]

/-- **Fubini for the partial cubes**: `∫ F d(cube_{k+1}) = ∫₀^L ∫ F(t e_k + s) d(cube_k)(s) dt`. -/
theorem integral_cubeMeasure_succ (L : ℝ) {k : ℕ} (hk : k < N) {F : EuclideanPoint N → ℝ}
    (hF : Integrable F (cubeMeasure L (k + 1)))
    (hF' : ∀ t : ℝ, Integrable (fun s => F (t • coordDir N k + s)) (cubeMeasure L k)) :
    ∫ s, F s ∂cubeMeasure L (k + 1) =
      ∫ t in Icc 0 L, ∫ s, F (t • coordDir N k + s) ∂cubeMeasure L k := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  set i : Fin (n + 1) := ⟨k, hk⟩
  have hMP1 := measurePreserving_piFinSuccAbove (sliceMeasure L (k + 1)) i
  have hMP0 := measurePreserving_piFinSuccAbove (sliceMeasure L k) i
  have hrest : (fun j => sliceMeasure (N := n + 1) L (k + 1) (i.succAbove j)) =
      fun j => sliceMeasure L k (i.succAbove j) := by
    funext j
    have hne : ((i.succAbove j : Fin (n + 1)) : ℕ) ≠ k := fun h =>
      Fin.succAbove_ne i j (Fin.ext h)
    simp only [sliceMeasure]
    by_cases h : ((i.succAbove j : Fin (n + 1)) : ℕ) < k
    · simp [h, show ((i.succAbove j : Fin (n + 1)) : ℕ) < k + 1 by omega]
    · simp [h, show ¬ ((i.succAbove j : Fin (n + 1)) : ℕ) < k + 1 by omega]
  have hi1 : sliceMeasure (N := n + 1) L (k + 1) i = volume.restrict (Icc 0 L) := by
    simp [sliceMeasure, i]
  have hi0 : sliceMeasure (N := n + 1) L k i = Measure.dirac 0 := by
    simp [sliceMeasure, i]
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  have hins : ∀ (t : ℝ) (z : Fin n → ℝ),
      e.symm (t, z) = t • coordDir (n + 1) k + e.symm (0, z) := by
    intro t z
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
    funext j
    induction j using Fin.succAboveCases i with
    | x => simp [coordDir, i]
    | p j =>
      have hne : ((i.succAbove j : Fin (n + 1)) : ℕ) ≠ k := fun h =>
        Fin.succAbove_ne i j (Fin.ext h)
      simp [coordDir, hne]
  have h1 : ∫ s, F s ∂cubeMeasure L (k + 1) =
      ∫ t in Icc 0 L, ∫ z, F (e.symm (t, z))
        ∂Measure.pi fun j => sliceMeasure L k (i.succAbove j) := by
    rw [cubeMeasure, ← hMP1.symm.integral_comp' (g := F)]
    have hint : Integrable (fun p => F (e.symm p)) ((sliceMeasure L (k + 1) i).prod
        (Measure.pi fun j => sliceMeasure L (k + 1) (i.succAbove j))) :=
      (hMP1.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hF
    rw [integral_prod _ hint, hi1, hrest]
  have h2 : ∀ t, ∫ s, F (t • coordDir (n + 1) k + s) ∂cubeMeasure L k =
      ∫ z, F (e.symm (t, z)) ∂Measure.pi fun j => sliceMeasure L k (i.succAbove j) := by
    intro t
    rw [cubeMeasure, ← hMP0.symm.integral_comp' (g := fun s => F (t • coordDir (n + 1) k + s))]
    have hint : Integrable (fun p => F (t • coordDir (n + 1) k + e.symm p))
        ((sliceMeasure L k i).prod (Measure.pi fun j => sliceMeasure L k (i.succAbove j))) :=
      (hMP0.symm.integrable_comp_emb e.symm.measurableEmbedding).2 (hF' t)
    rw [integral_prod _ hint, hi0, integral_dirac]
    simp_rw [hins t]
  rw [h1]
  exact setIntegral_congr_fun measurableSet_Icc fun t _ => (h2 t).symm

/-- **The fundamental theorem of calculus over a cube** [Sch66, III §6, (III, 6; 2), p. 83]: for
`χ` smooth with support in the cube `B̄(c, R)` and `L > 2R`,
`∫_{[0,L]ᵏ} ∂₀⋯∂_{k−1}χ(y + s) ds = (−1)ᵏ χ(y)` when `|yᵢ − cᵢ| ≤ R` for `i < k`. -/
theorem integral_mixDeriv_cubeMeasure {c : EuclideanPoint N} {R L : ℝ} (hRL : 2 * R < L)
    (hR : 0 ≤ R) (k : ℕ) (hk : k ≤ N) : ∀ {χ : EuclideanPoint N → ℝ}, ContDiff ℝ ∞ χ →
      HasCompactSupport χ → tsupport χ ⊆ closedBall c R → ∀ y : EuclideanPoint N,
        (∀ i : Fin N, (i : ℕ) < k → |y i - c i| ≤ R) →
          ∫ s, mixDeriv k χ (y + s) ∂cubeMeasure L k = (-1) ^ k * χ y := by
  have hL : 0 ≤ L := by linarith
  induction k with
  | zero =>
    intro χ _ _ _ y _
    simp [cubeMeasure_zero, mixDeriv]
  | succ k ih =>
    intro χ hχ hχc hχs y hy
    have hk' : k < N := by omega
    set v := coordDir N k
    set χ' : EuclideanPoint N → ℝ := fun x => fderiv ℝ χ x v
    have hχ' : ContDiff ℝ ∞ χ' := contDiff_fderiv_apply_const hχ v
    have hχ'c : HasCompactSupport χ' :=
      hχc.mono' ((subset_tsupport _).trans (_root_.tsupport_fderiv_apply_subset ℝ v))
    have hχ's : tsupport χ' ⊆ closedBall c R := (_root_.tsupport_fderiv_apply_subset ℝ v).trans hχs
    have hG := contDiff_mixDeriv (k + 1) hχ
    have hGc := hasCompactSupport_mixDeriv (k + 1) hχc
    obtain ⟨C, hC⟩ := hG.continuous.bounded_above_of_compact_support hGc
    have hint : ∀ (μ : Measure (EuclideanPoint N)) [IsFiniteMeasure μ] (a : EuclideanPoint N),
        Integrable (fun s => mixDeriv (k + 1) χ (a + s)) μ := fun μ _ a =>
      Integrable.of_bound
        ((hG.continuous.comp (continuous_const.add continuous_id)).aestronglyMeasurable)
        C (Eventually.of_forall fun s => hC _)
    rw [integral_cubeMeasure_succ L hk' (hint _ y) (fun t => by
      simpa only [add_assoc] using hint (cubeMeasure L k) (y + t • v))]
    have hstep : ∀ t ∈ Icc 0 L, ∫ s, mixDeriv (k + 1) χ (y + (t • v + s)) ∂cubeMeasure L k =
        (-1) ^ k * χ' (y + t • v) := by
      intro t _
      rw [mixDeriv_succ]
      simp_rw [← add_assoc]
      refine ih (by omega) hχ' hχ'c hχ's (y + t • v) fun i hi => ?_
      have hne : (i : ℕ) ≠ k := by omega
      simpa [v, coordDir, hne] using hy i (by omega)
    rw [setIntegral_congr_fun measurableSet_Icc hstep, integral_const_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL]
    have hderiv : ∀ t ∈ uIcc 0 L, HasDerivAt (fun t : ℝ => χ (y + t • v)) (χ' (y + t • v)) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => y + t • v) v t := by
        simpa using ((hasDerivAt_id t).smul_const v).const_add y
      exact ((hχ.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hχ'.continuous.comp (continuous_const.add
        (continuous_id.smul continuous_const))).intervalIntegrable _ _)]
    have hout : χ (y + L • v) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun h => ?_
      have h1 := hχs h
      rw [mem_closedBall, dist_eq_norm] at h1
      have h2 := (norm_le_pi_norm (y + L • v - c) ⟨k, hk'⟩).trans h1
      have h3 := hy ⟨k, hk'⟩ (by simp)
      simp only [v, coordDir, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, ↓reduceIte, smul_eq_mul,
        mul_one, Real.norm_eq_abs] at h2
      rw [abs_le] at h2 h3
      linarith
    simp [hout, pow_succ]

/-- **The primitive over a cube** `x ↦ ∫_{[0,L]ᴺ} w(x − s) ds` [Sch66, III §6, (III, 6; 10),
p. 84, with the cube `[0, L]ᴺ` for the orthant]. -/
def cubePrimitive (L : ℝ) (w : EuclideanPoint N → ℝ) (x : EuclideanPoint N) : ℝ :=
  ∫ s, w (x - s) ∂cubeMeasure L N

/-- **The primitive over a cube of an integrable function is continuous**, by the continuity of
translation in `L¹`. -/
theorem continuous_cubePrimitive (L : ℝ) {w : EuclideanPoint N → ℝ} (hw : Integrable w) :
    Continuous (cubePrimitive L w) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ x', ‖cubePrimitive L w x' - cubePrimitive L w x‖ ≤
      ∫ u, ‖w (u + (x' - x)) - w u‖ := by
    intro x'
    have hi : ∀ a, Integrable (fun s => w (a - s)) (cubeMeasure L N) := fun a => by
      rw [cubeMeasure_self]; exact (hw.comp_sub_left a).restrict
    rw [cubePrimitive, cubePrimitive, ← integral_sub (hi x') (hi x)]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [cubeMeasure_self]
    refine (setIntegral_le_integral ((hw.comp_sub_left x').sub (hw.comp_sub_left x)).norm
      (Eventually.of_forall fun _ => norm_nonneg _)).trans (le_of_eq ?_)
    rw [← integral_sub_left_eq_self (fun u => ‖w (u + (x' - x)) - w u‖) volume x]
    congr 1
    funext s
    simp only [Pi.sub_apply]
    rw [show x - s + (x' - x) = x' - s by abel]
  refine squeeze_zero (fun _ => norm_nonneg _) hb ?_
  exact (tendsto_integral_norm_comp_add_sub (μ := volume) hw).comp
    (tendsto_sub_nhds_zero_iff.2 tendsto_id)

/-- **Fubini for the primitive over a cube**:
`∫ (∫_{[0,L]ᴺ} w(x − s) ds) χ(x) dx = ∫ w(z) ∫_{[0,L]ᴺ} χ(z + s) ds dz`. -/
theorem integral_cubePrimitive_mul (L : ℝ) {w : EuclideanPoint N → ℝ} (hw : Integrable w)
    {χ : EuclideanPoint N → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ) :
    ∫ x, cubePrimitive L w x * χ x = ∫ z, w z * ∫ s, χ (z + s) ∂cubeMeasure L N := by
  set ν : Measure (EuclideanPoint N) := cubeMeasure L N
  obtain ⟨C, hC⟩ := hχ.bounded_above_of_compact_support hχc
  have h1 : Integrable (Function.uncurry fun x s => w (x - s) * χ x) (volume.prod ν) := by
    have hconv := Integrable.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ)
      (f := fun _ => (1 : ℝ)) (g := w) (μ := volume) (ν := ν) (integrable_const 1) hw
    refine (hconv.bdd_mul (f := fun p => χ p.1) (c := C)
      (hχ.comp continuous_fst).aestronglyMeasurable (Eventually.of_forall fun p => hC _)).congr ?_
    refine Eventually.of_forall fun p => ?_
    rcases p with ⟨a, b⟩
    simp [Function.uncurry, mul_comm]
  have h2 : Integrable (Function.uncurry fun s z => w z * χ (z + s)) (ν.prod volume) := by
    have hprod := Integrable.mul_prod (f := fun _ => (1 : ℝ)) (g := w) (μ := ν) (ν := volume)
      (integrable_const 1) hw
    refine (hprod.bdd_mul (f := fun p => χ (p.2 + p.1)) (c := C)
      (by fun_prop : Continuous fun p : EuclideanPoint N × EuclideanPoint N =>
        χ (p.2 + p.1)).aestronglyMeasurable
      (Eventually.of_forall fun p => hC _)).congr ?_
    refine Eventually.of_forall fun p => ?_
    rcases p with ⟨a, b⟩
    simp [Function.uncurry, mul_comm]
  simp_rw [cubePrimitive, ← integral_mul_const]
  rw [integral_integral_swap h1]
  have h3 : ∀ s, ∫ x, w (x - s) * χ x = ∫ z, w z * χ (z + s) := fun s => by
    rw [← integral_add_right_eq_self (fun x => w (x - s) * χ x) s]
    simp
  simp_rw [h3]
  rw [integral_integral_swap h2]
  simp_rw [integral_const_mul]


/-! ## The structure theorem -/

/-- The directions of `∂^{(k, …, k)}`: each coordinate direction `k` times. -/
def cubeIdx (N k : ℕ) : Fin (k * N) → Fin N := fun p => (finProdFinEquiv.symm p).2

/-- The direction vectors of `∂^{(k, …, k)}`. -/
def cubeDirs (N k : ℕ) : Fin (k * N) → EuclideanPoint N := fun p => Pi.single (cubeIdx N k p) 1

theorem idxCount_cubeIdx (k : ℕ) (c : Fin N) : idxCount (cubeIdx N k) c = k := by
  classical
  rw [idxCount, Finset.card_filter, ← Fintype.sum_equiv finProdFinEquiv
    (fun q : Fin k × Fin N => if q.2 = c then 1 else 0) _ (fun q => by simp [cubeIdx]),
    Fintype.sum_prod_type]
  simp

theorem mixDeriv_partialDeriv_cubeIdx {φ : EuclideanPoint N → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : ℕ) :
    mixDeriv N (partialDeriv φ (cubeIdx N j)) = partialDeriv φ (cubeIdx N (j + 1)) := by
  obtain ⟨m', J, hJ, heq⟩ := exists_mixDeriv_partialDeriv hφ N le_rfl (cubeIdx N j)
  have hJ' : ∀ c, idxCount J c = j + 1 := fun c => by
    rw [hJ, idxCount_cubeIdx]; simp [c.isLt]
  obtain rfl : m' = (j + 1) * N := by
    rw [← sum_idxCount J]; simp [hJ', mul_comm]
  rw [heq]
  funext x
  exact partialDeriv_eq_of_idxCount_eq hφ (fun c => by rw [hJ', idxCount_cubeIdx]) x

/-- `∫ |g| ≤ |B|^{1/2} ‖g‖₂` for `g` vanishing off `B`. -/
theorem integral_abs_le_of_support_subset {g : EuclideanPoint N → ℝ}
    (hg : AEStronglyMeasurable g volume) {B : Set (EuclideanPoint N)}
    (hBf : volume B < ⊤) (hs : Function.support g ⊆ B) (hg2 : eLpNorm g 2 volume < ⊤) :
    ∫ x, |g x| ≤ (volume B).toReal ^ (1 / 2 : ℝ) * (eLpNorm g 2 volume).toReal := by
  have h1 : ∫ x, |g x| = (eLpNorm g 1 volume).toReal := by
    rw [eLpNorm_one_eq_lintegral_eNorm, ← integral_norm_eq_lintegral_eNorm hg]
    all_goals first | exact hg | simp [Real.norm_eq_abs]
  have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict B) (p := 1) (q := 2)
    (by norm_num) hg.restrict
  rw [eLpNorm_restrict_eq_of_support_subset hg hs, eLpNorm_restrict_eq_of_support_subset hg hs,
    Measure.restrict_apply_univ] at h2
  rw [h1]
  have hfin : eLpNorm g 2 volume * volume B ^ (1 / (1 : ENNReal).toReal - 1 / (2 : ENNReal).toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top hg2.ne (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hBf.ne)
  refine (ENNReal.toReal_mono hfin h2).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, mul_comm]
  norm_num

/-- **The local structure of a distribution** [Sch66, III §6, Théorème XXI, pp. 82–84]: on the
test functions supported in a compact set `K`, a distribution `T` on `ℝᴺ` is a derivative
`∂^{(k, …, k)}` of a continuous function `h`, for every `k ≥ m + 2`, `m` its order near `K`:
`⟨T, φ⟩ = ∫ ∂^{(k,…,k)}φ(x) h(x) dx`. -/
theorem exists_eq_integral_iteratedFDeriv_cubeDirs
    (T : 𝓓'((⊤ : Opens (EuclideanPoint N)), ℝ)) {K : Set (EuclideanPoint N)} (hK : IsCompact K) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∃ h : EuclideanPoint N → ℝ, Continuous h ∧
      ∀ φ : 𝓓((⊤ : Opens (EuclideanPoint N)), ℝ), tsupport φ ⊆ K →
        T φ = ∫ x, iteratedFDeriv ℝ (k * N) φ x (cubeDirs N k) * h x := by
  classical
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall 0
  set R := max R₀ 1
  have hR : 0 ≤ R := le_trans zero_le_one (le_max_right _ _)
  set B := closedBall (0 : EuclideanPoint N) R
  have hKB : K ⊆ B := hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  set L := 2 * R + 1
  have hRL : 2 * R < L := by linarith
  have hL : 0 ≤ L := by linarith
  obtain ⟨M, C, hC0, hC⟩ := exists_bound_of_continuous
    (T : 𝓓((⊤ : Opens (EuclideanPoint N)), ℝ) →ₗ[ℝ] ℝ) T.continuous (isCompact_closedBall 0 R)
    (subset_univ _)
  refine ⟨M + 2, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have hjM : M ≤ j := by omega
  -- the test functions supported in `B`
  let D : Submodule ℝ 𝓓((⊤ : Opens (EuclideanPoint N)), ℝ) :=
    { carrier := {φ | tsupport φ ⊆ B}
      add_mem' := fun {φ ψ} hφ hψ => by
        show tsupport (⇑φ + ⇑ψ) ⊆ B
        exact (tsupport_add _ _).trans (union_subset hφ hψ)
      zero_mem' := by
        show tsupport (0 : EuclideanPoint N → ℝ) ⊆ B
        simp
      smul_mem' := fun c φ hφ => by
        show tsupport ((c : ℝ) • ⇑φ) ⊆ B
        exact (tsupport_smul_subset_right (fun _ : EuclideanPoint N => c) ⇑φ).trans hφ }
  set γ := cubeIdx N (j + 1)
  have hGc : ∀ φ : 𝓓((⊤ : Opens (EuclideanPoint N)), ℝ), ContDiff ℝ ∞ (partialDeriv φ γ) :=
    fun φ => contDiff_partialDeriv φ.contDiff γ
  have hGcs : ∀ φ : 𝓓((⊤ : Opens (EuclideanPoint N)), ℝ), HasCompactSupport (partialDeriv φ γ) :=
    fun φ => hasCompactSupport_partialDeriv φ.hasCompactSupport γ
  have hGmem : ∀ φ : 𝓓((⊤ : Opens (EuclideanPoint N)), ℝ), MemLp (partialDeriv φ γ) 2 volume :=
    fun φ => (hGc φ).continuous.memLp_of_hasCompactSupport (hGcs φ)
  have hGadd : ∀ φ ψ : 𝓓((⊤ : Opens (EuclideanPoint N)), ℝ),
      partialDeriv (⇑(φ + ψ)) γ = partialDeriv φ γ + partialDeriv ψ γ := fun φ ψ => by
    funext x
    simp only [partialDeriv, Pi.add_apply]
    rw [show (⇑(φ + ψ) : EuclideanPoint N → ℝ) = ⇑φ + ⇑ψ from rfl,
      iteratedFDeriv_add_apply (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt
        (ψ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt]
    rfl
  have hGsmul : ∀ (c : ℝ) (φ : 𝓓((⊤ : Opens (EuclideanPoint N)), ℝ)),
      partialDeriv (⇑(c • φ)) γ = c • partialDeriv φ γ := fun c φ => by
    funext x
    simp only [partialDeriv, Pi.smul_apply]
    rw [show (⇑(c • φ) : EuclideanPoint N → ℝ) = c • ⇑φ from rfl,
      iteratedFDeriv_const_smul_apply
        (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt]
    rfl
  let J : D →ₗ[ℝ] Lp ℝ 2 (volume : Measure (EuclideanPoint N)) :=
    { toFun := fun φ => (hGmem φ).toLp _
      map_add' := fun φ ψ => by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by
          simp only [Submodule.coe_add, hGadd])
      map_smul' := fun c φ => by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Eventually.of_forall fun x => by
          simp only [Submodule.coe_smul, hGsmul]) }
  have hJ : ∀ φ : D, ‖J φ‖ = (eLpNorm (partialDeriv φ γ) 2 volume).toReal := fun φ =>
    Lp.norm_toLp _ (hGmem φ)
  -- the bound by `‖∂^{(j+1,…,j+1)}φ‖₂`
  set Sg := ∑ i ∈ Finset.range (M + 1), (N : ℝ) ^ i * L ^ (j * N - i)
  have hSg : 0 ≤ Sg := Finset.sum_nonneg fun _ _ => by positivity
  set vB := (volume B).toReal ^ (1 / 2 : ℝ)
  have hbound : ∀ φ : D, ‖(((T : 𝓓((⊤ : Opens (EuclideanPoint N)), ℝ) →ₗ[ℝ] ℝ) ∘ₗ D.subtype) φ)‖ ≤
      (C * Sg * vB) * ‖J φ‖ := by
    rintro ⟨φ, hφB⟩
    have hφB : tsupport φ ⊆ B := hφB
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
    set S := ∫ x, |partialDeriv φ γ x|
    have hS0 : 0 ≤ S := integral_nonneg fun _ => abs_nonneg _
    set β := cubeIdx N j
    have hβs : tsupport (partialDeriv φ β) ⊆ B := (tsupport_partialDeriv_subset φ β).trans hφB
    -- `sup |∂^{(j,…,j)}φ| ≤ ∫ |∂^{(j+1,…,j+1)}φ|`
    have hA : ∀ y, |partialDeriv φ β y| ≤ S := by
      intro y
      by_cases hy : y ∈ B
      · have hy' : ∀ i : Fin N, (i : ℕ) < N → |y i - (0 : EuclideanPoint N) i| ≤ R := fun i _ => by
          have := (norm_le_pi_norm y i).trans (mem_closedBall_zero_iff.1 hy)
          simpa [Real.norm_eq_abs] using this
        have hftc := integral_mixDeriv_cubeMeasure (L := L) hRL hR N le_rfl
          (contDiff_partialDeriv φ.contDiff β) (hasCompactSupport_partialDeriv φ.hasCompactSupport β)
          hβs y hy'
        rw [mixDeriv_partialDeriv_cubeIdx φ.contDiff j] at hftc
        have habs : |partialDeriv φ β y| = |∫ s, partialDeriv φ γ (y + s) ∂cubeMeasure L N| := by
          rw [hftc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        rw [habs]
        refine (abs_integral_le_integral_abs).trans ?_
        rw [cubeMeasure_self]
        refine (setIntegral_le_integral ?_ (Eventually.of_forall fun _ => abs_nonneg _)).trans
          (le_of_eq ?_)
        · exact ((hGc φ).continuous.integrable_of_hasCompactSupport (hGcs φ)).comp_add_left y |>.abs
        · exact integral_add_left_eq_self (fun x => |partialDeriv φ γ x|) y
      · rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hβs h)), abs_zero]
        exact hS0
    -- every derivative of order `≤ M`
    have hI : ∀ i ≤ M, ∀ I : Fin i → Fin N, ∀ x, |partialDeriv φ I x| ≤ L ^ (j * N - i) * S := by
      intro i hi I x
      have hiN : i ≤ j * N := by
        rcases Nat.eq_zero_or_pos N with hN | hN
        · rcases Nat.eq_zero_or_pos i with hi0 | hi0
          · omega
          · subst hN; exact (I ⟨0, hi0⟩).elim0
        · nlinarith
      refine abs_partialDeriv_le_of_idxCount_le φ.contDiff hR hRL hφB β hA (j * N - i) i I
        (by omega) (fun c => ?_) x
      rw [idxCount_cubeIdx]
      exact (Finset.card_filter_le _ _).trans (by simpa using hi.trans hjM)
    have hD : ∀ i ≤ M, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ Sg * S := by
      intro i hi x
      refine (multilinear_norm_le_sum_abs_apply_single _).trans ?_
      have h1 : ∑ I : Fin i → Fin N, |iteratedFDeriv ℝ i φ x (fun k => Pi.single (I k) 1)| ≤
          ∑ _I : Fin i → Fin N, L ^ (j * N - i) * S :=
        Finset.sum_le_sum fun I _ => hI i hi I x
      refine h1.trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hS0
      exact Finset.single_le_sum (f := fun i => (N : ℝ) ^ i * L ^ (j * N - i))
        (fun _ _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    have hT := hC φ hφB (Sg * S) (mul_nonneg hSg hS0) hD
    have hS : S ≤ vB * ‖J ⟨φ, hφB⟩‖ := by
      rw [hJ]
      exact integral_abs_le_of_support_subset (hGc φ).continuous.aestronglyMeasurable
        measure_closedBall_lt_top
        ((subset_tsupport _).trans ((tsupport_partialDeriv_subset φ γ).trans hφB))
        (hGmem φ).eLpNorm_lt_top
    calc ‖T φ‖ ≤ C * (Sg * S) := hT
      _ ≤ C * (Sg * (vB * ‖J ⟨φ, hφB⟩‖)) := by gcongr
      _ = C * Sg * vB * ‖J ⟨φ, hφB⟩‖ := by ring
  obtain ⟨g, hg⟩ := exists_continuousLinearMap_comp_eq J _ _ hbound
  -- the Riesz representative
  set W := (InnerProductSpace.toDual ℝ (Lp ℝ 2 (volume : Measure (EuclideanPoint N)))).symm g
  have hTW : ∀ φ : D, T φ = ∫ x, W x * partialDeriv φ γ x := by
    intro φ
    rw [← show g (J φ) = T φ from hg φ, ← InnerProductSpace.toDual_symm_apply, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hGmem φ).coeFn_toLp] with x hx
    show inner ℝ (W x) ((hGmem φ).toLp _ x) = _
    rw [hx]
    simp [mul_comm]
  set w := B.indicator (W : EuclideanPoint N → ℝ)
  have hWB : IntegrableOn (W : EuclideanPoint N → ℝ) B := by
    have : IsFiniteMeasure (volume.restrict B) :=
      isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
    exact ((Lp.memLp W).restrict B).integrable (by norm_num)
  have hw : Integrable w := (integrable_indicator_iff measurableSet_closedBall).2 hWB
  refine ⟨fun x => (-1) ^ N * cubePrimitive L w x,
    continuous_const.mul (continuous_cubePrimitive L hw), fun φ hφ => ?_⟩
  have hφB : tsupport φ ⊆ B := hφ.trans hKB
  have hGs : tsupport (partialDeriv φ γ) ⊆ B := (tsupport_partialDeriv_subset φ γ).trans hφB
  set F := mixDeriv N (partialDeriv φ γ)
  have h1 : T φ = ∫ z, w z * partialDeriv φ γ z := by
    rw [hTW ⟨φ, hφB⟩]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ B
    · simp [w, indicator_of_mem hz]
    · simp [w, indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport (fun h => hz (hGs h))]
  have h2 : ∀ z, w z * partialDeriv φ γ z = (-1) ^ N * (w z * ∫ s, F (z + s) ∂cubeMeasure L N) := by
    intro z
    by_cases hz : z ∈ B
    · have hz' : ∀ i : Fin N, (i : ℕ) < N → |z i - (0 : EuclideanPoint N) i| ≤ R := fun i _ => by
        have := (norm_le_pi_norm z i).trans (mem_closedBall_zero_iff.1 hz)
        simpa [Real.norm_eq_abs] using this
      rw [integral_mixDeriv_cubeMeasure (L := L) hRL hR N le_rfl (hGc φ) (hGcs φ) hGs z hz']
      have h11 : ((-1 : ℝ) ^ N) * (-1) ^ N = 1 := by rw [← mul_pow]; simp
      linear_combination (-(w z * partialDeriv φ γ z)) * h11
    · simp [w, indicator_of_notMem hz]
  rw [h1]
  simp_rw [h2]
  rw [integral_const_mul, ← integral_cubePrimitive_mul L hw
    (contDiff_mixDeriv N (hGc φ)).continuous (hasCompactSupport_mixDeriv N (hGcs φ)),
    mixDeriv_partialDeriv_cubeIdx φ.contDiff (j + 1), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show (-1) ^ N * (cubePrimitive L w x * partialDeriv φ (cubeIdx N (j + 2)) x) = _
  rw [show cubeDirs N (j + 2) = fun k => Pi.single (cubeIdx N (j + 2) k) 1 from rfl]
  simp only [partialDeriv]
  ring


/-- **The local structure of a distribution with values in `ℝ^ι`**, coordinatewise from
`exists_eq_integral_iteratedFDeriv_cubeDirs`, with one `k` for all the coordinates. -/
theorem exists_eq_integral_iteratedFDeriv_cubeDirs_pi {ι : Type*} [Fintype ι]
    (T : 𝓓'((⊤ : Opens (EuclideanPoint N)), ι → ℝ)) {K : Set (EuclideanPoint N)}
    (hK : IsCompact K) :
    ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → ∃ h : EuclideanPoint N → ι → ℝ, Continuous h ∧
      ∀ φ : 𝓓((⊤ : Opens (EuclideanPoint N)), ℝ), tsupport φ ⊆ K →
        T φ = ∫ x, iteratedFDeriv ℝ (k * N) φ x (cubeDirs N k) • h x := by
  classical
  have hc := fun i : ι => exists_eq_integral_iteratedFDeriv_cubeDirs
    (Distribution.mapCLM (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i) T) hK
  choose k₀ hk₀ using hc
  refine ⟨Finset.univ.sup k₀, fun k hk => ?_⟩
  have hc' := fun i : ι => hk₀ i k ((Finset.le_sup (Finset.mem_univ i)).trans hk)
  choose h hhc hh using hc'
  refine ⟨fun x i => h i x, continuous_pi fun i => hhc i, fun φ hφ => ?_⟩
  funext i
  have hint : Integrable (fun x => iteratedFDeriv ℝ (k * N) φ x (cubeDirs N k) • fun i => h i x) :=
    ((testIteratedDeriv φ (k * N) (cubeDirs N k)).continuous.smul
      (continuous_pi fun i => hhc i)).integrable_of_hasCompactSupport
      ((testIteratedDeriv φ (k * N) (cubeDirs N k)).hasCompactSupport.smul_right)
  have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).integral_comp_comm hint
  simp only [ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [← this]
  exact hh i φ hφ

/-! ## A derivative of an integrable function as a distribution -/

section DerivDist

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem integrable_iteratedFDeriv_apply_smul {h : EuclideanPoint N → F} (hh : Integrable h)
    (φ : 𝓓((⊤ : Opens (EuclideanPoint N)), ℝ)) (i : ℕ) (v : Fin i → EuclideanPoint N) :
    Integrable (fun x => iteratedFDeriv ℝ i φ x v • h x) := by
  obtain ⟨C, hC⟩ := (testIteratedDeriv φ i v).continuous.bounded_above_of_compact_support
    (testIteratedDeriv φ i v).hasCompactSupport
  exact hh.bdd_smul C (testIteratedDeriv φ i v).continuous.aestronglyMeasurable
    (Eventually.of_forall hC)

/-- The linear map `φ ↦ ∫ Dⁱφ(x)(v) h(x) dx`. -/
def derivDistLM (i : ℕ) (v : Fin i → EuclideanPoint N) {h : EuclideanPoint N → F}
    (hh : Integrable h) : 𝓓((⊤ : Opens (EuclideanPoint N)), ℝ) →ₗ[ℝ] F where
  toFun φ := ∫ x, iteratedFDeriv ℝ i φ x v • h x
  map_add' φ ψ := by
    rw [← integral_add (integrable_iteratedFDeriv_apply_smul hh φ i v)
      (integrable_iteratedFDeriv_apply_smul hh ψ i v)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [show (⇑(φ + ψ) : EuclideanPoint N → ℝ) = ⇑φ + ⇑ψ from rfl,
      iteratedFDeriv_add_apply (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt
        (ψ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt]
    simp [add_smul]
  map_smul' c φ := by
    rw [RingHom.id_apply, ← integral_smul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [show (⇑(c • φ) : EuclideanPoint N → ℝ) = c • ⇑φ from rfl,
      iteratedFDeriv_const_smul_apply (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt]
    simp [smul_smul]

/-- **The distribution `φ ↦ ∫ Dⁱφ(x)(v) h(x) dx`**, `(−1)ⁱ ∂^v h` for `h` integrable. -/
def derivDist (i : ℕ) (v : Fin i → EuclideanPoint N) {h : EuclideanPoint N → F}
    (hh : Integrable h) : 𝓓'((⊤ : Opens (EuclideanPoint N)), F) where
  toLinearMap := derivDistLM i v hh
  cont := by
    refine continuous_of_bound (derivDistLM i v hh) fun K _ _ =>
      ⟨i, (∏ k, ‖v k‖) * ∫ x, ‖h x‖, fun φ _ M hM hφ => ?_⟩
    show ‖∫ x, iteratedFDeriv ℝ i φ x v • h x‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans ?_
    have hb : ∀ x, ‖iteratedFDeriv ℝ i φ x v • h x‖ ≤ (M * ∏ k, ‖v k‖) * ‖h x‖ := fun x => by
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_right (((iteratedFDeriv ℝ i φ x).le_opNorm v).trans ?_)
        (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right (hφ i le_rfl x) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hh.norm.const_mul _) (Eventually.of_forall hb)).trans (le_of_eq ?_)
    rw [integral_const_mul]
    ring

theorem derivDist_apply (i : ℕ) (v : Fin i → EuclideanPoint N) {h : EuclideanPoint N → F}
    (hh : Integrable h) (φ : 𝓓((⊤ : Opens (EuclideanPoint N)), ℝ)) :
    derivDist i v hh φ = ∫ x, iteratedFDeriv ℝ i φ x v • h x := rfl

/-- `∂^v h` is supported in a closed set off which `h` vanishes. -/
theorem dsupport_derivDist_subset (i : ℕ) (v : Fin i → EuclideanPoint N) {h : EuclideanPoint N → F}
    (hh : Integrable h) {K : Set (EuclideanPoint N)} (hK : IsClosed K) (h0 : ∀ x ∉ K, h x = 0) :
    Distribution.dsupport (derivDist i v hh) ⊆ K := by
  intro x hx
  refine (Distribution.mem_dsupport_iff x).1 hx K (fun φ hφ => ?_) hK
  rw [derivDist_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ K
  · have : y ∉ tsupport (fun x => iteratedFDeriv ℝ i φ x v) :=
      fun h' => hφ (tsupport_iteratedFDeriv_apply_subset i v h') hy
    simp [image_eq_zero_of_notMem_tsupport this]
  · simp [h0 y hy]

end DerivDist

end ClassicalAnalysis
