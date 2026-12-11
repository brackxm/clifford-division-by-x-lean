/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.LocalStructure
public import ClassicalAnalysis.RadialDistribution.RadialDeltaRelations

/-!
# Division of a distribution by `r²`

Clifford-free, on `ℝ^m` with the sup norm, `m ≥ 1`: **every continuous real distribution `T` is
`r²U` for a continuous `U`** (`exists_continuous_comp_testNormSqMul_eq`), the division of a
distribution by the polynomial `r² = ∑ xⱼ²`, a case of the division theorem of Hörmander and
Łojasiewicz, here by an elementary route through Hahn–Banach.

* `coordDerivList`, `partialDeriv_eq_coordDerivList`, `exists_coordDerivList_coord_mul` — iterated
  coordinate derivatives along a list, and `∂_L(xₖg) = xₖ∂_Lg + ∑ ∂_{L'}g`;
* **`exists_div_estimate`** — the division estimate at a point `x ≠ 0`: if the derivatives of
  `r²φ` of order `≤ M − 2` are `≤ B‖x‖^{M−order}` at `x`, those of `φ` are `≤ cB‖x‖^{M−2−order}`,
  by induction through `r²∂ₖg = ∂ₖ(r²g) − 2xₖg`;
* `norm_iteratedFDeriv_le_of_flat_bound` — Taylor's estimate for a flat function with its
  constant; `iteratedFDeriv_rSq_mul_eq_zero` — `r²ψ` is flat to order `N + 2` when `ψ` is to `N`;
* `jetMap`, **`jetMap_eq_zero_of_jetMap_testNormSqMul`** — the jet of `φ` of order `N` at the
  origin vanishes when that of `r²φ` of order `N + 2` does (the division estimate and continuity);
* `exists_order_bound`, `exists_bumpMul_bound` — a continuous `T` has finite order on a ball;
* **`exists_bumpMul_bound_normSq`** — `|⟨T, χφ⟩| ≤ CA` when the derivatives of `r²φ` of order
  `≤ M` are `≤ A` on `B̄(0, 2)`: the jet of `φ` is a linear function of that of `r²φ`, a finite
  combination of test functions takes it off, and the flat rest is bounded by the division
  estimate;
* `bumpMul_add_gCutMul` — `φ = χφ + ((1 − χ)/r²)(r²φ)`; **`exists_continuous_comp_testNormSqMul_eq`**
  — Hahn–Banach (`exists_extension_of_le_sublinear`) under
  `C ∑_{i ≤ M} sup_{|y| ≤ 2}‖Dⁱψ(y)‖ + |⟨T, ((1 − χ)/r²)ψ⟩|`, continuous on every `𝓓_K`
  (`TestFunction.continuous_iff_continuous_comp`).

`CliffordAnalysis/Distribution/DivisionProblems.lean` uses it for `xS = T`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology Metric TopologicalSpace
open scoped Distributions ContDiff

namespace ClassicalAnalysis

variable {m : ℕ}

/-! ## Coordinate derivatives along a list -/

/-- `∂_L f = ∂_{L₀}(∂_{L₁}(⋯ f))`. -/
def coordDerivList (L : List (Fin m)) (f : EuclideanPoint m → ℝ) : EuclideanPoint m → ℝ :=
  L.foldr coordDeriv f

@[simp] theorem coordDerivList_nil (f : EuclideanPoint m → ℝ) : coordDerivList [] f = f := rfl

@[simp] theorem coordDerivList_cons (i : Fin m) (L : List (Fin m)) (f : EuclideanPoint m → ℝ) :
    coordDerivList (i :: L) f = coordDeriv i (coordDerivList L f) := rfl

private theorem coordDerivList_append (L L' : List (Fin m)) (f : EuclideanPoint m → ℝ) :
    coordDerivList (L ++ L') f = coordDerivList L (coordDerivList L' f) := by
  simp [coordDerivList, List.foldr_append]

private theorem contDiff_coordDerivList {f : EuclideanPoint m → ℝ} (hf : ContDiff ℝ ∞ f)
    (L : List (Fin m)) : ContDiff ℝ ∞ (coordDerivList L f) := by
  induction L with
  | nil => exact hf
  | cons i L ih => exact contDiff_coordDeriv ih i

theorem partialDeriv_eq_coordDerivList {f : EuclideanPoint m → ℝ} (hf : ContDiff ℝ ∞ f) {k : ℕ}
    (I : Fin k → Fin m) : partialDeriv f I = coordDerivList (List.ofFn I) f := by
  induction k with
  | zero =>
    funext x
    simp [partialDeriv]
  | succ k ih =>
    rw [← Fin.cons_self_tail I]
    funext x
    rw [List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, coordDerivList_cons]
    rw [← fderiv_partialDeriv hf, ih]
    rfl

private theorem abs_coordDerivList_le {f : EuclideanPoint m → ℝ} (hf : ContDiff ℝ ∞ f)
    (L : List (Fin m)) (x : EuclideanPoint m) :
    |coordDerivList L f x| ≤ ‖iteratedFDeriv ℝ L.length f x‖ := by
  have h := congrFun (partialDeriv_eq_coordDerivList hf L.get) x
  rw [List.ofFn_get] at h
  rw [← h, partialDeriv, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ L.length f x).le_opNorm _).trans (le_of_eq ?_)
  simp [Pi.norm_single]

private theorem coordDeriv_add {f g : EuclideanPoint m → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (i : Fin m) :
    coordDeriv i (fun y => f y + g y) = fun y => coordDeriv i f y + coordDeriv i g y := by
  funext y
  rw [coordDeriv, fderiv_fun_add (hf y) (hg y)]
  rfl

private theorem coordDeriv_mul {f g : EuclideanPoint m → ℝ} (hf : Differentiable ℝ f)
    (hg : Differentiable ℝ g) (i : Fin m) :
    coordDeriv i (fun y => f y * g y) = fun y => coordDeriv i f y * g y + f y * coordDeriv i g y := by
  funext y
  rw [coordDeriv, fderiv_fun_mul (hf y) (hg y)]
  simp [coordDeriv]
  ring

private theorem coordDeriv_coord (i k : Fin m) :
    coordDeriv i (fun y : EuclideanPoint m => y k) = fun _ => if i = k then 1 else 0 := by
  funext y
  rw [coordDeriv, (hasFDerivAt_apply k y).fderiv]
  simp [Pi.single_apply, eq_comm]

/-- `r²(y) = ∑ₖ yₖ²`. -/
def rSq (y : EuclideanPoint m) : ℝ := ∑ k, y k * y k

private theorem contDiff_rSq : ContDiff ℝ ∞ (rSq (m := m)) := contDiff_normSq_sum

private theorem coordDeriv_rSq (i : Fin m) : coordDeriv i (rSq (m := m)) = fun y => 2 * y i := by
  funext y
  have h : HasFDerivAt (fun y : EuclideanPoint m => ∑ k, y k * y k)
      (∑ k, (y k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k +
        y k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k)) y :=
    HasFDerivAt.fun_sum fun k _ => (hasFDerivAt_apply k y).mul (hasFDerivAt_apply k y)
  rw [coordDeriv, show (rSq (m := m)) = fun y : EuclideanPoint m => ∑ k, y k * y k from rfl,
    h.fderiv]
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply,
    FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, Pi.single_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]
  simp
  ring

private theorem differentiable_list_sum {ι : Type*} (Ls : List ι) (h : ι → EuclideanPoint m → ℝ)
    (hd : ∀ a ∈ Ls, Differentiable ℝ (h a)) :
    Differentiable ℝ (fun y => (Ls.map fun a => h a y).sum) := by
  induction Ls with
  | nil => simp
  | cons a Ls ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hd a (by simp)).add (ih fun b hb => hd b (List.mem_cons_of_mem _ hb))

private theorem coordDeriv_list_sum {ι : Type*} (Ls : List ι) (h : ι → EuclideanPoint m → ℝ)
    (hd : ∀ a ∈ Ls, Differentiable ℝ (h a)) (i : Fin m) :
    coordDeriv i (fun y => (Ls.map fun a => h a y).sum) =
      fun y => (Ls.map fun a => coordDeriv i (h a) y).sum := by
  induction Ls with
  | nil =>
    funext y
    simp [coordDeriv]
  | cons a Ls ih =>
    simp only [List.map_cons, List.sum_cons]
    have hs := differentiable_list_sum Ls h fun b hb => hd b (List.mem_cons_of_mem _ hb)
    rw [coordDeriv_add (hd a (by simp)) hs, ih fun b hb => hd b (List.mem_cons_of_mem _ hb)]

/-- **`∂_L(xₖg) = xₖ∂_Lg + ∑_{L'} ∂_{L'}g`** over at most `|L|` lists of length `|L| − 1`. -/
theorem exists_coordDerivList_coord_mul (k : Fin m) {g : EuclideanPoint m → ℝ}
    (hg : ContDiff ℝ ∞ g) (L : List (Fin m)) :
    ∃ Ls : List (List (Fin m)), Ls.length ≤ L.length ∧ (∀ L' ∈ Ls, L'.length + 1 = L.length) ∧
      coordDerivList L (fun y => y k * g y) =
        fun y => y k * coordDerivList L g y + (Ls.map fun L' => coordDerivList L' g y).sum := by
  have hdiff : ∀ L' : List (Fin m), Differentiable ℝ (coordDerivList L' g) := fun L' =>
    (contDiff_coordDerivList hg L').differentiable (by simp)
  induction L with
  | nil => exact ⟨[], by simp, by simp, by funext y; simp⟩
  | cons i L ih =>
    obtain ⟨Ls, hlen, hLs, heq⟩ := ih
    refine ⟨(if i = k then [L] else []) ++ Ls.map (i :: ·), ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_map, List.length_cons]
      split_ifs <;> simp <;> omega
    · intro L' hL'
      simp only [List.mem_append, List.mem_map] at hL'
      rcases hL' with h | ⟨L'', h'', rfl⟩
      · split_ifs at h <;> simp_all
      · simp [hLs L'' h'']
    · rw [coordDerivList_cons, heq]
      have hcoord : Differentiable ℝ (fun y : EuclideanPoint m => y k) :=
        fun y => (hasFDerivAt_apply k y).differentiableAt
      have hsum := differentiable_list_sum Ls (fun L' => coordDerivList L' g) fun a _ => hdiff a
      rw [coordDeriv_add (f := fun y => y k * coordDerivList L g y)
        (g := fun y => (Ls.map fun L' => coordDerivList L' g y).sum) (hcoord.mul (hdiff L)) hsum,
        coordDeriv_mul (f := fun y => y k) (g := coordDerivList L g) hcoord (hdiff L),
        coordDeriv_coord, coordDeriv_list_sum Ls _ (fun a _ => hdiff a)]
      funext y
      split_ifs with h
      · subst h
        simp [Function.comp_def]
        ring
      · simp [Function.comp_def]

private theorem coordDerivList_add {f g : EuclideanPoint m → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (L : List (Fin m)) :
    coordDerivList L (fun y => f y + g y) =
      fun y => coordDerivList L f y + coordDerivList L g y := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [coordDerivList_cons, ih, coordDeriv_add
      ((contDiff_coordDerivList hf L).differentiable (by simp))
      ((contDiff_coordDerivList hg L).differentiable (by simp))]
    rfl

private theorem coordDerivList_const_mul {g : EuclideanPoint m → ℝ} (hg : ContDiff ℝ ∞ g) (c : ℝ)
    (L : List (Fin m)) :
    coordDerivList L (fun y => c * g y) = fun y => c * coordDerivList L g y := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [coordDerivList_cons, ih, coordDeriv_mul (f := fun _ => c) (differentiable_const c)
      ((contDiff_coordDerivList hg L).differentiable (by simp))]
    funext y
    simp [coordDeriv]

private theorem abs_apply_le_norm (x : EuclideanPoint m) (k : Fin m) : |x k| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_le_pi_norm x k

-- Used downstream by brackxm/clifford-division-by-x-work; keep public.
theorem norm_sq_le_rSq (x : EuclideanPoint m) : ‖x‖ ^ 2 ≤ rSq x := by
  have h0 : 0 ≤ rSq x := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have : ‖x‖ ≤ √(rSq x) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => ?_
    rw [Real.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  calc ‖x‖ ^ 2 ≤ √(rSq x) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = rSq x := Real.sq_sqrt h0

private theorem abs_list_sum_le_mul {ι : Type*} (Ls : List ι) (h : ι → ℝ) {b : ℝ}
    (hb : ∀ a ∈ Ls, |h a| ≤ b) : |(Ls.map h).sum| ≤ Ls.length * b := by
  induction Ls with
  | nil => simp
  | cons a Ls ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    calc |h a + (Ls.map h).sum| ≤ b + Ls.length * b :=
          (abs_add_le _ _).trans (add_le_add (hb a (by simp))
            (ih fun a' h' => hb a' (List.mem_cons_of_mem _ h')))
      _ = (Ls.length + 1) * b := by ring

/-- **The division estimate at a point**: for `x ≠ 0` and smooth `φ`, if the derivatives of
`r²φ` of order `≤ M − 2` are `≤ B‖x‖^{M−order}` at `x`, then those of `φ` of order `< N` are
`≤ cB‖x‖^{M−2−order}`, `c` depending on `M`, `N` only; through `r²∂ₖg = ∂ₖ(r²g) − 2xₖg`. -/
theorem exists_div_estimate {M : ℕ} (hM : 2 ≤ M) (N : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (φ : EuclideanPoint m → ℝ),
    ContDiff ℝ ∞ φ → ∀ x : EuclideanPoint m, x ≠ 0 → ∀ B : ℝ, 0 ≤ B →
      (∀ L : List (Fin m), L.length ≤ M - 2 →
        |coordDerivList L (fun y => rSq y * φ y) x| ≤ B * ‖x‖ ^ (M - L.length)) →
      ∀ J : List (Fin m), J.length < N → J.length ≤ M - 2 →
        |coordDerivList J φ x| ≤ c * B * ‖x‖ ^ (M - 2 - J.length) := by
  induction N with
  | zero => exact ⟨0, le_rfl, fun _ _ _ _ _ _ _ J hJ => absurd hJ (Nat.not_lt_zero _)⟩
  | succ N ihN =>
    obtain ⟨c, hc0, hc⟩ := ihN
    by_cases hNM : N ≤ M - 2
    swap
    · exact ⟨c, hc0, fun φ hφ x hx B hB hyp J hJ hJM =>
        hc φ hφ x hx B hB hyp J (by omega) hJM⟩
    have aux : ∀ i : ℕ, ∃ a : ℝ, 0 ≤ a ∧ ∀ (φ : EuclideanPoint m → ℝ), ContDiff ℝ ∞ φ →
        ∀ x : EuclideanPoint m, x ≠ 0 → ∀ B : ℝ, 0 ≤ B →
        (∀ L : List (Fin m), L.length ≤ M - 2 →
          |coordDerivList L (fun y => rSq y * φ y) x| ≤ B * ‖x‖ ^ (M - L.length)) →
        ∀ I L : List (Fin m), I.length = i → I.length + L.length = N →
          |coordDerivList L (fun y => rSq y * coordDerivList I φ y) x| ≤
            a * B * ‖x‖ ^ (M - N) := by
      intro i
      induction i with
      | zero =>
        refine ⟨1, zero_le_one, fun φ hφ x hx B hB hyp I L hI hIL => ?_⟩
        rw [List.length_eq_zero_iff] at hI
        subst hI
        simp only [List.length_nil, zero_add] at hIL
        simpa [hIL] using hyp L (by omega)
      | succ i ihi =>
        obtain ⟨a, ha0, ha⟩ := ihi
        refine ⟨a + 2 * c + 2 * c * M, by positivity, fun φ hφ x hx B hB hyp I L hI hIL => ?_⟩
        obtain ⟨k, I', rfl⟩ : ∃ k I', I = k :: I' := by
          cases I with
          | nil => simp at hI
          | cons k I' => exact ⟨k, I', rfl⟩
        simp only [List.length_cons] at hI hIL
        have hg : ContDiff ℝ ∞ (coordDerivList I' φ) := contDiff_coordDerivList hφ I'
        have hA : ContDiff ℝ ∞ (fun y => rSq y * coordDerivList I' φ y) := contDiff_rSq.mul hg
        have hh : ContDiff ℝ ∞ (fun y => -2 * coordDerivList I' φ y) := contDiff_const.mul hg
        have hsplit : (fun y => rSq y * coordDerivList (k :: I') φ y) =
            fun y => coordDeriv k (fun y => rSq y * coordDerivList I' φ y) y +
              y k * (-2 * coordDerivList I' φ y) := by
          rw [coordDeriv_mul (f := rSq) (g := coordDerivList I' φ)
            (contDiff_rSq.differentiable (by simp)) (hg.differentiable (by simp)), coordDeriv_rSq]
          funext y
          simp only [coordDerivList_cons]
          ring
        rw [hsplit, coordDerivList_add (contDiff_coordDeriv hA k)
          ((contDiff_apply ℝ (fun _ => ℝ) k).mul hh)]
        obtain ⟨Ls, hLslen, hLs, heq⟩ := exists_coordDerivList_coord_mul k hh L
        rw [heq]
        have hcomm : coordDerivList L (coordDeriv k (fun y => rSq y * coordDerivList I' φ y)) =
            coordDerivList (L ++ [k]) (fun y => rSq y * coordDerivList I' φ y) := by
          rw [coordDerivList_append]; rfl
        rw [hcomm, coordDerivList_const_mul hg]
        have h1 := ha φ hφ x hx B hB hyp I' (L ++ [k]) (by omega) (by simp; omega)
        have hxn : 0 ≤ ‖x‖ := norm_nonneg x
        have h2 : |x k * (-2 * coordDerivList L (coordDerivList I' φ) x)| ≤
            2 * c * B * ‖x‖ ^ (M - N) := by
          rw [← coordDerivList_append]
          have := hc φ hφ x hx B hB hyp (L ++ I') (by simp; omega) (by simp; omega)
          rw [abs_mul, abs_mul, abs_neg, abs_two]
          calc |x k| * (2 * |coordDerivList (L ++ I') φ x|)
              ≤ ‖x‖ * (2 * (c * B * ‖x‖ ^ (M - 2 - (L ++ I').length))) := by
                gcongr
                exact abs_apply_le_norm x k
            _ = 2 * c * B * ‖x‖ ^ (M - N) := by
                rw [show M - N = M - 2 - (L ++ I').length + 1 by simp; omega, pow_succ]
                ring
        have h3 : |(Ls.map fun L' => coordDerivList L' (fun y => -2 * coordDerivList I' φ y) x).sum|
            ≤ 2 * c * M * B * ‖x‖ ^ (M - N) := by
          refine (abs_list_sum_le_mul Ls _ (b := 2 * c * B * ‖x‖ ^ (M - N)) fun L' hL' => ?_).trans
            ?_
          · have hl := hLs L' hL'
            rw [coordDerivList_const_mul hg, ← coordDerivList_append, abs_mul, abs_neg, abs_two]
            have := hc φ hφ x hx B hB hyp (L' ++ I') (by simp; omega) (by simp; omega)
            calc 2 * |coordDerivList (L' ++ I') φ x|
                ≤ 2 * (c * B * ‖x‖ ^ (M - 2 - (L' ++ I').length)) := by gcongr
              _ = 2 * c * B * ‖x‖ ^ (M - N) := by
                  rw [show M - 2 - (L' ++ I').length = M - N by simp; omega]
                  ring
          · calc (Ls.length : ℝ) * (2 * c * B * ‖x‖ ^ (M - N))
                ≤ M * (2 * c * B * ‖x‖ ^ (M - N)) := by
                  gcongr
                  exact_mod_cast hLslen.trans (by omega)
              _ = 2 * c * M * B * ‖x‖ ^ (M - N) := by ring
        calc |coordDerivList (L ++ [k]) (fun y => rSq y * coordDerivList I' φ y) x +
              (x k * (-2 * coordDerivList L (coordDerivList I' φ) x) +
                (Ls.map fun L' => coordDerivList L' (fun y => -2 * coordDerivList I' φ y) x).sum)|
            ≤ a * B * ‖x‖ ^ (M - N) + (2 * c * B * ‖x‖ ^ (M - N) +
                2 * c * M * B * ‖x‖ ^ (M - N)) :=
              (abs_add_le _ _).trans (add_le_add h1 ((abs_add_le _ _).trans (add_le_add h2 h3)))
          _ = (a + 2 * c + 2 * c * M) * B * ‖x‖ ^ (M - N) := by ring
    obtain ⟨a, ha0, ha⟩ := aux N
    refine ⟨max c a, le_max_of_le_left hc0, fun φ hφ x hx B hB hyp J hJ hJM => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hJ with hJ' | hJ'
    · exact (hc φ hφ x hx B hB hyp J hJ' hJM).trans (by gcongr; exact le_max_left _ _)
    · have h := ha φ hφ x hx B hB hyp J [] hJ' (by simp [hJ'])
      simp only [coordDerivList_nil, abs_mul] at h
      have hx0 : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hr : ‖x‖ ^ 2 ≤ |rSq x| := (norm_sq_le_rSq x).trans (le_abs_self _)
      have hpow : ‖x‖ ^ (M - N) = ‖x‖ ^ 2 * ‖x‖ ^ (M - 2 - J.length) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow] at h
      have h' : ‖x‖ ^ 2 * |coordDerivList J φ x| ≤
          ‖x‖ ^ 2 * (a * B * ‖x‖ ^ (M - 2 - J.length)) :=
        (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans (h.trans (le_of_eq (by ring)))
      refine (le_of_mul_le_mul_left h' (by positivity)).trans ?_
      gcongr
      exact le_max_right _ _

/-! ## Flat functions and jets at the origin -/

/-- **Taylor's estimate for a flat function, with its constant**: if `Dᵏf(0) = 0` for `k ≤ N`
and `‖D^{N+1}f‖ ≤ A` on `B̄(0, r)`, then `‖D^{N+1−i}f(x)‖ ≤ A‖x‖ⁱ` there. -/
theorem norm_iteratedFDeriv_le_of_flat_bound {f : EuclideanPoint m → ℝ} (hf : ContDiff ℝ ∞ f)
    {N : ℕ} (h0 : ∀ k ≤ N, iteratedFDeriv ℝ k f 0 = 0) {r A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ y ∈ closedBall (0 : EuclideanPoint m) r, ‖iteratedFDeriv ℝ (N + 1) f y‖ ≤ A) :
    ∀ i ≤ N + 1, ∀ x ∈ closedBall (0 : EuclideanPoint m) r,
      ‖iteratedFDeriv ℝ (N + 1 - i) f x‖ ≤ A * ‖x‖ ^ i := by
  intro i
  induction i with
  | zero => intro _ x hx; simpa using hA x hx
  | succ i ih =>
    intro hi x hx
    have hj1 : N + 1 - i = N - i + 1 := by omega
    have hj : N + 1 - (i + 1) = N - i := by omega
    rw [hj]
    set g := iteratedFDeriv ℝ (N - i) f
    have hg0 : g 0 = 0 := h0 (N - i) (by omega)
    have hdiff : ∀ y, DifferentiableAt ℝ g y := fun y =>
      (hf.differentiable_iteratedFDeriv (m := N - i)
        (WithTop.coe_lt_coe.2 (ENat.natCast_lt_top _))) y
    have hxr : ‖x‖ ≤ r := by simpa using hx
    have hbound : ∀ y ∈ closedBall (0 : EuclideanPoint m) ‖x‖,
        ‖fderiv ℝ g y‖ ≤ A * ‖x‖ ^ i := by
      intro y hy
      rw [norm_fderiv_iteratedFDeriv]
      have hyx : ‖y‖ ≤ ‖x‖ := by simpa using hy
      calc ‖iteratedFDeriv ℝ (N - i + 1) f y‖ ≤ A * ‖y‖ ^ i := by
            rw [← hj1]; exact ih (by omega) y (by simpa using hyx.trans hxr)
        _ ≤ A * ‖x‖ ^ i :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyx _) hA0
    have hmvt := (convex_closedBall (0 : EuclideanPoint m) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hdiff y) hbound (mem_closedBall_self (norm_nonneg _))
      (show x ∈ closedBall (0 : EuclideanPoint m) ‖x‖ by simp)
    rw [hg0, sub_zero, sub_zero] at hmvt
    calc ‖g x‖ ≤ A * ‖x‖ ^ i * ‖x‖ := hmvt
      _ = A * ‖x‖ ^ (i + 1) := by ring

private theorem abs_partialDeriv_le (f : EuclideanPoint m → ℝ) {k : ℕ} (I : Fin k → Fin m)
    (x : EuclideanPoint m) : |partialDeriv f I x| ≤ ‖iteratedFDeriv ℝ k f x‖ := by
  rw [partialDeriv, ← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ k f x).le_opNorm _).trans (le_of_eq ?_)
  simp [Pi.norm_single]

private theorem iteratedFDeriv_eq_zero_of_partialDeriv {f : EuclideanPoint m → ℝ} {k : ℕ}
    {x : EuclideanPoint m} (h : ∀ I : Fin k → Fin m, partialDeriv f I x = 0) :
    iteratedFDeriv ℝ k f x = 0 := by
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  refine Module.Basis.ext_multilinear (fun _ => Pi.basisFun ℝ (Fin m)) fun α => ?_
  simpa [partialDeriv] using h α

private theorem hasFDerivAt_rSq (y : EuclideanPoint m) :
    HasFDerivAt (rSq (m := m))
      (∑ k, (y k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k +
        y k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℝ) k)) y :=
  HasFDerivAt.fun_sum fun k _ => (hasFDerivAt_apply k y).mul (hasFDerivAt_apply k y)

/-- **`r²ψ` is flat to order `N + 2` when `ψ` is flat to order `N`.** -/
theorem iteratedFDeriv_rSq_mul_eq_zero {ψ : EuclideanPoint m → ℝ} (hψ : ContDiff ℝ ∞ ψ) {N : ℕ}
    (h0 : ∀ k ≤ N, iteratedFDeriv ℝ k ψ 0 = 0) :
    ∀ k ≤ N + 2, iteratedFDeriv ℝ k (fun y => rSq y * ψ y) 0 = 0 := by
  intro k hk
  rw [← norm_le_zero_iff]
  refine (norm_iteratedFDeriv_mul_le (n := k) contDiff_rSq hψ 0
    (by exact_mod_cast le_top)).trans (le_of_eq ?_)
  refine Finset.sum_eq_zero fun i hi => ?_
  rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | h2
  · simp [rSq]
  · rw [norm_iteratedFDeriv_one, (hasFDerivAt_rSq 0).fderiv]
    simp
  · rw [h0 (k - i) (by simp at hi; omega)]
    simp

/-- **The jet of order `N` at the origin**: the partial derivatives `∂^Iφ(0)`, `|I| ≤ N`. -/
def jetMap (N : ℕ) :
    𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ((Σ k : Fin (N + 1), (Fin k → Fin m)) → ℝ) where
  toFun φ p := partialDeriv φ p.2 0
  map_add' φ ψ := by
    funext p
    simp only [Pi.add_apply, partialDeriv]
    rw [show ⇑(φ + ψ) = ⇑φ + ⇑ψ from rfl, iteratedFDeriv_add_apply
      (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt
      (ψ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt]
    rfl
  map_smul' a φ := by
    funext p
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, partialDeriv]
    rw [show ⇑(a • φ) = a • ⇑φ from rfl, iteratedFDeriv_const_smul_apply
      (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt]
    rfl

private theorem jetMap_apply (N : ℕ) (φ : 𝓓(euclideanOpens m, ℝ))
    (p : Σ k : Fin (N + 1), (Fin k → Fin m)) : jetMap N φ p = partialDeriv φ p.2 0 := rfl

private theorem iteratedFDeriv_eq_zero_of_jetMap {N : ℕ} {φ : 𝓓(euclideanOpens m, ℝ)}
    (h : jetMap N φ = 0) : ∀ k ≤ N, iteratedFDeriv ℝ k φ 0 = 0 := fun k hk =>
  iteratedFDeriv_eq_zero_of_partialDeriv fun I => by
    simpa [jetMap_apply] using congrFun h ⟨⟨k, by omega⟩, I⟩

private theorem norm_jetMap_le {N : ℕ} {φ : 𝓓(euclideanOpens m, ℝ)} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ k ≤ N, ‖iteratedFDeriv ℝ k φ 0‖ ≤ A) : ‖jetMap N φ‖ ≤ A :=
  (pi_norm_le_iff_of_nonneg hA).2 fun p => by
    rw [jetMap_apply, Real.norm_eq_abs]
    exact (abs_partialDeriv_le _ _ _).trans (h p.1 (by omega))

/-- A continuous function with `|g(x)| ≤ K‖x‖ᵉ`, `e ≥ 1`, near the origin vanishes there. -/
private theorem eq_zero_of_abs_le_norm_pow (hm : 0 < m) {g : EuclideanPoint m → ℝ} (hg : Continuous g)
    {K : ℝ} {e : ℕ} (he : 1 ≤ e)
    (h : ∀ x : EuclideanPoint m, x ≠ 0 → ‖x‖ ≤ 1 → |g x| ≤ K * ‖x‖ ^ e) : g 0 = 0 := by
  by_contra hne
  set ε := |g 0| with hεdef
  have hε : 0 < ε := abs_pos.2 hne
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuous_iff.1 hg 0 (ε / 2) (by positivity)
  set v : EuclideanPoint m := Pi.single ⟨0, hm⟩ 1
  have hv : ‖v‖ = 1 := by simp [v, Pi.norm_single]
  set t : ℝ := min (δ / 2) (min 1 (ε / (2 * (|K| + 1))))
  have ht0 : 0 < t := lt_min (by positivity) (lt_min one_pos (by positivity))
  have hxt : ‖t • v‖ = t := by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg ht0.le]
  have ht1 : t ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hx0 : t • v ≠ 0 := by
    intro h0; have := congrArg norm h0; rw [hxt, norm_zero] at this; exact ht0.ne' this
  have h1 := h (t • v) hx0 (by rw [hxt]; exact ht1)
  have h2 : dist (g (t • v)) (g 0) < ε / 2 := hδg _ (by
    rw [dist_zero_right, hxt]; exact (min_le_left _ _).trans_lt (half_lt_self hδ))
  rw [Real.dist_eq] at h2
  have h3 : ε / 2 < |g (t • v)| := by
    have := abs_sub_abs_le_abs_sub (g 0) (g (t • v))
    rw [abs_sub_comm] at this
    linarith
  have h4 : K * ‖t • v‖ ^ e ≤ |K| * t := by
    rw [hxt]
    calc K * t ^ e ≤ |K| * t ^ e := mul_le_mul_of_nonneg_right (le_abs_self K) (by positivity)
      _ ≤ |K| * t := mul_le_mul_of_nonneg_left (pow_le_of_le_one ht0.le ht1 (by omega))
          (abs_nonneg K)
  have h5 : |K| * t ≤ ε / 2 := by
    have htε : t ≤ ε / (2 * (|K| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc |K| * t ≤ (|K| + 1) * (ε / (2 * (|K| + 1))) :=
          mul_le_mul (by linarith) htε ht0.le (by positivity)
      _ = ε / 2 := by field_simp
  linarith

/-- **The jet of `φ` of order `N` is determined by that of `r²φ` of order `N + 2`**: if
`r²φ` is flat to order `N + 2` at the origin, `φ` is flat to order `N` (`m ≥ 1`). -/
theorem jetMap_eq_zero_of_jetMap_testNormSqMul (hm : 0 < m) (N : ℕ) (φ : 𝓓(euclideanOpens m, ℝ))
    (h : jetMap (N + 2) (testNormSqMul m φ) = 0) : jetMap N φ = 0 := by
  have hfeq : ⇑(testNormSqMul m φ) = fun y => rSq y * φ y := by
    funext y
    change φ y * ∑ k, y k * y k = rSq y * φ y
    rw [rSq, mul_comm]
  have hf : ContDiff ℝ ∞ (fun y => rSq y * φ y) := contDiff_rSq.mul φ.contDiff
  have hflat := iteratedFDeriv_eq_zero_of_jetMap h
  rw [hfeq] at hflat
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : EuclideanPoint m) 1).exists_bound_of_continuousOn
    ((hf.continuous_iteratedFDeriv (m := N + 3)
      (by simp)).continuousOn)
  have hA0 : 0 ≤ max A 0 := le_max_right _ _
  have hfl := norm_iteratedFDeriv_le_of_flat_bound hf (N := N + 2) hflat hA0
    (fun y hy => (hA y hy).trans (le_max_left _ _))
  obtain ⟨c, hc0, hc⟩ := exists_div_estimate (m := m) (M := N + 3) (by omega) (N + 1)
  funext p
  rw [jetMap_apply, Pi.zero_apply, partialDeriv_eq_coordDerivList φ.contDiff]
  refine eq_zero_of_abs_le_norm_pow hm (contDiff_coordDerivList φ.contDiff _).continuous
    (K := c * max A 0) (e := N + 1 - (List.ofFn p.2).length) (by simp; omega) fun x hx hx1 => ?_
  have := hc φ φ.contDiff x hx (max A 0) hA0 (fun L hL => by
      refine (abs_coordDerivList_le hf L x).trans ?_
      have := hfl (N + 3 - L.length) (by omega) x (by simpa using hx1)
      rwa [show N + 2 + 1 - (N + 3 - L.length) = L.length by omega] at this)
    (List.ofFn p.2) (by simp; omega) (by simp)
  rwa [show N + 3 - 2 - (List.ofFn p.2).length = N + 1 - (List.ofFn p.2).length by omega] at this

/-! ## The order of a distribution on a ball, and the bump -/

/-- **Finite order on a ball**: a continuous `T` is bounded on the test functions supported in
`B̄(0, ρ)` by `C` times a bound of their derivatives of order `≤ N`. -/
theorem exists_order_bound (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) (hT : Continuous T) (ρ : ℝ) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (θ : 𝓓(euclideanOpens m, ℝ)) (a : ℝ), 0 ≤ a →
      tsupport θ ⊆ closedBall 0 ρ → (∀ i ≤ N, ∀ y, ‖iteratedFDeriv ℝ i θ y‖ ≤ a) →
        |T θ| ≤ C * a := by
  let K : Compacts (EuclideanPoint m) := ⟨closedBall 0 ρ, isCompact_closedBall 0 ρ⟩
  have hK : (K : Set (EuclideanPoint m)) ⊆ (euclideanOpens m : Set (EuclideanPoint m)) :=
    fun _ _ => trivial
  let T' : 𝓓_{K}(EuclideanPoint m, ℝ) →ₗ[ℝ] ℝ :=
    T ∘ₗ (TestFunction.ofSupportedInCLM ℝ hK).toLinearMap
  let q : Seminorm ℝ 𝓓_{K}(EuclideanPoint m, ℝ) := (normSeminorm ℝ ℝ).comp T'
  have hq : Continuous q :=
    continuous_norm.comp (hT.comp (TestFunction.continuous_ofSupportedIn hK))
  obtain ⟨s, C, -, hqC⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ (EuclideanPoint m) ℝ ⊤ K) q hq
  refine ⟨s.sup id, C, C.2, fun θ a ha hθ hderiv => ?_⟩
  let θK : 𝓓_{K}(EuclideanPoint m, ℝ) :=
    ContDiffMapSupportedIn.of_support_subset θ.contDiff ((subset_tsupport _).trans hθ)
  have hθK : TestFunction.ofSupportedIn hK θK = θ := by ext; rfl
  have hsup : (s.sup (ContDiffMapSupportedIn.seminorm ℝ (EuclideanPoint m) ℝ ⊤ K)) θK ≤ a := by
    refine Seminorm.finset_sup_apply_le ha fun k hk => ?_
    rw [ContDiffMapSupportedIn.seminorm_top_le_iff ℝ ha]
    intro x _
    exact hderiv k (Finset.le_sup (f := id) hk) x
  calc |T θ| = q θK := by rw [← hθK]; rfl
    _ ≤ (C • s.sup (ContDiffMapSupportedIn.seminorm ℝ (EuclideanPoint m) ℝ ⊤ K)) θK := hqC θK
    _ ≤ C * a := by
        rw [smul_apply, NNReal.smul_def, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left hsup C.2

variable (m) in
/-- Multiplication by the bump `χ`, `1` on `B̄(0, 1)` and supported in `B̄(0, 2)`. -/
def bumpMul : 𝓓(euclideanOpens m, ℝ) →L[ℝ] 𝓓(euclideanOpens m, ℝ) :=
  TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) (originBump m).contDiff

-- Used downstream by brackxm/clifford-division-by-x-work; keep public.
theorem coe_bumpMul (θ : 𝓓(euclideanOpens m, ℝ)) :
    ⇑(bumpMul m θ) = fun y => θ y * originBump m y := by
  funext y
  rfl

private theorem tsupport_originBump : tsupport (originBump m) = closedBall 0 2 :=
  (originBump m).tsupport_eq

/-- **`T(χθ)` is bounded by the derivatives of `θ` of order `≤ N` on `B̄(0, 2)`.** -/
theorem exists_bumpMul_bound (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) (hT : Continuous T) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (θ : 𝓓(euclideanOpens m, ℝ)) (b : ℝ), 0 ≤ b →
      (∀ l ≤ N, ∀ y ∈ closedBall (0 : EuclideanPoint m) 2, ‖iteratedFDeriv ℝ l θ y‖ ≤ b) →
        |T (bumpMul m θ)| ≤ C * b := by
  obtain ⟨N, C₀, hC₀, hT'⟩ := exists_order_bound T hT 2
  have hM : ∀ i : ℕ, ∃ M, ∀ y, ‖iteratedFDeriv ℝ i (originBump m) y‖ ≤ M := fun i =>
    ((originBump m).contDiff.continuous_iteratedFDeriv (m := i)
      (by exact_mod_cast le_top)).bounded_above_of_compact_support
      ((originBump m).hasCompactSupport.iteratedFDeriv i)
  choose M hM using hM
  set Mt := ∑ i ∈ Finset.range (N + 1), |M i|
  have hMt0 : 0 ≤ Mt := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hMt : ∀ i ≤ N, ∀ y, ‖iteratedFDeriv ℝ i (originBump m) y‖ ≤ Mt := fun i hi y =>
    (hM i y).trans ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |M i|)
      (fun j _ => abs_nonneg _) (Finset.mem_range.2 (by omega))))
  refine ⟨N, C₀ * (2 ^ N * Mt), by positivity, fun θ b hb hθ => ?_⟩
  have h := hT' (bumpMul m θ) (2 ^ N * (b * Mt)) (by positivity) (by
      rw [coe_bumpMul, ← tsupport_originBump]
      exact tsupport_mul_subset_right) (fun i hi y => ?_)
  · calc |T (bumpMul m θ)| ≤ C₀ * (2 ^ N * (b * Mt)) := h
      _ = C₀ * (2 ^ N * Mt) * b := by ring
  · rw [coe_bumpMul]
    refine (norm_iteratedFDeriv_mul_le (n := i) θ.contDiff (originBump m).contDiff y
      (by exact_mod_cast le_top)).trans ?_
    have hterm : ∀ l ∈ Finset.range (i + 1), (i.choose l : ℝ) * ‖iteratedFDeriv ℝ l θ y‖ *
        ‖iteratedFDeriv ℝ (i - l) (originBump m) y‖ ≤ (i.choose l : ℝ) * (b * Mt) := by
      intro l hl
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      by_cases hy : y ∈ closedBall (0 : EuclideanPoint m) 2
      · exact mul_le_mul (hθ l (by simp at hl; omega) y hy) (hMt (i - l) (by omega) y)
          (norm_nonneg _) hb
      · have h0 : iteratedFDeriv ℝ (i - l) (originBump m) y = 0 :=
          image_eq_zero_of_notMem_tsupport fun h' =>
            hy (tsupport_originBump (m := m) ▸ tsupport_iteratedFDeriv_subset (i - l) h')
        rw [h0, norm_zero, mul_zero]
        positivity
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    push_cast
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (by positivity)

/-! ## The estimate behind the division -/

/-- `ψ ↦ Dᵏψ(y)` as a linear map on test functions. -/
private def iterDerivAt (k : ℕ) (y : EuclideanPoint m) :
    𝓓(euclideanOpens m, ℝ) →ₗ[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin k => EuclideanPoint m) ℝ where
  toFun ψ := iteratedFDeriv ℝ k ψ y
  map_add' φ ψ := by
    rw [show ⇑(φ + ψ) = ⇑φ + ⇑ψ from rfl, iteratedFDeriv_add_apply
      (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt
      (ψ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt]
  map_smul' a φ := by
    rw [show ⇑(a • φ) = a • ⇑φ from rfl, iteratedFDeriv_const_smul_apply
      (φ.contDiff.of_le (by exact_mod_cast le_top)).contDiffAt]
    rfl

private theorem iterDerivAt_apply (k : ℕ) (y : EuclideanPoint m) (ψ : 𝓓(euclideanOpens m, ℝ)) :
    iterDerivAt k y ψ = iteratedFDeriv ℝ k ψ y := rfl

-- Used downstream by brackxm/clifford-division-by-x-work; keep public.
theorem coe_testNormSqMul_eq (φ : 𝓓(euclideanOpens m, ℝ)) :
    ⇑(testNormSqMul m φ) = fun y => rSq y * φ y := by
  funext y
  change φ y * ∑ k, y k * y k = rSq y * φ y
  rw [rSq, mul_comm]

/-- **The key estimate** (`m ≥ 1`): `|T(χφ)| ≤ CA` whenever the derivatives of `r²φ` of order
`≤ M` are bounded by `A` on `B̄(0, 2)`.  The jet of `φ` of order `N` is a linear function of that
of `r²φ` (`jetMap_eq_zero_of_jetMap_testNormSqMul`); subtracting a finite combination of test
functions with the same jet leaves a flat `R`, and the division estimate bounds the derivatives of
`R` by those of `r²R`. -/
theorem exists_bumpMul_bound_normSq (hm : 0 < m) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ)
    (hT : Continuous T) :
    ∃ (M : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (φ : 𝓓(euclideanOpens m, ℝ)) (A : ℝ), 0 ≤ A →
      (∀ i ≤ M, ∀ y ∈ closedBall (0 : EuclideanPoint m) 2,
        ‖iteratedFDeriv ℝ i (testNormSqMul m φ) y‖ ≤ A) →
        |T (bumpMul m φ)| ≤ C * A := by
  classical
  obtain ⟨N, C₁, hC₁, hb⟩ := exists_bumpMul_bound T hT
  -- the jet of `φ` through that of `r²φ`
  let J := jetMap (m := m) N
  let J2 := jetMap (m := m) (N + 2) ∘ₗ (testNormSqMul m).toLinearMap
  have hker : LinearMap.ker J2 ≤ LinearMap.ker J := fun φ hφ =>
    jetMap_eq_zero_of_jetMap_testNormSqMul hm N φ hφ
  let g := (LinearMap.ker J2).liftQ J hker ∘ₗ J2.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L, hL⟩ := LinearMap.exists_extend g
  have hJL : ∀ φ, J φ = L (J2 φ) := fun φ => by
    have h1 := congrArg (fun f => f ⟨J2 φ, LinearMap.mem_range_self J2 φ⟩) hL
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1
    rw [h1]
    simp only [g, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply]
  set cL := ‖LinearMap.toContinuousLinearMap L‖
  have hcL : ∀ φ, ‖J φ‖ ≤ cL * ‖J2 φ‖ := fun φ => by
    rw [hJL]; exact (LinearMap.toContinuousLinearMap L).le_opNorm _
  -- a section of the jet map
  let R := LinearMap.range J
  let bR := Module.finBasis ℝ R
  have hw : ∀ j, ∃ w : 𝓓(euclideanOpens m, ℝ), J w = bR j := fun j => (bR j).2
  choose w hw using hw
  let lam : Fin (Module.finrank ℝ R) → 𝓓(euclideanOpens m, ℝ) → ℝ :=
    fun j φ => bR.repr (J.rangeRestrict φ) j
  have hP : ∀ φ, J (∑ j, lam j φ • w j) = J φ := fun φ => by
    simp only [map_sum, map_smul, hw, lam]
    conv_rhs => rw [show J φ = ((J.rangeRestrict φ : R) : _) from rfl,
      ← bR.sum_repr (J.rangeRestrict φ)]
    rw [Submodule.coe_sum]
    simp only [Submodule.coe_smul]
  set cl := ∑ j, ‖LinearMap.toContinuousLinearMap (bR.coord j)‖
  have hcl0 : 0 ≤ cl := Finset.sum_nonneg fun _ _ => ContinuousLinearMap.opNorm_nonneg _
  have hlam : ∀ φ j, |lam j φ| ≤ cl * ‖J φ‖ := fun φ j => by
    have h1 := (LinearMap.toContinuousLinearMap (bR.coord j)).le_opNorm (J.rangeRestrict φ)
    rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Real.norm_eq_abs] at h1
    refine h1.trans (mul_le_mul ?_ (le_of_eq rfl) (norm_nonneg _) hcl0)
    exact Finset.single_le_sum (f := fun j => ‖LinearMap.toContinuousLinearMap (bR.coord j)‖)
      (fun _ _ => ContinuousLinearMap.opNorm_nonneg _) (Finset.mem_univ j)
  -- bounds for the section
  have hBw : ∀ j, ∃ B, ∀ y ∈ closedBall (0 : EuclideanPoint m) 2,
      ‖iteratedFDeriv ℝ (N + 3) (testNormSqMul m (w j)) y‖ ≤ B := fun j =>
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (((testNormSqMul m (w j)).contDiff.continuous_iteratedFDeriv (m := N + 3)
        (by simp))).continuousOn
  choose Bw hBw using hBw
  set BW := ∑ j, |Bw j|
  have hBW0 : 0 ≤ BW := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set Tw := ∑ j, |T (bumpMul m (w j))|
  have hTw0 : 0 ≤ Tw := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨c, hc0, hc⟩ := exists_div_estimate (m := m) (M := N + 3) (by omega) (N + 1)
  refine ⟨N + 3, cl * cL * Tw + C₁ * ((m + 1) ^ N * (c * (1 + cl * cL * BW) * 2 ^ (N + 1))),
    by positivity, fun φ A hA hφ => ?_⟩
  have hJ2 : ‖J2 φ‖ ≤ A := norm_jetMap_le hA fun k hk => hφ k (by omega) 0 (by simp)
  have hJ : ‖J φ‖ ≤ cL * A := (hcL φ).trans (mul_le_mul_of_nonneg_left hJ2 (norm_nonneg _))
  have hlamA : ∀ j, |lam j φ| ≤ cl * cL * A := fun j =>
    (hlam φ j).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hJ hcl0)
  set P := ∑ j, lam j φ • w j
  set Rφ := φ - P
  have hJR : jetMap N Rφ = 0 := by
    change J (φ - P) = 0
    rw [map_sub, hP, sub_self]
  -- the part `χP`
  have hTP : |T (bumpMul m P)| ≤ cl * cL * Tw * A := by
    rw [map_sum]
    simp only [map_smul, map_sum, smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ j, |lam j φ * T (bumpMul m (w j))|
        ≤ ∑ j, cl * cL * A * |T (bumpMul m (w j))| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hlamA j) (abs_nonneg _)
      _ = cl * cL * Tw * A := by rw [← Finset.mul_sum]; ring
  -- the flat part `R`
  set A' := (1 + cl * cL * BW) * A
  have hA'0 : 0 ≤ A' := by positivity
  have hRtop : ∀ y ∈ closedBall (0 : EuclideanPoint m) 2,
      ‖iteratedFDeriv ℝ (N + 3) (fun y => rSq y * Rφ y) y‖ ≤ A' := by
    intro y hy
    rw [← coe_testNormSqMul_eq, ← iterDerivAt_apply]
    simp only [Rφ, P, map_sub, map_sum, map_smul]
    rw [iterDerivAt_apply]
    refine (norm_sub_le _ _).trans ?_
    calc ‖iteratedFDeriv ℝ (N + 3) (testNormSqMul m φ) y‖ +
          ‖∑ j, lam j φ • iterDerivAt (N + 3) y (testNormSqMul m (w j))‖
        ≤ A + ∑ j, cl * cL * A * |Bw j| := by
          refine add_le_add (hφ (N + 3) le_rfl y hy) ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun j _ => ?_))
          rw [norm_smul, Real.norm_eq_abs, iterDerivAt_apply]
          exact mul_le_mul (hlamA j) ((hBw j y hy).trans (le_abs_self _)) (norm_nonneg _)
            (by positivity)
      _ = A' := by rw [← Finset.mul_sum]; ring
  have hRflat := iteratedFDeriv_rSq_mul_eq_zero Rφ.contDiff (iteratedFDeriv_eq_zero_of_jetMap hJR)
  have hfl := norm_iteratedFDeriv_le_of_flat_bound (contDiff_rSq.mul Rφ.contDiff) hRflat hA'0
    hRtop
  have hpart : ∀ l ≤ N, ∀ (I : Fin l → Fin m), ∀ y ∈ closedBall (0 : EuclideanPoint m) 2,
      |partialDeriv Rφ I y| ≤ c * A' * 2 ^ (N + 1) := by
    intro l hl I y hy
    by_cases hy0 : y = 0
    · subst hy0
      have := congrFun hJR ⟨⟨l, by omega⟩, I⟩
      rw [jetMap_apply, Pi.zero_apply] at this
      rw [this, abs_zero]
      positivity
    · rw [partialDeriv_eq_coordDerivList Rφ.contDiff]
      have hy2 : ‖y‖ ≤ 2 := by simpa using hy
      have h := hc Rφ Rφ.contDiff y hy0 A' hA'0 (fun L hL => by
          refine (abs_coordDerivList_le (contDiff_rSq.mul Rφ.contDiff) L y).trans ?_
          have := hfl (N + 3 - L.length) (by omega) y hy
          rwa [show N + 2 + 1 - (N + 3 - L.length) = L.length by omega] at this)
        (List.ofFn I) (by simp; omega) (by simp; omega)
      refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc ‖y‖ ^ (N + 3 - 2 - (List.ofFn I).length) ≤ 2 ^ (N + 3 - 2 - (List.ofFn I).length) :=
            pow_le_pow_left₀ (norm_nonneg _) hy2 _
        _ ≤ 2 ^ (N + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hTR : |T (bumpMul m Rφ)| ≤ C₁ * ((m + 1) ^ N * (c * A' * 2 ^ (N + 1))) := by
    refine hb Rφ _ (by positivity) fun l hl y hy => ?_
    refine (multilinear_norm_le_sum_abs_apply_single _).trans ?_
    calc ∑ I : Fin l → Fin m, |iteratedFDeriv ℝ l Rφ y (fun k => Pi.single (I k) 1)|
        ≤ ∑ _I : Fin l → Fin m, c * A' * 2 ^ (N + 1) :=
          Finset.sum_le_sum fun I _ => hpart l hl I y hy
      _ = (m : ℝ) ^ l * (c * A' * 2 ^ (N + 1)) := by simp
      _ ≤ (m + 1 : ℝ) ^ N * (c * A' * 2 ^ (N + 1)) :=
          mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (Nat.cast_nonneg m) (by linarith) l).trans
            (pow_le_pow_right₀ (by linarith) hl)) (by positivity)
  have hsplit : bumpMul m φ = bumpMul m P + bumpMul m Rφ := by
    rw [← map_add]; simp [Rφ]
  rw [hsplit, map_add]
  refine (abs_add_le _ _).trans ?_
  calc |T (bumpMul m P)| + |T (bumpMul m Rφ)|
      ≤ cl * cL * Tw * A + C₁ * ((m + 1) ^ N * (c * A' * 2 ^ (N + 1))) := add_le_add hTP hTR
    _ = (cl * cL * Tw + C₁ * ((m + 1) ^ N * (c * (1 + cl * cL * BW) * 2 ^ (N + 1)))) * A := by
        simp only [A']; ring

/-! ## Division by `r²` -/

/-- **Multiplication by `r²` is injective on test functions** (`m ≥ 1`): `r²φ = 0` forces `φ = 0`
off the origin, and at the origin by continuity. -/
theorem testNormSqMul_injective (hm : 0 < m) : Function.Injective (testNormSqMul m) := by
  intro φ ψ h
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hon : Set.EqOn (⇑φ) (⇑ψ) {0}ᶜ := by
    intro y hy
    have hq : ∑ k, y k * y k ≠ 0 := fun h0 => hy ((sum_mul_self_eq_zero_iff y).1 h0)
    have h1 := congrArg (fun χ : 𝓓(euclideanOpens m, ℝ) => χ y) h
    change φ y * ∑ k, y k * y k = ψ y * ∑ k, y k * y k at h1
    exact mul_right_cancel₀ hq h1
  have := Continuous.ext_on (dense_compl_singleton (0 : EuclideanPoint m))
    φ.contDiff.continuous ψ.contDiff.continuous hon
  exact DFunLike.coe_injective this

/-- `sup_{|y| ≤ 2} ‖Dⁱψ(y)‖`. -/
private def supD (i : ℕ) (ψ : 𝓓(euclideanOpens m, ℝ)) : ℝ :=
  ⨆ y : closedBall (0 : EuclideanPoint m) 2, ‖iteratedFDeriv ℝ i ψ y‖

instance : Nonempty (closedBall (0 : EuclideanPoint m) 2) := ⟨⟨0, by simp⟩⟩

private theorem bddAbove_supD (i : ℕ) (ψ : 𝓓(euclideanOpens m, ℝ)) :
    BddAbove (Set.range fun y : closedBall (0 : EuclideanPoint m) 2 =>
      ‖iteratedFDeriv ℝ i ψ y‖) := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : EuclideanPoint m) 2).exists_bound_of_continuousOn
    ((ψ.contDiff.continuous_iteratedFDeriv (m := i) (by exact_mod_cast le_top)).continuousOn)
  exact ⟨B, by rintro _ ⟨y, rfl⟩; exact hB y y.2⟩

private theorem le_supD {i : ℕ} (ψ : 𝓓(euclideanOpens m, ℝ)) {y : EuclideanPoint m}
    (hy : y ∈ closedBall (0 : EuclideanPoint m) 2) : ‖iteratedFDeriv ℝ i ψ y‖ ≤ supD i ψ :=
  le_ciSup (bddAbove_supD i ψ) ⟨y, hy⟩

private theorem supD_le {i : ℕ} {ψ : 𝓓(euclideanOpens m, ℝ)} {a : ℝ}
    (h : ∀ y ∈ closedBall (0 : EuclideanPoint m) 2, ‖iteratedFDeriv ℝ i ψ y‖ ≤ a) :
    supD i ψ ≤ a :=
  ciSup_le fun y => h y y.2

private theorem supD_add_le (i : ℕ) (ψ ψ' : 𝓓(euclideanOpens m, ℝ)) :
    supD i (ψ + ψ') ≤ supD i ψ + supD i ψ' := supD_le fun y hy => by
  rw [← iterDerivAt_apply, map_add]
  exact (norm_add_le _ _).trans (add_le_add (le_supD ψ hy) (le_supD ψ' hy))

private theorem supD_smul (i : ℕ) {c : ℝ} (hc : 0 ≤ c) (ψ : 𝓓(euclideanOpens m, ℝ)) :
    supD i (c • ψ) = c * supD i ψ := by
  rw [supD, supD, Real.mul_iSup_of_nonneg hc]
  congr 1
  funext y
  rw [← iterDerivAt_apply, map_smul, norm_smul, Real.norm_of_nonneg hc]
  rfl

private theorem supD_neg (i : ℕ) (ψ : 𝓓(euclideanOpens m, ℝ)) : supD i (-ψ) = supD i ψ := by
  rw [supD, supD]
  congr 1
  funext y
  rw [← iterDerivAt_apply, map_neg, norm_neg]
  rfl

/-- `(1 − χ)/r²`, smooth since `χ = 1` near the origin. -/
def gCut (y : EuclideanPoint m) : ℝ := (1 - originBump m y) / rSq y

theorem contDiff_gCut : ContDiff ℝ ∞ (gCut (m := m)) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ ball (0 : EuclideanPoint m) 1
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz
    simp [gCut, (originBump m).one_of_mem_closedBall (ball_subset_closedBall hz)]
  · have hy0 : rSq y ≠ 0 := fun h => hy (by
      rw [(sum_mul_self_eq_zero_iff y).1 h]; simp)
    exact (contDiffAt_const.sub (originBump m).contDiff.contDiffAt).div
      contDiff_rSq.contDiffAt hy0

variable (m) in
/-- Multiplication by `(1 − χ)/r²`. -/
def gCutMul : 𝓓(euclideanOpens m, ℝ) →L[ℝ] 𝓓(euclideanOpens m, ℝ) :=
  TestFunction.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℝ) contDiff_gCut

/-- **`φ = χφ + ((1 − χ)/r²)(r²φ)`**. -/
theorem bumpMul_add_gCutMul (φ : 𝓓(euclideanOpens m, ℝ)) :
    bumpMul m φ + gCutMul m (testNormSqMul m φ) = φ := by
  ext y
  change φ y * originBump m y + (φ y * ∑ k, y k * y k) * gCut y = φ y
  by_cases hy : y = 0
  · subst hy
    simp [originBump_zero]
  · have hq : ∑ k, y k * y k ≠ 0 := fun h0 => hy ((sum_mul_self_eq_zero_iff y).1 h0)
    rw [gCut, rSq, show (φ y * ∑ k, y k * y k) * ((1 - originBump m y) / ∑ k, y k * y k) =
      φ y * (1 - originBump m y) by
        rw [mul_div_assoc', mul_right_comm, mul_div_assoc, div_self hq, mul_one]]
    ring

/-- **Division by `r²`** (`m ≥ 1`): every continuous real distribution `T` on `ℝ^m` is `r²U` for
a continuous `U`: `⟨U, r²φ⟩ = ⟨T, φ⟩`.  The functional `r²φ ↦ ⟨T, φ⟩` on the multiples of `r²`
is dominated by `C ∑_{i ≤ M} sup_{|y| ≤ 2}‖Dⁱψ(y)‖ + |⟨T, ((1 − χ)/r²)ψ⟩|`
(`exists_bumpMul_bound_normSq`, `bumpMul_add_gCutMul`), and Hahn–Banach extends it under that
bound, which is continuous on every `𝓓_K`. -/
theorem exists_continuous_comp_testNormSqMul_eq (hm : 0 < m)
    (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) (hT : Continuous T) :
    ∃ U : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ, Continuous U ∧
      ∀ φ, U (testNormSqMul m φ) = T φ := by
  classical
  obtain ⟨M, C, hC, hML⟩ := exists_bumpMul_bound_normSq hm T hT
  let Nf : 𝓓(euclideanOpens m, ℝ) → ℝ := fun ψ =>
    C * ∑ i ∈ Finset.range (M + 1), supD i ψ + |T (gCutMul m ψ)|
  have hsupD0 : ∀ i ψ, 0 ≤ supD (m := m) i ψ := fun i ψ =>
    (norm_nonneg _).trans (le_supD (i := i) ψ (y := 0) (by simp))
  have N_hom : ∀ c : ℝ, 0 < c → ∀ x, Nf (c • x) = c * Nf x := by
    intro c hc x
    simp only [Nf, supD_smul _ hc.le, map_smul, smul_eq_mul, abs_mul, abs_of_pos hc,
      ← Finset.mul_sum]
    ring
  have N_add : ∀ x y, Nf (x + y) ≤ Nf x + Nf y := by
    intro x y
    simp only [Nf, map_add]
    have h1 : ∑ i ∈ Finset.range (M + 1), supD i (x + y) ≤
        ∑ i ∈ Finset.range (M + 1), supD i x + ∑ i ∈ Finset.range (M + 1), supD i y := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => supD_add_le i x y
    have h2 := abs_add_le (T (gCutMul m x)) (T (gCutMul m y))
    nlinarith
  have hinj : Function.Injective (testNormSqMul m).toLinearMap := testNormSqMul_injective hm
  let e := LinearEquiv.ofInjective _ hinj
  let f : 𝓓(euclideanOpens m, ℝ) →ₗ.[ℝ] ℝ :=
    ⟨LinearMap.range (testNormSqMul m).toLinearMap, T ∘ₗ e.symm.toLinearMap⟩
  have hfx : ∀ φ (h : testNormSqMul m φ ∈ f.domain), f ⟨testNormSqMul m φ, h⟩ = T φ := by
    intro φ h
    have : e.symm ⟨testNormSqMul m φ, h⟩ = φ := e.symm_apply_eq.2 (Subtype.ext rfl)
    change T (e.symm ⟨testNormSqMul m φ, h⟩) = T φ
    rw [this]
  have hbound : ∀ φ, T φ ≤ Nf (testNormSqMul m φ) := by
    intro φ
    have hA0 : 0 ≤ ∑ i ∈ Finset.range (M + 1), supD i (testNormSqMul m φ) :=
      Finset.sum_nonneg fun i _ => hsupD0 i _
    have h1 := hML φ _ hA0 fun i hi y hy => (le_supD _ hy).trans
      (Finset.single_le_sum (f := fun i => supD i (testNormSqMul m φ))
        (fun j _ => hsupD0 j _) (Finset.mem_range.2 (by omega)))
    conv_lhs => rw [← bumpMul_add_gCutMul φ]
    rw [map_add]
    exact (le_abs_self _).trans ((abs_add_le _ _).trans (add_le_add h1 le_rfl))
  have hf : ∀ x : f.domain, f x ≤ Nf x := by
    rintro ⟨x, φ, rfl⟩
    exact (le_of_eq (hfx φ _)).trans (hbound φ)
  obtain ⟨U, hUf, hUN⟩ := exists_extension_of_le_sublinear f Nf N_hom N_add hf
  refine ⟨U, ?_, fun φ => ?_⟩
  · refine (TestFunction.continuous_iff_continuous_comp U).2 fun K hK => ?_
    let U' := U ∘ₗ (TestFunction.ofSupportedInCLM ℝ hK).toLinearMap
    let p := ContDiffMapSupportedIn.seminorm ℝ (EuclideanPoint m) ℝ ⊤ K
    let q : Seminorm ℝ 𝓓_{K}(EuclideanPoint m, ℝ) := (normSeminorm ℝ ℝ).comp
      (T ∘ₗ (gCutMul m).toLinearMap ∘ₗ (TestFunction.ofSupportedInCLM ℝ hK).toLinearMap)
    have hq : Continuous q := continuous_norm.comp ((hT.comp (gCutMul m).continuous).comp
      (TestFunction.continuous_ofSupportedIn hK))
    obtain ⟨s₂, C₂, -, hqC⟩ := Seminorm.bound_of_continuous
      (ContDiffMapSupportedIn.withSeminorms ℝ (EuclideanPoint m) ℝ ⊤ K) q hq
    let s := Finset.range (M + 1) ∪ s₂
    refine WithSeminorms.continuous_real_rng
      (ContDiffMapSupportedIn.withSeminorms ℝ (EuclideanPoint m) ℝ ⊤ K) U'
      ⟨s, (C * (M + 1) + C₂).toNNReal, fun θ => ?_⟩
    have hsup : ∀ i ∈ Finset.range (M + 1),
        supD i (TestFunction.ofSupportedIn hK θ) ≤ (s.sup p) θ := fun i hi =>
      supD_le fun y _ => le_trans (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℝ)
        (Seminorm.le_finset_sup_apply (Finset.mem_union_left _ hi))
    have hq' : q θ ≤ C₂ * (s.sup p) θ := by
      refine (hqC θ).trans ?_
      rw [smul_apply, NNReal.smul_def, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        ((Finset.sup_mono Finset.subset_union_right : s₂.sup p ≤ s.sup p) θ) C₂.2
    have hS0 : 0 ≤ (s.sup p) θ := apply_nonneg _ _
    calc U' θ = U (TestFunction.ofSupportedIn hK θ) := rfl
      _ ≤ Nf (TestFunction.ofSupportedIn hK θ) := hUN _
      _ ≤ C * ((M + 1) * (s.sup p) θ) + C₂ * (s.sup p) θ := by
          refine add_le_add (mul_le_mul_of_nonneg_left ?_ hC) hq'
          calc ∑ i ∈ Finset.range (M + 1), supD i (TestFunction.ofSupportedIn hK θ)
              ≤ ∑ _i ∈ Finset.range (M + 1), (s.sup p) θ := Finset.sum_le_sum hsup
            _ = (M + 1) * (s.sup p) θ := by simp
      _ = (((C * (M + 1) + C₂).toNNReal • s.sup p) θ) := by
          rw [smul_apply, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (by positivity)]
          ring
  · have hmem : testNormSqMul m φ ∈ f.domain := by exact ⟨φ, rfl⟩
    exact (hUf ⟨testNormSqMul m φ, hmem⟩).trans (hfx φ hmem)

end ClassicalAnalysis
