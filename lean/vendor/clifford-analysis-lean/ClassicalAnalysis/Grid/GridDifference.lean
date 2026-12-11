/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Topology.Instances.Int

/-!
# Differences, Laplacians and summation by parts on the grid `ℤᵐ`

Functions on the grid `ℤᵐ` (`Fin m → ℤ`) with values in an additive group, the setting of
[BDeSSV09, §§2–4]. Here:

* `gridFwd`, `gridBwd` — **the forward and backward differences**
  `Δⱼ⁺[f](x) = f(x + eⱼ) − f(x)`, `Δⱼ⁻[f](x) = f(x) − f(x − eⱼ)`, `eⱼ = gridUnit j`; they
  commute (`gridFwd_comm`, `gridBwd_comm`, `gridFwd_gridBwd_comm`); `gridFwd_mul`,
  `gridBwd_mul` — **Leibniz's rule** `Δⱼ^±[fg] = Δⱼ^±[f] g + f Δⱼ^±[g] ± Δⱼ^±[f] Δⱼ^±[g]`;
* `gridStarLaplacian` — **the star Laplacian** `Δ*[f](x) = ∑ⱼ (f(x + eⱼ) + f(x − eⱼ)) − 2m f(x)`,
  `gridStarLaplacian_eq_sum_sub` — `Δ* = ∑ⱼ (Δⱼ⁺ − Δⱼ⁻)`, `gridStarLaplacian_eq_sum_fwd_bwd`,
  `gridStarLaplacian_eq_sum_bwd_fwd` — `Δ* = ∑ⱼ Δⱼ⁺Δⱼ⁻ = ∑ⱼ Δⱼ⁻Δⱼ⁺`;
* `gridCrossLaplacian` — **the cross Laplacian** `Δ̃ⱼₖ[f](x) = ∑_± f(x ± eⱼ ± eₖ) − 4f(x)`,
  `gridSecond_gridSecond` — `(Δⱼ⁺ − Δⱼ⁻)(Δₖ⁺ − Δₖ⁻) = Δ̃ⱼₖ − 2(Δⱼ⁺ − Δⱼ⁻) − 2(Δₖ⁺ − Δₖ⁻)`;
* `finsum_mul_gridFwd`, `finsum_mul_gridBwd` — **summation by parts**
  `∑ f Δⱼ^±[g] = −∑ Δⱼ^∓[f] g` when `f` or `g` has finite support; `support_stokes_finite`,
  `support_finite_of_gridDiff_indicator` — the finite supports used with it;
* `sum_sum_eq_diag_add_lt` — a double sum over `Fin m` split along the diagonal;
  `sum_Ioi_add_eq` — `∑ⱼ ∑_{k>j} (aⱼ + aₖ) = (m − 1) ∑ⱼ aⱼ`;
* `isBounded_iff_finite` — a set of `ℤᵐ` is bounded iff finite; `gridStar` — the `ℤᵐ`
  neighbourhood `{x, x ± eⱼ}`; `gridBoundaryPoint_iff` — a difference of the characteristic
  function `ψ_B` is nonzero at `x` iff the neighbourhood of `x` meets `B` and its complement;
  `exists_gridBoundaryPoint_notMem` — a nonempty bounded `B` has such a point outside `B`.

Clifford-free. See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Function Set

namespace ClassicalAnalysis

variable {m : ℕ}

/-! ## Double sums -/

/-- A double sum split along the diagonal:
`∑ⱼ ∑ₖ F j k = ∑ⱼ F j j + ∑ⱼ ∑_{k > j} (F j k + F k j)`. -/
theorem sum_sum_eq_diag_add_lt {M : Type*} [AddCommMonoid M] (F : Fin m → Fin m → M) :
    ∑ j, ∑ k, F j k = ∑ j, F j j + ∑ j, ∑ k ∈ Finset.Ioi j, (F j k + F k j) := by
  rw [Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag fun k j => F j k, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [Finset.compl_singleton, Finset.add_sum_erase _ _ (Finset.mem_univ j)]

/-- `∑ⱼ ∑_{k>j} (aⱼ + aₖ) = (m − 1) ∑ⱼ aⱼ`. -/
theorem sum_Ioi_add_eq {M : Type*} [AddCommMonoid M] (a : Fin m → M) :
    ∑ j, ∑ k ∈ Finset.Ioi j, (a j + a k) = (m - 1) • ∑ j, a j := by
  rw [Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag fun _ j => a j, ← Finset.sum_nsmul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_const, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]

/-! ## The differences -/

/-- The unit vector `eⱼ` of the grid `ℤᵐ`. -/
abbrev gridUnit (j : Fin m) : Fin m → ℤ := Pi.single j 1

section Differences

variable {M : Type*} [AddCommGroup M]

/-- **The forward difference** `Δⱼ⁺[f](x) = f(x + eⱼ) − f(x)` [BDeSSV09, §2, p. 3]. -/
def gridFwd (j : Fin m) (f : (Fin m → ℤ) → M) (x : Fin m → ℤ) : M :=
  f (x + gridUnit j) - f x

/-- **The backward difference** `Δⱼ⁻[f](x) = f(x) − f(x − eⱼ)` [BDeSSV09, §2, p. 3]. -/
def gridBwd (j : Fin m) (f : (Fin m → ℤ) → M) (x : Fin m → ℤ) : M :=
  f x - f (x - gridUnit j)

/-- Unfolding `Δⱼ⁺`. -/
theorem gridFwd_apply (j : Fin m) (f : (Fin m → ℤ) → M) (x : Fin m → ℤ) :
    gridFwd j f x = f (x + gridUnit j) - f x := rfl

/-- Unfolding `Δⱼ⁻`. -/
theorem gridBwd_apply (j : Fin m) (f : (Fin m → ℤ) → M) (x : Fin m → ℤ) :
    gridBwd j f x = f x - f (x - gridUnit j) := rfl

/-- The differences are additive in the function. -/
theorem gridFwd_add (j : Fin m) (f g : (Fin m → ℤ) → M) :
    gridFwd j (f + g) = gridFwd j f + gridFwd j g := by
  funext x; simp only [gridFwd, Pi.add_apply]; abel

/-- The differences are additive in the function. -/
theorem gridBwd_add (j : Fin m) (f g : (Fin m → ℤ) → M) :
    gridBwd j (f + g) = gridBwd j f + gridBwd j g := by
  funext x; simp only [gridBwd, Pi.add_apply]; abel

/-- The differences commute with translations. -/
theorem gridFwd_comp_add (j : Fin m) (f : (Fin m → ℤ) → M) (y : Fin m → ℤ) :
    gridFwd j (fun x => f (x + y)) = fun x => gridFwd j f (x + y) := by
  funext x; simp only [gridFwd, add_right_comm x]

/-- The differences commute with translations. -/
theorem gridBwd_comp_add (j : Fin m) (f : (Fin m → ℤ) → M) (y : Fin m → ℤ) :
    gridBwd j (fun x => f (x + y)) = fun x => gridBwd j f (x + y) := by
  funext x; simp only [gridBwd, sub_add_eq_add_sub]

/-- `Δⱼ⁻[f](x) = Δⱼ⁺[f](x − eⱼ)`. -/
theorem gridBwd_eq_gridFwd (j : Fin m) (f : (Fin m → ℤ) → M) (x : Fin m → ℤ) :
    gridBwd j f x = gridFwd j f (x - gridUnit j) := by
  simp [gridFwd, gridBwd]

/-- Forward differences commute. -/
theorem gridFwd_comm (j k : Fin m) (f : (Fin m → ℤ) → M) :
    gridFwd j (gridFwd k f) = gridFwd k (gridFwd j f) := by
  funext x
  simp only [gridFwd, add_right_comm x (gridUnit j) (gridUnit k)]
  abel

/-- Backward differences commute. -/
theorem gridBwd_comm (j k : Fin m) (f : (Fin m → ℤ) → M) :
    gridBwd j (gridBwd k f) = gridBwd k (gridBwd j f) := by
  funext x
  simp only [gridBwd, sub_right_comm x (gridUnit j) (gridUnit k)]
  abel

/-- A forward and a backward difference commute. -/
theorem gridFwd_gridBwd_comm (j k : Fin m) (f : (Fin m → ℤ) → M) :
    gridFwd j (gridBwd k f) = gridBwd k (gridFwd j f) := by
  funext x
  simp only [gridFwd, gridBwd, sub_add_eq_add_sub]
  abel

end Differences

/-! ## Leibniz's rule -/

section Leibniz

variable {R : Type*} [Ring R]

/-- **Leibniz's rule** for the forward difference [BDeSSV09, Lemma 4.1 (i), p. 8]:
`Δⱼ⁺[fg] = Δⱼ⁺[f] g + f Δⱼ⁺[g] + Δⱼ⁺[f] Δⱼ⁺[g]`. -/
theorem gridFwd_mul (j : Fin m) (f g : (Fin m → ℤ) → R) :
    gridFwd j (f * g) = gridFwd j f * g + f * gridFwd j g + gridFwd j f * gridFwd j g := by
  funext x; simp only [gridFwd, Pi.mul_apply, Pi.add_apply]; noncomm_ring

/-- **Leibniz's rule** for the backward difference [BDeSSV09, Lemma 4.1 (i), p. 8]:
`Δⱼ⁻[fg] = Δⱼ⁻[f] g + f Δⱼ⁻[g] − Δⱼ⁻[f] Δⱼ⁻[g]`. -/
theorem gridBwd_mul (j : Fin m) (f g : (Fin m → ℤ) → R) :
    gridBwd j (f * g) = gridBwd j f * g + f * gridBwd j g - gridBwd j f * gridBwd j g := by
  funext x; simp only [gridBwd, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; noncomm_ring

/-- `Δⱼ⁺` commutes with left multiplication by constants. -/
theorem gridFwd_sum_mul {ι : Type*} (s : Finset ι) (c : ι → R) (h : ι → (Fin m → ℤ) → R)
    (j : Fin m) (x : Fin m → ℤ) :
    gridFwd j (fun y => ∑ i ∈ s, c i * h i y) x = ∑ i ∈ s, c i * gridFwd j (h i) x := by
  simp only [gridFwd, mul_sub, Finset.sum_sub_distrib]

/-- `Δⱼ⁻` commutes with left multiplication by constants. -/
theorem gridBwd_sum_mul {ι : Type*} (s : Finset ι) (c : ι → R) (h : ι → (Fin m → ℤ) → R)
    (j : Fin m) (x : Fin m → ℤ) :
    gridBwd j (fun y => ∑ i ∈ s, c i * h i y) x = ∑ i ∈ s, c i * gridBwd j (h i) x := by
  simp only [gridBwd, mul_sub, Finset.sum_sub_distrib]

end Leibniz

/-! ## The star and cross Laplacians -/

section Laplacian

variable {M : Type*} [AddCommGroup M]

/-- **The star Laplacian** `Δ*[f](x) = ∑ⱼ (f(x + eⱼ) + f(x − eⱼ)) − 2m f(x)`
[BDeSSV09, §2, p. 3]. -/
def gridStarLaplacian (f : (Fin m → ℤ) → M) (x : Fin m → ℤ) : M :=
  ∑ j, (f (x + gridUnit j) + f (x - gridUnit j)) - (2 * m) • f x

/-- **The cross Laplacian** on the `(eⱼ, eₖ)` plane,
`Δ̃ⱼₖ[f](x) = f(x + eⱼ + eₖ) + f(x + eⱼ − eₖ) + f(x − eⱼ + eₖ) + f(x − eⱼ − eₖ) − 4f(x)`
[BDeSSV09, §2, p. 4]. -/
def gridCrossLaplacian (j k : Fin m) (f : (Fin m → ℤ) → M) (x : Fin m → ℤ) : M :=
  f (x + gridUnit j + gridUnit k) + f (x + gridUnit j - gridUnit k) +
    f (x - gridUnit j + gridUnit k) + f (x - gridUnit j - gridUnit k) - 4 • f x

/-- `Δ* = ∑ⱼ (Δⱼ⁺ − Δⱼ⁻)` [BDeSSV09, §2, p. 3]. -/
theorem gridStarLaplacian_eq_sum_sub (f : (Fin m → ℤ) → M) (x : Fin m → ℤ) :
    gridStarLaplacian f x = ∑ j, (gridFwd j f x - gridBwd j f x) := by
  simp only [gridStarLaplacian, gridFwd, gridBwd]
  rw [show (2 * m) • f x = ∑ _j : Fin m, (2 • f x) by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_smul, mul_comm]]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [two_nsmul]; abel

/-- `Δ* = ∑ⱼ Δⱼ⁺Δⱼ⁻` [BDeSSV09, §2, p. 3]. -/
theorem gridStarLaplacian_eq_sum_fwd_bwd (f : (Fin m → ℤ) → M) (x : Fin m → ℤ) :
    gridStarLaplacian f x = ∑ j, gridFwd j (gridBwd j f) x := by
  rw [gridStarLaplacian_eq_sum_sub]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [gridFwd, gridBwd, add_sub_cancel_right]

/-- `Δ* = ∑ⱼ Δⱼ⁻Δⱼ⁺` [BDeSSV09, §2, p. 3]. -/
theorem gridStarLaplacian_eq_sum_bwd_fwd (f : (Fin m → ℤ) → M) (x : Fin m → ℤ) :
    gridStarLaplacian f x = ∑ j, gridBwd j (gridFwd j f) x := by
  simp only [gridStarLaplacian_eq_sum_fwd_bwd, gridFwd_gridBwd_comm]

/-- The second difference `Δⱼ⁺ − Δⱼ⁻` is `f(x + eⱼ) − 2f(x) + f(x − eⱼ)`. -/
theorem gridFwd_sub_gridBwd (j : Fin m) (f : (Fin m → ℤ) → M) (x : Fin m → ℤ) :
    gridFwd j f x - gridBwd j f x = f (x + gridUnit j) + f (x - gridUnit j) - 2 • f x := by
  simp only [gridFwd, gridBwd, two_nsmul]; abel

/-- The product of two second differences in terms of the cross Laplacian:
`(Δⱼ⁺ − Δⱼ⁻)(Δₖ⁺ − Δₖ⁻) = Δ̃ⱼₖ − 2(Δⱼ⁺ − Δⱼ⁻) − 2(Δₖ⁺ − Δₖ⁻)`. -/
theorem gridSecond_gridSecond (j k : Fin m) (f : (Fin m → ℤ) → M) (x : Fin m → ℤ) :
    (gridFwd j (gridFwd k f) x - gridFwd j (gridBwd k f) x) -
        (gridBwd j (gridFwd k f) x - gridBwd j (gridBwd k f) x) =
      gridCrossLaplacian j k f x - 2 • (gridFwd j f x - gridBwd j f x) -
        2 • (gridFwd k f x - gridBwd k f x) := by
  simp only [gridFwd, gridBwd, gridCrossLaplacian, two_nsmul,
    show (4 : ℕ) = 2 + 2 from rfl, add_nsmul, sub_add_eq_add_sub, sub_sub]
  abel

end Laplacian

/-! ## Summation by parts -/

section Summation

variable {R : Type*} [Ring R]

/-- A translate of a finitely supported function is finitely supported. -/
theorem support_comp_add_finite {M : Type*} [Zero M] {f : (Fin m → ℤ) → M} (c : Fin m → ℤ)
    (hf : (support f).Finite) : (support fun x => f (x + c)).Finite :=
  hf.preimage (f := fun x => x + c) (add_left_injective c).injOn

/-- A product of translates of `f` and `g` has finite support when `f` or `g` has. -/
theorem support_mul_comp_finite {f g : (Fin m → ℤ) → R} (a b : Fin m → ℤ)
    (h : (support f).Finite ∨ (support g).Finite) :
    (support fun x => f (x + a) * g (x + b)).Finite :=
  h.elim (fun hf => (support_comp_add_finite a hf).subset (support_mul_subset_left _ _))
    fun hg => (support_comp_add_finite b hg).subset (support_mul_subset_right _ _)

/-- A difference of two products of translates has finite support when `f` or `g` has. -/
theorem support_mul_sub_mul_comp_finite {f g : (Fin m → ℤ) → R} (a b a' b' : Fin m → ℤ)
    (h : (support f).Finite ∨ (support g).Finite) :
    (support fun x => f (x + a) * g (x + b) - f (x + a') * g (x + b')).Finite :=
  ((support_mul_comp_finite a b h).union (support_mul_comp_finite a' b' h)).subset
    (support_sub _ _)

/-- `F · Δⱼ⁺G` is finitely supported when `F` or `G` is. -/
theorem support_mul_gridFwd_finite {F G : (Fin m → ℤ) → R}
    (h : (support F).Finite ∨ (support G).Finite) (j : Fin m) :
    (support fun x => F x * gridFwd j G x).Finite := by
  simpa [gridFwd, mul_sub] using support_mul_sub_mul_comp_finite 0 (gridUnit j) 0 0 h

/-- `F · Δⱼ⁻G` is finitely supported when `F` or `G` is. -/
theorem support_mul_gridBwd_finite {F G : (Fin m → ℤ) → R}
    (h : (support F).Finite ∨ (support G).Finite) (j : Fin m) :
    (support fun x => F x * gridBwd j G x).Finite := by
  simpa [gridBwd, mul_sub, ← sub_eq_add_neg] using
    support_mul_sub_mul_comp_finite 0 0 0 (-gridUnit j) h

/-- `Δⱼ⁺F · G` is finitely supported when `F` or `G` is. -/
theorem support_gridFwd_mul_finite {F G : (Fin m → ℤ) → R}
    (h : (support F).Finite ∨ (support G).Finite) (j : Fin m) :
    (support fun x => gridFwd j F x * G x).Finite := by
  simpa [gridFwd, sub_mul] using support_mul_sub_mul_comp_finite (gridUnit j) 0 0 0 h

/-- `Δⱼ⁻F · G` is finitely supported when `F` or `G` is. -/
theorem support_gridBwd_mul_finite {F G : (Fin m → ℤ) → R}
    (h : (support F).Finite ∨ (support G).Finite) (j : Fin m) :
    (support fun x => gridBwd j F x * G x).Finite := by
  simpa [gridBwd, sub_mul, ← sub_eq_add_neg] using
    support_mul_sub_mul_comp_finite 0 0 (-gridUnit j) 0 h

/-- Multiplying `F` by a constant keeps the alternative "`F` or `G` finitely supported". -/
theorem finite_or_mul_const {F G : (Fin m → ℤ) → R} (c : R)
    (h : (support F).Finite ∨ (support G).Finite) :
    (support fun x => F x * c).Finite ∨ (support G).Finite :=
  h.imp_left fun hF => hF.subset (support_mul_subset_left _ _)

/-- `Δⱼ⁺[fc] = Δⱼ⁺[f]c` for a constant `c`. -/
theorem gridFwd_mul_const (f : (Fin m → ℤ) → R) (c : R) (j : Fin m) (x : Fin m → ℤ) :
    gridFwd j (fun y => f y * c) x = gridFwd j f x * c := by
  simp [gridFwd, sub_mul]

/-- `Δⱼ⁻[fc] = Δⱼ⁻[f]c` for a constant `c`. -/
theorem gridBwd_mul_const (f : (Fin m → ℤ) → R) (c : R) (j : Fin m) (x : Fin m → ℤ) :
    gridBwd j (fun y => f y * c) x = gridBwd j f x * c := by
  simp [gridBwd, sub_mul]

/-- The four finite supports behind Stokes' theorem. -/
theorem support_stokes_finite {f g : (Fin m → ℤ) → R}
    (h : (support f).Finite ∨ (support g).Finite) (c : R) (j : Fin m) :
    (support fun x => f x * c * gridFwd j g x).Finite ∧
      (support fun x => f x * c * gridBwd j g x).Finite ∧
      (support fun x => gridFwd j f x * c * g x).Finite ∧
      (support fun x => gridBwd j f x * c * g x).Finite := by
  have h' := finite_or_mul_const c h
  refine ⟨support_mul_gridFwd_finite h' j, support_mul_gridBwd_finite h' j, ?_, ?_⟩
  · simpa only [gridFwd_mul_const] using support_gridFwd_mul_finite h' j
  · simpa only [gridBwd_mul_const] using support_gridBwd_mul_finite h' j

/-- The characteristic function of a finite set is finitely supported. -/
theorem support_indicator_finite {B : Set (Fin m → ℤ)} (hB : B.Finite) :
    (support (B.indicator (1 : (Fin m → ℤ) → R))).Finite :=
  hB.subset support_indicator_subset

/-- **Summation by parts** [BDeSSV09, Lemma 4.2, p. 9]: `∑ f Δⱼ⁺[g] = −∑ Δⱼ⁻[f] g` when `f`
or `g` has finite support. -/
theorem finsum_mul_gridFwd (j : Fin m) {f g : (Fin m → ℤ) → R}
    (h : (support f).Finite ∨ (support g).Finite) :
    ∑ᶠ x, f x * gridFwd j g x = -∑ᶠ x, gridBwd j f x * g x := by
  have h1 := support_mul_comp_finite 0 (gridUnit j) h
  have h2 := support_mul_comp_finite 0 0 h
  have h3 := support_mul_comp_finite (-gridUnit j) 0 h
  simp only [add_zero, ← sub_eq_add_neg] at h1 h2 h3
  have hshift : ∑ᶠ x, f x * g (x + gridUnit j) = ∑ᶠ x, f (x - gridUnit j) * g x := by
    rw [← finsum_comp_equiv (Equiv.subRight (gridUnit j))]
    simp
  simp only [gridFwd, gridBwd, mul_sub, sub_mul]
  rw [finsum_sub_distrib h1 h2, finsum_sub_distrib h2 h3, hshift]
  abel

/-- **Summation by parts** [BDeSSV09, Lemma 4.2, p. 9]: `∑ f Δⱼ⁻[g] = −∑ Δⱼ⁺[f] g` when `f`
or `g` has finite support. -/
theorem finsum_mul_gridBwd (j : Fin m) {f g : (Fin m → ℤ) → R}
    (h : (support f).Finite ∨ (support g).Finite) :
    ∑ᶠ x, f x * gridBwd j g x = -∑ᶠ x, gridFwd j f x * g x := by
  have h1 := support_mul_comp_finite 0 (-gridUnit j) h
  have h2 := support_mul_comp_finite 0 0 h
  have h3 := support_mul_comp_finite (gridUnit j) 0 h
  simp only [add_zero, ← sub_eq_add_neg] at h1 h2 h3
  have hshift : ∑ᶠ x, f x * g (x - gridUnit j) = ∑ᶠ x, f (x + gridUnit j) * g x := by
    rw [← finsum_comp_equiv (Equiv.addRight (gridUnit j))]
    simp
  simp only [gridFwd, gridBwd, mul_sub, sub_mul]
  rw [finsum_sub_distrib h2 h1, finsum_sub_distrib h3 h2, hshift]
  abel

/-- **Refutation of the printed partial integration** [BDeSSV09, Lemma 4.2, p. 9]: the printed
`∫ f Δⱼ^±[g] = −∫ Δⱼ^±[f] g` (the same sign on both sides) fails for `m = 1`, `f = g = δ`:
`∫ δ Δ⁺[δ] = −1`, `−∫ Δ⁺[δ] δ = 1`. -/
theorem not_finsum_mul_gridFwd_printed :
    ¬ ∀ f g : (Fin 1 → ℤ) → ℝ, (support f).Finite ∨ (support g).Finite →
      ∑ᶠ x, f x * gridFwd 0 g x = -∑ᶠ x, gridFwd 0 f x * g x := by
  intro H
  have h := H (Pi.single 0 1) (Pi.single 0 1) (.inl ((finite_singleton 0).subset
    (Pi.support_single_subset)))
  have he : (gridUnit (0 : Fin 1) : Fin 1 → ℤ) ≠ 0 := fun h0 => by
    simpa using congrFun h0 0
  rw [finsum_eq_single _ 0 fun x hx => by simp [hx], finsum_eq_single _ 0 fun x hx => by
    simp [hx]] at h
  simp [gridFwd, he] at h
  norm_num at h

end Summation

/-! ## Finite supports -/

/-- A difference of a finitely supported function is finitely supported. -/
theorem support_gridFwd_finite {M : Type*} [AddCommGroup M] {f : (Fin m → ℤ) → M}
    (hf : (support f).Finite) (j : Fin m) : (support (gridFwd j f)).Finite := by
  refine ((hf.preimage (f := fun x => x + gridUnit j) (add_left_injective _).injOn).union
    hf).subset fun x hx => ?_
  by_contra h
  simp only [mem_union, mem_preimage, mem_support, not_or, not_not] at h
  exact hx (by simp [gridFwd, h.1, h.2])

/-- A difference of a finitely supported function is finitely supported. -/
theorem support_gridBwd_finite {M : Type*} [AddCommGroup M] {f : (Fin m → ℤ) → M}
    (hf : (support f).Finite) (j : Fin m) : (support (gridBwd j f)).Finite := by
  refine (hf.union (hf.preimage (f := fun x => x - gridUnit j)
    (sub_left_injective).injOn)).subset fun x hx => ?_
  by_contra h
  simp only [mem_union, mem_preimage, mem_support, not_or, not_not] at h
  exact hx (by simp [gridBwd, h.1, h.2])

/-- A function vanishing wherever all `Δⱼ^±[ψ_B]` vanish, `B` finite, is finitely supported. -/
theorem support_finite_of_gridDiff_indicator {R M : Type*} [Ring R] [Zero M]
    {B : Set (Fin m → ℤ)} (hB : B.Finite) {F : (Fin m → ℤ) → M}
    (hF : ∀ x, (∀ j, gridBwd j (B.indicator (1 : (Fin m → ℤ) → R)) x = 0 ∧
      gridFwd j (B.indicator (1 : (Fin m → ℤ) → R)) x = 0) → F x = 0) :
    (support F).Finite := by
  have hψ := support_indicator_finite (R := R) hB
  refine (finite_iUnion fun j => (support_gridBwd_finite hψ j).union
    (support_gridFwd_finite hψ j)).subset fun x hx => ?_
  by_contra hc
  simp only [mem_iUnion, mem_union, mem_support, not_exists, not_or, not_not] at hc
  exact hx (hF x hc)

/-! ## Bounded sets, neighbourhoods and the characteristic function -/

/-- A set of the grid `ℤᵐ` is bounded iff it is finite. -/
theorem isBounded_iff_finite {B : Set (Fin m → ℤ)} : Bornology.IsBounded B ↔ B.Finite :=
  ⟨fun h => (h.isCompact_closure.finite_of_discrete).subset subset_closure,
    fun h => h.isBounded⟩

/-- **The `ℤᵐ` neighbourhood** of `x`: `x` and its `2m` neighbours `x ± eⱼ`
[BDeSSV09, §3, p. 5]. -/
def gridStar (x : Fin m → ℤ) : Set (Fin m → ℤ) :=
  insert x (⋃ j, {x + gridUnit j, x - gridUnit j})

/-- Membership in the `ℤᵐ` neighbourhood. -/
theorem mem_gridStar {x y : Fin m → ℤ} :
    y ∈ gridStar x ↔ y = x ∨ ∃ j, y = x + gridUnit j ∨ y = x - gridUnit j := by
  simp [gridStar]

section Indicator

variable {R : Type*} [Ring R] [NeZero (1 : R)]

/-- `ψ_B(a) − ψ_B(b) ≠ 0` iff exactly one of `a`, `b` lies in `B`. -/
theorem indicator_sub_indicator_ne_zero_iff {B : Set (Fin m → ℤ)} {a b : Fin m → ℤ} :
    B.indicator (1 : (Fin m → ℤ) → R) a - B.indicator 1 b ≠ 0 ↔ (a ∈ B ↔ b ∉ B) := by
  by_cases ha : a ∈ B <;> by_cases hb : b ∈ B <;> simp [ha, hb]

/-- A difference of the characteristic function `ψ_B` is nonzero at `x` iff the `ℤᵐ`
neighbourhood of `x` contains points of `B` and of its complement [BDeSSV09, §3, p. 5]. -/
theorem gridBoundaryPoint_iff {B : Set (Fin m → ℤ)} {x : Fin m → ℤ} :
    (∃ j, gridBwd j (B.indicator (1 : (Fin m → ℤ) → R)) x ≠ 0 ∨
        gridFwd j (B.indicator (1 : (Fin m → ℤ) → R)) x ≠ 0) ↔
      (gridStar x ∩ B).Nonempty ∧ (gridStar x \ B).Nonempty := by
  simp only [gridBwd, gridFwd, ne_eq, indicator_sub_indicator_ne_zero_iff]
  constructor
  · rintro ⟨j, h | h⟩
    · by_cases hx : x ∈ B
      · exact ⟨⟨x, mem_gridStar.2 (Or.inl rfl), hx⟩,
          ⟨x - gridUnit j, mem_gridStar.2 (Or.inr ⟨j, Or.inr rfl⟩), h.1 hx⟩⟩
      · exact ⟨⟨x - gridUnit j, mem_gridStar.2 (Or.inr ⟨j, Or.inr rfl⟩), by tauto⟩,
          ⟨x, mem_gridStar.2 (Or.inl rfl), hx⟩⟩
    · by_cases hx : x ∈ B
      · exact ⟨⟨x, mem_gridStar.2 (Or.inl rfl), hx⟩,
          ⟨x + gridUnit j, mem_gridStar.2 (Or.inr ⟨j, Or.inl rfl⟩), by tauto⟩⟩
      · exact ⟨⟨x + gridUnit j, mem_gridStar.2 (Or.inr ⟨j, Or.inl rfl⟩), by tauto⟩,
          ⟨x, mem_gridStar.2 (Or.inl rfl), hx⟩⟩
  · rintro ⟨⟨y, hy, hyB⟩, ⟨z, hz, hzB⟩⟩
    by_contra hcon
    push Not at hcon
    have key : ∀ w ∈ gridStar x, (w ∈ B ↔ x ∈ B) := by
      intro w hw
      rcases mem_gridStar.1 hw with rfl | ⟨j, rfl | rfl⟩
      · exact Iff.rfl
      · have := (hcon j).2; tauto
      · have := (hcon j).1; tauto
    exact hzB ((key z hz).2 ((key y hy).1 hyB))

end Indicator

/-- A nonempty bounded set `B ⊂ ℤᵐ`, `m ≥ 1`, has a point outside `B` whose neighbourhood meets
`B` [BDeSSV09, §3, p. 5]: the oriented boundary always contains points not in `B`. -/
theorem exists_gridBoundaryPoint_notMem (hm : 0 < m) {B : Set (Fin m → ℤ)} (hB : B.Finite)
    (hne : B.Nonempty) :
    ∃ x ∉ B, (gridStar x ∩ B).Nonempty ∧ (gridStar x \ B).Nonempty := by
  let j : Fin m := ⟨0, hm⟩
  obtain ⟨y, hyB, hmax⟩ := hB.exists_maximalFor (fun x : Fin m → ℤ => x j) B hne
  have hnot : y + gridUnit j ∉ B := by
    intro h
    have := hmax h (by simp)
    simp at this
  refine ⟨y + gridUnit j, hnot, ⟨y, ?_, hyB⟩, ⟨y + gridUnit j, ?_, hnot⟩⟩
  · exact mem_gridStar.2 (Or.inr ⟨j, Or.inr (by simp)⟩)
  · exact mem_gridStar.2 (Or.inl rfl)

end ClassicalAnalysis
