/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The iterated derivatives of a smooth function are symmetric

Clifford-free: for `g : E → F` of class `C^∞` between real normed spaces, every iterated
derivative `D^n g(x)` is a symmetric multilinear map,
`D^n g(x)(v_{σ(1)}, …, v_{σ(n)}) = D^n g(x)(v_1, …, v_n)` for every permutation `σ`. Mathlib
has this for analytic functions (`ContDiffAt.iteratedFDeriv_comp_perm`, for `C^ω`) and the
second-order case for `C^2` functions (`ContDiffAt.isSymmSndFDerivAt`, Schwarz's theorem); the
general order follows from the second by induction, as the classical argument goes.

* `iteratedFDeriv_comp_swap_of_contDiff` — **adjacent transpositions**:
  `D^{n+1} g(x)(v ∘ (i i+1)) = D^{n+1} g(x)(v)`, by induction on `n`: peeling the last
  derivative (`iteratedFDeriv_succ_apply_right`), a transposition not touching the last slot is
  one of `D^n` of `y ↦ Dg(y)(v_{n+1})`, and the transposition of the last two slots is the
  symmetry of `D²g(y)` for every `y`, carried through `D^{n−1}`.
* `iteratedFDeriv_comp_perm_of_contDiff` — **every permutation**, the adjacent transpositions
  generating the symmetric group (`Equiv.Perm.mclosure_swap_castSucc_succ`).
* `fderiv_fderiv_apply_comm` — `∂_w (∂_v Q) = ∂_v (∂_w Q)`, Schwarz's theorem for the
  directional derivatives of a `C²` function.
* `iteratedFDeriv_fderiv_apply_const` — `D^n(y ↦ Dψ(y)(w))(x)(v) = D^{n+1}ψ(x)(w, v)`: a
  derivative taken before the `n` others may be put in the first slot.

This is the step used in [DSS92, III.5.2, (5.8), p. 350] to read `∫ D^{2j}φ(0)(ω, …, ω) dσ` as
a multiple of `Δ^jφ(0)`.

## Deviations from the source

The source takes the symmetry of the derivatives of a test function for granted; it is proved
here for functions of class `C^∞` on the whole space, which covers the test functions.

See the reference key in `references.md`.
-/

@[expose] public section

open Set Function Equiv
open scoped ContDiff

namespace ClassicalAnalysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Adjacent transpositions** leave `D^{n+1} g(x)` unchanged, for `g` of class `C^∞`. -/
theorem iteratedFDeriv_comp_swap_of_contDiff : ∀ (n : ℕ) {g : E → F}, ContDiff ℝ ∞ g →
    ∀ (x : E) (i : Fin n) (v : Fin (n + 1) → E),
      iteratedFDeriv ℝ (n + 1) g x (v ∘ swap i.castSucc i.succ) =
        iteratedFDeriv ℝ (n + 1) g x v
  | 0, _, _, _, i, _ => i.elim0
  | n + 1, g, hg, x, i, v => by
    have hg1 : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
    rw [iteratedFDeriv_succ_apply_right (m := v ∘ _), iteratedFDeriv_succ_apply_right (m := v)]
    induction i using Fin.lastCases with
    | last =>
      have hg2 : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ g)) := hg1.fderiv_right (by simp)
      rw [iteratedFDeriv_succ_apply_right (m := Fin.init (v ∘ _)),
        iteratedFDeriv_succ_apply_right (m := Fin.init v)]
      have hsymm : ∀ a b : E, (fun y => fderiv ℝ (fderiv ℝ g) y a b) =
          fun y => fderiv ℝ (fderiv ℝ g) y b a := fun a b => funext fun y =>
        ((hg.contDiffAt (x := y)).isSymmSndFDerivAt (by simp)).eq a b
      have key : ∀ (u : Fin n → E) (a b : E),
          iteratedFDeriv ℝ n (fun y => fderiv ℝ (fderiv ℝ g) y) x u a b =
            iteratedFDeriv ℝ n (fun y => fderiv ℝ (fderiv ℝ g) y) x u b a := by
        intro u a b
        have hc1 : ContDiff ℝ ∞ fun y => fderiv ℝ (fderiv ℝ g) y a :=
          hg2.clm_apply contDiff_const
        have hc2 : ContDiff ℝ ∞ fun y => fderiv ℝ (fderiv ℝ g) y b :=
          hg2.clm_apply contDiff_const
        rw [← iteratedFDeriv_clm_apply_const_apply (u := a) hg2 (by simp),
          ← iteratedFDeriv_clm_apply_const_apply (u := b) hc1 (by simp), hsymm a b,
          iteratedFDeriv_clm_apply_const_apply (u := a) hc2 (by simp),
          iteratedFDeriv_clm_apply_const_apply (u := b) hg2 (by simp)]
      have h1 : Fin.init (Fin.init (v ∘ swap (Fin.last n).castSucc (Fin.last n).succ)) =
          Fin.init (Fin.init v) := by
        funext k
        simp only [Fin.init, comp_apply]
        rw [swap_apply_of_ne_of_ne (Fin.castSucc_lt_castSucc_iff.2 (Fin.castSucc_lt_last k)).ne
          (by simp [Fin.ext_iff]; omega)]
      have h2 : Fin.init (v ∘ swap (Fin.last n).castSucc (Fin.last n).succ) (Fin.last n) =
          v (Fin.last (n + 1)) := by
        simp [Fin.init]
      have h3 : (v ∘ swap (Fin.last n).castSucc (Fin.last n).succ) (Fin.last (n + 1)) =
          Fin.init v (Fin.last n) := by
        simp [Fin.init]
      rw [h1, h2, h3, key]
    | cast j =>
      have hlast : (v ∘ swap j.castSucc.castSucc j.castSucc.succ) (Fin.last (n + 1)) =
          v (Fin.last (n + 1)) := by
        simp only [comp_apply]
        rw [swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
          (by simp [Fin.ext_iff]; omega)]
      have hinit : Fin.init (v ∘ swap j.castSucc.castSucc j.castSucc.succ) =
          Fin.init v ∘ swap j.castSucc j.succ := by
        funext k
        simp only [Fin.init, comp_apply]
        rw [Fin.succ_castSucc, Fin.castSucc_injective _ |>.swap_apply]
      have hc : ContDiff ℝ ∞ fun y => fderiv ℝ g y (v (Fin.last (n + 1))) :=
        hg1.clm_apply contDiff_const
      rw [hlast, hinit, ← iteratedFDeriv_clm_apply_const_apply hg1 (by simp),
        ← iteratedFDeriv_clm_apply_const_apply hg1 (by simp)]
      exact iteratedFDeriv_comp_swap_of_contDiff n hc x j _

/-- **The iterated derivatives of a `C^∞` function are symmetric**:
`D^n g(x)(v ∘ σ) = D^n g(x)(v)` for every permutation `σ` of the `n` slots. -/
theorem iteratedFDeriv_comp_perm_of_contDiff {g : E → F} (hg : ContDiff ℝ ∞ g) {n : ℕ} (x : E)
    (σ : Perm (Fin n)) (v : Fin n → E) :
    iteratedFDeriv ℝ n g x (v ∘ σ) = iteratedFDeriv ℝ n g x v := by
  cases n with
  | zero => exact congrArg _ (funext fun i => i.elim0)
  | succ n =>
    have hσ : σ ∈ Submonoid.closure (range fun i : Fin n ↦ swap i.castSucc i.succ) := by
      rw [Perm.mclosure_swap_castSucc_succ]
      trivial
    refine Submonoid.closure_induction
      (motive := fun (σ : Perm (Fin (n + 1))) _ => ∀ v : Fin (n + 1) → E,
        iteratedFDeriv ℝ (n + 1) g x (v ∘ σ) = iteratedFDeriv ℝ (n + 1) g x v)
      ?_ ?_ ?_ hσ v
    · rintro _ ⟨i, rfl⟩ v
      exact iteratedFDeriv_comp_swap_of_contDiff n hg x i v
    · intro v
      rfl
    · intro a b _ _ ha hb v
      rw [Perm.coe_mul, ← comp_assoc, hb, ha]

/-- `y ↦ Dφ(y)(e)` is `C^∞` with `φ`. -/
theorem contDiff_fderiv_apply_const {φ : E → F} (hφ : ContDiff ℝ ∞ φ) (e : E) :
    ContDiff ℝ ∞ fun y => fderiv ℝ φ y e :=
  (hφ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- **A directional derivative inside `D^n`**: `D^n(y ↦ Dψ(y)(w))(x)(v) = D^{n+1}ψ(x)(w, v)`, for
`ψ` of class `C^∞`; the derivative taken first lands in the first slot by the symmetry. -/
theorem iteratedFDeriv_fderiv_apply_const {ψ : E → F} (hψ : ContDiff ℝ ∞ ψ) (n : ℕ) (x w : E)
    (v : Fin n → E) :
    iteratedFDeriv ℝ n (fun y => fderiv ℝ ψ y w) x v =
      iteratedFDeriv ℝ (n + 1) ψ x (Fin.cons w v) := by
  have hrot : (Fin.cons w v : Fin (n + 1) → E) ∘ finRotate (n + 1) = Fin.snoc v w :=
    (Fin.snoc_eq_cons_rotate v w).symm
  rw [iteratedFDeriv_clm_apply_const_apply (hψ.fderiv_right (m := ∞) (by simp)) (by simp),
    ← iteratedFDeriv_comp_perm_of_contDiff hψ x (finRotate (n + 1)) (Fin.cons w v), hrot,
    iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]

/-- **Schwarz's theorem for directional derivatives**: the second derivatives of a `C²` function
are symmetric, `∂_w (∂_v Q) = ∂_v (∂_w Q)`. -/
theorem fderiv_fderiv_apply_comm {n : WithTop ℕ∞} {Q : E → F} (hQ : ContDiff ℝ n Q) (hn : 2 ≤ n)
    (y v w : E) :
    fderiv ℝ (fun z => fderiv ℝ Q z v) y w = fderiv ℝ (fun z => fderiv ℝ Q z w) y v := by
  have hd : DifferentiableAt ℝ (fderiv ℝ Q) y :=
    (hQ.fderiv_right (m := 1) (by simpa [one_add_one_eq_two] using hn)).differentiable
      (by simp) y
  rw [fderiv_clm_apply hd (differentiableAt_const v),
    fderiv_clm_apply hd (differentiableAt_const w)]
  simpa using (hQ.contDiffAt.isSymmSndFDerivAt (by simpa using hn)) w v

end ClassicalAnalysis
