/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import CliffordAnalysis.Smooth.Laplacian
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Monogenic and harmonic functions on an open set

The smooth layer of this library is global: `CliffordSmooth f` is `ContDiff ℝ ∞` on all of
`ℝⁿ`, and `SmoothMonogenic f` asks `smoothDirac f = 0` everywhere.  Classical Clifford
analysis is not global — its first theorem is

> if `f` is monogenic on an open set `Ω`, then `f` is harmonic on `Ω`,

and that sentence could not even be *stated* in the library.  This file supplies the local
layer and proves the theorem.  It reaches **rung 3** of the planned ladder: local
definitions and their agreement with the global ones, the local Dirac square `D² = -Δ` on
`Ω`, and monogenic on `Ω` implies harmonic on `Ω` in mathlib's sense
(`InnerProductSpace.HarmonicOnNhd`).  This closes finding `F8` of `docs/audit-smooth.md`.

## Why `Set` and not `Opens`

`Ω` is a plain `Set (EuclideanPoint n)`, and openness is an explicit hypothesis on the
lemmas that need it.  Two reasons.  First, the global notions must be recoverable as the
`Ω = univ` case, and `Set.univ` is a `Set`; with `Opens` every agreement lemma would carry
a coercion.  Second, mathlib states `ContDiffOn` and `InnerProductSpace.HarmonicOnNhd` on
`Set`, so `Set` is what the surrounding API speaks.  Carrying openness explicitly also makes
visible *which* results genuinely need it: everything downstream of the extension lemma
does, while the two definitions themselves are monotone in `Ω` with no topological
hypothesis.

## `On` versus `OnNhd`: which predicate sees what

Stating predicates on an arbitrary `Set` makes their *locality* a question the names have to
answer, and the two predicates of this file answer it differently.

* `CliffordSmoothOn f Ω` is `ContDiffOn`, which is **determined by the restriction `f|_Ω`**
  (`CliffordSmoothOn.congr`, no topological hypothesis).  So it is `On`, as in mathlib.  The
  price of restriction-determinacy is that the predicate says *nothing* on a small set:
  `cliffordSmoothOn_singleton` proves that **every** function, however wild, is
  `CliffordSmoothOn` on a singleton, since `ContDiffWithinAt` at an isolated point of its
  set is vacuous.
* `SmoothMonogenicOnNhd f Ω` is **not** determined by `f|_Ω`, and no definition of it could
  be: the Dirac operator differentiates, so `smoothDirac f x` reads `f` along the coordinate
  lines through `x`.  `smoothDirac_congr_of_eventuallyEq` says exactly how much it reads —
  the germ of `f` at `x`, and no more.  A predicate built from it is a condition on `f`
  *near* `Ω`, and is named for that, following mathlib's `InnerProductSpace.HarmonicOnNhd`:
  the same situation, and the same solution.  For **open** `Ω` the distinction collapses, and
  `smoothMonogenicOnNhd_congr` proves that it does.

The definition to avoid — it is what this file previously carried, under the name
`SmoothMonogenicOn` — is `CliffordSmoothOn f Ω ∧ Set.EqOn (smoothDirac f) 0 Ω`.  Nothing
proved from it was false, every substantive result here assuming `IsOpen Ω`, but its two
conjuncts have mismatched locality and the name conceals that.  On `Ω = {x}` the first is
vacuous by `cliffordSmoothOn_singleton` and the second is a germ condition, so
`SmoothMonogenicOn f {x}` reads "`f` is monogenic at `x`" while saying only "`D f` vanishes
at `x`": two globally `C^∞` functions agreeing on `{x}` can differ in it, and the
`CliffordSmooth` conjunct that finding `F4` installed to keep `SmoothMonogenic` honest buys
nothing there.  The monotonicity lemma and the global-to-local lemma handed a reader exactly
such an `Ω`, with no hypothesis.

Three repairs were weighed.  *Renaming only* was rejected: it would advertise the germ
dependence but leave the vacuous smoothness conjunct in place, so `Nhd` would still be false
of the first half of the definition.  *Requiring `IsOpen Ω` in the definition* was rejected
too, because it does not cost nothing: it would make the predicate a property of `f|_Ω`, but
it would also put a topological side condition on `mono` that `CliffordSmoothOn.mono` does
not need, make the global-to-local lemma conditional, and rule out the classical idiom
"monogenic on a neighbourhood of a compact set" — the very notion mathlib chose to keep,
under the name this file now uses.  What is implemented is the third repair: the predicate is
defined pointwise from `SmoothMonogenicAt`, as `HarmonicOnNhd` is from `HarmonicAt`.  Both
conjuncts are then germ conditions, so the name is accurate and no conjunct is vacuous on any
set, and `smoothMonogenicOnNhd_iff_of_isOpen` recovers the rejected definition verbatim
whenever `Ω` is open — which is every use of it in this file, so no statement lost content.

## How the local theory is obtained

The three smooth operators of this library — `smoothPartial`, `smoothDirac`,
`smoothLaplacian` — are *local*: their value at `x` depends only on the germ of `f` at `x`
(`smoothPartial_congr_of_eventuallyEq` and friends).  Combined with the smooth extension
lemma

`CliffordSmoothOn.exists_cliffordSmooth_eventuallyEq` :
  a function smooth on an open `Ω` agrees, near each point of `Ω`, with a *globally* smooth
  function,

this reduces every local statement to its already-proved global counterpart.  No analytic
argument is repeated, and this file does no Clifford algebra: the Dirac square reaches it
through the global `smoothDirac_sq` and `smoothDirac_sq_of_cliffordContDiff`, whose
Clifford-algebra content is proved once, in `CliffordFrame.contract_symmetric`.  The extension
is the usual bump-function cut-off, `Set.indicator Ω (fun y => φ y • f♭ y)` for a
`ContDiffBump` `φ` centred at the point and supported inside `Ω`; it works at every
regularity (`exists_contDiff_cliffordCoordinates_eventuallyEq`).

## Finite regularity

`CliffordContDiffOn k f Ω` is `C^k` on `Ω`, and the classical theorems are also proved at their
classical regularity, `C²` (finding `F5` of `docs/audit-smooth.md`):
`CliffordContDiffOn.smoothDirac_smoothDirac_eqOn` and `CliffordContDiffOn.harmonicOnNhd`.  The
monogenicity predicates `SmoothMonogenicAt` and `SmoothMonogenicOnNhd` remain the `C^∞` notions;
the `C²` theorems state their hypothesis, `D f = 0` on `Ω`, explicitly.

## Main results

* `cliffordSmoothOn_univ`, `smoothMonogenicOnNhd_univ` — the global notions are the
  `Ω = Set.univ` case, so the library has one notion of smoothness and one of
  monogenicity, not two;
* `smoothMonogenicOnNhd_iff_of_isOpen` — on an open set, monogenicity on a neighbourhood is
  the classical "smooth on `Ω`, with `D f = 0` on `Ω`";
* `CliffordSmoothOn.exists_cliffordSmooth_eventuallyEq` — the smooth extension lemma;
* `CliffordSmoothOn.smoothDirac_smoothDirac_eqOn` — the local Dirac square `D² f = -Δ f`
  on `Ω`;
* `SmoothMonogenicOnNhd.smoothLaplacian_eqOn_zero` — monogenic on `Ω` implies Laplacian zero
  on `Ω`, in the library's own Clifford-valued terms;
* `SmoothMonogenicOnNhd.harmonicOnNhd` — **monogenic on `Ω` implies harmonic on `Ω`**,
  against mathlib's `InnerProductSpace.HarmonicOnNhd`;
* `CliffordContDiffOn.smoothDirac_smoothDirac_eqOn`, `CliffordContDiffOn.harmonicOnNhd`,
  `harmonicAt_of_cliffordContDiff` — the same at `C²`.
-/

@[expose] public section

open scoped ContDiff Topology

open Laplacian

noncomputable section

open ClassicalAnalysis

namespace CliffordAnalysis

variable {n : ℕ} {f g : EuclideanPoint n → EuclideanCliffordAlgebra n}
  {Ω Ω' : Set (EuclideanPoint n)} {x : EuclideanPoint n}

/-! ## Local smoothness -/

/-- A Clifford-valued Euclidean function is smooth at `x` when its canonical finite
coordinate representation is `C^∞` at `x`.  This is the pointwise form of
`CliffordSmooth`. -/
def CliffordSmoothAt (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint n) : Prop :=
  ContDiffAt ℝ ∞ (cliffordCoordinates f) x

/-- A Clifford-valued Euclidean function is smooth on `Ω` when its canonical finite
coordinate representation is `C^∞` on `Ω`.  This is `CliffordSmooth` with `ContDiffOn` in
place of `ContDiff`, through the very same coordinate representation. -/
def CliffordSmoothOn (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (Ω : Set (EuclideanPoint n)) : Prop :=
  ContDiffOn ℝ ∞ (cliffordCoordinates f) Ω

/-- A Clifford-valued Euclidean function is `C^k` on `Ω` when its canonical finite coordinate
representation is `C^k` on `Ω`: `CliffordContDiff` with `ContDiffOn` in place of `ContDiff`, and
`CliffordSmoothOn` at finite regularity. -/
def CliffordContDiffOn (k : ℕ) (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (Ω : Set (EuclideanPoint n)) : Prop :=
  ContDiffOn ℝ k (cliffordCoordinates f) Ω

/-- Local `C^k` regularity on `Set.univ` is global `C^k` regularity. -/
@[simp]
theorem cliffordContDiffOn_univ {k : ℕ} :
    CliffordContDiffOn k f Set.univ ↔ CliffordContDiff k f := by
  rw [CliffordContDiffOn, contDiffOn_univ, cliffordContDiff_iff]

/-- A function smooth on `Ω` is `C^k` on `Ω` for every finite `k`. -/
theorem CliffordSmoothOn.cliffordContDiffOn (hf : CliffordSmoothOn f Ω) (k : ℕ) :
    CliffordContDiffOn k f Ω :=
  ContDiffOn.of_le hf (by exact_mod_cast le_top)

/-- On an open set, `C¹` coordinates are differentiable at each point. -/
theorem CliffordContDiffOn.differentiableAt (hf : CliffordContDiffOn 1 f Ω) (hΩ : IsOpen Ω)
    (hx : x ∈ Ω) : DifferentiableAt ℝ (cliffordCoordinates f) x :=
  ((show ContDiffOn ℝ 1 (cliffordCoordinates f) Ω from hf).differentiableOn
    one_ne_zero).differentiableAt (hΩ.mem_nhds hx)

/-- Unfolding lemma, `Iff.rfl`: `CliffordSmoothAt` *is* `ContDiffAt` of the coordinate
representation. -/
theorem cliffordSmoothAt_iff :
    CliffordSmoothAt f x ↔ ContDiffAt ℝ ∞ (cliffordCoordinates f) x :=
  Iff.rfl

/-- Unfolding lemma, `Iff.rfl`: `CliffordSmoothOn` *is* `ContDiffOn` of the coordinate
representation. -/
theorem cliffordSmoothOn_iff :
    CliffordSmoothOn f Ω ↔ ContDiffOn ℝ ∞ (cliffordCoordinates f) Ω :=
  Iff.rfl

/-- **Local smoothness on `Set.univ` is global smoothness.**  The library has a single
notion of smoothness, of which `CliffordSmooth` is the total case. -/
@[simp]
theorem cliffordSmoothOn_univ : CliffordSmoothOn f Set.univ ↔ CliffordSmooth f := by
  rw [cliffordSmoothOn_iff, contDiffOn_univ, cliffordSmooth_iff]

/-- **Smoothness at every point is global smoothness.** -/
theorem cliffordSmoothAt_iff_cliffordSmooth :
    (∀ x, CliffordSmoothAt f x) ↔ CliffordSmooth f :=
  contDiff_iff_contDiffAt.symm

/-- A globally smooth function is smooth on every set. -/
theorem CliffordSmooth.cliffordSmoothOn (hf : CliffordSmooth f)
    (Ω : Set (EuclideanPoint n)) : CliffordSmoothOn f Ω :=
  hf.contDiffOn

/-- A globally smooth function is smooth at every point. -/
theorem CliffordSmooth.cliffordSmoothAt (hf : CliffordSmooth f) (x : EuclideanPoint n) :
    CliffordSmoothAt f x :=
  hf.contDiffAt

/-- Local smoothness is monotone in the set. -/
theorem CliffordSmoothOn.mono (hf : CliffordSmoothOn f Ω) (h : Ω' ⊆ Ω) :
    CliffordSmoothOn f Ω' :=
  ContDiffOn.mono hf h

/-- **Local smoothness is determined by the restriction of its argument**, with no openness
hypothesis: `ContDiffOn` only ever looks at `f` on the set.  This is the contrast that names
`CliffordSmoothOn` `On` and `SmoothMonogenicOnNhd` `OnNhd`; the latter has no such lemma for
general `Ω`, only `smoothMonogenicOnNhd_congr` for open `Ω`. -/
theorem CliffordSmoothOn.congr (hf : CliffordSmoothOn f Ω) (h : Set.EqOn f g Ω) :
    CliffordSmoothOn g Ω :=
  ContDiffOn.congr hf fun x hx => by simp [h hx]

/-- **Smoothness on a singleton is no condition at all**: every function, however wild, is
`CliffordSmoothOn` on `{z}`, because `ContDiffWithinAt` at an isolated point of its set is
vacuously true.

This is stated rather than merely remarked on because it is the reason local monogenicity is
*not* defined as `CliffordSmoothOn f Ω ∧ Set.EqOn (smoothDirac f) 0 Ω`: on a singleton such a
conjunction carries no smoothness whatever, and the `CliffordSmooth` conjunct that finding
`F4` of `docs/audit-smooth.md` installed to keep `SmoothMonogenic` honest would buy
nothing. -/
theorem cliffordSmoothOn_singleton (h : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (z : EuclideanPoint n) : CliffordSmoothOn h {z} := by
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  subst hy
  exact contDiffWithinAt_singleton

/-- On an open set, smoothness on the set is smoothness at each of its points. -/
theorem CliffordSmoothOn.cliffordSmoothAt (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω)
    (hx : x ∈ Ω) : CliffordSmoothAt f x :=
  ContDiffOn.contDiffAt hf (hΩ.mem_nhds hx)

/-- On an open set, the two local notions agree. -/
theorem cliffordSmoothOn_iff_forall_cliffordSmoothAt (hΩ : IsOpen Ω) :
    CliffordSmoothOn f Ω ↔ ∀ x ∈ Ω, CliffordSmoothAt f x :=
  hΩ.contDiffOn_iff

/-! ### Basic closure properties -/

/-- Constant functions are smooth on every set. -/
theorem cliffordSmoothOn_const (a : EuclideanCliffordAlgebra n)
    (Ω : Set (EuclideanPoint n)) :
    CliffordSmoothOn (fun _ : EuclideanPoint n => a) Ω :=
  (cliffordSmooth_const a).cliffordSmoothOn Ω

/-- Local smoothness is preserved by pointwise addition. -/
theorem CliffordSmoothOn.add (hf : CliffordSmoothOn f Ω) (hg : CliffordSmoothOn g Ω) :
    CliffordSmoothOn (fun x => f x + g x) Ω := by
  rw [cliffordSmoothOn_iff, cliffordCoordinates_add]
  exact ContDiffOn.add hf hg

/-- Local smoothness is preserved by a real-linear map of the Clifford coefficient. -/
theorem CliffordSmoothOn.comp_linearMap (hf : CliffordSmoothOn f Ω)
    (L : EuclideanCliffordAlgebra n →ₗ[ℝ] EuclideanCliffordAlgebra n) :
    CliffordSmoothOn (fun x => L (f x)) Ω := by
  rw [cliffordSmoothOn_iff, cliffordCoordinates_comp_linearMap]
  exact (cliffordCoordinateMap L).contDiff.comp_contDiffOn hf

/-- Left Clifford multiplication by a constant preserves local smoothness. -/
theorem CliffordSmoothOn.clifford_smul (hf : CliffordSmoothOn f Ω)
    (a : EuclideanCliffordAlgebra n) :
    CliffordSmoothOn (fun x => a • f x) Ω :=
  hf.comp_linearMap (LinearMap.mulLeft ℝ a)

/-! ## Local monogenicity

Both predicates below are conditions on the *germ* of `f`, not on its restriction, and are
named for that; see the module docstring for the comparison with `CliffordSmoothOn` and for
why this shape was chosen over the two alternatives.
-/

/-- A Clifford-valued Euclidean function is **monogenic at `x`** when it is smooth at `x` and
the smooth Dirac operator annihilates it at `x`.

Both conjuncts depend only on the germ of `f` at `x` — the first is `ContDiffAt`, the second
is germ-local by `smoothDirac_congr_of_eventuallyEq` — so the predicate is transported along
germs, `SmoothMonogenicAt.congr_of_eventuallyEq`, and never depends on the single value
`f x`.

As in the global `SmoothMonogenic`, the smoothness conjunct is load-bearing: `smoothDirac`
is a total operator (finding `F4` of `docs/audit-smooth.md`), so the equation alone is
satisfied vacuously by nowhere-differentiable functions.  Unlike a `CliffordSmoothOn`-based
conjunction it stays load-bearing however small the set gets, `CliffordSmoothAt` being a real
condition at every point whereas `CliffordSmoothOn` is vacuous on a singleton
(`cliffordSmoothOn_singleton`). -/
def SmoothMonogenicAt (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (x : EuclideanPoint n) : Prop :=
  CliffordSmoothAt f x ∧ smoothDirac f x = 0

/-- A Clifford-valued Euclidean function is **monogenic on a neighbourhood of `Ω`** when it
is monogenic at every point of `Ω`.

The `OnNhd` suffix is mathlib's, from `InnerProductSpace.HarmonicOnNhd`, and means there what
it means here: the predicate is a condition on `f` near `Ω`, not on the restriction `f|_Ω`,
so the name warns rather than misleads.  For open `Ω` — the hypothesis of every substantive
theorem in this file — the two readings coincide: `smoothMonogenicOnNhd_congr` shows the
predicate then only sees `f|_Ω`, and `smoothMonogenicOnNhd_iff_of_isOpen` presents it in the
classical form "smooth on `Ω`, with `D f = 0` on `Ω`". -/
def SmoothMonogenicOnNhd (f : EuclideanPoint n → EuclideanCliffordAlgebra n)
    (Ω : Set (EuclideanPoint n)) : Prop :=
  ∀ x ∈ Ω, SmoothMonogenicAt f x

/-- **On an open set, monogenicity on a neighbourhood is the classical notion**: smooth on
`Ω`, and annihilated by the Dirac operator on `Ω`.

The right-hand side is the shape the module docstring rejects as a *definition*; as a theorem
about open `Ω` it is exactly right, and it is why the pointwise definition costs no content.
Every theorem below that wants the classical form obtains it here. -/
theorem smoothMonogenicOnNhd_iff_of_isOpen (hΩ : IsOpen Ω) :
    SmoothMonogenicOnNhd f Ω ↔ CliffordSmoothOn f Ω ∧ Set.EqOn (smoothDirac f) 0 Ω := by
  rw [cliffordSmoothOn_iff_forall_cliffordSmoothAt hΩ]
  exact ⟨fun h => ⟨fun x hx => (h x hx).1, fun x hx => (h x hx).2⟩,
    fun h x hx => ⟨h.1 x hx, h.2 hx⟩⟩

/-- **Local monogenicity on `Set.univ` is global monogenicity.** -/
@[simp]
theorem smoothMonogenicOnNhd_univ : SmoothMonogenicOnNhd f Set.univ ↔ SmoothMonogenic f := by
  rw [smoothMonogenicOnNhd_iff_of_isOpen isOpen_univ, SmoothMonogenic, cliffordSmoothOn_univ,
    Set.eqOn_univ]

/-- A globally monogenic function is monogenic at every point. -/
theorem SmoothMonogenic.smoothMonogenicAt (hf : SmoothMonogenic f) (x : EuclideanPoint n) :
    SmoothMonogenicAt f x :=
  ⟨hf.1.cliffordSmoothAt x, congrFun hf.2 x⟩

/-- A globally monogenic function is monogenic on a neighbourhood of every set.  `Ω` is
arbitrary and this is sound, which it would not be for a predicate claiming something about
`f|_Ω`: the conclusion is a statement about `f` near each point of `Ω`, and that is exactly
what the hypothesis supplies. -/
theorem SmoothMonogenic.smoothMonogenicOnNhd (hf : SmoothMonogenic f)
    (Ω : Set (EuclideanPoint n)) : SmoothMonogenicOnNhd f Ω :=
  fun x _ => hf.smoothMonogenicAt x

/-- Monogenicity on a neighbourhood is monotone in the set.  Again no openness is needed, and
for the same reason: `Ω' ⊆ Ω` hands over the germ condition at each point of `Ω'`, and on a
smaller set the predicate is a weaker statement about the same function. -/
theorem SmoothMonogenicOnNhd.mono (hf : SmoothMonogenicOnNhd f Ω) (h : Ω' ⊆ Ω) :
    SmoothMonogenicOnNhd f Ω' :=
  fun x hx => hf x (h hx)

/-! ## The smooth operators are local

`smoothPartial` differentiates along a coordinate line and so is local in spirit; the
lemmas below make that precise, for it and for the two operators built from it.  They are
what lets the global theory be reused verbatim on an open set.
-/

/-- Coordinate differentiation only sees the germ of its argument. -/
theorem smoothPartial_congr_of_eventuallyEq (i : Fin n) (h : f =ᶠ[𝓝 x] g) :
    smoothPartial i f x = smoothPartial i g x := by
  have htendsto : Filter.Tendsto (Function.update x i) (𝓝 (x i)) (𝓝 x) := by
    have hcont : Filter.Tendsto (Function.update x i) (𝓝 (x i))
        (𝓝 (Function.update x i (x i))) := (hasDerivAt_update x i (x i)).continuousAt
    rwa [Function.update_eq_self i x] at hcont
  have hline : ∀ s : Finset (Fin n),
      (fun t : ℝ => euclideanCliffordCoordinateEquiv n (f (Function.update x i t)) s) =ᶠ[𝓝 (x i)]
        fun t : ℝ => euclideanCliffordCoordinateEquiv n (g (Function.update x i t)) s := by
    intro s
    filter_upwards [htendsto.eventually h] with t ht
    rw [ht]
  simp only [smoothPartial]
  exact congrArg _ (funext fun s => (hline s).deriv_eq)

/-- Coordinate derivatives of functions that agree near `x` agree near `x`. -/
theorem smoothPartial_eventuallyEq_of_eventuallyEq (i : Fin n) (h : f =ᶠ[𝓝 x] g) :
    smoothPartial i f =ᶠ[𝓝 x] smoothPartial i g := by
  filter_upwards [Filter.Eventually.eventually_nhds h] with y hy
  exact smoothPartial_congr_of_eventuallyEq i hy

/-- The Dirac operator only sees the germ of its argument. -/
theorem smoothDirac_congr_of_eventuallyEq (h : f =ᶠ[𝓝 x] g) :
    smoothDirac f x = smoothDirac g x :=
  Finset.sum_congr rfl fun i _ => by
    rw [smoothPartial_congr_of_eventuallyEq i h]

/-- The Laplacian only sees the germ of its argument. -/
theorem smoothLaplacian_congr_of_eventuallyEq (h : f =ᶠ[𝓝 x] g) :
    smoothLaplacian f x = smoothLaplacian g x := by
  have hcoord : cliffordCoordinatesL2 f =ᶠ[𝓝 ((euclideanSpaceEquiv n).symm x)]
      cliffordCoordinatesL2 g := by
    have htendsto : Filter.Tendsto (euclideanSpaceEquiv n)
        (𝓝 ((euclideanSpaceEquiv n).symm x)) (𝓝 x) := by
      have hcont : Filter.Tendsto (euclideanSpaceEquiv n)
          (𝓝 ((euclideanSpaceEquiv n).symm x))
          (𝓝 (euclideanSpaceEquiv n ((euclideanSpaceEquiv n).symm x))) :=
        (euclideanSpaceEquiv n).continuous.continuousAt
      rwa [ContinuousLinearEquiv.apply_symm_apply] at hcont
    filter_upwards [htendsto.eventually h] with y hy
    simp only [cliffordCoordinatesL2, cliffordCoordinates_apply, hy]
  simp only [smoothLaplacian]
  exact congrArg _ (InnerProductSpace.laplacian_congr_nhds hcoord).eq_of_nhds

/-- On an open set, coordinate differentiation only sees the restriction of its argument. -/
theorem smoothPartial_eqOn_of_eqOn (hΩ : IsOpen Ω) (h : Set.EqOn f g Ω) (i : Fin n) :
    Set.EqOn (smoothPartial i f) (smoothPartial i g) Ω := fun _ hx =>
  smoothPartial_congr_of_eventuallyEq i (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) h)

/-- On an open set, the Dirac operator only sees the restriction of its argument. -/
theorem smoothDirac_eqOn_of_eqOn (hΩ : IsOpen Ω) (h : Set.EqOn f g Ω) :
    Set.EqOn (smoothDirac f) (smoothDirac g) Ω := fun _ hx =>
  smoothDirac_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) h)

/-- On an open set, the Laplacian only sees the restriction of its argument. -/
theorem smoothLaplacian_eqOn_of_eqOn (hΩ : IsOpen Ω) (h : Set.EqOn f g Ω) :
    Set.EqOn (smoothLaplacian f) (smoothLaplacian g) Ω := fun _ hx =>
  smoothLaplacian_congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) h)

/-- **Monogenicity at a point only sees the germ of its argument.**  This is the exact sense
in which local monogenicity is local, and the reason the set-level predicate is `OnNhd` and
not `On`: a germ condition at each point of `Ω` is a condition on `f` near `Ω`. -/
theorem SmoothMonogenicAt.congr_of_eventuallyEq (hf : SmoothMonogenicAt f x)
    (h : f =ᶠ[𝓝 x] g) : SmoothMonogenicAt g x := by
  refine ⟨ContDiffAt.congr_of_eventuallyEq hf.1 ?_, ?_⟩
  · filter_upwards [h] with y hy
    simp only [cliffordCoordinates_apply, hy]
  · rw [← smoothDirac_congr_of_eventuallyEq h]
    exact hf.2

/-- **On an open set, monogenicity on a neighbourhood only sees the restriction of its
argument.**  The locality that the `OnNhd` name withholds in general is restored exactly when
`Ω` is open — which every substantive theorem of this file assumes — so on the sets the
classical theory speaks about, "monogenic on `Ω`" is a property of `f|_Ω` after all. -/
theorem smoothMonogenicOnNhd_congr (hΩ : IsOpen Ω) (h : Set.EqOn f g Ω) :
    SmoothMonogenicOnNhd f Ω ↔ SmoothMonogenicOnNhd g Ω := by
  rw [smoothMonogenicOnNhd_iff_of_isOpen hΩ, smoothMonogenicOnNhd_iff_of_isOpen hΩ]
  exact ⟨fun hf => ⟨hf.1.congr h, (smoothDirac_eqOn_of_eqOn hΩ h).symm.trans hf.2⟩,
    fun hg => ⟨hg.1.congr h.symm, (smoothDirac_eqOn_of_eqOn hΩ h).trans hg.2⟩⟩

/-! ## The smooth extension lemma

The bridge from the local theory to the global one.  A function smooth on an open `Ω`
cannot in general be extended smoothly to all of `ℝⁿ`, but that is not needed: it is enough
to extend it *near each point*, which a bump-function cut-off does.  Since the three smooth
operators are local, every global identity then transfers to `Ω` pointwise.
-/

/-- The extension lemma at any regularity `m`, stated on coordinate representations: a
function whose coordinate representation is `C^m` on an open `Ω` agrees near each point of `Ω`
with one whose coordinate representation is globally `C^m`.

The extension is `Set.indicator Ω (fun y => φ y • f♭ y)` for a `ContDiffBump` `φ` centred
at `x` whose support is contained in a ball inside `Ω`: on `Ω` it is `C^m` because `f♭` is,
and off the support of `φ` it vanishes identically. -/
theorem exists_contDiff_cliffordCoordinates_eventuallyEq {m : ℕ∞}
    (hf : ContDiffOn ℝ m (cliffordCoordinates f) Ω) (hΩ : IsOpen Ω) (hx : x ∈ Ω) :
    ∃ g : EuclideanPoint n → EuclideanCliffordAlgebra n,
      ContDiff ℝ m (cliffordCoordinates g) ∧ f =ᶠ[𝓝 x] g := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x hx
  set φ : ContDiffBump x :=
    { rIn := r / 4
      rOut := r / 2
      rIn_pos := by linarith
      rIn_lt_rOut := by linarith } with hφ
  set G : EuclideanPoint n → EuclideanCliffordCoordinates n :=
    Set.indicator Ω (fun y => φ y • cliffordCoordinates f y) with hG
  have hGsmooth : ContDiff ℝ m G := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ Ω
    · have hlocal : G =ᶠ[𝓝 y] fun z => φ z • cliffordCoordinates f z :=
        Filter.eventuallyEq_of_mem (hΩ.mem_nhds hy) fun z hz => Set.indicator_of_mem hz _
      exact ContDiffAt.congr_of_eventuallyEq
        (φ.contDiff.contDiffAt.smul (hf.contDiffAt (hΩ.mem_nhds hy))) hlocal
    · have hout : ∀ z ∉ Metric.closedBall x φ.rOut, G z = 0 := by
        intro z hz
        have hdist : φ.rOut ≤ dist z x := by
          simp only [Metric.mem_closedBall, not_le] at hz
          exact hz.le
        have hzφ : φ z = 0 := φ.zero_of_le_dist hdist
        by_cases hzΩ : z ∈ Ω
        · rw [hG, Set.indicator_of_mem hzΩ, hzφ, zero_smul]
        · rw [hG, Set.indicator_of_notMem hzΩ]
      have hlt : φ.rOut < r := by
        rw [hφ]
        linarith
      have hy' : y ∉ Metric.closedBall x φ.rOut := fun hmem =>
        hy (hball (Metric.closedBall_subset_ball hlt hmem))
      have hlocal : G =ᶠ[𝓝 y] fun _ => (0 : EuclideanCliffordCoordinates n) :=
        Filter.eventuallyEq_of_mem
          (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy') hout
      exact ContDiffAt.congr_of_eventuallyEq contDiffAt_const hlocal
  refine ⟨fun y => (euclideanCliffordCoordinateEquiv n).symm (G y), ?_, ?_⟩
  · have hcoord : cliffordCoordinates
        (fun y => (euclideanCliffordCoordinateEquiv n).symm (G y)) = G := by
      funext y
      simp
    rw [hcoord]
    exact hGsmooth
  · filter_upwards [φ.eventuallyEq_one, hΩ.mem_nhds hx] with y hy1 hyΩ
    rw [hG, Set.indicator_of_mem hyΩ]
    simp [hy1]

/-- **A function smooth on an open set agrees near each of its points with a globally
smooth function**: the `C^∞` case of `exists_contDiff_cliffordCoordinates_eventuallyEq`. -/
theorem CliffordSmoothOn.exists_cliffordSmooth_eventuallyEq (hf : CliffordSmoothOn f Ω)
    (hΩ : IsOpen Ω) (hx : x ∈ Ω) :
    ∃ g : EuclideanPoint n → EuclideanCliffordAlgebra n, CliffordSmooth g ∧ f =ᶠ[𝓝 x] g :=
  exists_contDiff_cliffordCoordinates_eventuallyEq hf hΩ hx

/-- **A function `C^k` on an open set agrees near each of its points with a globally `C^k`
function**: the finite-regularity case of `exists_contDiff_cliffordCoordinates_eventuallyEq`. -/
theorem CliffordContDiffOn.exists_cliffordContDiff_eventuallyEq {k : ℕ}
    (hf : CliffordContDiffOn k f Ω) (hΩ : IsOpen Ω) (hx : x ∈ Ω) :
    ∃ g : EuclideanPoint n → EuclideanCliffordAlgebra n, CliffordContDiff k g ∧ f =ᶠ[𝓝 x] g :=
  exists_contDiff_cliffordCoordinates_eventuallyEq hf hΩ hx

/-! ## Local smoothness of the coordinate derivatives -/

/-- Coordinate differentiation preserves smoothness on an open set. -/
theorem CliffordSmoothOn.smoothPartial (hf : CliffordSmoothOn f Ω) (hΩ : IsOpen Ω)
    (i : Fin n) : CliffordSmoothOn (smoothPartial i f) Ω := by
  rw [cliffordSmoothOn_iff_forall_cliffordSmoothAt hΩ]
  intro x hx
  obtain ⟨g, hg, hfg⟩ := hf.exists_cliffordSmooth_eventuallyEq hΩ hx
  have hpartial : CliffordAnalysis.smoothPartial i f =ᶠ[𝓝 x]
      CliffordAnalysis.smoothPartial i g := by
    filter_upwards [Filter.Eventually.eventually_nhds hfg] with y hy
    exact smoothPartial_congr_of_eventuallyEq i hy
  refine ContDiffAt.congr_of_eventuallyEq
    ((CliffordSmooth.smoothPartial hg i).cliffordSmoothAt x) ?_
  exact hpartial.fun_comp _

/-- Iterated coordinate derivatives of a smooth function are smooth. -/
theorem CliffordSmooth.smoothPartialWord {m : ℕ}
    {g : EuclideanPoint m → EuclideanCliffordAlgebra m} (hg : CliffordSmooth g) :
    ∀ L : List (Fin m), CliffordSmooth (CliffordAnalysis.smoothPartialWord L g)
  | [] => hg
  | i :: L => (hg.smoothPartialWord L).smoothPartial i

/-- Iterated coordinate derivatives preserve smoothness on an open set. -/
theorem CliffordSmoothOn.smoothPartialWord {m : ℕ}
    {f : EuclideanPoint m → EuclideanCliffordAlgebra m} {U : Set (EuclideanPoint m)}
    (hf : CliffordSmoothOn f U) (hU : IsOpen U) :
    ∀ L : List (Fin m), CliffordSmoothOn (CliffordAnalysis.smoothPartialWord L f) U
  | [] => hf
  | i :: L => (hf.smoothPartialWord hU L).smoothPartial hU i

/-! ## The local Dirac square -/

/-- **The Dirac operator squares to minus the Laplacian on an open set**, `D² f = -Δ f` on
`Ω`, for a function smooth only on `Ω`.

The Clifford-algebra content is not repeated: the global `smoothDirac_sq` is applied to a
local smooth extension and transported back by the locality of `smoothDirac` and
`smoothLaplacian`. -/
theorem CliffordSmoothOn.smoothDirac_smoothDirac_eqOn (hf : CliffordSmoothOn f Ω)
    (hΩ : IsOpen Ω) :
    Set.EqOn (smoothDirac (smoothDirac f)) (-smoothLaplacian f) Ω := by
  intro x hx
  obtain ⟨g, hg, hfg⟩ := hf.exists_cliffordSmooth_eventuallyEq hΩ hx
  have hdirac : smoothDirac f =ᶠ[𝓝 x] smoothDirac g := by
    filter_upwards [Filter.Eventually.eventually_nhds hfg] with y hy
    exact smoothDirac_congr_of_eventuallyEq hy
  calc smoothDirac (smoothDirac f) x
      = smoothDirac (smoothDirac g) x := smoothDirac_congr_of_eventuallyEq hdirac
    _ = -smoothLaplacian g x := by rw [smoothDirac_sq hg]; rfl
    _ = (-smoothLaplacian f) x := by
        rw [Pi.neg_apply, smoothLaplacian_congr_of_eventuallyEq hfg]

/-- **The Dirac square on an open set at `C²`**: `D² f = -Δ f` on `Ω` for a function only `C²`
on `Ω` — the classical statement at its classical regularity.  The global
`smoothDirac_sq_of_cliffordContDiff` is applied to a local `C²` extension and transported back
by locality. -/
theorem CliffordContDiffOn.smoothDirac_smoothDirac_eqOn (hf : CliffordContDiffOn 2 f Ω)
    (hΩ : IsOpen Ω) :
    Set.EqOn (smoothDirac (smoothDirac f)) (-smoothLaplacian f) Ω := by
  intro x hx
  obtain ⟨g, hg, hfg⟩ := hf.exists_cliffordContDiff_eventuallyEq hΩ hx
  have hdirac : smoothDirac f =ᶠ[𝓝 x] smoothDirac g := by
    filter_upwards [Filter.Eventually.eventually_nhds hfg] with y hy
    exact smoothDirac_congr_of_eventuallyEq hy
  calc smoothDirac (smoothDirac f) x
      = smoothDirac (smoothDirac g) x := smoothDirac_congr_of_eventuallyEq hdirac
    _ = -smoothLaplacian g x := by rw [smoothDirac_sq_of_cliffordContDiff hg]; rfl
    _ = (-smoothLaplacian f) x := by
        rw [Pi.neg_apply, smoothLaplacian_congr_of_eventuallyEq hfg]

/-! ## Monogenic on `Ω` implies harmonic on `Ω` -/

/-- A function monogenic on an open set has vanishing Laplacian there.  This is the
statement in the library's own Clifford-valued terms; `SmoothMonogenicOnNhd.harmonicOnNhd`
below is the same fact against mathlib's harmonicity. -/
theorem SmoothMonogenicOnNhd.smoothLaplacian_eqOn_zero (hf : SmoothMonogenicOnNhd f Ω)
    (hΩ : IsOpen Ω) : Set.EqOn (smoothLaplacian f) 0 Ω := by
  obtain ⟨hsmooth, hdiracOn⟩ := (smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hf
  intro x hx
  have hzero : smoothDirac (smoothDirac f) x = 0 := by
    have hdirac : smoothDirac f =ᶠ[𝓝 x] 0 :=
      Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) hdiracOn
    rw [smoothDirac_congr_of_eventuallyEq hdirac, smoothDirac_zero, Pi.zero_apply]
  have hsq := hsmooth.smoothDirac_smoothDirac_eqOn hΩ hx
  rw [hzero, Pi.neg_apply, eq_comm, neg_eq_zero] at hsq
  simpa using hsq

/-- **Vanishing Laplacian implies harmonic, locally.**  The local counterpart of
`harmonicAt_of_smoothLaplacian_eq_zero`, with no monogenicity in sight.

Harmonicity is stated for the coordinate representation read on mathlib's Euclidean inner
product space, so the point `y` lives there and the hypothesis is that it corresponds to a
point of `Ω`. -/
theorem harmonicAt_of_smoothLaplacian_eqOn_zero (hf : CliffordContDiffOn 2 f Ω)
    (hΩ : IsOpen Ω) (hlap : Set.EqOn (smoothLaplacian f) 0 Ω)
    {y : EuclideanSpace ℝ (Fin n)} (hy : euclideanSpaceEquiv n y ∈ Ω) :
    InnerProductSpace.HarmonicAt (cliffordCoordinatesL2 f) y := by
  have hpre : IsOpen ((euclideanSpaceEquiv n) ⁻¹' Ω) :=
    hΩ.preimage (euclideanSpaceEquiv n).continuous
  refine ⟨?_, ?_⟩
  · exact ContDiffAt.comp y (ContDiffOn.contDiffAt hf (hΩ.mem_nhds hy))
      ((euclideanSpaceEquiv n : EuclideanSpace ℝ (Fin n) →L[ℝ]
        EuclideanPoint n).contDiff.contDiffAt)
  · refine Filter.eventuallyEq_of_mem (hpre.mem_nhds hy) fun z hz => ?_
    have hz' : euclideanSpaceEquiv n z ∈ Ω := hz
    have hlz := hlap hz'
    rw [smoothLaplacian, ContinuousLinearEquiv.symm_apply_apply] at hlz
    have := congrArg (euclideanCliffordCoordinateEquiv n) hlz
    simpa using this

/-- **Monogenic implies harmonic, at a point of the open set `Ω`.** -/
theorem SmoothMonogenicOnNhd.harmonicAt (hf : SmoothMonogenicOnNhd f Ω) (hΩ : IsOpen Ω)
    {y : EuclideanSpace ℝ (Fin n)} (hy : euclideanSpaceEquiv n y ∈ Ω) :
    InnerProductSpace.HarmonicAt (cliffordCoordinatesL2 f) y :=
  harmonicAt_of_smoothLaplacian_eqOn_zero
    (((smoothMonogenicOnNhd_iff_of_isOpen hΩ).1 hf).1.cliffordContDiffOn 2) hΩ
    (hf.smoothLaplacian_eqOn_zero hΩ) hy

/-- **If `f` is monogenic on an open set `Ω`, then `f` is harmonic on `Ω`.**

This is the first theorem of Clifford analysis, and the statement finding `F8` of
`docs/audit-smooth.md` records the library as having been unable to make.  Harmonicity is
mathlib's `InnerProductSpace.HarmonicOnNhd`, applied to the finite real coordinate
representation of `f` read on `EuclideanSpace ℝ (Fin n)`; the set is the copy of `Ω` in
that model.

Hypothesis and conclusion carry the same `OnNhd`, and for the same reason: mathlib's
`HarmonicOnNhd` is likewise a germ condition at each point of the set.  With `Ω` open both
reduce to their classical readings — see `smoothMonogenicOnNhd_iff_of_isOpen` for the
hypothesis. -/
theorem SmoothMonogenicOnNhd.harmonicOnNhd (hf : SmoothMonogenicOnNhd f Ω) (hΩ : IsOpen Ω) :
    InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 f)
      ((euclideanSpaceEquiv n) ⁻¹' Ω) :=
  fun _ hy => hf.harmonicAt hΩ hy

/-- **If `f` is `C²` on an open set `Ω` and `D f = 0` there, then `f` is harmonic on `Ω`** —
the first theorem of Clifford analysis at the regularity mathlib's `HarmonicOnNhd` itself
requires, closing the local half of finding `F5` of `docs/audit-smooth.md`.  The hypothesis is
the classical one written out, not a new monogenicity predicate: `SmoothMonogenicOnNhd` stays
the `C^∞` notion. -/
theorem CliffordContDiffOn.harmonicOnNhd (hf : CliffordContDiffOn 2 f Ω) (hΩ : IsOpen Ω)
    (hD : Set.EqOn (smoothDirac f) 0 Ω) :
    InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 f)
      ((euclideanSpaceEquiv n) ⁻¹' Ω) := by
  have hlap : Set.EqOn (smoothLaplacian f) 0 Ω := by
    intro x hx
    have hzero : smoothDirac (smoothDirac f) x = 0 := by
      have hdirac : smoothDirac f =ᶠ[𝓝 x] 0 :=
        Filter.eventuallyEq_of_mem (hΩ.mem_nhds hx) hD
      rw [smoothDirac_congr_of_eventuallyEq hdirac, smoothDirac_zero, Pi.zero_apply]
    have hsq := hf.smoothDirac_smoothDirac_eqOn hΩ hx
    rw [hzero, Pi.neg_apply, eq_comm, neg_eq_zero] at hsq
    simpa using hsq
  exact fun _ hy => harmonicAt_of_smoothLaplacian_eqOn_zero hf hΩ hlap hy

/-- **Monogenic implies harmonic at `C²`, globally**: a `C²` function annihilated by the Dirac
operator has a harmonic coordinate representation.  The `Ω = Set.univ` case of
`CliffordContDiffOn.harmonicOnNhd`. -/
theorem harmonicAt_of_cliffordContDiff (hf : CliffordContDiff 2 f) (hD : smoothDirac f = 0)
    (y : EuclideanSpace ℝ (Fin n)) :
    InnerProductSpace.HarmonicAt (cliffordCoordinatesL2 f) y :=
  CliffordContDiffOn.harmonicOnNhd (cliffordContDiffOn_univ.2 hf) isOpen_univ
    (fun x _ => congrFun hD x) y (Set.mem_univ _)

/-- The global theorem is the `Ω = Set.univ` case of the local one: nothing was lost in
passing to the local layer. -/
theorem SmoothMonogenic.harmonicOnNhd_univ (hf : SmoothMonogenic f) :
    InnerProductSpace.HarmonicOnNhd (cliffordCoordinatesL2 f) Set.univ :=
  fun _ _ => (hf.smoothMonogenicOnNhd Set.univ).harmonicAt isOpen_univ (Set.mem_univ _)

end CliffordAnalysis
