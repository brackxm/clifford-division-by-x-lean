/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Internal direct sums inside a submodule

A family of submodules of `M` that is independent and whose supremum is a submodule `p` decomposes
`p` as an internal direct sum.  mathlib's `DirectSum.IsInternal` is stated for a family whose
supremum is `⊤`, so the statement has to be read inside `↥p`, with each piece pulled back along
`p.subtype`.  This file does that transport once, generically.

It exists because the Fischer decompositions of this library are of exactly that shape: the pieces
`Xˢ·M_{d-s}` and `|x|^{2j}·H_{d-2j}` are submodules of the *whole* polynomial space whose
supremum is the degree-`d` homogeneous piece, not `⊤`.

Nothing here is Clifford-specific, and nothing here is new mathematics: it is
`Submodule.map_comap_subtype` and injectivity of `Submodule.map` along an injective map, arranged
so that the two Fischer files can state `DirectSum.IsInternal` without repeating the argument.
Also here, for the regrouped Fischer decompositions: grouping an independent finite family along
the fibres of a map keeps it independent in a modular lattice (`iSupIndep.iSup_fiber`).

For an internal direct sum `h : DirectSum.IsInternal N`, the projection layer: the decomposition
`h.equiv : ⨁ᵢ Nᵢ ≃ M`, the projections `h.proj i` onto the pieces (`proj_of_mem`,
`eq_finsum_proj`: `v = ∑ᶠ i, proj i v`), the map `h.lift F` given by maps `Fᵢ` on the pieces
(`lift_of_mem`), and `linearMap_ext`: maps agreeing on the pieces are equal.  The joint eigenspace
decompositions of `ClassicalAnalysis/Operator/LadderOperators.lean` are built on it.

Field-generic dimension counts: the dimension of the sum of an independent finite family is the sum
of the dimensions (`finrank_iSup_of_iSupIndep`), a family whose dimensions add up to at most that
of its sum is independent (`iSupIndep_of_sum_finrank_le`), a map injective on a subspace keeps its
dimension (`finrank_map_of_injOn`), and independence pulls back along an injective map
(`iSupIndep_of_iSupIndep_map`).
-/

@[expose] public section

namespace ClassicalAnalysis

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- Independence is inherited by the pullbacks along a submodule inclusion: an element of the
pullback that lies in the supremum of the others has an image doing the same, and the image
determines it. -/
theorem iSupIndep_comap_subtype {ι : Type*} {p : Submodule R M} {A : ι → Submodule R M}
    (hA : iSupIndep A) :
    iSupIndep fun i => (A i).comap p.subtype := by
  rw [iSupIndep_def] at hA ⊢
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hrest
  have hmem : (x : M) ∈ ⨆ (j) (_ : j ≠ i), A j := by
    have hle : (⨆ (j) (_ : j ≠ i), (A j).comap p.subtype) ≤
        (⨆ (j) (_ : j ≠ i), A j).comap p.subtype :=
      iSup_le fun j => iSup_le fun hj => Submodule.comap_mono (le_iSup₂ (f := fun j _ => A j) j hj)
    exact hle hrest
  exact Subtype.ext (Submodule.disjoint_def.mp (hA i) (x : M) hx hmem)

/-- If a family of submodules of `M` has supremum `p`, its pullbacks to `↥p` have supremum `⊤`.
Proved by pushing forward: `Submodule.map p.subtype` is injective, and it takes both sides
to `p`.

`A i ≤ p` is not a hypothesis: it follows from `hsup` by `le_iSup`, and requiring it separately
only made every call site discharge it twice. -/
theorem iSup_comap_subtype_eq_top {ι : Type*} {p : Submodule R M} {A : ι → Submodule R M}
    (hsup : ⨆ i, A i = p) :
    (⨆ i, (A i).comap p.subtype) = ⊤ := by
  have hle : ∀ i, A i ≤ p := fun i => hsup ▸ le_iSup A i
  refine Submodule.map_injective_of_injective p.injective_subtype ?_
  rw [Submodule.map_iSup, Submodule.map_subtype_top]
  calc
    ⨆ i, Submodule.map p.subtype ((A i).comap p.subtype)
        = ⨆ i, p ⊓ A i := by
          exact iSup_congr fun i => Submodule.map_comap_subtype p (A i)
    _ = ⨆ i, A i := iSup_congr fun i => inf_eq_right.mpr (hle i)
    _ = p := hsup

/-- **An independent family with supremum `p` decomposes `p` as an internal direct sum.**  This is
the `DirectSum.IsInternal` reading of "independent, and they span `p`", taken inside `↥p` because
that is where mathlib's predicate lives. -/
theorem directSum_isInternal_comap_subtype
    {ι : Type*} [DecidableEq ι] {p : Submodule R M} {A : ι → Submodule R M}
    (hindep : iSupIndep A) (hsup : ⨆ i, A i = p) :
    DirectSum.IsInternal fun i => (A i).comap p.subtype :=
  (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨iSupIndep_comap_subtype hindep, iSup_comap_subtype_eq_top hsup⟩

/-- Grouping an independent finite family along the fibres of a map gives an independent family:
the fibre suprema `⨆_{φ i = k} t i` are independent.  Needs modularity. -/
theorem iSupIndep.iSup_fiber {ι κ α : Type*} [CompleteLattice α] [IsModularLattice α]
    [Fintype ι] [Fintype κ] {t : ι → α} (ht : iSupIndep t) (φ : ι → κ) :
    iSupIndep fun k => ⨆ (i) (_ : φ i = k), t i := by
  classical
  have hsup : ∀ (p : ι → Prop) [DecidablePred p],
      ⨆ (i) (_ : p i), t i = (Finset.univ.filter p).sup t := by
    intro p _
    simp [Finset.sup_eq_iSup]
  rw [iSupIndep_iff_supIndep_univ, Finset.supIndep_iff_disjoint_erase]
  intro k _
  have hrest : (Finset.univ.erase k).sup (fun k => ⨆ (i) (_ : φ i = k), t i) ≤
      (Finset.univ.filter fun i => φ i ≠ k).sup t := by
    refine Finset.sup_le fun k' hk' => ?_
    rw [hsup]
    refine Finset.sup_mono fun i hi => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hi hk' ⊢
    rw [hi]
    exact hk'.1
  refine Disjoint.mono_right hrest ?_
  rw [hsup]
  exact (ht.supIndep' Finset.univ).disjoint_sup_sup (Finset.subset_univ _)
    (Finset.subset_univ _) (Finset.disjoint_filter.mpr fun _ _ h h' => h' h)

end ClassicalAnalysis

/-! ### The projections of an internal direct sum -/

namespace DirectSum.IsInternal

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι]
  {N : ι → Submodule R M} (h : DirectSum.IsInternal N)

/-- The decomposition `⨁ᵢ Nᵢ ≃ M` of an internal direct sum. -/
noncomputable abbrev equiv : (DirectSum ι fun i => N i) ≃ₗ[R] M :=
  LinearEquiv.ofBijective (DirectSum.coeLinearMap N) h

theorem equiv_symm_of_mem {i : ι} {v : M} (hv : v ∈ N i) :
    h.equiv.symm v = DirectSum.lof R ι (fun i => N i) i ⟨v, hv⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  change v = DirectSum.coeLinearMap N (DirectSum.of (fun i => N i) i ⟨v, hv⟩)
  rw [DirectSum.coeLinearMap_of]

include h in
/-- **Induction over the pieces**: a property of `M` closed under addition, true for `0` and for
the vectors of every piece, holds everywhere. -/
theorem induction_on {motive : M → Prop} (zero : motive 0)
    (mem : ∀ i, ∀ v ∈ N i, motive v) (add : ∀ x y, motive x → motive y → motive (x + y))
    (v : M) : motive v := by
  obtain ⟨x, rfl⟩ := h.equiv.surjective v
  induction x using DirectSum.induction_on with
  | zero => simpa using zero
  | of i y =>
    change motive (DirectSum.coeLinearMap N (DirectSum.of (fun i => N i) i y))
    rw [DirectSum.coeLinearMap_of]
    exact mem i y y.2
  | add x y hx hy => simpa only [map_add] using add _ _ hx hy

include h in
/-- Two linear maps out of `M` agreeing on every piece are equal. -/
theorem linearMap_ext {P : Type*} [AddCommMonoid P] [Module R P] {L L' : M →ₗ[R] P}
    (hL : ∀ i, ∀ v ∈ N i, L v = L' v) : L = L' :=
  LinearMap.ext <| h.induction_on (by simp) hL fun x y hx hy => by simp [hx, hy]

/-- **The map out of `M` given on the pieces**: `lift F v = F i v` for `v ∈ Nᵢ`. -/
noncomputable def lift {P : Type*} [AddCommMonoid P] [Module R P] (F : ∀ i, N i →ₗ[R] P) :
    M →ₗ[R] P :=
  DirectSum.toModule R ι P F ∘ₗ h.equiv.symm.toLinearMap

theorem lift_of_mem {P : Type*} [AddCommMonoid P] [Module R P] (F : ∀ i, N i →ₗ[R] P) {i : ι}
    {v : M} (hv : v ∈ N i) : h.lift F v = F i ⟨v, hv⟩ := by
  simp only [lift, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    h.equiv_symm_of_mem hv, DirectSum.toModule_lof]

/-- **The projection** onto `Nᵢ` along the other pieces. -/
noncomputable def proj (i : ι) : Module.End R M :=
  (N i).subtype ∘ₗ DirectSum.component R ι (fun i => N i) i ∘ₗ h.equiv.symm.toLinearMap

theorem proj_of_mem (i : ι) {j : ι} {v : M} (hv : v ∈ N j) :
    h.proj i v = if j = i then v else 0 := by
  simp only [proj, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    Submodule.coe_subtype, ← DirectSum.apply_eq_component]
  split_ifs with hji
  · subst hji; rw [h.ofBijective_coeLinearMap_of_mem hv]
  · rw [h.ofBijective_coeLinearMap_of_mem_ne hji hv, Submodule.coe_zero]

theorem proj_mem (i : ι) (v : M) : h.proj i v ∈ N i := by
  simp only [proj, LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
  exact Subtype.mem _

theorem proj_eq_self {i : ι} {v : M} (hv : v ∈ N i) : h.proj i v = v := by
  simp [h.proj_of_mem i hv]

theorem proj_eq_zero {i j : ι} (hij : j ≠ i) {v : M} (hv : v ∈ N j) : h.proj i v = 0 := by
  simp [h.proj_of_mem i hv, hij]

/-- **`v = ∑ᵢ proj i v`**, a finite sum. -/
theorem eq_finsum_proj (v : M) :
    (Function.support fun i => h.proj i v).Finite ∧ v = ∑ᶠ i, h.proj i v := by
  refine h.induction_on
    (motive := fun v => (Function.support fun i => h.proj i v).Finite ∧ v = ∑ᶠ i, h.proj i v)
    (by simp) (fun j v hv => ?_) (fun x y hx hy => ?_) v
  · have hs : (Function.support fun i => h.proj i v) ⊆ {j} := by
      intro i hi
      by_contra hij
      exact hi (h.proj_eq_zero (Ne.symm hij) hv)
    refine ⟨(Set.finite_singleton j).subset hs, ?_⟩
    rw [finsum_eq_single _ j fun i hij => h.proj_eq_zero (Ne.symm hij) hv, h.proj_eq_self hv]
  · simp only [map_add]
    refine ⟨(hx.1.union hy.1).subset (Function.support_add _ _), ?_⟩
    rw [finsum_add_distrib hx.1 hy.1, ← hx.2, ← hy.2]

end DirectSum.IsInternal

namespace ClassicalAnalysis

/-! ### Dimensions of independent families -/

section Finrank

open Module

variable {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [AddCommGroup W]
  [Module K W]

/-- The dimension of the sum of an independent finite family of finite-dimensional subspaces is
the sum of their dimensions. -/
theorem finrank_iSup_of_iSupIndep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → Submodule K V) [∀ i, FiniteDimensional K (U i)] (hU : iSupIndep U) :
    finrank K (⨆ i, U i : Submodule K V) = ∑ i, finrank K (U i) := by
  have hinj := hU.dfinsupp_lsum_injective
  rw [Submodule.iSup_eq_range_dfinsupp_lsum, LinearMap.finrank_range_of_inj hinj,
    (DFinsupp.linearEquivFunOnFintype (R := K) (M := fun i => U i)).finrank_eq,
    Module.finrank_pi_fintype]

/-- A finite family of finite-dimensional subspaces whose dimensions add up to at most the
dimension of their sum is independent. -/
theorem iSupIndep_of_sum_finrank_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ι → Submodule K V) [∀ i, FiniteDimensional K (U i)]
    (h : ∑ i, finrank K (U i) ≤ finrank K (⨆ i, U i : Submodule K V)) : iSupIndep U := by
  apply iSupIndep_of_dfinsupp_lsum_injective
  set L := DFinsupp.lsum ℕ (M := fun i => U i) fun i => (U i).subtype
  have : Module.Finite K (Π₀ i, U i) :=
    Module.Finite.equiv (DFinsupp.linearEquivFunOnFintype (R := K) (M := fun i => U i)).symm
  have hdom : finrank K (Π₀ i, U i) = ∑ i, finrank K (U i) := by
    rw [(DFinsupp.linearEquivFunOnFintype (R := K) (M := fun i => U i)).finrank_eq,
      Module.finrank_pi_fintype]
  have hrange : LinearMap.range L = ⨆ i, U i := (Submodule.iSup_eq_range_dfinsupp_lsum U).symm
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, hdom] at hrn
  have hker : finrank K (LinearMap.ker L) = 0 := by omega
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.finrank_eq_zero.mp hker

/-- A map injective on a subspace keeps its dimension. -/
theorem finrank_map_of_injOn (f : V →ₗ[K] W) (S : Submodule K V)
    (h : ∀ x ∈ S, f x = 0 → x = 0) : finrank K (S.map f) = finrank K S := by
  have hinj : Function.Injective (f ∘ₗ S.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (h x x.2 hx)
  rw [show S.map f = LinearMap.range (f ∘ₗ S.subtype) by
    rw [LinearMap.range_comp, Submodule.range_subtype], LinearMap.finrank_range_of_inj hinj]

end Finrank

/-- Independence pulls back along an injective linear map. -/
theorem iSupIndep_of_iSupIndep_map {R V W ι : Type*} [Semiring R] [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W] (g : V →ₗ[R] W) (hg : Function.Injective g)
    {N : ι → Submodule R V} (h : iSupIndep fun i => (N i).map g) : iSupIndep N := by
  intro i
  rw [Submodule.disjoint_def]
  intro x hx hx'
  have h1 : g x ∈ (N i).map g := Submodule.mem_map_of_mem hx
  have h2 : g x ∈ ⨆ (j) (_ : j ≠ i), (N j).map g := by
    have := Submodule.mem_map_of_mem (f := g) hx'
    simpa only [Submodule.map_iSup] using this
  have := Submodule.disjoint_def.1 (h i) _ h1 h2
  exact hg (this.trans (map_zero g).symm)

/-- **Pairwise trivial intersections do not make a sum direct** ([DSS92, II.2.3.4, p. 239], as
printed): over a field of characteristic `0`, four subspaces indexed by `{0, 1}²` with pairwise
trivial intersections can carry nonzero vectors with sum `0` — the lines through `(1, s_σ)`,
`s_σ = σ₀ + 2σ₁`, in `K²`, with the coefficients `(−1)^{σ₀+σ₁}`. -/
theorem not_forall_eq_zero_of_pairwise_inf_eq_bot (K : Type) [Field K] [CharZero K] :
    ¬ ∀ (V : Type) [AddCommGroup V] [Module K V] (M : (Fin 2 → Fin 2) → Submodule K V)
      (v : (Fin 2 → Fin 2) → V), (∀ σ τ, σ ≠ τ → M σ ⊓ M τ = ⊥) → (∀ σ, v σ ∈ M σ) →
        ∑ σ, v σ = 0 → ∀ σ, v σ = 0 := by
  intro H
  set s : (Fin 2 → Fin 2) → K := fun σ => ((σ 0 : ℕ) : K) + 2 * ((σ 1 : ℕ) : K) with hs
  have hinj : ∀ σ τ, s σ = s τ → σ = τ := by
    intro σ τ h
    have h' : ((σ 0 : ℕ) + 2 * (σ 1 : ℕ) : ℕ) = ((τ 0 : ℕ) + 2 * (τ 1 : ℕ) : ℕ) := by
      exact_mod_cast (show ((σ 0 : ℕ) : K) + 2 * ((σ 1 : ℕ) : K) =
        ((τ 0 : ℕ) : K) + 2 * ((τ 1 : ℕ) : K) from h)
    funext i
    fin_cases i <;> apply Fin.ext <;> simp <;> omega
  set u : (Fin 2 → Fin 2) → (Fin 2 → K) := fun σ => ![1, s σ]
  set c : (Fin 2 → Fin 2) → K := fun σ => (-1) ^ ((σ 0 : ℕ) + (σ 1 : ℕ))
  have hM : ∀ σ τ, σ ≠ τ → K ∙ u σ ⊓ K ∙ u τ = ⊥ := by
    intro σ τ hστ
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).1
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (Submodule.mem_inf.1 hx).2
    have h0 := congrFun hb 0
    have h1 := congrFun hb 1
    simp [u] at h0 h1
    subst h0
    have : b = 0 := by
      by_contra hb0
      exact hστ (hinj σ τ (mul_left_cancel₀ hb0 h1).symm)
    simp [this]
  have := H (Fin 2 → K) (fun σ => K ∙ u σ) (fun σ => c σ • u σ) hM
    (fun σ => Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)) ?_
    (fun _ => 0)
  · simp [c, u] at this
  · rw [← (piFinTwoEquiv fun _ => Fin 2).symm.sum_comp, Fintype.sum_prod_type]
    ext i
    fin_cases i <;> simp [Fin.sum_univ_two, c, u, s]

end ClassicalAnalysis
