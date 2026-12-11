/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.Algebra.InternalDirectSum
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# Kernels and adjoint images under an anisotropic form

The linear algebra behind every Fischer decomposition: if `T : M → N` and `S : N → M` are
adjoint for anisotropic forms (`h(v, v) = 0 ⇒ v = 0`) and keep finite-dimensional subspaces
`V ⊆ M`, `W ⊆ N`, then `V = (V ∩ ker T) ⊕ S(W)` (`sup_ker_map_adjoint_eq`,
`disjoint_ker_map_adjoint`).  The disjointness is the positivity `h(Sw, Sw) = h(w, TSw) = 0`;
the spanning is a rank count, the same positivity on the other side giving `rank S = rank T`
on `W` and `V`.  No completeness is needed and no inner-product instance is installed: the forms
are any sesquilinear `M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜`, over a field `𝕜` with an involution (`ℝ`, `ℂ`), that
are anisotropic.

Also: a family of subspaces pairwise orthogonal for an anisotropic form is independent
(`iSupIndep_of_orthogonal`).  The field-generic dimension counts (`finrank_iSup_of_iSupIndep`,
`iSupIndep_of_sum_finrank_le`, `finrank_map_of_injOn`) are in
`ClassicalAnalysis/Algebra/InternalDirectSum.lean`.

The layers `R^j(base_{k−2j,t})` of a Fischer decomposition (`layerPiece`, `layerPieceFin` for the
range `j ≤ ⌊k/2⌋`) are independent when the base pieces are "harmonic" and orthogonal
(`layerPiece_iSupIndep`), and span when the spaces split as base pieces plus `R` of the space two
degrees down (`layerPiece_iSup`).
-/

@[expose] public section

noncomputable section

namespace ClassicalAnalysis

open Module

variable {𝕜 M N : Type*} [Field 𝕜] [StarRing 𝕜] [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N]
  [Module 𝕜 N]

/-- A family of subspaces pairwise orthogonal for an anisotropic sesquilinear form is
independent. -/
theorem iSupIndep_of_orthogonal {ι : Type*} (h : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜)
    (hpos : ∀ v, h v v = 0 → v = 0) (U : ι → Submodule 𝕜 M)
    (horth : ∀ i j, i ≠ j → ∀ u ∈ U i, ∀ w ∈ U j, h u w = 0) : iSupIndep U := by
  intro i
  rw [Submodule.disjoint_def]
  intro v hv hv'
  have hle : (⨆ j, ⨆ (_ : j ≠ i), U j) ≤ LinearMap.ker (h v) :=
    iSup_le fun j => iSup_le fun hj => fun w hw => horth i j (Ne.symm hj) v hv w hw
  exact hpos v (hle hv')

/-- **The splitting `V = (V ∩ ker T) + S(W)`** for adjoint maps under anisotropic forms. -/
theorem sup_ker_map_adjoint_eq (hM : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜) (hN : N →ₗ⋆[𝕜] N →ₗ[𝕜] 𝕜)
    (T : M →ₗ[𝕜] N) (S : N →ₗ[𝕜] M)
    (V : Submodule 𝕜 M) (W : Submodule 𝕜 N) [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜 W]
    (hMpos : ∀ v ∈ V, hM v v = 0 → v = 0) (hNpos : ∀ w ∈ W, hN w w = 0 → w = 0)
    (hTS : ∀ v ∈ V, ∀ w ∈ W, hN (T v) w = hM v (S w))
    (hST : ∀ v ∈ V, ∀ w ∈ W, hM (S w) v = hN w (T v))
    (hT : ∀ v ∈ V, T v ∈ W) (hS : ∀ w ∈ W, S w ∈ V) :
    V ⊓ LinearMap.ker T ⊔ W.map S = V := by
  set T' : V →ₗ[𝕜] W := T.restrict hT
  set S' : W →ₗ[𝕜] V := S.restrict hS
  have hd1 : Disjoint (LinearMap.ker T') (LinearMap.range S') := by
    rw [Submodule.disjoint_def]
    rintro v hv ⟨w, rfl⟩
    have hTv : T (S w) = 0 := by
      have := congrArg Subtype.val (LinearMap.mem_ker.mp hv)
      simpa [T', S'] using this
    have : hM (S w) (S w) = 0 := by rw [hST _ (hS w w.2) w w.2, hTv, map_zero]
    exact Subtype.ext (by simpa [S'] using hMpos _ (hS w w.2) this)
  have hd2 : Disjoint (LinearMap.range T') (LinearMap.ker S') := by
    rw [Submodule.disjoint_def]
    rintro u ⟨v, rfl⟩ hu
    have hSu : S (T v) = 0 := by
      have := congrArg Subtype.val (LinearMap.mem_ker.mp hu)
      simpa [T', S'] using this
    have : hN (T v) (T v) = 0 := by rw [hTS v v.2 _ (hT v v.2), hSu, map_zero]
    exact Subtype.ext (by simpa [T'] using hNpos _ (hT v v.2) this)
  have hsum1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker T') (LinearMap.range S')
  have hsum2 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range T') (LinearMap.ker S')
  rw [disjoint_iff.mp hd1, finrank_bot, add_zero] at hsum1
  rw [disjoint_iff.mp hd2, finrank_bot, add_zero] at hsum2
  have hle1 := Submodule.finrank_le (LinearMap.ker T' ⊔ LinearMap.range S')
  have hle2 := Submodule.finrank_le (LinearMap.range T' ⊔ LinearMap.ker S')
  have hrn1 := LinearMap.finrank_range_add_finrank_ker T'
  have hrn2 := LinearMap.finrank_range_add_finrank_ker S'
  have htop : LinearMap.ker T' ⊔ LinearMap.range S' = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by omega)
  have e1 : (LinearMap.ker T').map V.subtype = V ⊓ LinearMap.ker T := by
    ext v
    rw [Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker]
    constructor
    · rintro ⟨v', hv', rfl⟩
      exact ⟨v'.2, by simpa [T'] using congrArg Subtype.val (LinearMap.mem_ker.mp hv')⟩
    · rintro ⟨hv, hTv⟩
      exact ⟨⟨v, hv⟩, LinearMap.mem_ker.mpr (Subtype.ext (by simpa [T'] using hTv)), rfl⟩
  have e2 : (LinearMap.range S').map V.subtype = W.map S := by
    ext v
    rw [Submodule.mem_map, Submodule.mem_map]
    constructor
    · rintro ⟨v', ⟨w, rfl⟩, rfl⟩
      exact ⟨w, w.2, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨S' ⟨w, hw⟩, ⟨⟨w, hw⟩, rfl⟩, rfl⟩
  rw [← e1, ← e2, ← Submodule.map_sup, htop, Submodule.map_top, Submodule.range_subtype]

/-- The kernel and the adjoint image meet only in `0`. -/
theorem disjoint_ker_map_adjoint (hM : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜) (hN : N →ₗ⋆[𝕜] N →ₗ[𝕜] 𝕜)
    (T : M →ₗ[𝕜] N) (S : N →ₗ[𝕜] M) (V : Submodule 𝕜 M) (W : Submodule 𝕜 N)
    (hMpos : ∀ v ∈ V, hM v v = 0 → v = 0)
    (hST : ∀ v ∈ V, ∀ w ∈ W, hM (S w) v = hN w (T v)) :
    Disjoint (V ⊓ LinearMap.ker T) (W.map S) := by
  rw [Submodule.disjoint_def]
  rintro v ⟨hvV, hv⟩ ⟨w, hw, rfl⟩
  have : hM (S w) (S w) = 0 := by rw [hST _ hvV w hw, LinearMap.mem_ker.mp hv, map_zero]
  exact hMpos _ hvV this

/-! ### Layered decompositions -/

/-- The layers of a Fischer decomposition in degree `k`: the piece `(t, j)` is `R^j(base_{k−2j,t})`
for `2j ≤ k` (and `0` otherwise), `R` the multiplication by `|x|²`. -/
def layerPiece {ι : Type*} (R : M →ₗ[𝕜] M) (base : ℕ → ι → Submodule 𝕜 M) (k : ℕ)
    (i : ι × ℕ) : Submodule 𝕜 M :=
  if 2 * i.2 ≤ k then (base (k - 2 * i.2) i.1).map (R ^ i.2) else ⊥

/-- **The layers are independent** when each base piece is "harmonic", harmonic layers being
orthogonal, and the base pieces of one degree are orthogonal. -/
theorem layerPiece_iSupIndep {ι : Type*} (h : M →ₗ⋆[𝕜] M →ₗ[𝕜] 𝕜)
    (hpos : ∀ v, h v v = 0 → v = 0) (R : M →ₗ[𝕜] M) (Harm : ℕ → Submodule 𝕜 M)
    (horth : ∀ n l i j, i ≠ j → ∀ a ∈ Harm n, ∀ b ∈ Harm l, h ((R ^ j) a) ((R ^ i) b) = 0)
    (hself : ∀ l j a, ∀ b ∈ Harm l, h a b = 0 → h ((R ^ j) a) ((R ^ j) b) = 0)
    (base : ℕ → ι → Submodule 𝕜 M) (hbase : ∀ n t, base n t ≤ Harm n)
    (hbaseorth : ∀ n t t', t ≠ t' → ∀ a ∈ base n t, ∀ b ∈ base n t', h a b = 0) (k : ℕ) :
    iSupIndep (layerPiece R base k) := by
  refine iSupIndep_of_orthogonal h hpos _ ?_
  rintro ⟨t, j⟩ ⟨t', j'⟩ hne u hu w hw
  unfold layerPiece at hu hw
  split_ifs at hu hw with h1 h2 h2
  · obtain ⟨a, ha, rfl⟩ := hu
    obtain ⟨b, hb, rfl⟩ := hw
    by_cases hj : j = j'
    · subst hj
      have htt : t ≠ t' := fun htt => hne (by rw [htt])
      exact hself _ _ _ _ (hbase _ _ hb) (hbaseorth _ _ _ htt a ha b hb)
    · exact horth _ _ _ _ (Ne.symm hj) a (hbase _ _ ha) b (hbase _ _ hb)
  · rw [(Submodule.mem_bot 𝕜).mp hw, map_zero]
  · rw [(Submodule.mem_bot 𝕜).mp hu, map_zero, LinearMap.zero_apply]
  · rw [(Submodule.mem_bot 𝕜).mp hu, map_zero, LinearMap.zero_apply]

omit [StarRing 𝕜] in
theorem map_pow_le {X : ℕ → Submodule 𝕜 M} (R : M →ₗ[𝕜] M) (hRX : ∀ n, (X n).map R ≤ X (n + 2))
    (n j : ℕ) : (X n).map (R ^ j) ≤ X (n + 2 * j) := by
  induction j with
  | zero => simp [Module.End.one_eq_id]
  | succ j ih =>
    rw [pow_succ', Module.End.mul_eq_comp, Submodule.map_comp]
    exact (Submodule.map_mono ih).trans ((hRX _).trans (le_of_eq (by ring_nf)))

omit [StarRing 𝕜] in
/-- **The layers span** when the target spaces split as base pieces plus `R` of the target two
degrees down. -/
theorem layerPiece_iSup {ι : Type*} (R : M →ₗ[𝕜] M) (base : ℕ → ι → Submodule 𝕜 M)
    (X : ℕ → Submodule 𝕜 M)
    (hspan : ∀ n, X n ≤ (⨆ t, base n t) ⊔ (if 2 ≤ n then (X (n - 2)).map R else ⊥))
    (hbaseX : ∀ n t, base n t ≤ X n) (hRX : ∀ n, (X n).map R ≤ X (n + 2)) (k : ℕ) :
    ⨆ i, layerPiece R base k i = X k := by
  apply le_antisymm
  · refine iSup_le fun ⟨t, j⟩ => ?_
    unfold layerPiece
    split_ifs with hj
    · refine (Submodule.map_mono (hbaseX _ t)).trans ((map_pow_le R hRX _ j).trans ?_)
      rw [show k - 2 * j + 2 * j = k by omega]
    · exact bot_le
  · induction k using Nat.strong_induction_on with
    | _ k ih =>
      refine (hspan k).trans (sup_le ?_ ?_)
      · refine iSup_le fun t => ?_
        have : base k t = layerPiece R base k (t, 0) := by
          simp [layerPiece, Module.End.one_eq_id]
        rw [this]
        exact le_iSup (layerPiece R base k) (t, 0)
      · split_ifs with hk
        · refine (Submodule.map_mono (ih (k - 2) (by omega))).trans ?_
          rw [Submodule.map_iSup]
          refine iSup_le fun ⟨t, j⟩ => ?_
          refine le_trans ?_ (le_iSup (layerPiece R base k) (t, j + 1))
          unfold layerPiece
          split_ifs with h1 h2
          · rw [← Submodule.map_comp, ← Module.End.mul_eq_comp, ← pow_succ',
              show k - 2 - 2 * j = k - 2 * (j + 1) by omega]
          · omega
          · simp
          · simp
        · exact bot_le

/-- The layers restricted to the paper's range `j ≤ ⌊k/2⌋`. -/
def layerPieceFin {ι : Type*} (R : M →ₗ[𝕜] M) (base : ℕ → ι → Submodule 𝕜 M) (k : ℕ)
    (i : ι × Fin (k / 2 + 1)) : Submodule 𝕜 M :=
  layerPiece R base k (i.1, i.2)

omit [StarRing 𝕜] in
theorem layerPieceFin_iSupIndep {ι : Type*} {R : M →ₗ[𝕜] M} {base : ℕ → ι → Submodule 𝕜 M}
    {k : ℕ} (h : iSupIndep (layerPiece R base k)) : iSupIndep (layerPieceFin R base k) :=
  h.comp fun a b hab => by
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext hab.1 (Fin.ext hab.2)

omit [StarRing 𝕜] in
theorem layerPieceFin_iSup {ι : Type*} (R : M →ₗ[𝕜] M) (base : ℕ → ι → Submodule 𝕜 M)
    (k : ℕ) : ⨆ i, layerPieceFin R base k i = ⨆ i, layerPiece R base k i := by
  apply le_antisymm
  · exact iSup_le fun i => le_iSup (layerPiece R base k) (i.1, i.2)
  · refine iSup_le fun ⟨t, j⟩ => ?_
    by_cases hj : 2 * j ≤ k
    · exact le_iSup_of_le (t, ⟨j, by omega⟩) le_rfl
    · simp [layerPiece, hj]

end ClassicalAnalysis
