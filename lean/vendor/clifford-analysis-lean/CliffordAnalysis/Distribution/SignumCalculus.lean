/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.ComplexCliffordDistribution

/-!
# Signumdistributions with values in `ℂ ⊗ ℝ_{0,m}`, and the spherical operators

[Bra24a, §§2–7], after [Bra19] and [Bra18]. A **signumdistribution** is a functional on
`Ω(ℝ^m; ℝ^m) = {ωφ : φ ∈ D(ℝ^m)}`; as `φ ↦ ωφ` is one-to-one (`signumEquiv`), it is given by
`φ ↦ ⟨ˢU, ωφ⟩` (`CliffordSignum`, `CliffordSignum.onOmega`). The associated signumdistribution of a
distribution is `T^∨ = ωT`, `⟨T^∨, ωφ⟩ = −⟨T, φ⟩` [(1)], and back `⟨ˢU^∧, φ⟩ = −⟨ˢU, ωφ⟩`
(`vee`, `wedge`).

Operators come in **signum-pairs** `(P, P^∨)`, `P^∨ = ωP(−ω)` acting on signumdistributions through
`P^∨ ˢU = (P ˢU^∧)^∨` (`signumPartner`; §4), and in **cross-pairs** from distributions to
signumdistributions and back (§5). An operator whose action involves a division by `x` or `r²` has
as its result an *equivalence class*: here the set of all solutions of the division problem, so
that a formula `P T = S` of the source for such a `P` reads `S ∈ P T`:

* `divX`, `divNormSq` — `[x⁻¹T] = {S : xS = T}`, `[r⁻²T] = {S : r²S = T}`;
* `radialDiracD`, `angularDiracD` — [Bra24a, Definition 2, (3)–(4)]: `(ω∂_r)T = [−x⁻¹ET]`,
  `(r⁻¹∂_ω)T = [−x⁻¹ΓT]`; `signumDiracD` — `DT = [x⁻¹(−E + Γ − (m − 1))T]` (Proposition 3);
  `signumLapD` — `ZT = −D(DT)`; `radialSecondD`, `radialFirstOverRD`, `lapBeltramiOverR2D`,
  `zStarOverR2D` — `∂_r²`, `r⁻¹∂_r`, `r⁻²Δ*`, `r⁻²Z*` (Proposition 2); `dCoordD` — `d_j`
  (Definition 11);
* `angOmegaD`, `lapBeltramiD`, `zStarD`, `angularSqD` — the cartesian `∂_ωω = Γ − (m − 1)`,
  `Δ* = (m − 2)Γ − Γ²`, `Z* = −Γ² + mΓ − (m − 1)`, `∂_ω² = Γ² − (m − 1)Γ` (Proposition 1);
* the cross operators: `radialMulD` (`rT = (−xT)^∨`, Definition 5), `radialDerivD`
  (`[∂_rT] = [x⁻¹ET]^∨`, Definition 6), `angularDerivD` (`∂_ωT = (ΓT)^∨`, Definition 7),
  `radialDivD` (`[r⁻¹T] = [x⁻¹T]^∨`, Definition 9), `omegaCoordD` (`ωⱼT = xⱼ[r⁻¹T]`,
  Definition 4), `angularDerivCoordD` (`∂_{ωⱼ}T = r∂ⱼT − ωⱼET`, Definition 8, Remark 4), and their
  partners on signumdistributions `sRadialMul`, `sRadialDeriv`, `sAngularDeriv`, `sRadialDiv`,
  `sOmega`;
* `vecMulD_deltaD`, `exists_vecMulD_eq_zero_ne_deltaD` — `xδ = 0`, but `x` has other
  null-solutions for `m ≥ 2` (`e₁∂₂δ + e₂∂₁δ`), refuting [Bra24a, Lemma 1] as printed;
* [Bra24a, Remark 6] on distributions, read as memberships of representatives built from one
  `B ∈ [r⁻²T]` (`dCoordRep`: `x⁻¹(eⱼT) ∋ −x(eⱼB)`): `diracD_eq_sum_dCoordD`
  (`∂T = Σⱼ eⱼRⱼ + (m − 1)xB`, `Rⱼ ∈ dⱼT`), `diracD_eq_sum_dCoordD_sub_divX` (`− (m − 1)x⁻¹T`),
  `neg_sum_dCoordD_sub_mem_signumDiracD`, `neg_sum_dCoordD_add_mem_signumDiracD`
  (`−Σⱼ eⱼRⱼ − 2x⁻¹ET ∈ DT`, `−Σⱼ eⱼRⱼ + 2(1/r²)xET ∈ DT`), from `sum_cliffordE_mul_mul_self`
  (`Σⱼ eⱼeₖeⱼ = (m − 2)eₖ`); `sLmul` — the left product `a ˢU`, `⟨a ˢU, ωφ⟩ = a⟨ˢU, ωφ⟩`, the
  signum-partner of `lmulD a`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-! ## Signumdistributions -/

variable (m) in
/-- **A signumdistribution with values in `ℂ ⊗ ℝ_{0,m}`** [Bra24a, §2]: a real-linear functional
on `Ω = {ωφ}`, given by `φ ↦ ⟨ˢU, ωφ⟩`. -/
def CliffordSignum : Type := 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ComplexClifford m

instance : AddCommGroup (CliffordSignum m) := inferInstanceAs (AddCommGroup (CliffordDist m))
instance : Module ℂ (CliffordSignum m) := inferInstanceAs (Module ℂ (CliffordDist m))
instance : FunLike (CliffordSignum m) 𝓓(euclideanOpens m, ℝ) (ComplexClifford m) :=
  inferInstanceAs (FunLike (CliffordDist m) _ _)

/-- The signumdistribution with pairing `φ ↦ P φ`, `⟨ˢU, ωφ⟩ = P φ`. -/
def CliffordSignum.ofPairing (P : CliffordDist m) : CliffordSignum m := P

/-- The pairing `φ ↦ ⟨ˢU, ωφ⟩` as a functional on test functions. -/
def CliffordSignum.pairing (S : CliffordSignum m) : CliffordDist m := S

@[simp] theorem CliffordSignum.ofPairing_apply (P : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    CliffordSignum.ofPairing P φ = P φ := rfl

@[simp] theorem CliffordSignum.pairing_apply (S : CliffordSignum m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    S.pairing φ = S φ := rfl

@[ext] theorem CliffordSignum.ext {S S' : CliffordSignum m} (h : ∀ φ, S φ = S' φ) : S = S' :=
  LinearMap.ext h

@[simp] theorem CliffordSignum.add_apply (S S' : CliffordSignum m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    (S + S') φ = S φ + S' φ := rfl

@[simp] theorem CliffordSignum.neg_apply (S : CliffordSignum m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    (-S) φ = -S φ := rfl

@[simp] theorem CliffordSignum.sub_apply (S S' : CliffordSignum m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    (S - S') φ = S φ - S' φ := rfl

@[simp] theorem CliffordSignum.smul_apply (c : ℂ) (S : CliffordSignum m)
    (φ : 𝓓(euclideanOpens m, ℝ)) : (c • S) φ = c • S φ := rfl

@[simp] theorem CliffordSignum.zero_apply (φ : 𝓓(euclideanOpens m, ℝ)) :
    (0 : CliffordSignum m) φ = 0 := rfl

/-- The signumdistribution as a functional on the library's `Ω = signumTestSpace m`. -/
def CliffordSignum.onOmega (hm : 0 < m) (S : CliffordSignum m) :
    signumTestSpace m →ₗ[ℝ] ComplexClifford m :=
  S.pairing ∘ₗ (signumEquiv hm).symm.toLinearMap

theorem CliffordSignum.onOmega_apply (hm : 0 < m) (S : CliffordSignum m)
    (φ : 𝓓(euclideanOpens m, ℝ)) : S.onOmega hm (signumEquiv hm φ) = S φ := by
  simp [CliffordSignum.onOmega]

/-- **The signumdistribution `T^∨ = ωT` associated to `T`** [Bra24a, (1), Definition 3]:
`⟨T^∨, ωφ⟩ = −⟨T, φ⟩`. -/
def vee : CliffordDist m →ₗ[ℂ] CliffordSignum m where
  toFun T := CliffordSignum.ofPairing (-T)
  map_add' T T' := by rw [neg_add]; rfl
  map_smul' c T := by rw [RingHom.id_apply, ← smul_neg]; rfl

/-- **The distribution `ˢU^∧ = −ωˢU` associated to `ˢU`** [Bra24a, §2]: `⟨ˢU^∧, φ⟩ = −⟨ˢU, ωφ⟩`. -/
def wedge : CliffordSignum m →ₗ[ℂ] CliffordDist m where
  toFun S := -S.pairing
  map_add' S S' := by rw [← neg_add]; rfl
  map_smul' c S := by
    show -(c • S.pairing) = c • -S.pairing
    rw [smul_neg]

@[simp] theorem vee_apply (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    vee T φ = -T φ := rfl

@[simp] theorem wedge_apply (S : CliffordSignum m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    wedge S φ = -S φ := rfl

/-- **`T^{∨∧} = T`**. -/
@[simp] theorem wedge_vee (T : CliffordDist m) : wedge (vee T) = T := by ext φ; simp

/-- **`ˢU^{∧∨} = ˢU`**. -/
@[simp] theorem vee_wedge (S : CliffordSignum m) : vee (wedge S) = S := by ext φ; simp

/-- **The associated signumdistribution is unique** [Bra24a, §2]. -/
theorem eq_vee_of_forall {T : CliffordDist m} {S : CliffordSignum m} (h : ∀ φ, S φ = -T φ) :
    S = vee T := by ext φ; simp [h]

theorem vee_injective : Function.Injective (vee : CliffordDist m → CliffordSignum m) :=
  fun T T' h => by rw [← wedge_vee T, h, wedge_vee]

/-! ## Signum-pairs of operators -/

/-- **The signum-partner `P^∨ = ωP(−ω)`** of an operator `P` on distributions, acting on
signumdistributions by `P^∨ ˢU = (P ˢU^∧)^∨` [Bra24a, §4]. -/
def signumPartner (P : CliffordDist m →ₗ[ℂ] CliffordDist m) :
    CliffordSignum m →ₗ[ℂ] CliffordSignum m :=
  vee ∘ₗ P ∘ₗ wedge

theorem signumPartner_apply (P : CliffordDist m →ₗ[ℂ] CliffordDist m) (S : CliffordSignum m) :
    signumPartner P S = vee (P (wedge S)) := rfl

/-- **The commutative diagram of a signum-pair**: `P^∨ T^∨ = (PT)^∨`. -/
theorem signumPartner_vee (P : CliffordDist m →ₗ[ℂ] CliffordDist m) (T : CliffordDist m) :
    signumPartner P (vee T) = vee (P T) := by
  rw [signumPartner_apply, wedge_vee]

/-- The signum-partner of a class-valued operator: `[P, P^∨]`, `P^∨ˢU = [P ˢU^∧]^∨`. -/
def signumPartnerSet (F : CliffordDist m → Set (CliffordDist m)) (S : CliffordSignum m) :
    Set (CliffordSignum m) := vee '' F (wedge S)

theorem vee_mem_signumPartnerSet {F : CliffordDist m → Set (CliffordDist m)} {T R : CliffordDist m}
    (h : R ∈ F T) : vee R ∈ signumPartnerSet F (vee T) := ⟨R, by rwa [wedge_vee], rfl⟩

/-! ## Cartesian operators: the angular ones -/

/-- **`∂_ωω = Γ − (m − 1)`** [Bra24a, §8.4], cartesian. -/
def angOmegaD : CliffordDist m →ₗ[ℂ] CliffordDist m := gammaD - ((m : ℂ) - 1) • LinearMap.id

/-- **The Laplace–Beltrami operator** `Δ* = (m − 2)Γ − Γ²` [Bra24a, Proposition 1]. -/
def lapBeltramiD : CliffordDist m →ₗ[ℂ] CliffordDist m :=
  ((m : ℂ) - 2) • gammaD - gammaD ∘ₗ gammaD

/-- **`Z* = Δ*^∨ = −Γ² + mΓ − (m − 1)`** [Bra24a, §4]. -/
def zStarD : CliffordDist m →ₗ[ℂ] CliffordDist m :=
  -(gammaD ∘ₗ gammaD) + (m : ℂ) • gammaD - ((m : ℂ) - 1) • LinearMap.id

@[simp] theorem angOmegaD_apply (T : CliffordDist m) :
    angOmegaD T = gammaD T - ((m : ℂ) - 1) • T := rfl

@[simp] theorem lapBeltramiD_apply (T : CliffordDist m) :
    lapBeltramiD T = ((m : ℂ) - 2) • gammaD T - gammaD (gammaD T) := rfl

@[simp] theorem zStarD_apply (T : CliffordDist m) :
    zStarD T = -gammaD (gammaD T) + (m : ℂ) • gammaD T - ((m : ℂ) - 1) • T := rfl

/-! ## Division by `x` and `r²`: equivalence classes -/

/-- **`[x⁻¹T] = {S : xS = T}`** [Bra24a, §3]. -/
def divX (T : CliffordDist m) : Set (CliffordDist m) := {S | vecMulD S = T}

/-- **`[r⁻²T] = {S : r²S = T}`**. -/
def divNormSq (T : CliffordDist m) : Set (CliffordDist m) := {S | normSqMulD S = T}

theorem mem_divX {S T : CliffordDist m} : S ∈ divX T ↔ vecMulD S = T := Iff.rfl

theorem mem_divNormSq {S T : CliffordDist m} : S ∈ divNormSq T ↔ normSqMulD S = T := Iff.rfl

/-- **`xδc = 0`**: with `S`, every `S + δc` solves `xS = T` [Bra24a, Lemma 1, the true half]. -/
theorem add_deltaD_mem_divX {S T : CliffordDist m} (h : S ∈ divX T) (c : ComplexClifford m) :
    S + rmulD c (deltaD m) ∈ divX T := by
  rw [mem_divX, map_add, h, vecMulD_apply, add_eq_left]
  simp_rw [← rmulD_coordMulD, coordMulD_deltaD, map_zero, Finset.sum_const_zero]

/-- `eᵢ∂ⱼδ + eⱼ∂ᵢδ`, a null-solution of `x` other than `δc` for `i ≠ j`. -/
def kerVecMulWitness (i j : Fin m) : CliffordDist m :=
  lmulD (cliffordE i) (coordDerivD j (deltaD m)) + lmulD (cliffordE j) (coordDerivD i (deltaD m))

/-- `xⱼ∂ₖδ = −δⱼₖδ`. -/
theorem coordMulD_coordDerivD_deltaD (j k : Fin m) :
    coordMulD j (coordDerivD k (deltaD m)) = -(if j = k then deltaD m else 0) := by
  rw [coordMulD_coordDerivD, coordMulD_deltaD, map_zero, zero_sub]

theorem vecMulD_kerVecMulWitness {i j : Fin m} (hij : i ≠ j) :
    vecMulD (kerVecMulWitness i j) = 0 := by
  rw [kerVecMulWitness, map_add, vecMulD_apply, vecMulD_apply, ← Finset.sum_add_distrib]
  simp_rw [← lmulD_coordMulD, lmulD_lmulD, coordMulD_coordDerivD_deltaD]
  simp only [map_neg, apply_ite (lmulD _), map_zero, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← neg_add, ← lmulD_add, cliffordE_anticomm]
  ext φ; simp [Ne.symm hij]

/-- `e₁∂₂δ + e₂∂₁δ` is not of the form `δc`, `m ≥ 2`. -/
theorem kerVecMulWitness_ne_rmulD_deltaD (hm : 2 ≤ m) (c : ComplexClifford m) :
    kerVecMulWitness (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ ≠ rmulD c (deltaD m) := by
  set i0 : Fin m := ⟨0, by omega⟩
  set i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  intro hc
  have h1 : coordMulD i0 (kerVecMulWitness i0 i1) = -lmulD (cliffordE i1) (deltaD m) := by
    rw [kerVecMulWitness, map_add, ← lmulD_coordMulD, ← lmulD_coordMulD,
      coordMulD_coordDerivD_deltaD, coordMulD_coordDerivD_deltaD]
    simp [h01]
  have h2 : coordMulD i0 (rmulD c (deltaD m)) = 0 := by
    rw [← rmulD_coordMulD, coordMulD_deltaD, map_zero]
  have h3 := congrArg (fun T => coordMulD i0 T (originBumpTest m)) hc
  simp only [h1, h2, LinearMap.neg_apply, lmulD_apply, deltaD_apply, originBumpTest_zero,
    LinearMap.zero_apply, Complex.ofReal_one, one_smul, mul_one, neg_eq_zero] at h3
  have h4 := cliffordE_mul_self i1
  rw [h3, zero_mul, zero_eq_neg] at h4
  exact one_ne_zero h4

/-- **[Bra24a, Lemma 1] fails for `m ≥ 2`**: `S₀ = e₁∂₂δ + e₂∂₁δ` solves `xS = 0` and is not of the
form `δc`. -/
theorem exists_vecMulD_eq_zero_ne_deltaD (hm : 2 ≤ m) :
    ∃ S : CliffordDist m, vecMulD S = 0 ∧ ∀ c : ComplexClifford m, S ≠ rmulD c (deltaD m) :=
  ⟨_, vecMulD_kerVecMulWitness (by simp [Fin.ext_iff]), kerVecMulWitness_ne_rmulD_deltaD hm⟩

/-- `{x : xS = A} = B + {S : xS = A − xB}`. -/
theorem divX_eq_image_add (A B : CliffordDist m) :
    divX A = (B + ·) '' divX (A - vecMulD B) := by
  ext S
  simp only [mem_divX, Set.mem_image]
  constructor
  · intro h; exact ⟨S - B, by rw [map_sub, h], by abel⟩
  · rintro ⟨R, hR, rfl⟩; rw [map_add, hR]; abel

/-- Two solutions of `xS = T` differ by a null-solution of `x`. -/
theorem sub_mem_divX_zero {S S' T : CliffordDist m} (h : S ∈ divX T) (h' : S' ∈ divX T) :
    S - S' ∈ divX 0 := by
  rw [mem_divX, map_sub, h, h', sub_self]

/-! ## `δ` under `r²` -/

theorem normSqMulD_deltaD : normSqMulD (deltaD m) = 0 := by
  simp [normSqMulD_apply, coordMulD_deltaD]

theorem normSqMulD_coordDerivD_deltaD (k : Fin m) : normSqMulD (coordDerivD k (deltaD m)) = 0 := by
  rw [normSqMulD_apply]
  simp_rw [coordMulD_coordDerivD_deltaD, map_neg, apply_ite (coordMulD _), map_zero,
    coordMulD_deltaD]
  simp

theorem normSqMulD_rmulD (c : ComplexClifford m) (T : CliffordDist m) :
    normSqMulD (rmulD c T) = rmulD c (normSqMulD T) := by
  simp [normSqMulD_apply, ← rmulD_coordMulD]

/-! ## Further commutation relations -/

theorem normSqMulD_eq_neg_vecMulD_vecMulD (T : CliffordDist m) :
    normSqMulD T = -vecMulD (vecMulD T) := by rw [vecMulD_vecMulD, neg_neg]

/-- `E` commutes with `x∂`. -/
theorem eulerD_vecMulD_diracD (T : CliffordDist m) :
    eulerD (vecMulD (diracD T)) = vecMulD (diracD (eulerD T)) := by
  rw [eulerD_vecMulD, eulerD_diracD, map_sub, sub_add_cancel]

/-- **`EΓ = ΓE`**. -/
theorem eulerD_gammaD (T : CliffordDist m) : eulerD (gammaD T) = gammaD (eulerD T) := by
  rw [gammaD_eq, gammaD_eq, map_sub, map_neg, eulerD_vecMulD_diracD]

/-- **`r²Δ = E(E − 1) + (m − 1)E + Δ*`**, `Δ* = (m − 2)Γ − Γ²`: the cartesian form of
`Δ = ∂_r² + (m − 1)r⁻¹∂_r + r⁻²Δ*` [Bra24a, §3, Remark 1]. -/
theorem normSqMulD_lapD (T : CliffordDist m) :
    normSqMulD (lapD T) = eulerD (eulerD T) - eulerD T + ((m : ℂ) - 1) • eulerD T +
      lapBeltramiD T := by
  have hx : vecMulD (vecMulD (diracD (diracD T))) = normSqMulD (lapD T) := by
    rw [vecMulD_vecMulD, diracD_diracD, map_neg, neg_neg]
  have hX : vecMulD (diracD T) = -eulerD T - gammaD T := vecMulD_diracD T
  have hxdA : vecMulD (diracD (eulerD T)) = -eulerD (eulerD T) - gammaD (eulerD T) :=
    vecMulD_diracD _
  have hEG : eulerD (gammaD T) = gammaD (eulerD T) := eulerD_gammaD T
  have hxEd : vecMulD (eulerD (diracD T)) = vecMulD (diracD (eulerD T)) - vecMulD (diracD T) := by
    rw [eulerD_diracD, map_sub]
  have hxGd : vecMulD (gammaD (diracD T)) =
      -normSqMulD (lapD T) - vecMulD (eulerD (diracD T)) := by
    rw [gammaD_eq (diracD T), map_sub, map_neg, hx]
  have hxdxd : vecMulD (diracD (vecMulD (diracD T))) = -vecMulD (eulerD (diracD T)) +
      vecMulD (gammaD (diracD T)) - (m : ℂ) • vecMulD (diracD T) := by
    rw [diracD_vecMulD, map_sub, map_add, map_neg, map_smul]
  have hGG : gammaD (gammaD T) = -vecMulD (diracD (gammaD T)) - eulerD (gammaD T) := gammaD_eq _
  have hxdG : vecMulD (diracD (gammaD T)) =
      -vecMulD (diracD (vecMulD (diracD T))) - vecMulD (diracD (eulerD T)) := by
    rw [gammaD_eq T, map_sub, map_neg, map_sub, map_neg]
  rw [lapBeltramiD_apply, hGG, hxdG, hxdxd, hxGd, hxEd, hxdA, hX, hEG]
  module

/-! ## The radial and angular parts of the Dirac operator -/

/-- **`(ω∂_r)T = [−x⁻¹ET]`** [Bra24a, Definition 2, (3)]. -/
def radialDiracD (T : CliffordDist m) : Set (CliffordDist m) := divX (-eulerD T)

/-- **`(r⁻¹∂_ω)T = [−x⁻¹ΓT]`** [Bra24a, Definition 2, (4)]. -/
def angularDiracD (T : CliffordDist m) : Set (CliffordDist m) := divX (-gammaD T)

/-- **[Bra24a, (5)], the entanglement condition**: for `S₁ ∈ (ω∂_r)T`, `S₂ ∈ (r⁻¹∂_ω)T`, the
difference `∂T − S₁ − S₂` is a null-solution of `x`, as `x∂ = −E − Γ`. -/
theorem diracD_sub_mem_divX_zero {T S₁ S₂ : CliffordDist m} (h₁ : S₁ ∈ radialDiracD T)
    (h₂ : S₂ ∈ angularDiracD T) : diracD T - S₁ - S₂ ∈ divX 0 := by
  rw [mem_divX, map_sub, map_sub, h₁, h₂, vecMulD_diracD]; abel

/-- **`DT = [x⁻¹(−E + Γ − (m − 1))T]`** [Bra24a, Proposition 3], the signum-Dirac operator on
distributions. -/
def signumDiracD (T : CliffordDist m) : Set (CliffordDist m) :=
  divX (-eulerD T + gammaD T - ((m : ℂ) - 1) • T)

/-- **`−r⁻¹∂_ω + (m − 1)r⁻¹ω = x⁻¹(Γ − (m − 1))`** [Bra24a, Proposition 3]. -/
def angularDiracPartnerD (T : CliffordDist m) : Set (CliffordDist m) :=
  divX (gammaD T - ((m : ℂ) - 1) • T)

/-- **[Bra24a, Proposition 3]**: `−r⁻¹∂_ωT + (m − 1)r⁻¹ωT ⊆ x⁻¹(Γ − (m − 1))T`, with
`r⁻¹ω = −x⁻¹`. -/
theorem neg_add_mem_angularDiracPartnerD {T A B : CliffordDist m} (hA : A ∈ angularDiracD T)
    (hB : B ∈ divX T) : -A - ((m : ℂ) - 1) • B ∈ angularDiracPartnerD T := by
  rw [angularDiracPartnerD, mem_divX, map_sub, map_neg, map_smul, hA, hB, neg_neg]

/-- **[Bra24a, Proposition 3]**: `D = ∂ + x⁻¹(2Γ − (m − 1))`. -/
theorem signumDiracD_eq_diracD_add (T : CliffordDist m) :
    signumDiracD T = (diracD T + ·) '' divX ((2 : ℂ) • gammaD T - ((m : ℂ) - 1) • T) := by
  rw [signumDiracD, divX_eq_image_add _ (diracD T), vecMulD_diracD]
  congr 2; module

/-- **[Bra24a, Proposition 3]**: `D = −∂ + x⁻¹(−2E − (m − 1))`. -/
theorem signumDiracD_eq_neg_diracD_add (T : CliffordDist m) :
    signumDiracD T = (-diracD T + ·) '' divX (-(2 : ℂ) • eulerD T - ((m : ℂ) - 1) • T) := by
  rw [signumDiracD, divX_eq_image_add _ (-diracD T), map_neg, vecMulD_diracD]
  congr 2; module

/-- **`ZT = −D(DT)`** [Bra24a, §4], `Z = ∆^∨`. -/
def signumLapD (T : CliffordDist m) : Set (CliffordDist m) :=
  {R | ∃ S ∈ signumDiracD T, -R ∈ signumDiracD S}

/-! ## The components of the Laplace operator in spherical coordinates -/

/-- **`∂_r²T = [r⁻²E(E − 1)T]`** [Bra24a, Proposition 2]. -/
def radialSecondD (T : CliffordDist m) : Set (CliffordDist m) :=
  divNormSq (eulerD (eulerD T) - eulerD T)

/-- **`r⁻¹∂_rT = [r⁻²ET]`** [Bra24a, Proposition 2]. -/
def radialFirstOverRD (T : CliffordDist m) : Set (CliffordDist m) := divNormSq (eulerD T)

/-- **`r⁻²Δ*T = [r⁻²((m − 2)Γ − Γ²)T]`** [Bra24a, Proposition 2]. -/
def lapBeltramiOverR2D (T : CliffordDist m) : Set (CliffordDist m) := divNormSq (lapBeltramiD T)

/-- **`r⁻²Z*T`** [Bra24a, §4]. -/
def zStarOverR2D (T : CliffordDist m) : Set (CliffordDist m) := divNormSq (zStarD T)

/-- `xE = Ex − x`, so `x(ES) = E(xS) − xS`. -/
theorem vecMulD_eulerD (S : CliffordDist m) :
    vecMulD (eulerD S) = eulerD (vecMulD S) - vecMulD S := by
  rw [eulerD_vecMulD]; abel

/-- **[Bra24a, Proposition 2 (i)]**: for `xS₁ = −ET`, `xS₂ = ES₁` and any constants,
`S₂ + δc₂ − ∑ⱼ ∂ⱼδ c₁ⱼ ∈ ∂_r²T`. -/
theorem mem_radialSecondD {T S₁ S₂ : CliffordDist m} (h₁ : vecMulD S₁ = -eulerD T)
    (h₂ : vecMulD S₂ = eulerD S₁) (c₂ : ComplexClifford m) (c₁ : Fin m → ComplexClifford m) :
    S₂ + rmulD c₂ (deltaD m) - ∑ j, rmulD (c₁ j) (coordDerivD j (deltaD m)) ∈ radialSecondD T := by
  rw [radialSecondD, mem_divNormSq, map_sub, map_add, map_sum, normSqMulD_rmulD,
    normSqMulD_deltaD, map_zero, add_zero]
  simp_rw [normSqMulD_rmulD, normSqMulD_coordDerivD_deltaD, map_zero, Finset.sum_const_zero,
    sub_zero]
  rw [normSqMulD_eq_neg_vecMulD_vecMulD, h₂, vecMulD_eulerD, h₁, map_neg]
  abel

/-- **[Bra24a, Proposition 2 (ii)]**: for `xS₁ = −ET`, `xS₃ = S₁` and any constants,
`S₃ + (1/m)∑ⱼ ∂ⱼδ c₁ⱼ + δc₃ ∈ r⁻¹∂_rT`. -/
theorem mem_radialFirstOverRD {T S₁ S₃ : CliffordDist m} (h₁ : vecMulD S₁ = -eulerD T)
    (h₃ : vecMulD S₃ = S₁) (c₁ : Fin m → ComplexClifford m) (c₃ : ComplexClifford m) :
    S₃ + (1 / (m : ℂ)) • ∑ j, rmulD (c₁ j) (coordDerivD j (deltaD m)) + rmulD c₃ (deltaD m) ∈
      radialFirstOverRD T := by
  rw [radialFirstOverRD, mem_divNormSq, map_add, map_add, map_smul, map_sum, normSqMulD_rmulD,
    normSqMulD_deltaD, map_zero, add_zero]
  simp_rw [normSqMulD_rmulD, normSqMulD_coordDerivD_deltaD, map_zero, Finset.sum_const_zero,
    smul_zero, add_zero]
  rw [normSqMulD_eq_neg_vecMulD_vecMulD, h₃, h₁, neg_neg]

/-- **[Bra24a, Proposition 2 (iii)]**: for `r²S₄ = Δ*T` and any constants,
`S₄ + δc₄ + ∑ⱼ ∂ⱼδ c₅ⱼ ∈ r⁻²Δ*T`. -/
theorem mem_lapBeltramiOverR2D {T S₄ : CliffordDist m} (h₄ : normSqMulD S₄ = lapBeltramiD T)
    (c₄ : ComplexClifford m) (c₅ : Fin m → ComplexClifford m) :
    S₄ + rmulD c₄ (deltaD m) + ∑ j, rmulD (c₅ j) (coordDerivD j (deltaD m)) ∈
      lapBeltramiOverR2D T := by
  rw [lapBeltramiOverR2D, mem_divNormSq, map_add, map_add, map_sum, normSqMulD_rmulD,
    normSqMulD_deltaD, map_zero, add_zero, h₄]
  simp_rw [normSqMulD_rmulD, normSqMulD_coordDerivD_deltaD, map_zero, Finset.sum_const_zero,
    add_zero]

/-- **[Bra24a, Remark 1]**: representatives of `∂_r²T`, `r⁻¹∂_rT`, `r⁻²Δ*T` add up to `ΔT` up to
the kernel of `r²`: `r²(A + (m − 1)B + C) = r²ΔT`. -/
theorem normSqMulD_entanglement {T A B C : CliffordDist m} (hA : A ∈ radialSecondD T)
    (hB : B ∈ radialFirstOverRD T) (hC : C ∈ lapBeltramiOverR2D T) :
    normSqMulD (A + ((m : ℂ) - 1) • B + C) = normSqMulD (lapD T) := by
  rw [map_add, map_add, map_smul, hA, hB, hC, normSqMulD_lapD]

/-! ## The signum-Dirac operators `d_j` -/

/-- **`d_jT = x⁻¹(eⱼT) + (−xⱼ/r²)T + ∂ⱼT`** [Bra24a, Definition 11], an equivalence class. -/
def dCoordD (j : Fin m) (T : CliffordDist m) : Set (CliffordDist m) :=
  {R | ∃ A ∈ divX (lmulD (cliffordE j) T), ∃ B ∈ divNormSq T,
    R = A - coordMulD j B + coordDerivD j T}

/-! ## Remark 6: `∂ = Σⱼeⱼdⱼ + (m − 1)x/r²`, `D = −Σⱼeⱼdⱼ − 2x⁻¹E` -/

/-- `∑ⱼ eⱼeₖeⱼ = (m − 2)eₖ`. -/
theorem sum_cliffordE_mul_mul_self (k : Fin m) :
    ∑ j, cliffordE j * cliffordE k * cliffordE j = ((m : ℂ) - 2) • cliffordE k := by
  have h : ∀ j, cliffordE j * cliffordE k * cliffordE j =
      cliffordE k + if j = k then (-2 : ℂ) • cliffordE j else 0 := fun j => by
    have := cliffordE_anticomm k j
    rw [mul_assoc, eq_sub_of_add_eq this, mul_sub, ← mul_assoc, cliffordE_mul_self, neg_one_mul,
      sub_neg_eq_add, add_comm]
    split_ifs with h1 h2 h2
    · subst h1; rw [neg_smul, two_smul, mul_neg, mul_two]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [sub_smul, ← Nat.cast_smul_eq_nsmul ℂ]
  module

/-- `∑ⱼ eⱼ x (eⱼS) = (m − 2) xS`. -/
theorem sum_lmulD_vecMulD_lmulD (B : CliffordDist m) :
    ∑ j, lmulD (cliffordE j) (vecMulD (lmulD (cliffordE j) B)) = ((m : ℂ) - 2) • vecMulD B := by
  simp_rw [vecMulD_apply, map_sum, ← lmulD_coordMulD, lmulD_lmulD, ← mul_assoc]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← lmulD_sum, sum_cliffordE_mul_mul_self]
  ext φ; simp

/-- The representative `−x(eⱼB) − xⱼB + ∂ⱼT` of `dⱼT` built from one `B ∈ [r⁻²T]`:
`x⁻¹(eⱼT) ∋ −x(eⱼB)`, as `x²(eⱼB) = −eⱼr²B`. -/
def dCoordRep (j : Fin m) (T B : CliffordDist m) : CliffordDist m :=
  -vecMulD (lmulD (cliffordE j) B) - coordMulD j B + coordDerivD j T

theorem dCoordRep_mem {T B : CliffordDist m} (hB : B ∈ divNormSq T) (j : Fin m) :
    dCoordRep j T B ∈ dCoordD j T := by
  refine ⟨_, ?_, B, hB, rfl⟩
  rw [mem_divX, map_neg, vecMulD_vecMulD, neg_neg, normSqMulD_apply]
  simp_rw [← lmulD_coordMulD, ← map_sum]
  rw [← normSqMulD_apply, mem_divNormSq.1 hB]

/-- `∑ⱼ eⱼ(−x(eⱼB) − xⱼB + ∂ⱼT) = ∂T − (m − 1)xB`. -/
theorem sum_lmulD_dCoordRep (T B : CliffordDist m) :
    ∑ j, lmulD (cliffordE j) (dCoordRep j T B) = diracD T - ((m : ℂ) - 1) • vecMulD B := by
  simp only [dCoordRep, map_add, map_sub, map_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib, sum_lmulD_vecMulD_lmulD]
  rw [← vecMulD_apply, ← diracD_apply]
  module

/-- **[Bra24a, Remark 6]**: `∂ = Σⱼeⱼdⱼ + (m − 1)(1/r²)x` on distributions: for every
`B ∈ [r⁻²T]` there are representatives `Rⱼ ∈ dⱼT` with `∂T = Σⱼ eⱼRⱼ + (m − 1)xB`. -/
theorem diracD_eq_sum_dCoordD {T B : CliffordDist m} (hB : B ∈ divNormSq T) :
    ∃ R : Fin m → CliffordDist m, (∀ j, R j ∈ dCoordD j T) ∧
      diracD T = ∑ j, lmulD (cliffordE j) (R j) + ((m : ℂ) - 1) • vecMulD B :=
  ⟨fun j => dCoordRep j T B, dCoordRep_mem hB, by rw [sum_lmulD_dCoordRep, sub_add_cancel]⟩

/-- **[Bra24a, Remark 6]**: `∂ = Σⱼeⱼdⱼ − (m − 1)x⁻¹` on distributions: with `−xB ∈ [x⁻¹T]`. -/
theorem diracD_eq_sum_dCoordD_sub_divX {T B : CliffordDist m} (hB : B ∈ divNormSq T) :
    ∃ R : Fin m → CliffordDist m, (∀ j, R j ∈ dCoordD j T) ∧ ∃ C ∈ divX T,
      diracD T = ∑ j, lmulD (cliffordE j) (R j) - ((m : ℂ) - 1) • C := by
  refine ⟨fun j => dCoordRep j T B, dCoordRep_mem hB, -vecMulD B, ?_, ?_⟩
  · rw [mem_divX, map_neg, vecMulD_vecMulD, neg_neg, mem_divNormSq.1 hB]
  · rw [sum_lmulD_dCoordRep, smul_neg, sub_neg_eq_add, sub_add_cancel]

/-- **[Bra24a, Remark 6]**: `D = −Σⱼeⱼdⱼ − 2x⁻¹E` on distributions: for `B ∈ [r⁻²T]` and every
`C ∈ [x⁻¹ET]`, `−Σⱼ eⱼRⱼ − 2C ∈ DT` with representatives `Rⱼ ∈ dⱼT`. -/
theorem neg_sum_dCoordD_sub_mem_signumDiracD {T B C : CliffordDist m} (hB : B ∈ divNormSq T)
    (hC : C ∈ divX (eulerD T)) :
    ∃ R : Fin m → CliffordDist m, (∀ j, R j ∈ dCoordD j T) ∧
      -∑ j, lmulD (cliffordE j) (R j) - (2 : ℂ) • C ∈ signumDiracD T := by
  refine ⟨fun j => dCoordRep j T B, dCoordRep_mem hB, ?_⟩
  rw [sum_lmulD_dCoordRep, signumDiracD, mem_divX, map_sub, map_neg, map_sub, map_smul, map_smul,
    vecMulD_vecMulD, mem_divNormSq.1 hB, vecMulD_diracD, mem_divX.1 hC]
  module

/-- **[Bra24a, Remark 6]**: `D = −Σⱼeⱼdⱼ + 2(1/r²)xE` on distributions: for `B ∈ [r⁻²T]` and every
`B' ∈ [r⁻²ET]`, `−Σⱼ eⱼRⱼ + 2xB' ∈ DT` with representatives `Rⱼ ∈ dⱼT`. -/
theorem neg_sum_dCoordD_add_mem_signumDiracD {T B B' : CliffordDist m} (hB : B ∈ divNormSq T)
    (hB' : B' ∈ divNormSq (eulerD T)) :
    ∃ R : Fin m → CliffordDist m, (∀ j, R j ∈ dCoordD j T) ∧
      -∑ j, lmulD (cliffordE j) (R j) + (2 : ℂ) • vecMulD B' ∈ signumDiracD T := by
  have hC : -vecMulD B' ∈ divX (eulerD T) := by
    rw [mem_divX, map_neg, vecMulD_vecMulD, neg_neg, mem_divNormSq.1 hB']
  obtain ⟨R, hR, h⟩ := neg_sum_dCoordD_sub_mem_signumDiracD hB hC
  exact ⟨R, hR, by rwa [smul_neg, sub_neg_eq_add] at h⟩

/-- **The left product `a ˢU` of a signumdistribution by a constant** [Bra24a, Remark 6]:
`⟨a ˢU, ωφ⟩ = a⟨ˢU, ωφ⟩`, the signum-partner of `lmulD a`: `a(ωT) = ω(aT)`. -/
def sLmul (a : ComplexClifford m) : CliffordSignum m →ₗ[ℂ] CliffordSignum m :=
  signumPartner (lmulD a)

@[simp] theorem sLmul_apply (a : ComplexClifford m) (S : CliffordSignum m)
    (φ : 𝓓(euclideanOpens m, ℝ)) : sLmul a S φ = a * S φ := by
  simp [sLmul, signumPartner_apply]

theorem sLmul_vee (a : ComplexClifford m) (T : CliffordDist m) :
    sLmul a (vee T) = vee (lmulD a T) := signumPartner_vee _ _

/-! ## The angular operators `∂_ω²`, `Δ*` -/

/-- **`∂_ω²T = ∂_ω(∂_ωT)`** [Bra24a, Proposition 1], with `∂_ωT = (ΓT)^∨` and `∂_ω` on the
signumdistribution `ωS` acting as `∂_ωω = Γ − (m − 1)` on `S`. -/
def angularSqD (T : CliffordDist m) : CliffordDist m := angOmegaD (wedge (vee (gammaD T)))

/-- **[Bra24a, Proposition 1]**: `∂_ω² = Γ² − (m − 1)Γ`. -/
theorem angularSqD_eq (T : CliffordDist m) :
    angularSqD T = gammaD (gammaD T) - ((m : ℂ) - 1) • gammaD T := by
  simp [angularSqD]

/-- **[Bra24a, Proposition 1]**: `Δ* = ω∂_ω − ∂_ω² = (m − 2)Γ − Γ²`, `ω∂_ωT = −ΓT`. -/
theorem neg_gammaD_sub_angularSqD (T : CliffordDist m) :
    -gammaD T - angularSqD T = lapBeltramiD T := by
  rw [angularSqD_eq, lapBeltramiD_apply]; module

/-! ## Cross operators: from distributions to signumdistributions and back -/

/-- **`ωT = T^∨`** [Bra24a, Definition 3]. -/
def omegaD (T : CliffordDist m) : CliffordSignum m := vee T

/-- **`ω ˢU = −ˢU^∧`**, the product of a signumdistribution by `ω`, a distribution. -/
def sOmega (S : CliffordSignum m) : CliffordDist m := -wedge S

/-- **`rT = (−xT)^∨`** [Bra24a, Definition 5]. -/
def radialMulD (T : CliffordDist m) : CliffordSignum m := vee (-vecMulD T)

/-- **`r ˢU = x ˢU^∧`**, the product of a signumdistribution by `r`. -/
def sRadialMul (S : CliffordSignum m) : CliffordDist m := vecMulD (wedge S)

/-- **`[∂_rT] = [x⁻¹ET]^∨`** [Bra24a, Definition 6]. -/
def radialDerivD (T : CliffordDist m) : Set (CliffordSignum m) := vee '' divX (eulerD T)

/-- **`∂_r ˢU = −[x⁻¹E ˢU^∧]`**, the radial derivative of a signumdistribution. -/
def sRadialDeriv (S : CliffordSignum m) : Set (CliffordDist m) :=
  (fun R => -R) '' divX (eulerD (wedge S))

/-- **`∂_ωT = (ΓT)^∨`** [Bra24a, Definition 7]. -/
def angularDerivD (T : CliffordDist m) : CliffordSignum m := vee (gammaD T)

/-- **`∂_ω ˢU = (Γ − (m − 1))ˢU^∧`**: `∂_ω(ωT) = (∂_ωω)T`. -/
def sAngularDeriv (S : CliffordSignum m) : CliffordDist m := angOmegaD (wedge S)

/-- **`[r⁻¹T] = [x⁻¹T]^∨`** [Bra24a, Definition 9]. -/
def radialDivD (T : CliffordDist m) : Set (CliffordSignum m) := vee '' divX T

/-- **`r⁻¹ ˢU = −[x⁻¹ ˢU^∧]`**, the quotient of a signumdistribution by `r`. -/
def sRadialDiv (S : CliffordSignum m) : Set (CliffordDist m) := (fun R => -R) '' divX (wedge S)

/-- `xⱼ` on signumdistributions, the signum-partner of `xⱼ`. -/
def sCoordMul (j : Fin m) : CliffordSignum m →ₗ[ℂ] CliffordSignum m := signumPartner (coordMulD j)

/-- **`ωⱼT = xⱼ[r⁻¹T]`** [Bra24a, Definition 4], `ωⱼ = xⱼ/r`. -/
def omegaCoordD (j : Fin m) (T : CliffordDist m) : Set (CliffordSignum m) :=
  sCoordMul j '' radialDivD T

/-- **`∂_{ωⱼ}T = r∂ⱼT − ωⱼET`** [Bra24a, Definition 8, Remark 4 (i)]. -/
def angularDerivCoordD (j : Fin m) (T : CliffordDist m) : Set (CliffordSignum m) :=
  (fun S => radialMulD (coordDerivD j T) - S) '' omegaCoordD j (eulerD T)

/-- **[Bra24a, Definition 3]**: `⟨ωT, ωφ⟩ = −⟨T, φ⟩`. -/
theorem omegaD_apply (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) : omegaD T φ = -T φ := rfl

/-- **[Bra24a, Definition 5]**: `⟨rT, ωφ⟩ = ⟨xT, φ⟩`. -/
theorem radialMulD_apply (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    radialMulD T φ = vecMulD T φ := by simp [radialMulD]

/-- **[Bra24a, Definition 7]**: `⟨ωφ, ∂_ωT⟩ = ⟨φ, −ΓT⟩`. -/
theorem angularDerivD_apply (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    angularDerivD T φ = -gammaD T φ := rfl

/-- **[Bra24a, Definition 7]**: `ω ∂_ωT = −ΓT`. -/
theorem sOmega_angularDerivD (T : CliffordDist m) : sOmega (angularDerivD T) = -gammaD T := by
  simp [sOmega, angularDerivD]

/-- **[Bra24a, Remark 4 (i)]**: `∂_ωT = r∂T − ωET`, from `−ΓT = x∂T + ET`. -/
theorem angularDerivD_eq (T : CliffordDist m) :
    angularDerivD T = radialMulD (diracD T) - omegaD (eulerD T) := by
  rw [angularDerivD, radialMulD, omegaD, gammaD_eq, ← map_sub]

/-- **[Bra24a, Example 1]**: `∂_ωδ = 0`, and `r∂δ + mωδ = 0`. -/
theorem angularDerivD_deltaD : angularDerivD (deltaD m) = 0 := by
  rw [angularDerivD, gammaD_deltaD, map_zero]

/-- **[Bra24a, Example 1], componentwise**: `0 ∈ ∂_{ωⱼ}δ`, the representative `x⁻¹δ ∋ ∂δ/m`. -/
theorem zero_mem_angularDerivCoordD_deltaD (j : Fin m) :
    (0 : CliffordSignum m) ∈ angularDerivCoordD j (deltaD m) := by
  have h : vecMulD (-diracD (deltaD m)) = eulerD (deltaD m) := by
    have := vecMulD_diracDeltaPow_odd (m := m) 0
    simp only [mul_zero, zero_add, Nat.cast_zero, add_zero] at this
    rw [diracDeltaPow_succ, diracDeltaPow_zero] at this
    rw [map_neg, this, eulerD_deltaD, neg_smul]
  have h1 : vecMulD (coordDerivD j (deltaD m)) = -lmulD (cliffordE j) (deltaD m) := by
    rw [vecMulD_apply]
    simp_rw [coordMulD_coordDerivD_deltaD, map_neg, apply_ite (lmulD _), map_zero]
    simp
  have h2 : coordMulD j (diracD (deltaD m)) = -lmulD (cliffordE j) (deltaD m) := by
    rw [diracD_apply, map_sum]
    simp_rw [← lmulD_coordMulD, coordMulD_coordDerivD_deltaD, map_neg, apply_ite (lmulD _),
      map_zero]
    simp
  refine ⟨sCoordMul j (vee (-diracD (deltaD m))), ⟨vee (-diracD (deltaD m)), ⟨_, h, rfl⟩, rfl⟩, ?_⟩
  dsimp only
  rw [sCoordMul, signumPartner_vee, radialMulD, ← map_sub, map_neg, h1, h2]
  simp

end CliffordAnalysis
