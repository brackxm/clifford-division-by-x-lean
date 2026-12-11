/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.DivisionProblems
import DivisionByX.Powers.NullSolutions
import DivisionByX.Signum.ReversionNonvanishing
import DivisionByX.Sources.Poles
import DivisionByX.Sources.Values
import DivisionByX.Tempered.FamilyContinuity

/-!
# The operators `d_j` (Proposition 8.2)

[Bra24a, Definition 11]: `d_j = ω∂ⱼ(−ω) = x⁻¹eⱼ + (−xⱼ/r²) + ∂ⱼ`, the signum-partner of `∂ⱼ`, acts
on distributions as the class `d_jT = {A − xⱼB + ∂ⱼT : A ∈ [x⁻¹(eⱼT)], B ∈ [r⁻²T]}` (`dCoordD`),
and the Cartesian derivative of a signumdistribution is `∂ⱼˢU = [d_j ˢU^∧]^∨`.
[Bra24a, §9], [Bra25, §9, p. 42] state that `d_j` acts uniquely on all `T_λ`, `U_λ` except
`U_{−m+1}`, and `d_kd_j`, `d_j²` except `T_{−m+2}`, `U_{−m+1}`.

* `subsingleton_dCoordD_symmetric`, `distT_mem_dCoordD_symmetric` — read with the symmetric
  member in each division (`A` signum-radial, `B` radial), `d_jT` has at most one value for every
  `T` (`A` is unique by Theorem 5.9 (i), `B` up to `δc` by Lemma 7.2, and `xⱼδ = 0`), and for
  every `λ`, poles included, it is `−U_{λ−1}eⱼ − xⱼT_{λ−2} + ∂ⱼT_λ`;
* `dCoordD_distT_value`, `distU_mem_dCoordD`, `distU_dCoordD_value` — the printed values:
  `−U_{λ−1}eⱼ − xⱼT_{λ−2} + ∂ⱼT_λ = −U_{λ−1}eⱼ + (λ − 1)xⱼT_{λ−2}` off the poles of `T_λ`, and
  `R' = −T_{λ−1}eⱼ + xⱼU_{λ−2} + ∂ⱼU_λ` lies in `d_jU_λ` for every `λ` and is `λxⱼU_{λ−2}` for
  `λ ∉ {1 − m − 2l}`;
* `add_mem_dCoordD_of_vecMulD_eq_zero`, `add_fueter_mem`, `not_subsingleton_of_add_vecMulD_eq_zero`
  — with `R`, every `R + N`, `N` a null-solution of `x`, lies in `d_jT`, and a homogeneous member
  of degree `−m − n` comes with a second, `R + W^nδ`;
* `distT_mem_dCoordD_homogeneous`, `distU_mem_dCoordD_homogeneous`,
  `not_subsingleton_dCoordD_families` — read on the full class, the uniqueness fails at every
  `λ = 1 − m − 2l` for `T_λ` and every `λ = −m − 2l` for `U_λ` (`m ≥ 2`);
* `gammaD_lmulD_eq_zero_of_signumRadial_mem_divX`, `gammaD_ne_neg_smul_rmulD_distU`,
  `gammaD_lmulD_distU_ne_zero`, `not_exists_signumRadial_mem_divX_lmulD_distU` — for `U_λ` a
  symmetric member needs `Γ(eⱼU_λ) = 0`, since `x` maps signum-radial distributions to `Γ`-null
  ones (`gammaD_vecMulD_of_isSignumRadialD`), and for every `λ` this fails (with
  `eⱼU_λ = −U_λeⱼ − 2xⱼT_{λ−1}`, `lmulD_cliffordE_distU`): the symmetric reading gives `d_jU_λ`
  no value at all.
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis

variable {m : ℕ}

/-- **`d_jT` read with symmetric members has at most one value** (`m ≥ 2`), for every `T`:
`A` signum-radial is unique (Theorem 5.9 (i)), `B` radial is unique up to `δc` (Lemma 7.2), and
`xⱼδc = 0`. -/
theorem subsingleton_dCoordD_symmetric (hm : 2 ≤ m) (j : Fin m) (T : CliffordDist m) :
    {R | ∃ A ∈ divX (lmulD (cliffordE j) T), IsContinuousD A ∧ IsSignumRadialD A ∧
      ∃ B ∈ divNormSq T, IsContinuousD B ∧ IsRadialD B ∧
        R = A - coordMulD j B + coordDerivD j T}.Subsingleton := by
  rintro R ⟨A, hA, hAc, hAs, B, hB, hBc, hBr, rfl⟩
    R' ⟨A', hA', hAc', hAs', B', hB', hBc', hBr', rfl⟩
  have hAA := subsingleton_divX_isSignumRadialD hm _ ⟨hA, hAc, hAs⟩ ⟨hA', hAc', hAs'⟩
  rw [hAA, coordMulD_divNormSq_radial hm j T ⟨B, hB, hBc, hBr, rfl⟩ ⟨B', hB', hBc', hBr', rfl⟩]

/-- **The symmetric value of `d_jT_λ`**, for every `λ` (`m ≥ 1`): `−U_{λ−1}eⱼ − xⱼT_{λ−2} + ∂ⱼT_λ`,
with `A = −U_{λ−1}eⱼ` signum-radial and `B = T_{λ−2}` radial. -/
theorem distT_mem_dCoordD_symmetric (j : Fin m) (s : ℂ) :
    ∃ A ∈ divX (lmulD (cliffordE j) (distT m s)), IsContinuousD A ∧ IsSignumRadialD A ∧
      ∃ B ∈ divNormSq (distT m s), IsContinuousD B ∧ IsRadialD B ∧
        -rmulD (cliffordE j) (distU m (s - 1)) - coordMulD j (distT m (s - 2)) +
          coordDerivD j (distT m s) = A - coordMulD j B + coordDerivD j (distT m s) := by
  have hm : 0 < m := j.pos
  refine ⟨-rmulD (cliffordE j) (distU m (s - 1)), ?_, ((isContinuousD_distU hm _).rmulD _).neg,
    ?_, distT m (s - 2), ?_, isContinuousD_distT hm _, isRadialD_distT _, rfl⟩
  · rw [mem_divX, map_neg, vecMulD_rmulD, vecMulD_distU, map_neg, neg_neg, sub_add_cancel,
      (isScalarD_distT _).lmulD_eq]
  · rw [IsSignumRadialD, map_neg, gammaD_rmulD, gammaD_distU, map_smul, smul_neg]
  · rw [mem_divNormSq, normSqMulD_distT, sub_add_cancel]

/-- **`d_jT_λ` off the poles**: the symmetric value `−U_{λ−1}eⱼ − xⱼT_{λ−2} + ∂ⱼT_λ` is
`−U_{λ−1}eⱼ + (λ − 1)xⱼT_{λ−2}`, as `∂ⱼT_λ = λxⱼT_{λ−2}` there [Bra25, §9.1]. -/
theorem dCoordD_distT_value {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) (j : Fin m) :
    -rmulD (cliffordE j) (distU m (s - 1)) - coordMulD j (distT m (s - 2)) +
        coordDerivD j (distT m s) =
      -rmulD (cliffordE j) (distU m (s - 1)) + (s - 1) • coordMulD j (distT m (s - 2)) := by
  rw [coordDerivD_distT hs]; module

/-- **A member of `d_jU_λ`** for every `λ` (`m ≥ 1`): `−T_{λ−1}eⱼ + xⱼU_{λ−2} + ∂ⱼU_λ`
(`distU_dCoordD_value`: for `λ ∉ {1 − m − 2l}` it is the printed `λxⱼU_{λ−2}` [Bra24a, §9],
[Bra25, §9]). -/
theorem distU_mem_dCoordD (j : Fin m) (s : ℂ) :
    -rmulD (cliffordE j) (distT m (s - 1)) + coordMulD j (distU m (s - 2)) +
      coordDerivD j (distU m s) ∈ dCoordD j (distU m s) := by
  refine ⟨-lmulD (cliffordE j) (distT m (s - 1)) + (2 : ℂ) • coordMulD j (distU m (s - 2)),
    by rw [mem_divX]; exact vecMulD_lmulD_distU_quot j s, distU m (s - 2), ?_, ?_⟩
  · rw [mem_divNormSq, normSqMulD_distU]; congr 1; ring
  · rw [(isScalarD_distT _).lmulD_eq]; module

/-- **`d_jU_λ` off `λ ∈ {1 − m − 2l}`**, the poles of `U_λ` together with `λ = 1 − m`: the member
`−T_{λ−1}eⱼ + xⱼU_{λ−2} + ∂ⱼU_λ` is `λxⱼU_{λ−2}`. -/
theorem distU_dCoordD_value {s : ℂ} (hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) (j : Fin m) :
    -rmulD (cliffordE j) (distT m (s - 1)) + coordMulD j (distU m (s - 2)) +
      coordDerivD j (distU m s) = s • coordMulD j (distU m (s - 2)) := by
  rw [coordDerivD_distU hs]; module

/-- With `R`, every `R + N`, `N` a null-solution of `x`, lies in `d_jT`. -/
theorem add_mem_dCoordD_of_vecMulD_eq_zero {j : Fin m} {T R N : CliffordDist m}
    (hR : R ∈ dCoordD j T) (hN : vecMulD N = 0) : R + N ∈ dCoordD j T := by
  obtain ⟨A, hA, B, hB, rfl⟩ := hR
  exact ⟨A + N, by rw [mem_divX, map_add, mem_divX.1 hA, hN, add_zero], B, hB, by abel⟩

/-- **A homogeneous member of `d_jT_λ`, `λ = 1 − m − 2l`** (`m ≥ 1`):
`−U_{λ−1}eⱼ − xⱼT_{λ−2} + ∂ⱼT_λ`, continuous and homogeneous of degree `λ − 1 = −m − 2l`. -/
theorem distT_mem_dCoordD_homogeneous (j : Fin m) (l : ℕ) :
    let R := -rmulD (cliffordE j) (distU m (-(m : ℂ) - 2 * l)) -
      coordMulD j (distT m (-(m : ℂ) - 2 * l - 1)) + coordDerivD j (distT m (1 - m - 2 * l))
    R ∈ dCoordD j (distT m (1 - m - 2 * l)) ∧ IsContinuousD R ∧
      IsHomogeneousD (-(m : ℂ) - 2 * l) R := by
  have hm : 0 < m := j.pos
  intro R
  have hU := eulerD_distU_of_even (m := m) (s := -(m : ℂ) - 2 * l) ⟨l, by push_cast; ring⟩
  have hT1 := eulerD_distT_of_odd (m := m) (s := -(m : ℂ) - 2 * l - 1) ⟨l, by push_cast; ring⟩
  have hT2 := eulerD_distT_of_odd (m := m) (s := 1 - m - 2 * l) ⟨l - 1, by push_cast; ring⟩
  refine ⟨⟨-rmulD (cliffordE j) (distU m (-(m : ℂ) - 2 * l)), ?_,
    distT m (-(m : ℂ) - 2 * l - 1), ?_, rfl⟩, ?_, ?_⟩
  · rw [mem_divX, map_neg, vecMulD_rmulD, vecMulD_distU, map_neg, neg_neg,
      (isScalarD_distT _).lmulD_eq]
    congr 2; ring
  · rw [mem_divNormSq, normSqMulD_distT]; congr 1; ring
  · exact (((isContinuousD_distU hm _).rmulD _).neg.sub
      ((isContinuousD_distT hm _).coordMulD j)).add ((isContinuousD_distT hm _).coordDerivD j)
  · simp only [R, IsHomogeneousD, map_add, map_sub, map_neg, eulerD_rmulD, hU, eulerD_coordMulD,
      hT1, eulerD_coordDerivD, hT2, map_smul]
    module

/-- **A homogeneous member of `d_jU_λ`, `λ = −m − 2l`** (`m ≥ 1`): with
`A = −T_{λ−1}eⱼ + 2xⱼU_{λ−2}` (`xA = eⱼU_λ`, as `eⱼU_λ + U_λeⱼ = −2xⱼT_{λ−1}`) and
`B = U_{λ−2}`, `A − xⱼB + ∂ⱼU_λ` is continuous and homogeneous of degree `λ − 1`. -/
theorem distU_mem_dCoordD_homogeneous (j : Fin m) (l : ℕ) :
    let R := -rmulD (cliffordE j) (distT m (-(m : ℂ) - 2 * l - 1)) +
      coordMulD j (distU m (-(m : ℂ) - 2 * l - 2)) + coordDerivD j (distU m (-(m : ℂ) - 2 * l))
    R ∈ dCoordD j (distU m (-(m : ℂ) - 2 * l)) ∧ IsContinuousD R ∧
      IsHomogeneousD (-(m : ℂ) - 2 * l - 1) R := by
  have hm : 0 < m := j.pos
  intro R
  have hU0 := eulerD_distU_of_even (m := m) (s := -(m : ℂ) - 2 * l) ⟨l, by push_cast; ring⟩
  have hU2 := eulerD_distU_of_even (m := m) (s := -(m : ℂ) - 2 * l - 2) ⟨l + 1, by push_cast; ring⟩
  have hT1 := eulerD_distT_of_odd (m := m) (s := -(m : ℂ) - 2 * l - 1) ⟨l, by push_cast; ring⟩
  refine ⟨distU_mem_dCoordD j _, ?_, ?_⟩
  · exact (((isContinuousD_distT hm _).rmulD _).neg.add
      ((isContinuousD_distU hm _).coordMulD j)).add ((isContinuousD_distU hm _).coordDerivD j)
  · simp only [R, IsHomogeneousD, map_add, map_neg, eulerD_rmulD, hT1, eulerD_coordMulD,
      hU2, eulerD_coordDerivD, hU0, map_smul]
    module

/-- **The second member `R + W^nδ`** (`m ≥ 2`): in a class closed under adding null-solutions of
`x`, with a continuous member `R` homogeneous of degree `−m − n`, `R + W^nδ` is another such
member. -/
theorem add_fueter_mem (hm : 2 ≤ m) {C : Set (CliffordDist m)}
    (hC : ∀ R N, R ∈ C → vecMulD N = 0 → R + N ∈ C) {R : CliffordDist m} {μ : ℂ} (n : ℕ)
    (hμ : μ = -(m : ℂ) - n) (hR : R ∈ C) (hc : IsContinuousD R) (hh : IsHomogeneousD μ R) :
    let W := (fueterStepD (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ ^ n) (deltaD m)
    R + W ∈ C ∧ IsContinuousD (R + W) ∧ IsHomogeneousD μ (R + W) ∧ R + W ≠ R := by
  intro W
  obtain ⟨hx, -, hWc, hWh, hW⟩ := iterate_fueterStepD_pow_deltaD_eq_zero_and_ne_zero hm 1 n one_pos
  refine ⟨hC _ _ hR hx, hc.add hWc, by rw [IsHomogeneousD, map_add, hh, hWh, hμ, ← smul_add],
    fun h => hW (by simpa using h)⟩

/-- **A class closed under adding null-solutions of `x` is not unique in degree `−m − n`**
(`m ≥ 2`): with a continuous member `R` homogeneous of degree `−m − n` it also contains
`R + W^nδ`. -/
theorem not_subsingleton_of_add_vecMulD_eq_zero (hm : 2 ≤ m) {C : Set (CliffordDist m)}
    (hC : ∀ R N, R ∈ C → vecMulD N = 0 → R + N ∈ C) {R : CliffordDist m} {μ : ℂ} (n : ℕ)
    (hμ : μ = -(m : ℂ) - n) (hR : R ∈ C) (hc : IsContinuousD R) (hh : IsHomogeneousD μ R) :
    ¬ {R ∈ C | IsContinuousD R ∧ IsHomogeneousD μ R}.Subsingleton := by
  obtain ⟨h1, h2, h3, h4⟩ := add_fueter_mem hm hC n hμ hR hc hh
  exact fun hsub => h4 (hsub ⟨h1, h2, h3⟩ ⟨hR, hc, hh⟩)

/-- **[Bra24a, §9], [Bra25, §9] on the full class, at every exceptional `λ`** (`m ≥ 2`): for
`λ = 1 − m − 2l`, `d_jT_λ` has two continuous members homogeneous of degree `λ − 1`, and so has
`d_jU_λ` for `λ = −m − 2l`: a homogeneous member plus `W^{2l}δ`, respectively `W^{2l+1}δ`. -/
theorem not_subsingleton_dCoordD_families (hm : 2 ≤ m) (j : Fin m) (l : ℕ) :
    ¬ {R ∈ dCoordD j (distT m (1 - m - 2 * l)) | IsContinuousD R ∧
        IsHomogeneousD (-(m : ℂ) - 2 * l) R}.Subsingleton ∧
    ¬ {R ∈ dCoordD j (distU m (-(m : ℂ) - 2 * l)) | IsContinuousD R ∧
        IsHomogeneousD (-(m : ℂ) - 2 * l - 1) R}.Subsingleton := by
  obtain ⟨hT, hTc, hTh⟩ := distT_mem_dCoordD_homogeneous (m := m) j l
  obtain ⟨hU, hUc, hUh⟩ := distU_mem_dCoordD_homogeneous (m := m) j l
  exact ⟨not_subsingleton_of_add_vecMulD_eq_zero hm (fun _ _ => add_mem_dCoordD_of_vecMulD_eq_zero)
      (2 * l) (by push_cast; ring) hT hTc hTh,
    not_subsingleton_of_add_vecMulD_eq_zero hm (fun _ _ => add_mem_dCoordD_of_vecMulD_eq_zero)
      (2 * l + 1) (by push_cast; ring) hU hUc hUh⟩

/-- **`x` maps signum-radial distributions to `Γ`-null ones**: from `xΓ = (m − 1)x − Γx`. -/
private theorem gammaD_vecMulD_of_isSignumRadialD {A : CliffordDist m} (hA : IsSignumRadialD A) :
    gammaD (vecMulD A) = 0 := by
  have h := vecMulD_gammaD A
  rw [hA, map_smul] at h
  linear_combination (norm := module) h

/-- **A signum-radial `A` with `xA = eⱼT` requires `Γ(eⱼT) = 0`**; so `d_jU_λ` has a member with
`A` signum-radial only if `Γ(eⱼU_λ) = 0`. -/
theorem gammaD_lmulD_eq_zero_of_signumRadial_mem_divX {j : Fin m} {T A : CliffordDist m}
    (hA : A ∈ divX (lmulD (cliffordE j) T)) (hs : IsSignumRadialD A) :
    gammaD (lmulD (cliffordE j) T) = 0 := by
  rw [← mem_divX.1 hA]; exact gammaD_vecMulD_of_isSignumRadialD hs

/-- `eⱼU_s = −U_seⱼ − 2xⱼT_{s−1}`. -/
theorem lmulD_cliffordE_distU (j : Fin m) (s : ℂ) :
    lmulD (cliffordE j) (distU m s) =
      -rmulD (cliffordE j) (distU m s) - (2 : ℂ) • coordMulD j (distT m (s - 1)) := by
  linear_combination (norm := module) lmulD_add_rmulD_distU (m := m) j s

/-- **No scalar `Y` has `ΓY = −(m − 1)U_λeⱼ`**, for every `λ` (`m ≥ 2`): reversing, as `Y` is
scalar, `ΓY = (m − 1)eⱼU_λ`; so `(m − 1)(eⱼU_λ + U_λeⱼ) = −2(m − 1)xⱼT_{λ−1}` would vanish, against
`xⱼT_{λ−1} ≠ 0`. -/
theorem gammaD_ne_neg_smul_rmulD_distU (hm : 2 ≤ m) (j : Fin m) (s : ℂ) {Y : CliffordDist m}
    (hY : IsScalarD Y) : gammaD Y ≠ -((m : ℂ) - 1) • rmulD (cliffordE j) (distU m s) := by
  intro hA
  set U := distU m s
  have hB : gammaD Y = ((m : ℂ) - 1) • lmulD (cliffordE j) U := by
    have := congrArg revD hA
    rw [map_smul, revD_gammaD_of_isScalarD hY, revD_rmulD, reverse_cliffordE, revD_distU] at this
    linear_combination (norm := module) -this
  have hsum := lmulD_add_rmulD_distU (m := m) j s
  have hm1 : (m : ℂ) - 1 ≠ 0 := sub_ne_zero.2 (by exact_mod_cast (show m ≠ 1 by omega))
  have h1 : ((m : ℂ) - 1) • (lmulD (cliffordE j) U + rmulD (cliffordE j) U) = 0 := by
    linear_combination (norm := module) hA - hB
  rw [hsum, smul_smul] at h1
  exact coordMulD_distT_ne_zero j (s - 1)
    ((smul_eq_zero.1 h1).resolve_left (mul_ne_zero hm1 (by norm_num)))

/-- **`Γ(eⱼU_λ) ≠ 0` for every `λ`** (`m ≥ 2`). If it vanished, `eⱼU = −Ueⱼ − 2xⱼT_{λ−1}`
and `Γ(Ueⱼ) = (m − 1)Ueⱼ` would give `Γ(2xⱼT_{λ−1}) = −(m − 1)Ueⱼ`, which
`gammaD_ne_neg_smul_rmulD_distU` excludes. -/
private theorem gammaD_lmulD_distU_ne_zero (hm : 2 ≤ m) (j : Fin m) (s : ℂ) :
    gammaD (lmulD (cliffordE j) (distU m s)) ≠ 0 := by
  intro h0
  set U := distU m s
  set X := coordMulD j (distT m (s - 1))
  have hX : IsScalarD X := (isScalarD_distT _).coordMulD j
  have hsplit : lmulD (cliffordE j) U = -rmulD (cliffordE j) U - (2 : ℂ) • X :=
    lmulD_cliffordE_distU j s
  refine gammaD_ne_neg_smul_rmulD_distU hm j s (hX.smul 2) ?_
  rw [hsplit, map_sub, map_neg, gammaD_rmulD, gammaD_distU, map_smul, map_smul] at h0
  rw [map_smul]
  linear_combination (norm := module) -h0

/-- **`d_jU_λ` has no member with `A` signum-radial**, for every `λ` (`m ≥ 2`): there is no
signum-radial solution of `xA = eⱼU_λ`. -/
theorem not_exists_signumRadial_mem_divX_lmulD_distU (hm : 2 ≤ m) (j : Fin m) (s : ℂ) :
    ¬ ∃ A ∈ divX (lmulD (cliffordE j) (distU m s)), IsSignumRadialD A :=
  fun ⟨_, hA, hs⟩ => gammaD_lmulD_distU_ne_zero hm j s
    (gammaD_lmulD_eq_zero_of_signumRadial_mem_divX hA hs)

end DivisionByX
