/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import DivisionByX.DimensionOne.Parity
import DivisionByX.DimensionOne.DeltaNullSolutions
import DivisionByX.Kernel.HomogeneousPoint
import DivisionByX.Kernel.Continuity
import DivisionByX.Powers.PowerSymmetryConditions
import DivisionByX.Signum.FirstOrder
import DivisionByX.Sources.Poles
import DivisionByX.Tempered.FamilyContinuity

/-!
# The operators `d₁`, `d₁²` in dimension one (Proposition A.6)

For `m = 1`, `x = e₁x₁` and `r² = x₁²`, so `x(x₁B) = e₁r²B`: the class
`d₁T = {A − x₁B + ∂₁T : A ∈ [x⁻¹(e₁T)], B ∈ [r⁻²T]}` of [Bra24a, Definition 11] is
`∂₁T + ker x` (`mem_dCoordD_iff_of_one`; `[r⁻²T]` is never empty, `divNormSq_nonempty`), and
`d₁²T`, the composite `dCoordD2 0 0`, contains every `∂₁²T + δc + ∂₁δc'`
(`coordDerivD_coordDerivD_add_mem_dCoordD2_of_one`). Two members of `d₁T` differ by some `δc`
(degree `−1`, Corollary A.1), two continuous members of `d₁²T` by some `δc + ∂₁δc'` (degrees
`−1`, `−2`), for every `T` (`exists_sub_eq_of_mem_dCoordD_of_one`,
`exists_sub_eq_of_mem_dCoordD2_of_one`; every member is `∂₁T + δc`, every continuous one of
`d₁²T`, `T` continuous, `∂₁²T + δc + ∂₁δc'`: `exists_eq_add_of_mem_dCoordD_of_one`,
`exists_eq_add_of_mem_dCoordD2_of_one`). Hence:

* `subsingleton_dCoordD_isHomogeneousD_of_one`, `subsingleton_dCoordD2_isHomogeneousD_of_one`,
  `not_subsingleton_dCoordD_of_one`, `not_subsingleton_dCoordD2_of_one` — `d₁T` has at most one
  member homogeneous of a degree `μ ≠ −1`, continuous or not, and `d₁²T` at most one continuous
  member of a degree `μ ∉ {−1, −2}`; both have two continuous ones at the excluded degrees when
  `∂₁T` (`∂₁²T`) is homogeneous there;
* `subsingleton_dCoordD_isHomogeneousD_iff_of_one`,
  `subsingleton_dCoordD2_isHomogeneousD_iff_of_one`, `subsingleton_dCoordD_iff_of_one`,
  `subsingleton_dCoordD2_iff_of_one` — for `T` continuous and homogeneous of degree `k`, the
  homogeneous members of `d₁T` (`d₁²T`) are unique iff `k ≠ 0` (`k ∉ {0, 1}`), and the same for a
  continuous family `F s` homogeneous at `s = 0` (and `s = 1`).

[Bra24a, §9, p. 59] (Table 2, row 6) states that `d_j` acts uniquely on all `T_λ`, `U_λ` except
`U_{−m+1} = U₀`, and `d_kd_j`, `d_j²` except `T_{−m+2} = T₁` and `U₀`. Among continuous members
homogeneous of the degree of the value:

* `subsingleton_dCoordD_distT_iff_of_one`, `subsingleton_dCoordD_distU_iff_of_one` — `d₁T_λ`,
  `d₁U_λ` (degree `λ − 1`) are unique iff `λ ≠ 0`: the printed `U₀` is right, `T₀` is missing
  (members `∂₁T₀ = 0` and `δ`);
* `subsingleton_dCoordD2_distT_iff_of_one`, `subsingleton_dCoordD2_distU_iff_of_one` — `d₁²T_λ`,
  `d₁²U_λ` (degree `λ − 2`) are unique iff `λ ∉ {0, 1}`: beside the printed `T₁` (`δ`) and `U₀`
  (`∂₁δ`), also `T₀` (`∂₁δ`) and `U₁` (`δ`);
* `not_isHomogeneousD_of_mem_dCoordD_distT_pole_of_one` and the `distU`, `dCoordD2` versions
  (with `not_isHomogeneousD_add_add_of_defect_of_one`) —
  at the poles, `λ = −1 − 2l` for `T_λ` and `λ = −2 − 2l` for `U_λ`, no continuous member is
  homogeneous (for `d₁`, no member at all): the defect of `T_λ`, `U_λ` survives `∂₁`, `∂₁²` and
  every added `δc + ∂₁δc'`, so uniqueness holds there vacuously. The `m ≥ 2` mechanism
  (Lemma 7.2 (2)–(3), false for `m = 1`, and the `W^nδ`) gives nothing more: of its failures at
  `λ = 1 − m − 2l` for `T_λ`, only `T₀` remains.

With [Bra24a, Definition 10] (`IsEvenD`, `IsOddD` of `DivisionByX.DimensionOne.Parity`) and the
symmetry on the value, as in Proposition A.5: `T_λ` is even and `U_λ` odd (`isEvenD_distT`,
`isOddD_distU`), and `∂₁`
exchanges the parities, so the members of matching parity are odd in `d₁T_λ`, even in `d₁U_λ`,
even in `d₁²T_λ` and odd in `d₁²U_λ`. (The reading of Proposition 8.2 (2), `A` signum-radial and
`B` radial, is void for `m = 1`: every distribution is both.)

* `subsingleton_dCoordD_isOddD_of_one`, `subsingleton_dCoordD2_isEvenD_of_one`,
  `subsingleton_dCoordD2_isOddD_of_one` — for every `T`, `d₁T` has at most one odd member,
  continuous or not, `d₁²T` at most one continuous even (odd) member homogeneous of a degree
  `μ ≠ −1` (`μ ≠ −2`);
* `dCoordD_distT_isOddD_of_one` — the odd members of `d₁T_λ` are exactly `∂₁T_λ`, for
  every `λ`, poles included;
* `not_subsingleton_dCoordD_distU_isEvenD_of_one`, `subsingleton_dCoordD_distU_isEvenD_iff_of_one`
  — every `δc` is even, so parity leaves `d₁U_λ` as it was: not unique, and among homogeneous
  members unique iff `λ ≠ 0`;
* `subsingleton_dCoordD2_distT_isEvenD_iff_of_one`,
  `subsingleton_dCoordD2_distU_isOddD_iff_of_one` — the even homogeneous members of `d₁²T_λ` are
  unique iff `λ ≠ 1`, the odd ones of `d₁²U_λ` iff `λ ≠ 0`.

So, read with Definition 10 and homogeneity, the exceptions for `m = 1` are exactly the printed
ones: `U₀` for `d₁`, `T₁` and `U₀` for `d₁²`.
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis ClassicalAnalysis

open scoped Distributions

/-! ## `d₁T = ∂₁T + ker x` -/

/-- Every member `R` of `d₁T` has `x(R − ∂₁T) = 0`: `x(A − x₁B) = e₁T − e₁r²B = 0` (`m = 1`). -/
private theorem vecMulD_sub_coordDerivD_of_mem_dCoordD_of_one {T R : CliffordDist 1}
    (h : R ∈ dCoordD 0 T) : vecMulD (R - coordDerivD 0 T) = 0 := by
  obtain ⟨A, hA, B, hB, rfl⟩ := h
  rw [mem_divX] at hA
  rw [mem_divNormSq] at hB
  rw [add_sub_cancel_right, map_sub, hA, vecMulD_eq_of_one (coordMulD 0 B),
    ← normSqMulD_eq_of_one, hB, sub_self]

/-- **`d₁T = ∂₁T + ker x`** (`m = 1`): with `B ∈ [r⁻²T]` (`divNormSq_nonempty`), `A = R − ∂₁T +
x₁B` solves `xA = e₁T`. -/
theorem mem_dCoordD_iff_of_one {T R : CliffordDist 1} :
    R ∈ dCoordD 0 T ↔ vecMulD (R - coordDerivD 0 T) = 0 := by
  obtain ⟨B, hB⟩ := divNormSq_nonempty one_pos T
  refine ⟨vecMulD_sub_coordDerivD_of_mem_dCoordD_of_one,
    fun h => ⟨R - coordDerivD 0 T + coordMulD 0 B, ?_, B, hB, by abel⟩⟩
  rw [mem_divX, map_add, h, zero_add, vecMulD_eq_of_one (coordMulD 0 B),
    ← normSqMulD_eq_of_one, mem_divNormSq.1 hB]

/-- **`∂₁T ∈ d₁T`** (`m = 1`). -/
private theorem coordDerivD_mem_dCoordD_of_one
    {T : CliffordDist 1} : coordDerivD 0 T ∈ dCoordD 0 T :=
  mem_dCoordD_iff_of_one.2 (by rw [sub_self, map_zero])

/-- **Two members of `d₁T` differ by some `δc`** (`m = 1`), for every `T`, continuous or not. -/
theorem exists_sub_eq_of_mem_dCoordD_of_one {T R₁ R₂ : CliffordDist 1} (h₁ : R₁ ∈ dCoordD 0 T)
    (h₂ : R₂ ∈ dCoordD 0 T) : ∃ c : ComplexClifford 1, R₁ - R₂ = rmulD c (deltaD 1) :=
  vecMulD_eq_zero_iff_of_one.1 (by
    rw [show R₁ - R₂ = (R₁ - coordDerivD 0 T) - (R₂ - coordDerivD 0 T) by abel, map_sub,
      vecMulD_sub_coordDerivD_of_mem_dCoordD_of_one h₁,
      vecMulD_sub_coordDerivD_of_mem_dCoordD_of_one h₂, sub_zero])

/-- **`d₁T` has at most one member homogeneous of degree `μ ≠ −1`**, continuous or not, for every
`T` (`m = 1`): the difference, some `δc`, has degree `−1`. -/
theorem subsingleton_dCoordD_isHomogeneousD_of_one {μ : ℂ} (hμ : μ ≠ -1) (T : CliffordDist 1) :
    {R ∈ dCoordD 0 T | IsHomogeneousD μ R}.Subsingleton := by
  rintro R₁ ⟨h₁, hh₁⟩ R₂ ⟨h₂, hh₂⟩
  obtain ⟨c, hc⟩ := exists_sub_eq_of_mem_dCoordD_of_one h₁ h₂
  have hX := hh₁.sub hh₂
  rw [hc] at hX
  rw [← sub_eq_zero, hc]
  exact rmulD_deltaD_eq_zero_of_eulerD (fun h => hμ (by push_cast at h; exact h)) hX

/-- With `∂₁T` homogeneous of degree `−1`, `∂₁T` and `∂₁T + δ` are two continuous members of `d₁T`
of that degree, both with any property `P` they share (`m = 1`). -/
private theorem not_subsingleton_dCoordD_of_one {T : CliffordDist 1} (hTc : IsContinuousD T)
    (hh : IsHomogeneousD (-1) (coordDerivD 0 T))
    (P : CliffordDist 1 → Prop) (hP : P (coordDerivD 0 T)) (hPδ : P (coordDerivD 0 T + deltaD 1)) :
    ¬ {R ∈ dCoordD 0 T | IsContinuousD R ∧ P R ∧ IsHomogeneousD (-1) R}.Subsingleton := by
  intro h
  have h1 : coordDerivD 0 T ∈ dCoordD 0 T := coordDerivD_mem_dCoordD_of_one
  have hne : coordDerivD 0 T + deltaD 1 ≠ coordDerivD 0 T := fun h =>
    deltaD_ne_zero (by simpa using h)
  refine hne (h ⟨add_mem_dCoordD_of_vecMulD_eq_zero h1 vecMulD_deltaD,
    (hTc.coordDerivD 0).add isContinuousD_deltaD, hPδ, ?_⟩ ⟨h1, hTc.coordDerivD 0, hP, hh⟩)
  rw [IsHomogeneousD, map_add, hh, eulerD_deltaD]
  push_cast
  module

/-- **`d₁` on homogeneous `T`** (`m = 1`): for `T` continuous and homogeneous of degree `k`, `d₁T`
has at most one continuous member homogeneous of degree `k − 1` iff `k ≠ 0`. -/
theorem subsingleton_dCoordD_isHomogeneousD_iff_of_one {T : CliffordDist 1}
    (hTc : IsContinuousD T) {k : ℂ} (hT : IsHomogeneousD k T) :
    {R ∈ dCoordD 0 T | IsContinuousD R ∧ IsHomogeneousD (k - 1) R}.Subsingleton ↔ k ≠ 0 := by
  refine ⟨fun h hk => ?_, fun hk => (subsingleton_dCoordD_isHomogeneousD_of_one
    (fun h => hk (by linear_combination h)) T).anti fun _ ⟨a, _, b⟩ => ⟨a, b⟩⟩
  subst hk
  rw [zero_sub] at h
  have hh := hT.coordDerivD 0
  rw [zero_sub] at hh
  exact not_subsingleton_dCoordD_of_one hTc hh (fun _ => True) trivial trivial
    (h.anti fun _ ⟨h1, h2, _, h3⟩ => ⟨h1, h2, h3⟩)

/-! ## The poles -/

/-- `∂₁∂ᵏδ ≠ 0` (`m = 1`): `∂^{k+1}δ = e₁∂₁∂ᵏδ`. -/
private theorem coordDerivD_diracDeltaPow_ne_zero_of_one (k : ℕ) :
    coordDerivD 0 (diracDeltaPow 1 k) ≠ 0 := fun h =>
  diracDeltaPow_ne_zero one_pos (k + 1) (by
    rw [diracDeltaPow_succ, diracD_apply, Fin.sum_univ_one, h, map_zero])

/-- Every member of `d₁T` is `∂₁T + δc` (`m = 1`). -/
private theorem exists_eq_add_of_mem_dCoordD_of_one {T R : CliffordDist 1} (hR : R ∈ dCoordD 0 T) :
    ∃ c : ComplexClifford 1, R = coordDerivD 0 T + rmulD c (deltaD 1) := by
  obtain ⟨c, hc'⟩ := vecMulD_eq_zero_iff_of_one.1 (vecMulD_sub_coordDerivD_of_mem_dCoordD_of_one hR)
  exact ⟨c, eq_add_of_sub_eq' hc'⟩

/-- **`d₁T_λ` at the poles `λ = −1 − 2l`** (`m = 1`): no member, continuous or not, is homogeneous
of degree `λ − 1`; `E∂₁T_λ − (λ − 1)∂₁T_λ` is a nonzero multiple of `∂₁∂^{2l}δ`. -/
theorem not_isHomogeneousD_of_mem_dCoordD_distT_pole_of_one (l : ℕ) {R : CliffordDist 1}
    (hR : R ∈ dCoordD 0 (distT 1 (-1 - 2 * l))) :
    ¬ IsHomogeneousD (-2 - 2 * l) R := by
  obtain ⟨c, rfl⟩ := exists_eq_add_of_mem_dCoordD_of_one hR
  have hT := eulerD_distT_exceptional (m := 1) one_pos l
  push_cast at hT
  refine not_isHomogeneousD_add_of_defect (P := coordDerivD 0 (diracDeltaPow 1 (2 * l)))
    (κ := (((-1) ^ l * (1 + 2 * l) * sphereArea 1 / cmlCoeff 1 l : ℝ) : ℂ)) ?_ ?_
    (eulerD_rmulD_deltaD c) ?_ (coordDerivD_diracDeltaPow_ne_zero_of_one _)
  · rw [eulerD_coordDerivD, hT]
    simp only [map_add, map_smul]
    module
  · rw [eulerD_coordDerivD, eulerD_diracDeltaPow, map_smul]
    push_cast
    module
  · simpa using (pole_defect_ne_zero (m := 1) one_pos l).1

/-- **`d₁U_λ` at the poles `λ = −2 − 2l`** (`m = 1`): no member, continuous or not, is homogeneous
of degree `λ − 1`. -/
theorem not_isHomogeneousD_of_mem_dCoordD_distU_pole_of_one (l : ℕ) {R : CliffordDist 1}
    (hR : R ∈ dCoordD 0 (distU 1 (-2 - 2 * l))) :
    ¬ IsHomogeneousD (-3 - 2 * l) R := by
  obtain ⟨c, rfl⟩ := exists_eq_add_of_mem_dCoordD_of_one hR
  have hU := eulerD_distU_exceptional (m := 1) one_pos l
  rw [show -((1 : ℕ) : ℂ) - 2 * l - 1 = -2 - 2 * l by push_cast; ring] at hU
  refine not_isHomogeneousD_add_of_defect (P := coordDerivD 0 (diracDeltaPow 1 (2 * l + 1)))
    (κ := (((-1) ^ (l + 1) * sphereArea 1 / cmlCoeff 1 l : ℝ) : ℂ)) ?_ ?_
    (eulerD_rmulD_deltaD c) (pole_defect_ne_zero (m := 1) one_pos l).2
    (coordDerivD_diracDeltaPow_ne_zero_of_one _)
  · rw [eulerD_coordDerivD, hU]
    simp only [map_add, map_smul]
    push_cast
    module
  · rw [eulerD_coordDerivD, eulerD_diracDeltaPow, map_smul]
    push_cast
    module

/-! ## The families -/

/-- `T₀`, `T₁` are homogeneous (`m = 1`, off the poles `−1 − 2l`). -/
private theorem isHomogeneousD_distT_zero_one_of_one :
    IsHomogeneousD 0 (distT 1 0) ∧ IsHomogeneousD 1 (distT 1 1) := by
  constructor <;> refine eulerD_distT fun l h => ?_ <;>
    have := congrArg Complex.re h <;>
    simp only [Complex.zero_re, Complex.one_re, Nat.cast_one, Complex.sub_re, Complex.neg_re,
      Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat, Complex.natCast_im,
      mul_zero, sub_zero] at this <;>
    nlinarith [(l.cast_nonneg : (0 : ℝ) ≤ l)]

/-- `U₀`, `U₁` are homogeneous (`m = 1`): `U₀ = U_{1−m}` by [Bra24a, (33)], `U₁` off the poles. -/
private theorem isHomogeneousD_distU_zero_one_of_one :
    IsHomogeneousD 0 (distU 1 0) ∧ IsHomogeneousD 1 (distU 1 1) := by
  refine ⟨?_, eulerD_distU fun l h => ?_⟩
  · have := eulerD_distU_one_sub (m := 1) one_pos
    rwa [Nat.cast_one, sub_self] at this
  · have := congrArg Complex.re h
    simp only [Complex.one_re, Nat.cast_one, Complex.add_re, Complex.sub_re, Complex.neg_re,
      Complex.mul_re, Complex.re_ofNat, Complex.natCast_re, Complex.im_ofNat, Complex.natCast_im,
      mul_zero, sub_zero, right_eq_add] at this
    nlinarith [(l.cast_nonneg : (0 : ℝ) ≤ l)]

/-- **`d₁` on a family** (`m = 1`): for continuous `F s` with `F 0` homogeneous of degree `0`,
`d₁(F s)` has at most one continuous member homogeneous of degree `s − 1` iff `s ≠ 0`. -/
private theorem subsingleton_dCoordD_iff_of_one {F : ℂ → CliffordDist 1}
    (hc : ∀ s, IsContinuousD (F s)) (h0 : IsHomogeneousD 0 (F 0)) (s : ℂ) :
    {R ∈ dCoordD 0 (F s) | IsContinuousD R ∧ IsHomogeneousD (s - 1) R}.Subsingleton ↔
      s ≠ 0 := by
  refine ⟨fun h hs => ?_, fun hs => (subsingleton_dCoordD_isHomogeneousD_of_one
    (fun h => hs (by linear_combination h)) _).anti fun _ ⟨a, _, b⟩ => ⟨a, b⟩⟩
  subst hs
  exact (subsingleton_dCoordD_isHomogeneousD_iff_of_one (hc 0) h0).1 h rfl

/-- **`d₁T_λ` on the full class** (`m = 1`): at most one continuous member homogeneous of degree `λ
− 1` iff `λ ≠ 0`; at `λ = 0`, `∂₁T₀` and `∂₁T₀ + δ`. -/
theorem subsingleton_dCoordD_distT_iff_of_one (s : ℂ) :
    {R ∈ dCoordD 0 (distT 1 s) | IsContinuousD R ∧ IsHomogeneousD (s - 1) R}.Subsingleton ↔
      s ≠ 0 :=
  subsingleton_dCoordD_iff_of_one (F := distT 1) (isContinuousD_distT one_pos)
    isHomogeneousD_distT_zero_one_of_one.1 s

/-- **`d₁U_λ` on the full class** (`m = 1`): at most one continuous member homogeneous of degree `λ
− 1` iff `λ ≠ 0 = −m + 1`; at `λ = 0`, `∂₁U₀` and `∂₁U₀ + δ`. -/
theorem subsingleton_dCoordD_distU_iff_of_one (s : ℂ) :
    {R ∈ dCoordD 0 (distU 1 s) | IsContinuousD R ∧ IsHomogeneousD (s - 1) R}.Subsingleton ↔
      s ≠ 0 :=
  subsingleton_dCoordD_iff_of_one (F := distU 1) (isContinuousD_distU one_pos)
    isHomogeneousD_distU_zero_one_of_one.1 s

/-! ## `d₁²T = ∂₁²T + ker r²` -/

/-- Two members of `d₁²T` differ by a null-solution of `r²` (`m = 1`): `R − ∂₁S` and `S₁ − S₂` are
null-solutions of `x₁`, and `x₁²∂₁N = −x₁N = 0` for `x₁N = 0`. -/
private theorem normSqMulD_sub_of_mem_dCoordD2_of_one {T R₁ R₂ : CliffordDist 1}
    (h₁ : R₁ ∈ dCoordD2 0 0 T) (h₂ : R₂ ∈ dCoordD2 0 0 T) : normSqMulD (R₁ - R₂) = 0 := by
  obtain ⟨S₁, hS₁, hR₁⟩ := h₁
  obtain ⟨S₂, hS₂, hR₂⟩ := h₂
  have key : ∀ {T R : CliffordDist 1}, R ∈ dCoordD 0 T → coordMulD 0 (R - coordDerivD 0 T) = 0 :=
    fun h => vecMulD_eq_zero_iff_coordMulD_of_one.1
      (vecMulD_sub_coordDerivD_of_mem_dCoordD_of_one h)
  have a := key hR₁
  have b := key hR₂
  have c := key hS₁
  have d := key hS₂
  have hM : coordMulD 0 (S₁ - S₂) = 0 := by
    rw [show S₁ - S₂ = (S₁ - coordDerivD 0 T) - (S₂ - coordDerivD 0 T) by abel, map_sub, c, d,
      sub_self]
  have h1 : coordMulD 0 (coordDerivD 0 (S₁ - S₂)) = -(S₁ - S₂) := by
    rw [coordMulD_coordDerivD, hM, map_zero]
    simp
  rw [normSqMulD_eq_of_one, show R₁ - R₂ = (R₁ - coordDerivD 0 S₁) - (R₂ - coordDerivD 0 S₂) +
      coordDerivD 0 (S₁ - S₂) by rw [map_sub]; abel, map_add, map_sub, a, b, h1, sub_zero,
    zero_add, map_neg, hM, neg_zero]

/-- **Two continuous members of `d₁²T` differ by some `δc + ∂₁δc'`** (`m = 1`), for every `T`. -/
theorem exists_sub_eq_of_mem_dCoordD2_of_one {T R₁ R₂ : CliffordDist 1}
    (h₁ : R₁ ∈ dCoordD2 0 0 T) (h₂ : R₂ ∈ dCoordD2 0 0 T) (hc₁ : IsContinuousD R₁)
    (hc₂ : IsContinuousD R₂) : ∃ c c' : ComplexClifford 1,
      R₁ - R₂ = rmulD c (deltaD 1) + rmulD c' (coordDerivD 0 (deltaD 1)) :=
  exists_eq_add_of_normSqMulD_eq_zero_of_one (hc₁.sub hc₂)
    (normSqMulD_sub_of_mem_dCoordD2_of_one h₁ h₂)

/-- **`∂₁²T + δc + ∂₁δc' ∈ d₁²T`** (`m = 1`): `∂₁T + δc' ∈ d₁T`, and `∂₁²T + δc + ∂₁δc'` differs
from `∂₁(∂₁T + δc')` by the null-solution `δc` of `x`. -/
theorem coordDerivD_coordDerivD_add_mem_dCoordD2_of_one {T : CliffordDist 1}
    (c c' : ComplexClifford 1) :
    coordDerivD 0 (coordDerivD 0 T) + rmulD c (deltaD 1) +
      rmulD c' (coordDerivD 0 (deltaD 1)) ∈ dCoordD2 0 0 T := by
  have hS : coordDerivD 0 T + rmulD c' (deltaD 1) ∈ dCoordD 0 T :=
    add_mem_dCoordD_of_vecMulD_eq_zero coordDerivD_mem_dCoordD_of_one
      (by rw [vecMulD_rmulD, vecMulD_deltaD, map_zero])
  refine ⟨_, hS, mem_dCoordD_iff_of_one.2 ?_⟩
  rw [map_add, rmulD_coordDerivD, show ∀ X Y Z : CliffordDist 1, X + Y + Z - (X + Z) = Y by
    intros; abel, vecMulD_rmulD, vecMulD_deltaD, map_zero]

/-- **`∂₁²T ∈ d₁²T`** (`m = 1`). -/
private theorem coordDerivD_coordDerivD_mem_dCoordD2_of_one {T : CliffordDist 1} :
    coordDerivD 0 (coordDerivD 0 T) ∈ dCoordD2 0 0 T := by
  simpa [rmulD_zero_left] using coordDerivD_coordDerivD_add_mem_dCoordD2_of_one (T := T) 0 0

/-- **`d₁²T` has at most one continuous member homogeneous of degree `μ ∉ {−1, −2}`**, for every `T`
(`m = 1`): `(μ + 1)δc = −(μ + 2)∂₁δc'`, even and odd, vanishes. -/
theorem subsingleton_dCoordD2_isHomogeneousD_of_one {μ : ℂ} (h1 : μ ≠ -1) (h2 : μ ≠ -2)
    (T : CliffordDist 1) :
    {R ∈ dCoordD2 0 0 T | IsContinuousD R ∧ IsHomogeneousD μ R}.Subsingleton := by
  rintro R₁ ⟨h₁, hc₁, hh₁⟩ R₂ ⟨h₂, hc₂, hh₂⟩
  obtain ⟨c, c', hD⟩ := exists_sub_eq_of_mem_dCoordD2_of_one h₁ h₂ hc₁ hc₂
  have hX := hh₁.sub hh₂
  rw [hD, IsHomogeneousD, map_add, eulerD_rmulD_deltaD, eulerD_rmulD_coordDerivD_deltaD] at hX
  set A := rmulD c (deltaD 1)
  set B := rmulD c' (coordDerivD 0 (deltaD 1))
  have hE : (μ + 1) • A = -(μ + 2) • B := by
    push_cast at hX
    linear_combination (norm := module) -hX
  have hA : (μ + 1) • A = 0 := IsEvenD.eq_zero_of_isOddD ((isEvenD_rmulD_deltaD c).smul _)
    (hE ▸ (isOddD_rmulD_coordDerivD_deltaD c' 0).smul _)
  have hB : (μ + 2) • B = 0 := by
    rw [hA, neg_smul, eq_comm, neg_eq_zero] at hE
    exact hE
  rw [← sub_eq_zero, hD,
    (smul_eq_zero.1 hA).resolve_left (fun h => h1 (by linear_combination h)),
    (smul_eq_zero.1 hB).resolve_left (fun h => h2 (by linear_combination h)), add_zero]

/-- With `∂₁²T` and a nonzero `N = δc + ∂₁δc'` homogeneous of degree `μ`, `∂₁²T` and `∂₁²T + N` are
two continuous members of `d₁²T` of that degree, both with any property `P` they share (`m = 1`). -/
private theorem not_subsingleton_dCoordD2_of_one {T : CliffordDist 1} (hTc : IsContinuousD T)
    {μ : ℂ}
    (hh : IsHomogeneousD μ (coordDerivD 0 (coordDerivD 0 T))) {c c' : ComplexClifford 1}
    (hN : rmulD c (deltaD 1) + rmulD c' (coordDerivD 0 (deltaD 1)) ≠ 0)
    (hNh : IsHomogeneousD μ (rmulD c (deltaD 1) + rmulD c' (coordDerivD 0 (deltaD 1))))
    (P : CliffordDist 1 → Prop) (hP : P (coordDerivD 0 (coordDerivD 0 T)))
    (hPN : P (coordDerivD 0 (coordDerivD 0 T) + rmulD c (deltaD 1) +
      rmulD c' (coordDerivD 0 (deltaD 1)))) :
    ¬ {R ∈ dCoordD2 0 0 T | IsContinuousD R ∧ P R ∧ IsHomogeneousD μ R}.Subsingleton := by
  intro h
  have hc := (hTc.coordDerivD 0).coordDerivD 0
  have hR0 : coordDerivD 0 (coordDerivD 0 T) ∈ dCoordD2 0 0 T :=
    coordDerivD_coordDerivD_mem_dCoordD2_of_one
  have := h ⟨coordDerivD_coordDerivD_add_mem_dCoordD2_of_one c c',
    (hc.add (isContinuousD_deltaD.rmulD c)).add ((isContinuousD_deltaD.coordDerivD 0).rmulD c'),
    hPN, by rw [add_assoc, IsHomogeneousD, map_add, hh, hNh, ← smul_add]⟩ ⟨hR0, hc, hP, hh⟩
  rw [add_assoc, add_eq_left] at this
  exact hN this

/-- The witnesses `δ` (degree `1 − 2`) and `∂₁δ` (degree `0 − 2`), written `δc + ∂₁δc'` (`m = 1`).
-/
private theorem isHomogeneousD_deltaD_coordDerivD_deltaD_of_one :
    IsHomogeneousD (1 - 2) (rmulD 1 (deltaD 1) + rmulD 0 (coordDerivD 0 (deltaD 1))) ∧
      IsHomogeneousD (0 - 2) (rmulD 0 (deltaD 1) + rmulD 1 (coordDerivD 0 (deltaD 1))) ∧
      rmulD 1 (deltaD 1) + rmulD 0 (coordDerivD 0 (deltaD 1)) ≠ 0 ∧
      rmulD 0 (deltaD 1) + rmulD 1 (coordDerivD 0 (deltaD 1)) ≠ 0 := by
  simp only [rmulD_zero_left, rmulD_one, add_zero, zero_add]
  refine ⟨?_, ?_, deltaD_ne_zero, coordDerivD_diracDeltaPow_ne_zero_of_one 0⟩
  · rw [IsHomogeneousD, eulerD_deltaD]; push_cast; norm_num
  · rw [IsHomogeneousD, eulerD_coordDerivD_deltaD]; push_cast; norm_num

/-- **`d₁²` on homogeneous `T`** (`m = 1`): for `T` continuous and homogeneous of degree `k`, `d₁²T`
has at most one continuous member homogeneous of degree `k − 2` iff `k ∉ {0, 1}`. -/
theorem subsingleton_dCoordD2_isHomogeneousD_iff_of_one {T : CliffordDist 1}
    (hTc : IsContinuousD T) {k : ℂ} (hT : IsHomogeneousD k T) :
    {R ∈ dCoordD2 0 0 T | IsContinuousD R ∧ IsHomogeneousD (k - 2) R}.Subsingleton ↔
      k ≠ 0 ∧ k ≠ 1 := by
  refine ⟨fun h => ?_, fun hk => subsingleton_dCoordD2_isHomogeneousD_of_one
    (fun h => hk.2 (by linear_combination h)) (fun h => hk.1 (by linear_combination h)) T⟩
  obtain ⟨h1, h2, h3, h4⟩ := isHomogeneousD_deltaD_coordDerivD_deltaD_of_one
  have h' : {R ∈ dCoordD2 0 0 T | IsContinuousD R ∧ True ∧
      IsHomogeneousD (k - 2) R}.Subsingleton := h.anti fun _ ⟨a, b, _, c⟩ => ⟨a, b, c⟩
  constructor <;> rintro rfl
  · exact not_subsingleton_dCoordD2_of_one hTc (hT.coordDerivD_coordDerivD 0) h4 h2
      (fun _ => True) trivial trivial h'
  · exact not_subsingleton_dCoordD2_of_one hTc (hT.coordDerivD_coordDerivD 0) h3 h1
      (fun _ => True) trivial trivial h'

/-- **`d₁²` on a family** (`m = 1`): for continuous `F s` with `F 0`, `F 1` homogeneous of
degrees `0`, `1`, `d₁²(F s)` has at most one continuous member homogeneous of degree `s − 2` iff
`s ∉ {0, 1}`. -/
private theorem subsingleton_dCoordD2_iff_of_one {F : ℂ → CliffordDist 1}
    (hc : ∀ s, IsContinuousD (F s)) (h01 : IsHomogeneousD 0 (F 0) ∧ IsHomogeneousD 1 (F 1))
    (s : ℂ) :
    {R ∈ dCoordD2 0 0 (F s) | IsContinuousD R ∧ IsHomogeneousD (s - 2) R}.Subsingleton ↔
      s ≠ 0 ∧ s ≠ 1 := by
  refine ⟨fun h => ⟨fun hs => ?_, fun hs => ?_⟩, fun hs =>
    subsingleton_dCoordD2_isHomogeneousD_of_one (fun h => hs.2 (by linear_combination h))
      (fun h => hs.1 (by linear_combination h)) _⟩ <;> subst hs
  · exact ((subsingleton_dCoordD2_isHomogeneousD_iff_of_one (hc 0) h01.1).1 h).1 rfl
  · exact ((subsingleton_dCoordD2_isHomogeneousD_iff_of_one (hc 1) h01.2).1 h).2 rfl

/-- **`d₁²T_λ` on the full class** (`m = 1`): at most one continuous member homogeneous of degree `λ
− 2` iff `λ ∉ {0, 1}`; the printed exception is `T_{−m+2} = T₁` only. -/
theorem subsingleton_dCoordD2_distT_iff_of_one (s : ℂ) :
    {R ∈ dCoordD2 0 0 (distT 1 s) | IsContinuousD R ∧ IsHomogeneousD (s - 2) R}.Subsingleton ↔
      s ≠ 0 ∧ s ≠ 1 :=
  subsingleton_dCoordD2_iff_of_one (F := distT 1) (isContinuousD_distT one_pos)
    isHomogeneousD_distT_zero_one_of_one s

/-- **`d₁²U_λ` on the full class** (`m = 1`): at most one continuous member homogeneous of degree `λ
− 2` iff `λ ∉ {0, 1}`; the printed exception is `U_{−m+1} = U₀` only. -/
theorem subsingleton_dCoordD2_distU_iff_of_one (s : ℂ) :
    {R ∈ dCoordD2 0 0 (distU 1 s) | IsContinuousD R ∧ IsHomogeneousD (s - 2) R}.Subsingleton ↔
      s ≠ 0 ∧ s ≠ 1 :=
  subsingleton_dCoordD2_iff_of_one (F := distU 1) (isContinuousD_distU one_pos)
    isHomogeneousD_distU_zero_one_of_one s

/-! ## The poles for `d₁²` -/

/-- `∂₁²∂ᵏδ ≠ 0` (`m = 1`): `∂^{k+2}δ = e₁²∂₁²∂ᵏδ`. -/
private theorem coordDerivD_coordDerivD_diracDeltaPow_ne_zero_of_one (k : ℕ) :
    coordDerivD 0 (coordDerivD 0 (diracDeltaPow 1 k)) ≠ 0 := fun h =>
  diracDeltaPow_ne_zero one_pos (k + 2) (by
    rw [diracDeltaPow_succ, diracDeltaPow_succ, diracD_apply, diracD_apply, Fin.sum_univ_one,
      Fin.sum_univ_one, ← lmulD_coordDerivD, h, map_zero, map_zero])

/-- **Three degrees**: if `EA = μA + κP`, `P ≠ 0` homogeneous of degree `μ ∉ {−1, −2}`, `κ ≠ 0`,
then no `A + δc + ∂₁δc'` is homogeneous of degree `μ` (`m = 1`): `(E + 1)(E + 2)` leaves
`κ(μ + 1)(μ + 2)P`. -/
private theorem not_isHomogeneousD_add_add_of_defect_of_one {μ κ : ℂ} {A P : CliffordDist 1}
    (hA : eulerD A = μ • A + κ • P) (hP : eulerD P = μ • P) (hκ : κ ≠ 0) (hP0 : P ≠ 0)
    (h1 : μ ≠ -1) (h2 : μ ≠ -2) (c c' : ComplexClifford 1) :
    ¬ IsHomogeneousD μ (A + rmulD c (deltaD 1) + rmulD c' (coordDerivD 0 (deltaD 1))) := by
  intro h
  rw [IsHomogeneousD, map_add, map_add, hA, eulerD_rmulD_deltaD,
    eulerD_rmulD_coordDerivD_deltaD] at h
  have e0 : κ • P + (-1 - μ) • rmulD c (deltaD 1) +
      (-2 - μ) • rmulD c' (coordDerivD 0 (deltaD 1)) = 0 := by
    push_cast at h
    linear_combination (norm := module) h
  have e1 := congrArg eulerD e0
  simp only [map_add, map_smul, hP, eulerD_rmulD_deltaD, eulerD_rmulD_coordDerivD_deltaD,
    map_zero] at e1
  have e2 := congrArg eulerD e1
  simp only [map_add, map_smul, hP, eulerD_rmulD_deltaD, eulerD_rmulD_coordDerivD_deltaD,
    map_zero] at e2
  have : (κ * ((μ + 1) * (μ + 2))) • P = 0 := by
    push_cast at e1 e2
    linear_combination (norm := module) e2 + (3 : ℂ) • e1 + (2 : ℂ) • e0
  refine (smul_eq_zero.1 this).elim (fun h => ?_) hP0
  exact mul_ne_zero hκ (mul_ne_zero (fun h => h1 (by linear_combination h))
    (fun h => h2 (by linear_combination h))) h

/-- For `T` continuous, every continuous member of `d₁²T` is `∂₁²T + δc + ∂₁δc'` (`m = 1`). -/
private theorem exists_eq_add_of_mem_dCoordD2_of_one {T R : CliffordDist 1}
    (hR : R ∈ dCoordD2 0 0 T)
    (hc : IsContinuousD R) (hTc : IsContinuousD T) : ∃ c c' : ComplexClifford 1,
      R = coordDerivD 0 (coordDerivD 0 T) + rmulD c (deltaD 1) +
        rmulD c' (coordDerivD 0 (deltaD 1)) := by
  obtain ⟨c, c', h⟩ := exists_sub_eq_of_mem_dCoordD2_of_one hR
    coordDerivD_coordDerivD_mem_dCoordD2_of_one hc ((hTc.coordDerivD 0).coordDerivD 0)
  exact ⟨c, c', by rw [add_assoc, ← h, add_sub_cancel]⟩

/-- **`d₁²T_λ` at the poles `λ = −1 − 2l`** (`m = 1`): no continuous member is homogeneous of degree
`λ − 2`. -/
theorem not_isHomogeneousD_of_mem_dCoordD2_distT_pole_of_one (l : ℕ) {R : CliffordDist 1}
    (hR : R ∈ dCoordD2 0 0 (distT 1 (-1 - 2 * l))) (hc : IsContinuousD R) :
    ¬ IsHomogeneousD (-3 - 2 * l) R := by
  obtain ⟨c, c', rfl⟩ := exists_eq_add_of_mem_dCoordD2_of_one hR hc (isContinuousD_distT one_pos _)
  have hT := eulerD_distT_exceptional (m := 1) one_pos l
  push_cast at hT
  have hre : ∀ a : ℝ, a < 3 → (-3 - 2 * l : ℂ) ≠ -a := fun a ha h => by
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.neg_re, Complex.re_ofNat, Complex.mul_re, Complex.natCast_re,
      Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero, Complex.ofReal_re] at this
    nlinarith [(l.cast_nonneg : (0 : ℝ) ≤ l)]
  refine not_isHomogeneousD_add_add_of_defect_of_one
    (P := coordDerivD 0 (coordDerivD 0 (diracDeltaPow 1 (2 * l))))
    (κ := (((-1) ^ l * (1 + 2 * l) * sphereArea 1 / cmlCoeff 1 l : ℝ) : ℂ)) ?_ ?_ ?_
    (coordDerivD_coordDerivD_diracDeltaPow_ne_zero_of_one _) (by simpa using hre 1 (by norm_num))
    (by simpa using hre 2 (by norm_num)) c c'
  · rw [eulerD_coordDerivD, eulerD_coordDerivD, hT]
    simp only [map_add, map_sub, map_smul]
    module
  · rw [eulerD_coordDerivD, eulerD_coordDerivD, eulerD_diracDeltaPow]
    simp only [map_sub, map_smul]
    push_cast
    module
  · simpa using (pole_defect_ne_zero (m := 1) one_pos l).1

/-- **`d₁²U_λ` at the poles `λ = −2 − 2l`** (`m = 1`): no continuous member is homogeneous of degree
`λ − 2`. -/
theorem not_isHomogeneousD_of_mem_dCoordD2_distU_pole_of_one (l : ℕ) {R : CliffordDist 1}
    (hR : R ∈ dCoordD2 0 0 (distU 1 (-2 - 2 * l))) (hc : IsContinuousD R) :
    ¬ IsHomogeneousD (-4 - 2 * l) R := by
  obtain ⟨c, c', rfl⟩ := exists_eq_add_of_mem_dCoordD2_of_one hR hc (isContinuousD_distU one_pos _)
  have hU := eulerD_distU_exceptional (m := 1) one_pos l
  rw [show -((1 : ℕ) : ℂ) - 2 * l - 1 = -2 - 2 * l by push_cast; ring] at hU
  have hre : ∀ a : ℝ, a < 4 → (-4 - 2 * l : ℂ) ≠ -a := fun a ha h => by
    have := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.neg_re, Complex.re_ofNat, Complex.mul_re, Complex.natCast_re,
      Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero, Complex.ofReal_re] at this
    nlinarith [(l.cast_nonneg : (0 : ℝ) ≤ l)]
  refine not_isHomogeneousD_add_add_of_defect_of_one
    (P := coordDerivD 0 (coordDerivD 0 (diracDeltaPow 1 (2 * l + 1))))
    (κ := (((-1) ^ (l + 1) * sphereArea 1 / cmlCoeff 1 l : ℝ) : ℂ)) ?_ ?_
    (pole_defect_ne_zero (m := 1) one_pos l).2
    (coordDerivD_coordDerivD_diracDeltaPow_ne_zero_of_one _) (by simpa using hre 1 (by norm_num))
    (by simpa using hre 2 (by norm_num)) c c'
  · rw [eulerD_coordDerivD, eulerD_coordDerivD, hU]
    simp only [map_add, map_sub, map_smul]
    push_cast
    module
  · rw [eulerD_coordDerivD, eulerD_coordDerivD, eulerD_diracDeltaPow]
    simp only [map_sub, map_smul]
    push_cast
    module

/-! ## Parity -/

/-- **`d₁T` has at most one odd member**, continuous or not, for every `T` (`m = 1`): the
difference, some `δc`, is even. -/
theorem subsingleton_dCoordD_isOddD_of_one (T : CliffordDist 1) :
    {R ∈ dCoordD 0 T | IsOddD R}.Subsingleton := by
  rintro R₁ ⟨h₁, ho₁⟩ R₂ ⟨h₂, ho₂⟩
  obtain ⟨c, hc⟩ := exists_sub_eq_of_mem_dCoordD_of_one h₁ h₂
  exact eq_of_sub_eq_rmulD_deltaD_of_isOddD hc ho₁ ho₂

/-- **The odd members of `d₁T_λ`** (`m = 1`): for every `λ`, poles included, `∂₁T_λ` is the only
odd member, continuous or not. -/
theorem dCoordD_distT_isOddD_of_one (s : ℂ) :
    {R ∈ dCoordD 0 (distT 1 s) | IsOddD R} = {coordDerivD 0 (distT 1 s)} := by
  have hmem : coordDerivD 0 (distT 1 s) ∈ {R ∈ dCoordD 0 (distT 1 s) | IsOddD R} :=
    ⟨coordDerivD_mem_dCoordD_of_one, (isEvenD_distT s).coordDerivD 0⟩
  exact Set.eq_singleton_iff_unique_mem.2
    ⟨hmem, fun R hR => subsingleton_dCoordD_isOddD_of_one _ hR hmem⟩

/-- **`d₁U_λ` with even members** (`m = 1`): for every `λ`, `∂₁U_λ` and `∂₁U_λ + δ` are continuous
and even. -/
theorem not_subsingleton_dCoordD_distU_isEvenD_of_one (s : ℂ) :
    ¬ {R ∈ dCoordD 0 (distU 1 s) | IsContinuousD R ∧ IsEvenD R}.Subsingleton := by
  intro h
  have h1 : coordDerivD 0 (distU 1 s) ∈ dCoordD 0 (distU 1 s) := coordDerivD_mem_dCoordD_of_one
  have hc := (isContinuousD_distU one_pos s).coordDerivD 0
  have he := (isOddD_distU (m := 1) s).coordDerivD 0
  have := h ⟨add_mem_dCoordD_of_vecMulD_eq_zero h1 vecMulD_deltaD, hc.add isContinuousD_deltaD,
    he.add isEvenD_deltaD⟩ ⟨h1, hc, he⟩
  exact deltaD_ne_zero (by simpa using this)

/-- **`d₁U_λ` with even homogeneous members** (`m = 1`): at most one continuous even member
homogeneous of degree `λ − 1` iff `λ ≠ 0 = −m + 1`. -/
theorem subsingleton_dCoordD_distU_isEvenD_iff_of_one (s : ℂ) :
    {R ∈ dCoordD 0 (distU 1 s) | IsContinuousD R ∧ IsEvenD R ∧
      IsHomogeneousD (s - 1) R}.Subsingleton ↔ s ≠ 0 := by
  refine ⟨fun h hs => ?_, fun hs => (subsingleton_dCoordD_isHomogeneousD_of_one
    (fun h => hs (by linear_combination h)) _).anti fun _ ⟨a, _, _, c⟩ => ⟨a, c⟩⟩
  subst hs
  rw [zero_sub] at h
  have hh := isHomogeneousD_distU_zero_one_of_one.1.coordDerivD 0
  rw [zero_sub] at hh
  have he := (isOddD_distU (m := 1) 0).coordDerivD 0
  exact not_subsingleton_dCoordD_of_one (isContinuousD_distU one_pos 0) hh IsEvenD he
    (he.add isEvenD_deltaD) h

/-- `d₁²T` has at most one continuous even member homogeneous of degree `μ ≠ −1`, for every `T` (`m
= 1`). -/
theorem subsingleton_dCoordD2_isEvenD_of_one {μ : ℂ} (hμ : μ ≠ -1) (T : CliffordDist 1) :
    {R ∈ dCoordD2 0 0 T | IsContinuousD R ∧ IsEvenD R ∧ IsHomogeneousD μ R}.Subsingleton := by
  rintro R₁ ⟨h₁, hc₁, he₁, hh₁⟩ R₂ ⟨h₂, hc₂, he₂, hh₂⟩
  obtain ⟨c, c', hD⟩ := exists_sub_eq_of_mem_dCoordD2_of_one h₁ h₂ hc₁ hc₂
  exact eq_of_sub_eq_of_isEvenD_of_one hμ hD he₁ he₂ hh₁ hh₂

/-- `d₁²T` has at most one continuous odd member homogeneous of degree `μ ≠ −2`, for every `T` (`m =
1`). -/
theorem subsingleton_dCoordD2_isOddD_of_one {μ : ℂ} (hμ : μ ≠ -2) (T : CliffordDist 1) :
    {R ∈ dCoordD2 0 0 T | IsContinuousD R ∧ IsOddD R ∧ IsHomogeneousD μ R}.Subsingleton := by
  rintro R₁ ⟨h₁, hc₁, ho₁, hh₁⟩ R₂ ⟨h₂, hc₂, ho₂, hh₂⟩
  obtain ⟨c, c', hD⟩ := exists_sub_eq_of_mem_dCoordD2_of_one h₁ h₂ hc₁ hc₂
  exact eq_of_sub_eq_of_isOddD_of_one hμ hD ho₁ ho₂ hh₁ hh₂

/-- **`d₁²T_λ` with even homogeneous members** (`m = 1`): at most one continuous even member
homogeneous of degree `λ − 2` iff `λ ≠ 1 = −m + 2`. -/
theorem subsingleton_dCoordD2_distT_isEvenD_iff_of_one (s : ℂ) :
    {R ∈ dCoordD2 0 0 (distT 1 s) | IsContinuousD R ∧ IsEvenD R ∧
      IsHomogeneousD (s - 2) R}.Subsingleton ↔ s ≠ 1 := by
  refine ⟨fun h hs => ?_, fun hs =>
    subsingleton_dCoordD2_isEvenD_of_one (fun h => hs (by linear_combination h)) _⟩
  subst hs
  obtain ⟨h1, -, h3, -⟩ := isHomogeneousD_deltaD_coordDerivD_deltaD_of_one
  have he := ((isEvenD_distT (m := 1) 1).coordDerivD 0).coordDerivD 0
  exact not_subsingleton_dCoordD2_of_one (isContinuousD_distT one_pos 1)
    (isHomogeneousD_distT_zero_one_of_one.2.coordDerivD_coordDerivD 0) h3 h1 IsEvenD he
    (by rw [rmulD_zero_left, add_zero]; exact he.add (isEvenD_rmulD_deltaD _)) h

/-- **`d₁²U_λ` with odd homogeneous members** (`m = 1`): at most one continuous odd member
homogeneous of degree `λ − 2` iff `λ ≠ 0 = −m + 1`. -/
theorem subsingleton_dCoordD2_distU_isOddD_iff_of_one (s : ℂ) :
    {R ∈ dCoordD2 0 0 (distU 1 s) | IsContinuousD R ∧ IsOddD R ∧
      IsHomogeneousD (s - 2) R}.Subsingleton ↔ s ≠ 0 := by
  refine ⟨fun h hs => ?_, fun hs =>
    subsingleton_dCoordD2_isOddD_of_one (fun h => hs (by linear_combination h)) _⟩
  subst hs
  obtain ⟨-, h2, -, h4⟩ := isHomogeneousD_deltaD_coordDerivD_deltaD_of_one
  have ho := ((isOddD_distU (m := 1) 0).coordDerivD 0).coordDerivD 0
  exact not_subsingleton_dCoordD2_of_one (isContinuousD_distU one_pos 0)
    (isHomogeneousD_distU_zero_one_of_one.1.coordDerivD_coordDerivD 0) h4 h2 IsOddD ho
    (by rw [rmulD_zero_left, add_zero]; exact ho.add (isOddD_rmulD_coordDerivD_deltaD _ 0)) h

end DivisionByX
