/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.DivisionProblems
public import CliffordAnalysis.Distribution.TemperedRadialFamilies
import DivisionByX.Kernel.PredicateClosure
import DivisionByX.Kernel.PointMultiplication
import DivisionByX.Tempered.Solutions
import DivisionByX.Tempered.TemperedContinuous

/-!
# The Fourier reading of the null-solutions, and all tempered solutions

For tempered `S`, `F[xS] = −(1/2πi) ∂F[S]` and `F[r²S] = −(1/4π²) ΔF[S]`, hence
`F[xⁿS] = (−1/2πi)ⁿ ∂ⁿF[S]` and `F[r^{2n}S] = (−1/4π²)ⁿ ΔⁿF[S]` (`fourierD_vecMulD_iterate`,
`fourierD_normSqMulD_iterate`):

* `vecMulD_iterate_eq_zero_iff_diracD_iterate_fourierD`,
  `normSqMulD_iterate_eq_zero_iff_lapD_iterate_fourierD` — a tempered `S` solves `xⁿS = 0`
  (`r^{2n}S = 0`) iff `∂ⁿF[S] = 0` (`ΔⁿF[S] = 0`); `n = 1` is
  `vecMulD_eq_zero_iff_diracD_fourierD_eq_zero`, `normSqMulD_eq_zero_iff_lapD_fourierD_eq_zero`;
* `isTemperedD_pointD`, `fourierD_pointD` — `P(∇)δ` is tempered and
  `F[P(∇)δ] = ∑_β (2πi)^{|β|} y^β c_β`, from
  `F[∇^βδ] = (2πi)^{|β|} y^β` (`fourierD_coordDerivPowD_deltaD`), the case `T = δ` of
  `F[∇^βT] = (2πi)^{|β|} y^βF[T]` (`fourierD_coordDerivPowD`);
* `eq_polynomial_of_diracD_eq_zero`, `eq_polynomial_of_lapD_eq_zero` — with Theorems 3.2 and
  3.3, a monogenic (harmonic) tempered distribution is a monogenic (harmonic) polynomial
  (`eq_polynomial_of_pointD_kernel`, for any operator with a point kernel); for powers see
  `DivisionByX.Powers.FourierPolynomials`.

The second half describes the tempered solutions (Proposition 4.2):

* `exists_isTemperedD_mem_divX_iff`, `exists_isTemperedD_normSqMulD_eq_iff` — for tempered `T`,
  the tempered solutions of `xS = T` (of `r²U = T`) are one of them plus a `P(∇)δ`, `P` left
  monogenic (harmonic);
* `IsContinuousD.isTemperedD_of_mem_divX`, `IsContinuousD.isTemperedD_of_normSqMulD_eq` — every
  continuous solution is tempered (`isTemperedD_of_pointD_kernel`, for any operator with a point
  kernel);
* `continuous_mem_divX_eulerD_eq_tempered` — so for tempered `T` the continuous and the tempered
  solutions of `xS = ET` coincide (Table 2, row 4).
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis

variable {m : ℕ}

/-- `F[∂ₐⁿT] = (2πi)ⁿ yₐⁿ F[T]`, for tempered `T`. -/
private theorem fourierD_coordDerivD_pow (a : Fin m) (n : ℕ) {T : CliffordDist m}
    (hT : IsTemperedD T) :
    IsTemperedD ((coordDerivD a ^ n) T) ∧
      fourierD ((coordDerivD a ^ n) T) =
        (2 * Real.pi * Complex.I) ^ n • (coordMulD a ^ n) (fourierD T) := by
  induction n with
  | zero => simp [hT]
  | succ n ih =>
    simp only [pow_succ', mul_apply_eq_comp]
    refine ⟨ih.1.coordDerivD a, ?_⟩
    rw [fourierD_coordDerivD ih.1, ih.2, map_smul, smul_smul]

/-- `F[∇^β T] = (2πi)^{|β|} y^β F[T]` along a list of coordinate powers. -/
private theorem fourierD_listProd_coordDerivD_pow (β : Fin m → ℕ) (L : List (Fin m))
    {T : CliffordDist m}
    (hT : IsTemperedD T) :
    IsTemperedD ((L.map fun j => coordDerivD j ^ β j).prod T) ∧
      fourierD ((L.map fun j => coordDerivD j ^ β j).prod T) =
        (2 * Real.pi * Complex.I) ^ (L.map β).sum •
          (L.map fun j => coordMulD j ^ β j).prod (fourierD T) := by
  induction L with
  | nil => simp [hT]
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, List.sum_cons]
    obtain ⟨h1, h2⟩ := fourierD_coordDerivD_pow a (β a) ih.1
    refine ⟨h1, ?_⟩
    rw [h2, ih.2, map_smul, smul_smul, pow_add]

/-- **`F[∇^βT] = (2πi)^{|β|} y^β F[T]`**, for tempered `T`. -/
private theorem fourierD_coordDerivPowD (β : Fin m → ℕ) {T : CliffordDist m} (hT : IsTemperedD T) :
    IsTemperedD (coordDerivPowD β T) ∧
      fourierD (coordDerivPowD β T) =
        (2 * Real.pi * Complex.I) ^ (∑ j, β j) • coordMulPowD β (fourierD T) := by
  have h := fourierD_listProd_coordDerivD_pow β (List.finRange m) hT
  rw [Fin.sum_univ_def]
  exact h

/-- **`F[∇^βδ] = (2πi)^{|β|} y^β`**. -/
private theorem fourierD_coordDerivPowD_deltaD (β : Fin m → ℕ) :
    fourierD (coordDerivPowD β (deltaD m)) =
      (2 * Real.pi * Complex.I) ^ (∑ j, β j) • coordMulPowD β (oneD m) := by
  rw [(fourierD_coordDerivPowD β isTemperedD_deltaD).2, fourierD_deltaD]

private theorem fourierD_zero : fourierD (0 : CliffordDist m) = 0 := by
  have h := fourierD_sub (isTemperedD_zero (m := m)) isTemperedD_zero
  rwa [sub_self, sub_self] at h

private theorem isTemperedD_pointD (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m) :
    IsTemperedD (pointD s c) :=
  IsTemperedD.sum _ fun β _ => (fourierD_coordDerivPowD β isTemperedD_deltaD).1.rmulD _

/-- **`F[P(∇)δ] = ∑_β (2πi)^{|β|} y^β c_β`**. -/
private theorem fourierD_pointD (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m) :
    fourierD (pointD s c) =
      ∑ β ∈ s, (2 * Real.pi * Complex.I) ^ (∑ j, β j) • rmulD (c β) (coordMulPowD β (oneD m)) := by
  rw [pointD, fourierD_sum _ fun β _ => (fourierD_coordDerivPowD β isTemperedD_deltaD).1.rmulD _]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [fourierD_rmulD (fourierD_coordDerivPowD β isTemperedD_deltaD).1,
    fourierD_coordDerivPowD_deltaD, map_smul]

/-- **`F[xⁿS] = (−1/2πi)ⁿ ∂ⁿF[S]`**, for tempered `S`. -/
private theorem fourierD_vecMulD_iterate {S : CliffordDist m} (hS : IsTemperedD S) (n : ℕ) :
    fourierD (vecMulD^[n] S) =
      (-(1 / (2 * Real.pi * Complex.I))) ^ n • diracD^[n] (fourierD S) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', fourierD_vecMulD (hS.vecMulD_iterate n), ih,
      map_smul, smul_smul, Function.iterate_succ_apply', pow_succ']

/-- **`F[r^{2n}S] = (−1/4π²)ⁿ ΔⁿF[S]`**, for tempered `S`. -/
private theorem fourierD_normSqMulD_iterate {S : CliffordDist m} (hS : IsTemperedD S) (n : ℕ) :
    fourierD (normSqMulD^[n] S) =
      (-(1 / (4 * (Real.pi : ℂ) ^ 2))) ^ n • lapD^[n] (fourierD S) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', fourierD_normSqMulD (hS.normSqMulD_iterate n), ih,
      map_smul, smul_smul, Function.iterate_succ_apply',
      pow_succ' (-(1 / (4 * (Real.pi : ℂ) ^ 2))) n]

/-- A tempered `A` with `F[A] = cB`, `c ≠ 0`, vanishes iff `B` does. -/
private theorem eq_zero_iff_of_fourierD_eq_smul {A B : CliffordDist m} {c : ℂ} (hA : IsTemperedD A)
    (hc : c ≠ 0)
    (h : fourierD A = c • B) : A = 0 ↔ B = 0 := by
  constructor
  · rintro rfl
    rw [fourierD_zero] at h
    exact (smul_eq_zero.1 h.symm).resolve_left hc
  · intro hB
    rw [← fourierInvD_fourierD hA, h, hB, smul_zero, ← fourierD_zero,
      fourierInvD_fourierD isTemperedD_zero, fourierD_zero]

/-- **The Fourier reading for `xⁿ`**: a tempered `S` solves `xⁿS = 0` iff `∂ⁿF[S] = 0`. -/
theorem vecMulD_iterate_eq_zero_iff_diracD_iterate_fourierD {S : CliffordDist m}
    (hS : IsTemperedD S) (n : ℕ) :
    vecMulD^[n] S = 0 ↔ diracD^[n] (fourierD S) = 0 :=
  eq_zero_iff_of_fourierD_eq_smul (hS.vecMulD_iterate n)
    (pow_ne_zero _ (by simp [Real.pi_ne_zero, Complex.I_ne_zero])) (fourierD_vecMulD_iterate hS n)

/-- **The Fourier reading for `r^{2n}`**: a tempered `S` solves `r^{2n}S = 0` iff
`ΔⁿF[S] = 0`. -/
theorem normSqMulD_iterate_eq_zero_iff_lapD_iterate_fourierD {S : CliffordDist m}
    (hS : IsTemperedD S) (n : ℕ) :
    normSqMulD^[n] S = 0 ↔ lapD^[n] (fourierD S) = 0 :=
  eq_zero_iff_of_fourierD_eq_smul (hS.normSqMulD_iterate n)
    (pow_ne_zero _ (by simp [Real.pi_ne_zero])) (fourierD_normSqMulD_iterate hS n)

/-- **The Fourier reading**: a tempered `S` solves `xS = 0` if and only if `F[S]` is monogenic. -/
theorem vecMulD_eq_zero_iff_diracD_fourierD_eq_zero {S : CliffordDist m} (hS : IsTemperedD S) :
    vecMulD S = 0 ↔ diracD (fourierD S) = 0 := by
  simpa using vecMulD_iterate_eq_zero_iff_diracD_iterate_fourierD hS 1

/-- **A tempered `U` with `DU = 0` is a polynomial**, for an operator `D` that the Fourier transform
turns into `L` and whose null-solutions are the `P(∇)δ` with a coefficient condition `K`. -/
theorem eq_polynomial_of_pointD_kernel {L D : CliffordDist m → CliffordDist m}
    {K : ((Fin m → ℕ) → ComplexClifford m) → Prop}
    (hF : ∀ S, IsTemperedD S → (L S = 0 ↔ D (fourierD S) = 0))
    (hker : ∀ S, IsContinuousD S → L S = 0 → ∃ (s : Finset (Fin m → ℕ))
      (c : (Fin m → ℕ) → ComplexClifford m), (∀ β ∉ s, c β = 0) ∧ K c ∧ S = pointD s c)
    {U : CliffordDist m} (hU : IsTemperedD U) (hd : D U = 0) :
    ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
      (∀ β ∉ s, c β = 0) ∧ K c ∧
        U = ∑ β ∈ s, (2 * Real.pi * Complex.I) ^ (∑ j, β j) •
          rmulD (c β) (coordMulPowD β (oneD m)) := by
  have hS : IsTemperedD (fourierInvD U) := hU.fourierInvD
  have hFS : fourierD (fourierInvD U) = U := fourierD_fourierInvD hU
  obtain ⟨s, c, hc, hK, hSeq⟩ := hker _ hS.isContinuousD ((hF _ hS).2 (by rw [hFS]; exact hd))
  exact ⟨s, c, hc, hK, by rw [← hFS, hSeq, fourierD_pointD]⟩

/-- **A monogenic tempered distribution is a monogenic polynomial**: if `U` is tempered and
`∂U = 0`, then `U = ∑_β (2πi)^{|β|} y^β c_β` with `∑_β ξ^β c_β` left monogenic. -/
theorem eq_polynomial_of_diracD_eq_zero {U : CliffordDist m} (hU : IsTemperedD U)
    (hd : diracD U = 0) :
    ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
      (∀ β ∉ s, c β = 0) ∧ IsMonogenicCoeff c ∧
        U = ∑ β ∈ s, (2 * Real.pi * Complex.I) ^ (∑ j, β j) •
          rmulD (c β) (coordMulPowD β (oneD m)) :=
  eq_polynomial_of_pointD_kernel (fun _ hS => vecMulD_eq_zero_iff_diracD_fourierD_eq_zero hS)
    (fun _ hS => (vecMulD_eq_zero_iff hS).1) hU hd

/-- **The Fourier reading for `r²`**: a tempered `S` solves `r²S = 0` if and only if `F[S]` is
harmonic. -/
theorem normSqMulD_eq_zero_iff_lapD_fourierD_eq_zero {S : CliffordDist m} (hS : IsTemperedD S) :
    normSqMulD S = 0 ↔ lapD (fourierD S) = 0 := by
  simpa using normSqMulD_iterate_eq_zero_iff_lapD_iterate_fourierD hS 1

/-- **A harmonic tempered distribution is a harmonic polynomial**: if `U` is tempered and
`ΔU = 0`, then `U = ∑_β (2πi)^{|β|} y^β c_β` with `∑_β ξ^β c_β` harmonic. -/
theorem eq_polynomial_of_lapD_eq_zero {U : CliffordDist m} (hU : IsTemperedD U)
    (hd : lapD U = 0) :
    ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
      (∀ β ∉ s, c β = 0) ∧ IsHarmonicCoeff c ∧
        U = ∑ β ∈ s, (2 * Real.pi * Complex.I) ^ (∑ j, β j) •
          rmulD (c β) (coordMulPowD β (oneD m)) :=
  eq_polynomial_of_pointD_kernel (fun _ hS => normSqMulD_eq_zero_iff_lapD_fourierD_eq_zero hS)
    (fun _ hS => (normSqMulD_eq_zero_iff hS).1) hU hd

/-! ## All tempered solutions -/

/-- **Continuous solutions are tempered, for an operator with a point kernel**: if `L` is additive
and its continuous null-solutions are `P(∇)δ`'s, a continuous solution of `LS = T` differs from a
tempered one by some `P(∇)δ`. -/
theorem isTemperedD_of_pointD_kernel {L : CliffordDist m → CliffordDist m}
    {K : ((Fin m → ℕ) → ComplexClifford m) → Prop} (hL : ∀ A B, L (A - B) = L A - L B)
    (hker : ∀ {S}, IsContinuousD S →
      (L S = 0 ↔ ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
        (∀ β ∉ s, c β = 0) ∧ K c ∧ S = pointD s c))
    {T : CliffordDist m} (hex : ∃ S₁, IsTemperedD S₁ ∧ L S₁ = T) {S : CliffordDist m}
    (hS : L S = T) (hc : IsContinuousD S) : IsTemperedD S := by
  obtain ⟨S₁, ht₁, rfl⟩ := hex
  obtain ⟨s, c, -, -, rfl⟩ :=
    (eq_and_isContinuousD_iff_of_pointD_kernel hL hker ht₁.isContinuousD S).1 ⟨hS, hc⟩
  exact ht₁.add (isTemperedD_pointD s c)

/-- **All tempered solutions of `xS = T`** (`m ≥ 1`, `T` tempered): there is a tempered solution
`S₁`, and the tempered solutions are exactly the `S₁ + P(∇)δ`, `P` left monogenic. -/
theorem exists_isTemperedD_mem_divX_iff (hm : 0 < m) {T : CliffordDist m} (hT : IsTemperedD T) :
    ∃ S₁ : CliffordDist m, IsTemperedD S₁ ∧ S₁ ∈ divX T ∧ ∀ S : CliffordDist m,
      (S ∈ divX T ∧ IsTemperedD S) ↔
        ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
          (∀ β ∉ s, c β = 0) ∧ IsMonogenicCoeff c ∧ S = S₁ + pointD s c := by
  obtain ⟨S₁, hS₁, h₁⟩ := exists_isTemperedD_mem_divX hm hT
  rw [mem_divX] at h₁
  subst h₁
  have hall := eq_and_isContinuousD_iff_of_pointD_kernel (map_sub vecMulD) vecMulD_eq_zero_iff
    hS₁.isContinuousD
  refine ⟨S₁, hS₁, rfl, fun S => ⟨fun ⟨hS, hSt⟩ => (hall S).1 ⟨hS, hSt.isContinuousD⟩, ?_⟩⟩
  rintro ⟨s, c, hc, hmono, rfl⟩
  exact ⟨((hall _).2 ⟨s, c, hc, hmono, rfl⟩).1, hS₁.add (isTemperedD_pointD s c)⟩

/-- **All tempered solutions of `r²S = T`** (`m ≥ 1`, `T` tempered): the `U₁ + P(∇)δ`, `P`
harmonic. -/
theorem exists_isTemperedD_normSqMulD_eq_iff (hm : 0 < m) {T : CliffordDist m}
    (hT : IsTemperedD T) :
    ∃ U₁ : CliffordDist m, IsTemperedD U₁ ∧ normSqMulD U₁ = T ∧ ∀ U : CliffordDist m,
      (normSqMulD U = T ∧ IsTemperedD U) ↔
        ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
          (∀ β ∉ s, c β = 0) ∧ IsHarmonicCoeff c ∧ U = U₁ + pointD s c := by
  obtain ⟨U₁, hU₁, rfl⟩ := exists_isTemperedD_normSqMulD_eq hm hT
  have hall := eq_and_isContinuousD_iff_of_pointD_kernel (map_sub normSqMulD)
    normSqMulD_eq_zero_iff hU₁.isContinuousD
  refine ⟨U₁, hU₁, rfl, fun U => ⟨fun ⟨hU, hUt⟩ => (hall U).1 ⟨hU, hUt.isContinuousD⟩, ?_⟩⟩
  rintro ⟨s, c, hc, hharm, rfl⟩
  exact ⟨((hall _).2 ⟨s, c, hc, hharm, rfl⟩).1, hU₁.add (isTemperedD_pointD s c)⟩

/-- **Continuous solutions of `xS = T` are tempered when `T` is** (`m ≥ 1`): they differ from a
tempered solution by some `P(∇)δ`. -/
theorem _root_.CliffordAnalysis.IsContinuousD.isTemperedD_of_mem_divX (hm : 0 < m)
    {T S : CliffordDist m} (hT : IsTemperedD T) (hS : S ∈ divX T) (hc : IsContinuousD S) :
    IsTemperedD S :=
  isTemperedD_of_pointD_kernel (map_sub vecMulD) vecMulD_eq_zero_iff
    ((exists_isTemperedD_mem_divX hm hT).imp fun _ h => ⟨h.1, mem_divX.1 h.2⟩) (mem_divX.1 hS) hc

/-- **Continuous solutions of `r²U = T` are tempered when `T` is** (`m ≥ 1`). -/
theorem _root_.CliffordAnalysis.IsContinuousD.isTemperedD_of_normSqMulD_eq (hm : 0 < m)
    {T U : CliffordDist m} (hT : IsTemperedD T) (hU : normSqMulD U = T) (hc : IsContinuousD U) :
    IsTemperedD U :=
  isTemperedD_of_pointD_kernel (map_sub normSqMulD) normSqMulD_eq_zero_iff
    (exists_isTemperedD_normSqMulD_eq hm hT) hU hc

/-- **For tempered `T`, the continuous and the tempered solutions of `xS = ET` coincide**
(`m ≥ 1`): the restriction to tempered members in the corrected [Bra24b, Proposition 3] leaves
out no continuous member. -/
theorem continuous_mem_divX_eulerD_eq_tempered (hm : 0 < m) {T : CliffordDist m}
    (hT : IsTemperedD T) :
    {S ∈ divX (eulerD T) | IsContinuousD S} = {S ∈ divX (eulerD T) | IsTemperedD S} := by
  ext S
  exact ⟨fun ⟨hS, hc⟩ => ⟨hS, IsContinuousD.isTemperedD_of_mem_divX hm hT.eulerD hS hc⟩,
    fun ⟨hS, ht⟩ => ⟨hS, ht.isContinuousD⟩⟩

end DivisionByX
