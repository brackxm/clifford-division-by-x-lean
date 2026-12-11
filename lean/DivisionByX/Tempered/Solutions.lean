/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

import DivisionByX.Tempered.TemperedNormSqDivision
public import CliffordAnalysis.Distribution.TemperedClifford

/-!
# Tempered solutions of `xS = T` (Proposition 4.2)

For `m ≥ 1` and `T` tempered, `r²U = T` and `xS = T` have tempered solutions
(`exists_isTemperedD_normSqMulD_eq`, `exists_isTemperedD_mem_divX`): divide each coordinate
`ℓ(A)` of the extension `A` of `T` by `r²` in `𝓢′` (`exists_temperedDistribution_nsq_eq`,
`DivisionByX.Tempered.TemperedNormSqDivision`) along a basis of the dual of the algebra
(`exists_cliffordTempered_nsq_eq`), and put `S = −xU`.
-/

@[expose] public section

noncomputable section

open scoped Distributions SchwartzMap ContDiff InnerProductSpace

namespace DivisionByX

open ClassicalAnalysis CliffordAnalysis

variable {m : ℕ}

/-- `∑ⱼ xⱼ(xⱼψ) = r²ψ` on Schwartz functions. -/
private theorem sum_coordMul_coordMul_eq_nsq (ψ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    ∑ j, SchwartzMap.smulLeftCLM ℂ
        (fun x : EuclideanSpace ℝ (Fin m) =>
          ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ))
        (SchwartzMap.smulLeftCLM ℂ
          (fun x : EuclideanSpace ℝ (Fin m) =>
            ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) ψ) = nsq ψ := by
  have hg : ∀ j : Fin m, (fun x : EuclideanSpace ℝ (Fin m) =>
      ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)).HasTemperateGrowth := fun j =>
    Complex.ofRealCLM.hasTemperateGrowth.comp
      (Function.hasTemperateGrowth_inner_left (EuclideanSpace.single j (1 : ℝ)))
  ext x
  have h1 : ∀ j, (SchwartzMap.smulLeftCLM ℂ
        (fun x : EuclideanSpace ℝ (Fin m) =>
          ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ))
        (SchwartzMap.smulLeftCLM ℂ
          (fun x : EuclideanSpace ℝ (Fin m) =>
            ((⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ : ℝ) : ℂ)) ψ)) x =
        ((x j : ℝ) : ℂ) ^ 2 * ψ x := fun j => by
    rw [SchwartzMap.smulLeftCLM_apply_apply (hg j), SchwartzMap.smulLeftCLM_apply_apply (hg j)]
    simp only [smul_eq_mul, EuclideanSpace.inner_single_right, one_mul, conj_trivial]
    ring
  simp only [nsq_apply, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  simp only [sum_apply, h1, Complex.ofReal_sum, Complex.ofReal_pow, Finset.sum_mul]

/-- **Division by `r²` of a tempered Clifford distribution in `𝓢′`**. -/
private theorem exists_cliffordTempered_nsq_eq (hm : 0 < m)
    (A : CliffordTempered m) :
    ∃ B : CliffordTempered m, ∀ ℓ ψ, B ℓ (nsq ψ) = A ℓ ψ := by
  classical
  let b := Module.Free.chooseBasis ℂ (Module.Dual ℂ (ComplexClifford m))
  have hB : ∀ i, ∃ Bi : 𝓢'(EuclideanSpace ℝ (Fin m), ℂ), ∀ ψ, Bi (nsq ψ) = A (b i) ψ :=
    fun i => exists_temperedDistribution_nsq_eq hm (A (b i))
  choose Bi hBi using hB
  refine ⟨b.constr ℂ Bi, fun ℓ ψ => ?_⟩
  let f₁ : Module.Dual ℂ (ComplexClifford m) →ₗ[ℂ] ℂ :=
    { toFun := fun ℓ => b.constr ℂ Bi ℓ (nsq ψ)
      map_add' := fun _ _ => by rw [map_add]; rfl
      map_smul' := fun _ _ => by rw [map_smul]; rfl }
  let f₂ : Module.Dual ℂ (ComplexClifford m) →ₗ[ℂ] ℂ :=
    { toFun := fun ℓ => A ℓ ψ
      map_add' := fun _ _ => by rw [map_add]; rfl
      map_smul' := fun _ _ => by rw [map_smul]; rfl }
  have : f₁ = f₂ := b.ext fun i => by
    simp only [f₁, f₂, LinearMap.coe_mk, AddHom.coe_mk, Module.Basis.constr_basis, hBi]
  exact LinearMap.congr_fun this ℓ

/-- **Tempered solutions of `r²U = T`** (`m ≥ 1`). -/
theorem exists_isTemperedD_normSqMulD_eq (hm : 0 < m)
    {T : CliffordDist m} (hT : IsTemperedD T) :
    ∃ U : CliffordDist m, IsTemperedD U ∧ normSqMulD U = T := by
  obtain ⟨A, rfl⟩ := hT
  obtain ⟨B, hB⟩ := exists_cliffordTempered_nsq_eq hm A
  refine ⟨restrictT B, isTemperedD_restrictT B, ?_⟩
  ext φ
  refine complexClifford_ext_dual fun ℓ => ?_
  rw [normSqMulD_apply]
  simp only [← restrictT_coordMulT, LinearMap.sum_apply, map_sum, dual_restrictT_apply,
    coordMulT_apply, ClassicalAnalysis.innerCoordMul_apply]
  rw [← map_sum, sum_coordMul_coordMul_eq_nsq, hB]

/-- **Tempered solutions of `xS = T`** (`m ≥ 1`): `S = −xU` with `r²U = T` tempered. -/
theorem exists_isTemperedD_mem_divX (hm : 0 < m)
    {T : CliffordDist m} (hT : IsTemperedD T) :
    ∃ S : CliffordDist m, IsTemperedD S ∧ S ∈ divX T := by
  obtain ⟨U, hU, hUT⟩ := exists_isTemperedD_normSqMulD_eq hm hT
  exact ⟨-vecMulD U, hU.vecMulD.neg, by
    rw [mem_divX, map_neg, vecMulD_vecMulD, neg_neg, hUT]⟩

end DivisionByX

end
