/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import DivisionByX.Kernel.PointMultiplication
public import DivisionByX.Kernel.DegreeOne
public import DivisionByX.Tempered.Solutions
public import DivisionByX.Tempered.FourierReading
public import DivisionByX.Uniqueness.HomogeneousSolutions
public import DivisionByX.Uniqueness.SymmetryConditions
public import DivisionByX.Powers.NullSolutions
public import DivisionByX.Powers.PowerSolutions
public import DivisionByX.Powers.PowerMomentObstruction
public import DivisionByX.Powers.PowerFluxCriterion
public import DivisionByX.Powers.FourierPolynomials
public import DivisionByX.Powers.PowerSymmetryConditions
public import DivisionByX.Powers.Dimension
public import DivisionByX.Powers.Parametrization
public import DivisionByX.Existence.MomentObstruction
public import DivisionByX.Existence.CauchyCounterexample
public import DivisionByX.Existence.FluxCriterion
public import DivisionByX.Sources.PrintedClaims
public import DivisionByX.Sources.PrintedOperators
public import DivisionByX.Sources.SignumFourierImage
public import DivisionByX.Sources.RadialClasses
public import DivisionByX.Sources.SymmetricNull
public import DivisionByX.Sources.Poles
public import DivisionByX.Sources.Values
public import DivisionByX.Sources.DeltaIdentities
public import DivisionByX.Signum.Transport
public import DivisionByX.Signum.FirstOrder
public import DivisionByX.Signum.SecondOrder
public import DivisionByX.DimensionOne.DeltaNullSolutions
public import DivisionByX.DimensionOne.HomogeneousUniqueness
public import DivisionByX.DimensionOne.HomogeneousExistence
public import DivisionByX.DimensionOne.VoidSymmetry
public import DivisionByX.DimensionOne.Parity
public import DivisionByX.DimensionOne.SignumDerivatives
public import DivisionByX.Powers.FreeIndices
import CliffordAnalysis.Distribution.SignumFourierTransform
import DivisionByX.Kernel.Continuity
import DivisionByX.Powers.Surjectivity
import DivisionByX.Tempered.FamilyContinuity
import DivisionByX.Tempered.TemperedContinuous

/-!
# Division by the vector variable `x`: the statements of the note

Each result of the note, restated with its full type and closed by the library or repository
declaration named in its docstring. `scripts/check_axioms.lean` prints the axioms of every
declaration here.

Distributions are `CliffordDist m`, linear functionals on `𝓓(ℝᵐ)` with values in `ℂ ⊗ ℝ_{0,m}`;
`IsContinuousD` is their continuity, part of the definition of a distribution in the sources.

The proofs are in `DivisionByX/`, in eight folders, each importing only from itself and the
folders before it: `Kernel` (§3: point distributions and the kernels of `x` and `r²`; also
Proposition 5.1, the null-solutions of degree `−m − 1` of §5, and the closure properties of the
library's predicates), `Tempered` (§4; also the Fourier reading of Theorems 3.2–3.3 and the
continuity of `T_λ`, `U_λ`), `Uniqueness` (Corollary 5.2, the uniqueness half of
Theorem 5.4, Theorem 5.9), `Powers` (§6, and Theorem 5.10 as `n = 1`), `Existence`
(Propositions 5.5–5.6, Corollary 5.7, Example 5.8 and Theorem 5.4, read off §6 with `n = 1`),
`Sources` (the printed claims and §7),
`Signum` (§8: signumdistributions and the operators `d_j`) and `DimensionOne` (Appendix A).

Some repository lemmas extend the library's predicates in their namespaces, for dot notation:
`CliffordAnalysis.IsContinuousD.…`, `CliffordAnalysis.IsTemperedD.…`,
`CliffordAnalysis.IsScalarD.…`, `CliffordAnalysis.isContinuousD_distT` and others. They are
proved in `DivisionByX/` (the docstrings below mark them "this repository"); the vendored
library itself is unmodified.
-/

@[expose] public section

open scoped Distributions ContDiff

namespace DivisionByX

open CliffordAnalysis ClassicalAnalysis

variable {m : ℕ}

/-! ## §2 Setting -/

/-- **The coset reading depends on the solution** (§2;
`DivisionByX.add_kerVecMulWitness_mem_divX_and_ne`, this repository): for `m ≥ 2` and any solution
`S` of `xS = T`, `S + N₀` is another solution and the cosets `S + δc` and `S + N₀ + δc'` are
disjoint. -/
theorem coset_depends_on_solution (hm : 2 ≤ m) {T S : CliffordDist m} (hS : S ∈ divX T) :
    S + kerVecMulWitness (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ ∈ divX T ∧
      ∀ c c' : ComplexClifford m,
        S + rmulD c (deltaD m) ≠
          S + kerVecMulWitness (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ + rmulD c' (deltaD m) :=
  add_kerVecMulWitness_mem_divX_and_ne hm hS

/-! ## §3 The null-solutions of `x` and of `r²` -/

/-- **Lemma 3.1, first identity** (`DivisionByX.vecMulD_pointD`, this repository):
`x P(∇)δ = −(∂_ξP)(∇)δ`. -/
theorem point_x {s : Finset (Fin m → ℕ)} {c : (Fin m → ℕ) → ComplexClifford m}
    (hc : ∀ β ∉ s, c β = 0) :
    vecMulD (pointD s c) = -pointD (shiftOne s) (diracXiCoeff c) :=
  vecMulD_pointD hc

/-- **Lemma 3.1, second identity** (`DivisionByX.normSqMulD_pointD`, this repository):
`r² P(∇)δ = (Δ_ξP)(∇)δ`. -/
theorem point_r2 {s : Finset (Fin m → ℕ)} {c : (Fin m → ℕ) → ComplexClifford m}
    (hc : ∀ β ∉ s, c β = 0) :
    normSqMulD (pointD s c) = pointD (shiftTwo s) (lapXiCoeff c) :=
  normSqMulD_pointD hc

/-- **Lemma 3.1, third identity** (`DivisionByX.eulerD_pointD`, this repository):
`E P(∇)δ = −((m + E_ξ)P)(∇)δ`. -/
theorem point_euler (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m) :
    eulerD (pointD s c) = pointD s (fun β => (-(m : ℂ) - ∑ j, (β j : ℂ)) • c β) :=
  eulerD_pointD s c

/-- **Equation (3.1), the moments** (`momentD_rmulD_coordDerivPowD_deltaD`):
`mom_γ(∇^βδ c) = [β = γ](−1)^{|γ|}γ! c`. -/
theorem point_moments (γ β : Fin m → ℕ) (a : ComplexClifford m) :
    momentD γ (rmulD a (coordDerivPowD β (deltaD m))) =
      if β = γ then momentCoeff γ • a else 0 :=
  momentD_rmulD_coordDerivPowD_deltaD γ β a

/-- **Theorem 3.2** (`vecMulD_eq_zero_iff`): a continuous `S` solves `xS = 0` if and only if
`S = ∑_β ∇^βδ c_β` with `∑_β ξ^β c_β` a left monogenic polynomial. -/
theorem kernel_x {S : CliffordDist m} (hS : IsContinuousD S) :
    vecMulD S = 0 ↔ ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
      (∀ β ∉ s, c β = 0) ∧ IsMonogenicCoeff c ∧ S = pointD s c :=
  vecMulD_eq_zero_iff hS

/-- **Theorem 3.3** (`normSqMulD_eq_zero_iff`): a continuous `S` solves `r²S = 0` if and only if
`S = ∑_β ∇^βδ c_β` with `∑_β ξ^β c_β` a harmonic polynomial. -/
theorem kernel_r2 {S : CliffordDist m} (hS : IsContinuousD S) :
    normSqMulD S = 0 ↔ ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
      (∀ β ∉ s, c β = 0) ∧ IsHarmonicCoeff c ∧ S = pointD s c :=
  normSqMulD_eq_zero_iff hS

/-- **The Fourier reading of Theorem 3.2**
(`DivisionByX.vecMulD_eq_zero_iff_diracD_fourierD_eq_zero`, this repository): a tempered `S`
solves `xS = 0` iff `F[S]` is monogenic. -/
theorem kernel_x_fourier {S : CliffordDist m} (hS : IsTemperedD S) :
    vecMulD S = 0 ↔ diracD (fourierD S) = 0 :=
  vecMulD_eq_zero_iff_diracD_fourierD_eq_zero hS

/-- **The Fourier reading of Theorem 3.3**
(`DivisionByX.normSqMulD_eq_zero_iff_lapD_fourierD_eq_zero`, this repository): a tempered `S`
solves `r²S = 0` iff `F[S]` is harmonic. -/
theorem kernel_r2_fourier {S : CliffordDist m} (hS : IsTemperedD S) :
    normSqMulD S = 0 ↔ lapD (fourierD S) = 0 :=
  normSqMulD_eq_zero_iff_lapD_fourierD_eq_zero hS

/-- **A monogenic tempered distribution is a monogenic polynomial**
(`DivisionByX.eq_polynomial_of_diracD_eq_zero`, this repository). -/
theorem monogenic_tempered_polynomial {U : CliffordDist m} (hU : IsTemperedD U)
    (hd : diracD U = 0) :
    ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
      (∀ β ∉ s, c β = 0) ∧ IsMonogenicCoeff c ∧
        U = ∑ β ∈ s, (2 * Real.pi * Complex.I) ^ (∑ j, β j) •
          rmulD (c β) (coordMulPowD β (oneD m)) :=
  eq_polynomial_of_diracD_eq_zero hU hd

/-- **A harmonic tempered distribution is a harmonic polynomial**
(`DivisionByX.eq_polynomial_of_lapD_eq_zero`, this repository). -/
theorem harmonic_tempered_polynomial {U : CliffordDist m} (hU : IsTemperedD U)
    (hd : lapD U = 0) :
    ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
      (∀ β ∉ s, c β = 0) ∧ IsHarmonicCoeff c ∧
        U = ∑ β ∈ s, (2 * Real.pi * Complex.I) ^ (∑ j, β j) •
          rmulD (c β) (coordMulPowD β (oneD m)) :=
  eq_polynomial_of_lapD_eq_zero hU hd

/-- **Example 3.4, `W^jδ`** (`vecMulD_fueterStepD_pow_deltaD`, `eulerD_fueterStepD_pow_deltaD`,
`fueterStepD_pow_deltaD_ne_zero`): for `i₀ ≠ i₁`, `W^jδ` is a nonzero null-solution of `x`,
homogeneous of degree `−m − j`. -/
theorem fueter_null_solutions {i₀ i₁ : Fin m} (h : i₀ ≠ i₁) (j : ℕ) :
    vecMulD ((fueterStepD i₀ i₁ ^ j) (deltaD m)) = 0 ∧
      eulerD ((fueterStepD i₀ i₁ ^ j) (deltaD m)) =
        -((m : ℂ) + j) • (fueterStepD i₀ i₁ ^ j) (deltaD m) ∧
      (fueterStepD i₀ i₁ ^ j) (deltaD m) ≠ 0 :=
  ⟨vecMulD_fueterStepD_pow_deltaD i₀ i₁ j, eulerD_fueterStepD_pow_deltaD i₀ i₁ j,
    fueterStepD_pow_deltaD_ne_zero i₀ i₁ h j⟩

/-- **Remark 3.5** (`divNormSq_nonempty`, `divX_nonempty`): for `m ≥ 1`, every linear `T` has a
linear `r⁻²T` and a linear `x⁻¹T`. -/
theorem linear_solutions_exist (hm : 0 < m) (T : CliffordDist m) :
    (divNormSq T).Nonempty ∧ (divX T).Nonempty :=
  ⟨divNormSq_nonempty hm T, divX_nonempty hm T⟩

/-- **Remark 3.5 (algebraic division), the null-solutions**
(`DivisionByX.forall_vecMulD_eq_zero_isContinuousD_iff`, this repository): for `m ≥ 1`, every
linear `S` with `xS = 0` is continuous if and only if `m = 1`. For `m = 1`, every linear
null-solution is a `δc` (`DivisionByX.exists_eq_rmulD_deltaD_of_vecMulD_eq_zero_of_one`, this
repository); for `m ≥ 2`, `φ ↦ ℓ(⟨Wᵏδ, φ⟩)_k` with a suitable linear `ℓ` on sequences is a
null-solution killed by no power of `x₁`, so no `P(∇)δ`
(`DivisionByX.exists_vecMulD_eq_zero_not_isContinuousD`, this repository). -/
theorem continuity_needed_iff (hm : 1 ≤ m) :
    ((∀ S : CliffordDist m, vecMulD S = 0 → IsContinuousD S) ↔ m = 1) ∧
      ∀ S : CliffordDist 1, vecMulD S = 0 → ∃ c, S = rmulD c (deltaD 1) :=
  ⟨forall_vecMulD_eq_zero_isContinuousD_iff hm,
    fun _ => exists_eq_rmulD_deltaD_of_vecMulD_eq_zero_of_one⟩

/-! ## §4 The division problem `xS = T` -/

/-- **Theorem 4.1** (`exists_divX_isContinuousD_eq`): for `m ≥ 1` and `T` continuous, `xS = T`
has a continuous solution `S₀`, and the continuous solutions are `S₀ + P(∇)δ`, `P` left
monogenic. -/
theorem solutions_x (hm : 0 < m) {T : CliffordDist m} (hT : IsContinuousD T) :
    ∃ S₀ ∈ divX T, IsContinuousD S₀ ∧ {S ∈ divX T | IsContinuousD S} = {S | ∃
      (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m), (∀ β ∉ s, c β = 0) ∧
        IsMonogenicCoeff c ∧ S = S₀ + pointD s c} :=
  exists_divX_isContinuousD_eq hm hT

/-- **Proposition 4.2** (`DivisionByX.exists_isTemperedD_mem_divX`, this repository): for
`m ≥ 1` and `T` tempered, `xS = T` has a tempered solution. -/
theorem tempered_solutions_x (hm : 0 < m) {T : CliffordDist m} (hT : IsTemperedD T) :
    ∃ S : CliffordDist m, IsTemperedD S ∧ S ∈ divX T :=
  exists_isTemperedD_mem_divX hm hT

/-- **Proposition 4.2, `r²`** (`DivisionByX.exists_isTemperedD_normSqMulD_eq`, this repository). -/
theorem tempered_solutions_r2 (hm : 0 < m) {T : CliffordDist m} (hT : IsTemperedD T) :
    ∃ U : CliffordDist m, IsTemperedD U ∧ normSqMulD U = T :=
  exists_isTemperedD_normSqMulD_eq hm hT

/-- **Proposition 4.2, all tempered solutions** (`DivisionByX.exists_isTemperedD_mem_divX_iff`,
this repository): the tempered solutions of `xS = T` are the `S₁ + P(∇)δ`, `P` left monogenic. -/
theorem tempered_solutions_x_all (hm : 0 < m) {T : CliffordDist m} (hT : IsTemperedD T) :
    ∃ S₁ : CliffordDist m, IsTemperedD S₁ ∧ S₁ ∈ divX T ∧ ∀ S : CliffordDist m,
      (S ∈ divX T ∧ IsTemperedD S) ↔
        ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
          (∀ β ∉ s, c β = 0) ∧ IsMonogenicCoeff c ∧ S = S₁ + pointD s c :=
  exists_isTemperedD_mem_divX_iff hm hT

/-- **Proposition 4.2, all tempered solutions, `r²`**
(`DivisionByX.exists_isTemperedD_normSqMulD_eq_iff`, this repository). -/
theorem tempered_solutions_r2_all (hm : 0 < m) {T : CliffordDist m} (hT : IsTemperedD T) :
    ∃ U₁ : CliffordDist m, IsTemperedD U₁ ∧ normSqMulD U₁ = T ∧ ∀ U : CliffordDist m,
      (normSqMulD U = T ∧ IsTemperedD U) ↔
        ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
          (∀ β ∉ s, c β = 0) ∧ IsHarmonicCoeff c ∧ U = U₁ + pointD s c :=
  exists_isTemperedD_normSqMulD_eq_iff hm hT

/-- **Proposition 4.2, continuous solutions are tempered**
(`CliffordAnalysis.IsContinuousD.isTemperedD_of_mem_divX`, this repository): for tempered `T`, every
continuous solution of `xS = T` is tempered. -/
theorem tempered_of_continuous_x (hm : 0 < m) {T S : CliffordDist m} (hT : IsTemperedD T)
    (hS : S ∈ divX T) (hc : IsContinuousD S) : IsTemperedD S :=
  IsContinuousD.isTemperedD_of_mem_divX hm hT hS hc

/-- **Proposition 4.2, continuous solutions are tempered, `r²`**
(`CliffordAnalysis.IsContinuousD.isTemperedD_of_normSqMulD_eq`, this repository). -/
theorem tempered_of_continuous_r2 (hm : 0 < m) {T U : CliffordDist m} (hT : IsTemperedD T)
    (hU : normSqMulD U = T) (hc : IsContinuousD U) : IsTemperedD U :=
  IsContinuousD.isTemperedD_of_normSqMulD_eq hm hT hU hc

/-- **Tempered distributions are continuous** (`CliffordAnalysis.IsTemperedD.isContinuousD`,
this repository). -/
theorem tempered_continuous {T : CliffordDist m} (hT : IsTemperedD T) : IsContinuousD T :=
  hT.isContinuousD

/-! ## §5 Homogeneous solutions -/

/-- **Proposition 5.1 (homogeneous null-solutions)**
(`DivisionByX.vecMulD_eq_zero_and_eulerD_iff`, this repository): a
continuous `S` solves `xS = 0` and is homogeneous of degree `μ` if and only if `S = P(∇)δ` with
`P` left monogenic and all its terms `ξ^βc_β`, `c_β ≠ 0`, of degree `|β| = −m − μ`. -/
theorem kernel_x_homogeneous {S : CliffordDist m} (hS : IsContinuousD S) (μ : ℂ) :
    (vecMulD S = 0 ∧ eulerD S = μ • S) ↔
      ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
        (∀ β ∉ s, c β = 0) ∧ IsMonogenicCoeff c ∧
          (∀ β, c β ≠ 0 → μ = -(m : ℂ) - ∑ j, (β j : ℂ)) ∧ S = pointD s c :=
  vecMulD_eq_zero_and_eulerD_iff hS μ

/-- **Proposition 5.1 (homogeneous null-solutions of `r²`)**
(`DivisionByX.normSqMulD_eq_zero_and_eulerD_iff`, this repository). -/
theorem kernel_r2_homogeneous {S : CliffordDist m} (hS : IsContinuousD S) (μ : ℂ) :
    (normSqMulD S = 0 ∧ eulerD S = μ • S) ↔
      ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
        (∀ β ∉ s, c β = 0) ∧ IsHarmonicCoeff c ∧
          (∀ β, c β ≠ 0 → μ = -(m : ℂ) - ∑ j, (β j : ℂ)) ∧ S = pointD s c :=
  normSqMulD_eq_zero_and_eulerD_iff hS μ

/-- **Corollary 5.2, all homogeneous solutions of `xS = T`** (`DivisionByX.divX_homogeneous_eq`,
this repository): given one, `S₁`, of degree `μ`, they are `S₁ + P(∇)δ`, `P` left monogenic of
degree `−m − μ`. -/
theorem solutions_x_homogeneous {T S₁ : CliffordDist m} (h₁ : S₁ ∈ divX T)
    (hc₁ : IsContinuousD S₁) {μ : ℂ} (hh₁ : eulerD S₁ = μ • S₁) :
    {S ∈ divX T | IsContinuousD S ∧ eulerD S = μ • S} =
      {S | ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
        (∀ β ∉ s, c β = 0) ∧ IsMonogenicCoeff c ∧
          (∀ β, c β ≠ 0 → μ = -(m : ℂ) - ∑ j, (β j : ℂ)) ∧ S = S₁ + pointD s c} :=
  divX_homogeneous_eq h₁ hc₁ hh₁

/-- **Corollary 5.2, all homogeneous solutions of `r²S = T`**
(`DivisionByX.divNormSq_homogeneous_eq`, this repository): given one, `S₁`, of degree `μ`, they are
`S₁ + P(∇)δ`, `P` harmonic of degree `−m − μ`. -/
theorem solutions_r2_homogeneous {T S₁ : CliffordDist m} (h₁ : S₁ ∈ divNormSq T)
    (hc₁ : IsContinuousD S₁) {μ : ℂ} (hh₁ : eulerD S₁ = μ • S₁) :
    {S ∈ divNormSq T | IsContinuousD S ∧ eulerD S = μ • S} =
      {S | ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
        (∀ β ∉ s, c β = 0) ∧ IsHarmonicCoeff c ∧
          (∀ β, c β ≠ 0 → μ = -(m : ℂ) - ∑ j, (β j : ℂ)) ∧ S = S₁ + pointD s c} :=
  divNormSq_homogeneous_eq h₁ hc₁ hh₁

/-- **The null-solutions of degree `−m − 1`** (§5.1;
`DivisionByX.vecMulD_eq_zero_and_eulerD_degree_one_iff`, this repository): exactly the
`∑ₖ ∂ₖδ cₖ` with `∑ₖ eₖcₖ = 0`. -/
theorem kernel_x_first_order {S : CliffordDist m} (hS : IsContinuousD S) :
    (vecMulD S = 0 ∧ eulerD S = (-(m : ℂ) - 1) • S) ↔
      ∃ c : Fin m → ComplexClifford m, ∑ k, cliffordE k * c k = 0 ∧
        S = ∑ k, rmulD (c k) (coordDerivD k (deltaD m)) :=
  vecMulD_eq_zero_and_eulerD_degree_one_iff hS

/-- **Two dimensions used in §5** (`DivisionByX.finrank_homKerX_one`,
`DivisionByX.finrank_homKerR2_zero`, this repository): the continuous null-solutions of `x`
homogeneous of degree `−m − 1` form a space of dimension `(m − 1)2^m`, those of `r²` homogeneous
of degree `−m` (the `δc`) one of dimension `2^m`. -/
theorem low_degree_dimensions (hm : 0 < m) :
    Module.finrank ℂ (homKerX m 1) = 2 ^ m * (m - 1) ∧
      Module.finrank ℂ (homKerR2 m 0) = 2 ^ m :=
  ⟨finrank_homKerX_one hm, finrank_homKerR2_zero hm⟩

/-- **Theorem 5.3** (`subsingleton_divX_isHomogeneousD_iff`): for `m ≥ 2`, `xS = T` has at most
one continuous solution homogeneous of degree `k − 1` for every `T` homogeneous of degree `k`
if and only if `k ∉ {1 − m, −m, −m − 1, …}`. -/
theorem uniqueness_x (hm : 2 ≤ m) (k : ℂ) :
    (∀ T : CliffordDist m, IsHomogeneousD k T →
      {S ∈ divX T | IsContinuousD S ∧ IsHomogeneousD (k - 1) S}.Subsingleton) ↔
      ∀ j : ℕ, k ≠ 1 - m - j :=
  subsingleton_divX_isHomogeneousD_iff hm k

/-- **Theorem 5.4** (`DivisionByX.subsingleton_divNormSq_isHomogeneousD_iff`, this repository):
for `m ≥ 2`, `r²S = T` has at most one continuous solution homogeneous of degree `k − 2` for
every `T` homogeneous of degree `k` if and only if `k ∉ {2 − m, 1 − m, −m, …}`. -/
theorem uniqueness_r2 (hm : 2 ≤ m) (k : ℂ) :
    (∀ T : CliffordDist m, IsHomogeneousD k T →
      {S ∈ divNormSq T | IsContinuousD S ∧ IsHomogeneousD (k - 2) S}.Subsingleton) ↔
      ∀ j : ℕ, k ≠ 2 - m - j :=
  subsingleton_divNormSq_isHomogeneousD_iff hm k

/-- **Proposition 5.5, existence and uniqueness, `x`**
(`DivisionByX.existsUnique_homogeneous_mem_divX`, this repository): for `m ≥ 1`, `T` continuous and
homogeneous of degree `k ∉ {1 − m, −m, …}`, `xS = T` has exactly one continuous solution homogeneous
of degree `k − 1`. -/
theorem existence_x (hm : 0 < m) {k : ℂ} (hk : ∀ j : ℕ, k ≠ 1 - m - j)
    {T : CliffordDist m} (hTc : IsContinuousD T) (hT : IsHomogeneousD k T) :
    ∃! S, S ∈ divX T ∧ IsContinuousD S ∧ IsHomogeneousD (k - 1) S :=
  existsUnique_homogeneous_mem_divX hm hk hTc hT

/-- **Proposition 5.5, existence and uniqueness, `r²`**
(`DivisionByX.existsUnique_homogeneous_mem_divNormSq`, this repository). -/
theorem existence_r2 (hm : 0 < m) {k : ℂ} (hk : ∀ j : ℕ, k ≠ 2 - m - j)
    {T : CliffordDist m} (hTc : IsContinuousD T) (hT : IsHomogeneousD k T) :
    ∃! S, S ∈ divNormSq T ∧ IsContinuousD S ∧ IsHomogeneousD (k - 2) S :=
  existsUnique_homogeneous_mem_divNormSq hm hk hTc hT

/-- **Proposition 5.6, the obstruction at the exceptional degrees**
(`DivisionByX.exists_homogeneous_mem_divX_iff`, this repository). -/
theorem obstruction_x (hm : 0 < m) {k : ℂ} {T S₀ : CliffordDist m}
    (h₀ : vecMulD S₀ = T) (hc₀ : IsContinuousD S₀) (hT : IsHomogeneousD k T) :
    (∃ S ∈ divX T, IsContinuousD S ∧ IsHomogeneousD (k - 1) S) ↔
      ∀ β : Fin m → ℕ, -(m : ℂ) - ∑ j, (β j : ℂ) = k - 1 →
        momentD β (eulerD S₀ - (k - 1) • S₀) = 0 :=
  exists_homogeneous_mem_divX_iff hm h₀ hc₀ hT

/-- **Proposition 5.6, the obstruction for `r²`**
(`DivisionByX.exists_homogeneous_mem_divNormSq_iff`, this repository). -/
theorem obstruction_r2 (hm : 0 < m) {k : ℂ} {T S₀ : CliffordDist m}
    (h₀ : normSqMulD S₀ = T) (hc₀ : IsContinuousD S₀) (hT : IsHomogeneousD k T) :
    (∃ S ∈ divNormSq T, IsContinuousD S ∧ IsHomogeneousD (k - 2) S) ↔
      ∀ β : Fin m → ℕ, -(m : ℂ) - ∑ j, (β j : ℂ) = k - 2 →
        momentD β (eulerD S₀ - (k - 2) • S₀) = 0 :=
  exists_homogeneous_mem_divNormSq_iff hm h₀ hc₀ hT

/-- **Corollary 5.7, the intrinsic obstruction at `k = 1 − m`**
(`DivisionByX.exists_homogeneous_mem_divX_iff_flux`,
this repository): a homogeneous solution of degree `−m` exists iff `⟨xT, Eχ/r²⟩ = 0`. -/
theorem flux_x (hm : 0 < m) {T : CliffordDist m}
    (hTc : IsContinuousD T) (hT : IsHomogeneousD (1 - m) T) :
    (∃ S ∈ divX T, IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ)) S) ↔
      vecMulD T (fluxTest m) = 0 :=
  exists_homogeneous_mem_divX_iff_flux hm hTc hT

/-- **Corollary 5.7, the intrinsic obstruction at every exceptional degree**
(`DivisionByX.exists_homogeneous_mem_divX_iff_flux_pow`, this repository): at `k = 1 − m − j₀`, a
homogeneous solution exists iff `⟨x^β xT, Eχ/r²⟩ = 0` for all `|β| = j₀`. -/
theorem flux_x_degrees (hm : 0 < m) (j₀ : ℕ) {T : CliffordDist m}
    (hTc : IsContinuousD T) (hT : IsHomogeneousD (1 - m - j₀) T) :
    (∃ S ∈ divX T, IsContinuousD S ∧ IsHomogeneousD (1 - m - j₀ - 1) S) ↔
      ∀ β : Fin m → ℕ, ∑ j, β j = j₀ → coordMulPowD β (vecMulD T) (fluxTest m) = 0 :=
  exists_homogeneous_mem_divX_iff_flux_pow hm j₀ hTc hT

/-- **Corollary 5.7, the intrinsic obstruction for `r²`**
(`DivisionByX.exists_homogeneous_mem_divNormSq_iff_flux_pow`, this repository): at
`k = 2 − m − j₀`, a homogeneous solution exists iff `⟨x^β T, Eχ/r²⟩ = 0` for all `|β| = j₀`. -/
theorem flux_r2_degrees (hm : 0 < m) (j₀ : ℕ) {T : CliffordDist m}
    (hTc : IsContinuousD T) (hT : IsHomogeneousD (2 - m - j₀) T) :
    (∃ S ∈ divNormSq T, IsContinuousD S ∧ IsHomogeneousD (2 - m - j₀ - 2) S) ↔
      ∀ β : Fin m → ℕ, ∑ j, β j = j₀ → coordMulPowD β T (fluxTest m) = 0 :=
  exists_homogeneous_mem_divNormSq_iff_flux_pow hm j₀ hTc hT

/-- **Corollary 5.7, the flux reading at `j₀ = 0`** (`DivisionByX.coordMul_fluxTest_eq`, this
repository): `⟨xT, ψ⟩ = Σⱼ eⱼ⟨T, xⱼψ⟩` for `ψ = Eχ/r²`, and off the origin `xⱼψ = ωⱼ∂_rχ`. -/
theorem flux_radial_form :
    (∀ (T : CliffordDist m), vecMulD T (fluxTest m) =
      ∑ j, cliffordE j * T (testCoordMul m j (fluxTest m))) ∧
    ∀ (j : Fin m) {y : EuclideanPoint m}, y ≠ 0 →
      testCoordMul m j (fluxTest m) y = (y j / √(rSq y)) *
        ∑ i, (y i / √(rSq y)) * fderiv ℝ (⇑(originBumpTest m)) y (Pi.single i 1) :=
  ⟨fun T => by simp [vecMulD_apply], fun j _ hy => coordMul_fluxTest_eq j hy⟩

/-- **Corollary 5.7, the comparison with [Hor83, Theorem 3.2.3]**
(`DivisionByX.integral_neg_testEulerAt_originBump`, this repository): `−Eχ` is a test function
`ψ` with `∫₀^∞ ψ(ty) dt/t = 1` for every `y ≠ 0`. -/
theorem flux_hormander_normalization {y : EuclideanPoint m} (hy : y ≠ 0) :
    ∫ t in Set.Ioi (0 : ℝ), -(testEulerAt 0 (originBumpTest m) (t • y)) / t = 1 :=
  integral_neg_testEulerAt_originBump hy

/-- **Example 5.8, the Cauchy kernel has no homogeneous `x⁻¹`**
(`DivisionByX.not_exists_homogeneous_mem_divX_distU`,
this repository). -/
theorem obstruction_example_x (hm : 0 < m) :
    IsContinuousD (distU m (1 - m)) ∧ IsHomogeneousD (1 - m) (distU m (1 - m)) ∧
      ¬ ∃ S ∈ divX (distU m (1 - m)), IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ)) S :=
  not_exists_homogeneous_mem_divX_distU hm

/-- **Example 5.8, `r^{2−m}` has no homogeneous `r⁻²`**
(`DivisionByX.not_exists_homogeneous_mem_divNormSq_distT`,
this repository). -/
theorem obstruction_example_r2 (hm : 0 < m) :
    IsContinuousD (distT m (2 - m)) ∧ IsHomogeneousD (2 - m) (distT m (2 - m)) ∧
      ¬ ∃ S ∈ divNormSq (distT m (2 - m)), IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ)) S :=
  not_exists_homogeneous_mem_divNormSq_distT hm

/-- **`T_λ` and `U_λ` are continuous for every `λ`** (`CliffordAnalysis.isContinuousD_distT`,
`CliffordAnalysis.isContinuousD_distU`, this repository). -/
theorem radial_families_continuous (hm : 0 < m) (s : ℂ) :
    IsContinuousD (distT m s) ∧ IsContinuousD (distU m s) :=
  ⟨isContinuousD_distT hm s, isContinuousD_distU hm s⟩

/-- **Theorem 5.9 (i)** (`subsingleton_divX_isSignumRadialD`, [Bra24a, §6 (i)] on the full class):
for `m ≥ 2`, `[x⁻¹T]` has at most one continuous signum-radial member. -/
theorem symmetric_unique_x (hm : 2 ≤ m) (T : CliffordDist m) :
    {S ∈ divX T | IsContinuousD S ∧ IsSignumRadialD S}.Subsingleton :=
  subsingleton_divX_isSignumRadialD hm T

/-- **Theorem 5.9 (iv), exactly** (`DivisionByX.subsingleton_divNormSq_isRadialD_iff`, this
repository, [Bra24a, §6 (iv)] on the full class; the library's `subsingleton_divNormSq_isRadialD` is
one direction): for `m ≥ 2`, `[r⁻²T]` has at most one continuous radial member homogeneous of degree
`k − 2`, for every `T`, iff `k ≠ −m + 2`. -/
theorem symmetric_unique_r2_radial (hm : 2 ≤ m) (k : ℂ) :
    (∀ T : CliffordDist m, {S ∈ divNormSq T | IsContinuousD S ∧ IsRadialD S ∧
      IsHomogeneousD (k - 2) S}.Subsingleton) ↔ k ≠ -(m : ℂ) + 2 :=
  subsingleton_divNormSq_isRadialD_iff hm k

/-- **Theorem 5.9 (v), exactly** (`DivisionByX.subsingleton_divNormSq_isSignumRadialD_iff`, this
repository, [Bra24a, §6 (v)] on the full class; the library's
`subsingleton_divNormSq_isSignumRadialD` is one direction): for `m ≥ 2`, `[r⁻²T]` has at most one
continuous signum-radial member homogeneous of degree `k − 2`, for every `T`, iff `k ≠ −m + 1`. -/
theorem symmetric_unique_r2_signum_radial (hm : 2 ≤ m) (k : ℂ) :
    (∀ T : CliffordDist m, {S ∈ divNormSq T | IsContinuousD S ∧ IsSignumRadialD S ∧
      IsHomogeneousD (k - 2) S}.Subsingleton) ↔ k ≠ -(m : ℂ) + 1 :=
  subsingleton_divNormSq_isSignumRadialD_iff hm k

/-- **Theorem 5.9 at `T = 0`, `x`** (`DivisionByX.eq_zero_of_vecMulD_eq_zero_of_isSignumRadialD`,
this repository): for `m ≥ 2`, `x` has no continuous signum-radial null-solution but `0`. -/
theorem symmetric_null_x (hm : 2 ≤ m) {S : CliffordDist m} (hS : IsContinuousD S)
    (hx : vecMulD S = 0) (hsr : IsSignumRadialD S) : S = 0 :=
  eq_zero_of_vecMulD_eq_zero_of_isSignumRadialD hm hS hx hsr

/-- **Theorem 5.9 at `T = 0`, `r²`, radial**
(`DivisionByX.eq_zero_of_normSqMulD_eq_zero_of_isRadialD`, this repository), for `m ≥ 2`. -/
theorem symmetric_null_r2_radial (hm : 2 ≤ m) {S : CliffordDist m} {μ : ℂ} (hμ : μ ≠ -(m : ℂ))
    (hS : IsContinuousD S) (hr : normSqMulD S = 0) (hrad : IsRadialD S)
    (hh : IsHomogeneousD μ S) : S = 0 :=
  eq_zero_of_normSqMulD_eq_zero_of_isRadialD hm hμ hS hr hrad hh

/-- **Theorem 5.9 at `T = 0`, `r²`, signum-radial**
(`DivisionByX.eq_zero_of_normSqMulD_eq_zero_of_isSignumRadialD`, this repository), for
`m ≥ 2`. -/
theorem symmetric_null_r2_signum_radial (hm : 2 ≤ m) {S : CliffordDist m} {μ : ℂ}
    (hμ : μ ≠ -(m : ℂ) - 1) (hS : IsContinuousD S) (hr : normSqMulD S = 0)
    (hsr : IsSignumRadialD S) (hh : IsHomogeneousD μ S) : S = 0 :=
  eq_zero_of_normSqMulD_eq_zero_of_isSignumRadialD hm hμ hS hr hsr hh

/-- **Theorem 5.10 (1), `x`** (`DivisionByX.existsUnique_vecMulD_eq_zero_homogeneous`, this
repository): the continuous null-solutions of `x` homogeneous of degree `−m − j` are parametrized by
their coefficients on `{β : β_i = 0, |β| = j}`, which can be prescribed freely. -/
theorem parametrization_x (i : Fin m) (j : ℕ) (f : (Fin m → ℕ) → ComplexClifford m) :
    ∃! S : CliffordDist m, IsContinuousD S ∧ vecMulD S = 0 ∧
      eulerD S = (-(m : ℂ) - j) • S ∧
      ∀ β : Fin m → ℕ, β i = 0 → ∑ k, β k = j → momentD β S = momentCoeff β • f β :=
  existsUnique_vecMulD_eq_zero_homogeneous i j f

/-- **Theorem 5.10 (2), `r²`** (`DivisionByX.existsUnique_normSqMulD_eq_zero_homogeneous`, this
repository): for `r²`, the free coefficients are those on `{β : β_i ≤ 1, |β| = j}`. -/
theorem parametrization_r2 (i : Fin m) (j : ℕ) (f : (Fin m → ℕ) → ComplexClifford m) :
    ∃! S : CliffordDist m, IsContinuousD S ∧ normSqMulD S = 0 ∧
      eulerD S = (-(m : ℂ) - j) • S ∧
      ∀ β : Fin m → ℕ, β i ≤ 1 → ∑ k, β k = j → momentD β S = momentCoeff β • f β :=
  existsUnique_normSqMulD_eq_zero_homogeneous i j f

/-- **Theorem 5.10 (3), the counts** (`DivisionByX.card_freeIndices`,
`DivisionByX.card_freeIndicesHarm`, this repository): `C(m + j − 2, j)` free indices for `x`;
for `r²`, in degree `k + 1`, those of `x` in degrees `k + 1` and `k`. -/
theorem parametrization_counts (i : Fin m) (j k : ℕ) :
    (freeIndices i j).card = (m - 1 + j - 1).choose j ∧
      (freeIndicesHarm i (k + 1)).card =
        (freeIndices i (k + 1)).card + (freeIndices i k).card :=
  ⟨card_freeIndices i j, card_freeIndicesHarm i k⟩

/-- **Theorem 5.10 (4), the dimensions** (`DivisionByX.finrank_complexClifford`,
`DivisionByX.finrank_homKerX`, `DivisionByX.finrank_homKerR2`, this repository). -/
theorem parametrization_dimensions (hm : 0 < m) (j k : ℕ) :
    Module.finrank ℂ (ComplexClifford m) = 2 ^ m ∧
      Module.finrank ℂ (homKerX m j) = 2 ^ m * (m - 1 + j - 1).choose j ∧
      Module.finrank ℂ (homKerR2 m (k + 1)) =
        2 ^ m * ((m - 1 + (k + 1) - 1).choose (k + 1) + (m - 1 + k - 1).choose k) :=
  ⟨finrank_complexClifford, finrank_homKerX hm j, finrank_homKerR2 hm k⟩

/-! ## §6 Division by powers of `x` and of `r²` -/

/-- **Theorem 6.1 (1), `x`** (`DivisionByX.vecMulD_iterate_eq_zero_iff`, this repository): for
`m ≥ 1`, a continuous `S` solves `xⁿS = 0` iff `S = P(∇)δ` with `∂_ξⁿP = 0`. -/
theorem power_kernel_x (hm : 0 < m) (n : ℕ) {S : CliffordDist m} (hS : IsContinuousD S) :
    vecMulD^[n] S = 0 ↔ ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
      (∀ β ∉ s, c β = 0) ∧ diracXiCoeff^[n] c = 0 ∧ S = pointD s c :=
  vecMulD_iterate_eq_zero_iff hm n hS

/-- **Theorem 6.1 (1), `r²`** (`DivisionByX.normSqMulD_iterate_eq_zero_iff`, this repository): a
continuous `S` solves `r^{2n}S = 0` iff `S = P(∇)δ` with `Δ_ξⁿP = 0`. -/
theorem power_kernel_r2 (hm : 0 < m) (n : ℕ) {S : CliffordDist m} (hS : IsContinuousD S) :
    normSqMulD^[n] S = 0 ↔ ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
      (∀ β ∉ s, c β = 0) ∧ lapXiCoeff^[n] c = 0 ∧ S = pointD s c :=
  normSqMulD_iterate_eq_zero_iff hm n hS

/-- **Theorem 6.1 (2), `x`** (`DivisionByX.exists_isContinuousD_vecMulD_iterate_eq_iff`,
this repository). -/
theorem power_solutions_x (hm : 0 < m) (n : ℕ) {T : CliffordDist m} (hT : IsContinuousD T) :
    ∃ S₁, IsContinuousD S₁ ∧ vecMulD^[n] S₁ = T ∧ ∀ S : CliffordDist m,
      (vecMulD^[n] S = T ∧ IsContinuousD S) ↔
        ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
          (∀ β ∉ s, c β = 0) ∧ diracXiCoeff^[n] c = 0 ∧ S = S₁ + pointD s c :=
  exists_isContinuousD_vecMulD_iterate_eq_iff hm n hT

/-- **Theorem 6.1 (2), `r²`**
(`DivisionByX.exists_isContinuousD_normSqMulD_iterate_eq_iff`, this repository). -/
theorem power_solutions_r2 (hm : 0 < m) (n : ℕ) {T : CliffordDist m} (hT : IsContinuousD T) :
    ∃ S₁, IsContinuousD S₁ ∧ normSqMulD^[n] S₁ = T ∧ ∀ S : CliffordDist m,
      (normSqMulD^[n] S = T ∧ IsContinuousD S) ↔
        ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
          (∀ β ∉ s, c β = 0) ∧ lapXiCoeff^[n] c = 0 ∧ S = S₁ + pointD s c :=
  exists_isContinuousD_normSqMulD_iterate_eq_iff hm n hT

/-- **Theorem 6.1 (3), `x`** (`DivisionByX.exists_isTemperedD_vecMulD_iterate_eq_and_isTemperedD`,
this repository). -/
theorem power_tempered_x (hm : 0 < m) (n : ℕ) {T : CliffordDist m} (hT : IsTemperedD T) :
    (∃ S, IsTemperedD S ∧ vecMulD^[n] S = T) ∧
      ∀ S, vecMulD^[n] S = T → IsContinuousD S → IsTemperedD S :=
  exists_isTemperedD_vecMulD_iterate_eq_and_isTemperedD hm n hT

/-- **Theorem 6.1 (3), `r²`**
(`DivisionByX.exists_isTemperedD_normSqMulD_iterate_eq_and_isTemperedD`, this repository). -/
theorem power_tempered_r2 (hm : 0 < m) (n : ℕ) {T : CliffordDist m} (hT : IsTemperedD T) :
    (∃ S, IsTemperedD S ∧ normSqMulD^[n] S = T) ∧
      ∀ S, normSqMulD^[n] S = T → IsContinuousD S → IsTemperedD S :=
  exists_isTemperedD_normSqMulD_iterate_eq_and_isTemperedD hm n hT

/-- **Theorem 6.1 (4), `x`** (`DivisionByX.vecMulD_iterate_eq_zero_iff_diracD_iterate_fourierD`,
`DivisionByX.eq_polynomial_of_diracD_iterate_eq_zero`, this repository): a tempered `S` solves
`xⁿS = 0` iff `∂ⁿF[S] = 0`, and a tempered `U` with `∂ⁿU = 0` is a polynomial. -/
theorem power_fourier_x (hm : 0 < m) (n : ℕ) :
    (∀ {S : CliffordDist m}, IsTemperedD S →
      (vecMulD^[n] S = 0 ↔ diracD^[n] (fourierD S) = 0)) ∧
    ∀ {U : CliffordDist m}, IsTemperedD U → diracD^[n] U = 0 →
      ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
        (∀ β ∉ s, c β = 0) ∧ diracXiCoeff^[n] c = 0 ∧
          U = ∑ β ∈ s, (2 * Real.pi * Complex.I) ^ (∑ j, β j) •
            rmulD (c β) (coordMulPowD β (oneD m)) :=
  ⟨fun hS => vecMulD_iterate_eq_zero_iff_diracD_iterate_fourierD hS n,
    fun hU hd => eq_polynomial_of_diracD_iterate_eq_zero hm n hU hd⟩

/-- **Theorem 6.1 (4), `r²`** (`DivisionByX.normSqMulD_iterate_eq_zero_iff_lapD_iterate_fourierD`,
`DivisionByX.eq_polynomial_of_lapD_iterate_eq_zero`, this repository). -/
theorem power_fourier_r2 (hm : 0 < m) (n : ℕ) :
    (∀ {S : CliffordDist m}, IsTemperedD S →
      (normSqMulD^[n] S = 0 ↔ lapD^[n] (fourierD S) = 0)) ∧
    ∀ {U : CliffordDist m}, IsTemperedD U → lapD^[n] U = 0 →
      ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
        (∀ β ∉ s, c β = 0) ∧ lapXiCoeff^[n] c = 0 ∧
          U = ∑ β ∈ s, (2 * Real.pi * Complex.I) ^ (∑ j, β j) •
            rmulD (c β) (coordMulPowD β (oneD m)) :=
  ⟨fun hS => normSqMulD_iterate_eq_zero_iff_lapD_iterate_fourierD hS n,
    fun hU hd => eq_polynomial_of_lapD_iterate_eq_zero hm n hU hd⟩

/-- **Theorem 6.2 (1), `x`** (`DivisionByX.subsingleton_vecMulD_iterate_isHomogeneousD_iff`, this
repository): for `m ≥ 2`, `n ≥ 1`, the homogeneous `x⁻ⁿT` is unique exactly off
`{n − m − j}`. -/
theorem power_uniqueness_x (hm : 2 ≤ m) (n : ℕ) (hn : 0 < n) (k : ℂ) :
    (∀ T : CliffordDist m,
      {S | vecMulD^[n] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (k - n) S}.Subsingleton) ↔
      ∀ j : ℕ, k ≠ n - m - j :=
  subsingleton_vecMulD_iterate_isHomogeneousD_iff hm n hn k

/-- **Theorem 6.2 (1), `r²`** (`DivisionByX.subsingleton_normSqMulD_iterate_isHomogeneousD_iff`,
this repository), for `m ≥ 2`. -/
theorem power_uniqueness_r2 (hm : 2 ≤ m) (n : ℕ) (hn : 0 < n) (k : ℂ) :
    (∀ T : CliffordDist m,
      {S | normSqMulD^[n] S = T ∧ IsContinuousD S ∧
        IsHomogeneousD (k - 2 * n) S}.Subsingleton) ↔
      ∀ j : ℕ, k ≠ 2 * n - m - j :=
  subsingleton_normSqMulD_iterate_isHomogeneousD_iff hm n hn k

/-- **Theorem 6.2 (2), `x`** (`DivisionByX.existsUnique_homogeneous_vecMulD_iterate`,
this repository). -/
theorem power_existence_x (hm : 0 < m) (n : ℕ) {k : ℂ} (hk : ∀ j : ℕ, k ≠ n - m - j)
    {T : CliffordDist m} (hTc : IsContinuousD T) (hT : IsHomogeneousD k T) :
    ∃! S, vecMulD^[n] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (k - n) S :=
  existsUnique_homogeneous_vecMulD_iterate hm n hk hTc hT

/-- **Theorem 6.2 (2), `r²`** (`DivisionByX.existsUnique_homogeneous_normSqMulD_iterate`,
this repository). -/
theorem power_existence_r2 (hm : 0 < m) (n : ℕ) {k : ℂ} (hk : ∀ j : ℕ, k ≠ 2 * n - m - j)
    {T : CliffordDist m} (hTc : IsContinuousD T) (hT : IsHomogeneousD k T) :
    ∃! S, normSqMulD^[n] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (k - 2 * n) S :=
  existsUnique_homogeneous_normSqMulD_iterate hm n hk hTc hT

/-- **The remark after Theorem 6.2** (`CliffordAnalysis.IsHomogeneousD.vecMulD_iterate`,
`CliffordAnalysis.IsHomogeneousD.normSqMulD_iterate`, this repository): `xⁿ` raises the degree of
homogeneity by `n`, `r^{2n}` by `2n`. -/
theorem power_degree {ν : ℂ} {S : CliffordDist m} (hS : IsHomogeneousD ν S) (n : ℕ) :
    IsHomogeneousD (ν + n) (vecMulD^[n] S) ∧ IsHomogeneousD (ν + 2 * n) (normSqMulD^[n] S) :=
  ⟨hS.vecMulD_iterate n, hS.normSqMulD_iterate n⟩

/-- **Theorem 6.2 (3), `x`, exactly** (`DivisionByX.subsingleton_vecMulD_iterate_isRadialD_iff`,
`DivisionByX.subsingleton_vecMulD_iterate_isSignumRadialD_iff`, this repository): for `m ≥ 2`,
`xⁿS = T` has, for every `T`, at most one continuous radial solution homogeneous of degree `ν` iff
`ν ∉ {−m − 2l : 2l < n}`, and at most one signum-radial one iff
`ν ∉ {−m − 1 − 2l : 2l + 2 ≤ n}`. -/
theorem power_symmetric_x (hm : 2 ≤ m) (n : ℕ) (ν : ℂ) :
    ((∀ T : CliffordDist m, {S | vecMulD^[n] S = T ∧ IsContinuousD S ∧ IsRadialD S ∧
      IsHomogeneousD ν S}.Subsingleton) ↔ ∀ l : ℕ, 2 * l < n → ν ≠ -(m : ℂ) - 2 * l) ∧
    ((∀ T : CliffordDist m, {S | vecMulD^[n] S = T ∧ IsContinuousD S ∧ IsSignumRadialD S ∧
      IsHomogeneousD ν S}.Subsingleton) ↔ ∀ l : ℕ, 2 * l + 2 ≤ n → ν ≠ -(m : ℂ) - 1 - 2 * l) :=
  ⟨subsingleton_vecMulD_iterate_isRadialD_iff hm n ν,
    subsingleton_vecMulD_iterate_isSignumRadialD_iff hm n ν⟩

/-- **Theorem 6.2 (3), `r²`, exactly**
(`DivisionByX.subsingleton_normSqMulD_iterate_isRadialD_iff`,
`DivisionByX.subsingleton_normSqMulD_iterate_isSignumRadialD_iff`, this repository): for
`m ≥ 2`, iff `ν ∉ {−m − 2l : l < n}` (radial), respectively `ν ∉ {−m − 1 − 2l : l < n}`
(signum-radial). -/
theorem power_symmetric_r2 (hm : 2 ≤ m) (n : ℕ) (ν : ℂ) :
    ((∀ T : CliffordDist m, {S | normSqMulD^[n] S = T ∧ IsContinuousD S ∧ IsRadialD S ∧
      IsHomogeneousD ν S}.Subsingleton) ↔ ∀ l : ℕ, l < n → ν ≠ -(m : ℂ) - 2 * l) ∧
    ((∀ T : CliffordDist m, {S | normSqMulD^[n] S = T ∧ IsContinuousD S ∧ IsSignumRadialD S ∧
      IsHomogeneousD ν S}.Subsingleton) ↔ ∀ l : ℕ, l < n → ν ≠ -(m : ℂ) - 1 - 2 * l) :=
  ⟨subsingleton_normSqMulD_iterate_isRadialD_iff hm n ν,
    subsingleton_normSqMulD_iterate_isSignumRadialD_iff hm n ν⟩

/-- **Proposition 6.3, `x`** (`DivisionByX.exists_homogeneous_vecMulD_iterate_iff`, this
repository): with `S₀` a continuous solution of `xⁿS = T`, `T` homogeneous of degree `k`, a
continuous solution homogeneous of degree `k − n` exists iff the moments of `(E − (k − n))S₀`
vanish in the degrees `−m − |β| = k − n`. -/
theorem power_obstruction_x (hm : 0 < m) (n : ℕ) {k : ℂ} {T S₀ : CliffordDist m}
    (h₀ : vecMulD^[n] S₀ = T) (hc₀ : IsContinuousD S₀) (hT : IsHomogeneousD k T) :
    (∃ S, vecMulD^[n] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (k - n) S) ↔
      ∀ β : Fin m → ℕ, -(m : ℂ) - ∑ j, (β j : ℂ) = k - n →
        momentD β (eulerD S₀ - (k - n) • S₀) = 0 :=
  exists_homogeneous_vecMulD_iterate_iff hm n h₀ hc₀ hT

/-- **Proposition 6.3, `r²`** (`DivisionByX.exists_homogeneous_normSqMulD_iterate_iff`, this
repository). -/
theorem power_obstruction_r2 (hm : 0 < m) (n : ℕ) {k : ℂ} {T S₀ : CliffordDist m}
    (h₀ : normSqMulD^[n] S₀ = T) (hc₀ : IsContinuousD S₀) (hT : IsHomogeneousD k T) :
    (∃ S, normSqMulD^[n] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (k - 2 * n) S) ↔
      ∀ β : Fin m → ℕ, -(m : ℂ) - ∑ j, (β j : ℂ) = k - 2 * n →
        momentD β (eulerD S₀ - (k - 2 * n) • S₀) = 0 :=
  exists_homogeneous_normSqMulD_iterate_iff hm n h₀ hc₀ hT

/-- **Proposition 6.3, the counterexamples**
(`DivisionByX.not_exists_homogeneous_vecMulD_iterate_distU`,
`DivisionByX.not_exists_homogeneous_normSqMulD_iterate_distT`, this repository): for `n ≥ 1`, the
Cauchy kernel `U_{1−m}` has no continuous homogeneous `x⁻ⁿ` of degree `1 − m − n`, and
`r^{2−m}` no continuous homogeneous `r^{−2n}` of degree `2 − m − 2n`. -/
theorem power_obstruction_examples (hm : 0 < m) (n : ℕ) (hn : 0 < n) :
    (¬ ∃ S, vecMulD^[n] S = distU m (1 - m) ∧ IsContinuousD S ∧
      IsHomogeneousD (1 - m - n) S) ∧
    ¬ ∃ S, normSqMulD^[n] S = distT m (2 - m) ∧ IsContinuousD S ∧
      IsHomogeneousD (2 - m - 2 * n) S :=
  ⟨not_exists_homogeneous_vecMulD_iterate_distU hm n hn,
    not_exists_homogeneous_normSqMulD_iterate_distT hm n hn⟩

/-- **Corollary 6.4, `x`** (`DivisionByX.exists_homogeneous_vecMulD_iterate_iff_flux`, this
repository): for `T` continuous and homogeneous of degree `k = n − m − j₀`, `xⁿS = T` has a
continuous solution homogeneous of degree `k − n` iff `⟨x^β xⁿT, Eχ/r^{2n}⟩ = 0` for every
`|β| = j₀`; for `n = 1` this is Corollary 5.7. -/
theorem power_flux_x (hm : 0 < m) (n j₀ : ℕ) {T : CliffordDist m}
    (hTc : IsContinuousD T) (hT : IsHomogeneousD (n - m - j₀) T) :
    (∃ S, vecMulD^[n] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (n - m - j₀ - n) S) ↔
      ∀ β : Fin m → ℕ, ∑ j, β j = j₀ →
        coordMulPowD β (vecMulD^[n] T) (fluxTestPow m n) = 0 :=
  exists_homogeneous_vecMulD_iterate_iff_flux hm n j₀ hTc hT

/-- **Corollary 6.4, `r²`** (`DivisionByX.exists_homogeneous_normSqMulD_iterate_iff_flux`, this
repository): for `T` continuous and homogeneous of degree `k = 2n − m − j₀`, `r^{2n}S = T` has a
continuous solution homogeneous of degree `k − 2n` iff `⟨x^β T, Eχ/r^{2n}⟩ = 0` for every
`|β| = j₀`. -/
theorem power_flux_r2 (hm : 0 < m) (n j₀ : ℕ) {T : CliffordDist m}
    (hTc : IsContinuousD T) (hT : IsHomogeneousD (2 * n - m - j₀) T) :
    (∃ S, normSqMulD^[n] S = T ∧ IsContinuousD S ∧
        IsHomogeneousD (2 * n - m - j₀ - 2 * n) S) ↔
      ∀ β : Fin m → ℕ, ∑ j, β j = j₀ → coordMulPowD β T (fluxTestPow m n) = 0 :=
  exists_homogeneous_normSqMulD_iterate_iff_flux hm n j₀ hTc hT

/-- **Corollaries 5.7 and 6.4, any cutoff, `x`**
(`DivisionByX.exists_homogeneous_vecMulD_iterate_iff_flux_of_cutoff`,
`DivisionByX.coordMulPowD_vecMulD_iterate_apply_eq_of_cutoff`, this repository): for every test
function `χ` equal to `1` near the origin and `ψ = Eχ/r^{2n}`, the test of `power_flux_x` holds
with `ψ` in place of `Eχ₀/r^{2n}`, and the pairings are the same; `n = 1` is Corollary 5.7. -/
theorem power_flux_any_cutoff_x (hm : 0 < m) (n j₀ : ℕ) {T : CliffordDist m}
    (hTc : IsContinuousD T) (hT : IsHomogeneousD (n - m - j₀) T)
    {χ ψ : 𝓓(euclideanOpens m, ℝ)} {ε : ℝ} (hε : 0 < ε)
    (hχ : ∀ y : EuclideanPoint m, ‖y‖ < ε → χ y = 1)
    (hψ : ∀ y, rSq y ^ n * ψ y = testEulerAt 0 χ y) :
    ((∃ S, vecMulD^[n] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (n - m - j₀ - n) S) ↔
      ∀ β : Fin m → ℕ, ∑ j, β j = j₀ → coordMulPowD β (vecMulD^[n] T) ψ = 0) ∧
    ∀ β : Fin m → ℕ, ∑ j, β j = j₀ →
      coordMulPowD β (vecMulD^[n] T) ψ = coordMulPowD β (vecMulD^[n] T) (fluxTestPow m n) :=
  ⟨exists_homogeneous_vecMulD_iterate_iff_flux_of_cutoff hm n j₀ hTc hT hε hχ hψ,
    fun _ hβ => coordMulPowD_vecMulD_iterate_apply_eq_of_cutoff hm hT hβ hε hχ hψ⟩

/-- **Corollaries 5.7 and 6.4, any cutoff, `r²`**
(`DivisionByX.exists_homogeneous_normSqMulD_iterate_iff_flux_of_cutoff`,
`DivisionByX.coordMulPowD_apply_eq_of_cutoff`, this repository): for every test function `χ`
equal to `1` near the origin and `ψ = Eχ/r^{2n}`, the test of `power_flux_r2` holds with `ψ` in
place of `Eχ₀/r^{2n}`, and the pairings are the same; `n = 1` is Corollary 5.7. -/
theorem power_flux_any_cutoff_r2 (hm : 0 < m) (n j₀ : ℕ) {T : CliffordDist m}
    (hTc : IsContinuousD T) (hT : IsHomogeneousD (2 * n - m - j₀) T)
    {χ ψ : 𝓓(euclideanOpens m, ℝ)} {ε : ℝ} (hε : 0 < ε)
    (hχ : ∀ y : EuclideanPoint m, ‖y‖ < ε → χ y = 1)
    (hψ : ∀ y, rSq y ^ n * ψ y = testEulerAt 0 χ y) :
    ((∃ S, normSqMulD^[n] S = T ∧ IsContinuousD S ∧
        IsHomogeneousD (2 * n - m - j₀ - 2 * n) S) ↔
      ∀ β : Fin m → ℕ, ∑ j, β j = j₀ → coordMulPowD β T ψ = 0) ∧
    ∀ β : Fin m → ℕ, ∑ j, β j = j₀ →
      coordMulPowD β T ψ = coordMulPowD β T (fluxTestPow m n) :=
  ⟨exists_homogeneous_normSqMulD_iterate_iff_flux_of_cutoff hm n j₀ hTc hT hε hχ hψ,
    fun _ hβ => coordMulPowD_apply_eq_of_cutoff hm hT hβ hε hχ hψ⟩

/-- **Corollary 6.4, the test functions** (`DivisionByX.iterate_testNormSqMul_fluxTestPow`, this
repository): `ψₙ = Eχ/r^{2n}` is a test function with `r^{2n}ψₙ = Eχ`, and `ψ₁` is the `Eχ/r²`
of Corollary 5.7, which is therefore the case `n = 1`. -/
theorem power_flux_test_functions (n : ℕ) :
    (⇑(testNormSqMul m))^[n] (fluxTestPow m n) = testEulerAt 0 (originBumpTest m) ∧
      fluxTestPow m 1 = fluxTest m :=
  ⟨iterate_testNormSqMul_fluxTestPow n, rfl⟩

/-- **Theorem 6.5, the polynomials** (`DivisionByX.surjective_diracXiCoeff`,
`DivisionByX.surjective_lapXiCoeff`, `DivisionByX.diracXiCoeff_homCoeff`,
`DivisionByX.lapXiCoeff_homCoeff`, `DivisionByX.finrank_homCoeff`, this repository): for
`m ≥ 1`, `∂_ξ` maps the `ℂ ⊗ ℝ_{0,m}`-valued polynomials homogeneous of degree `j + 1` onto those
of degree `j`, and `Δ_ξ` those of degree `j + 2` onto those of degree `j`; the polynomials
homogeneous of degree `j` form a space of dimension `2^m C(m + j − 1, j)`. -/
theorem power_dimension_onto (hm : 0 < m) (j : ℕ) :
    (∀ c ∈ homCoeff m (j + 1), diracXiCoeff c ∈ homCoeff m j) ∧
      (∀ d ∈ homCoeff m j, ∃ c ∈ homCoeff m (j + 1), diracXiCoeff c = d) ∧
      (∀ c ∈ homCoeff m (j + 2), lapXiCoeff c ∈ homCoeff m j) ∧
      (∀ d ∈ homCoeff m j, ∃ c ∈ homCoeff m (j + 2), lapXiCoeff c = d) ∧
      Module.finrank ℂ (homCoeff m j) = 2 ^ m * (m + j - 1).choose j :=
  ⟨fun _ hc γ hγ => diracXiCoeff_homCoeff hc γ (by omega),
    fun _ hd => surjective_diracXiCoeff hm j hd,
    fun _ hc γ hγ => lapXiCoeff_homCoeff hc γ (by omega),
    fun _ hd => surjective_lapXiCoeff hm j hd, finrank_homCoeff j⟩

/-- **Theorem 6.5, the kernels on the polynomials** (`DivisionByX.finrank_kerDiracPow`,
`DivisionByX.finrank_kerLapPow`, this repository): for `m ≥ 1`, the kernel of `∂_ξⁿ` on the
polynomials homogeneous of degree `j + n` has dimension
`2^m (C(m + j + n − 1, j + n) − C(m + j − 1, j))`, that of `Δ_ξⁿ` on those of degree `j + 2n`
dimension `2^m (C(m + j + 2n − 1, j + 2n) − C(m + j − 1, j))`. -/
theorem power_dimension_polynomials (hm : 0 < m) (n j : ℕ) :
    Module.finrank ℂ (homCoeff m (j + n) ⊓ LinearMap.ker (diracXiLin ^ n) : Submodule ℂ _) =
        2 ^ m * ((m + (j + n) - 1).choose (j + n) - (m + j - 1).choose j) ∧
      Module.finrank ℂ
          (homCoeff m (j + 2 * n) ⊓ LinearMap.ker (lapXiLin ^ n) : Submodule ℂ _) =
        2 ^ m * ((m + (j + 2 * n) - 1).choose (j + 2 * n) - (m + j - 1).choose j) :=
  ⟨finrank_kerDiracPow hm n j, finrank_kerLapPow hm n j⟩

/-- **Theorem 6.5, the null-solutions as kernels** (`DivisionByX.range_momentCoeffMap_homKerXPow`,
`DivisionByX.range_momentCoeffMap_homKerR2Pow`, `DivisionByX.injective_momentCoeffMap_homKerXPow`,
`DivisionByX.injective_momentCoeffMap_homKerR2Pow`, this repository): for `m ≥ 1`, the coefficients
`S ↦ (c_β)_β` map the continuous null-solutions of `xⁿ` (of `r^{2n}`) homogeneous of degree
`−m − j` injectively onto the kernel of `∂_ξⁿ` (of `Δ_ξⁿ`) on the polynomials homogeneous of
degree `j`. -/
theorem power_dimension_kernels (hm : 0 < m) (n j : ℕ) :
    Function.Injective (momentCoeffMap (homKerXPow m n j)) ∧
      LinearMap.range (momentCoeffMap (homKerXPow m n j)) =
        homCoeff m j ⊓ LinearMap.ker (diracXiLin ^ n) ∧
      Function.Injective (momentCoeffMap (homKerR2Pow m n j)) ∧
      LinearMap.range (momentCoeffMap (homKerR2Pow m n j)) =
        homCoeff m j ⊓ LinearMap.ker (lapXiLin ^ n) :=
  ⟨injective_momentCoeffMap_homKerXPow hm n j, range_momentCoeffMap_homKerXPow hm n j,
    injective_momentCoeffMap_homKerR2Pow hm n j, range_momentCoeffMap_homKerR2Pow hm n j⟩

/-- **Theorem 6.5, `x`** (`DivisionByX.finrank_homKerXPow`, `DivisionByX.finrank_homKerXPow_of_lt`,
this repository): for `m ≥ 1`, the continuous null-solutions of `xⁿ` homogeneous of degree
`−m − j` form a complex space of dimension `2^m (C(m + j − 1, j) − C(m + j − n − 1, j − n))` for
`j ≥ n`, and `2^m C(m + j − 1, j)` for `j < n`. -/
theorem power_dimension_x (hm : 0 < m) (n j : ℕ) :
    (n ≤ j → Module.finrank ℂ (homKerXPow m n j) =
        2 ^ m * ((m + j - 1).choose j - (m + j - n - 1).choose (j - n))) ∧
      (j < n → Module.finrank ℂ (homKerXPow m n j) = 2 ^ m * (m + j - 1).choose j) :=
  ⟨fun h => finrank_homKerXPow hm h, fun h => finrank_homKerXPow_of_lt hm h⟩

/-- **Theorem 6.5, `r²`** (`DivisionByX.finrank_homKerR2Pow`,
`DivisionByX.finrank_homKerR2Pow_of_lt`, this repository): for `m ≥ 1`, the continuous
null-solutions of `r^{2n}` homogeneous of degree `−m − j` form a complex space of dimension
`2^m (C(m + j − 1, j) − C(m + j − 2n − 1, j − 2n))` for `j ≥ 2n`, and `2^m C(m + j − 1, j)` for
`j < 2n`. -/
theorem power_dimension_r2 (hm : 0 < m) (n j : ℕ) :
    (2 * n ≤ j → Module.finrank ℂ (homKerR2Pow m n j) =
        2 ^ m * ((m + j - 1).choose j - (m + j - 2 * n - 1).choose (j - 2 * n))) ∧
      (j < 2 * n → Module.finrank ℂ (homKerR2Pow m n j) = 2 ^ m * (m + j - 1).choose j) :=
  ⟨fun h => finrank_homKerR2Pow hm h, fun h => finrank_homKerR2Pow_of_lt hm h⟩

/-- **Theorem 6.5 for `n = 1`** (`DivisionByX.homKerXPow_one`, `DivisionByX.homKerR2Pow_one`,
`DivisionByX.finrank_homKerXPow_one`, `DivisionByX.finrank_homKerR2Pow_one`, this repository):
the spaces for `n = 1` are those of Theorem 5.10, and their dimensions are those of
Theorem 5.10 (4); with Theorem 6.5 (3) at `n = 1` (`power_dimension_x`, `power_dimension_r2`)
this gives the Pascal identities of the paper. -/
theorem power_dimension_n1 (hm : 0 < m) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    homKerXPow m 1 j = homKerX m j ∧ homKerR2Pow m 1 j = homKerR2 m j ∧
      Module.finrank ℂ (homKerXPow m 1 j) = 2 ^ m * (m - 1 + j - 1).choose j ∧
      Module.finrank ℂ (homKerR2Pow m 1 (k + 2)) =
        2 ^ m * ((m - 1 + (k + 1 + 1) - 1).choose (k + 1 + 1) +
          (m - 1 + (k + 1) - 1).choose (k + 1)) :=
  ⟨homKerXPow_one j, homKerR2Pow_one j,
    (finrank_homKerXPow_one hm hj).1.trans (finrank_homKerXPow_one hm hj).2,
    (finrank_homKerR2Pow_one hm k).1.trans (finrank_homKerR2Pow_one hm k).2⟩

/-- **Theorem 6.5, the affine space at an exceptional degree, `x`**
(`DivisionByX.homogeneous_vecMulD_iterate_eq_image`, this repository): for `m ≥ 1`, given a
continuous solution `S₀` of `xⁿS = T` homogeneous of degree `−m − j`, the continuous solutions
homogeneous of that degree are `S₀ + K`, `K` the continuous null-solutions of `xⁿ` homogeneous of
degree `−m − j`, of the dimension of Theorem 6.5 (3). -/
theorem power_solutions_affine_x (hm : 0 < m) {n j : ℕ} {T S₀ : CliffordDist m}
    (h₀ : vecMulD^[n] S₀ = T) (hc₀ : IsContinuousD S₀)
    (hh₀ : IsHomogeneousD (-(m : ℂ) - j) S₀) :
    {S | vecMulD^[n] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - j) S} =
        (S₀ + ·) '' (homKerXPow m n j : Set (CliffordDist m)) ∧
      (n ≤ j → Module.finrank ℂ (homKerXPow m n j) =
        2 ^ m * ((m + j - 1).choose j - (m + j - n - 1).choose (j - n))) ∧
      (j < n → Module.finrank ℂ (homKerXPow m n j) = 2 ^ m * (m + j - 1).choose j) :=
  homogeneous_vecMulD_iterate_eq_image hm h₀ hc₀ hh₀

/-- **Theorem 6.5, the affine space at an exceptional degree, `r²`**
(`DivisionByX.homogeneous_normSqMulD_iterate_eq_image`, this repository): for `m ≥ 1`, given a
continuous solution `S₀` of `r^{2n}S = T` homogeneous of degree `−m − j`, the continuous
solutions homogeneous of that degree are `S₀ + K`, `K` the continuous null-solutions of `r^{2n}`
homogeneous of degree `−m − j`, of the dimension of Theorem 6.5 (3). -/
theorem power_solutions_affine_r2 (hm : 0 < m) {n j : ℕ} {T S₀ : CliffordDist m}
    (h₀ : normSqMulD^[n] S₀ = T) (hc₀ : IsContinuousD S₀)
    (hh₀ : IsHomogeneousD (-(m : ℂ) - j) S₀) :
    {S | normSqMulD^[n] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - j) S} =
        (S₀ + ·) '' (homKerR2Pow m n j : Set (CliffordDist m)) ∧
      (2 * n ≤ j → Module.finrank ℂ (homKerR2Pow m n j) =
        2 ^ m * ((m + j - 1).choose j - (m + j - 2 * n - 1).choose (j - 2 * n))) ∧
      (j < 2 * n → Module.finrank ℂ (homKerR2Pow m n j) = 2 ^ m * (m + j - 1).choose j) :=
  homogeneous_normSqMulD_iterate_eq_image hm h₀ hc₀ hh₀

/-- **Theorem 6.6, `x`** (`DivisionByX.existsUnique_vecMulD_iterate_eq_zero_homogeneous`, this
repository): the continuous null-solutions of `xⁿ` homogeneous of degree `−m − j` are
parametrized by their coefficients on `F^n_j = {β : β_i < n, |β| = j}`, which can be prescribed
freely. -/
theorem power_parametrization_x (i : Fin m) (n j : ℕ) (f : (Fin m → ℕ) → ComplexClifford m) :
    ∃! S : CliffordDist m, IsContinuousD S ∧ vecMulD^[n] S = 0 ∧
      eulerD S = (-(m : ℂ) - j) • S ∧
      ∀ β : Fin m → ℕ, β i < n → ∑ k, β k = j → momentD β S = momentCoeff β • f β :=
  existsUnique_vecMulD_iterate_eq_zero_homogeneous i n j f

/-- **Theorem 6.6, `r²`** (`DivisionByX.existsUnique_normSqMulD_iterate_eq_zero_homogeneous`,
this repository): for `r^{2n}`, the free coefficients are those on
`H^n_j = {β : β_i < 2n, |β| = j}`. -/
theorem power_parametrization_r2 (i : Fin m) (n j : ℕ) (f : (Fin m → ℕ) → ComplexClifford m) :
    ∃! S : CliffordDist m, IsContinuousD S ∧ normSqMulD^[n] S = 0 ∧
      eulerD S = (-(m : ℂ) - j) • S ∧
      ∀ β : Fin m → ℕ, β i < 2 * n → ∑ k, β k = j → momentD β S = momentCoeff β • f β :=
  existsUnique_normSqMulD_iterate_eq_zero_homogeneous i n j f

/-! ## §7 Consequences for the sources -/

/-- **The printed coset as a definition** (§7.1; `subsingleton_deltaCoset_isHomogeneousD`;
`DivisionByX.add_kerVecMulWitness_mem_divX_and_ne`, `DivisionByX.divX_deltaD_members`, this
repository): within one coset `S + δc` the printed uniqueness holds, for `k ≠ −m + 1` at most one
member is homogeneous of degree `k − 1`; but for `m ≥ 2` the value it singles out depends on `S`:
`(1/m)∂δ` and `(1/m)∂δ + N₀` both solve `xS = δ`, both homogeneous of degree `−m − 1`, and their
cosets are disjoint. -/
theorem coset_printed_uniqueness (hm : 2 ≤ m) :
    (∀ {k : ℂ}, k ≠ -(m : ℂ) + 1 → ∀ S : CliffordDist m,
      {R ∈ deltaCoset S | IsHomogeneousD (k - 1) R}.Subsingleton) ∧
    (1 / (m : ℂ)) • diracDeltaPow m 1 ∈
        {S ∈ divX (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      (1 / (m : ℂ)) • diracDeltaPow m 1 + kerVecMulWitness (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ ∈
        {S ∈ divX (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      Disjoint (deltaCoset ((1 / (m : ℂ)) • diracDeltaPow m 1))
        (deltaCoset ((1 / (m : ℂ)) • diracDeltaPow m 1 +
          kerVecMulWitness (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩)) := by
  obtain ⟨-, -, hA, hB, -⟩ := divX_deltaD_members (m := m) (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (by simp [Fin.ext_iff])
  refine ⟨fun hk S => subsingleton_deltaCoset_isHomogeneousD hk S, hA, hB,
    Set.disjoint_left.2 ?_⟩
  rintro _ ⟨c, rfl⟩ ⟨c', h⟩
  exact (add_kerVecMulWitness_mem_divX_and_ne hm hA.1).2 c c' h


/-- **[Bra18, Lemma 2], [Bra24a, Lemma 1], [Bra24c, Lemma 1], [Bra25, Lemma 1]**
(`DivisionByX.exists_isContinuousD_vecMulD_eq_zero_ne_deltaD`, this repository): for `m ≥ 2`,
the continuous distribution `e₁∂₂δ + e₂∂₁δ` solves `xS = 0` and is not of the form `δc`. -/
theorem printed_lemma_fails (hm : 2 ≤ m) :
    ∃ S : CliffordDist m, IsContinuousD S ∧ vecMulD S = 0 ∧
      ∀ c : ComplexClifford m, S ≠ rmulD c (deltaD m) :=
  exists_isContinuousD_vecMulD_eq_zero_ne_deltaD hm

/-- **[Bra18, Example 2], [Bra24a, §6 (ii)], [Bra24c, §15 (ii)], [Bra25, §6 (ii)]**
(`DivisionByX.divX_deltaD_members`, this repository): for `m ≥ 2`, `δ` is homogeneous of degree
`k = −m ≠ −m + 1`, yet `(1/m)∂δ` and `(1/m)∂δ + N₀`, `N₀ = e₁∂₂δ + e₂∂₁δ`, are distinct
continuous solutions of `xS = δ`, both homogeneous of degree `k − 1`. -/
theorem printed_uniqueness_x_fails (hm : 2 ≤ m) :
    IsHomogeneousD (-(m : ℂ)) (deltaD m) ∧ -(m : ℂ) ≠ -(m : ℂ) + 1 ∧
      (1 / (m : ℂ)) • diracDeltaPow m 1 ∈
        {S ∈ divX (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      (1 / (m : ℂ)) • diracDeltaPow m 1 + kerVecMulWitness (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ ∈
        {S ∈ divX (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      (1 / (m : ℂ)) • diracDeltaPow m 1 ≠ (1 / (m : ℂ)) • diracDeltaPow m 1 +
        kerVecMulWitness (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ :=
  divX_deltaD_members (by simp [Fin.ext_iff])

/-- **[Bra18, Remark 3], [Bra24a, §6 (iii)], [Bra24c, §15 (iii)], [Bra25, §6 (iii)]**
(`DivisionByX.divNormSq_deltaD_members`, this repository): for `m ≥ 2`, `δ` is homogeneous of
degree `k = −m ≠ −m + 1, −m + 2`, yet `−(1/2m)∂²δ` and `−(1/2m)∂²δ + ∂₁∂₂δ` are distinct
continuous solutions of `r²S = δ`, both homogeneous of degree `k − 2`. -/
theorem printed_uniqueness_r2_fails (hm : 2 ≤ m) :
    IsHomogeneousD (-(m : ℂ)) (deltaD m) ∧ -(m : ℂ) ≠ -(m : ℂ) + 1 ∧ -(m : ℂ) ≠ -(m : ℂ) + 2 ∧
      -(1 / (2 * (m : ℂ))) • diracDeltaPow m 2 ∈
        {S ∈ divNormSq (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      -(1 / (2 * (m : ℂ))) • diracDeltaPow m 2 +
          coordDerivD (⟨0, by omega⟩ : Fin m) (coordDerivD ⟨1, by omega⟩ (deltaD m)) ∈
        {S ∈ divNormSq (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      -(1 / (2 * (m : ℂ))) • diracDeltaPow m 2 ≠
        -(1 / (2 * (m : ℂ))) • diracDeltaPow m 2 +
          coordDerivD (⟨0, by omega⟩ : Fin m) (coordDerivD ⟨1, by omega⟩ (deltaD m)) :=
  divNormSq_deltaD_members (by simp [Fin.ext_iff])

/-- **[Bra24a, §6 (ii)]**, the operators (`DivisionByX.radialDiracD_deltaD_members`,
`DivisionByX.angularDiracD_deltaD_members`, `DivisionByX.signumDiracD_deltaD_members`,
`DivisionByX.angularDiracPartnerD_deltaD_members`, `DivisionByX.radialDerivD_deltaD_members`,
`DivisionByX.radialDivD_deltaD_members`, this repository): for `i ≠ j`, `δ` is homogeneous of
degree `k = −m ≠ −m + 1`, yet `(ω∂_r)δ`, `(r⁻¹∂_ω)δ`, `Dδ` and `(−r⁻¹∂_ω + (m − 1)r⁻¹ω)δ` each
have two distinct continuous members homogeneous of degree `k − 1`, and so have the
signum-valued `∂_rδ` and `r⁻¹δ` (`ˢU^∧` continuous); the two differ by `N₀ = eᵢ∂ⱼδ + eⱼ∂ᵢδ`. -/
theorem printed_uniqueness_x_operators_fail {i j : Fin m} (hij : i ≠ j) :
    IsHomogeneousD (-(m : ℂ)) (deltaD m) ∧ -(m : ℂ) ≠ -(m : ℂ) + 1 ∧
    (diracDeltaPow m 1 ∈
        {S ∈ radialDiracD (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      diracDeltaPow m 1 + kerVecMulWitness i j ∈
        {S ∈ radialDiracD (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      diracDeltaPow m 1 ≠ diracDeltaPow m 1 + kerVecMulWitness i j) ∧
    ((0 : CliffordDist m) ∈
        {S ∈ angularDiracD (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      kerVecMulWitness i j ∈
        {S ∈ angularDiracD (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      (0 : CliffordDist m) ≠ kerVecMulWitness i j) ∧
    ((1 / (m : ℂ)) • diracDeltaPow m 1 ∈
        {S ∈ signumDiracD (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      (1 / (m : ℂ)) • diracDeltaPow m 1 + kerVecMulWitness i j ∈
        {S ∈ signumDiracD (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      (1 / (m : ℂ)) • diracDeltaPow m 1 ≠ (1 / (m : ℂ)) • diracDeltaPow m 1 +
        kerVecMulWitness i j) ∧
    ((-((m : ℂ) - 1) / m) • diracDeltaPow m 1 ∈ {S ∈ angularDiracPartnerD (deltaD m) |
        IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      (-((m : ℂ) - 1) / m) • diracDeltaPow m 1 + kerVecMulWitness i j ∈
        {S ∈ angularDiracPartnerD (deltaD m) |
          IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 1) S} ∧
      (-((m : ℂ) - 1) / m) • diracDeltaPow m 1 ≠ (-((m : ℂ) - 1) / m) • diracDeltaPow m 1 +
        kerVecMulWitness i j) ∧
    (vee (-diracDeltaPow m 1) ∈ {R ∈ radialDerivD (deltaD m) |
        IsContinuousD (wedge R) ∧ IsHomogeneousS (-(m : ℂ) - 1) R} ∧
      vee (-diracDeltaPow m 1 + kerVecMulWitness i j) ∈ {R ∈ radialDerivD (deltaD m) |
        IsContinuousD (wedge R) ∧ IsHomogeneousS (-(m : ℂ) - 1) R} ∧
      vee (-diracDeltaPow m 1) ≠ vee (-diracDeltaPow m 1 + kerVecMulWitness i j)) ∧
    (vee ((1 / (m : ℂ)) • diracDeltaPow m 1) ∈ {R ∈ radialDivD (deltaD m) |
        IsContinuousD (wedge R) ∧ IsHomogeneousS (-(m : ℂ) - 1) R} ∧
      vee ((1 / (m : ℂ)) • diracDeltaPow m 1 + kerVecMulWitness i j) ∈
        {R ∈ radialDivD (deltaD m) | IsContinuousD (wedge R) ∧ IsHomogeneousS (-(m : ℂ) - 1) R} ∧
      vee ((1 / (m : ℂ)) • diracDeltaPow m 1) ≠
        vee ((1 / (m : ℂ)) • diracDeltaPow m 1 + kerVecMulWitness i j)) := by
  obtain ⟨hδ, h₁, -⟩ := divNormSq_deltaD_members hij
  exact ⟨hδ, h₁, radialDiracD_deltaD_members hij, angularDiracD_deltaD_members hij,
    signumDiracD_deltaD_members hij, angularDiracPartnerD_deltaD_members hij,
    radialDerivD_deltaD_members hij, radialDivD_deltaD_members hij⟩

/-- **[Bra24a, §6 (iii)]**, the operators (`DivisionByX.radialSecondD_deltaD_members`,
`DivisionByX.radialFirstOverRD_deltaD_members`, `DivisionByX.lapBeltramiOverR2D_deltaD_members`,
`DivisionByX.zStarOverR2D_deltaD_members`, `DivisionByX.signumLapD_deltaD_members`, this
repository): for `i ≠ j`, `δ` is homogeneous of degree `k = −m ≠ −m + 1, −m + 2`, yet `∂_r²δ`,
`r⁻¹∂_rδ`, `r⁻²Δ*δ`, `r⁻²Z*δ` (two members differing by `∂ᵢ∂ⱼδ`) and `Zδ` (two members differing
by `N₂ = eᵢ(∂ᵢ² − ∂ⱼ²)δ − 2eⱼ∂ᵢ∂ⱼδ`) each have two distinct continuous members homogeneous of
degree `k − 2`. -/
theorem printed_uniqueness_r2_operators_fail {i j : Fin m} (hij : i ≠ j) :
    IsHomogeneousD (-(m : ℂ)) (deltaD m) ∧ -(m : ℂ) ≠ -(m : ℂ) + 1 ∧ -(m : ℂ) ≠ -(m : ℂ) + 2 ∧
    ((-((m : ℂ) + 1) / 2) • diracDeltaPow m 2 ∈ {S ∈ radialSecondD (deltaD m) |
        IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      (-((m : ℂ) + 1) / 2) • diracDeltaPow m 2 + coordDerivD i (coordDerivD j (deltaD m)) ∈
        {S ∈ radialSecondD (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      (-((m : ℂ) + 1) / 2) • diracDeltaPow m 2 ≠
        (-((m : ℂ) + 1) / 2) • diracDeltaPow m 2 + coordDerivD i (coordDerivD j (deltaD m))) ∧
    ((1 / 2 : ℂ) • diracDeltaPow m 2 ∈ {S ∈ radialFirstOverRD (deltaD m) |
        IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      (1 / 2 : ℂ) • diracDeltaPow m 2 + coordDerivD i (coordDerivD j (deltaD m)) ∈
        {S ∈ radialFirstOverRD (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      (1 / 2 : ℂ) • diracDeltaPow m 2 ≠
        (1 / 2 : ℂ) • diracDeltaPow m 2 + coordDerivD i (coordDerivD j (deltaD m))) ∧
    ((0 : CliffordDist m) ∈ {S ∈ lapBeltramiOverR2D (deltaD m) |
        IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      coordDerivD i (coordDerivD j (deltaD m)) ∈ {S ∈ lapBeltramiOverR2D (deltaD m) |
        IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      (0 : CliffordDist m) ≠ coordDerivD i (coordDerivD j (deltaD m))) ∧
    ((((m : ℂ) - 1) / (2 * m)) • diracDeltaPow m 2 ∈ {S ∈ zStarOverR2D (deltaD m) |
        IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      (((m : ℂ) - 1) / (2 * m)) • diracDeltaPow m 2 + coordDerivD i (coordDerivD j (deltaD m)) ∈
        {S ∈ zStarOverR2D (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      (((m : ℂ) - 1) / (2 * m)) • diracDeltaPow m 2 ≠
        (((m : ℂ) - 1) / (2 * m)) • diracDeltaPow m 2 +
          coordDerivD i (coordDerivD j (deltaD m))) ∧
    ((((m : ℂ) + 1) / (2 * m)) • lapD (deltaD m) ∈ {R ∈ signumLapD (deltaD m) |
        IsContinuousD R ∧ IsHomogeneousD (-(m : ℂ) - 2) R} ∧
      (((m : ℂ) + 1) / (2 * m)) • lapD (deltaD m) + kerVecMulWitnessTwo i j ∈
        {R ∈ signumLapD (deltaD m) | IsContinuousD R ∧ IsHomogeneousD (-(m : ℂ) - 2) R} ∧
      (((m : ℂ) + 1) / (2 * m)) • lapD (deltaD m) ≠
        (((m : ℂ) + 1) / (2 * m)) • lapD (deltaD m) + kerVecMulWitnessTwo i j) := by
  obtain ⟨hδ, h₁, h₂, -⟩ := divNormSq_deltaD_members hij
  exact ⟨hδ, h₁, h₂, radialSecondD_deltaD_members hij, radialFirstOverRD_deltaD_members hij,
    lapBeltramiOverR2D_deltaD_members hij, zStarOverR2D_deltaD_members hij,
    signumLapD_deltaD_members hij⟩

/-- **Corollary 7.1, `∂_r`** (`DivisionByX.continuous_mem_radialDerivD_eq`, this repository): for
continuous `T`, the members `S^∨` of `∂_rT` with `S` continuous are the `(S₀ + P(∇)δ)^∨`,
`P` left monogenic. -/
theorem radial_classes_dr (hm : 0 < m) {T : CliffordDist m} (hT : IsContinuousD T) :
    ∃ S₀ ∈ divX (eulerD T), IsContinuousD S₀ ∧
      vee '' {S ∈ divX (eulerD T) | IsContinuousD S} = {R | ∃
        (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m), (∀ β ∉ s, c β = 0) ∧
          IsMonogenicCoeff c ∧ R = vee (S₀ + pointD s c)} :=
  continuous_mem_radialDerivD_eq hm hT

/-- **Corollary 7.1, `∂_r²`, `r⁻¹∂_r`, `r⁻²Δ*`** (`DivisionByX.continuous_mem_radialSecondD_eq`,
`DivisionByX.continuous_mem_radialFirstOverRD_eq`,
`DivisionByX.continuous_mem_lapBeltramiOverR2D_eq`, this repository): for continuous `T`, the
continuous members of each class are one of them plus every `P(∇)δ`, `P` harmonic. -/
theorem radial_classes_r2 (hm : 0 < m) {T : CliffordDist m} (hT : IsContinuousD T) :
    (∃ U₀ ∈ radialSecondD T, IsContinuousD U₀ ∧
      {U ∈ radialSecondD T | IsContinuousD U} = {U | ∃
        (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m), (∀ β ∉ s, c β = 0) ∧
          IsHarmonicCoeff c ∧ U = U₀ + pointD s c}) ∧
    (∃ U₀ ∈ radialFirstOverRD T, IsContinuousD U₀ ∧
      {U ∈ radialFirstOverRD T | IsContinuousD U} = {U | ∃
        (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m), (∀ β ∉ s, c β = 0) ∧
          IsHarmonicCoeff c ∧ U = U₀ + pointD s c}) ∧
    ∃ U₀ ∈ lapBeltramiOverR2D T, IsContinuousD U₀ ∧
      {U ∈ lapBeltramiOverR2D T | IsContinuousD U} = {U | ∃
        (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m), (∀ β ∉ s, c β = 0) ∧
          IsHarmonicCoeff c ∧ U = U₀ + pointD s c} :=
  ⟨continuous_mem_radialSecondD_eq hm hT, continuous_mem_radialFirstOverRD_eq hm hT,
    continuous_mem_lapBeltramiOverR2D_eq hm hT⟩

/-- **[Bra24b, Proposition 3]**, corrected (`DivisionByX.signumFourierD_image_radialDerivD`, this
repository): the signumFourier transforms of the tempered members of `∂_rT` are exactly the
`ξF[S]` for the tempered solutions `S` of `xS = ET`. -/
theorem radial_fourier_corrected (T : CliffordDist m) :
    signumFourierD '' {R ∈ radialDerivD T | IsTemperedS R} =
      (fun S => vee (fourierD S)) '' {S ∈ divX (eulerD T) | IsTemperedD S} :=
  signumFourierD_image_radialDerivD T

/-- **[Bra24b, Proposition 3], the extra member**
(`DivisionByX.signumFourierD_vee_add_kerVecMulWitness`,
this repository): `G[(S + e_i∂_jδ + e_j∂_iδ)^∨] = ξF[S] + 2πi ξ(e_i y_j + e_j y_i)`. -/
theorem radial_fourier_extra_member {S : CliffordDist m} (hS : IsTemperedD S) (i j : Fin m) :
    signumFourierD (vee (S + kerVecMulWitness i j)) =
      vee (fourierD S) + (2 * Real.pi * Complex.I) •
        vee (lmulD (cliffordE i) (coordMulD j (oneD m)) +
          lmulD (cliffordE j) (coordMulD i (oneD m))) :=
  signumFourierD_vee_add_kerVecMulWitness hS i j

/-- **Table 2, row 4, the printed form fails** (`exists_mem_radialDerivD_signumFourierD_ne`): for
`m ≥ 2` and each tempered solution `S` of `xS = ET`, some tempered member of `∂_rT` has image
`ξF[S] + ξc` under `G` for no `c`. -/
theorem printed_radial_fourier_fails (hm : 2 ≤ m) {T S : CliffordDist m}
    (hS : S ∈ divX (eulerD T)) (hSt : IsTemperedD S) :
    ∃ R ∈ radialDerivD T, IsTemperedS R ∧
      ∀ c : ComplexClifford m, signumFourierD R ≠ vee (fourierD S) + vee (lmulD c (oneD m)) :=
  exists_mem_radialDerivD_signumFourierD_ne hm hS hSt

/-- **Table 2, row 4: no continuous member is lost**
(`DivisionByX.continuous_mem_divX_eulerD_eq_tempered`, this repository): for tempered `T`, the
continuous and the tempered solutions of `xS = ET` coincide. -/
theorem radial_fourier_no_loss (hm : 0 < m) {T : CliffordDist m} (hT : IsTemperedD T) :
    {S ∈ divX (eulerD T) | IsContinuousD S} = {S ∈ divX (eulerD T) | IsTemperedD S} :=
  continuous_mem_divX_eulerD_eq_tempered hm hT

/-- **§7.2, what changes downstream** (`DivisionByX.eq_zero_of_vecMulD_eq_zero_of_isRadialD`,
`DivisionByX.not_exists_homogeneous_mem_divNormSq_distU`, this repository): for `m ≥ 2` a radial
homogeneous null-solution of `x` has degree `−m`; for `m ≥ 1`, `[r⁻²U_{1−m}]` has no continuous
member homogeneous of degree `−m − 1`. -/
theorem downstream_facts (hm : 0 < m) :
    (2 ≤ m → ∀ {S : CliffordDist m} {μ : ℂ}, μ ≠ -(m : ℂ) → IsContinuousD S → vecMulD S = 0 →
      IsRadialD S → IsHomogeneousD μ S → S = 0) ∧
    ¬ ∃ S ∈ divNormSq (distU m (1 - m)), IsContinuousD S ∧
      IsHomogeneousD (-(m : ℂ) - 1) S :=
  ⟨fun hm2 _ _ hμ hS hx hrad hh => eq_zero_of_vecMulD_eq_zero_of_isRadialD hm2 hμ hS hx hrad hh,
    not_exists_homogeneous_mem_divNormSq_distU hm⟩

/-- **[Bra24a, Lemma 3 (iv), (vi)], [Bra25, Lemma 2 (iv), (vi)]**
(`DivisionByX.mem_divNormSq_deltaD_coordMulD_coordMulD`, this repository): for `m ≥ 2`,
`−(1/2m)∂²δ = (1/2m)Δδ` and `−(1/2m)∂²δ + ∂₁∂₂δ` are continuous members of `[r⁻²δ]` homogeneous
of degree `−m − 2`, the first radial, which `x₁x₂` maps to `0` and to `δ`; homogeneity does not
determine `r⁻²δ`. -/
theorem printed_delta_r2_fails (hm : 2 ≤ m) :
    -(1 / (2 * (m : ℂ))) • diracDeltaPow m 2 ∈
        {S ∈ divNormSq (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      -(1 / (2 * (m : ℂ))) • diracDeltaPow m 2 +
          coordDerivD (⟨0, by omega⟩ : Fin m) (coordDerivD ⟨1, by omega⟩ (deltaD m)) ∈
        {S ∈ divNormSq (deltaD m) | IsContinuousD S ∧ IsHomogeneousD (-(m : ℂ) - 2) S} ∧
      IsRadialD (-(1 / (2 * (m : ℂ))) • diracDeltaPow m 2) ∧
      coordMulD (⟨0, by omega⟩ : Fin m) (coordMulD ⟨1, by omega⟩
        (-(1 / (2 * (m : ℂ))) • diracDeltaPow m 2)) = 0 ∧
      coordMulD (⟨0, by omega⟩ : Fin m) (coordMulD ⟨1, by omega⟩
        (-(1 / (2 * (m : ℂ))) • diracDeltaPow m 2 +
          coordDerivD (⟨0, by omega⟩ : Fin m) (coordDerivD ⟨1, by omega⟩ (deltaD m)))) =
        deltaD m :=
  mem_divNormSq_deltaD_coordMulD_coordMulD (by simp [Fin.ext_iff])

/-- **[Bra24a, §12.5], [Bra25, §11.5] for the radial member**
(`DivisionByX.radial_mem_normSqMulD_sq_deltaD`, this repository): for `m ≥ 2`,
`R = (1/8m(m + 2))Δ²δ` is the only continuous radial solution of `r⁴S = δ` homogeneous of degree
`−m − 4`, and `xᵢxⱼR = (1/m(m + 2))∂ᵢ∂ⱼδ + [i = j](1/2m(m + 2))Δδ`. -/
theorem delta_r4_radial (hm : 2 ≤ m) :
    let R := (1 / (8 * (m : ℂ) * (m + 2))) • lapD (lapD (deltaD m))
    normSqMulD^[2] R = deltaD m ∧ IsContinuousD R ∧ IsRadialD R ∧
      IsHomogeneousD (-(m : ℂ) - 4) R ∧
      (∀ S, normSqMulD^[2] S = deltaD m → IsContinuousD S → IsRadialD S →
        IsHomogeneousD (-(m : ℂ) - 4) S → S = R) ∧
      ∀ i j : Fin m, coordMulD i (coordMulD j R) =
        (1 / ((m : ℂ) * (m + 2))) • coordDerivD i (coordDerivD j (deltaD m)) +
          if i = j then (1 / (2 * (m : ℂ) * (m + 2))) • lapD (deltaD m) else 0 :=
  radial_mem_normSqMulD_sq_deltaD hm

/-- **§7.2, the values the sources compute with** (`DivisionByX.divX_deltaD_signumRadial`,
`DivisionByX.radialSecondD_deltaD_radial`, this repository): for `m ≥ 2`, `(1/m)∂δ` is the only
continuous signum-radial solution of `xS = δ` ([Bra24c, §7], [Bra19, Example 4]), and `½(m + 1)Δδ`
the only continuous radial member of `∂_r²δ` homogeneous of degree `−m − 2` ([BSV17]). -/
theorem values_delta (hm : 2 ≤ m) :
    ((1 / (m : ℂ)) • diracDeltaPow m 1 ∈ divX (deltaD m) ∧
      IsContinuousD ((1 / (m : ℂ)) • diracDeltaPow m 1) ∧
      IsSignumRadialD ((1 / (m : ℂ)) • diracDeltaPow m 1) ∧
      ∀ S ∈ divX (deltaD m), IsContinuousD S → IsSignumRadialD S →
        S = (1 / (m : ℂ)) • diracDeltaPow m 1) ∧
    ((((m : ℂ) + 1) / 2) • lapD (deltaD m) ∈ radialSecondD (deltaD m) ∧
      IsContinuousD ((((m : ℂ) + 1) / 2) • lapD (deltaD m)) ∧
      IsRadialD ((((m : ℂ) + 1) / 2) • lapD (deltaD m)) ∧
      IsHomogeneousD (-(m : ℂ) - 2) ((((m : ℂ) + 1) / 2) • lapD (deltaD m)) ∧
      ∀ S ∈ radialSecondD (deltaD m), IsContinuousD S → IsRadialD S →
        IsHomogeneousD (-(m : ℂ) - 2) S → S = (((m : ℂ) + 1) / 2) • lapD (deltaD m)) :=
  ⟨divX_deltaD_signumRadial hm, radialSecondD_deltaD_radial hm⟩

/-- **§7.2, the components `−xⱼ/r²` of `x⁻¹`** (`DivisionByX.coordMulD_divNormSq_radial`,
`DivisionByX.coordMulD_coordDerivD_coordDerivD_ne_zero`, this repository): for `m ≥ 2`, read with
the radial member of `[r⁻²T]` they have one value for every `T`; on the full class they do not,
as `xᵢ(∂ᵢ∂ₖδ) ≠ 0` while `r²∂ᵢ∂ₖδ = 0`. -/
theorem values_components_x_inv (hm : 2 ≤ m) (j : Fin m) :
    (∀ T : CliffordDist m, {Y | ∃ B ∈ divNormSq T, IsContinuousD B ∧ IsRadialD B ∧
      Y = coordMulD j B}.Subsingleton) ∧
    ∃ i k : Fin m, i ≠ k ∧ normSqMulD (coordDerivD i (coordDerivD k (deltaD m))) = 0 ∧
      coordMulD i (coordDerivD i (coordDerivD k (deltaD m))) ≠ 0 :=
  ⟨coordMulD_divNormSq_radial hm j, ⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff],
    coordMulD_coordDerivD_coordDerivD_ne_zero (by simp [Fin.ext_iff])⟩

/-- **Lemma 7.2 (1)–(3)** (`DivisionByX.vecMulD_eq_zero_and_isRadialD_iff`,
`DivisionByX.normSqMulD_eq_zero_and_isRadialD_iff`,
`DivisionByX.normSqMulD_eq_zero_and_isSignumRadialD_iff`, this repository): for `D` continuous,
without any homogeneity hypothesis, the radial null-solutions of `x` are the `δc`, and for `m ≥ 2`
those of `r²` are the `δc` and the signum-radial null-solutions of `r²` the `∂δc`. -/
theorem symmetric_null_solutions {D : CliffordDist m} (hc : IsContinuousD D) :
    ((vecMulD D = 0 ∧ IsRadialD D) ↔ ∃ c : ComplexClifford m, D = rmulD c (deltaD m)) ∧
    (2 ≤ m →
      ((normSqMulD D = 0 ∧ IsRadialD D) ↔ ∃ c : ComplexClifford m, D = rmulD c (deltaD m))) ∧
    (2 ≤ m → ((normSqMulD D = 0 ∧ IsSignumRadialD D) ↔
      ∃ a : ComplexClifford m, D = rmulD a (diracDeltaPow m 1))) :=
  ⟨vecMulD_eq_zero_and_isRadialD_iff hc, fun hm => normSqMulD_eq_zero_and_isRadialD_iff hm hc,
    fun hm => normSqMulD_eq_zero_and_isSignumRadialD_iff hm hc⟩

/-- **Lemma 7.2, the symmetric solutions of the families, and §7.3, the poles**
(`DivisionByX.radial_mem_divX_distU`, `DivisionByX.radial_mem_divNormSq_distT`,
`DivisionByX.not_isHomogeneousD_distT_add`, `DivisionByX.signumRadial_mem_divNormSq_distU`,
`DivisionByX.not_isHomogeneousD_distU_add`, `DivisionByX.coordMulD_diracDeltaPow_one_ne_zero`,
`DivisionByX.zStarD_distT_and_lapBeltramiD_distU`, this repository): for `m ≥ 1` and every `λ`, the
continuous radial solutions of `xS = U_λ` are exactly the `T_{λ−1} + δc`; for `m ≥ 2` those of
`r²S = T_λ` are exactly the `T_{λ−2} + δc`, and the continuous signum-radial solutions of
`r²S = U_λ` exactly the `U_{λ−2} + ∂δc`; for `m ≥ 1` no `T_{−m−2l} + δc` is homogeneous of
degree `−m − 2l`, and for `l ≥ 1` no `U_{1−m−2l} + ∂δc` of degree `1 − m − 2l`; `xⱼ∂δ ≠ 0`; and
`Z*T_λ = −(m − 1)T_λ`, `Δ*U_λ = −(m − 1)U_λ`. -/
theorem poles_symmetric_solutions (hm : 0 < m) :
    (∀ s : ℂ, {S ∈ divX (distU m s) | IsContinuousD S ∧ IsRadialD S} =
      {S | ∃ c : ComplexClifford m, S = distT m (s - 1) + rmulD c (deltaD m)}) ∧
    (2 ≤ m → ∀ s : ℂ, {S ∈ divNormSq (distT m s) | IsContinuousD S ∧ IsRadialD S} =
      {S | ∃ c : ComplexClifford m, S = distT m (s - 2) + rmulD c (deltaD m)}) ∧
    (∀ (l : ℕ) (c : ComplexClifford m),
      ¬ IsHomogeneousD (-(m : ℂ) - 2 * l) (distT m (-(m : ℂ) - 2 * l) + rmulD c (deltaD m))) ∧
    (2 ≤ m → ∀ s : ℂ, {S ∈ divNormSq (distU m s) | IsContinuousD S ∧ IsSignumRadialD S} =
      {S | ∃ c : ComplexClifford m, S = distU m (s - 2) + rmulD c (diracDeltaPow m 1)}) ∧
    (∀ (l : ℕ) (c : ComplexClifford m), ¬ IsHomogeneousD (1 - m - 2 * ((l : ℂ) + 1))
      (distU m (1 - m - 2 * (l + 1)) + rmulD c (diracDeltaPow m 1))) ∧
    (∀ j : Fin m, coordMulD j (diracDeltaPow m 1) ≠ 0) ∧
    ∀ s : ℂ, zStarD (distT m s) = -((m : ℂ) - 1) • distT m s ∧
      lapBeltramiD (distU m s) = -((m : ℂ) - 1) • distU m s :=
  ⟨radial_mem_divX_distU hm, radial_mem_divNormSq_distT,
    not_isHomogeneousD_distT_add hm, signumRadial_mem_divNormSq_distU,
    not_isHomogeneousD_distU_add hm, coordMulD_diracDeltaPow_one_ne_zero,
    zStarD_distT_and_lapBeltramiD_distU⟩

/-- **§7.3, the poles, the radial operators**
(`DivisionByX.not_isHomogeneousD_of_mem_radial_distT_distU_pole`,
`DivisionByX.add_deltaD_mem_divNormSq_divX`, this repository): for `m ≥ 1`, at `λ = −m − 2l` no
member of `∂_r²T_λ` or `r⁻¹∂_rT_λ` is homogeneous of degree `λ − 2`; at `λ = −1 − m − 2l` none of
`∂_r²U_λ` or `r⁻¹∂_rU_λ` of degree `λ − 2`, and none of `ω∂_rU_λ` or of `[x⁻¹EU_λ]` (whose
`∨`-images form `∂_rU_λ`) of degree `λ − 1`; and with `S` every `S + δc` lies in `[r⁻²A]` and
`[x⁻¹A]`, every `S + ∂δc` in `[r⁻²A]`. -/
theorem poles_radial_operators (hm : 0 < m) (l : ℕ) :
    ((∀ S ∈ radialSecondD (distT m (-(m : ℂ) - 2 * l)),
      ¬ IsHomogeneousD (-(m : ℂ) - 2 * l - 2) S) ∧
    (∀ S ∈ radialFirstOverRD (distT m (-(m : ℂ) - 2 * l)),
      ¬ IsHomogeneousD (-(m : ℂ) - 2 * l - 2) S) ∧
    (∀ S ∈ radialSecondD (distU m (-(m : ℂ) - 2 * l - 1)),
      ¬ IsHomogeneousD (-(m : ℂ) - 2 * l - 1 - 2) S) ∧
    (∀ S ∈ radialFirstOverRD (distU m (-(m : ℂ) - 2 * l - 1)),
      ¬ IsHomogeneousD (-(m : ℂ) - 2 * l - 1 - 2) S) ∧
    (∀ S ∈ radialDiracD (distU m (-(m : ℂ) - 2 * l - 1)),
      ¬ IsHomogeneousD (-(m : ℂ) - 2 * l - 1 - 1) S) ∧
    (∀ S ∈ divX (eulerD (distU m (-(m : ℂ) - 2 * l - 1))),
      ¬ IsHomogeneousD (-(m : ℂ) - 2 * l - 1 - 1) S)) ∧
    ∀ (A S : CliffordDist m) (c : ComplexClifford m),
      (S ∈ divNormSq A → S + rmulD c (deltaD m) ∈ divNormSq A ∧
        S + rmulD c (diracDeltaPow m 1) ∈ divNormSq A) ∧
      (S ∈ divX A → S + rmulD c (deltaD m) ∈ divX A) :=
  ⟨not_isHomogeneousD_of_mem_radial_distT_distU_pole hm l, add_deltaD_mem_divNormSq_divX⟩

/-- **§7, opening: nothing changes away from the origin**
(`DivisionByX.sub_isVanishingOn_of_vecMulD_iterate_eq`,
`DivisionByX.sub_isVanishingOn_of_normSqMulD_iterate_eq`, this repository): for `m ≥ 1`, two
solutions of `xⁿS = T`, or of `r^{2n}S = T`, linear and not necessarily continuous, agree on
every test function vanishing near the origin. -/
theorem solutions_agree_off_origin (hm : 0 < m) (n : ℕ) {T S₁ S₂ : CliffordDist m} :
    (vecMulD^[n] S₁ = T → vecMulD^[n] S₂ = T →
      Distribution.IsVanishingOn (S₁ - S₂) {0}ᶜ) ∧
    (normSqMulD^[n] S₁ = T → normSqMulD^[n] S₂ = T →
      Distribution.IsVanishingOn (S₁ - S₂) {0}ᶜ) :=
  ⟨sub_isVanishingOn_of_vecMulD_iterate_eq hm n, sub_isVanishingOn_of_normSqMulD_iterate_eq hm n⟩

/-! ## §8 Signumdistributions and the operators `d_j`, `d_kd_j` -/

/-- **§8, the transfer to signumdistributions** (`DivisionByX.signumPartnerSet_filter`, this
repository; `CliffordAnalysis.wedge_signumU`, `CliffordAnalysis.wedge_signumT`): the members of a
signum class with a property of `ˢU^∧` are the images under `∨` of the members of the distribution
class with that property; `ˢU_λ^∧ = T_λ`, `ˢT_λ^∧ = −U_λ`. -/
theorem signum_transfer :
    (∀ (F : CliffordDist m → Set (CliffordDist m)) (p : CliffordDist m → Prop)
      (S : CliffordSignum m),
      {R ∈ signumPartnerSet F S | p (wedge R)} = vee '' {R ∈ F (wedge S) | p R}) ∧
    ∀ s : ℂ, wedge (signumU m s) = distT m s ∧ wedge (signumT m s) = -distU m s :=
  ⟨signumPartnerSet_filter, fun s => ⟨wedge_signumU s, wedge_signumT s⟩⟩

/-- **Theorem 8.1 (1), `x`** (`DivisionByX.signumPartner_vecMulD_eq_zero_iff`, this repository): the
continuous null-solutions of `x` on signumdistributions are the `(P(∇)δ)^∨`, `P` left monogenic. -/
theorem signum_null_x {S : CliffordSignum m} (hS : IsContinuousD (wedge S)) :
    signumPartner vecMulD S = 0 ↔ ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
      (∀ β ∉ s, c β = 0) ∧ IsMonogenicCoeff c ∧ S = vee (pointD s c) :=
  signumPartner_vecMulD_eq_zero_iff hS

/-- **Theorem 8.1 (1), `r²`** (`DivisionByX.signumPartner_normSqMulD_eq_zero_iff`, this
repository). -/
theorem signum_null_r2 {S : CliffordSignum m} (hS : IsContinuousD (wedge S)) :
    signumPartner normSqMulD S = 0 ↔
      ∃ (s : Finset (Fin m → ℕ)) (c : (Fin m → ℕ) → ComplexClifford m),
        (∀ β ∉ s, c β = 0) ∧ IsHarmonicCoeff c ∧ S = vee (pointD s c) :=
  signumPartner_normSqMulD_eq_zero_iff hS

/-- **Theorem 8.1 (2)** (`DivisionByX.subsingleton_signumPartnerSet_divX_isHomogeneousS_iff`,
`DivisionByX.subsingleton_signumPartnerSet_divNormSq_isHomogeneousS_iff`, this repository): for
`m ≥ 2`, Theorems 5.3 and 5.4 for signumdistributions. -/
theorem signum_unique (hm : 2 ≤ m) (k : ℂ) :
    ((∀ T : CliffordSignum m, IsHomogeneousS k T →
      {S ∈ signumPartnerSet divX T |
        IsContinuousD (wedge S) ∧ IsHomogeneousS (k - 1) S}.Subsingleton)
      ↔ ∀ j : ℕ, k ≠ 1 - m - j) ∧
    ((∀ T : CliffordSignum m, IsHomogeneousS k T →
      {S ∈ signumPartnerSet divNormSq T |
        IsContinuousD (wedge S) ∧ IsHomogeneousS (k - 2) S}.Subsingleton)
      ↔ ∀ j : ℕ, k ≠ 2 - m - j) :=
  ⟨subsingleton_signumPartnerSet_divX_isHomogeneousS_iff hm k,
    subsingleton_signumPartnerSet_divNormSq_isHomogeneousS_iff hm k⟩

/-- **Theorem 8.1 (3)** (`DivisionByX.subsingleton_signumPartnerSet_divX_isRadialSignum`,
`DivisionByX.subsingleton_signumPartnerSet_divNormSq_isSignumRadial_iff`,
`DivisionByX.subsingleton_signumPartnerSet_divNormSq_isRadialSignum_iff`, this repository): for
`m ≥ 2`, the signum halves of [Bra24a, §6 (i), (iv), (v)], with radial and signum-radial
exchanged. -/
theorem signum_symmetric_unique (hm : 2 ≤ m) (k : ℂ) :
    (∀ T : CliffordSignum m,
      {S ∈ signumPartnerSet divX T | IsContinuousD (wedge S) ∧ IsRadialSignum S}.Subsingleton) ∧
    ((∀ T : CliffordSignum m, {S ∈ signumPartnerSet divNormSq T | IsContinuousD (wedge S) ∧
      IsSignumRadial S ∧ IsHomogeneousS (k - 2) S}.Subsingleton) ↔ k ≠ -(m : ℂ) + 2) ∧
    ((∀ T : CliffordSignum m, {S ∈ signumPartnerSet divNormSq T | IsContinuousD (wedge S) ∧
      IsRadialSignum S ∧ IsHomogeneousS (k - 2) S}.Subsingleton) ↔ k ≠ -(m : ℂ) + 1) :=
  ⟨subsingleton_signumPartnerSet_divX_isRadialSignum hm,
    subsingleton_signumPartnerSet_divNormSq_isSignumRadial_iff hm k,
    subsingleton_signumPartnerSet_divNormSq_isRadialSignum_iff hm k⟩

/-- **Propositions 8.2 (1) and 8.3 (1), (3), the second member** (`DivisionByX.add_fueter_mem`,
this repository): in a class closed under adding null-solutions of `x` (`m ≥ 2`), with a continuous
member `R` homogeneous of degree `−m − n`, `R + W^nδ` is another, distinct one. -/
theorem dj_second_member (hm : 2 ≤ m) {C : Set (CliffordDist m)}
    (hC : ∀ R N, R ∈ C → vecMulD N = 0 → R + N ∈ C) {R : CliffordDist m} {μ : ℂ} (n : ℕ)
    (hμ : μ = -(m : ℂ) - n) (hR : R ∈ C) (hc : IsContinuousD R) (hh : IsHomogeneousD μ R) :
    let W := (fueterStepD (⟨0, by omega⟩ : Fin m) ⟨1, by omega⟩ ^ n) (deltaD m)
    R + W ∈ C ∧ IsContinuousD (R + W) ∧ IsHomogeneousD μ (R + W) ∧ R + W ≠ R :=
  add_fueter_mem hm hC n hμ hR hc hh

/-- **Proposition 8.2 (1)**, [Bra24a, §9], [Bra25, §9] on the full class
(`DivisionByX.add_mem_dCoordD_of_vecMulD_eq_zero`, `DivisionByX.distT_mem_dCoordD_homogeneous`,
`DivisionByX.distU_mem_dCoordD_homogeneous`, `DivisionByX.not_subsingleton_dCoordD_families`,
this repository): every class `d_jT` contains with `R` every `R + N`, `N` a null-solution of `x`;
for `λ = 1 − m − 2l`, `R = −U_{λ−1}eⱼ − xⱼT_{λ−2} + ∂ⱼT_λ` is a continuous member of `d_jT_λ`
homogeneous of degree `λ − 1`, and for `λ = −m − 2l` so is `R' = −T_{λ−1}eⱼ + xⱼU_{λ−2} + ∂ⱼU_λ`
of `d_jU_λ`; for `m ≥ 2`, at these `λ` neither class has only one continuous member of that
degree. -/
theorem dj_full_class (j : Fin m) :
    (∀ T R N : CliffordDist m, R ∈ dCoordD j T → vecMulD N = 0 → R + N ∈ dCoordD j T) ∧
    ∀ l : ℕ,
      (let R := -rmulD (cliffordE j) (distU m (-(m : ℂ) - 2 * l)) -
          coordMulD j (distT m (-(m : ℂ) - 2 * l - 1)) + coordDerivD j (distT m (1 - m - 2 * l));
        R ∈ dCoordD j (distT m (1 - m - 2 * l)) ∧ IsContinuousD R ∧
          IsHomogeneousD (-(m : ℂ) - 2 * l) R) ∧
      (let R' := -rmulD (cliffordE j) (distT m (-(m : ℂ) - 2 * l - 1)) +
          coordMulD j (distU m (-(m : ℂ) - 2 * l - 2)) + coordDerivD j (distU m (-(m : ℂ) - 2 * l));
        R' ∈ dCoordD j (distU m (-(m : ℂ) - 2 * l)) ∧ IsContinuousD R' ∧
          IsHomogeneousD (-(m : ℂ) - 2 * l - 1) R') ∧
      (2 ≤ m → ¬ {R ∈ dCoordD j (distT m (1 - m - 2 * l)) | IsContinuousD R ∧
          IsHomogeneousD (-(m : ℂ) - 2 * l) R}.Subsingleton) ∧
      (2 ≤ m → ¬ {R ∈ dCoordD j (distU m (-(m : ℂ) - 2 * l)) | IsContinuousD R ∧
          IsHomogeneousD (-(m : ℂ) - 2 * l - 1) R}.Subsingleton) :=
  ⟨fun _ _ _ hR hN => add_mem_dCoordD_of_vecMulD_eq_zero hR hN, fun l =>
    ⟨distT_mem_dCoordD_homogeneous j l, distU_mem_dCoordD_homogeneous j l,
      fun hm => (not_subsingleton_dCoordD_families hm j l).1,
      fun hm => (not_subsingleton_dCoordD_families hm j l).2⟩⟩

/-- **Proposition 8.2 (2), `d_j` with symmetric members**
(`DivisionByX.subsingleton_dCoordD_symmetric`, `DivisionByX.distT_mem_dCoordD_symmetric`, this
repository): for `m ≥ 2` and every `T`, `d_jT` read with `A` signum-radial and `B` radial has at
most one value; for `T_λ`, every `λ` (and every `m`), `−U_{λ−1}eⱼ − xⱼT_{λ−2} + ∂ⱼT_λ` is such a
value. -/
theorem dj_symmetric (j : Fin m) :
    (2 ≤ m → ∀ T : CliffordDist m,
      {R | ∃ A ∈ divX (lmulD (cliffordE j) T), IsContinuousD A ∧ IsSignumRadialD A ∧
        ∃ B ∈ divNormSq T, IsContinuousD B ∧ IsRadialD B ∧
          R = A - coordMulD j B + coordDerivD j T}.Subsingleton) ∧
    ∀ s : ℂ, ∃ A ∈ divX (lmulD (cliffordE j) (distT m s)), IsContinuousD A ∧ IsSignumRadialD A ∧
      ∃ B ∈ divNormSq (distT m s), IsContinuousD B ∧ IsRadialD B ∧
        -rmulD (cliffordE j) (distU m (s - 1)) - coordMulD j (distT m (s - 2)) +
          coordDerivD j (distT m s) = A - coordMulD j B + coordDerivD j (distT m s) :=
  ⟨fun hm => subsingleton_dCoordD_symmetric hm j, distT_mem_dCoordD_symmetric j⟩

/-- **Proposition 8.2 (3), `d_jU_λ` has no symmetric member**
(`DivisionByX.not_exists_signumRadial_mem_divX_lmulD_distU`, this repository): for `m ≥ 2` and
every `λ`, `xA = eⱼU_λ` has no signum-radial solution, since `x` maps signum-radial
distributions to `Γ`-null ones and `Γ(eⱼU_λ) ≠ 0`. -/
theorem dj_U_no_symmetric (hm : 2 ≤ m) (j : Fin m) (s : ℂ) :
    ¬ ∃ A ∈ divX (lmulD (cliffordE j) (distU m s)), IsSignumRadialD A :=
  not_exists_signumRadial_mem_divX_lmulD_distU hm j s

/-- **Proposition 8.2 (2), (3), the printed values of `d_j`** (`DivisionByX.dCoordD_distT_value`,
`DivisionByX.distU_mem_dCoordD`, `DivisionByX.distU_dCoordD_value`, this repository): off the
poles the symmetric value of `d_jT_λ` is `−U_{λ−1}eⱼ + (λ − 1)xⱼT_{λ−2}`; for every `λ`,
`−T_{λ−1}eⱼ + xⱼU_{λ−2} + ∂ⱼU_λ ∈ d_jU_λ`, which for `λ ∉ {1 − m − 2l}` is the printed
`λxⱼU_{λ−2}`. -/
theorem dj_values (j : Fin m) :
    (∀ s : ℂ, (∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l) →
      -rmulD (cliffordE j) (distU m (s - 1)) - coordMulD j (distT m (s - 2)) +
          coordDerivD j (distT m s) =
        -rmulD (cliffordE j) (distU m (s - 1)) + (s - 1) • coordMulD j (distT m (s - 2))) ∧
    (∀ s : ℂ, -rmulD (cliffordE j) (distT m (s - 1)) + coordMulD j (distU m (s - 2)) +
      coordDerivD j (distU m s) ∈ dCoordD j (distU m s)) ∧
    ∀ s : ℂ, (∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1) →
      -rmulD (cliffordE j) (distT m (s - 1)) + coordMulD j (distU m (s - 2)) +
        coordDerivD j (distU m s) = s • coordMulD j (distU m (s - 2)) :=
  ⟨fun _ hs => dCoordD_distT_value hs j, fun s => distU_mem_dCoordD j s,
    fun _ hs => distU_dCoordD_value hs j⟩

/-- **Proposition 8.3, `d_kd_j` on `T_λ`** (`DivisionByX.mem_dCoordD2_distT`,
`DivisionByX.dCoordD2_distT_homogeneous`, `DivisionByX.not_subsingleton_dCoordD2_distT`,
`DivisionByX.not_exists_signumRadial_mem_divX_lmulD_dCoord`, this repository):
(1) for all `k`, `j` and every `λ`,
`R'' = T_{λ−2}e_keⱼ − x(2eⱼx_kT_{λ−4}) − x(e_kΘ) − x_k(−U_{λ−3}eⱼ + Θ) + ∂_kR_λ`, with
`Θ = ∂ⱼT_{λ−2} + xⱼT_{λ−4}` and `R_λ = −U_{λ−1}eⱼ − xⱼT_{λ−2} + ∂ⱼT_λ`, lies in `d_kd_jT_λ`,
and at every `λ = 1 − m − 2l` it is continuous and homogeneous of degree `λ − 2`, and for
`m ≥ 2` the class has two such members;
(2) for `m ≥ 2`, all `k`, `j` and every `λ` the second division of the symmetric reading,
`xA = e_kR_λ`, has no signum-radial solution. -/
theorem dkdj_T :
    (∀ (k j : Fin m) (s : ℂ),
      (rmulD (cliffordE k * cliffordE j) (distT m (s - 2)) -
        vecMulD (lmulD (cliffordE j) ((2 : ℂ) • coordMulD k (distT m (s - 4)))) -
        vecMulD (lmulD (cliffordE k) (coordDerivD j (distT m (s - 2)) +
          coordMulD j (distT m (s - 4))))) -
        coordMulD k (-rmulD (cliffordE j) (distU m (s - 3)) +
          (coordDerivD j (distT m (s - 2)) + coordMulD j (distT m (s - 4)))) +
        coordDerivD k (-rmulD (cliffordE j) (distU m (s - 1)) - coordMulD j (distT m (s - 2)) +
          coordDerivD j (distT m s)) ∈ dCoordD2 k j (distT m s)) ∧
    (∀ (k j : Fin m) (l : ℕ),
    let s : ℂ := 1 - m - 2 * l
    let R := ((rmulD (cliffordE k * cliffordE j) (distT m (s - 2)) -
            vecMulD (lmulD (cliffordE j) ((2 : ℂ) • coordMulD k (distT m (s - 4)))) -
            vecMulD (lmulD (cliffordE k) (coordDerivD j (distT m (s - 2)) +
              coordMulD j (distT m (s - 4))))) -
            coordMulD k (-rmulD (cliffordE j) (distU m (s - 3)) +
              (coordDerivD j (distT m (s - 2)) + coordMulD j (distT m (s - 4)))) +
            coordDerivD k (-rmulD (cliffordE j) (distU m (s - 1)) - coordMulD j (distT m (s - 2)) +
              coordDerivD j (distT m s)))
    R ∈ dCoordD2 k j (distT m s) ∧ IsContinuousD R ∧ IsHomogeneousD (-(m : ℂ) - 2 * l - 1) R) ∧
    (2 ≤ m → ∀ (k j : Fin m) (l : ℕ), ¬ {R ∈ dCoordD2 k j (distT m (1 - m - 2 * l)) |
      IsContinuousD R ∧ IsHomogeneousD (-(m : ℂ) - 2 * l - 1) R}.Subsingleton) ∧
    (2 ≤ m → ∀ (k j : Fin m) (s : ℂ), ¬ ∃ A ∈ divX (lmulD (cliffordE k)
        (-rmulD (cliffordE j) (distU m (s - 1)) -
          coordMulD j (distT m (s - 2)) + coordDerivD j (distT m s))),
      IsSignumRadialD A) :=
  ⟨mem_dCoordD2_distT, dCoordD2_distT_homogeneous, not_subsingleton_dCoordD2_distT,
    not_exists_signumRadial_mem_divX_lmulD_dCoord⟩

/-- **Proposition 8.3 (3), `d_kd_j` on `U_λ`** (`DivisionByX.mem_dCoordD2_distU`,
`DivisionByX.dCoordD2_distU_homogeneous`, `DivisionByX.not_subsingleton_dCoordD2_distU`, this
repository), for all `k`, `j`:
for every `λ`, with `Y^k_μ = −e_kT_{μ−1} + 2x_kU_{μ−2}`,
`A − x_kB + ∂_kR'_λ ∈ d_kd_jU_λ`, where `A = U_{λ−2}(e_keⱼ + eⱼe_k) + xⱼY^k_{λ−2} + ∂ⱼY^k_λ +
2x_kY^j_{λ−2}`, `B = −T_{λ−3}eⱼ + ∂ⱼU_{λ−2} + 3xⱼU_{λ−4}` and
`R'_λ = −T_{λ−1}eⱼ + xⱼU_{λ−2} + ∂ⱼU_λ`; at every `λ = −m − 2l` this member is continuous and
homogeneous of degree `λ − 2`, and for `m ≥ 2` the class has two such members. -/
theorem dkdj_U :
    (∀ (k j : Fin m) (s : ℂ),
      (rmulD (cliffordE k * cliffordE j) (distU m (s - 2)) +
          coordMulD j (-lmulD (cliffordE k) (distT m (s - 3)) +
            (2 : ℂ) • coordMulD k (distU m (s - 4))) +
          coordDerivD j (-lmulD (cliffordE k) (distT m (s - 1)) +
            (2 : ℂ) • coordMulD k (distU m (s - 2))) +
          rmulD (cliffordE j * cliffordE k) (distU m (s - 2)) +
          (2 : ℂ) • coordMulD k (-lmulD (cliffordE j) (distT m (s - 3)) +
            (2 : ℂ) • coordMulD j (distU m (s - 4)))) -
        coordMulD k (-rmulD (cliffordE j) (distT m (s - 3)) + coordDerivD j (distU m (s - 2)) +
          (3 : ℂ) • coordMulD j (distU m (s - 4))) +
        coordDerivD k (-rmulD (cliffordE j) (distT m (s - 1)) + coordMulD j (distU m (s - 2)) +
          coordDerivD j (distU m s)) ∈ dCoordD2 k j (distU m s)) ∧
    (∀ (k j : Fin m) (l : ℕ),
    let s : ℂ := -(m : ℂ) - 2 * l
    let R := (rmulD (cliffordE k * cliffordE j) (distU m (s - 2)) +
              coordMulD j (-lmulD (cliffordE k) (distT m (s - 3)) +
                (2 : ℂ) • coordMulD k (distU m (s - 4))) +
              coordDerivD j (-lmulD (cliffordE k) (distT m (s - 1)) +
                (2 : ℂ) • coordMulD k (distU m (s - 2))) +
              rmulD (cliffordE j * cliffordE k) (distU m (s - 2)) +
              (2 : ℂ) • coordMulD k (-lmulD (cliffordE j) (distT m (s - 3)) +
                (2 : ℂ) • coordMulD j (distU m (s - 4)))) -
            coordMulD k (-rmulD (cliffordE j) (distT m (s - 3)) + coordDerivD j (distU m (s - 2)) +
              (3 : ℂ) • coordMulD j (distU m (s - 4))) +
            coordDerivD k (-rmulD (cliffordE j) (distT m (s - 1)) + coordMulD j (distU m (s - 2)) +
              coordDerivD j (distU m s))
    R ∈ dCoordD2 k j (distU m s) ∧ IsContinuousD R ∧ IsHomogeneousD (-(m : ℂ) - 2 * l - 2) R) ∧
    (2 ≤ m → ∀ (k j : Fin m) (l : ℕ), ¬ {R ∈ dCoordD2 k j (distU m (-(m : ℂ) - 2 * l)) |
      IsContinuousD R ∧ IsHomogeneousD (-(m : ℂ) - 2 * l - 2) R}.Subsingleton) :=
  ⟨mem_dCoordD2_distU, dCoordD2_distU_homogeneous, not_subsingleton_dCoordD2_distU⟩

/-! ## Appendix A: the case `m = 1` -/

/-- **Corollary A.1 (the case `m = 1`)** (`DivisionByX.forall_vecMulD_eq_zero_eq_rmulD_deltaD_iff`,
this repository): for `m ≥ 1`, every continuous null-solution of `x` is a `δc` if and only if
`m = 1`. -/
theorem kernel_x_m1 (hm : 1 ≤ m) :
    (∀ S : CliffordDist m, IsContinuousD S → vecMulD S = 0 →
      ∃ c : ComplexClifford m, S = rmulD c (deltaD m)) ↔ m = 1 :=
  forall_vecMulD_eq_zero_eq_rmulD_deltaD_iff hm

/-- **Proposition A.2, `x`** (`DivisionByX.subsingleton_divX_isHomogeneousD_iff_of_one`, this
repository): the printed condition `k ≠ −m + 1 = 0` is exactly right. -/
theorem uniqueness_x_m1 (k : ℂ) :
    (∀ T : CliffordDist 1, IsHomogeneousD k T →
      {S ∈ divX T | IsContinuousD S ∧ IsHomogeneousD (k - 1) S}.Subsingleton) ↔ k ≠ 0 :=
  subsingleton_divX_isHomogeneousD_iff_of_one k

/-- **Proposition A.2, `r²`** (`DivisionByX.subsingleton_divNormSq_isHomogeneousD_iff_of_one`,
this repository): the printed condition `k ≠ −m + 1, −m + 2`, i.e. `k ≠ 0, 1`, is exactly
right. -/
theorem uniqueness_r2_m1 (k : ℂ) :
    (∀ T : CliffordDist 1, IsHomogeneousD k T →
      {S ∈ divNormSq T | IsContinuousD S ∧ IsHomogeneousD (k - 2) S}.Subsingleton) ↔
      k ≠ 0 ∧ k ≠ 1 :=
  subsingleton_divNormSq_isHomogeneousD_iff_of_one k

/-- **Appendix A, existence for `m = 1`, `x`**
(`DivisionByX.existsUnique_homogeneous_mem_divX_of_one`, this repository): for `T` continuous and
homogeneous of degree `k ≠ 0`, exactly one continuous solution of `xS = T` homogeneous of degree
`k − 1`. -/
theorem existence_x_m1 {k : ℂ} (hk : k ≠ 0) {T : CliffordDist 1}
    (hTc : IsContinuousD T) (hT : IsHomogeneousD k T) :
    ∃! S, S ∈ divX T ∧ IsContinuousD S ∧ IsHomogeneousD (k - 1) S :=
  existsUnique_homogeneous_mem_divX_of_one hk hTc hT

/-- **Appendix A, existence for `m = 1`, `r²`**
(`DivisionByX.existsUnique_homogeneous_mem_divNormSq_of_one`, this repository): for `k ≠ 0, 1`,
exactly one continuous solution of `r²S = T` homogeneous of degree `k − 2`. -/
theorem existence_r2_m1 {k : ℂ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) {T : CliffordDist 1}
    (hTc : IsContinuousD T) (hT : IsHomogeneousD k T) :
    ∃! S, S ∈ divNormSq T ∧ IsContinuousD S ∧ IsHomogeneousD (k - 2) S :=
  existsUnique_homogeneous_mem_divNormSq_of_one hk0 hk1 hTc hT

/-- **Proposition A.3 (i)** (`DivisionByX.zero_deltaD_mem_divX_isSignumRadialD_of_one`,
this repository): every distribution is signum-radial, and `[x⁻¹0]` holds `0` and `δ`, so the
continuous signum-radial solutions of `xS = 0` are not unique. -/
theorem symmetric_unique_x_m1 :
    ({0, deltaD 1} : Set (CliffordDist 1)) ⊆
        {S ∈ divX 0 | IsContinuousD S ∧ IsSignumRadialD S} ∧ deltaD 1 ≠ 0 :=
  zero_deltaD_mem_divX_isSignumRadialD_of_one

/-- **Proposition A.3 (iv)** (`DivisionByX.subsingleton_divNormSq_isRadialD_iff_of_one`,
this repository): exactly for `k ≠ 0, 1`; the condition `k ≠ −m + 2 = 1` misses `k = 0`. -/
theorem symmetric_unique_r2_radial_m1 (k : ℂ) :
    (∀ T : CliffordDist 1, {S ∈ divNormSq T | IsContinuousD S ∧ IsRadialD S ∧
      IsHomogeneousD (k - 2) S}.Subsingleton) ↔ k ≠ 0 ∧ k ≠ 1 :=
  subsingleton_divNormSq_isRadialD_iff_of_one k

/-- **Proposition A.3 (v)** (`DivisionByX.subsingleton_divNormSq_isSignumRadialD_iff_of_one`,
this repository): exactly for `k ≠ 0, 1`; the condition `k ≠ −m + 1 = 0` misses `k = 1`. -/
theorem symmetric_unique_r2_signum_radial_m1 (k : ℂ) :
    (∀ T : CliffordDist 1, {S ∈ divNormSq T | IsContinuousD S ∧ IsSignumRadialD S ∧
      IsHomogeneousD (k - 2) S}.Subsingleton) ↔ k ≠ 0 ∧ k ≠ 1 :=
  subsingleton_divNormSq_isSignumRadialD_iff_of_one k

/-- **Proposition A.4 (`m = 1`), `x`**
(`DivisionByX.subsingleton_vecMulD_iterate_isHomogeneousD_iff_of_one`, this repository):
uniqueness of the homogeneous `x⁻ⁿT` exactly for `k ∉ {0, …, n − 1}`. -/
theorem power_uniqueness_x_m1 (n : ℕ) (k : ℂ) :
    (∀ T : CliffordDist 1,
      {S | vecMulD^[n] S = T ∧ IsContinuousD S ∧ IsHomogeneousD (k - n) S}.Subsingleton) ↔
      ∀ l : ℕ, l < n → k ≠ l :=
  subsingleton_vecMulD_iterate_isHomogeneousD_iff_of_one n k

/-- **Proposition A.4 (`m = 1`), `r²`**
(`DivisionByX.subsingleton_normSqMulD_iterate_isHomogeneousD_iff_of_one`, this repository):
uniqueness of the homogeneous `r^{−2n}T` exactly for `k ∉ {0, …, 2n − 1}`. -/
theorem power_uniqueness_r2_m1 (n : ℕ) (k : ℂ) :
    (∀ T : CliffordDist 1,
      {S | normSqMulD^[n] S = T ∧ IsContinuousD S ∧
        IsHomogeneousD (k - 2 * n) S}.Subsingleton) ↔
      ∀ l : ℕ, l < 2 * n → k ≠ l :=
  subsingleton_normSqMulD_iterate_isHomogeneousD_iff_of_one n k

/-- **Proposition A.5, the null-solutions** (`DivisionByX.isEvenD_rmulD_deltaD`,
`DivisionByX.isOddD_rmulD_coordDerivD_deltaD`, this repository): for `m = 1`, [Bra24a,
Definition 10] reads even (radial) and odd (signum-radial); every `δc` is even and every `∂δc` is
odd. -/
theorem definition10_null_solutions_m1 (c c' : ComplexClifford 1) :
    IsEvenD (rmulD c (deltaD 1)) ∧ IsOddD (rmulD c' (coordDerivD 0 (deltaD 1))) :=
  ⟨isEvenD_rmulD_deltaD c, isOddD_rmulD_coordDerivD_deltaD c' 0⟩

/-- **Proposition A.5 (i)** (`DivisionByX.subsingleton_divX_isOddD_of_one`, this repository):
[Bra24a, §6 (i)] with Definition 10 for `m = 1`: `[x⁻¹T]` has at most one odd (signum-radial)
member, continuous or not. -/
theorem definition10_unique_x_m1 (T : CliffordDist 1) :
    {S ∈ divX T | IsOddD S}.Subsingleton :=
  subsingleton_divX_isOddD_of_one T

/-- **Proposition A.5 (iv)** (`DivisionByX.subsingleton_divNormSq_isEvenD_iff_of_one`, this
repository): [Bra24a, §6 (iv)] with Definition 10 for `m = 1`: at most one continuous even
(radial) member of `[r⁻²T]` homogeneous of degree `k − 2`, for every `T`, exactly for
`k ≠ −m + 2 = 1`. -/
theorem definition10_unique_r2_even_m1 (k : ℂ) :
    (∀ T : CliffordDist 1, {S ∈ divNormSq T | IsContinuousD S ∧ IsEvenD S ∧
      IsHomogeneousD (k - 2) S}.Subsingleton) ↔ k ≠ 1 :=
  subsingleton_divNormSq_isEvenD_iff_of_one k

/-- **Proposition A.5 (v)** (`DivisionByX.subsingleton_divNormSq_isOddD_iff_of_one`, this
repository): [Bra24a, §6 (v)] with Definition 10 for `m = 1`: at most one continuous odd
(signum-radial) member of `[r⁻²T]` homogeneous of degree `k − 2`, for every `T`, exactly for
`k ≠ −m + 1 = 0`. -/
theorem definition10_unique_r2_odd_m1 (k : ℂ) :
    (∀ T : CliffordDist 1, {S ∈ divNormSq T | IsContinuousD S ∧ IsOddD S ∧
      IsHomogeneousD (k - 2) S}.Subsingleton) ↔ k ≠ 0 :=
  subsingleton_divNormSq_isOddD_iff_of_one k

/-- **Proposition A.6, `d₁` on the full class** (`DivisionByX.mem_dCoordD_iff_of_one`,
`DivisionByX.exists_sub_eq_of_mem_dCoordD_of_one`,
`DivisionByX.subsingleton_dCoordD_isHomogeneousD_of_one`,
`DivisionByX.subsingleton_dCoordD_isHomogeneousD_iff_of_one`, this repository): for `m = 1`,
`d₁T = ∂₁T + ker x`; two members of `d₁T`, continuous or not, differ by some `δc`, so at most
one member is homogeneous of a degree `μ ≠ −1`; and for `T` continuous and homogeneous of
degree `k`, `d₁T` has at most one continuous member homogeneous of degree `k − 1` exactly when
`k ≠ 0`. -/
theorem dj_m1_full_class :
    (∀ {T R : CliffordDist 1}, R ∈ dCoordD 0 T ↔ vecMulD (R - coordDerivD 0 T) = 0) ∧
    (∀ {T R₁ R₂ : CliffordDist 1}, R₁ ∈ dCoordD 0 T → R₂ ∈ dCoordD 0 T →
      ∃ c : ComplexClifford 1, R₁ - R₂ = rmulD c (deltaD 1)) ∧
    (∀ μ : ℂ, μ ≠ -1 → ∀ T : CliffordDist 1,
      {R ∈ dCoordD 0 T | IsHomogeneousD μ R}.Subsingleton) ∧
    ∀ {T : CliffordDist 1}, IsContinuousD T → ∀ {k : ℂ}, IsHomogeneousD k T →
      ({R ∈ dCoordD 0 T | IsContinuousD R ∧ IsHomogeneousD (k - 1) R}.Subsingleton ↔ k ≠ 0) :=
  ⟨mem_dCoordD_iff_of_one, exists_sub_eq_of_mem_dCoordD_of_one,
    fun _ hμ T => subsingleton_dCoordD_isHomogeneousD_of_one hμ T,
    subsingleton_dCoordD_isHomogeneousD_iff_of_one⟩

/-- **Proposition A.6, `d₁T_λ` and `d₁U_λ`** (`DivisionByX.subsingleton_dCoordD_distT_iff_of_one`,
`DivisionByX.subsingleton_dCoordD_distU_iff_of_one`,
`DivisionByX.not_isHomogeneousD_of_mem_dCoordD_distT_pole_of_one`,
`DivisionByX.not_isHomogeneousD_of_mem_dCoordD_distU_pole_of_one`, this repository): for `m = 1`,
`d₁T_λ` and `d₁U_λ` have at most one continuous member homogeneous of degree `λ − 1` exactly for
`λ ≠ 0`: beside the printed exception `U_{−m+1} = U₀`, uniqueness fails at `T₀` (members `∂₁T₀`
and `∂₁T₀ + δ`). At the poles, `λ = −1 − 2l` for `T_λ` and `λ = −2 − 2l` for `U_λ`, no
member, continuous or not, is homogeneous of degree `λ − 1`. -/
theorem dj_m1_homogeneous :
    (∀ s : ℂ, {R ∈ dCoordD 0 (distT 1 s) | IsContinuousD R ∧
      IsHomogeneousD (s - 1) R}.Subsingleton ↔ s ≠ 0) ∧
    (∀ s : ℂ, {R ∈ dCoordD 0 (distU 1 s) | IsContinuousD R ∧
      IsHomogeneousD (s - 1) R}.Subsingleton ↔ s ≠ 0) ∧
    (∀ (l : ℕ) (R : CliffordDist 1), R ∈ dCoordD 0 (distT 1 (-1 - 2 * l)) →
      ¬ IsHomogeneousD (-2 - 2 * l) R) ∧
    ∀ (l : ℕ) (R : CliffordDist 1), R ∈ dCoordD 0 (distU 1 (-2 - 2 * l)) →
      ¬ IsHomogeneousD (-3 - 2 * l) R :=
  ⟨subsingleton_dCoordD_distT_iff_of_one, subsingleton_dCoordD_distU_iff_of_one,
    fun l _ hR => not_isHomogeneousD_of_mem_dCoordD_distT_pole_of_one l hR,
    fun l _ hR => not_isHomogeneousD_of_mem_dCoordD_distU_pole_of_one l hR⟩

/-- **Proposition A.6, `d₁` with [Bra24a, Definition 10]** (`DivisionByX.isEvenD_distT`,
`DivisionByX.isOddD_distU`, `DivisionByX.subsingleton_dCoordD_isOddD_of_one`,
`DivisionByX.dCoordD_distT_isOddD_of_one`,
`DivisionByX.not_subsingleton_dCoordD_distU_isEvenD_of_one`,
`DivisionByX.subsingleton_dCoordD_distU_isEvenD_iff_of_one`, this repository): for `m = 1`,
`T_λ` is even and `U_λ` odd, and `∂₁` exchanges the parities. `d₁T` has at most one odd member,
continuous or not, for every `T`, and for every `λ`, poles included, that of `d₁T_λ` is
`∂₁T_λ`. Every `δc` is even, so the continuous even members of `d₁U_λ` are never unique, and
those homogeneous of degree `λ − 1` are unique exactly when `λ ≠ 0`: with the symmetry on the
value, the exception is the printed `U_{−m+1}`. -/
theorem dj_m1_symmetric :
    (∀ s : ℂ, IsEvenD (distT 1 s) ∧ IsOddD (distU 1 s)) ∧
    (∀ T : CliffordDist 1, {R ∈ dCoordD 0 T | IsOddD R}.Subsingleton) ∧
    (∀ s : ℂ, {R ∈ dCoordD 0 (distT 1 s) | IsOddD R} =
      {coordDerivD 0 (distT 1 s)}) ∧
    (∀ s : ℂ, ¬ {R ∈ dCoordD 0 (distU 1 s) | IsContinuousD R ∧ IsEvenD R}.Subsingleton) ∧
    ∀ s : ℂ, {R ∈ dCoordD 0 (distU 1 s) | IsContinuousD R ∧ IsEvenD R ∧
      IsHomogeneousD (s - 1) R}.Subsingleton ↔ s ≠ 0 :=
  ⟨fun s => ⟨isEvenD_distT s, isOddD_distU s⟩, subsingleton_dCoordD_isOddD_of_one,
    dCoordD_distT_isOddD_of_one, not_subsingleton_dCoordD_distU_isEvenD_of_one,
    subsingleton_dCoordD_distU_isEvenD_iff_of_one⟩

/-- **Proposition A.6, `d₁²` on the full class**
(`DivisionByX.coordDerivD_coordDerivD_add_mem_dCoordD2_of_one`,
`DivisionByX.exists_sub_eq_of_mem_dCoordD2_of_one`,
`DivisionByX.subsingleton_dCoordD2_isHomogeneousD_of_one`,
`DivisionByX.subsingleton_dCoordD2_isHomogeneousD_iff_of_one`, this repository): for `m = 1`,
every `∂₁²T + δc + ∂₁δc'` lies in `d₁²T = d₁d₁T`; two continuous members of `d₁²T` differ by
some `δc + ∂₁δc'`, so at most one is homogeneous of a degree `μ ∉ {−1, −2}`; and for `T`
continuous and homogeneous of degree `k`, `d₁²T` has at most one continuous member homogeneous
of degree `k − 2` exactly when `k ∉ {0, 1}`. -/
theorem djdj_m1_full_class :
    (∀ {T : CliffordDist 1} (c c' : ComplexClifford 1),
      coordDerivD 0 (coordDerivD 0 T) + rmulD c (deltaD 1) +
        rmulD c' (coordDerivD 0 (deltaD 1)) ∈ dCoordD2 0 0 T) ∧
    (∀ {T R₁ R₂ : CliffordDist 1}, R₁ ∈ dCoordD2 0 0 T → R₂ ∈ dCoordD2 0 0 T →
      IsContinuousD R₁ → IsContinuousD R₂ → ∃ c c' : ComplexClifford 1,
        R₁ - R₂ = rmulD c (deltaD 1) + rmulD c' (coordDerivD 0 (deltaD 1))) ∧
    (∀ μ : ℂ, μ ≠ -1 → μ ≠ -2 → ∀ T : CliffordDist 1,
      {R ∈ dCoordD2 0 0 T | IsContinuousD R ∧ IsHomogeneousD μ R}.Subsingleton) ∧
    ∀ {T : CliffordDist 1}, IsContinuousD T → ∀ {k : ℂ}, IsHomogeneousD k T →
      ({R ∈ dCoordD2 0 0 T | IsContinuousD R ∧
        IsHomogeneousD (k - 2) R}.Subsingleton ↔ k ≠ 0 ∧ k ≠ 1) :=
  ⟨coordDerivD_coordDerivD_add_mem_dCoordD2_of_one, exists_sub_eq_of_mem_dCoordD2_of_one,
    fun _ h1 h2 => subsingleton_dCoordD2_isHomogeneousD_of_one h1 h2,
    subsingleton_dCoordD2_isHomogeneousD_iff_of_one⟩

/-- **Proposition A.6, `d₁²T_λ` and `d₁²U_λ`**
(`DivisionByX.subsingleton_dCoordD2_distT_iff_of_one`,
`DivisionByX.subsingleton_dCoordD2_distU_iff_of_one`,
`DivisionByX.not_isHomogeneousD_of_mem_dCoordD2_distT_pole_of_one`,
`DivisionByX.not_isHomogeneousD_of_mem_dCoordD2_distU_pole_of_one`, this repository): for
`m = 1`, `d₁²T_λ` and `d₁²U_λ` have at most one continuous member homogeneous of degree `λ − 2`
exactly for `λ ∉ {0, 1}`: beside the printed exceptions `T_{−m+2} = T₁` and `U_{−m+1} = U₀`,
uniqueness fails at `T₀` (witness `∂₁δ`) and `U₁` (witness `δ`). At the poles no continuous
member is homogeneous of degree `λ − 2`. -/
theorem djdj_m1_homogeneous :
    (∀ s : ℂ, {R ∈ dCoordD2 0 0 (distT 1 s) | IsContinuousD R ∧
      IsHomogeneousD (s - 2) R}.Subsingleton ↔ s ≠ 0 ∧ s ≠ 1) ∧
    (∀ s : ℂ, {R ∈ dCoordD2 0 0 (distU 1 s) | IsContinuousD R ∧
      IsHomogeneousD (s - 2) R}.Subsingleton ↔ s ≠ 0 ∧ s ≠ 1) ∧
    (∀ (l : ℕ) (R : CliffordDist 1), R ∈ dCoordD2 0 0 (distT 1 (-1 - 2 * l)) →
      IsContinuousD R → ¬ IsHomogeneousD (-3 - 2 * l) R) ∧
    ∀ (l : ℕ) (R : CliffordDist 1), R ∈ dCoordD2 0 0 (distU 1 (-2 - 2 * l)) →
      IsContinuousD R → ¬ IsHomogeneousD (-4 - 2 * l) R :=
  ⟨subsingleton_dCoordD2_distT_iff_of_one, subsingleton_dCoordD2_distU_iff_of_one,
    fun l _ => not_isHomogeneousD_of_mem_dCoordD2_distT_pole_of_one l,
    fun l _ => not_isHomogeneousD_of_mem_dCoordD2_distU_pole_of_one l⟩

/-- **Proposition A.6, `d₁²` with [Bra24a, Definition 10]**
(`DivisionByX.subsingleton_dCoordD2_isEvenD_of_one`,
`DivisionByX.subsingleton_dCoordD2_isOddD_of_one`,
`DivisionByX.subsingleton_dCoordD2_distT_isEvenD_iff_of_one`,
`DivisionByX.subsingleton_dCoordD2_distU_isOddD_iff_of_one`, this repository): for `m = 1`,
`d₁²T` has at most one continuous even member homogeneous of a degree `μ ≠ −1`, and at most one
odd of a degree `μ ≠ −2`, for every `T`. As `∂₁²T_λ` is even and `∂₁²U_λ` odd, with the symmetry
on the value the exceptions are exactly the printed ones: the even homogeneous members of `d₁²T_λ`
are unique iff `λ ≠ −m + 2 = 1`, the odd ones of `d₁²U_λ` iff `λ ≠ −m + 1 = 0`. -/
theorem djdj_m1_symmetric :
    (∀ μ : ℂ, μ ≠ -1 → ∀ T : CliffordDist 1, {R ∈ dCoordD2 0 0 T | IsContinuousD R ∧
      IsEvenD R ∧ IsHomogeneousD μ R}.Subsingleton) ∧
    (∀ μ : ℂ, μ ≠ -2 → ∀ T : CliffordDist 1, {R ∈ dCoordD2 0 0 T | IsContinuousD R ∧
      IsOddD R ∧ IsHomogeneousD μ R}.Subsingleton) ∧
    (∀ s : ℂ, {R ∈ dCoordD2 0 0 (distT 1 s) | IsContinuousD R ∧ IsEvenD R ∧
      IsHomogeneousD (s - 2) R}.Subsingleton ↔ s ≠ 1) ∧
    ∀ s : ℂ, {R ∈ dCoordD2 0 0 (distU 1 s) | IsContinuousD R ∧ IsOddD R ∧
      IsHomogeneousD (s - 2) R}.Subsingleton ↔ s ≠ 0 :=
  ⟨fun _ h => subsingleton_dCoordD2_isEvenD_of_one h,
    fun _ h => subsingleton_dCoordD2_isOddD_of_one h,
    subsingleton_dCoordD2_distT_isEvenD_iff_of_one, subsingleton_dCoordD2_distU_isOddD_iff_of_one⟩

end DivisionByX
