/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

import DivisionByX.Kernel.HomogeneousPoint
public import CliffordAnalysis.Distribution.PointSupportClasses

/-!
# Every null-solution of `x` is continuous exactly for `m = 1` (Remark 3.5)

* `vecMulD_eq_of_one`, `normSqMulD_eq_of_one`, `vecMulD_eq_zero_iff_coordMulD_of_one` — for
  `m = 1`, `x = e₁x₁` and `r² = x₁²`, so `xS = 0` iff `x₁S = 0`;
* `exists_testCoordMul_eq_of_one`, `exists_eq_rmulD_deltaD_of_vecMulD_eq_zero_of_one` — for
  `m = 1` a test function vanishing at `0` is `x₁ψ` (Hadamard), so `xS = 0` forces `S = δc` for
  every linear `S`, continuous or not;
* `seqFunctional`, `seqNullD`, `vecMulD_seqNullD` — a linear functional `ℓ` on the sequences
  combines any sequence of null-solutions `T_k` into the null-solution `φ ↦ ℓ(⟨T_k, φ⟩)_k`;
* `exists_pow_coordMulD_eq_zero` — a continuous null-solution of `x` is a `P(∇)δ`
  (Theorem 3.2), hence killed by a power of `x_{i₀}` (`exists_pow_coordMulD_pointD_eq_zero`);
* `exists_pow_coordMulD_fueterStepD_pow_deltaD_eq_smul`,
  `pow_coordMulD_fueterStepD_pow_deltaD_of_lt`, `linearIndependent_of_triangular`,
  `exists_dual_eq_one` — the steps of the argument below;
* `exists_vecMulD_eq_zero_not_isContinuousD` — for `m ≥ 2` some null-solution of `x` is not
  continuous;
* `forall_vecMulD_eq_zero_isContinuousD_iff` — for `m ≥ 1`, every null-solution of `x` is
  continuous if and only if `m = 1`.

## The argument for `m ≥ 2`

Let `W = ∂_{i₀} + (·)e_{i₁}e_{i₀}∂_{i₁}` with `i₀ ≠ i₁`, so that `x Wᵏδ = 0` and
`x_{i₀}Wᵏ⁺¹δ = −(k + 1)Wᵏδ`. Hence `x_{i₀}ᴺWᵏδ = 0` for `k < N` and `x_{i₀}ᴺWᴺδ = aδ`, `a ≠ 0`.
Fix `φ₀` with `δ(φ₀) ≠ 0` and a functional `f` on the algebra with `f(δ(φ₀)) ≠ 0`. The sequences
`v_N = (f⟨Wᵏδ, x_{i₀}ᴺφ₀⟩)_k` vanish below `N` and not at `N`, so they are linearly independent
and some `ℓ` takes the value `1` on all of them. The null-solution
`S = φ ↦ ℓ(⟨Wᵏδ, φ⟩)_k` then has `f⟨x_{i₀}ᴺS, φ₀⟩ = ℓ(v_N) = 1` for every `N`, while a
continuous null-solution is a `P(∇)δ` and is killed by `x_{i₀}ᴺ` for `N` large. No continuity
of `ℓ` is involved: the construction is purely algebraic, the remark's point.
-/

@[expose] public section

noncomputable section

open scoped Distributions ContDiff

namespace DivisionByX

open CliffordAnalysis ClassicalAnalysis

variable {m : ℕ}

/-! ## `m = 1`: every null-solution is a `δc` -/

/-- **Hadamard's lemma on the line**: a test function on `ℝ¹` vanishing at the origin is `x₁ψ`
for a test function `ψ`. -/
private theorem exists_testCoordMul_eq_of_one {φ : 𝓓(euclideanOpens 1, ℝ)} (hφ : φ 0 = 0) :
    ∃ ψ, testCoordMul 1 0 ψ = φ := by
  set e := Homeomorph.funUnique (Fin 1) ℝ
  set g : ℝ → ℝ := fun t => φ (e.symm t)
  have hg : ContDiff ℝ ∞ g :=
    φ.contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)
  have hgc : HasCompactSupport g := φ.hasCompactSupport.comp_homeomorph e.symm
  obtain ⟨ψ₀, hψ₀, hψ₀c, heq⟩ := exists_contDiff_eq_pow_mul hg hgc (k := 1) fun j hj => by
    rw [Nat.lt_one_iff.1 hj, iteratedDeriv_zero]
    change φ (e.symm 0) = 0
    rwa [show e.symm 0 = 0 from e.symm_apply_eq.2 rfl]
  refine ⟨⟨fun y => ψ₀ (e y), hψ₀.comp (contDiff_apply ℝ (fun _ => ℝ) 0),
    hψ₀c.comp_homeomorph e, by simp⟩, ?_⟩
  ext y
  rw [coe_testCoordMul]
  have h := heq (e y)
  rw [pow_one] at h
  change φ (e.symm (e y)) = y 0 * ψ₀ (e y) at h
  rw [e.symm_apply_apply] at h
  exact h.symm

/-- `x = e₁x₁` (`m = 1`). -/
theorem vecMulD_eq_of_one (S : CliffordDist 1) :
    vecMulD S = lmulD (cliffordE 0) (coordMulD 0 S) := by
  rw [vecMulD_apply, Fin.sum_univ_one]

/-- `r² = x₁²` (`m = 1`). -/
theorem normSqMulD_eq_of_one (S : CliffordDist 1) :
    normSqMulD S = coordMulD 0 (coordMulD 0 S) := by
  rw [normSqMulD_apply, Fin.sum_univ_one]

/-- `xS = 0` iff `x₁S = 0` (`m = 1`), as `e₁² = −1`. -/
theorem vecMulD_eq_zero_iff_coordMulD_of_one {S : CliffordDist 1} :
    vecMulD S = 0 ↔ coordMulD 0 S = 0 := by
  rw [vecMulD_eq_of_one]
  exact ⟨eq_zero_of_lmulD_cliffordE_eq_zero, fun h => by rw [h, map_zero]⟩

/-- **For `m = 1`, `xS = 0` makes `S` a `δc`**, for every linear `S`: `S` vanishes on
`x₁𝓓`, the test functions vanishing at `0`, so `⟨S, φ⟩ = φ(0)⟨S, φ₀⟩/φ₀(0)`. -/
theorem exists_eq_rmulD_deltaD_of_vecMulD_eq_zero_of_one {S : CliffordDist 1} (hx : vecMulD S = 0) :
    ∃ c, S = rmulD c (deltaD 1) := by
  have h1 : ∀ ψ, S (testCoordMul 1 0 ψ) = 0 :=
    LinearMap.congr_fun (vecMulD_eq_zero_iff_coordMulD_of_one.1 hx)
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀ : 𝓓(euclideanOpens 1, ℝ), φ₀ 0 ≠ 0 := by
    by_contra! h
    exact deltaD_ne_zero (LinearMap.ext fun φ : 𝓓(euclideanOpens 1, ℝ) => by simp [h φ])
  refine ⟨((φ₀ 0 : ℝ) : ℂ)⁻¹ • S φ₀, LinearMap.ext fun φ => ?_⟩
  obtain ⟨ψ, hψ⟩ := exists_testCoordMul_eq_of_one (φ := φ - (φ 0 / φ₀ 0) • φ₀)
    (by simp [div_mul_cancel₀ _ hφ₀])
  have hS := h1 ψ
  rw [hψ, map_sub, map_smul, sub_eq_zero] at hS
  rw [rmulD_apply, deltaD_apply, hS, smul_mul_assoc, one_mul, smul_smul]
  refine (Complex.coe_smul (φ 0 / φ₀ 0) (S φ₀)).symm.trans ?_
  congr 1
  push_cast
  ring

/-! ## Null-solutions from a functional on sequences -/

/-- **`ℓ` applied coefficientwise** to a sequence in `ℂ ⊗ ℝ_{0,m}`: the element `L v` with
`f(L v) = ℓ(f(v_k))_k` for every complex linear functional `f` on the algebra. -/
private def seqFunctional (ℓ : Module.Dual ℂ (ℕ → ℂ)) :
    (ℕ → ComplexClifford m) →ₗ[ℂ] ComplexClifford m :=
  (Module.evalEquiv ℂ (ComplexClifford m)).symm.toLinearMap ∘ₗ
    LinearMap.mk₂ ℂ (fun v (f : Module.Dual ℂ (ComplexClifford m)) => ℓ fun k => f (v k))
      (fun v w f => by rw [← map_add]; congr 1; funext k; simp)
      (fun c v f => by rw [smul_eq_mul, ← smul_eq_mul, ← map_smul]; congr 1; funext k; simp)
      (fun v f g => by rw [← map_add]; rfl)
      (fun c v f => by rw [smul_eq_mul, ← smul_eq_mul, ← map_smul]; rfl)

private theorem apply_seqFunctional (ℓ : Module.Dual ℂ (ℕ → ℂ))
    (f : Module.Dual ℂ (ComplexClifford m)) (v : ℕ → ComplexClifford m) :
    f (seqFunctional ℓ v) = ℓ fun k => f (v k) := by
  simp [seqFunctional]

/-- `L(a v_k)_k = a L v`. -/
private theorem seqFunctional_mul_left (ℓ : Module.Dual ℂ (ℕ → ℂ)) (a : ComplexClifford m)
    (v : ℕ → ComplexClifford m) :
    seqFunctional ℓ (fun k => a * v k) = a * seqFunctional ℓ v :=
  complexClifford_ext_dual fun f => by
    rw [apply_seqFunctional, show f (a * seqFunctional ℓ v) =
      (f ∘ₗ LinearMap.mulLeft ℂ a) (seqFunctional ℓ v) from rfl, apply_seqFunctional]
    rfl

/-- **The distribution `φ ↦ ℓ(⟨T_k, φ⟩)_k`**. -/
private def seqNullD (ℓ : Module.Dual ℂ (ℕ → ℂ)) (T : ℕ → CliffordDist m) : CliffordDist m :=
  (seqFunctional ℓ).restrictScalars ℝ ∘ₗ LinearMap.pi T

private theorem seqNullD_apply (ℓ : Module.Dual ℂ (ℕ → ℂ)) (T : ℕ → CliffordDist m)
    (φ : 𝓓(euclideanOpens m, ℝ)) : seqNullD ℓ T φ = seqFunctional ℓ fun k => T k φ := rfl

/-- **`φ ↦ ℓ(⟨T_k, φ⟩)_k` is a null-solution of `x`** when every `T_k` is. -/
private theorem vecMulD_seqNullD (ℓ : Module.Dual ℂ (ℕ → ℂ)) {T : ℕ → CliffordDist m}
    (hT : ∀ k, vecMulD (T k) = 0) : vecMulD (seqNullD ℓ T) = 0 := by
  have key : ∀ (U : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)),
      vecMulD U φ = ∑ j, cliffordE j * U (testCoordMul m j φ) := fun U φ => by
    simp [vecMulD_apply]
  ext φ
  rw [key, LinearMap.zero_apply]
  simp_rw [seqNullD_apply, ← seqFunctional_mul_left, ← map_sum]
  convert map_zero (seqFunctional ℓ) using 2
  funext k
  rw [Finset.sum_apply, ← key, hT k, LinearMap.zero_apply, Pi.zero_apply]

/-! ## Powers of `x_{i₀}` -/

private theorem pow_coordMulD_apply (j : Fin m) (N : ℕ) (T : CliffordDist m)
    (φ : 𝓓(euclideanOpens m, ℝ)) :
    (coordMulD j ^ N) T φ = T ((testCoordMul m j)^[N] φ) := by
  induction N generalizing T with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ, mul_apply_eq_comp, ih, coordMulD_apply, Function.iterate_succ_apply']

/-- `x_jᴺ ∇^βδ = 0` for `βⱼ < N`. -/
private theorem pow_coordMulD_coordDerivPowD_deltaD (j : Fin m) {N : ℕ} :
    ∀ β : Fin m → ℕ, β j < N → (coordMulD j ^ N) (coordDerivPowD β (deltaD m)) = 0 := by
  induction N with
  | zero => intro β h; omega
  | succ N ih =>
    intro β hβ
    rw [pow_succ, mul_apply_eq_comp, coordMulD_coordDerivPowD_deltaD]
    by_cases h0 : β j = 0
    · simp [h0]
    · rw [map_neg, map_smul, ih _ (by simp; omega), smul_zero, neg_zero]

/-- **A point distribution is killed by a power of `x_j`**. -/
private theorem exists_pow_coordMulD_pointD_eq_zero (j : Fin m) (s : Finset (Fin m → ℕ))
    (c : (Fin m → ℕ) → ComplexClifford m) : ∃ N, (coordMulD j ^ N) (pointD s c) = 0 := by
  refine ⟨∑ β ∈ s, β j + 1, ?_⟩
  rw [pointD, map_sum]
  refine Finset.sum_eq_zero fun β hβ => ?_
  have h := pow_coordMulD_coordDerivPowD_deltaD j β
    (Nat.lt_succ_of_le (Finset.single_le_sum (f := fun β : Fin m → ℕ => β j)
      (fun _ _ => Nat.zero_le _) hβ))
  ext φ
  rw [pow_coordMulD_apply, rmulD_apply, ← pow_coordMulD_apply, h]
  simp

/-- **A continuous null-solution of `x` is killed by a power of `x_j`**: by Theorem 3.2 it is a
point distribution. -/
private theorem exists_pow_coordMulD_eq_zero {S : CliffordDist m} (hS : IsContinuousD S)
    (hx : vecMulD S = 0) (j : Fin m) : ∃ N, (coordMulD j ^ N) S = 0 := by
  obtain ⟨s, c, -, -, rfl⟩ := (vecMulD_eq_zero_iff hS).1 hx
  exact exists_pow_coordMulD_pointD_eq_zero j s c

/-- `x_{i₀}ʲ Wᵏ⁺ʲδ = a Wᵏδ` with `a ≠ 0`. -/
private theorem exists_pow_coordMulD_fueterStepD_pow_deltaD_eq_smul {i₀ i₁ : Fin m} (h : i₀ ≠ i₁)
    (j k : ℕ) :
    ∃ a : ℂ, a ≠ 0 ∧ (coordMulD i₀ ^ j) ((fueterStepD i₀ i₁ ^ (k + j)) (deltaD m)) =
      a • (fueterStepD i₀ i₁ ^ k) (deltaD m) := by
  induction j with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ j ih =>
    obtain ⟨a, ha, he⟩ := ih
    refine ⟨-(((k + j : ℕ) : ℂ) + 1) * a,
      mul_ne_zero (neg_ne_zero.2 (Nat.cast_add_one_ne_zero _)) ha, ?_⟩
    rw [pow_succ, mul_apply_eq_comp, ← add_assoc,
      coordMulD_fueterStepD_pow_succ_deltaD i₀ i₁ h, map_smul, he, smul_smul]

/-- `x_{i₀}ᴺ Wᵏδ = 0` for `k < N`. -/
private theorem pow_coordMulD_fueterStepD_pow_deltaD_of_lt {i₀ i₁ : Fin m} (h : i₀ ≠ i₁) {k N : ℕ}
    (hk : k < N) : (coordMulD i₀ ^ N) ((fueterStepD i₀ i₁ ^ k) (deltaD m)) = 0 := by
  obtain ⟨a, -, he⟩ := exists_pow_coordMulD_fueterStepD_pow_deltaD_eq_smul h k 0
  rw [zero_add, pow_zero, one_apply_eq_self] at he
  rw [show N = N - k - 1 + 1 + k by omega, pow_add, mul_apply_eq_comp, he, pow_succ,
    mul_apply_eq_comp, map_smul, coordMulD_deltaD, smul_zero, map_zero]

/-! ## A discontinuous null-solution for `m ≥ 2` -/

/-- Sequences vanishing below the diagonal and not on it are linearly independent. -/
private theorem linearIndependent_of_triangular {v : ℕ → ℕ → ℂ} (h0 : ∀ N k, k < N → v N k = 0)
    (hd : ∀ N, v N N ≠ 0) : LinearIndependent ℂ v := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have h := congrFun hg i
    rw [Finset.sum_apply, Finset.sum_eq_single i] at h
    · simpa [hd i] using h
    · intro b hb hbi
      rcases lt_or_gt_of_ne hbi with hlt | hgt
      · simp [ih b hlt hb]
      · simp [h0 b i hgt]
    · exact fun h' => absurd hi h'

/-- A linear functional taking the value `1` on a linearly independent family. -/
private theorem exists_dual_eq_one {v : ℕ → ℕ → ℂ} (hv : LinearIndependent ℂ v) :
    ∃ ℓ : Module.Dual ℂ (ℕ → ℂ), ∀ N, ℓ (v N) = 1 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Module.Basis.span hv).constr ℂ fun _ => (1 : ℂ))
  refine ⟨g, fun N => ?_⟩
  have h := LinearMap.congr_fun hg (Module.Basis.span hv N)
  rw [Module.Basis.constr_basis] at h
  simpa using h

/-- **For `m ≥ 2` some null-solution of `x` is not continuous**: `φ ↦ ℓ(⟨Wᵏδ, φ⟩)_k` for a
functional `ℓ` equal to `1` on the sequences `(f⟨Wᵏδ, x_{i₀}ᴺφ₀⟩)_k`. -/
theorem exists_vecMulD_eq_zero_not_isContinuousD (hm : 2 ≤ m) :
    ∃ S : CliffordDist m, vecMulD S = 0 ∧ ¬IsContinuousD S := by
  set i₀ : Fin m := ⟨0, by omega⟩
  set i₁ : Fin m := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  set W : ℕ → CliffordDist m := fun k => (fueterStepD i₀ i₁ ^ k) (deltaD m)
  obtain ⟨φ₀, hφ₀⟩ : ∃ φ₀, deltaD m φ₀ ≠ 0 := by
    by_contra! h
    exact deltaD_ne_zero (LinearMap.ext h)
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual ℂ (ComplexClifford m), f (deltaD m φ₀) ≠ 0 := by
    by_contra! h
    exact hφ₀ ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 h)
  set v : ℕ → ℕ → ℂ := fun N k => f (W k ((testCoordMul m i₀)^[N] φ₀))
  have hv0 : ∀ N k, k < N → v N k = 0 := fun N k hk => by
    simp only [v, W, ← pow_coordMulD_apply, pow_coordMulD_fueterStepD_pow_deltaD_of_lt h01 hk,
      LinearMap.zero_apply, map_zero]
  have hvd : ∀ N, v N N ≠ 0 := fun N => by
    obtain ⟨a, ha, he⟩ := exists_pow_coordMulD_fueterStepD_pow_deltaD_eq_smul h01 N 0
    rw [zero_add, pow_zero, one_apply_eq_self] at he
    simp only [v, W, ← pow_coordMulD_apply]
    rw [he, LinearMap.smul_apply, map_smul]
    exact smul_ne_zero ha hf
  obtain ⟨ℓ, hℓ⟩ := exists_dual_eq_one (linearIndependent_of_triangular hv0 hvd)
  have hx : vecMulD (seqNullD ℓ W) = 0 :=
    vecMulD_seqNullD ℓ fun k => vecMulD_fueterStepD_pow_deltaD i₀ i₁ k
  refine ⟨seqNullD ℓ W, hx, fun hS => ?_⟩
  obtain ⟨N, hN⟩ := exists_pow_coordMulD_eq_zero hS hx i₀
  have h := congrArg f (LinearMap.congr_fun hN φ₀)
  rw [pow_coordMulD_apply, LinearMap.zero_apply, map_zero, seqNullD_apply,
    apply_seqFunctional] at h
  exact one_ne_zero ((hℓ N).symm.trans h)

/-- **Every null-solution of `x` is continuous exactly for `m = 1`** (`m ≥ 1`). -/
theorem forall_vecMulD_eq_zero_isContinuousD_iff (hm : 1 ≤ m) :
    (∀ S : CliffordDist m, vecMulD S = 0 → IsContinuousD S) ↔ m = 1 := by
  constructor
  · intro h
    by_contra h1
    obtain ⟨S, hx, hS⟩ := exists_vecMulD_eq_zero_not_isContinuousD (m := m) (by omega)
    exact hS (h S hx)
  · rintro rfl S hx
    obtain ⟨c, rfl⟩ := exists_eq_rmulD_deltaD_of_vecMulD_eq_zero_of_one hx
    exact isContinuousD_deltaD.rmulD c

end DivisionByX
