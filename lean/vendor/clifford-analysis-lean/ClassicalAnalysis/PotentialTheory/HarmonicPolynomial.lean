/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.PotentialTheory.FischerForm
public import ClassicalAnalysis.Operator.AdjointSplitting
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Data.Sym.Card

/-!
# Harmonic polynomials and their Fischer decomposition

Polynomials on `𝕜ⁿ`, `MvPolynomial (Fin n) 𝕜`, with the Laplacian `Δ = ∑ₐ ∂ₐ²`
(`polyLaplacian 𝕜 n`) and `|x|² = ∑ₐ xₐ²` (`polyRadiusSq 𝕜 n`), over any commutative ring.  The
homogeneous polynomials of degree `k` form `P_k` (`homogeneousSubmodule`), of dimension
`C(n + k − 1, k)` over a field (`finrank_homogeneousSubmodule`), and the harmonic ones
`H_k = P_k ∩ ker Δ` (`harmonicSubmodule 𝕜 n k`).  The Fischer decomposition and the dimension of
`H_k` are proved over `𝕜 = ℝ` or `ℂ` (`RCLike`), through the positive definite Hermitian Fischer
form.

The real scalar theory of `CliffordAnalysis/Scalar/` is the case `𝕜 = ℝ`:
`ClassicalAnalysis.scalarLaplacian`, `ClassicalAnalysis.scalarRadiusSq` and
`ClassicalAnalysis.scalarHarmonicSubmodule` are `polyLaplacian ℝ n`, `polyRadiusSq ℝ n` and
`harmonicSubmodule ℝ n k` by definition (`ClassicalAnalysis.scalarLaplacian_eq_polyLaplacian`, …).

## Main results

* `polyLaplacian_polyRadiusSq_mul`: `Δ(|x|²p) = |x|²Δp + (2n + 4k)p` for `p ∈ P_k`.
* `hermFischer_polyRadiusSq_mul`, `hermFischer_polyLaplacian`: multiplication by `|x|²` and `Δ`
  are adjoint for the Hermitian Fischer form (and `bilinFischer_polyRadiusSq_mul` for the bilinear
  one).
* `harmonicSubmodule_sup_polyRadiusSq_map`: the Fischer decomposition
  `P_{k+2} = H_{k+2} ⊕ |x|²P_k`, and `finrank_harmonicSubmodule_add_two`:
  `dim H_{k+2} = dim P_{k+2} − dim P_k`; in dimension 4, `dim H_k = (k + 1)²`
  (`finrank_harmonicSubmodule_four`).
* `polyLaplacian_polyRadiusSq_pow_mul`: `Δ(|x|^{2(j+1)}h) = 2(j + 1)(n + 2k + 2j)|x|^{2j}h` for
  `h ∈ H_k`; hence `hermFischer_polyRadiusSq_pow_mul_eq_zero`: `|x|^{2j}H_k ⊥ |x|^{2i}H_l` when
  `i ≠ j`, and `hermFischer_polyRadiusSq_pow_mul_self`: on one layer the form is a positive
  multiple of the form on `H_k`.
* `homogeneous_harmonic_decomposition` (`…_fin`): `P_k = ⨁_{j ≤ ⌊k/2⌋} |x|^{2j}H_{k−2j}`, an
  independent spanning family; elementwise, `exists_harmonic_expansion`: every `p ∈ P_d` is
  `∑_{j ≤ ⌊d/2⌋} |x|^{2j}H_j` with `H_j ∈ H_{d−2j}`, and `harmonic_expansion_unique`: for `0 < n`
  the `H_j` are unique.
-/

@[expose] public section

noncomputable section

open MvPolynomial Module

namespace ClassicalAnalysis

/-- A numeral has no partial derivatives. -/
@[simp]
theorem pderiv_ofNat {R σ : Type*} [CommSemiring R] (i : σ) (k : ℕ) [k.AtLeastTwo] :
    pderiv i (no_index (OfNat.ofNat k : MvPolynomial σ R)) = 0 := by
  rw [← map_ofNat C k, pderiv_C]

variable {𝕜 : Type*} {n : ℕ}

section CommRing

variable [CommRing 𝕜]

variable (𝕜 n) in
/-- The Laplacian `Δ = ∑ₐ ∂ₐ²` on polynomials. -/
def polyLaplacian : MvPolynomial (Fin n) 𝕜 →ₗ[𝕜] MvPolynomial (Fin n) 𝕜 :=
  ∑ a, (pderiv a).toLinearMap ∘ₗ (pderiv a).toLinearMap

variable (𝕜 n) in
/-- `|x|² = ∑ₐ xₐ²`. -/
def polyRadiusSq : MvPolynomial (Fin n) 𝕜 := ∑ a, X a ^ 2

theorem polyLaplacian_apply (p : MvPolynomial (Fin n) 𝕜) :
    polyLaplacian 𝕜 n p = ∑ a, pderiv a (pderiv a p) := by
  simp [polyLaplacian, LinearMap.sum_apply]

variable (𝕜 n) in
/-- The harmonic polynomials of degree `k`, `H_k = P_k ∩ ker Δ`. -/
def harmonicSubmodule (k : ℕ) : Submodule 𝕜 (MvPolynomial (Fin n) 𝕜) :=
  homogeneousSubmodule (Fin n) 𝕜 k ⊓ LinearMap.ker (polyLaplacian 𝕜 n)

theorem mem_harmonicSubmodule {k : ℕ} {p : MvPolynomial (Fin n) 𝕜} :
    p ∈ harmonicSubmodule 𝕜 n k ↔ p.IsHomogeneous k ∧ polyLaplacian 𝕜 n p = 0 := by
  simp [harmonicSubmodule, mem_homogeneousSubmodule]

theorem isHomogeneous_polyRadiusSq : (polyRadiusSq 𝕜 n).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun a _ => isHomogeneous_X_pow a 2

theorem polyRadiusSq_ne_zero [CharZero 𝕜] (hn : 0 < n) : polyRadiusSq 𝕜 n ≠ 0 := by
  intro h
  have := congrArg (eval fun _ => (1 : 𝕜)) h
  simp only [polyRadiusSq, map_sum, map_pow, eval_X, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, map_zero, Nat.cast_eq_zero] at this
  omega

theorem isHomogeneous_polyLaplacian {k : ℕ} {p : MvPolynomial (Fin n) 𝕜}
    (hp : p.IsHomogeneous k) : (polyLaplacian 𝕜 n p).IsHomogeneous (k - 2) := by
  rw [polyLaplacian_apply]
  refine IsHomogeneous.sum _ _ _ fun a _ => ?_
  have := (hp.pderiv (i := a)).pderiv (i := a)
  rwa [Nat.sub_sub] at this

theorem pderiv_polyRadiusSq (a : Fin n) : pderiv a (polyRadiusSq 𝕜 n) = 2 * X a := by
  simp only [polyRadiusSq, map_sum, Derivation.leibniz_pow, pderiv_X]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- **`Δ(|x|²p) = |x|²Δp + (2n + 4k)p`** for `p ∈ P_k`. -/
theorem polyLaplacian_polyRadiusSq_mul {k : ℕ} {p : MvPolynomial (Fin n) 𝕜}
    (hp : p.IsHomogeneous k) :
    polyLaplacian 𝕜 n (polyRadiusSq 𝕜 n * p) =
      polyRadiusSq 𝕜 n * polyLaplacian 𝕜 n p + ((2 * n + 4 * k : ℕ) : 𝕜) • p := by
  have heuler := hp.sum_X_mul_pderiv
  have hterm : ∀ a, pderiv a (pderiv a (polyRadiusSq 𝕜 n * p)) =
      2 * p + 4 * (X a * pderiv a p) + polyRadiusSq 𝕜 n * pderiv a (pderiv a p) := by
    intro a
    simp only [Derivation.leibniz, pderiv_polyRadiusSq, smul_eq_mul, pderiv_X, Pi.single_eq_same,
      map_add]
    rw [pderiv_ofNat]
    ring
  rw [polyLaplacian_apply, polyLaplacian_apply, Finset.sum_congr rfl fun a _ => hterm a,
    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    heuler, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Algebra.smul_def]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, map_add, map_mul, map_natCast,
    map_ofNat]
  ring

theorem bilinFischer_X_mul (a : Fin n) (p q : MvPolynomial (Fin n) 𝕜) :
    bilinFischer (X a * p) q = bilinFischer p (pderiv a q) :=
  weightedFischer_X_mul _ a p q

theorem bilinFischer_sum_left {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) 𝕜)
    (q : MvPolynomial (Fin n) 𝕜) :
    bilinFischer (∑ i ∈ s, f i) q = ∑ i ∈ s, bilinFischer (f i) q :=
  weightedFischer_sum_left _ s f q

theorem bilinFischer_sum_right {ι : Type*} (s : Finset ι) (p : MvPolynomial (Fin n) 𝕜)
    (f : ι → MvPolynomial (Fin n) 𝕜) :
    bilinFischer p (∑ i ∈ s, f i) = ∑ i ∈ s, bilinFischer p (f i) :=
  weightedFischer_sum_right _ s p f

/-- `|x|²` is adjoint to `Δ` for the bilinear Fischer form. -/
theorem bilinFischer_polyRadiusSq_mul (p q : MvPolynomial (Fin n) 𝕜) :
    bilinFischer (polyRadiusSq 𝕜 n * p) q = bilinFischer p (polyLaplacian 𝕜 n q) := by
  simp only [polyRadiusSq, Finset.sum_mul, polyLaplacian_apply, bilinFischer_sum_left,
    bilinFischer_sum_right]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pow_two, mul_assoc, bilinFischer_X_mul, bilinFischer_X_mul]

theorem polyRadiusSq_mul_mem {k : ℕ} {p : MvPolynomial (Fin n) 𝕜}
    (hp : p ∈ homogeneousSubmodule (Fin n) 𝕜 k) :
    polyRadiusSq 𝕜 n * p ∈ homogeneousSubmodule (Fin n) 𝕜 (k + 2) := by
  rw [mem_homogeneousSubmodule] at hp ⊢
  simpa [add_comm] using isHomogeneous_polyRadiusSq.mul hp

theorem polyLaplacian_mem {k : ℕ} {p : MvPolynomial (Fin n) 𝕜}
    (hp : p ∈ homogeneousSubmodule (Fin n) 𝕜 (k + 2)) :
    polyLaplacian 𝕜 n p ∈ homogeneousSubmodule (Fin n) 𝕜 k := by
  rw [mem_homogeneousSubmodule] at hp ⊢
  simpa using isHomogeneous_polyLaplacian hp

theorem pderiv_eq_zero_of_isHomogeneous_zero {p : MvPolynomial (Fin n) 𝕜}
    (hp : p.IsHomogeneous 0) (a : Fin n) : pderiv a p = 0 := by
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
  rw [hp, pderiv_C]

theorem polyLaplacian_eq_zero_of_lt_two {k : ℕ} (hk : k < 2) {p : MvPolynomial (Fin n) 𝕜}
    (hp : p.IsHomogeneous k) : polyLaplacian 𝕜 n p = 0 := by
  rw [polyLaplacian_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  interval_cases k
  · rw [pderiv_eq_zero_of_isHomogeneous_zero hp, map_zero]
  · exact pderiv_eq_zero_of_isHomogeneous_zero (hp.pderiv (i := a)) a

theorem harmonicSubmodule_eq_of_lt_two {k : ℕ} (hk : k < 2) :
    harmonicSubmodule 𝕜 n k = homogeneousSubmodule (Fin n) 𝕜 k :=
  le_antisymm inf_le_left fun _ hp =>
    ⟨hp, polyLaplacian_eq_zero_of_lt_two hk ((mem_homogeneousSubmodule _ _).mp hp)⟩

theorem polyRadiusSq_pow_mul_isHomogeneous {k : ℕ} (j : ℕ) {p : MvPolynomial (Fin n) 𝕜}
    (hp : p.IsHomogeneous k) : (polyRadiusSq 𝕜 n ^ j * p).IsHomogeneous (k + 2 * j) := by
  simpa [add_comm, mul_comm] using (isHomogeneous_polyRadiusSq.pow j).mul hp

/-- `Δ(|x|^{2(j+1)}h) = 2(j + 1)(n + 2k + 2j)|x|^{2j}h` for `h ∈ H_k`. -/
theorem polyLaplacian_polyRadiusSq_pow_mul {k : ℕ} {h : MvPolynomial (Fin n) 𝕜}
    (hh : h ∈ harmonicSubmodule 𝕜 n k) (j : ℕ) :
    polyLaplacian 𝕜 n (polyRadiusSq 𝕜 n ^ (j + 1) * h) =
      ((2 * (j + 1) * (n + 2 * k + 2 * j) : ℕ) : 𝕜) • (polyRadiusSq 𝕜 n ^ j * h) := by
  rw [mem_harmonicSubmodule] at hh
  induction j with
  | zero =>
    rw [pow_one, polyLaplacian_polyRadiusSq_mul hh.1, hh.2, mul_zero, zero_add, pow_zero, one_mul]
    congr 2
    ring
  | succ j ih =>
    rw [pow_succ', mul_assoc,
      polyLaplacian_polyRadiusSq_mul (polyRadiusSq_pow_mul_isHomogeneous _ hh.1), ih,
      mul_smul_comm, ← mul_assoc, ← pow_succ', ← add_smul]
    congr 1
    push_cast
    ring

end CommRing

/-! ### Dimensions -/

section Field

variable [Field 𝕜]

instance finiteDimensional_homogeneousSubmodule (n d : ℕ) :
    FiniteDimensional 𝕜 (homogeneousSubmodule (Fin n) 𝕜 d) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin n) 𝕜 d)

/-- `dim P_d = C(n + d − 1, d)` for polynomials in `n` variables. -/
theorem finrank_homogeneousSubmodule (n d : ℕ) :
    finrank 𝕜 (homogeneousSubmodule (Fin n) 𝕜 d) = (n + d - 1).choose d := by
  have hb := (MvPolynomial.basisRestrictSupport 𝕜 {a : Fin n →₀ ℕ | a.degree = d}).map
    (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported (Fin n) 𝕜 d).symm)
  rw [finrank_eq_nat_card_basis hb]
  have e : {a : Fin n →₀ ℕ | a.degree = d} ≃ Sym (Fin n) d :=
    (Equiv.subtypeEquiv (Equiv.refl _) (fun a => by
      change a.degree = d ↔ a.sum (fun _ => id) = d
      simp [Finsupp.degree_apply, Finsupp.sum])).trans (Sym.equivNatSum (Fin n) d).symm
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin]

instance finiteDimensional_harmonicSubmodule (n k : ℕ) :
    FiniteDimensional 𝕜 (harmonicSubmodule 𝕜 n k) :=
  Submodule.finiteDimensional_of_le inf_le_left

theorem six_mul_choose_three (m : ℕ) : 6 * (m + 3).choose 3 = (m + 3) * (m + 2) * (m + 1) := by
  have := Nat.descFactorial_eq_factorial_mul_choose (m + 3) 3
  simp [Nat.descFactorial, Nat.factorial] at this
  linarith

theorem finrank_homogeneousSubmodule_four (d : ℕ) :
    6 * finrank 𝕜 (homogeneousSubmodule (Fin 4) 𝕜 d) = (d + 3) * (d + 2) * (d + 1) := by
  rw [finrank_homogeneousSubmodule, show 4 + d - 1 = d + 3 by omega,
    Nat.choose_symm_add, six_mul_choose_three]

end Field

/-! ### The Fischer decomposition `P_{k+2} = H_{k+2} ⊕ |x|²P_k` -/

section RCLike

variable [RCLike 𝕜]

theorem hermFischer_X_mul (a : Fin n) (p q : MvPolynomial (Fin n) 𝕜) :
    hermFischer (X a * p) q = hermFischer p (pderiv a q) :=
  weightedFischer_X_mul _ a p q

theorem hermFischer_sum_left {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin n) 𝕜)
    (q : MvPolynomial (Fin n) 𝕜) : hermFischer (∑ i ∈ s, f i) q = ∑ i ∈ s, hermFischer (f i) q :=
  weightedFischer_sum_left _ s f q

theorem hermFischer_sum_right {ι : Type*} (s : Finset ι) (p : MvPolynomial (Fin n) 𝕜)
    (f : ι → MvPolynomial (Fin n) 𝕜) :
    hermFischer p (∑ i ∈ s, f i) = ∑ i ∈ s, hermFischer p (f i) :=
  weightedFischer_sum_right _ s p f

/-- `|x|²` is adjoint to `Δ` for the Hermitian Fischer form. -/
theorem hermFischer_polyRadiusSq_mul (p q : MvPolynomial (Fin n) 𝕜) :
    hermFischer (polyRadiusSq 𝕜 n * p) q = hermFischer p (polyLaplacian 𝕜 n q) := by
  simp only [polyRadiusSq, Finset.sum_mul, polyLaplacian_apply, hermFischer_sum_left,
    hermFischer_sum_right]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pow_two, mul_assoc, hermFischer_X_mul, hermFischer_X_mul]

/-- `Δ` is adjoint to `|x|²`. -/
theorem hermFischer_polyLaplacian (p q : MvPolynomial (Fin n) 𝕜) :
    hermFischer (polyLaplacian 𝕜 n p) q = hermFischer p (polyRadiusSq 𝕜 n * q) := by
  rw [← hermFischer_conj, ← hermFischer_polyRadiusSq_mul, hermFischer_conj]

/-- **The Fischer decomposition** `P_{k+2} = H_{k+2} + |x|²P_k`. -/
theorem harmonicSubmodule_sup_polyRadiusSq_map (k : ℕ) :
    harmonicSubmodule 𝕜 n (k + 2) ⊔ (homogeneousSubmodule (Fin n) 𝕜 k).map
      (LinearMap.mulLeft 𝕜 (polyRadiusSq 𝕜 n)) = homogeneousSubmodule (Fin n) 𝕜 (k + 2) :=
  sup_ker_map_adjoint_eq (hermFischerForm 𝕜 n) (hermFischerForm 𝕜 n)
    (polyLaplacian 𝕜 n) (LinearMap.mulLeft 𝕜 (polyRadiusSq 𝕜 n)) _ _
    (fun v _ h => (hermFischer_self_eq_zero_iff v).mp h)
    (fun v _ h => (hermFischer_self_eq_zero_iff v).mp h)
    (fun v _ w _ => hermFischer_polyLaplacian v w)
    (fun v _ w _ => hermFischer_polyRadiusSq_mul w v)
    (fun _ hv => polyLaplacian_mem hv) (fun _ hw => polyRadiusSq_mul_mem hw)

theorem disjoint_harmonicSubmodule_polyRadiusSq_map (k : ℕ) :
    Disjoint (harmonicSubmodule 𝕜 n (k + 2)) ((homogeneousSubmodule (Fin n) 𝕜 k).map
      (LinearMap.mulLeft 𝕜 (polyRadiusSq 𝕜 n))) :=
  disjoint_ker_map_adjoint (hermFischerForm 𝕜 n) (hermFischerForm 𝕜 n)
    (polyLaplacian 𝕜 n) (LinearMap.mulLeft 𝕜 (polyRadiusSq 𝕜 n)) _ _
    (fun v _ h => (hermFischer_self_eq_zero_iff v).mp h)
    (fun v _ w _ => hermFischer_polyRadiusSq_mul w v)

/-- `dim H_{k+2} + dim P_k = dim P_{k+2}`. -/
theorem finrank_harmonicSubmodule_add_two (hn : 0 < n) (k : ℕ) :
    finrank 𝕜 (harmonicSubmodule 𝕜 n (k + 2)) + finrank 𝕜 (homogeneousSubmodule (Fin n) 𝕜 k) =
      finrank 𝕜 (homogeneousSubmodule (Fin n) 𝕜 (k + 2)) := by
  have hinj : Function.Injective (LinearMap.mulLeft 𝕜 (polyRadiusSq 𝕜 n)) := fun _ _ h =>
    mul_left_cancel₀ (polyRadiusSq_ne_zero hn) h
  have hmap := (Submodule.equivMapOfInjective _ hinj
    (homogeneousSubmodule (Fin n) 𝕜 k)).finrank_eq
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (harmonicSubmodule 𝕜 n (k + 2))
    ((homogeneousSubmodule (Fin n) 𝕜 k).map (LinearMap.mulLeft 𝕜 (polyRadiusSq 𝕜 n)))
  rw [disjoint_iff.mp (disjoint_harmonicSubmodule_polyRadiusSq_map k), finrank_bot, add_zero,
    harmonicSubmodule_sup_polyRadiusSq_map] at h1
  omega

/-- In dimension 4, `dim H_k = (k + 1)²`. -/
theorem finrank_harmonicSubmodule_four (k : ℕ) :
    finrank 𝕜 (harmonicSubmodule 𝕜 4 k) = (k + 1) ^ 2 := by
  rcases Nat.lt_or_ge k 2 with hk | hk
  · rw [harmonicSubmodule_eq_of_lt_two hk]
    interval_cases k <;> simp [finrank_homogeneousSubmodule]
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have h := finrank_harmonicSubmodule_add_two (𝕜 := 𝕜) (n := 4) (by norm_num) j
    have h1 := finrank_homogeneousSubmodule_four (𝕜 := 𝕜) j
    have h2 := finrank_homogeneousSubmodule_four (𝕜 := 𝕜) (j + 2)
    nlinarith

/-! ### The layers `|x|^{2j}H_k` -/

/-- One step down a layer: `⟨|x|^{2(j+1)}p, |x|^{2(i+1)}h⟩ = c ⟨|x|^{2j}p, |x|^{2i}h⟩`, `h ∈ H_l`. -/
theorem hermFischer_polyRadiusSq_pow_succ_mul {l : ℕ} {h : MvPolynomial (Fin n) 𝕜}
    (hh : h ∈ harmonicSubmodule 𝕜 n l) (p : MvPolynomial (Fin n) 𝕜) (i j : ℕ) :
    hermFischer (polyRadiusSq 𝕜 n ^ (j + 1) * p) (polyRadiusSq 𝕜 n ^ (i + 1) * h) =
      ((2 * (i + 1) * (n + 2 * l + 2 * i) : ℕ) : 𝕜) *
        hermFischer (polyRadiusSq 𝕜 n ^ j * p) (polyRadiusSq 𝕜 n ^ i * h) := by
  rw [pow_succ', mul_assoc, hermFischer_polyRadiusSq_mul, polyLaplacian_polyRadiusSq_pow_mul hh,
    hermFischer_smul_right]

/-- A harmonic polynomial is orthogonal to every multiple of `|x|²`. -/
theorem hermFischer_polyRadiusSq_pow_succ_mul_harmonic {l : ℕ} {h : MvPolynomial (Fin n) 𝕜}
    (hh : h ∈ harmonicSubmodule 𝕜 n l) (p : MvPolynomial (Fin n) 𝕜) (j : ℕ) :
    hermFischer (polyRadiusSq 𝕜 n ^ (j + 1) * p) h = 0 := by
  rw [pow_succ', mul_assoc, hermFischer_polyRadiusSq_mul, (mem_harmonicSubmodule.mp hh).2,
    hermFischer_zero_right]

/-- `|x|^{2j}p ⊥ |x|^{2i}h` for `h ∈ H_l` and `j > i`. -/
theorem hermFischer_polyRadiusSq_pow_mul_eq_zero_of_lt {l : ℕ} {h : MvPolynomial (Fin n) 𝕜}
    (hh : h ∈ harmonicSubmodule 𝕜 n l) (p : MvPolynomial (Fin n) 𝕜) {i j : ℕ} (hij : i < j) :
    hermFischer (polyRadiusSq 𝕜 n ^ j * p) (polyRadiusSq 𝕜 n ^ i * h) = 0 := by
  induction i generalizing j with
  | zero =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hij
    rw [pow_zero, one_mul, show 0 + j + 1 = j + 1 by omega]
    exact hermFischer_polyRadiusSq_pow_succ_mul_harmonic hh p j
  | succ i ih =>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ j by omega)
    rw [hermFischer_polyRadiusSq_pow_succ_mul hh, ih (by omega), mul_zero]

/-- **Layers are orthogonal**: `|x|^{2j}H_k ⊥ |x|^{2i}H_l` for `i ≠ j`. -/
theorem hermFischer_polyRadiusSq_pow_mul_eq_zero {k l : ℕ} {p h : MvPolynomial (Fin n) 𝕜}
    (hp : p ∈ harmonicSubmodule 𝕜 n k) (hh : h ∈ harmonicSubmodule 𝕜 n l) {i j : ℕ}
    (hij : i ≠ j) :
    hermFischer (polyRadiusSq 𝕜 n ^ j * p) (polyRadiusSq 𝕜 n ^ i * h) = 0 := by
  rcases Nat.lt_or_gt_of_ne hij with h1 | h1
  · exact hermFischer_polyRadiusSq_pow_mul_eq_zero_of_lt hh p h1
  · rw [← hermFischer_conj, hermFischer_polyRadiusSq_pow_mul_eq_zero_of_lt hp h h1, map_zero]

/-- The constant `∏_{m<j} 2(m + 1)(n + 2l + 2m)` of `⟨|x|^{2j}p, |x|^{2j}h⟩ = c⟨p, h⟩`. -/
def layerConstant (n l j : ℕ) : ℕ := ∏ m ∈ Finset.range j, 2 * (m + 1) * (n + 2 * l + 2 * m)

theorem layerConstant_pos (hn : 0 < n) (l j : ℕ) : 0 < layerConstant n l j :=
  Finset.prod_pos fun m _ => by positivity

/-- **On one layer the form is a positive multiple** of the form on `H_l`:
`⟨|x|^{2j}p, |x|^{2j}h⟩ = c_j⟨p, h⟩`, `h ∈ H_l`. -/
theorem hermFischer_polyRadiusSq_pow_mul_self {l : ℕ} {h : MvPolynomial (Fin n) 𝕜}
    (hh : h ∈ harmonicSubmodule 𝕜 n l) (p : MvPolynomial (Fin n) 𝕜) (j : ℕ) :
    hermFischer (polyRadiusSq 𝕜 n ^ j * p) (polyRadiusSq 𝕜 n ^ j * h) =
      (layerConstant n l j : 𝕜) * hermFischer p h := by
  induction j with
  | zero => simp [layerConstant]
  | succ j ih =>
    rw [hermFischer_polyRadiusSq_pow_succ_mul hh, ih]
    simp only [layerConstant, Finset.prod_range_succ]
    push_cast
    ring

/-- **The Fischer decomposition** `P_k = ⨁_{j ≤ ⌊k/2⌋} |x|^{2j}H_{k−2j}` [BDeSKS18, §4, p. 6],
as an independent spanning family. -/
theorem homogeneous_harmonic_decomposition (k : ℕ) :
    iSupIndep (layerPiece (LinearMap.mulLeft 𝕜 (polyRadiusSq 𝕜 n))
        (fun m (_ : Fin 1) => harmonicSubmodule 𝕜 n m) k) ∧
      ⨆ i, layerPiece (LinearMap.mulLeft 𝕜 (polyRadiusSq 𝕜 n))
        (fun m (_ : Fin 1) => harmonicSubmodule 𝕜 n m) k i =
        homogeneousSubmodule (Fin n) 𝕜 k := by
  refine ⟨layerPiece_iSupIndep (hermFischerForm 𝕜 n)
      (fun v h => (hermFischer_self_eq_zero_iff v).mp h) _ (harmonicSubmodule 𝕜 n)
      (fun _ _ i j hij a ha b hb => by
        simp only [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, hermFischerForm_apply]
        exact hermFischer_polyRadiusSq_pow_mul_eq_zero ha hb hij)
      (fun l j a b hb h => by
        simp only [LinearMap.pow_mulLeft, LinearMap.mulLeft_apply, hermFischerForm_apply] at h ⊢
        rw [hermFischer_polyRadiusSq_pow_mul_self hb, h, mul_zero])
      _ (fun _ _ => le_rfl) (fun _ t t' h => absurd (Subsingleton.elim t t') h) k,
    layerPiece_iSup _ _ (fun m => homogeneousSubmodule (Fin n) 𝕜 m) (fun m => ?_)
      (fun _ _ => inf_le_left) (fun m => fun _ ⟨q, hq, h⟩ => h ▸ polyRadiusSq_mul_mem hq) k⟩
  rw [iSup_const]
  rcases Nat.lt_or_ge m 2 with hm | hm
  · exact le_sup_of_le_left (harmonicSubmodule_eq_of_lt_two hm).ge
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp only [show 2 ≤ l + 2 by omega, ite_true, show l + 2 - 2 = l by omega]
    exact (harmonicSubmodule_sup_polyRadiusSq_map l).ge

/-- The Fischer decomposition `P_k = ⨁_{j=0}^{⌊k/2⌋} |x|^{2j}H_{k−2j}`, indexed by the paper's
range. -/
theorem homogeneous_harmonic_decomposition_fin (k : ℕ) :
    iSupIndep (layerPieceFin (LinearMap.mulLeft 𝕜 (polyRadiusSq 𝕜 n))
        (fun m (_ : Fin 1) => harmonicSubmodule 𝕜 n m) k) ∧
      ⨆ i, layerPieceFin (LinearMap.mulLeft 𝕜 (polyRadiusSq 𝕜 n))
        (fun m (_ : Fin 1) => harmonicSubmodule 𝕜 n m) k i =
        homogeneousSubmodule (Fin n) 𝕜 k :=
  ⟨layerPieceFin_iSupIndep (homogeneous_harmonic_decomposition k).1,
    (layerPieceFin_iSup _ _ k).trans (homogeneous_harmonic_decomposition k).2⟩

/-- **The Fischer expansion exists**: every `p ∈ P_d` is `∑_{j ≤ ⌊d/2⌋} |x|^{2j}H_j` with
`H_j ∈ H_{d−2j}`, by induction on `d` from `P_{d} = H_{d} + |x|²P_{d−2}`. -/
theorem exists_harmonic_expansion {d : ℕ} {p : MvPolynomial (Fin n) 𝕜}
    (hp : p ∈ homogeneousSubmodule (Fin n) 𝕜 d) :
    ∃ H : ℕ → MvPolynomial (Fin n) 𝕜,
      (∀ j ∈ Finset.range (d / 2 + 1), H j ∈ harmonicSubmodule 𝕜 n (d - 2 * j)) ∧
        p = ∑ j ∈ Finset.range (d / 2 + 1), polyRadiusSq 𝕜 n ^ j * H j := by
  induction d using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    rcases Nat.lt_or_ge d 2 with hd | hd
    · refine ⟨fun j => if j = 0 then p else 0, fun j _ => ?_, ?_⟩
      · dsimp only
        split_ifs with hj
        · subst hj
          simpa [harmonicSubmodule_eq_of_lt_two hd] using hp
        · exact zero_mem _
      · rw [show d / 2 = 0 by omega]
        simp
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
      rw [← harmonicSubmodule_sup_polyRadiusSq_map k, Submodule.mem_sup] at hp
      obtain ⟨h, hh, _, ⟨q, hq, rfl⟩, rfl⟩ := hp
      obtain ⟨H, hH, rfl⟩ := ih k (by omega) hq
      refine ⟨fun j => if j = 0 then h else H (j - 1), fun j hj => ?_, ?_⟩
      · rcases j with _ | j
        · simpa using hh
        · have := hH j (Finset.mem_range.mpr (by simp only [Finset.mem_range] at hj; omega))
          simpa [show k + 2 - 2 * (j + 1) = k - 2 * j by omega] using this
      · rw [LinearMap.mulLeft_apply, Finset.mul_sum,
          show (k + 2) / 2 + 1 = (k / 2 + 1) + 1 by omega, Finset.sum_range_succ' _ (k / 2 + 1)]
        simp [pow_succ', mul_assoc, add_comm]

/-- **The Fischer expansion is unique** for `0 < n`: two expansions
`∑ |x|^{2j}H_j = ∑ |x|^{2j}H'_j`, `H_j, H'_j ∈ H_{d−2j}`, agree term by term, the layers being
orthogonal with positive layer constants. -/
theorem harmonic_expansion_unique (hn : 0 < n) {d : ℕ} {H H' : ℕ → MvPolynomial (Fin n) 𝕜}
    (hH : ∀ j ∈ Finset.range (d / 2 + 1), H j ∈ harmonicSubmodule 𝕜 n (d - 2 * j))
    (hH' : ∀ j ∈ Finset.range (d / 2 + 1), H' j ∈ harmonicSubmodule 𝕜 n (d - 2 * j))
    (heq : ∑ j ∈ Finset.range (d / 2 + 1), polyRadiusSq 𝕜 n ^ j * H j =
      ∑ j ∈ Finset.range (d / 2 + 1), polyRadiusSq 𝕜 n ^ j * H' j) :
    ∀ j ∈ Finset.range (d / 2 + 1), H j = H' j := by
  set D : ℕ → MvPolynomial (Fin n) 𝕜 := fun j => H j - H' j
  have hD : ∀ j ∈ Finset.range (d / 2 + 1), D j ∈ harmonicSubmodule 𝕜 n (d - 2 * j) :=
    fun j hj => sub_mem (hH j hj) (hH' j hj)
  have h0 : ∑ j ∈ Finset.range (d / 2 + 1), polyRadiusSq 𝕜 n ^ j * D j = 0 := by
    simp only [D, mul_sub, Finset.sum_sub_distrib, heq, sub_self]
  intro i hi
  have hi' : hermFischer (polyRadiusSq 𝕜 n ^ i * D i)
      (∑ j ∈ Finset.range (d / 2 + 1), polyRadiusSq 𝕜 n ^ j * D j) =
        (layerConstant n (d - 2 * i) i : 𝕜) * hermFischer (D i) (D i) := by
    rw [hermFischer_sum_right, Finset.sum_eq_single i]
    · exact hermFischer_polyRadiusSq_pow_mul_self (hD i hi) _ i
    · exact fun j hj hji => hermFischer_polyRadiusSq_pow_mul_eq_zero (hD i hi) (hD j hj) hji
    · exact fun h => absurd hi h
  rw [h0, hermFischer_zero_right] at hi'
  have hc : (layerConstant n (d - 2 * i) i : 𝕜) ≠ 0 := by
    exact_mod_cast (layerConstant_pos hn _ _).ne'
  exact sub_eq_zero.mp ((hermFischer_self_eq_zero_iff _).mp
    ((mul_eq_zero.mp hi'.symm).resolve_left hc))

end RCLike

end ClassicalAnalysis
