/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# The Fischer forms on polynomials

On `𝕜[x₁, …, xₙ]` the monomials `x^α` are declared orthogonal with `(x^α, x^α) = α!`
[BDeSKS18, §3.3, p. 5]; this is the paper's "alternative definition" of the Fischer inner product
`(p, q) = [p(∂)q]_{x=0}`.  Two forms are built on these weights, both through
`weightedFischer f p q = ∑_α α! f(p_α) q_α` for a ring endomorphism `f` of `𝕜`:

* `bilinFischer` (`f = id`, any commutative semiring `𝕜`): the bilinear form of the paper,
  `(p, q) = ∑ α! p_α q_α`;
* `hermFischer` (`f = conj`, `𝕜 = ℝ` or `ℂ` through `RCLike`): the Hermitian form
  `⟨p, q⟩ = ∑ α! \bar p_α q_α`, positive definite (`hermFischer_self_eq_zero_iff`), which the
  orthogonality arguments use.  Over `ℝ` the two coincide (`hermFischer_eq_bilinFischer`).

For both, multiplication by `xᵢ` is adjoint to `∂ᵢ` (`weightedFischer_X_mul`), the paper's
"immediate corollary" `(xₐp, q) = (p, ∂ₐq)`.  Polynomials of different degrees are orthogonal
(`weightedFischer_eq_zero_of_isHomogeneous`).

The real Fischer form `ClassicalAnalysis.fischerInner` of `CliffordAnalysis/Scalar/FischerInner.lean`
is `bilinFischer` over `ℝ` (`ClassicalAnalysis.fischerInner_eq_bilinFischer`).

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MvPolynomial

namespace ClassicalAnalysis

variable {𝕜 : Type*} {n : ℕ}

/-- The Fischer weight `α! = ∏ᵢ αᵢ!` of a multi-index, as a natural number. -/
def fischerFactorial (α : Fin n →₀ ℕ) : ℕ :=
  α.prod fun _ k => k.factorial

theorem fischerFactorial_pos (α : Fin n →₀ ℕ) : 0 < fischerFactorial α :=
  Finset.prod_pos fun i _ => Nat.factorial_pos (α i)

theorem fischerFactorial_eq_prod {β : Fin n →₀ ℕ} {s : Finset (Fin n)} (hβ : β.support ⊆ s) :
    fischerFactorial β = ∏ j ∈ s, (β j).factorial :=
  Finsupp.prod_of_support_subset β hβ _ (fun j _ => by simp)

/-- Raising one exponent by one multiplies the weight by that exponent's successor. -/
theorem fischerFactorial_add_single (α : Fin n →₀ ℕ) (i : Fin n) :
    fischerFactorial (α + Finsupp.single i 1) = (α i + 1) * fischerFactorial α := by
  classical
  have hsub₁ : (α + Finsupp.single i 1).support ⊆ insert i α.support := by
    intro j hj
    rcases Finset.mem_union.mp (Finsupp.support_add hj) with h | h
    · exact Finset.mem_insert_of_mem h
    · have hji : j = i := by simpa using Finsupp.support_single_subset h
      exact hji ▸ Finset.mem_insert_self i α.support
  have hsub₂ : α.support ⊆ insert i α.support := Finset.subset_insert _ _
  rw [fischerFactorial_eq_prod hsub₁, fischerFactorial_eq_prod hsub₂,
    ← Finset.mul_prod_erase _ _ (Finset.mem_insert_self i α.support),
    ← Finset.mul_prod_erase (a := i) (f := fun j => (α j).factorial)
      _ (Finset.mem_insert_self i α.support), ← mul_assoc]
  congr 1
  · simp [Nat.factorial_succ]
  · refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [hji]

/-- **`∂ᵢ` lowers the degree by one**: `(∂ᵢ p)_d = ∂ᵢ (p_{d+1})`, over any commutative semiring
and any set of variables. -/
theorem homogeneousComponent_pderiv {R σ : Type*} [CommSemiring R] (i : σ) (d : ℕ)
    (p : MvPolynomial σ R) :
    homogeneousComponent d (pderiv i p) = pderiv i (homogeneousComponent (d + 1) p) := by
  classical
  ext α
  simp only [coeff_pderiv, coeff_homogeneousComponent, map_add, Finsupp.degree_single,
    add_left_inj]
  split_ifs <;> simp

section CommSemiring

variable [CommSemiring 𝕜]

/-- The weighted Fischer sum `∑_α α! f(p_α) q_α`. -/
def weightedFischer (f : 𝕜 →+* 𝕜) (p q : MvPolynomial (Fin n) 𝕜) : 𝕜 :=
  ∑ α ∈ p.support, (fischerFactorial α : 𝕜) * f (p.coeff α) * q.coeff α

theorem weightedFischer_eq_sum (f : 𝕜 →+* 𝕜) {p : MvPolynomial (Fin n) 𝕜}
    {s : Finset (Fin n →₀ ℕ)} (hp : p.support ⊆ s) (q : MvPolynomial (Fin n) 𝕜) :
    weightedFischer f p q = ∑ α ∈ s, (fischerFactorial α : 𝕜) * f (p.coeff α) * q.coeff α := by
  refine Finset.sum_subset hp fun α _ hα => ?_
  rw [MvPolynomial.notMem_support_iff.mp hα]
  simp

theorem weightedFischer_add_left (f : 𝕜 →+* 𝕜) (p₁ p₂ q : MvPolynomial (Fin n) 𝕜) :
    weightedFischer f (p₁ + p₂) q = weightedFischer f p₁ q + weightedFischer f p₂ q := by
  classical
  rw [weightedFischer_eq_sum f (s := p₁.support ∪ p₂.support) MvPolynomial.support_add,
    weightedFischer_eq_sum f (s := p₁.support ∪ p₂.support) Finset.subset_union_left,
    weightedFischer_eq_sum f (s := p₁.support ∪ p₂.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [show (p₁ + p₂).coeff α = p₁.coeff α + p₂.coeff α from by simp, map_add]
  ring

theorem weightedFischer_add_right (f : 𝕜 →+* 𝕜) (p q₁ q₂ : MvPolynomial (Fin n) 𝕜) :
    weightedFischer f p (q₁ + q₂) = weightedFischer f p q₁ + weightedFischer f p q₂ := by
  unfold weightedFischer
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => by
    rw [show (q₁ + q₂).coeff α = q₁.coeff α + q₂.coeff α from by simp]
    ring

theorem weightedFischer_smul_left (f : 𝕜 →+* 𝕜) (c : 𝕜) (p q : MvPolynomial (Fin n) 𝕜) :
    weightedFischer f (c • p) q = f c * weightedFischer f p q := by
  classical
  rw [weightedFischer_eq_sum f (s := p.support) MvPolynomial.support_smul,
    weightedFischer_eq_sum f (s := p.support) le_rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [coeff_smul, smul_eq_mul, map_mul]
  ring

theorem weightedFischer_smul_right (f : 𝕜 →+* 𝕜) (c : 𝕜) (p q : MvPolynomial (Fin n) 𝕜) :
    weightedFischer f p (c • q) = c * weightedFischer f p q := by
  simp only [weightedFischer, coeff_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => by ring

@[simp] theorem weightedFischer_zero_left (f : 𝕜 →+* 𝕜) (q : MvPolynomial (Fin n) 𝕜) :
    weightedFischer f 0 q = 0 := by
  simp [weightedFischer]

@[simp] theorem weightedFischer_zero_right (f : 𝕜 →+* 𝕜) (p : MvPolynomial (Fin n) 𝕜) :
    weightedFischer f p 0 = 0 := by
  simp [weightedFischer]

theorem weightedFischer_sum_left (f : 𝕜 →+* 𝕜) {ι : Type*} (s : Finset ι)
    (g : ι → MvPolynomial (Fin n) 𝕜) (q : MvPolynomial (Fin n) 𝕜) :
    weightedFischer f (∑ i ∈ s, g i) q = ∑ i ∈ s, weightedFischer f (g i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, weightedFischer_add_left, ih]

theorem weightedFischer_sum_right (f : 𝕜 →+* 𝕜) {ι : Type*} (s : Finset ι)
    (p : MvPolynomial (Fin n) 𝕜) (g : ι → MvPolynomial (Fin n) 𝕜) :
    weightedFischer f p (∑ i ∈ s, g i) = ∑ i ∈ s, weightedFischer f p (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, weightedFischer_add_right, ih]

/-- **`xᵢ` is adjoint to `∂ᵢ`** for every weighted Fischer form. -/
theorem weightedFischer_X_mul (f : 𝕜 →+* 𝕜) (i : Fin n) (p q : MvPolynomial (Fin n) 𝕜) :
    weightedFischer f (X i * p) q = weightedFischer f p (pderiv i q) := by
  classical
  rw [mul_comm, weightedFischer_eq_sum f
      (s := p.support.map (addRightEmbedding (Finsupp.single i 1)))
      (le_of_eq (MvPolynomial.support_mul_X i p)),
    weightedFischer_eq_sum f (s := p.support) le_rfl, Finset.sum_map]
  refine Finset.sum_congr rfl fun β _ => ?_
  have hemb : (addRightEmbedding (Finsupp.single i 1)) β = β + Finsupp.single i 1 := rfl
  rw [hemb, MvPolynomial.coeff_mul_X β i p, fischerFactorial_add_single,
    MvPolynomial.coeff_pderiv]
  push_cast
  ring

/-- Homogeneous polynomials of different degrees are orthogonal. -/
theorem weightedFischer_eq_zero_of_isHomogeneous (f : 𝕜 →+* 𝕜) {p q : MvPolynomial (Fin n) 𝕜}
    {k l : ℕ} (hp : p.IsHomogeneous k) (hq : q.IsHomogeneous l) (hkl : k ≠ l) :
    weightedFischer f p q = 0 := by
  refine Finset.sum_eq_zero fun α hα => ?_
  have hk := hp (MvPolynomial.mem_support_iff.mp hα)
  have hq0 : q.coeff α = 0 := by
    by_contra h
    exact hkl (hk.symm.trans (hq h))
  rw [hq0, mul_zero]

/-- The paper's bilinear **Fischer inner product** `(p, q) = ∑_α α! p_α q_α`
[BDeSKS18, §3.3, p. 5]. -/
def bilinFischer (p q : MvPolynomial (Fin n) 𝕜) : 𝕜 :=
  weightedFischer (RingHom.id 𝕜) p q

@[simp] theorem bilinFischer_add_left (p₁ p₂ q : MvPolynomial (Fin n) 𝕜) :
    bilinFischer (p₁ + p₂) q = bilinFischer p₁ q + bilinFischer p₂ q :=
  weightedFischer_add_left _ _ _ _

@[simp] theorem bilinFischer_add_right (p q₁ q₂ : MvPolynomial (Fin n) 𝕜) :
    bilinFischer p (q₁ + q₂) = bilinFischer p q₁ + bilinFischer p q₂ :=
  weightedFischer_add_right _ _ _ _

@[simp] theorem bilinFischer_smul_left (c : 𝕜) (p q : MvPolynomial (Fin n) 𝕜) :
    bilinFischer (c • p) q = c * bilinFischer p q :=
  weightedFischer_smul_left _ _ _ _

@[simp] theorem bilinFischer_smul_right (c : 𝕜) (p q : MvPolynomial (Fin n) 𝕜) :
    bilinFischer p (c • q) = c * bilinFischer p q :=
  weightedFischer_smul_right _ _ _ _

@[simp] theorem bilinFischer_zero_left (q : MvPolynomial (Fin n) 𝕜) : bilinFischer 0 q = 0 :=
  weightedFischer_zero_left _ _

@[simp] theorem bilinFischer_zero_right (p : MvPolynomial (Fin n) 𝕜) : bilinFischer p 0 = 0 :=
  weightedFischer_zero_right _ _

/-- The bilinear form is symmetric. -/
theorem bilinFischer_comm (p q : MvPolynomial (Fin n) 𝕜) : bilinFischer p q = bilinFischer q p := by
  classical
  unfold bilinFischer
  rw [weightedFischer_eq_sum _ (s := p.support ∪ q.support) Finset.subset_union_left,
    weightedFischer_eq_sum _ (s := p.support ∪ q.support) Finset.subset_union_right]
  exact Finset.sum_congr rfl fun α _ => by simp only [RingHom.id_apply]; ring

end CommSemiring

section CommRing

variable [CommRing 𝕜]

@[simp] theorem bilinFischer_neg_left (p q : MvPolynomial (Fin n) 𝕜) :
    bilinFischer (-p) q = -bilinFischer p q := by
  rw [← neg_one_smul 𝕜 p, bilinFischer_smul_left]
  simp

@[simp] theorem bilinFischer_neg_right (p q : MvPolynomial (Fin n) 𝕜) :
    bilinFischer p (-q) = -bilinFischer p q := by
  rw [← neg_one_smul 𝕜 q, bilinFischer_smul_right]
  simp

end CommRing

section RCLike

variable [RCLike 𝕜]

/-- The Hermitian Fischer form `⟨p, q⟩ = ∑_α α! \bar p_α q_α`. -/
def hermFischer (p q : MvPolynomial (Fin n) 𝕜) : 𝕜 :=
  weightedFischer (starRingEnd 𝕜) p q

variable (𝕜 n) in
/-- The Hermitian Fischer form, bundled as a sesquilinear form. -/
def hermFischerForm : MvPolynomial (Fin n) 𝕜 →ₗ⋆[𝕜] MvPolynomial (Fin n) 𝕜 →ₗ[𝕜] 𝕜 :=
  LinearMap.mk₂'ₛₗ (starRingEnd 𝕜) (RingHom.id 𝕜) hermFischer
    (weightedFischer_add_left _) (weightedFischer_smul_left _)
    (weightedFischer_add_right _) (weightedFischer_smul_right _)

@[simp] theorem hermFischerForm_apply (p q : MvPolynomial (Fin n) 𝕜) :
    hermFischerForm 𝕜 n p q = hermFischer p q := rfl

/-- Over `ℝ` the Hermitian form is the bilinear one. -/
theorem hermFischer_eq_bilinFischer (p q : MvPolynomial (Fin n) ℝ) :
    hermFischer p q = bilinFischer p q := rfl

/-- The Hermitian form is conjugate symmetric. -/
theorem hermFischer_conj (p q : MvPolynomial (Fin n) 𝕜) :
    starRingEnd 𝕜 (hermFischer p q) = hermFischer q p := by
  classical
  unfold hermFischer
  rw [weightedFischer_eq_sum _ (s := p.support ∪ q.support) Finset.subset_union_left,
    weightedFischer_eq_sum _ (s := p.support ∪ q.support) Finset.subset_union_right, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [map_mul, RCLike.conj_conj, map_natCast]
  ring

/-- The Hermitian form is real and nonnegative on the diagonal. -/
theorem hermFischer_self_eq_ofReal (p : MvPolynomial (Fin n) 𝕜) :
    hermFischer p p =
      ((∑ β ∈ p.support, (fischerFactorial β : ℝ) * ‖p.coeff β‖ ^ 2 : ℝ) : 𝕜) := by
  unfold hermFischer weightedFischer
  push_cast
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [mul_assoc, RCLike.conj_mul]

theorem hermFischer_self_nonneg (p : MvPolynomial (Fin n) 𝕜) :
    0 ≤ ∑ β ∈ p.support, (fischerFactorial β : ℝ) * ‖p.coeff β‖ ^ 2 :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- The Hermitian form is positive definite. -/
theorem hermFischer_self_eq_zero_iff (p : MvPolynomial (Fin n) 𝕜) :
    hermFischer p p = 0 ↔ p = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, hermFischer]⟩
  by_contra hp
  obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.mp hp
  rw [hermFischer_self_eq_ofReal, RCLike.ofReal_eq_zero] at h
  have hnn : ∀ β ∈ p.support, 0 ≤ (fischerFactorial β : ℝ) * ‖p.coeff β‖ ^ 2 :=
    fun β _ => by positivity
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h α (MvPolynomial.mem_support_iff.mpr hα)
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact (fischerFactorial_pos α).ne' (by exact_mod_cast h1)
  · exact hα (norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h1))

theorem eq_zero_of_sum_hermFischer_self {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin n) 𝕜) (h : ∑ i ∈ s, hermFischer (f i) (f i) = 0) :
    ∀ i ∈ s, f i = 0 := by
  simp_rw [hermFischer_self_eq_ofReal] at h
  rw [← RCLike.ofReal_sum, RCLike.ofReal_eq_zero] at h
  intro i hi
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hermFischer_self_nonneg (f j)).mp h i hi
  rw [← hermFischer_self_eq_zero_iff, hermFischer_self_eq_ofReal, h0, RCLike.ofReal_zero]

/-! ### Rewriting lemmas -/

@[simp] theorem hermFischer_add_left (p₁ p₂ q : MvPolynomial (Fin n) 𝕜) :
    hermFischer (p₁ + p₂) q = hermFischer p₁ q + hermFischer p₂ q :=
  weightedFischer_add_left _ _ _ _

@[simp] theorem hermFischer_add_right (p q₁ q₂ : MvPolynomial (Fin n) 𝕜) :
    hermFischer p (q₁ + q₂) = hermFischer p q₁ + hermFischer p q₂ :=
  weightedFischer_add_right _ _ _ _

@[simp] theorem hermFischer_smul_left (c : 𝕜) (p q : MvPolynomial (Fin n) 𝕜) :
    hermFischer (c • p) q = starRingEnd 𝕜 c * hermFischer p q :=
  weightedFischer_smul_left _ _ _ _

@[simp] theorem hermFischer_smul_right (c : 𝕜) (p q : MvPolynomial (Fin n) 𝕜) :
    hermFischer p (c • q) = c * hermFischer p q :=
  weightedFischer_smul_right _ _ _ _

@[simp] theorem hermFischer_neg_left (p q : MvPolynomial (Fin n) 𝕜) :
    hermFischer (-p) q = -hermFischer p q := by
  rw [← neg_one_smul 𝕜 p, hermFischer_smul_left]
  simp

@[simp] theorem hermFischer_neg_right (p q : MvPolynomial (Fin n) 𝕜) :
    hermFischer p (-q) = -hermFischer p q := by
  rw [← neg_one_smul 𝕜 q, hermFischer_smul_right]
  simp

@[simp] theorem hermFischer_zero_left (q : MvPolynomial (Fin n) 𝕜) : hermFischer 0 q = 0 :=
  weightedFischer_zero_left _ _

@[simp] theorem hermFischer_zero_right (p : MvPolynomial (Fin n) 𝕜) : hermFischer p 0 = 0 :=
  weightedFischer_zero_right _ _

end RCLike

end ClassicalAnalysis
