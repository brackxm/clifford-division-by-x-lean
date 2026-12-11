/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.DistributionTheory.EuclideanOpens
public import ClassicalAnalysis.Sphere.SphereIntegralRadialTaylor

/-!
# Signumdistributions

[Bra19, §§1, 3, 6; Bra24b, §1] (plan item 10, `F5`). A test function in spherical coordinates,
`φ̃(r, ω) = φ(rω)`, is even in `(r, ω)` and its radial derivatives at `r = 0` are homogeneous
polynomials in `ω` [Bra19, Lemma 1, after Helgason]; multiplying by the signum `ω = x/|x|` gives the
odd vector-valued functions `ωφ` of `Ω(ℝ^m; ℝ^m)`, and a **signumdistribution** is a functional on
`Ω` [Bra19, §3; Bra24b, Definition 1]. To a distribution `T` belongs the signumdistribution
`T^∨ = ωT`, `⟨T^∨, ωφ⟩ = −⟨T, φ⟩` (`ω² = −1`), and back `⟨U^∧, φ⟩ = −⟨U, ωφ⟩`:

* `sphericalTest_even`, `exists_isHomogeneous_iteratedDeriv_sphericalTest` — **[Bra19, Lemma 1], the
  direction from `D(ℝ^m)` to `V`**: `φ(rω)` is even in `(r, ω)`, and `∂_rⁿ φ(rω)|_{r=0}` is a
  homogeneous polynomial of degree `n` in `(ω₁, …, ω_m)`, namely `Dⁿφ(0)(ω, …, ω)`;
* `unitDirection`, `signumMul`, `signumMul_injective` — `ω(x) = x/|x|` and `ωφ`; **`φ ↦ ωφ` is
  one-to-one** on continuous functions, `m ≥ 1`, which is [Bra19, §3] "by definition there is a
  one-to-one correspondence between `D(ℝ^m)` and `Ω(ℝ^m; ℝ^m)`";
* `signumLinear`, `signumTestSpace`, `signumEquiv` — `Ω` as the image of the test functions, and
  `D(ℝ^m) ≃ Ω`;
* `SignumDistribution`, `toSignum`, `ofSignum` — functionals on `Ω`, `T ↦ T^∨` and `U ↦ U^∧`;
  `toSignum_apply`, `ofSignum_apply` — **(6)–(7)** of [Bra19, §3];
* `eq_toSignum_of_forall`, `ofSignum_toSignum`, `toSignum_ofSignum` — **[Bra19, Proposition 1]**,
  the uniqueness of `T^∨`, and `T^{∨∧} = T`, `U^{∧∨} = U`;
* `toSignum_delta_apply` — **[Bra19, Example 1]**, `⟨δ^∨, ωφ⟩ = −φ(0)`.

## Deviations from the source

The source equips `Ω` with the topology of `D(ℝ × S^{m−1}; ℝ^m)` through `V` and Lemma 1, and calls
the bounded linear functionals on it signumdistributions; the converse direction of Lemma 1, from
`V` to `D(ℝ^m)`, is a theorem of Helgason's the source cites. Here signumdistributions are the linear
functionals on `Ω`, without a topology: the correspondences `∨`, `∧` and Proposition 1 are statements
about linear functionals, and the continuity of `T^∨` is that of `T` transported along
`signumEquiv`. Distributions are real-valued, as the source's scalar-valued `T`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped ContDiff Distributions

namespace ClassicalAnalysis

variable {m : ℕ}

/-! ## [Bra19, Lemma 1], from `D(ℝ^m)` to `V` -/

/-- **`φ(rω)` is even** in `(r, ω)`: `φ((−r)(−ω)) = φ(rω)`. -/
theorem sphericalTest_even (φ : EuclideanPoint m → ℝ) (r : ℝ) (v : EuclideanPoint m) :
    φ ((-r) • (-v)) = φ (r • v) := by
  rw [neg_smul_neg]

/-- **The radial derivatives at `0` are homogeneous polynomials** [Bra19, Lemma 1]:
`∂_rⁿ φ(rv)|_{r=0} = P(v)` with `P` homogeneous of degree `n`, `P(v) = Dⁿφ(0)(v, …, v)`. -/
theorem exists_isHomogeneous_iteratedDeriv_sphericalTest {φ : EuclideanPoint m → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (n : ℕ) :
    ∃ P : MvPolynomial (Fin m) ℝ, P.IsHomogeneous n ∧
      ∀ v : EuclideanPoint m, iteratedDeriv n (fun s : ℝ => φ (s • v)) 0 = MvPolynomial.eval v P := by
  classical
  set L := iteratedFDeriv ℝ n φ (0 : EuclideanPoint m) with hL
  refine ⟨∑ r : Fin n → Fin m, MvPolynomial.C (L fun k => Pi.single (r k) 1) *
      ∏ k, MvPolynomial.X (r k), ?_, fun v => ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun r _ => ?_
    have h := MvPolynomial.IsHomogeneous.prod Finset.univ (fun k => MvPolynomial.X (R := ℝ) (r k))
      (fun _ => 1) (fun k _ => MvPolynomial.isHomogeneous_X ℝ (r k))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
    exact h.C_mul _
  · rw [iteratedDeriv_comp_smul_eq hφ, zero_smul, ← hL]
    have hv : (fun _ : Fin n => v) = fun _ => ∑ j, v j • (Pi.single j 1 : EuclideanPoint m) := by
      funext _
      ext i
      simp [Pi.single_apply]
    rw [hv, L.map_sum]
    simp only [map_sum, map_mul, MvPolynomial.eval_C,
      map_prod, MvPolynomial.eval_X]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [L.map_smul_univ (fun k => v (r k)) (fun k => Pi.single (r k) 1), smul_eq_mul, mul_comm]

/-! ## The signum and the space `Ω` -/

/-- The signum `ω(x) = x/|x|`, `0` at the origin. -/
def unitDirection (x : EuclideanPoint m) : EuclideanPoint m :=
  (euclideanNorm x)⁻¹ • x

/-- `ωφ`, the vector-valued function `x ↦ φ(x) x/|x|`. -/
def signumMul (φ : EuclideanPoint m → ℝ) (x : EuclideanPoint m) : EuclideanPoint m :=
  φ x • unitDirection x

theorem unitDirection_ne_zero {x : EuclideanPoint m} (hx : x ≠ 0) : unitDirection x ≠ 0 := by
  have hn : euclideanNorm x ≠ 0 := by
    intro h
    apply hx
    have := sq_euclideanNorm x
    rw [h, zero_pow two_ne_zero] at this
    ext i
    have hi := Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j))
      (Finset.mem_univ i)
    have : x i ^ 2 = 0 := le_antisymm (by unfold euclideanNormSq at this; linarith)
      (sq_nonneg _)
    simpa using this
  exact smul_ne_zero (inv_ne_zero hn) hx

/-- **`φ ↦ ωφ` is one-to-one** on continuous functions, `m ≥ 1`: off the origin `ω ≠ 0`, and the
origin is not isolated. -/
theorem signumMul_injective (hm : 0 < m) {φ₁ φ₂ : EuclideanPoint m → ℝ} (h₁ : Continuous φ₁)
    (h₂ : Continuous φ₂) (h : signumMul φ₁ = signumMul φ₂) : φ₁ = φ₂ := by
  have : Nontrivial (EuclideanPoint m) := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    infer_instance
  have hoff : EqOn φ₁ φ₂ ({0}ᶜ : Set (EuclideanPoint m)) := fun x hx => by
    have := congrFun h x
    exact smul_left_injective ℝ (unitDirection_ne_zero hx) this
  exact h₁.ext_on (dense_compl_singleton 0) h₂ hoff

/-- `φ ↦ ωφ` on test functions. -/
def signumLinear (m : ℕ) :
    𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] (EuclideanPoint m → EuclideanPoint m) where
  toFun φ := signumMul φ
  map_add' φ ψ := by funext x; simp [signumMul, add_smul]
  map_smul' c φ := by funext x; simp [signumMul, smul_smul]

/-- **The space `Ω(ℝ^m; ℝ^m) = {ωφ : φ ∈ D(ℝ^m)}`**. -/
def signumTestSpace (m : ℕ) : Submodule ℝ (EuclideanPoint m → EuclideanPoint m) :=
  LinearMap.range (signumLinear m)

theorem signumLinear_injective (hm : 0 < m) : Function.Injective (signumLinear m) := fun φ ψ h =>
  TestFunction.ext fun x => congrFun (signumMul_injective hm φ.continuous ψ.continuous h) x

/-- **`D(ℝ^m) ≃ Ω(ℝ^m; ℝ^m)`**, `φ ↦ ωφ`. -/
def signumEquiv (hm : 0 < m) : 𝓓(euclideanOpens m, ℝ) ≃ₗ[ℝ] signumTestSpace m :=
  LinearEquiv.ofInjective (signumLinear m) (signumLinear_injective hm)

theorem signumEquiv_apply (hm : 0 < m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    ((signumEquiv hm φ : signumTestSpace m) : EuclideanPoint m → EuclideanPoint m) = signumMul φ :=
  rfl

/-! ## Signumdistributions -/

variable (m) in
/-- **A signumdistribution**: a linear functional on `Ω(ℝ^m; ℝ^m)` [Bra19, §3; Bra24b, Definition 1]. -/
abbrev SignumDistribution := signumTestSpace m →ₗ[ℝ] ℝ

/-- **The signumdistribution `T^∨ = ωT` associated to `T`** [Bra19, §3, (6); Definition 2]:
`⟨T^∨, ωφ⟩ = −⟨T, φ⟩`. -/
def toSignum (hm : 0 < m) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) : SignumDistribution m :=
  -(T ∘ₗ (signumEquiv hm).symm.toLinearMap)

/-- **The distribution `U^∧ = −ωU` associated to a signumdistribution** [Bra19, §3, (7)]:
`⟨U^∧, φ⟩ = −⟨U, ωφ⟩`. -/
def ofSignum (hm : 0 < m) (U : SignumDistribution m) : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ :=
  -(U ∘ₗ (signumEquiv hm).toLinearMap)

theorem toSignum_apply (hm : 0 < m) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ)
    (φ : 𝓓(euclideanOpens m, ℝ)) : toSignum hm T (signumEquiv hm φ) = -T φ := by
  simp [toSignum]

theorem ofSignum_apply (hm : 0 < m) (U : SignumDistribution m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    ofSignum hm U φ = -U (signumEquiv hm φ) := rfl

/-- **[Bra19, Proposition 1]: `T^∨` is uniquely determined** by `⟨T^∨, ωφ⟩ = −⟨T, φ⟩`. -/
theorem eq_toSignum_of_forall (hm : 0 < m) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ)
    {U : SignumDistribution m} (hU : ∀ φ, U (signumEquiv hm φ) = -T φ) : U = toSignum hm T := by
  ext ψ
  obtain ⟨φ, rfl⟩ := (signumEquiv hm).surjective ψ
  rw [hU, toSignum_apply]

/-- **`T^{∨∧} = T`** [Bra19, §3]. -/
theorem ofSignum_toSignum (hm : 0 < m) (T : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ) :
    ofSignum hm (toSignum hm T) = T := by
  ext φ
  rw [ofSignum_apply, toSignum_apply, neg_neg]

/-- **`U^{∧∨} = U`** [Bra19, §3]. -/
theorem toSignum_ofSignum (hm : 0 < m) (U : SignumDistribution m) :
    toSignum hm (ofSignum hm U) = U := by
  refine (eq_toSignum_of_forall hm _ fun φ => ?_).symm
  rw [ofSignum_apply, neg_neg]

/-- The evaluation at the origin, `δ`, on test functions. -/
def deltaLinear (m : ℕ) : 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ℝ where
  toFun φ := φ 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **[Bra19, Example 1], `⟨δ^∨, ωφ⟩ = −φ(0)`**. -/
theorem toSignum_delta_apply (hm : 0 < m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    toSignum hm (deltaLinear m) (signumEquiv hm φ) = -φ 0 :=
  toSignum_apply hm _ φ

end ClassicalAnalysis
