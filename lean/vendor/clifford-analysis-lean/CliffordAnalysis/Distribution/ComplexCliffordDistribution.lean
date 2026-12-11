/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.RadialDeltaRelations
public import CliffordAnalysis.Distribution.Basic
public import CliffordAnalysis.Spherical.Spin.Rotation

/-!
# Distributions with values in the complex Clifford algebra, and the cartesian operators

[Bra24a, §§2–3]. The distributions of [Bra24a] take values in the complexified Clifford algebra
`ℂ ⊗ ℝ_{0,m}` (the parameter `λ` of `T_λ`, `U_λ` is complex): here `ComplexClifford m`, the
Clifford algebra over `ℂ` of `Q(z) = −∑ zⱼ²` with generators `eⱼ`, `eⱼ² = −1`,
`eⱼeₖ = −eₖeⱼ` (`cliffordE`, `cliffordE_mul_self`, `cliffordE_mul_comm_of_ne`). A distribution is
a real-linear functional `CliffordDist m` on the real test functions `𝓓(ℝ^m)`, without topology
(as in `ClassicalAnalysis/RadialDistribution/RadialDeltaRelations.lean`); Clifford constants act from the left and from
the right (`lmulD`, `rmulD`), `ℂ` acts by scalars.

* `coordMulD`, `coordDerivD` — `xⱼT` and `∂ⱼT`, `⟨xⱼT, φ⟩ = ⟨T, xⱼφ⟩`, `⟨∂ⱼT, φ⟩ = −⟨T, ∂ⱼφ⟩`;
  `coordMulD_coordDerivD` — `xₖ∂ⱼ = ∂ⱼxₖ − δⱼₖ`;
* `vecMulD`, `diracD`, `eulerD`, `gammaD`, `lapD`, `normSqMulD` — the cartesian operators
  `x = ∑ eⱼxⱼ`, `∂ = ∑ eⱼ∂ⱼ`, `E = ∑ xⱼ∂ⱼ`, `Γ = −∑_{j<k} eⱼeₖ(xⱼ∂ₖ − xₖ∂ⱼ)`, `Δ = ∑ ∂ⱼ²`,
  `r² = ∑ xⱼ²`; `rightVecMulD`, `rightDiracD` — `Tx`, `T∂`;
* `vecMulD_diracD` — **[Bra24a, (2)]**: `x∂ = −E − Γ`; `vecMulD_diracD_add` —
  `{x, ∂} = x∂ + ∂x = −2E − m`; `diracD_vecMulD` — `∂x = −E + Γ − m`;
  `vecMulD_vecMulD` — `x² = −r²`; `diracD_diracD` — `∂² = −Δ`; `eulerD_diracD` — `E∂ = ∂E − ∂`;
  `eulerD_vecMulD` — `Ex = xE + x`;
* `deltaD` — `δ`, and `diracDeltaPow k` — `∂ᵏδ`, with `vecMulD_deltaD` (`xδ = 0`), `eulerD_deltaD`
  (`Eδ = −mδ`), `eulerD_diracDeltaPow` (`E∂ᵏδ = −(m + k)∂ᵏδ`), `vecMulD_diracDeltaPow_odd`, `_even`
  (`x∂^{2l+1}δ = (m + 2l)∂^{2l}δ`, `x∂^{2l+2}δ = (2l + 2)∂^{2l+1}δ`), `gammaD_diracDeltaPow_even`,
  `_odd` (`Γ∂^{2l}δ = 0`, `Γ∂^{2l+1}δ = (m − 1)∂^{2l+1}δ`), and `diracDeltaPow_even_apply`,
  `diracDeltaPow_odd_apply` — `⟨∂^{2l}δ, φ⟩ = (−1)ˡΔˡφ(0)`,
  `⟨∂^{2l+1}δ, φ⟩ = ∑ⱼ (−(−1)ˡ∂ⱼΔˡφ(0)) eⱼ`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open scoped Distributions

open ClassicalAnalysis

namespace CliffordAnalysis

variable {m : ℕ}

/-- Close a scalar goal (from `match_scalars`) by cast normalization, field simplification and
`ring`. -/
macro (name := scalarClose) "scalar_close" : tactic =>
  `(tactic| first | (push_cast; ring1) | (push_cast; field_simp; done) |
    (push_cast; field_simp; ring1))

/-! ## The complex Clifford algebra `ℂ ⊗ ℝ_{0,m}` -/

variable (m) in
/-- The quadratic form `Q(z) = −∑ zⱼ²` on `ℂ^m`. -/
def complexCliffordForm : QuadraticForm ℂ (Fin m → ℂ) :=
  QuadraticMap.weightedSumSquares ℂ (fun _ : Fin m => (-1 : ℂ))

variable (m) in
/-- **The complex Clifford algebra `ℂ ⊗ ℝ_{0,m}`**, the Clifford algebra over `ℂ` of
`Q(z) = −∑ zⱼ²`. -/
abbrev ComplexClifford := CliffordAlgebra (complexCliffordForm m)

/-- The generator `eⱼ`. -/
def cliffordE (j : Fin m) : ComplexClifford m :=
  CliffordAlgebra.ι (complexCliffordForm m) (Pi.single j 1)

theorem complexCliffordForm_polar_single (j k : Fin m) :
    QuadraticMap.polar (complexCliffordForm m) (Pi.single j 1) (Pi.single k 1) =
      if j = k then -2 else 0 := by
  classical
  simp only [QuadraticMap.polar, complexCliffordForm, QuadraticMap.weightedSumSquares_apply,
    smul_eq_mul, Pi.add_apply]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  split_ifs with hjk
  · subst hjk
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
    simp; ring
  · apply Finset.sum_eq_zero
    intro b _
    by_cases hb : b = j
    · subst hb; simp [Ne.symm hjk]
    · by_cases hb' : b = k
      · subst hb'; simp [hjk]
      · simp [hb, hb']

/-- `eⱼeₖ + eₖeⱼ = −2δⱼₖ`. -/
theorem cliffordE_anticomm (j k : Fin m) :
    cliffordE j * cliffordE k + cliffordE k * cliffordE j =
      if j = k then (-2 : ComplexClifford m) else 0 := by
  rw [cliffordE, cliffordE, CliffordAlgebra.ι_mul_ι_add_swap, complexCliffordForm_polar_single]
  split_ifs
  · rw [map_neg, map_ofNat]
  · rw [map_zero]

/-- `eⱼ² = −1`. -/
theorem cliffordE_mul_self (j : Fin m) : cliffordE j * cliffordE j = -1 := by
  rw [cliffordE, CliffordAlgebra.ι_sq_scalar]
  have : complexCliffordForm m (Pi.single j 1) = -1 := by
    simp [complexCliffordForm, QuadraticMap.weightedSumSquares_apply, Pi.single_apply]
  rw [this, map_neg, map_one]

/-- `eⱼeₖ = −eₖeⱼ` for `j ≠ k`. -/
theorem cliffordE_mul_comm_of_ne {j k : Fin m} (h : j ≠ k) :
    cliffordE j * cliffordE k = -(cliffordE k * cliffordE j) := by
  have := cliffordE_anticomm j k
  simp only [h, ite_false] at this
  exact eq_neg_of_add_eq_zero_left this

/-- **A symmetric sum against `eⱼeₖ`**: `∑ⱼₖ eⱼeₖ aⱼₖ = −∑ⱼ aⱼⱼ` for `aⱼₖ = aₖⱼ`. -/
theorem sum_cliffordE_mul_symm {a : Fin m → Fin m → ComplexClifford m}
    (ha : ∀ j k, a j k = a k j) :
    ∑ j, ∑ k, cliffordE j * cliffordE k * a j k = -∑ j, a j j := by
  classical
  set S := ∑ j, ∑ k, cliffordE j * cliffordE k * a j k
  have hS : S = ∑ j, ∑ k, cliffordE k * cliffordE j * a j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by rw [ha]
  have h2 : S + S = ∑ j, (-2) * a j j := by
    conv_lhs => arg 2; rw [hS]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    simp_rw [← add_mul, cliffordE_anticomm]
    rw [Finset.sum_eq_single j (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  have h3 : (2 : ℂ) • S = (2 : ℂ) • -∑ j, a j j := by
    rw [two_smul, h2, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [neg_mul, two_mul, two_smul]
  exact smul_right_injective _ two_ne_zero h3

/-- **The split of `∑ⱼₖ eⱼeₖ aⱼₖ`**: `−∑ⱼ aⱼⱼ + ∑_{j<k} eⱼeₖ(aⱼₖ − aₖⱼ)`. -/
theorem sum_cliffordE_mul_eq (a : Fin m → Fin m → ComplexClifford m) :
    ∑ j, ∑ k, cliffordE j * cliffordE k * a j k =
      -∑ j, a j j + ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
        cliffordE p.1 * cliffordE p.2 * (a p.1 p.2 - a p.2 p.1) := by
  classical
  rw [← Finset.sum_product' (f := fun j k => cliffordE j * cliffordE k * a j k),
    Finset.univ_product_univ]
  have hsplit : (Finset.univ : Finset (Fin m × Fin m)) =
      Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2) ∪
        (Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1) ∪
          Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2)) := by
    ext p; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy p.1 p.2 with h | h | h <;> simp [h]
  conv_lhs => rw [hsplit]
  rw [Finset.sum_union, Finset.sum_union]
  · have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2),
        cliffordE p.1 * cliffordE p.2 * a p.1 p.2 = -∑ j, a j j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij' (fun p _ => p.1) (fun j _ => (j, j)) (by simp) (by simp)
        (fun p hp => by simp at hp; ext <;> simp [hp]) (by simp) (fun p hp => ?_)
      simp only [Finset.mem_filter] at hp
      obtain ⟨p1, p2⟩ := p
      simp only at hp ⊢
      rw [← hp.2, cliffordE_mul_self, neg_one_mul]
    have hlow : ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1),
        cliffordE p.1 * cliffordE p.2 * a p.1 p.2 =
          ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
            -(cliffordE p.1 * cliffordE p.2 * a p.2 p.1) := by
      refine Finset.sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) (by simp) (by simp)
        (by simp) (by simp) (fun p hp => ?_)
      simp only [Finset.mem_filter] at hp
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [cliffordE_mul_comm_of_ne (ne_of_lt hp.2).symm, neg_mul]
    rw [hdiag, hlow, ← add_assoc, ← Finset.sum_add_distrib, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by rw [mul_sub, sub_eq_add_neg]
  · rw [Finset.disjoint_filter]; intro p _ h h'; exact absurd h' (ne_of_gt h)
  · rw [Finset.disjoint_union_right, Finset.disjoint_filter, Finset.disjoint_filter]
    exact ⟨fun p _ h h' => absurd h' (lt_asymm h), fun p _ h h' => absurd h' (ne_of_lt h)⟩

/-! ## Distributions with values in `ℂ ⊗ ℝ_{0,m}` -/

variable (m) in
/-- **A distribution with values in `ℂ ⊗ ℝ_{0,m}`**: a real-linear functional on the real test
functions `𝓓(ℝ^m)`. -/
abbrev CliffordDist := 𝓓(euclideanOpens m, ℝ) →ₗ[ℝ] ComplexClifford m

variable (m) in
/-- **`δ`**: `⟨δ, φ⟩ = φ(0)`. -/
def deltaD : CliffordDist m where
  toFun φ := ((φ 0 : ℝ) : ℂ) • (1 : ComplexClifford m)
  map_add' φ ψ := by simp [add_smul]
  map_smul' c φ := by
    show (((c • φ) 0 : ℝ) : ℂ) • (1 : ComplexClifford m) = c • (((φ 0 : ℝ) : ℂ) • 1)
    rw [show (c • φ) 0 = c * φ 0 from rfl, Complex.ofReal_mul, mul_smul]; rfl

@[simp] theorem deltaD_apply (φ : 𝓓(euclideanOpens m, ℝ)) :
    deltaD m φ = ((φ 0 : ℝ) : ℂ) • (1 : ComplexClifford m) := rfl

/-- Multiplication by the coordinate `xⱼ`: `⟨xⱼT, φ⟩ = ⟨T, xⱼφ⟩`. -/
def coordMulD (j : Fin m) : CliffordDist m →ₗ[ℂ] CliffordDist m where
  toFun T := T ∘ₗ (testCoordMul m j).toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coordMulD_apply (j : Fin m) (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    coordMulD j T φ = T (testCoordMul m j φ) := rfl

/-- The partial derivative `∂ⱼ`: `⟨∂ⱼT, φ⟩ = −⟨T, ∂ⱼφ⟩`. -/
def coordDerivD (j : Fin m) : CliffordDist m →ₗ[ℂ] CliffordDist m where
  toFun T := -(T ∘ₗ (testCoordDeriv m j).toLinearMap)
  map_add' _ _ := by ext; simp; abel
  map_smul' _ _ := by ext; simp

@[simp] theorem coordDerivD_apply (j : Fin m) (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    coordDerivD j T φ = -T (testCoordDeriv m j φ) := rfl

/-- Left multiplication by a constant `a`: `⟨aT, φ⟩ = a⟨T, φ⟩`. -/
def lmulD (a : ComplexClifford m) : CliffordDist m →ₗ[ℂ] CliffordDist m where
  toFun T := LinearMap.mulLeft ℝ a ∘ₗ T
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp

@[simp] theorem lmulD_apply (a : ComplexClifford m) (T : CliffordDist m)
    (φ : 𝓓(euclideanOpens m, ℝ)) : lmulD a T φ = a * T φ := rfl

/-- Right multiplication by a constant `a`: `⟨Ta, φ⟩ = ⟨T, φ⟩a`. -/
def rmulD (a : ComplexClifford m) : CliffordDist m →ₗ[ℂ] CliffordDist m where
  toFun T := LinearMap.mulRight ℝ a ∘ₗ T
  map_add' _ _ := by ext; simp [add_mul]
  map_smul' _ _ := by ext; simp

@[simp] theorem rmulD_apply (a : ComplexClifford m) (T : CliffordDist m)
    (φ : 𝓓(euclideanOpens m, ℝ)) : rmulD a T φ = T φ * a := rfl

/-- **The vector variable** `x = ∑ⱼ eⱼxⱼ` acting from the left. -/
def vecMulD : CliffordDist m →ₗ[ℂ] CliffordDist m :=
  ∑ j, lmulD (cliffordE j) ∘ₗ coordMulD j

/-- **The Dirac operator** `∂ = ∑ⱼ eⱼ∂ⱼ`. -/
def diracD : CliffordDist m →ₗ[ℂ] CliffordDist m :=
  ∑ j, lmulD (cliffordE j) ∘ₗ coordDerivD j

/-- `Tx = ∑ⱼ xⱼT eⱼ`. -/
def rightVecMulD : CliffordDist m →ₗ[ℂ] CliffordDist m :=
  ∑ j, rmulD (cliffordE j) ∘ₗ coordMulD j

/-- `T∂ = ∑ⱼ ∂ⱼT eⱼ`. -/
def rightDiracD : CliffordDist m →ₗ[ℂ] CliffordDist m :=
  ∑ j, rmulD (cliffordE j) ∘ₗ coordDerivD j

/-- **The Euler operator** `E = ∑ⱼ xⱼ∂ⱼ`. -/
def eulerD : CliffordDist m →ₗ[ℂ] CliffordDist m :=
  ∑ j, coordMulD j ∘ₗ coordDerivD j

/-- The angular momentum `L_{jk} = xⱼ∂ₖ − xₖ∂ⱼ`. -/
def angMomD (j k : Fin m) : CliffordDist m →ₗ[ℂ] CliffordDist m :=
  coordMulD j ∘ₗ coordDerivD k - coordMulD k ∘ₗ coordDerivD j

/-- **The angular momentum operator** `Γ = −∑_{j<k} eⱼeₖ(xⱼ∂ₖ − xₖ∂ⱼ)`. -/
def gammaD : CliffordDist m →ₗ[ℂ] CliffordDist m :=
  -∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
    lmulD (cliffordE p.1 * cliffordE p.2) ∘ₗ angMomD p.1 p.2

/-- **The Laplace operator** `Δ = ∑ⱼ ∂ⱼ²`. -/
def lapD : CliffordDist m →ₗ[ℂ] CliffordDist m :=
  ∑ j, coordDerivD j ∘ₗ coordDerivD j

/-- Multiplication by `r² = ∑ⱼ xⱼ²`. -/
def normSqMulD : CliffordDist m →ₗ[ℂ] CliffordDist m :=
  ∑ j, coordMulD j ∘ₗ coordMulD j

theorem vecMulD_apply (T : CliffordDist m) :
    vecMulD T = ∑ j, lmulD (cliffordE j) (coordMulD j T) := by
  simp [vecMulD]

theorem diracD_apply (T : CliffordDist m) :
    diracD T = ∑ j, lmulD (cliffordE j) (coordDerivD j T) := by
  simp [diracD]

theorem rightVecMulD_apply (T : CliffordDist m) :
    rightVecMulD T = ∑ j, rmulD (cliffordE j) (coordMulD j T) := by
  simp [rightVecMulD]

theorem rightDiracD_apply (T : CliffordDist m) :
    rightDiracD T = ∑ j, rmulD (cliffordE j) (coordDerivD j T) := by
  simp [rightDiracD]

theorem eulerD_apply (T : CliffordDist m) : eulerD T = ∑ j, coordMulD j (coordDerivD j T) := by
  simp [eulerD]

theorem lapD_apply (T : CliffordDist m) : lapD T = ∑ j, coordDerivD j (coordDerivD j T) := by
  simp [lapD]

theorem normSqMulD_apply (T : CliffordDist m) :
    normSqMulD T = ∑ j, coordMulD j (coordMulD j T) := by
  simp [normSqMulD]

theorem gammaD_apply (T : CliffordDist m) :
    gammaD T = -∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
      lmulD (cliffordE p.1 * cliffordE p.2) (angMomD p.1 p.2 T) := by
  simp [gammaD]

/-! ## Commutation relations -/

theorem testCoordMul_comm (i j : Fin m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    testCoordMul m i (testCoordMul m j φ) = testCoordMul m j (testCoordMul m i φ) := by
  ext y; simp only [coe_testCoordMul]; ring

theorem coordMulD_comm (i j : Fin m) (T : CliffordDist m) :
    coordMulD i (coordMulD j T) = coordMulD j (coordMulD i T) := by
  ext φ; simp [testCoordMul_comm]

theorem coordDerivD_comm (i j : Fin m) (T : CliffordDist m) :
    coordDerivD i (coordDerivD j T) = coordDerivD j (coordDerivD i T) := by
  ext φ; simp [testCoordDeriv_comm]

/-- **`xₖ∂ⱼ = ∂ⱼxₖ − δⱼₖ`** on distributions. -/
theorem coordMulD_coordDerivD (j k : Fin m) (T : CliffordDist m) :
    coordMulD k (coordDerivD j T) = coordDerivD j (coordMulD k T) - if k = j then T else 0 := by
  ext φ
  simp only [coordMulD_apply, coordDerivD_apply, LinearMap.sub_apply, testCoordDeriv_testCoordMul,
    map_add]
  split_ifs <;> simp [sub_eq_add_neg, add_comm]

theorem lmulD_coordMulD (a : ComplexClifford m) (j : Fin m) (T : CliffordDist m) :
    lmulD a (coordMulD j T) = coordMulD j (lmulD a T) := rfl

theorem lmulD_coordDerivD (a : ComplexClifford m) (j : Fin m) (T : CliffordDist m) :
    lmulD a (coordDerivD j T) = coordDerivD j (lmulD a T) := by
  ext φ; simp

theorem rmulD_coordMulD (a : ComplexClifford m) (j : Fin m) (T : CliffordDist m) :
    rmulD a (coordMulD j T) = coordMulD j (rmulD a T) := rfl

theorem rmulD_coordDerivD (a : ComplexClifford m) (j : Fin m) (T : CliffordDist m) :
    rmulD a (coordDerivD j T) = coordDerivD j (rmulD a T) := by
  ext φ; simp

theorem lmulD_lmulD (a b : ComplexClifford m) (T : CliffordDist m) :
    lmulD a (lmulD b T) = lmulD (a * b) T := by
  ext φ; simp [mul_assoc]

theorem rmulD_rmulD (a b : ComplexClifford m) (T : CliffordDist m) :
    rmulD a (rmulD b T) = rmulD (b * a) T := by
  ext φ; simp [mul_assoc]

theorem lmulD_rmulD (a b : ComplexClifford m) (T : CliffordDist m) :
    lmulD a (rmulD b T) = rmulD b (lmulD a T) := by
  ext φ; simp [mul_assoc]

theorem lmulD_one (T : CliffordDist m) : lmulD 1 T = T := by ext φ; simp

theorem lmulD_neg (a : ComplexClifford m) (T : CliffordDist m) : lmulD (-a) T = -lmulD a T := by
  ext φ; simp

theorem lmulD_add (a b : ComplexClifford m) (T : CliffordDist m) :
    lmulD (a + b) T = lmulD a T + lmulD b T := by
  ext φ; simp [add_mul]

theorem lmulD_sum {ι : Type*} (s : Finset ι) (a : ι → ComplexClifford m) (T : CliffordDist m) :
    lmulD (∑ i ∈ s, a i) T = ∑ i ∈ s, lmulD (a i) T := by
  ext φ; simp [Finset.sum_mul]

theorem rmulD_one (T : CliffordDist m) : rmulD (1 : ComplexClifford m) T = T := by ext φ; simp

theorem rmulD_neg (a : ComplexClifford m) (T : CliffordDist m) :
    rmulD (-a) T = -rmulD a T := by ext φ; simp

/-- `Ta + Tb = T(a + b)`. -/
theorem rmulD_add_rmulD (a b : ComplexClifford m) (T : CliffordDist m) :
    rmulD a T + rmulD b T = rmulD (a + b) T := by
  ext φ; simp [mul_add]

theorem rmulD_sub_left (a b : ComplexClifford m) (T : CliffordDist m) :
    rmulD (a - b) T = rmulD a T - rmulD b T := by
  ext φ; simp [mul_sub]

theorem rmulD_smul_one_eq_smul (c : ℂ) (T : CliffordDist m) :
    rmulD (c • (1 : ComplexClifford m)) T = c • T := by
  ext φ; simp [rmulD_apply]

/-! ## The identities `x∂ = −E − Γ`, `{x, ∂} = −2E − m`, `x² = −r²`, `∂² = −Δ` -/

/-- `x∂T = ∑ⱼₖ eⱼeₖ xⱼ∂ₖT`. -/
theorem vecMulD_diracD_eq_sum (T : CliffordDist m) :
    vecMulD (diracD T) = ∑ j, ∑ k, lmulD (cliffordE j * cliffordE k)
      (coordMulD j (coordDerivD k T)) := by
  rw [vecMulD_apply, diracD_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_sum, ← lmulD_coordMulD, lmulD_lmulD]

theorem sum_lmulD_cliffordE_mul_eq (A : Fin m → Fin m → CliffordDist m) :
    ∑ j, ∑ k, lmulD (cliffordE j * cliffordE k) (A j k) =
      -∑ j, A j j + ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
        lmulD (cliffordE p.1 * cliffordE p.2) (A p.1 p.2 - A p.2 p.1) := by
  ext φ
  simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply, lmulD_apply,
    LinearMap.sub_apply]
  exact sum_cliffordE_mul_eq (fun j k => A j k φ)

theorem sum_lmulD_cliffordE_mul_symm {A : Fin m → Fin m → CliffordDist m}
    (hA : ∀ j k, A j k = A k j) :
    ∑ j, ∑ k, lmulD (cliffordE j * cliffordE k) (A j k) = -∑ j, A j j := by
  ext φ
  simp only [LinearMap.neg_apply, LinearMap.sum_apply, lmulD_apply]
  exact sum_cliffordE_mul_symm (fun j k => by rw [hA])

/-- **[Bra24a, (2)]**: `x∂ = −E − Γ`, i.e. `x·∂ = −E` and `x∧∂ = −Γ`. -/
theorem vecMulD_diracD (T : CliffordDist m) :
    vecMulD (diracD T) = -eulerD T - gammaD T := by
  rw [vecMulD_diracD_eq_sum, sum_lmulD_cliffordE_mul_eq, eulerD_apply, gammaD_apply]
  simp only [angMomD, LinearMap.sub_apply, LinearMap.comp_apply]
  abel

/-- `∂xT = ∑ⱼₖ eⱼeₖ ∂ⱼxₖT`. -/
theorem diracD_vecMulD_eq_sum (T : CliffordDist m) :
    diracD (vecMulD T) = ∑ j, ∑ k, lmulD (cliffordE j * cliffordE k)
      (coordDerivD j (coordMulD k T)) := by
  rw [vecMulD_apply, diracD_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_sum, ← lmulD_coordDerivD, lmulD_lmulD]

/-- **`{x, ∂} = x∂ + ∂x = −2E − m`**. -/
theorem vecMulD_diracD_add (T : CliffordDist m) :
    vecMulD (diracD T) + diracD (vecMulD T) = -(2 : ℂ) • eulerD T - (m : ℂ) • T := by
  rw [vecMulD_diracD_eq_sum, diracD_vecMulD_eq_sum, ← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, ← map_add]
  have h : ∀ j k : Fin m, lmulD (cliffordE j * cliffordE k)
      (coordMulD j (coordDerivD k T) + coordDerivD j (coordMulD k T)) =
      lmulD (cliffordE j * cliffordE k)
        (coordMulD j (coordDerivD k T) + coordMulD k (coordDerivD j T)) +
      lmulD (cliffordE j * cliffordE k) (if k = j then T else 0) := fun j k => by
    rw [← map_add, coordMulD_coordDerivD j k]; congr 1; abel
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => h j k]
  simp_rw [Finset.sum_add_distrib]
  rw [sum_lmulD_cliffordE_mul_symm
    (A := fun j k => coordMulD j (coordDerivD k T) + coordMulD k (coordDerivD j T))
    (fun j k => add_comm _ _)]
  have hd : ∑ j : Fin m, ∑ k : Fin m, lmulD (cliffordE j * cliffordE k) (if k = j then T else 0) =
      -(m : ℂ) • T := by
    rw [Finset.sum_congr rfl fun j _ => Finset.sum_eq_single j (fun b _ hb => by simp [hb])
      (by simp)]
    simp [cliffordE_mul_self, lmulD_neg, lmulD_one, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  rw [hd, eulerD_apply]
  simp only [two_smul, Finset.sum_add_distrib, neg_add, neg_smul]
  abel

/-- **`∂x = −E + Γ − m`**. -/
theorem diracD_vecMulD (T : CliffordDist m) :
    diracD (vecMulD T) = -eulerD T + gammaD T - (m : ℂ) • T := by
  have h := vecMulD_diracD_add T
  rw [vecMulD_diracD] at h
  rw [eq_sub_of_add_eq' h, neg_smul, two_smul]
  abel

/-- **`x² = −r²`**. -/
theorem vecMulD_vecMulD (T : CliffordDist m) : vecMulD (vecMulD T) = -normSqMulD T := by
  rw [vecMulD_apply, vecMulD_apply, normSqMulD_apply]
  simp_rw [map_sum, ← lmulD_coordMulD, lmulD_lmulD]
  rw [sum_lmulD_cliffordE_mul_symm (fun j k => coordMulD_comm j k T)]

/-- **`∂² = −Δ`**. -/
theorem diracD_diracD (T : CliffordDist m) : diracD (diracD T) = -lapD T := by
  rw [diracD_apply, diracD_apply, lapD_apply]
  simp_rw [map_sum, lmulD_coordDerivD, ← lmulD_coordDerivD, lmulD_lmulD]
  rw [sum_lmulD_cliffordE_mul_symm (fun j k => coordDerivD_comm j k T)]

theorem eulerD_lmulD (a : ComplexClifford m) (T : CliffordDist m) :
    eulerD (lmulD a T) = lmulD a (eulerD T) := by
  rw [eulerD_apply, eulerD_apply, map_sum]
  simp_rw [← lmulD_coordDerivD, ← lmulD_coordMulD]

theorem eulerD_rmulD (a : ComplexClifford m) (T : CliffordDist m) :
    eulerD (rmulD a T) = rmulD a (eulerD T) := by
  rw [eulerD_apply, eulerD_apply, map_sum]
  simp_rw [← rmulD_coordDerivD, ← rmulD_coordMulD]

/-- `∂ₖxⱼ = xⱼ∂ₖ + δⱼₖ`. -/
theorem coordDerivD_coordMulD (k j : Fin m) (T : CliffordDist m) :
    coordDerivD k (coordMulD j T) = coordMulD j (coordDerivD k T) + if j = k then T else 0 := by
  rw [coordMulD_coordDerivD]; abel

/-- `E∂ₖ = ∂ₖE − ∂ₖ`. -/
theorem eulerD_coordDerivD (k : Fin m) (T : CliffordDist m) :
    eulerD (coordDerivD k T) = coordDerivD k (eulerD T) - coordDerivD k T := by
  rw [eulerD_apply, eulerD_apply, map_sum]
  simp_rw [coordDerivD_coordMulD, coordDerivD_comm k, Finset.sum_add_distrib]
  simp

/-- `Exₖ = xₖE + xₖ`. -/
theorem eulerD_coordMulD (k : Fin m) (T : CliffordDist m) :
    eulerD (coordMulD k T) = coordMulD k (eulerD T) + coordMulD k T := by
  rw [eulerD_apply, eulerD_apply, map_sum]
  simp_rw [coordDerivD_coordMulD, map_add, coordMulD_comm _ k, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- **`E∂ = ∂E − ∂`**. -/
theorem eulerD_diracD (T : CliffordDist m) :
    eulerD (diracD T) = diracD (eulerD T) - diracD T := by
  simp only [diracD_apply, map_sum, ← Finset.sum_sub_distrib]
  simp_rw [eulerD_lmulD, eulerD_coordDerivD, map_sub]

/-- **`Ex = xE + x`**. -/
theorem eulerD_vecMulD (T : CliffordDist m) :
    eulerD (vecMulD T) = vecMulD (eulerD T) + vecMulD T := by
  simp only [vecMulD_apply, map_sum, ← Finset.sum_add_distrib]
  simp_rw [eulerD_lmulD, eulerD_coordMulD, map_add]

/-! ## `δ` and its Dirac derivatives `∂ᵏδ` -/

variable (m) in
/-- **`∂ᵏδ`**. -/
def diracDeltaPow (k : ℕ) : CliffordDist m := diracD^[k] (deltaD m)

theorem diracDeltaPow_succ (k : ℕ) : diracDeltaPow m (k + 1) = diracD (diracDeltaPow m k) := by
  rw [diracDeltaPow, diracDeltaPow, Function.iterate_succ_apply']

theorem diracDeltaPow_zero : diracDeltaPow m 0 = deltaD m := rfl

/-- **`xⱼδ = 0`**. -/
theorem coordMulD_deltaD (j : Fin m) : coordMulD j (deltaD m) = 0 := by
  ext φ; simp [coe_testCoordMul]

/-- **`xδ = 0`**. -/
theorem vecMulD_deltaD : vecMulD (deltaD m) = 0 := by
  simp [vecMulD_apply, coordMulD_deltaD]

/-- **`Eδ = −mδ`**. -/
theorem eulerD_deltaD : eulerD (deltaD m) = -(m : ℂ) • deltaD m := by
  have h : ∀ j : Fin m, coordMulD j (coordDerivD j (deltaD m)) = -deltaD m := fun j => by
    rw [coordMulD_coordDerivD, coordMulD_deltaD, map_zero]; simp
  rw [eulerD_apply, Finset.sum_congr rfl fun j _ => h j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_neg, neg_smul]

/-- **`Γ = −x∂ − E`**. -/
theorem gammaD_eq (T : CliffordDist m) : gammaD T = -vecMulD (diracD T) - eulerD T := by
  rw [vecMulD_diracD]; abel

/-- **`E∂ᵏδ = −(m + k)∂ᵏδ`**. -/
theorem eulerD_diracDeltaPow (k : ℕ) :
    eulerD (diracDeltaPow m k) = -((m : ℂ) + k) • diracDeltaPow m k := by
  induction k with
  | zero => rw [diracDeltaPow_zero, eulerD_deltaD]; simp
  | succ k ih =>
    rw [diracDeltaPow_succ, eulerD_diracD, ih, map_smul]
    push_cast
    rw [show -((m : ℂ) + (k + 1)) = -((m : ℂ) + k) - 1 by ring, sub_smul, one_smul]

/-- **`x∂^{2l+1}δ = (m + 2l)∂^{2l}δ` and `x∂^{2l+2}δ = (2l + 2)∂^{2l+1}δ`**, in one:
`x∂^{k+1}δ = c_{k+1}∂ᵏδ` with `c_{2l+1} = m + 2l`, `c_{2l+2} = 2l + 2`. -/
theorem vecMulD_diracDeltaPow_succ (k : ℕ) :
    vecMulD (diracDeltaPow m (k + 1)) =
      (if Even k then (m : ℂ) + k else (k : ℂ) + 1) • diracDeltaPow m k := by
  induction k with
  | zero =>
    have h := vecMulD_diracD_add (deltaD m)
    rw [vecMulD_deltaD, map_zero, add_zero, eulerD_deltaD] at h
    rw [diracDeltaPow_succ, diracDeltaPow_zero, h]
    have he : Even 0 := ⟨0, rfl⟩
    simp only [he, ↓reduceIte, Nat.cast_zero, add_zero, smul_smul]
    rw [← sub_smul]; congr 1; ring
  | succ k ih =>
    have h := vecMulD_diracD_add (diracDeltaPow m (k + 1))
    rw [← diracDeltaPow_succ, ih, map_smul, ← diracDeltaPow_succ, eulerD_diracDeltaPow,
      smul_smul] at h
    rw [eq_sub_of_add_eq h]
    rcases Nat.even_or_odd k with hk | hk
    · have hk1 : ¬ Even (k + 1) := Nat.not_even_iff_odd.2 hk.add_one
      simp only [hk, hk1, ↓reduceIte]
      rw [← sub_smul, ← sub_smul]; congr 1; push_cast; ring
    · have hk1 : Even (k + 1) := hk.add_one
      have hk0 : ¬ Even k := Nat.not_even_iff_odd.2 hk
      simp only [hk0, hk1, ↓reduceIte]
      rw [← sub_smul, ← sub_smul]; congr 1; push_cast; ring

/-- **`x∂^{2l+1}δ = (m + 2l)∂^{2l}δ`**. -/
theorem vecMulD_diracDeltaPow_odd (l : ℕ) :
    vecMulD (diracDeltaPow m (2 * l + 1)) = ((m : ℂ) + 2 * l) • diracDeltaPow m (2 * l) := by
  rw [vecMulD_diracDeltaPow_succ]; simp only [even_two_mul l, ↓reduceIte]; push_cast; rfl

/-- **`x∂^{2l+2}δ = (2l + 2)∂^{2l+1}δ`**. -/
theorem vecMulD_diracDeltaPow_even (l : ℕ) :
    vecMulD (diracDeltaPow m (2 * l + 2)) = (2 * (l : ℂ) + 2) • diracDeltaPow m (2 * l + 1) := by
  rw [show 2 * l + 2 = (2 * l + 1) + 1 by ring, vecMulD_diracDeltaPow_succ]
  simp only [Nat.not_even_iff_odd.2 (odd_two_mul_add_one l), ↓reduceIte]; push_cast; ring_nf

/-- **`Γ∂^{2l}δ = 0`**. -/
theorem gammaD_diracDeltaPow_even (l : ℕ) : gammaD (diracDeltaPow m (2 * l)) = 0 := by
  rw [gammaD_eq, ← diracDeltaPow_succ, vecMulD_diracDeltaPow_odd, eulerD_diracDeltaPow,
    ← neg_smul, ← sub_smul]
  push_cast; ring_nf; simp

/-- **`Γ∂^{2l+1}δ = (m − 1)∂^{2l+1}δ`**. -/
theorem gammaD_diracDeltaPow_odd (l : ℕ) :
    gammaD (diracDeltaPow m (2 * l + 1)) = ((m : ℂ) - 1) • diracDeltaPow m (2 * l + 1) := by
  rw [gammaD_eq, ← diracDeltaPow_succ, vecMulD_diracDeltaPow_even, eulerD_diracDeltaPow,
    ← neg_smul, ← sub_smul]
  congr 1; push_cast; ring

/-- **`Γδ = 0`**. -/
theorem gammaD_deltaD : gammaD (deltaD m) = 0 := by
  have := gammaD_diracDeltaPow_even (m := m) 0
  rwa [Nat.mul_zero, diracDeltaPow_zero] at this

/-! ### The values of `∂ᵏδ` on test functions -/

theorem lapD_apply' (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    lapD T φ = T (testLaplacian m φ) := by
  rw [lapD_apply, LinearMap.sum_apply, testLaplacian]
  simp [map_sum]

theorem lapD_iterate_apply (l : ℕ) (T : CliffordDist m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    (lapD^[l] T) φ = T ((testLaplacian m)^[l] φ) := by
  induction l generalizing φ with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', lapD_apply', ih, Function.iterate_succ_apply]

theorem diracDeltaPow_two_mul (l : ℕ) :
    diracDeltaPow m (2 * l) = ((-1 : ℂ) ^ l) • lapD^[l] (deltaD m) := by
  induction l with
  | zero => simp [diracDeltaPow_zero]
  | succ l ih =>
    rw [show 2 * (l + 1) = 2 * l + 1 + 1 by ring, diracDeltaPow_succ, diracDeltaPow_succ, ih,
      map_smul, map_smul, diracD_diracD, Function.iterate_succ_apply', smul_neg, ← neg_smul,
      pow_succ]
    congr 1; ring

/-- **`⟨∂^{2l}δ, φ⟩ = (−1)ˡΔˡφ(0)`**. -/
theorem diracDeltaPow_even_apply (l : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    diracDeltaPow m (2 * l) φ =
      ((((-1) ^ l * (hessianTrace^[l] ⇑φ) 0 : ℝ)) : ℂ) • (1 : ComplexClifford m) := by
  rw [diracDeltaPow_two_mul, LinearMap.smul_apply, lapD_iterate_apply, deltaD_apply,
    coe_testLaplacian_iterate, smul_smul]
  push_cast; rfl

theorem testLaplacian_iterate_testCoordDeriv (l : ℕ) (j : Fin m) (φ : 𝓓(euclideanOpens m, ℝ)) :
    (testLaplacian m)^[l] (testCoordDeriv m j φ) =
      testCoordDeriv m j ((testLaplacian m)^[l] φ) := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      testCoordDeriv_testLaplacian]

/-- **`⟨∂^{2l+1}δ, φ⟩ = ∑ⱼ (−(−1)ˡ∂ⱼΔˡφ(0)) eⱼ`**. -/
theorem diracDeltaPow_odd_apply (l : ℕ) (φ : 𝓓(euclideanOpens m, ℝ)) :
    diracDeltaPow m (2 * l + 1) φ =
      ∑ j, (((-(-1) ^ l * coordDeriv j (hessianTrace^[l] ⇑φ) 0 : ℝ)) : ℂ) • cliffordE j := by
  rw [diracDeltaPow_succ, diracD_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lmulD_apply, coordDerivD_apply, diracDeltaPow_even_apply, ← coe_testLaplacian_iterate,
    testLaplacian_iterate_testCoordDeriv, coe_testCoordDeriv, coe_testLaplacian_iterate]
  rw [mul_neg, mul_smul_comm, mul_one, ← neg_smul]
  congr 1; push_cast; ring

end CliffordAnalysis
