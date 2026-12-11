/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import DivisionByX.Powers.CoeffKernels
import DivisionByX.Kernel.HomogeneousPoint
import DivisionByX.Powers.FreeIndices

/-!
# `∂_ξ` and `Δ_ξ` are onto, and the dimensions of their kernels

* `surjective_diracXiCoeff` — `∂_ξ : 𝒫_{j+1} → 𝒫_j` is onto (`m ≥ 1`): along a coordinate `i`,
  the equation `∂_ξP = Q` at `γ` is `(γ_i + 1) e_i c_{γ+ε_i} = d_γ − ∑_{k ≠ i} (γ_k + 1) e_k
  c_{γ+ε_k}`, solved recursively in `γ_i` (`diracPre`), with `e_i⁻¹ = −e_i`;
* `surjective_lapXiCoeff` — `Δ_ξ : 𝒫_{j+2} → 𝒫_j` is onto (`m ≥ 1`), stepping `β_i` by two
  (`lapPre`);
* `finrank_kerDiracPow`, `finrank_kerLapPow` — so the kernel of `∂_ξⁿ` on `𝒫_{j+n}` has dimension
  `dim 𝒫_{j+n} − dim 𝒫_j`, that of `Δ_ξⁿ` on `𝒫_{j+2n}` dimension `dim 𝒫_{j+2n} − dim 𝒫_j`;
  below these degrees the kernels are all of `𝒫_j` (`inf_ker_diracPow_of_lt`,
  `inf_ker_lapPow_of_lt`).
-/

@[expose] public section

namespace DivisionByX

open CliffordAnalysis Finset

variable {m : ℕ}

/-! ## `∂_ξ` is onto -/

/-- The coefficients `C n α` of `ξ^{α + nε_i}` (`α_i = 0`) of a preimage of `Q = ∑_γ ξ^γ d_γ`
under `∂_ξ`: `C 0 = 0`, `C (n + 1) α = (n + 1)⁻¹ e_i (∑_{k ≠ i} (α_k + 1) e_k C n (α + ε_k) −
d_{α + nε_i})`. -/
private noncomputable def diracPre (i : Fin m) (d : (Fin m → ℕ) → ComplexClifford m) :
    ℕ → (Fin m → ℕ) → ComplexClifford m
  | 0, _ => 0
  | n + 1, α => ((n : ℂ) + 1)⁻¹ • (cliffordE i *
      (∑ k ∈ univ.erase i, ((α k : ℂ) + 1) • (cliffordE k * diracPre i d n (α + Pi.single k 1)) -
        d (Function.update α i n)))

/-- The preimage: `c_β = C (β_i) (β with β_i := 0)`. -/
private noncomputable def diracPreExt (i : Fin m) (d : (Fin m → ℕ) → ComplexClifford m)
    (β : Fin m → ℕ) : ComplexClifford m :=
  diracPre i d (β i) (Function.update β i 0)

/-- **`∂_ξ` of the preimage is `Q`**. -/
private theorem diracXiCoeff_diracPreExt (i : Fin m) (d : (Fin m → ℕ) → ComplexClifford m) :
    diracXiCoeff (diracPreExt i d) = d := by
  funext γ
  rw [diracXiCoeff, ← add_sum_erase _ _ (mem_univ i)]
  have hi : diracPreExt i d (γ + Pi.single i 1) =
      diracPre i d (γ i + 1) (Function.update γ i 0) := by
    simp [diracPreExt, update_add_single_self]
  have hj : ∀ j ∈ univ.erase i, diracPreExt i d (γ + Pi.single j 1) =
      diracPre i d (γ i) (Function.update γ i 0 + Pi.single j 1) := fun j hj => by
    have hji := ne_of_mem_erase hj
    simp [diracPreExt, update_add_single_of_ne hji, hji]
  have hα : ∀ j ∈ univ.erase i, ((γ j : ℂ) + 1) = (((Function.update γ i 0) j : ℕ) : ℂ) + 1 :=
    fun j hj => by simp [Function.update, ne_of_mem_erase hj]
  rw [sum_congr rfl fun j hjm => by rw [hj j hjm, hα j hjm], hi, diracPre]
  have hu : Function.update (Function.update γ i 0) i (γ i) = γ := by simp
  have hn : ((γ i : ℂ) + 1) ≠ 0 := by norm_cast
  rw [hu, mul_smul_comm, smul_smul, mul_inv_cancel₀ hn, one_smul, ← mul_assoc,
    cliffordE_mul_self, neg_one_mul, neg_sub, sub_add_cancel]

private theorem sum_update_of_eq_zero (i : Fin m) {α : Fin m → ℕ} (hα : α i = 0) (n : ℕ) :
    ∑ k, Function.update α i n k = ∑ k, α k + n := by
  have h := sum_update_zero_add i (Function.update α i n)
  have hu : Function.update α i 0 = α := by rw [← hα]; exact Function.update_eq_self i α
  simp only [Function.update_idem, Function.update_self, hu] at h
  exact h.symm

private theorem degree_eq_of_diracPre_ne_zero (i : Fin m) {d : (Fin m → ℕ) → ComplexClifford m}
    {j : ℕ}
    (hd : d ∈ homCoeff m j) :
    ∀ n α, α i = 0 → diracPre i d n α ≠ 0 → ∑ k, α k + n = j + 1 := by
  intro n
  induction n with
  | zero => intro α _ h; exact absurd rfl h
  | succ n ih =>
    intro α hαi h
    rw [diracPre] at h
    by_cases hdn : d (Function.update α i n) = 0
    · rw [hdn, sub_zero] at h
      have hs : ∑ k ∈ univ.erase i, ((α k : ℂ) + 1) •
          (cliffordE k * diracPre i d n (α + Pi.single k 1)) ≠ 0 := fun h0 => h (by simp [h0])
      obtain ⟨k, hk, hkne⟩ := exists_ne_zero_of_sum_ne_zero hs
      have hc : diracPre i d n (α + Pi.single k 1) ≠ 0 := fun h0 => hkne (by simp [h0])
      have := ih _ (by simp [hαi, Ne.symm (ne_of_mem_erase hk)]) hc
      rw [sum_add_single] at this
      omega
    · have := sum_update_of_eq_zero i hαi n
      by_contra hne
      exact hdn (hd _ (by omega))

private theorem diracPreExt_mem_homCoeff (i : Fin m) {d : (Fin m → ℕ) → ComplexClifford m} {j : ℕ}
    (hd : d ∈ homCoeff m j) : diracPreExt i d ∈ homCoeff m (j + 1) := fun β hβ => by
  by_contra h
  have := degree_eq_of_diracPre_ne_zero i hd (β i) _ (by simp) h
  rw [sum_update_zero_add] at this
  exact hβ this

/-- **`∂_ξ : 𝒫_{j+1} → 𝒫_j` is onto** (`m ≥ 1`). -/
theorem surjective_diracXiCoeff (hm : 0 < m) (j : ℕ) {d : (Fin m → ℕ) → ComplexClifford m}
    (hd : d ∈ homCoeff m j) : ∃ c ∈ homCoeff m (j + 1), diracXiCoeff c = d :=
  ⟨diracPreExt ⟨0, hm⟩ d, diracPreExt_mem_homCoeff _ hd, diracXiCoeff_diracPreExt _ d⟩

/-! ## `Δ_ξ` is onto -/

/-- The coefficients of `ξ^{α + nε_i}` (`α_i = 0`) of a preimage of `Q = ∑_γ ξ^γ d_γ` under
`Δ_ξ`: `C 0 = C 1 = 0`, `C (n + 2) α = ((n + 1)(n + 2))⁻¹ (d_{α + nε_i} −
∑_{k ≠ i} (α_k + 1)(α_k + 2) C n (α + 2ε_k))`. -/
private noncomputable def lapPre (i : Fin m) (d : (Fin m → ℕ) → ComplexClifford m) :
    ℕ → (Fin m → ℕ) → ComplexClifford m
  | 0, _ => 0
  | 1, _ => 0
  | n + 2, α => (((n : ℂ) + 1) * ((n : ℂ) + 2))⁻¹ • (d (Function.update α i n) -
      ∑ k ∈ univ.erase i, (((α k : ℂ) + 1) * ((α k : ℂ) + 2)) •
        lapPre i d n (α + Pi.single k 1 + Pi.single k 1))

/-- The preimage under `Δ_ξ`. -/
private noncomputable def lapPreExt (i : Fin m) (d : (Fin m → ℕ) → ComplexClifford m)
    (β : Fin m → ℕ) : ComplexClifford m :=
  lapPre i d (β i) (Function.update β i 0)

/-- **`Δ_ξ` of the preimage is `Q`**. -/
private theorem lapXiCoeff_lapPreExt (i : Fin m) (d : (Fin m → ℕ) → ComplexClifford m) :
    lapXiCoeff (lapPreExt i d) = d := by
  funext γ
  rw [lapXiCoeff, ← add_sum_erase _ _ (mem_univ i)]
  have hi : lapPreExt i d (γ + Pi.single i 1 + Pi.single i 1) =
      lapPre i d (γ i + 2) (Function.update γ i 0) := by
    simp [lapPreExt, update_add_single_self]
  have hj : ∀ j ∈ univ.erase i, lapPreExt i d (γ + Pi.single j 1 + Pi.single j 1) =
      lapPre i d (γ i) (Function.update γ i 0 + Pi.single j 1 + Pi.single j 1) := fun j hj => by
    have hji := ne_of_mem_erase hj
    simp [lapPreExt, update_add_single_of_ne hji, hji]
  have hα : ∀ j ∈ univ.erase i, ((γ j : ℂ) + 1) * ((γ j : ℂ) + 2) =
      ((((Function.update γ i 0) j : ℕ) : ℂ) + 1) * ((((Function.update γ i 0) j : ℕ) : ℂ) + 2) :=
    fun j hj => by simp [Function.update, ne_of_mem_erase hj]
  rw [sum_congr rfl fun j hjm => by rw [hj j hjm, hα j hjm], hi, lapPre]
  have hu : Function.update (Function.update γ i 0) i (γ i) = γ := by simp
  have hn : ((γ i : ℂ) + 1) * ((γ i : ℂ) + 2) ≠ 0 := by
    apply mul_ne_zero <;> norm_cast
  rw [hu, smul_smul, mul_inv_cancel₀ hn, one_smul, sub_add_cancel]

private theorem degree_eq_of_lapPre_ne_zero (i : Fin m) {d : (Fin m → ℕ) → ComplexClifford m}
    {j : ℕ}
    (hd : d ∈ homCoeff m j) :
    ∀ n α, α i = 0 → lapPre i d n α ≠ 0 → ∑ k, α k + n = j + 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro α hαi h
    match n, ih, h with
    | 0, _, h => exact absurd rfl h
    | 1, _, h => exact absurd rfl h
    | n + 2, ih, h =>
      rw [lapPre] at h
      by_cases hdn : d (Function.update α i n) = 0
      · rw [hdn, zero_sub] at h
        have hs : ∑ k ∈ univ.erase i, (((α k : ℂ) + 1) * ((α k : ℂ) + 2)) •
            lapPre i d n (α + Pi.single k 1 + Pi.single k 1) ≠ 0 :=
          fun h0 => h (by simp [h0])
        obtain ⟨k, hk, hkne⟩ := exists_ne_zero_of_sum_ne_zero hs
        have hc : lapPre i d n (α + Pi.single k 1 + Pi.single k 1) ≠ 0 :=
          fun h0 => hkne (by simp [h0])
        have := ih n (by omega) _ (by simp [hαi, Ne.symm (ne_of_mem_erase hk)]) hc
        rw [sum_add_single, sum_add_single] at this
        omega
      · have := sum_update_of_eq_zero i hαi n
        by_contra hne
        exact hdn (hd _ (by omega))

private theorem lapPreExt_mem_homCoeff (i : Fin m) {d : (Fin m → ℕ) → ComplexClifford m} {j : ℕ}
    (hd : d ∈ homCoeff m j) : lapPreExt i d ∈ homCoeff m (j + 2) := fun β hβ => by
  by_contra h
  have := degree_eq_of_lapPre_ne_zero i hd (β i) _ (by simp) h
  rw [sum_update_zero_add] at this
  exact hβ this

/-- **`Δ_ξ : 𝒫_{j+2} → 𝒫_j` is onto** (`m ≥ 1`). -/
theorem surjective_lapXiCoeff (hm : 0 < m) (j : ℕ) {d : (Fin m → ℕ) → ComplexClifford m}
    (hd : d ∈ homCoeff m j) : ∃ c ∈ homCoeff m (j + 2), lapXiCoeff c = d :=
  ⟨lapPreExt ⟨0, hm⟩ d, lapPreExt_mem_homCoeff _ hd, lapXiCoeff_lapPreExt _ d⟩

/-! ## The kernels of `∂_ξⁿ` and of `Δ_ξⁿ` -/

/-- **The kernel of `∂_ξⁿ` on `𝒫_{j+n}`** (`m ≥ 1`): its dimension is
`2^m (C(m + j + n − 1, j + n) − C(m + j − 1, j))`. -/
theorem finrank_kerDiracPow (hm : 0 < m) (n j : ℕ) :
    Module.finrank ℂ (homCoeff m (j + n) ⊓ LinearMap.ker (diracXiLin ^ n) : Submodule ℂ _) =
      2 ^ m * ((m + (j + n) - 1).choose (j + n) - (m + j - 1).choose j) := by
  have h := finrank_inf_ker_pow_add (L := diracXiLin) (s := 1)
    (fun _ _ => diracXiCoeff_homCoeff) (fun j _ hd => surjective_diracXiCoeff hm j hd) n j
  rw [one_mul, finrank_homCoeff, finrank_homCoeff] at h
  rw [Nat.mul_sub]
  omega

/-- **The kernel of `Δ_ξⁿ` on `𝒫_{j+2n}`** (`m ≥ 1`): its dimension is
`2^m (C(m + j + 2n − 1, j + 2n) − C(m + j − 1, j))`. -/
theorem finrank_kerLapPow (hm : 0 < m) (n j : ℕ) :
    Module.finrank ℂ (homCoeff m (j + 2 * n) ⊓ LinearMap.ker (lapXiLin ^ n) : Submodule ℂ _) =
      2 ^ m * ((m + (j + 2 * n) - 1).choose (j + 2 * n) - (m + j - 1).choose j) := by
  have h := finrank_inf_ker_pow_add (L := lapXiLin) (s := 2)
    (fun _ _ => lapXiCoeff_homCoeff) (fun j _ hd => surjective_lapXiCoeff hm j hd) n j
  rw [finrank_homCoeff, finrank_homCoeff] at h
  rw [Nat.mul_sub]
  omega

/-- **Below degree `n`, `∂_ξⁿ` vanishes on `𝒫_j`**. -/
theorem inf_ker_diracPow_of_lt {n j : ℕ} (hj : j < n) :
    (homCoeff m j ⊓ LinearMap.ker (diracXiLin ^ n) : Submodule ℂ _) = homCoeff m j :=
  inf_eq_left.2 fun _ hc => LinearMap.mem_ker.2
    (pow_eq_zero_of_homCoeff_of_lt (s := 1) (fun _ _ => diracXiCoeff_homCoeff) (by omega) hc)

/-- **Below degree `2n`, `Δ_ξⁿ` vanishes on `𝒫_j`**. -/
theorem inf_ker_lapPow_of_lt {n j : ℕ} (hj : j < 2 * n) :
    (homCoeff m j ⊓ LinearMap.ker (lapXiLin ^ n) : Submodule ℂ _) = homCoeff m j :=
  inf_eq_left.2 fun _ hc => LinearMap.mem_ker.2
    (pow_eq_zero_of_homCoeff_of_lt (s := 2) (fun _ _ => lapXiCoeff_homCoeff) hj hc)

end DivisionByX
