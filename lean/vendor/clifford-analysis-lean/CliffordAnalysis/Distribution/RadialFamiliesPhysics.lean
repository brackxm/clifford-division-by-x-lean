/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.NormalizedFamilies

/-!
# Physics in `ℝ³` and the appendices of [Bra24a]

[Bra24a, §12, Appendices 1–2]. An action that is a class (`x⁻¹`, `r⁻²`) is stated as membership
of the source's value.

* §12.1 — `isScalarD_diracD_distU`: `∂ ∧ U_λ = 0` for all `λ ∈ ℂ` (`∂U_λ` is scalar);
* §12.2 — Lemma 3: `coordMulD_coordMulD_lapD_deltaD` (`xⱼ²Δδ = 2δ`, `xⱼxₖΔδ = 0`),
  `normSqMulD_lapD_deltaD` (`r²Δδ = 2mδ`), `smul_lapD_deltaD_mem_divNormSq`
  (`r⁻²δ ∋ (1/(2m))Δδ`, `(xⱼ²/r²)δ ∋ (1/m)δ`, `(xⱼxₖ/r²)δ ∋ 0`); `coordDerivD_coordDerivD_distT_neg_one_three` — (109), (110) at
  `m = 3` (`sphereArea_three` of `ClassicalAnalysis/Sphere/Polar.lean`: `a₃ = 4π`), which with Lemma 3 are
  (111), (112) (`exists_coordDerivD_coordDerivD_distT_neg_one_three`, with a member of the class `(xⱼxₖ/r²)δ`);
* §12.3 — `diracD_distT_neg_three_three`: `∂T_{−3} = −3U_{−4} − (4π/3)∂δ`, `(1/3)∂δ ∈ x⁻¹δ`, and the radial
  signumdistribution `−ω(∂T_{−3})`;
* §12.4 — `vecDotD`, `vecWedgeD` (`p·T = ½(pT + Tp)`, `T ∧ p = ½(Tp − pT)`), the dipole potential
  `φ = −p·U_{−m+1}` (`dipolePotential_eq`: `φ = ΣⱼpⱼxⱼT_{−m}`), `lapD_dipolePotential`
  (`Δφ = −a_m p·∂δ`), `coordDerivD_dipolePotential` (`∂ᵢφ`), `dipoleField_eq`, `dipoleField_three`
  (`E = −∂φ = −pT_{−m} − m(p·x)U_{−m−1} − (1/m)a_mδp`), `diracD_dipoleField` (`∂E = −a_m(p·∂)δ`,
  `E∂ = ∂E`, so `∂ ∧ E = 0`), `diracD_dipoleField_eq_sum`; the magnetic dipole
  `magneticDipoleField` (`B = (∇∘(x/r^m))M − (M∘∇)(x/r^m)`), `magneticDipoleField_eq`,
  `magneticDipoleField_three`, `diracD_magneticDipoleField` (`∂B = a_m∂δ ∧ M`);
  `rightVecMulD_vecDotD_distU` (`(p·U_λ)x = (p·x)U_λ`), `diracD_dipoleField_eq_lapD`
  (`∂E = Δφ = −p·ΔU_{−m+1}`), `neg_diracD_distU_one_sub_and_sum` (`∇∘(x/r^m) = a_mδ`,
  `(M∘∇)(x/r^m) = T_{−m}M − m(M∘x)U_{−m−1} + (1/m)a_mδM`);
* §12.5 — `coordDerivD_coordDerivD_distT_one_sub`, `coordDerivD_coordDerivD_distT_neg_two`
  (`∂ᵢ∂ⱼT_{−m+1}`, `∂ᵢ∂ⱼ(1/r²)`), `coordMulD_coordMulD_divNormSq_sq_deltaD`,
  `coordMulD_coordMulD_divNormSq_sq_deltaD_three` (`ωᵢωⱼr⁻²δ ∋ (1/15)∂ᵢ∂ⱼδ`,
  `ωᵢ²r⁻²δ ∋ (1/30)Δδ + (1/15)∂ᵢ²δ`);
* §12.6 — `coordDerivD_coordMulD_distT_neg`, `coordDerivD_coordMulD_distT_neg_three_three`,
  `coordDerivD_coordMulD_coordMulD_distT`: (114), (115) through `ωⱼˢT_{−m+1} = xⱼT_{−m}` and
  `ωⱼωₖT_{−m+1} = xⱼxₖT_{−m−1}`.

Appendix 1 (Lemmas 4–6, (116), the monomial pseudofunction) is in
`ClassicalAnalysis/RadialDistribution/FinitePartRadialComplex.lean`.

Misprint refuted (D25): p. 98, the third line of the computation of `∂E`, `½a_mΣⱼpⱼxⱼΔδ`, has
the wrong sign (`diracD_dipoleField_printed`; the first, second and last lines are right).
Misprint corrected: p. 106, the second bullet of Lemma 6 `⟨Fp x₊ⁿ, φ/x^k⟩ = ⟨Fp x₊^{μ−k}, φ⟩` for
`⟨Fp x₊^{n−k}, φ⟩`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped Distributions ContDiff

namespace CliffordAnalysis

open ClassicalAnalysis

variable {m : ℕ}

/-! ## §12.1: `∂ ∧ U_λ = 0` -/

/-- **[Bra24a, §12.1]**: `∂ ∧ U_λ = 0` for all `λ ∈ ℂ`, i.e. `∂U_λ` is a scalar distribution
(`∂U_{−m+1} = −a_mδ` among them). -/
theorem isScalarD_diracD_distU (hm : 0 < m) (s : ℂ) : IsScalarD (diracD (distU m s)) := by
  by_cases h1 : ∃ l : ℕ, s = -(m : ℂ) - 2 * l - 1
  · obtain ⟨l, rfl⟩ := h1
    rw [diracD_distU_exceptional hm l]
    have := isScalarD_diracDeltaPow_even (m := m) (l + 1)
    rw [show 2 * (l + 1) = 2 * l + 2 by ring] at this
    exact ((isScalarD_distT _).smul _).add (this.smul _)
  · by_cases h2 : s = 1 - m
    · rw [h2, diracD_distU_one_sub]
      exact isScalarD_deltaD.smul _
    · have hs : ∀ l : ℕ, s ≠ -(m : ℂ) - 2 * l + 1 := by
        intro l h
        rcases l with _ | l
        · exact h2 (by push_cast at h; linear_combination h)
        · exact h1 ⟨l, by push_cast at h; linear_combination h⟩
      rw [diracD_distU hs]
      exact (isScalarD_distT _).smul _

/-! ## §12.2: Lemma 3 and (109)–(112) -/

/-- **[Bra24a, Lemma 3 (i), (ii)]**: `xⱼ²Δδ = 2δ` and `xⱼxₖΔδ = 0` for `j ≠ k`. -/
theorem coordMulD_coordMulD_lapD_deltaD (j k : Fin m) :
    coordMulD k (coordMulD j (lapD (deltaD m))) = if j = k then (2 : ℂ) • deltaD m else 0 := by
  have h := coordMulD_lapD_iterate_deltaD (m := m) j 0
  simp only [zero_add, Function.iterate_one, Function.iterate_zero, id_eq, Nat.cast_zero,
    mul_zero] at h
  rw [h, map_smul, coordMulD_coordDerivD_deltaD]
  by_cases hjk : j = k
  · subst hjk; simp
  · simp [hjk, Ne.symm hjk]

/-- **[Bra24a, Lemma 3 (iii)]**: `r²Δδ = 2mδ`. -/
theorem normSqMulD_lapD_deltaD :
    normSqMulD (lapD (deltaD m)) = (2 * (m : ℂ)) • deltaD m := by
  rw [normSqMulD_apply]
  simp only [coordMulD_coordMulD_lapD_deltaD, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [mul_comm]

/-- **[Bra24a, Lemma 3 (iv)–(vi)]**: `r⁻²δ ∋ (1/(2m))Δδ`, and for this member `S`,
`xⱼ²S = (1/m)δ` (`(xⱼ²/r²)δ = (1/m)δ`) and `xⱼxₖS = 0` for `j ≠ k` (`(xⱼxₖ/r²)δ = 0`). -/
theorem smul_lapD_deltaD_mem_divNormSq (hm : 0 < m) (j k : Fin m) :
    ((1 / (2 * m) : ℂ)) • lapD (deltaD m) ∈ divNormSq (deltaD m) ∧
      coordMulD k (coordMulD j (((1 / (2 * m) : ℂ)) • lapD (deltaD m))) =
        if j = k then ((1 / m : ℂ)) • deltaD m else 0 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  refine ⟨?_, ?_⟩
  · rw [mem_divNormSq, map_smul, normSqMulD_lapD_deltaD, smul_smul,
      show 1 / (2 * (m : ℂ)) * (2 * m) = 1 by field_simp, one_smul]
  · rw [map_smul, map_smul, coordMulD_coordMulD_lapD_deltaD]
    split_ifs
    · rw [smul_smul]; congr 1; field_simp
    · rw [smul_zero]

/-- **[Bra24a, (109), (110)]**, `m = 3`: `∂ₖ∂ⱼ(1/r) = 3xₖxⱼ/r⁵` (`j ≠ k`) and
`∂ⱼ²(1/r) = 3xⱼ²/r⁵ − 1/r³ − (4π/3)δ`, i.e. `∂ₖ∂ⱼT_{−1} = 3xₖxⱼT_{−5}` and
`∂ⱼ²T_{−1} = 3xⱼ²T_{−5} − T_{−3} − (4π/3)δ`. With Lemma 3 (`(xⱼ²/r²)δ ∋ (1/3)δ`,
`(xⱼxₖ/r²)δ ∋ 0`) these are the formulas (111), (112) with `−4π(xⱼxₖ/r²)δ`. -/
theorem coordDerivD_coordDerivD_distT_neg_one_three (j k : Fin 3) :
    coordDerivD k (coordDerivD j (distT 3 (-1))) =
      (3 : ℂ) • coordMulD k (coordMulD j (distT 3 (-5))) +
        if j = k then -distT 3 (-3) - ((4 * Real.pi / 3 : ℝ) : ℂ) • deltaD 3 else 0 := by
  have h := coordDerivD_coordDerivD_distT_two_sub (m := 3) (by norm_num) j k
  rw [show (2 : ℂ) - ((3 : ℕ) : ℂ) = -1 by norm_num,
    show -((3 : ℕ) : ℂ) - 2 = -5 by norm_num, show -((3 : ℕ) : ℂ) = -3 by norm_num,
    sphereArea_three] at h
  rw [h]
  congr 1
  · norm_num
  · split_ifs
    · congr 1
      · norm_num
      · congr 1; push_cast; ring
    · rfl

/-- **[Bra24a, (111), (112)]**, `m = 3`: the formulas of the physics literature with the class
`(xⱼxₖ/r²)δ`: a member `S` of `r⁻²(xⱼxₖδ)` gives
`∂ₖ∂ⱼ(1/r) = 3xₖxⱼ/r⁵ − 4πS` (`j ≠ k`) and `∂ⱼ²(1/r) = 3xⱼ²/r⁵ − 4πS − 1/r³`; by Lemma 3 they
coincide with (109), (110). -/
theorem exists_coordDerivD_coordDerivD_distT_neg_one_three (j k : Fin 3) :
    ∃ S ∈ divNormSq (coordMulD k (coordMulD j (deltaD 3))),
      coordDerivD k (coordDerivD j (distT 3 (-1))) =
        (3 : ℂ) • coordMulD k (coordMulD j (distT 3 (-5))) - ((4 * Real.pi : ℝ) : ℂ) • S -
          if j = k then distT 3 (-3) else 0 := by
  have hL := smul_lapD_deltaD_mem_divNormSq (m := 3) (by norm_num) j k
  refine ⟨coordMulD k (coordMulD j ((1 / (2 * ((3 : ℕ) : ℂ)) : ℂ) • lapD (deltaD 3))), ?_, ?_⟩
  · rw [mem_divNormSq, normSqMulD_coordMulD, normSqMulD_coordMulD, hL.1]
  · rw [coordDerivD_coordDerivD_distT_neg_one_three, hL.2]
    split_ifs
    · push_cast; match_scalars <;> ring
    · simp

/-! ## §12.3: (113) -/

/-- **[Bra24a, (113)]**, `m = 3`: `∂T_{−3} = −3U_{−4} − (4π/3)∂δ`, with `(1/3)∂δ ∈ x⁻¹δ` (so
`−(4π/3)∂δ = 4π(ω/r)δ`), and `−ω(∂T_{−3}) = −3ˢT_{−4} + (4π/3)ω∂δ`, the radial
signumdistribution `g(r)` (`∇(1/r³) = −3e_r/r⁴ + 4π e_rδ/r`). -/
theorem diracD_distT_neg_three_three :
    diracD (distT 3 (-3)) = -(3 : ℂ) • distU 3 (-4) - ((4 * Real.pi / 3 : ℝ) : ℂ) •
        diracDeltaPow 3 1 ∧
      ((1 / 3 : ℂ)) • diracDeltaPow 3 1 ∈ divX (deltaD 3) ∧
      -vee (diracD (distT 3 (-3))) = -(3 : ℂ) • signumT 3 (-4) +
        ((4 * Real.pi / 3 : ℝ) : ℂ) • omegaD (diracDeltaPow 3 1) := by
  have h := (dirac_distT_neg (m := 3) (by norm_num)).2.2.1
  rw [show -((3 : ℕ) : ℂ) = -3 by norm_num, show (-3 : ℂ) - 1 = -4 by norm_num,
    sphereArea_three] at h
  simp only [Nat.cast_ofNat] at h
  have h' : diracD (distT 3 (-3)) = -(3 : ℂ) • distU 3 (-4) - ((4 * Real.pi / 3 : ℝ) : ℂ) •
      diracDeltaPow 3 1 := by
    rw [h]
  refine ⟨h', ?_, ?_⟩
  · rw [mem_divX, map_smul, vecMulD_diracDeltaPow_one, smul_smul]
    norm_num
  · rw [h', map_sub, map_smul, map_smul, vee_distU, omegaD]
    module

/-! ## §12.4: the electric and the magnetic dipole -/

/-- **The inner product with a constant vector** [Bra24a, §12.4]: `p·T = ½(pT + Tp)`, `p` the
Clifford vector `Σⱼpⱼeⱼ` (`cliffordVec`); on vectors, `p·x = −Σⱼpⱼxⱼ`. -/
def vecDotD (p : EuclideanPoint m) : CliffordDist m →ₗ[ℂ] CliffordDist m :=
  (1 / 2 : ℂ) • (lmulD (cliffordVec m p) + rmulD (cliffordVec m p))

/-- **The outer product with a constant vector** [Bra24a, §12.4]: `T ∧ p = ½(Tp − pT)`. -/
def vecWedgeD (p : EuclideanPoint m) : CliffordDist m →ₗ[ℂ] CliffordDist m :=
  (1 / 2 : ℂ) • (rmulD (cliffordVec m p) - lmulD (cliffordVec m p))

theorem lmulD_cliffordVec (p : EuclideanPoint m) (T : CliffordDist m) :
    lmulD (cliffordVec m p) T = ∑ j, ((p j : ℝ) : ℂ) • lmulD (cliffordE j) T := by
  ext φ
  simp [cliffordVec, Finset.sum_mul, LinearMap.sum_apply]

theorem rmulD_cliffordVec (p : EuclideanPoint m) (T : CliffordDist m) :
    rmulD (cliffordVec m p) T = ∑ j, ((p j : ℝ) : ℂ) • rmulD (cliffordE j) T := by
  ext φ
  simp [cliffordVec, Finset.mul_sum, LinearMap.sum_apply]

theorem vecDotD_eq_sum (p : EuclideanPoint m) (T : CliffordDist m) :
    vecDotD p T = (1 / 2 : ℂ) •
      ∑ j, ((p j : ℝ) : ℂ) • (lmulD (cliffordE j) T + rmulD (cliffordE j) T) := by
  simp only [vecDotD, LinearMap.smul_apply, LinearMap.add_apply, lmulD_cliffordVec,
    rmulD_cliffordVec, smul_add, Finset.sum_add_distrib]

/-- `p·U_λ = −ΣⱼpⱼxⱼT_{λ−1}`. -/
theorem vecDotD_distU (p : EuclideanPoint m) (s : ℂ) :
    vecDotD p (distU m s) = -∑ j, ((p j : ℝ) : ℂ) • coordMulD j (distT m (s - 1)) := by
  rw [vecDotD_eq_sum]
  simp only [lmulD_add_rmulD_distU, smul_smul, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← neg_smul]; congr 1; ring

/-- `p·∂S = −Σⱼpⱼ∂ⱼS` for scalar `S`. -/
theorem vecDotD_diracD {S : CliffordDist m} (hS : IsScalarD S) (p : EuclideanPoint m) :
    vecDotD p (diracD S) = -∑ j, ((p j : ℝ) : ℂ) • coordDerivD j S := by
  rw [vecDotD_eq_sum]
  simp only [lmulD_add_rmulD_diracD hS, smul_smul, Finset.smul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← neg_smul]; congr 1; ring

theorem lapD_vecDotD (p : EuclideanPoint m) (T : CliffordDist m) :
    lapD (vecDotD p T) = vecDotD p (lapD T) := by
  simp only [vecDotD, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, lapD_apply,
    map_sum, lmulD_coordDerivD, rmulD_coordDerivD, smul_add, Finset.smul_sum,
    Finset.sum_add_distrib]

/-- **[Bra24a, §12.4]**: the dipole potential `φ = p∘x/r^m = −p·U_{−m+1}` is the scalar
`ΣⱼpⱼxⱼT_{−m}`. -/
theorem dipolePotential_eq (p : EuclideanPoint m) :
    -vecDotD p (distU m (1 - m)) = ∑ j, ((p j : ℝ) : ℂ) • coordMulD j (distT m (-(m : ℂ))) := by
  rw [vecDotD_distU, neg_neg, show (1 : ℂ) - m - 1 = -(m : ℂ) by ring]

theorem isScalarD_dipolePotential (p : EuclideanPoint m) :
    IsScalarD (-vecDotD p (distU m (1 - m))) := by
  rw [dipolePotential_eq]
  exact IsScalarD.sum _ fun j => ((isScalarD_distT _).coordMulD j).smul _

/-- **[Bra24a, §12.4]**: `ΔU_{−m+1} = a_m∂δ`, so `Δφ = −a_m p·∂δ` for `φ = −p·U_{−m+1}`. -/
theorem lapD_dipolePotential (p : EuclideanPoint m) :
    lapD (-vecDotD p (distU m (1 - m))) =
      -(((sphereArea m : ℝ) : ℂ) • vecDotD p (diracDeltaPow m 1)) := by
  rw [map_neg, lapD_vecDotD, lapD_distU_one_sub, map_smul]

/-- **[Bra24a, §12.4]**: `∂_{xᵢ}φ = pᵢT_{−m} + mxᵢ(p·U_{−m−1}) + (1/m)a_m pᵢδ` for
`φ = −p·U_{−m+1}`. -/
theorem coordDerivD_dipolePotential (hm : 0 < m) (p : EuclideanPoint m) (i : Fin m) :
    coordDerivD i (-vecDotD p (distU m (1 - m))) =
      ((p i : ℝ) : ℂ) • distT m (-(m : ℂ)) +
        (m : ℂ) • coordMulD i (vecDotD p (distU m (-(m : ℂ) - 1))) +
        ((sphereArea m / m * p i : ℝ) : ℂ) • deltaD m := by
  have h := coordDerivD_distT_exceptional hm 0 i
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, Function.iterate_zero, id_eq,
    cmlCoeff_zero hm] at h
  rw [dipolePotential_eq, vecDotD_distU, show -(m : ℂ) - 1 - 1 = -(m : ℂ) - 2 by ring]
  simp only [map_sum, map_smul, map_neg, coordDerivD_coordMulD, h, map_sub,
    coordMulD_coordDerivD_deltaD, smul_add, Finset.sum_add_distrib, smul_ite, smul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, coordMulD_comm i, smul_sub, smul_neg,
    Finset.sum_sub_distrib, apply_ite (fun T : CliffordDist m => -T), neg_zero,
    Finset.smul_sum, smul_smul]
  rw [← Finset.sum_neg_distrib, Finset.sum_congr rfl fun x _ => (neg_smul _ _).symm]
  rw [Finset.sum_congr rfl fun x _ =>
    congrArg (· • coordMulD x (coordMulD i (distT m (-(m : ℂ) - 2))))
    (show -((m : ℂ) * (p x : ℂ)) = (p x : ℂ) * -m by ring)]
  push_cast
  module

/-- **[Bra24a, §12.4]**: the electric field `E = −∇φ = −∂φ` of the dipole is
`E = −pT_{−m} − m(p·x)U_{−m−1} − (1/m)a_mδp`, with `p·x = −Σⱼpⱼxⱼ`. -/
theorem dipoleField_eq (hm : 0 < m) (p : EuclideanPoint m) :
    -diracD (-vecDotD p (distU m (1 - m))) =
      -lmulD (cliffordVec m p) (distT m (-(m : ℂ))) +
        (m : ℂ) • ∑ j, ((p j : ℝ) : ℂ) • coordMulD j (distU m (-(m : ℂ) - 1)) -
        ((sphereArea m / m : ℝ) : ℂ) • lmulD (cliffordVec m p) (deltaD m) := by
  have h := diracD_distT_exceptional hm 0
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, zero_add, pow_one,
    cmlCoeff_zero hm] at h
  have hx : ∀ j, coordMulD j (diracDeltaPow m 1) = -lmulD (cliffordE j) (deltaD m) := fun j => by
    rw [show diracDeltaPow m 1 = diracD (deltaD m) from rfl, coordMulD_diracD, coordMulD_deltaD,
      map_zero, zero_sub]
  have hd : ∀ j, diracD (coordMulD j (distT m (-(m : ℂ)))) =
      coordMulD j (diracD (distT m (-(m : ℂ)))) + lmulD (cliffordE j) (distT m (-(m : ℂ))) :=
    fun j => by rw [coordMulD_diracD]; abel
  rw [dipolePotential_eq, lmulD_cliffordVec, lmulD_cliffordVec, map_sum]
  simp only [map_smul, hd, h, map_add, hx, Finset.smul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  module

/-- **[Bra24a, §12.4]**: `∂E = −a_m(p·∂)δ`, and `E∂ = ∂E`: `∂·E = ½(∂E + E∂) = −a_m(p·∂)δ` and
`∂ ∧ E = ½(∂E − E∂) = 0`. -/
theorem diracD_dipoleField (p : EuclideanPoint m) :
    diracD (-diracD (-vecDotD p (distU m (1 - m)))) =
        -(((sphereArea m : ℝ) : ℂ) • vecDotD p (diracDeltaPow m 1)) ∧
      rightDiracD (-diracD (-vecDotD p (distU m (1 - m)))) =
        diracD (-diracD (-vecDotD p (distU m (1 - m)))) := by
  refine ⟨?_, ?_⟩
  · rw [map_neg, ← lapD_eq_neg_diracD_diracD, lapD_dipolePotential]
  · rw [map_neg, rightDiracD_diracD_of_isScalarD (isScalarD_dipolePotential p),
      map_neg diracD (diracD _)]

/-- **[Bra24a, §12.4, p. 98]**, the third line of the computation of `∂E`, corrected:
`∂E = −½a_mΣⱼpⱼxⱼΔδ`, which is the printed last line `−a_m(p·∂)δ`. -/
theorem diracD_dipoleField_eq_sum (p : EuclideanPoint m) :
    diracD (-diracD (-vecDotD p (distU m (1 - m)))) =
      -((sphereArea m / 2 : ℝ) : ℂ) • ∑ j, ((p j : ℝ) : ℂ) • coordMulD j (lapD (deltaD m)) := by
  have hx : ∀ j, coordMulD j (lapD (deltaD m)) = -(2 : ℂ) • coordDerivD j (deltaD m) :=
    fun j => by simpa using coordMulD_lapD_iterate_deltaD (m := m) j 0
  rw [(diracD_dipoleField p).1, show diracDeltaPow m 1 = diracD (deltaD m) from rfl,
    vecDotD_diracD isScalarD_deltaD]
  simp only [hx, smul_neg, Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  module

/-- **[Bra24a, §12.4, p. 98]** (misprint, D25): the printed third line `∂E = ½a_mΣⱼpⱼxⱼΔδ` has
the wrong sign; it fails for every nonzero `p` (witness `p = e₀`), see
`diracD_dipoleField_eq_sum`. -/
theorem diracD_dipoleField_printed (hm : 0 < m) :
    ¬ ∀ p : EuclideanPoint m, diracD (-diracD (-vecDotD p (distU m (1 - m)))) =
      ((sphereArea m / 2 : ℝ) : ℂ) • ∑ j, ((p j : ℝ) : ℂ) • coordMulD j (lapD (deltaD m)) := by
  intro h
  set i : Fin m := ⟨0, hm⟩
  have h1 := h (EuclideanSpace.single i 1)
  rw [diracD_dipoleField_eq_sum] at h1
  have hS : ∑ j, (((EuclideanSpace.single i (1 : ℝ) : EuclideanPoint m) j : ℝ) : ℂ) •
      coordMulD j (lapD (deltaD m)) = coordMulD i (lapD (deltaD m)) := by
    simp [PiLp.single_apply]
  rw [hS] at h1
  have hc : ((sphereArea m / 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (div_ne_zero (sphereArea_pos hm).ne' two_ne_zero)
  have h2 : (2 : ℂ) • (((sphereArea m / 2 : ℝ) : ℂ) • coordMulD i (lapD (deltaD m))) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    rw [neg_smul, neg_add_cancel]
  rw [smul_eq_zero, smul_eq_zero] at h2
  rcases h2 with h2 | h2 | h2
  · norm_num at h2
  · exact hc h2
  · have h3 := coordMulD_coordMulD_lapD_deltaD (m := m) i i
    rw [h2, map_zero] at h3
    simp only [↓reduceIte] at h3
    rw [eq_comm, smul_eq_zero] at h3
    rcases h3 with h3 | h3
    · norm_num at h3
    · exact deltaD_ne_zero h3

/-- **[Bra24a, §12.4]**, `m = 3`: `E = −(4π/3)δp + 3(p∘x)x/r⁵ − p/r³`, i.e.
`E = −pT_{−3} − 3(p·x)U_{−4} − (4π/3)δp`. -/
theorem dipoleField_three (p : EuclideanPoint 3) :
    -diracD (-vecDotD p (distU 3 (1 - 3))) =
      -lmulD (cliffordVec 3 p) (distT 3 (-3)) +
        (3 : ℂ) • ∑ j, ((p j : ℝ) : ℂ) • coordMulD j (distU 3 (-4)) -
        ((4 * Real.pi / 3 : ℝ) : ℂ) • lmulD (cliffordVec 3 p) (deltaD 3) := by
  have h := dipoleField_eq (m := 3) (by norm_num) p
  rw [sphereArea_three] at h
  convert h using 3
  norm_num

/-- **The magnetic dipole field** [Bra24a, §12.4]: `B = (∇∘(x/r^m))M − (M∘∇)(x/r^m)`, with
`x/r^m = U_{−m+1}`, `∇∘(x/r^m) = −[∂U_{−m+1}]₀ = −∂U_{−m+1}` (a scalar) and `M∘∇ = ΣⱼMⱼ∂ⱼ`;
for `m = 3` this is `∇ × (M × x/r³)`. -/
def magneticDipoleField (M : EuclideanPoint m) : CliffordDist m :=
  rmulD (cliffordVec m M) (-diracD (distU m (1 - m))) -
    ∑ j, ((M j : ℝ) : ℂ) • coordDerivD j (distU m (1 - m))

/-- **[Bra24a, §12.4]**: `B = ((m − 1)/m)a_mδM − T_{−m}M + m(M∘x)U_{−m−1}`. -/
theorem magneticDipoleField_eq (hm : 0 < m) (M : EuclideanPoint m) :
    magneticDipoleField M =
      (((m - 1) / m * sphereArea m : ℝ) : ℂ) • rmulD (cliffordVec m M) (deltaD m) -
        rmulD (cliffordVec m M) (distT m (-(m : ℂ))) +
        (m : ℂ) • ∑ j, ((M j : ℝ) : ℂ) • coordMulD j (distU m (-(m : ℂ) - 1)) := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [magneticDipoleField, diracD_distU_one_sub, neg_smul, neg_neg, rmulD_cliffordVec,
    rmulD_cliffordVec, rmulD_cliffordVec]
  simp only [coordDerivD_distU_one_sub hm, map_smul, Finset.smul_sum, smul_smul, smul_add,
    smul_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ((((m : ℝ) - 1) / m * sphereArea m : ℝ) : ℂ) =
      (sphereArea m : ℂ) - (sphereArea m / m : ℝ) := by
    push_cast; field_simp
  push_cast at e ⊢
  rw [e]
  module

/-- **[Bra24a, §12.4]**: `∂B = a_m∂δ ∧ M` (so `∂·B = 0` and `∂ ∧ B = a_m∂δ ∧ M`). -/
theorem diracD_magneticDipoleField (M : EuclideanPoint m) :
    diracD (magneticDipoleField M) =
      ((sphereArea m : ℝ) : ℂ) • vecWedgeD M (diracDeltaPow m 1) := by
  have hw : vecWedgeD M (diracDeltaPow m 1) =
      rmulD (cliffordVec m M) (diracDeltaPow m 1) - vecDotD M (diracDeltaPow m 1) := by
    simp only [vecWedgeD, vecDotD, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.add_apply]
    module
  rw [hw, show diracDeltaPow m 1 = diracD (deltaD m) from rfl, vecDotD_diracD isScalarD_deltaD,
    magneticDipoleField, map_sub, diracD_rmulD, map_sum]
  simp only [map_smul, diracD_coordDerivD, diracD_distU_one_sub, map_neg]
  have hsum : ∑ x, ((M x : ℝ) : ℂ) • -((sphereArea m : ℝ) : ℂ) • coordDerivD x (deltaD m) =
      -((sphereArea m : ℝ) : ℂ) • ∑ x, ((M x : ℝ) : ℂ) • coordDerivD x (deltaD m) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun x _ => smul_comm _ _ _
  rw [hsum]
  module

/-- **[Bra24a, §12.4]**, `m = 3`: `B = (8π/3)δM + 3(M∘x)x/r⁵ − M/r³`, i.e.
`B = (8π/3)δM − T_{−3}M + 3(M∘x)U_{−4}`. -/
theorem magneticDipoleField_three (M : EuclideanPoint 3) :
    magneticDipoleField M =
      ((8 * Real.pi / 3 : ℝ) : ℂ) • rmulD (cliffordVec 3 M) (deltaD 3) -
        rmulD (cliffordVec 3 M) (distT 3 (-3)) +
        (3 : ℂ) • ∑ j, ((M j : ℝ) : ℂ) • coordMulD j (distU 3 (-4)) := by
  have h := magneticDipoleField_eq (m := 3) (by norm_num) M
  rw [sphereArea_three] at h
  convert h using 3 <;> norm_num
  ring_nf

/-- **[Bra24a, §12.4, p. 97]**: `(p·U_λ)x = (p·x)U_λ`, with `p·x = −Σⱼpⱼxⱼ`. -/
theorem rightVecMulD_vecDotD_distU (p : EuclideanPoint m) (s : ℂ) :
    rightVecMulD (vecDotD p (distU m s)) = -∑ j, ((p j : ℝ) : ℂ) • coordMulD j (distU m s) := by
  rw [vecDotD_distU, map_neg, map_sum, distU_eq_sum (m := m) s]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [map_smul, map_sum, rightVecMulD_apply]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
  rw [← rmulD_coordMulD, coordMulD_comm k j]

/-- **[Bra24a, §12.4, p. 98]**: the divergence of the dipole field through the potential,
`∂E = −∂∂φ = Δφ = −p·ΔU_{−m+1} = −a_m p·∂δ`, for `E = −∂φ`, `φ = −p·U_{−m+1}`. -/
theorem diracD_dipoleField_eq_lapD (p : EuclideanPoint m) :
    diracD (-diracD (-vecDotD p (distU m (1 - m)))) = lapD (-vecDotD p (distU m (1 - m))) ∧
      lapD (-vecDotD p (distU m (1 - m))) = -vecDotD p (lapD (distU m (1 - m))) :=
  ⟨by rw [map_neg, diracD_diracD, neg_neg], by rw [map_neg, lapD_vecDotD]⟩

/-- **[Bra24a, §12.4, p. 99]**: `∇∘(x/r^m) = −[∂U_{−m+1}]₀ = a_mδ` and
`(M∘∇)(x/r^m) = ΣⱼMⱼ∂ⱼU_{−m+1} = T_{−m}M − m(ΣⱼMⱼxⱼ)U_{−m−1} + (1/m)a_mδM`. -/
theorem neg_diracD_distU_one_sub_and_sum (hm : 0 < m) (M : EuclideanPoint m) :
    -diracD (distU m (1 - m)) = ((sphereArea m : ℝ) : ℂ) • deltaD m ∧
      ∑ j, ((M j : ℝ) : ℂ) • coordDerivD j (distU m (1 - m)) =
        rmulD (cliffordVec m M) (distT m (-(m : ℂ))) -
          (m : ℂ) • ∑ j, ((M j : ℝ) : ℂ) • coordMulD j (distU m (-(m : ℂ) - 1)) +
          ((sphereArea m / m : ℝ) : ℂ) • rmulD (cliffordVec m M) (deltaD m) := by
  refine ⟨by rw [diracD_distU_one_sub, neg_smul, neg_neg], ?_⟩
  rw [rmulD_cliffordVec, rmulD_cliffordVec]
  simp only [coordDerivD_distU_one_sub hm, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.smul_sum, smul_smul]
  congr 1; congr 1
  · exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  · exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]

/-! ## §12.5 -/

/-- **[Bra24a, §12.5]**: `∂ₖ∂ⱼT_{−m+1} = (−m + 1)(−m − 1)xₖxⱼT_{−m−3}` for `j ≠ k` and
`∂ⱼ²T_{−m+1} = (−m + 1)(−m − 1)xⱼ²T_{−m−3} + (−m + 1)T_{−m−1}`, and
`ΔT_{−m+1} = (m − 1)T_{−m−1}`. -/
theorem coordDerivD_coordDerivD_distT_one_sub (j k : Fin m) :
    coordDerivD k (coordDerivD j (distT m (1 - m))) =
        ((-(m : ℂ) + 1) * (-(m : ℂ) - 1)) • coordMulD k (coordMulD j (distT m (-(m : ℂ) - 3))) +
          (if j = k then (-(m : ℂ) + 1) • distT m (-(m : ℂ) - 1) else 0) ∧
      lapD (distT m (1 - m)) = ((m : ℂ) - 1) • distT m (-(m : ℂ) - 1) := by
  have hs : ∀ l : ℕ, (1 : ℂ) - m ≠ -(m : ℂ) - 2 * l + 2 := fun l h => by
    have h' : (2 * l : ℂ) = 1 := by linear_combination h
    have : (2 * l : ℕ) = 1 := by exact_mod_cast h'
    omega
  refine ⟨?_, ?_⟩
  · rw [coordDerivD_coordDerivD_distT hs, show (1 : ℂ) - m - 4 = -(m : ℂ) - 3 by ring,
      show (1 : ℂ) - m - 2 = -(m : ℂ) - 1 by ring, show (1 : ℂ) - m = -(m : ℂ) + 1 by ring]
  · rw [lapD_distT hs, show (1 : ℂ) - m - 2 = -(m : ℂ) - 1 by ring]
    congr 1; ring

/-- **[Bra24a, §12.5]**, `m = 3`: `∂ᵢ∂ⱼ(1/r²) = 8xᵢxⱼ/r⁶ = 8ωᵢωⱼ/r⁴` for `i ≠ j` and
`∂ᵢ²(1/r²) = 8xᵢ²/r⁶ − 2/r⁴`, i.e. `∂ₖ∂ⱼT_{−2} = 8xₖxⱼT_{−6} − 2δⱼₖT_{−4}`; `ΔT_{−2} = 2T_{−4}`. -/
theorem coordDerivD_coordDerivD_distT_neg_two (j k : Fin 3) :
    coordDerivD k (coordDerivD j (distT 3 (-2))) =
        (8 : ℂ) • coordMulD k (coordMulD j (distT 3 (-6))) +
          (if j = k then -((2 : ℂ) • distT 3 (-4)) else 0) ∧
      lapD (distT 3 (-2)) = (2 : ℂ) • distT 3 (-4) := by
  have h := coordDerivD_coordDerivD_distT_one_sub (m := 3) j k
  norm_num at h
  exact h

/-- **[Bra24a, §12.5]**: with `r⁻⁴δ ∋ S = 1/(8m(m + 2)) ∂⁴δ` (`r²S = (1/(2m))Δδ ∈ r⁻²δ`, Lemma 3),
`ωⱼωₖ r⁻²δ = xⱼxₖ r⁻⁴δ ∋ xₖxⱼS = 1/(m(m + 2)) ∂ₖ∂ⱼδ` for `j ≠ k`, and
`ωⱼ² r⁻²δ ∋ 1/(2m(m + 2)) Δδ + 1/(m(m + 2)) ∂ⱼ²δ`. -/
theorem coordMulD_coordMulD_divNormSq_sq_deltaD (hm : 0 < m) (j k : Fin m) :
    normSqMulD ((1 / (8 * m * (m + 2)) : ℂ) • diracDeltaPow m 4) =
        (1 / (2 * m) : ℂ) • lapD (deltaD m) ∧
      coordMulD k (coordMulD j ((1 / (8 * m * (m + 2)) : ℂ) • diracDeltaPow m 4)) =
        (1 / (m * (m + 2)) : ℂ) • coordDerivD k (coordDerivD j (deltaD m)) +
          if j = k then (1 / (2 * m * (m + 2)) : ℂ) • lapD (deltaD m) else 0 := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (show m + 2 ≠ 0 by omega)
  have h4 : diracDeltaPow m 4 = lapD (lapD (deltaD m)) := by
    rw [show 4 = 2 * 2 by rfl, diracDeltaPow_two_mul]; norm_num
  have h1 : ∀ i, coordMulD i (lapD (deltaD m)) = -(2 : ℂ) • coordDerivD i (deltaD m) :=
    fun i => by simpa using coordMulD_lapD_iterate_deltaD (m := m) i 0
  have h2 : ∀ i, coordMulD i (lapD (lapD (deltaD m))) =
      -(4 : ℂ) • coordDerivD i (lapD (deltaD m)) := fun i => by
    have := coordMulD_lapD_iterate_deltaD (m := m) i 1
    norm_num at this
    rw [neg_smul]
    exact this
  have key : ∀ j k : Fin m, coordMulD k (coordMulD j (diracDeltaPow m 4)) =
      (8 : ℂ) • coordDerivD k (coordDerivD j (deltaD m)) +
        if j = k then (4 : ℂ) • lapD (deltaD m) else 0 := fun j k => by
    rw [h4, h2, map_smul, coordMulD_coordDerivD, h1, map_smul, coordDerivD_comm]
    by_cases hjk : j = k
    · subst hjk
      simp only [↓reduceIte]
      module
    · simp only [hjk, Ne.symm hjk, ↓reduceIte]
      module
  refine ⟨?_, ?_⟩
  · rw [map_smul, normSqMulD_apply]
    simp only [key, ↓reduceIte, Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← lapD_apply]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    match_scalars
    field_simp
    ring
  · rw [map_smul, map_smul, key]
    split_ifs
    · match_scalars <;> field_simp
      ring
    · match_scalars
      field_simp

/-- **[Bra24a, §12.5]**, `m = 3`: `ωᵢωⱼ r⁻²δ ∋ (1/15)∂ᵢ∂ⱼδ` (`i ≠ j`) and
`ωᵢ² r⁻²δ ∋ (1/30)Δδ + (1/15)∂ᵢ²δ`, the member `(1/120)∂⁴δ` of `r⁻⁴δ`. -/
theorem coordMulD_coordMulD_divNormSq_sq_deltaD_three (j k : Fin 3) :
    coordMulD k (coordMulD j ((1 / 120 : ℂ) • diracDeltaPow 3 4)) =
      (1 / 15 : ℂ) • coordDerivD k (coordDerivD j (deltaD 3)) +
        if j = k then (1 / 30 : ℂ) • lapD (deltaD 3) else 0 := by
  have h := (coordMulD_coordMulD_divNormSq_sq_deltaD (m := 3) (by norm_num) j k).2
  norm_num at h
  exact h

/-! ## §12.6: (114), (115) -/

/-- **[Bra24a, (114)]** in dimension `m`: with `ωⱼˢT_{−m+1} = xⱼT_{−m}`,
`∂ᵢ(xⱼT_{−m}) = δᵢⱼT_{−m} − m xᵢxⱼT_{−m−2} + δᵢⱼ(a_m/m)δ` (`xⱼ∂ᵢδ = −δᵢⱼδ`). -/
theorem coordDerivD_coordMulD_distT_neg (hm : 0 < m) (i j : Fin m) :
    coordDerivD i (coordMulD j (distT m (-(m : ℂ)))) =
      (if i = j then distT m (-(m : ℂ)) + ((sphereArea m / m : ℝ) : ℂ) • deltaD m else 0) -
        (m : ℂ) • coordMulD i (coordMulD j (distT m (-(m : ℂ) - 2))) := by
  have h := coordDerivD_distT_exceptional hm 0 i
  simp only [Nat.cast_zero, mul_zero, sub_zero, add_zero, Function.iterate_zero, id_eq,
    cmlCoeff_zero hm] at h
  have hc := coordMulD_coordDerivD i j (distT m (-(m : ℂ)))
  rw [eq_sub_iff_add_eq] at hc
  rw [← hc, h, map_sub, map_smul, map_smul, coordMulD_coordDerivD_deltaD, coordMulD_comm j i]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; module
  · simp only [hij, Ne.symm hij, ↓reduceIte, neg_zero, smul_zero, sub_zero, add_zero]
    module

/-- **[Bra24a, (114)]**, `m = 3`: `∂ᵢ(ωⱼ(1/r²)) = δᵢⱼ/r³ − 3ωᵢωⱼ/r³ + (4π/3)δᵢⱼδ`, i.e.
`∂ᵢ(xⱼT_{−3}) = δᵢⱼT_{−3} − 3xᵢxⱼT_{−5} + (4π/3)δᵢⱼδ`. -/
theorem coordDerivD_coordMulD_distT_neg_three_three (i j : Fin 3) :
    coordDerivD i (coordMulD j (distT 3 (-3))) =
      (if i = j then distT 3 (-3) + ((4 * Real.pi / 3 : ℝ) : ℂ) • deltaD 3 else 0) -
        (3 : ℂ) • coordMulD i (coordMulD j (distT 3 (-5))) := by
  have h := coordDerivD_coordMulD_distT_neg (m := 3) (by norm_num) i j
  rw [show -((3 : ℕ) : ℂ) = -3 by norm_num, show (-3 : ℂ) - 2 = -5 by norm_num,
    sphereArea_three, show ((3 : ℕ) : ℂ) = 3 by norm_num] at h
  rw [h]; push_cast; rfl

/-- **[Bra24a, (115)]** in dimension `m`: with `ωⱼωₖT_{−m+1} = xⱼxₖT_{−m−1}`,
`∂ᵢ(xⱼxₖT_{−m−1}) = δᵢⱼxₖT_{−m−1} + δᵢₖxⱼT_{−m−1} − (m + 1)xᵢxⱼxₖT_{−m−3}`; at `m = 3` this is
`∂ᵢ(ωⱼωₖ/r²) = δᵢⱼωₖ/r³ + δᵢₖωⱼ/r³ − 4ωᵢωⱼωₖ/r³`. -/
theorem coordDerivD_coordMulD_coordMulD_distT (i j k : Fin m) :
    coordDerivD i (coordMulD j (coordMulD k (distT m (-(m : ℂ) - 1)))) =
      (if i = j then coordMulD k (distT m (-(m : ℂ) - 1)) else 0) +
        (if i = k then coordMulD j (distT m (-(m : ℂ) - 1)) else 0) -
          ((m : ℂ) + 1) • coordMulD i (coordMulD j (coordMulD k (distT m (-(m : ℂ) - 3)))) := by
  have hs : ∀ l : ℕ, -(m : ℂ) - 1 ≠ -(m : ℂ) - 2 * l := fun l =>
    ClassicalAnalysis.ne_of_intCast_ne (a := -(m : ℤ) - 1) (b := -(m : ℤ) - 2 * l) (by omega)
      (by push_cast; ring) (by push_cast; ring)
  have h1 := coordMulD_coordDerivD i j (coordMulD k (distT m (-(m : ℂ) - 1)))
  have h2 := coordMulD_coordDerivD i k (distT m (-(m : ℂ) - 1))
  rw [eq_sub_iff_add_eq] at h1 h2
  have hc1 : ∀ X : CliffordDist m, coordMulD j (coordMulD k (coordMulD i X)) =
      coordMulD i (coordMulD j (coordMulD k X)) := fun X => by
    rw [coordMulD_comm k i, coordMulD_comm j i]
  rw [← h1, ← h2, coordDerivD_distT hs, show -(m : ℂ) - 1 - 2 = -(m : ℂ) - 3 by ring]
  simp only [map_add, map_smul, hc1]
  by_cases hij : i = j <;> by_cases hik : i = k
  · subst hij; subst hik; simp only [↓reduceIte]; module
  · subst hij; simp only [↓reduceIte, hik, Ne.symm hik, map_zero]; module
  · subst hik; simp only [↓reduceIte, hij, Ne.symm hij]; module
  · simp only [hij, hik, Ne.symm hij, Ne.symm hik, ↓reduceIte, map_zero]; module

end CliffordAnalysis
