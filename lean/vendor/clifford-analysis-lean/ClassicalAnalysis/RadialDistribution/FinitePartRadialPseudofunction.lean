/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.RadialDistribution.FinitePartRadialPrincipalValue
public import ClassicalAnalysis.DistributionTheory.FinitePartRemovable

/-!
# `T_λ` and `U_λ` at the integer exponents, and the Dirac operator on them

[BDS04, §§4–5]. With `μ = λ + m − 1`, `⟨T_λ, φ⟩ = a_m⟨Fp r₊^μ, Σ⁰[φ]⟩` and
`⟨U_λ, φ⟩ = a_m⟨Fp r₊^μ, Σ¹[φ]⟩`, `Fp r₊^μ` being the monomial pseudofunction at `μ = −n`
(`ClassicalAnalysis/DistributionTheory/MonomialPseudofunction.lean`). Since `a_m Σ⁰[φ]` (`sphereIntegralRadial`) is
even and `a_m Σ¹ⱼ[φ]` (`sphereIntegralRadialCoord`) odd, the finite part of the library
(`radialFinitePart`, `radialFinitePartCoord`) is the pseudofunction at `μ = −2l` for `T` and at
`μ = −2l − 1` for `U` (`radialFinitePart_eq_pseudofunction`,
`radialFinitePartCoord_eq_pseudofunction`); at `μ = −2l − 1` for `T` (`λ = −m − 2l`) and
`μ = −2l − 2` for `U` (`λ = −m − 2l − 1`) the distributions are the pseudofunctions themselves,
`pseudofunction (2l + 1) (sphereIntegralRadial m φ)` and
`pseudofunction (2l + 2) (sphereIntegralRadialCoord m j φ)`. In coordinates, as in
`ClassicalAnalysis/RadialDistribution/FinitePartRadialDirac.lean`:

* `sphericalMeanCoeff`, `radialResidueCoeff` — the constants `C(l)` of [BDS04, Proposition 3.2]
  and `C̃(j) = a_m/((2j)! C(j))` of [BDS04, Proposition 4.1];
* `neg_pseudofunction_sphereIntegralRadial_coordDeriv`,
  `sum_pseudofunction_sphereIntegralRadialCoord_coordDeriv` — the pseudofunction forms of
  `∂T` and of the scalar part of `∂U`, from the multiplication and derivative rules;
* `neg_radialFinitePart_coordDeriv_of_ne` — **[BDS04, Proposition 5.1]**, `∂T_λ = λU_{λ−1}` for
  every real `λ ∉ {−m − 2l}`, and `neg_pseudofunction_coordDeriv_exceptional` its exceptional form
  `∂T_{−m−2l} = −(m + 2l)U_{−m−2l−1} + (−1)^{l+1} 2(l + 1) C̃(l + 1) ∂^{2l+1}δ`;
* `sum_radialFinitePartCoord_coordDeriv_of_ne` — **[BDS04, Proposition 5.2]**,
  `∂U_λ = −(λ + m − 1)T_{λ−1}` for every real `λ ∉ {−m − 2l − 1 : l ≥ −1}`, and
  `sum_pseudofunction_coordDeriv_exceptional`, `∂U_{−m−2l−1} = (2l + 2)T_{−m−2l−2} −
  C̃(l + 1)Δ^{l+1}δ`;
* `neg_integral_log_mul_coordDeriv` — **`∂ ln r = U_{−1}`**;
* `tendsto_setIntegral_add_sum_radialResidueCoeff`, `tendsto_setIntegral_add_sum_log` —
  **[BDS04, Proposition 4.1]**, `T_λ` as a limit of integrals over `|x| > ε`;
* `sphereIntegralRadial_angularDeriv`, `sum_sphereIntegralRadialCoord_angularDeriv`,
  `sphereIntegralRadialCoord_angularDeriv_comm` — **[BDS04, Proposition 3.1 (iii)–(iv)]** for the
  angular derivative `∂_ω = r∂ − ωE` (`angularDeriv`);
* `radialFinitePartCoord_hessianTrace` — `⟨U_s, Δφ⟩ = (s + m − 1)(s − 1)⟨U_{s−2}, φ⟩`, which gives
  `Δω = −(m − 1)U_{−2}` and `Δ Pv ω̄/r^m = −(m + 1)U_{−m−2}` of [BDS04, §6].
* `finitePartCont_ofReal`, `finitePartGammaCont_ofReal` — **[BDS04, §1] in the complex `μ`** for
  real test functions: `Fp x₊^μ` holomorphic off `{−1, −2, …}` with its residues, equal to the
  finite part on the real strips, and `x₊^μ/Γ(μ + 1)` entire
  (`ClassicalAnalysis/DistributionTheory/FinitePartHolomorphic.lean`; the second in
  `ClassicalAnalysis/DistributionTheory/FinitePartRemovable.lean`);
* `tendsto_setIntegral_ball_coord_div_rpow_neg`, `tendsto_setIntegral_convolution` — **[BDS04,
  §6.2]**: `U_{−m}` as the improper integral `lim_{R→∞} ∫_{|x|<R} (ω/r^m)(φ − φ(0))`, and the
  convolution `Pv ω̄/r^m ∗ φ` as a principal value about `y`, by the change of variables
  `z = y − x` of `tendsto_setIntegral_convolution_of_tendsto`, which turns a principal value at
  the origin into a convolution.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff

namespace ClassicalAnalysis

variable {m : ℕ} {φ : EuclideanPoint m → ℝ}

/-! ## The constants `C(l)` and `C̃(j)` -/

variable (m) in
/-- **`C(l) = 2^{2l} l!/(2l)! · Γ(m/2 + l)/Γ(m/2)`** [BDS04, Proposition 3.2]. -/
def sphericalMeanCoeff (l : ℕ) : ℝ :=
  2 ^ (2 * l) * l.factorial / (2 * l).factorial * (Real.Gamma (m / 2 + l) / Real.Gamma (m / 2))

variable (m) in
/-- **`C̃(j) = a_m/((2j)! C(j))`** [BDS04, Proposition 4.1]. -/
def radialResidueCoeff (j : ℕ) : ℝ :=
  (sphereMeasure m).real univ / ((2 * j).factorial * sphericalMeanCoeff m j)

theorem sphericalMeanCoeff_pos (hm : 0 < m) (l : ℕ) : 0 < sphericalMeanCoeff m l := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold sphericalMeanCoeff
  have h1 := Real.Gamma_pos_of_pos (show (0 : ℝ) < m / 2 + l by positivity)
  have h2 := Real.Gamma_pos_of_pos (show (0 : ℝ) < m / 2 by positivity)
  positivity

/-- The even Taylor coefficients of `a_m Σ⁰[φ]`: `M^{(2l)}(0)/(2l)! = C̃(l) Δˡφ(0)`. -/
theorem iteratedDeriv_two_mul_sphereIntegralRadial_div_factorial (hm : 0 < m)
    (hφ : ContDiff ℝ ∞ φ) (l : ℕ) :
    iteratedDeriv (2 * l) (sphereIntegralRadial m φ) 0 / ((2 * l).factorial : ℝ) =
      radialResidueCoeff m l * (hessianTrace^[l] φ) 0 := by
  rw [iteratedDeriv_two_mul_sphereIntegralRadial_zero_eq_div hm hφ, radialResidueCoeff]
  have h1 := sphericalMeanCoeff_pos hm l
  have h2 : ((2 * l).factorial : ℝ) ≠ 0 := by positivity
  unfold sphericalMeanCoeff at h1 ⊢
  field_simp

/-- The odd Taylor coefficients of `a_m Σ¹ⱼ[φ]`:
`(Σ¹ⱼ)^{(2l+1)}(0)/(2l + 1)! = (−1)^{l+1} 2(l + 1) C̃(l + 1) · (−(−1)ˡ ∂ⱼΔˡφ(0))`, the last
factor being `⟨∂^{2l+1}δ, φ⟩ⱼ`. -/
theorem iteratedDeriv_two_mul_add_one_sphereIntegralRadialCoord_div_factorial (hm : 0 < m)
    (hφ : ContDiff ℝ ∞ φ) (j : Fin m) (l : ℕ) :
    iteratedDeriv (2 * l + 1) (sphereIntegralRadialCoord m j φ) 0 /
        ((2 * l + 1).factorial : ℝ) =
      (-1) ^ (l + 1) * (2 * ((l : ℝ) + 1)) * radialResidueCoeff m (l + 1) *
        (-(-1) ^ l * coordDeriv j (hessianTrace^[l] φ) 0) := by
  have hsq : ((-1 : ℝ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; norm_num
  have key : ∀ X D : ℝ, (-1 : ℝ) ^ (l + 1) * (2 * ((l : ℝ) + 1)) * X * (-(-1) ^ l * D) =
      2 * ((l : ℝ) + 1) * X * D := fun X D => by
    rw [pow_succ]; linear_combination (2 * ((l : ℝ) + 1) * X * D) * hsq
  have hC : (2 ^ (2 * (l + 1)) * (l + 1).factorial / (2 * (l + 1)).factorial *
      (Real.Gamma (m / 2 + (l + 1)) / Real.Gamma (m / 2)) : ℝ) = sphericalMeanCoeff m (l + 1) := by
    unfold sphericalMeanCoeff; push_cast; ring
  rw [iteratedDeriv_two_mul_add_one_sphereIntegralRadialCoord_zero_eq_div hm hφ, hC, key,
    radialResidueCoeff, show 2 * (l + 1) = (2 * l + 1) + 1 by ring, Nat.factorial_succ (2 * l + 1)]
  have h1 := sphericalMeanCoeff_pos hm (l + 1)
  have h2 : ((2 * l + 1).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-! ## The finite part at the integer exponents is the pseudofunction -/

theorem finitePartIndex_neg_natCast (n : ℕ) : finitePartIndex (-(n : ℝ)) = n := by
  simp [finitePartIndex]

/-- **`T_s` at `μ = s + m − 1 = −2l` is the pseudofunction**: `Σ⁰[φ]` is even, so the finite part
of the strip formula converges there. -/
theorem radialFinitePart_eq_pseudofunction (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    {s : ℝ} {l : ℕ} (hs : s + m - 1 = -((2 * l : ℕ) : ℝ)) :
    radialFinitePart m s φ = pseudofunction (2 * l) (sphereIntegralRadial m φ) := by
  have hM := contDiff_sphereIntegralRadial (m := m) hφ
  have hMc := hasCompactSupport_sphereIntegralRadial (m := m) hcs
  rw [radialFinitePart, hs, finitePartIndex_neg_natCast]
  rcases l with _ | l
  · simp only [Nat.mul_zero, Nat.cast_zero, neg_zero]
    rw [pseudofunction_zero hM.continuous hMc, finitePart]
    simp
  · exact finitePart_neg_eq_pseudofunction hM hMc (by omega)
      (iteratedDeriv_sphereIntegralRadial_zero_of_odd hφ ⟨l, by omega⟩)

/-- **`U_s` at `μ = s + m − 1 = −2l − 1` is the pseudofunction**: `Σ¹ⱼ[φ]` is odd. -/
theorem radialFinitePartCoord_eq_pseudofunction (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (j : Fin m) {s : ℝ} {l : ℕ} (hs : s + m - 1 = -((2 * l + 1 : ℕ) : ℝ)) :
    radialFinitePartCoord m j s φ = pseudofunction (2 * l + 1) (sphereIntegralRadialCoord m j φ) := by
  rw [radialFinitePartCoord, hs, finitePartIndex_neg_natCast]
  exact finitePart_neg_eq_pseudofunction (contDiff_sphereIntegralRadialCoord hφ j)
    (hasCompactSupport_sphereIntegralRadialCoord hcs j) (by omega)
    (iteratedDeriv_sphereIntegralRadialCoord_zero_of_even j φ (by
      rw [Nat.add_sub_cancel]; exact even_two_mul l))

/-! ## The Dirac operator in pseudofunction form -/

/-- **`∂T` in pseudofunction form**: `−⟨Fp r₊^{−n}, Σ⁰[∂ⱼφ]⟩ =
−(n + m − 1)⟨Fp r₊^{−n−1}, Σ¹ⱼ[φ]⟩ + (Σ¹ⱼ)^{(n)}(0)/n!` (times `a_m`), from
`rΣ⁰[∂ⱼφ] = r∂_rΣ¹ⱼ + (m − 1)Σ¹ⱼ` and the multiplication and derivative rules. -/
theorem neg_pseudofunction_sphereIntegralRadial_coordDeriv (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (j : Fin m) (n : ℕ) :
    -pseudofunction n (sphereIntegralRadial m (coordDeriv j φ)) =
      -((n : ℝ) + m - 1) * pseudofunction (n + 1) (sphereIntegralRadialCoord m j φ) +
        iteratedDeriv n (sphereIntegralRadialCoord m j φ) 0 / (n.factorial : ℝ) := by
  set h := sphereIntegralRadialCoord m j φ with hh
  have hhd : ContDiff ℝ ∞ h := contDiff_sphereIntegralRadialCoord hφ j
  have hhc : HasCompactSupport h := hasCompactSupport_sphereIntegralRadialCoord hcs j
  have hdd : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.1 hhd).2
  set g := sphereIntegralRadial m (coordDeriv j φ) with hg
  have hgd : ContDiff ℝ ∞ g := contDiff_sphereIntegralRadial (contDiff_coordDeriv hφ j)
  have e1 : pseudofunction n g = pseudofunction (n + 1) (fun x => x * g x) :=
    (pseudofunction_mul_id hgd n).symm
  have e2 : (fun x => x * g x) = fun x => x * deriv h x + ((m : ℝ) - 1) * h x :=
    funext (mul_sphereIntegralRadial_coordDeriv_of_real hm hφ j)
  have e3 : pseudofunction (n + 1) (fun x => x * deriv h x + ((m : ℝ) - 1) * h x) =
      pseudofunction n (deriv h) + ((m : ℝ) - 1) * pseudofunction (n + 1) h := by
    have hxd : ContDiff ℝ ∞ (fun x : ℝ => x * deriv h x) := contDiff_id.mul hdd
    have hch : ContDiff ℝ ∞ (fun x : ℝ => ((m : ℝ) - 1) * h x) := contDiff_const.mul hhd
    rw [pseudofunction_add hxd hhc.deriv.mul_left hch hhc.mul_left, pseudofunction_const_mul hhd,
      pseudofunction_mul_id hdd]
  have e4 := pseudofunction_deriv hhd hhc n
  rw [e1, e2, e3]
  linear_combination e4

/-- **The scalar part of `∂U` in pseudofunction form**:
`∑ⱼ ⟨Fp r₊^{−n}, Σ¹ⱼ[∂ⱼφ]⟩ = n⟨Fp r₊^{−n−1}, Σ⁰[φ]⟩ − (Σ⁰)^{(n)}(0)/n!` (times `a_m`). -/
theorem sum_pseudofunction_sphereIntegralRadialCoord_coordDeriv (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (n : ℕ) :
    ∑ j, pseudofunction n (sphereIntegralRadialCoord m j (coordDeriv j φ)) =
      (n : ℝ) * pseudofunction (n + 1) (sphereIntegralRadial m φ) -
        iteratedDeriv n (sphereIntegralRadial m φ) 0 / (n.factorial : ℝ) := by
  have hMd : ContDiff ℝ ∞ (sphereIntegralRadial m φ) := contDiff_sphereIntegralRadial hφ
  have hMc : HasCompactSupport (sphereIntegralRadial m φ) :=
    hasCompactSupport_sphereIntegralRadial hcs
  have hsum : (fun r => ∑ j, sphereIntegralRadialCoord m j (coordDeriv j φ) r) =
      deriv (sphereIntegralRadial m φ) :=
    funext fun r => ((hasDerivAt_sphereIntegralRadial hφ r).deriv).symm
  rw [← pseudofunction_finsetSum _ (fun j _ => contDiff_sphereIntegralRadialCoord
    (contDiff_coordDeriv hφ j) j) (fun j _ => hasCompactSupport_sphereIntegralRadialCoord
    (hasCompactSupport_coordDeriv hcs j) j), hsum]
  linear_combination -(pseudofunction_deriv hMd hMc n)

/-- **The bivector part of `∂U` vanishes**, in pseudofunction form. -/
theorem pseudofunction_sphereIntegralRadialCoord_coordDeriv_comm (hφ : ContDiff ℝ ∞ φ)
    (j k : Fin m) (n : ℕ) :
    pseudofunction n (sphereIntegralRadialCoord m k (coordDeriv j φ)) =
      pseudofunction n (sphereIntegralRadialCoord m j (coordDeriv k φ)) := by
  rw [funext (sphereIntegralRadialCoord_coordDeriv_comm hφ j k)]

/-! ## Propositions 5.1 and 5.2 at the integer exponents -/

/-- **`∂ⱼT_s = sU_{s−1,j}` at `μ = s + m − 1 = −2l`** [BDS04, Proposition 5.1], where both are
pseudofunctions: `−⟨T_s, ∂ⱼφ⟩ = s⟨U_{s−1}, φ⟩ⱼ`. -/
theorem neg_radialFinitePart_coordDeriv_of_even (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (j : Fin m) {s : ℝ} {l : ℕ} (hs : s + m - 1 = -((2 * l : ℕ) : ℝ)) :
    -radialFinitePart m s (coordDeriv j φ) = s * radialFinitePartCoord m j (s - 1) φ := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 j
  rw [radialFinitePart_eq_pseudofunction (contDiff_coordDeriv hφ j)
      (hasCompactSupport_coordDeriv hcs j) hs,
    radialFinitePartCoord_eq_pseudofunction hφ hcs j (l := l) (by push_cast at hs ⊢; linarith),
    neg_pseudofunction_sphereIntegralRadial_coordDeriv hm hφ hcs j (2 * l),
    iteratedDeriv_sphereIntegralRadialCoord_zero_of_even j φ (even_two_mul l), zero_div, add_zero]
  push_cast at hs ⊢
  congr 1
  linarith

/-- **[BDS04, Proposition 5.1], the exceptional case** `λ = −m − 2l`:
`∂T_{−m−2l} = −(m + 2l)U_{−m−2l−1} + (−1)^{l+1} 2(l + 1) C̃(l + 1) ∂^{2l+1}δ`, in coordinates,
`⟨T_{−m−2l}, φ⟩ = a_m⟨Fp r₊^{−2l−1}, Σ⁰[φ]⟩`, `⟨U_{−m−2l−1}, φ⟩ⱼ = a_m⟨Fp r₊^{−2l−2}, Σ¹ⱼ[φ]⟩`
and `⟨∂^{2l+1}δ, φ⟩ⱼ = −(−1)ˡ ∂ⱼΔˡφ(0)`. -/
theorem neg_pseudofunction_coordDeriv_exceptional (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (j : Fin m) (l : ℕ) :
    -pseudofunction (2 * l + 1) (sphereIntegralRadial m (coordDeriv j φ)) =
      -((m : ℝ) + 2 * l) * pseudofunction (2 * l + 2) (sphereIntegralRadialCoord m j φ) +
        (-1) ^ (l + 1) * (2 * ((l : ℝ) + 1)) * radialResidueCoeff m (l + 1) *
          (-(-1) ^ l * coordDeriv j (hessianTrace^[l] φ) 0) := by
  rw [neg_pseudofunction_sphereIntegralRadial_coordDeriv hm hφ hcs j (2 * l + 1),
    iteratedDeriv_two_mul_add_one_sphereIntegralRadialCoord_div_factorial hm hφ j l]
  push_cast
  ring

/-- **The scalar part of `∂U_s = −(s + m − 1)T_{s−1}` at `μ = s + m − 1 = −2l − 1`**
[BDS04, Proposition 5.2]: `∑ⱼ ⟨U_s, ∂ⱼφ⟩ⱼ = −(s + m − 1)⟨T_{s−1}, φ⟩`. -/
theorem sum_radialFinitePartCoord_coordDeriv_of_odd (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) {s : ℝ} {l : ℕ} (hs : s + m - 1 = -((2 * l + 1 : ℕ) : ℝ)) :
    ∑ j, radialFinitePartCoord m j s (coordDeriv j φ) =
      -((s + m - 1) * radialFinitePart m (s - 1) φ) := by
  rw [Finset.sum_congr rfl fun j _ => radialFinitePartCoord_eq_pseudofunction
      (contDiff_coordDeriv hφ j) (hasCompactSupport_coordDeriv hcs j) j hs,
    sum_pseudofunction_sphereIntegralRadialCoord_coordDeriv hφ hcs,
    iteratedDeriv_sphereIntegralRadial_zero_of_odd hφ (odd_two_mul_add_one l), zero_div, sub_zero,
    radialFinitePart_eq_pseudofunction hφ hcs (l := l + 1) (by push_cast at hs ⊢; linarith), hs]
  push_cast
  ring_nf

/-- **[BDS04, Proposition 5.2], the exceptional case** `λ = −m − 2l − 1`: the scalar part of
`∂U_{−m−2l−1} = (2l + 2)T_{−m−2l−2} − C̃(l + 1)Δ^{l+1}δ`, in coordinates, with
`⟨U_{−m−2l−1}, φ⟩ⱼ = a_m⟨Fp r₊^{−2l−2}, Σ¹ⱼ[φ]⟩`, `⟨T_{−m−2l−2}, φ⟩ = a_m⟨Fp r₊^{−2l−3}, Σ⁰[φ]⟩`. -/
theorem sum_pseudofunction_coordDeriv_exceptional (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (l : ℕ) :
    ∑ j, pseudofunction (2 * l + 2) (sphereIntegralRadialCoord m j (coordDeriv j φ)) =
      (2 * (l : ℝ) + 2) * pseudofunction (2 * l + 3) (sphereIntegralRadial m φ) -
        radialResidueCoeff m (l + 1) * (hessianTrace^[l + 1] φ) 0 := by
  rw [sum_pseudofunction_sphereIntegralRadialCoord_coordDeriv hφ hcs,
    show 2 * l + 2 = 2 * (l + 1) by ring,
    iteratedDeriv_two_mul_sphereIntegralRadial_div_factorial hm hφ (l + 1)]
  push_cast
  ring_nf

/-! ## Propositions 5.1 and 5.2 for every real exponent -/

/-- A real `μ` that is not `0, −1, −2, …` lies in a strip `−N < μ < −N + 1`, or `μ > 0`. -/
theorem exists_strip_of_ne_neg_natCast {μ : ℝ} (h : ∀ k : ℕ, μ ≠ -(k : ℝ)) :
    ∃ N : ℕ, -(N : ℝ) < μ ∧ (N = 0 ∨ μ < -(N : ℝ) + 1) := by
  rcases lt_or_ge 0 μ with hμ | hμ
  · exact ⟨0, by simpa using hμ, Or.inl rfl⟩
  · refine ⟨⌊-μ⌋₊ + 1, ?_, Or.inr ?_⟩
    · have := Nat.lt_floor_add_one (-μ)
      push_cast
      linarith
    · have h1 := Nat.floor_le (neg_nonneg.2 hμ)
      have h2 : (⌊-μ⌋₊ : ℝ) ≠ -μ := fun h' => h ⌊-μ⌋₊ (by linarith)
      push_cast
      have := lt_of_le_of_ne h1 h2
      linarith

/-- **[BDS04, Proposition 5.1]**: `∂T_λ = λU_{λ−1}` for every real `λ ∉ {−m − 2l : l ∈ ℕ}`, in
coordinates `−⟨T_λ, ∂ⱼφ⟩ = λ⟨U_{λ−1}, φ⟩ⱼ`. -/
theorem neg_radialFinitePart_coordDeriv_of_ne (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (j : Fin m) {s : ℝ} (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * l) :
    -radialFinitePart m s (coordDeriv j φ) = s * radialFinitePartCoord m j (s - 1) φ := by
  by_cases hint : ∃ k : ℕ, s + m - 1 = -(k : ℝ)
  · obtain ⟨k, hk⟩ := hint
    rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
    · exact neg_radialFinitePart_coordDeriv_of_even hφ hcs j hk
    · exact absurd (by push_cast at hk; linarith) (hs l)
  · push Not at hint
    obtain ⟨N, h1, h2⟩ := exists_strip_of_ne_neg_natCast hint
    exact neg_radialFinitePart_coordDeriv hφ hcs j h1 h2

/-- **[BDS04, Proposition 5.2]**: the scalar part of `∂U_λ = −(λ + m − 1)T_{λ−1}` for every real
`λ ∉ {−m − 2l − 1 : l = −1, 0, 1, …}`: `∑ⱼ ⟨U_λ, ∂ⱼφ⟩ⱼ = −(λ + m − 1)⟨T_{λ−1}, φ⟩`. -/
theorem sum_radialFinitePartCoord_coordDeriv_of_ne (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) {s : ℝ} (hs : ∀ l : ℕ, s ≠ -(m : ℝ) - 2 * l + 1) :
    ∑ j, radialFinitePartCoord m j s (coordDeriv j φ) =
      -((s + m - 1) * radialFinitePart m (s - 1) φ) := by
  by_cases hint : ∃ k : ℕ, s + m - 1 = -(k : ℝ)
  · obtain ⟨k, hk⟩ := hint
    rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
    · exact absurd (by push_cast at hk; linarith) (hs l)
    · exact sum_radialFinitePartCoord_coordDeriv_of_odd hφ hcs hk
  · push Not at hint
    obtain ⟨N, h1, h2⟩ := exists_strip_of_ne_neg_natCast hint
    exact neg_sum_radialFinitePartCoord_coordDeriv hφ hcs h1 h2

/-! ## Polar integration with a radial weight -/

/-- **Polar integration with a radial weight**: `∫ w(|y|)ψ(y) dy = ∫₀^∞ r^{m−1} w(r) a_mΣ⁰[ψ](r) dr`. -/
theorem integral_comp_euclideanNorm_mul (hm : 0 < m) {w : ℝ → ℝ} {ψ : EuclideanPoint m → ℝ}
    (hint : Integrable fun y => w (euclideanNorm y) * ψ y) :
    ∫ y, w (euclideanNorm y) * ψ y =
      ∫ r in Ioi 0, r ^ (m - 1) * (w r * sphereIntegralRadial m ψ r) := by
  rw [integral_eq_integral_Ioi_integral_unitSphere hm hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  simp only [euclideanNorm_smul_unitSphere, abs_of_pos (show (0 : ℝ) < r from hr), smul_eq_mul,
    integral_const_mul, sphereIntegralRadial]

theorem measurable_euclideanNorm : Measurable (euclideanNorm (n := m)) := by
  unfold euclideanNorm euclideanNormSq
  fun_prop

/-- **The integral over `|x| > ε` in polar coordinates**:
`∫_{|x|>ε} |x|^s φ(x) dV(x) = ∫_ε^∞ r^{s+m−1} a_mΣ⁰[φ](r) dr`, `ε > 0`. -/
theorem setIntegral_rpow_mul_eq (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    ∫ y in {y : EuclideanPoint m | ε < euclideanNorm y}, euclideanNorm y ^ s * φ y =
      ∫ r in Ioi ε, r ^ (s + m - 1) * sphereIntegralRadial m φ r := by
  have hmeas : MeasurableSet {y : EuclideanPoint m | ε < euclideanNorm y} :=
    measurableSet_lt measurable_const measurable_euclideanNorm
  have hfun : {y : EuclideanPoint m | ε < euclideanNorm y}.indicator
      (fun y => euclideanNorm y ^ s * φ y) =
      fun y => (Ioi ε).indicator (fun r => r ^ s) (euclideanNorm y) * φ y := funext fun y => by
    by_cases hy : ε < euclideanNorm y
    · rw [indicator_of_mem (show y ∈ {y : EuclideanPoint m | ε < euclideanNorm y} from hy),
        indicator_of_mem (show euclideanNorm y ∈ Ioi ε from hy)]
    · rw [indicator_of_notMem (show y ∉ {y : EuclideanPoint m | ε < euclideanNorm y} from hy),
        indicator_of_notMem (show euclideanNorm y ∉ Ioi ε from hy), zero_mul]
  have hint : Integrable fun y => (Ioi ε).indicator (fun r => r ^ s) (euclideanNorm y) * φ y := by
    have hb : Integrable fun y : EuclideanPoint m => max (euclideanNorm y) ε ^ s * φ y := by
      refine Continuous.integrable_of_hasCompactSupport ?_ hcs.mul_left
      refine (Continuous.rpow_const ?_ fun y => Or.inl ?_).mul hφ.continuous
      · exact (by unfold euclideanNorm euclideanNormSq; fun_prop :
          Continuous (euclideanNorm (n := m))).max continuous_const
      · exact (hε.trans_le (le_max_right _ _)).ne'
    refine hb.mono ?_ (Eventually.of_forall fun y => ?_)
    · exact ((((measurable_id.pow_const s).indicator measurableSet_Ioi).comp
        measurable_euclideanNorm).mul hφ.continuous.measurable).aestronglyMeasurable
    · by_cases hy : ε < euclideanNorm y
      · rw [indicator_of_mem (show euclideanNorm y ∈ Ioi ε from hy), max_eq_left hy.le]
      · rw [indicator_of_notMem (show euclideanNorm y ∉ Ioi ε from hy), zero_mul, norm_zero]
        exact norm_nonneg _
  rw [← integral_indicator hmeas, hfun, integral_comp_euclideanNorm_mul hm hint]
  have hpt : EqOn (fun r => r ^ (m - 1) * ((Ioi ε).indicator (fun r => r ^ s) r *
      sphereIntegralRadial m φ r))
      ((Ioi ε).indicator fun r => r ^ (s + m - 1) * sphereIntegralRadial m φ r) (Ioi 0) :=
    fun r hr => by
      by_cases hεr : r ∈ Ioi ε
      · simp only [indicator_of_mem hεr]
        rw [← mul_assoc, pow_sub_one_mul_rpow hr hm]
      · simp only [indicator_of_notMem hεr, zero_mul, mul_zero]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, setIntegral_indicator measurableSet_Ioi,
    Ioi_inter_Ioi, max_eq_right hε.le]

/-! ## Proposition 4.1 -/

/-- The Taylor terms of `a_mΣ⁰[φ]` in the `ε`-limit form: the odd ones vanish and the even ones
are `C̃(j)Δʲφ(0) ε^{μ+2j+1}/(μ + 2j + 1)`. -/
theorem sum_range_iteratedDeriv_sphereIntegralRadial (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) {N l : ℕ}
    (h1 : 2 * l ≤ N + 1) (h2 : N ≤ 2 * l) (μ ε : ℝ) :
    ∑ i ∈ Finset.range N, iteratedDeriv i (sphereIntegralRadial m φ) 0 / (i.factorial : ℝ) *
        (ε ^ (μ + i + 1) / (μ + i + 1)) =
      ∑ j ∈ Finset.range l, radialResidueCoeff m j * (hessianTrace^[j] φ) 0 *
        (ε ^ (μ + 2 * j + 1) / (μ + 2 * j + 1)) := by
  rw [sum_range_eq_sum_range_two_mul (fun i hi => by
    rw [iteratedDeriv_sphereIntegralRadial_zero_of_odd hφ hi, zero_div, zero_mul]) h1 h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedDeriv_two_mul_sphereIntegralRadial_div_factorial hm hφ j]
  push_cast
  ring_nf

/-- **[BDS04, Proposition 4.1], first formula**: for `μ = λ + m − 1` with
`−2l − 1 < μ < −2l + 1`,
`⟨T_λ, φ⟩ = lim_{ε→0⁺} (∫_{|x|>ε} r^λ φ(x) dV(x) + ∑_{j=0}^{l} C̃(j)(Δʲφ)(0) ε^{λ+m+2j}/(λ + m + 2j))`. -/
theorem tendsto_setIntegral_add_sum_radialResidueCoeff (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) {s : ℝ} {l : ℕ} (h1 : -(2 * (l : ℝ)) - 1 < s + m - 1)
    (h2 : s + m - 1 < -(2 * (l : ℝ)) + 1) :
    Tendsto (fun ε : ℝ => (∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ s * φ y) + ∑ j ∈ Finset.range (l + 1),
        radialResidueCoeff m j * (hessianTrace^[j] φ) 0 * (ε ^ (s + m + 2 * j) / (s + m + 2 * j)))
      (𝓝[>] 0) (𝓝 (radialFinitePart m s φ)) := by
  set μ := s + (m : ℝ) - 1 with hμ
  set M := sphereIntegralRadial m φ with hMdef
  have hM : ContDiff ℝ ∞ M := contDiff_sphereIntegralRadial hφ
  have hMc : HasCompactSupport M := hasCompactSupport_sphereIntegralRadial hcs
  set N := finitePartIndex μ with hN
  -- the strip index `N ∈ {2l − 1, 2l}` and the hypotheses of the `ε`-limit form
  obtain ⟨hN1, hN2, hN3, hN4⟩ : -(N : ℝ) - 1 < μ ∧
      (N = 0 ∨ μ < -(N : ℝ) ∨ (μ = -(N : ℝ) ∧ iteratedDeriv (N - 1) M 0 = 0)) ∧
      2 * l ≤ N + 1 ∧ N ≤ 2 * l := by
    rcases lt_or_ge (-1) μ with hμ1 | hμ1
    · have h0 : N = 0 := finitePartIndex_of_lt hμ1
      have hl : l = 0 := by
        by_contra hl
        have : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hl
        linarith
      subst hl
      exact ⟨by rw [h0]; simpa using hμ1, Or.inl h0, by omega, by omega⟩
    · have hfl : N = ⌊-μ⌋₊ := by rw [hN, finitePartIndex, Int.floor_toNat]
      have hle : (N : ℝ) ≤ -μ := by rw [hfl]; exact Nat.floor_le (by linarith)
      have hlt : -μ < (N : ℝ) + 1 := by rw [hfl]; exact Nat.lt_floor_add_one _
      have hN4 : N ≤ 2 * l := by
        have : (N : ℝ) < 2 * l + 1 := by linarith
        exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
      have hN3 : 2 * l ≤ N + 1 := by
        have : (2 * l : ℝ) < N + 2 := by linarith
        exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
      refine ⟨by linarith, ?_, hN3, hN4⟩
      rcases lt_or_eq_of_le hle with h | h
      · exact Or.inr (Or.inl (by linarith))
      · rcases Nat.eq_zero_or_pos N with h0 | h0
        · exact Or.inl h0
        · refine Or.inr (Or.inr ⟨by linarith, iteratedDeriv_sphereIntegralRadial_zero_of_odd hφ ?_⟩)
          have hN2l : N = 2 * l := by
            by_contra hne
            have hN' : N + 1 = 2 * l := by omega
            have : (N : ℝ) + 1 = 2 * l := by exact_mod_cast hN'
            linarith
          exact ⟨l - 1, by omega⟩
  have hlim := tendsto_finitePart_of_le hM hMc hN1 hN2
  -- the term `j = l` tends to `0`
  have hpos : 0 < s + m + 2 * l := by linarith
  have hlast : Tendsto (fun ε : ℝ => radialResidueCoeff m l * (hessianTrace^[l] φ) 0 *
      (ε ^ (s + m + 2 * l) / (s + m + 2 * l))) (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuousAt_rpow_const 0 (s + m + 2 * l) (Or.inr hpos.le)).tendsto.div_const
      (s + m + 2 * l)).const_mul (radialResidueCoeff m l * (hessianTrace^[l] φ) 0)
    rw [Real.zero_rpow hpos.ne', zero_div, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hsum := hlim.add hlast
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [setIntegral_rpow_mul_eq hm hφ hcs hε, Finset.sum_range_succ,
    sum_range_iteratedDeriv_sphereIntegralRadial hm hφ hN3 hN4]
  have hexp : ∀ j : ℕ, μ + 2 * j + 1 = s + m + 2 * j := fun j => by rw [hμ]; ring
  simp only [hexp]
  ring

/-- **[BDS04, Proposition 4.1], second formula**: for `l = 0, 1, 2, …`,
`⟨T_{−m−2l}, φ⟩ = a_m⟨Fp r₊^{−2l−1}, Σ⁰[φ]⟩ = lim_{ε→0⁺} (∫_{|x|>ε} r^{−m−2l}φ(x) dV(x) +
∑_{j=0}^{l−1} C̃(j)(Δʲφ)(0) ε^{2j−2l}/(2j − 2l) + C̃(l)(Δˡφ)(0) ln ε)`. -/
theorem tendsto_setIntegral_add_sum_log (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (l : ℕ) :
    Tendsto (fun ε : ℝ => (∫ y in {y : EuclideanPoint m | ε < euclideanNorm y},
        euclideanNorm y ^ (-(m : ℝ) - 2 * l) * φ y) + ∑ j ∈ Finset.range l,
        radialResidueCoeff m j * (hessianTrace^[j] φ) 0 *
          (ε ^ (2 * (j : ℝ) - 2 * l) / (2 * (j : ℝ) - 2 * l)) +
        radialResidueCoeff m l * (hessianTrace^[l] φ) 0 * Real.log ε)
      (𝓝[>] 0) (𝓝 (pseudofunction (2 * l + 1) (sphereIntegralRadial m φ))) := by
  have hM := contDiff_sphereIntegralRadial (m := m) hφ
  have hMc := hasCompactSupport_sphereIntegralRadial (m := m) hcs
  refine (tendsto_pseudofunction hM hMc (n := 2 * l + 1) (by omega)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [Nat.add_sub_cancel, setIntegral_rpow_mul_eq hm hφ hcs hε,
    show -(m : ℝ) - 2 * l + m - 1 = -((2 * l + 1 : ℕ) : ℝ) by push_cast; ring,
    iteratedDeriv_two_mul_sphereIntegralRadial_div_factorial hm hφ l]
  have := sum_range_iteratedDeriv_sphereIntegralRadial (m := m) hm hφ (N := 2 * l) (l := l)
    (by omega) le_rfl (-((2 * l + 1 : ℕ) : ℝ)) ε
  have hsum : ∑ j ∈ Finset.range (2 * l), iteratedDeriv j (sphereIntegralRadial m φ) 0 /
      (j.factorial : ℝ) * (ε ^ ((j : ℝ) - ((2 * l + 1 : ℕ) : ℝ) + 1) /
        ((j : ℝ) - ((2 * l + 1 : ℕ) : ℝ) + 1)) =
      ∑ j ∈ Finset.range l, radialResidueCoeff m j * (hessianTrace^[j] φ) 0 *
        (ε ^ (2 * (j : ℝ) - 2 * l) / (2 * (j : ℝ) - 2 * l)) := by
    have e1 : ∀ j : ℕ, (j : ℝ) - ((2 * l + 1 : ℕ) : ℝ) + 1 = -((2 * l + 1 : ℕ) : ℝ) + j + 1 :=
      fun j => by ring
    have e2 : ∀ j : ℕ, -((2 * l + 1 : ℕ) : ℝ) + 2 * j + 1 = 2 * (j : ℝ) - 2 * l := fun j => by
      push_cast; ring
    simp only [e1]
    rw [this]
    simp only [e2]
  rw [hsum]

/-! ## `∂ ln r = U_{−1}` -/

/-- `ln|y| ψ(y)` is integrable for `ψ` smooth with compact support. -/
theorem integrable_log_euclideanNorm_mul (hm : 0 < m) {ψ : EuclideanPoint m → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hcs : HasCompactSupport ψ) :
    Integrable fun y => Real.log (euclideanNorm y) * ψ y := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h1 := (integrable_euclideanNorm_rpow_mul hm hψ hcs (s := -(1 / 2 : ℝ))
    (by linarith)).norm.const_mul 2
  have h2 := (integrable_euclideanNorm_rpow_mul hm hψ hcs (s := 1) (by linarith)).norm
  refine (h1.add h2).mono' ?_ (Eventually.of_forall fun y => ?_)
  · exact ((Real.measurable_log.comp measurable_euclideanNorm).mul
      hψ.continuous.measurable).aestronglyMeasurable
  · have h0 : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
    have hb := abs_log_le_two_mul_rpow_add _ h0
    simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, Real.rpow_one,
      abs_of_nonneg (Real.rpow_nonneg h0 _), abs_of_nonneg h0]
    nlinarith [abs_nonneg (ψ y)]

/-- A function continuous on `(0, ∞)`, vanishing beyond some `R` and bounded by `C x^{−1/2}` on
`(0, 1]`, is integrable on `(0, ∞)`. -/
theorem integrableOn_Ioi_of_le_rpow {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {R C : ℝ}
    (hR : ∀ x, R < x → f x = 0) (hC : ∀ x ∈ Ioc (0 : ℝ) 1, |f x| ≤ C * x ^ (-(1 / 2 : ℝ))) :
    IntegrableOn f (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, ← Ioc_union_Ioi_eq_Ioi (le_max_right R 1)]
  refine IntegrableOn.union ?_ ((integrableOn_Ioc_of_continuousOn
    (hf.mono fun x hx => zero_lt_one.trans_le hx.1)).union ?_)
  · have hint : IntegrableOn (fun x : ℝ => C * x ^ (-(1 / 2 : ℝ))) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))).const_mul _
    refine hint.mono' ((hf.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_))
    rw [Real.norm_eq_abs]
    exact hC x hx
  · refine integrableOn_zero.congr_fun (fun x hx => ?_) measurableSet_Ioi
    exact (hR x ((le_max_left R 1).trans_lt hx)).symm

/-- **[BDS04, Proposition 5.1], `∂ ln r = U_{−1}`**: `−⟨ln r, ∂ⱼφ⟩ = ⟨U_{−1}, φ⟩ⱼ`, with
`⟨ln r, ψ⟩ = ∫ ln|y| ψ(y) dV(y)`. In polar coordinates, by parts against `r^{m−1} ln r`. -/
theorem neg_integral_log_mul_coordDeriv (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (j : Fin m) :
    -∫ y, Real.log (euclideanNorm y) * coordDeriv j φ y = radialFinitePartCoord m j (-1) φ := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 j
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set h := sphereIntegralRadialCoord m j φ with hh
  have hhd : ContDiff ℝ ∞ h := contDiff_sphereIntegralRadialCoord hφ j
  have hhc : HasCompactSupport h := hasCompactSupport_sphereIntegralRadialCoord hcs j
  have hdd : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.1 hhd).2
  have h0 : h 0 = 0 := by
    have := sphereIntegralRadialCoord_neg j φ 0
    rw [neg_zero] at this
    linarith
  obtain ⟨R, -, hR⟩ := exists_eq_zero_of_lt_of_hasCompactSupport hhc
  have hRd : ∀ x, R < x → deriv h x = 0 := fun x hx => by
    have : h =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Ioi_mem_nhds hx] with y hy using hR y hy
    rw [this.deriv_eq, deriv_const]
  -- Taylor bounds on `[0, 1]`: `|h(r)| ≤ C₁ r`, `|h′(r)| ≤ C₂`
  obtain ⟨C₁, hC₁⟩ := exists_abs_sub_taylorAtZero_le hhd 1
  have hT1 : ∀ x, taylorAtZero h 1 x = 0 := fun x => by simp [taylorAtZero, h0]
  simp only [hT1, sub_zero, pow_one] at hC₁
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := deriv h)
    (s := Icc (0 : ℝ) 1) hdd.continuous.continuousOn
  have hlogb : ∀ x ∈ Ioc (0 : ℝ) 1, |Real.log x| ≤ 3 * x ^ (-(1 / 2 : ℝ)) := fun x hx => by
    have := abs_log_le_two_mul_rpow_add x hx.1.le
    have : x ≤ x ^ (-(1 / 2 : ℝ)) := by
      calc x = x ^ (1 : ℝ) := (Real.rpow_one x).symm
        _ ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by norm_num)
    linarith
  have hpow1 : ∀ x ∈ Ioc (0 : ℝ) 1, x ^ ((m : ℝ) - 1) ≤ 1 := fun x hx =>
    Real.rpow_le_one hx.1.le hx.2 (by linarith)
  have hsplit1 : ∀ x : ℝ, 0 < x → x ^ ((m : ℝ) - 2) * x = x ^ ((m : ℝ) - 1) := fun x hx => by
    rw [← Real.rpow_add_one hx.ne']; ring_nf
  have hhx : ∀ x ∈ Ioc (0 : ℝ) 1, |h x| ≤ |C₁| * x := fun x hx =>
    (hC₁ x (Ioc_subset_Icc_self hx)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hx.1.le)
  -- the primitive `F = r^{m−1} ln r h`
  set F := fun x : ℝ => x ^ ((m : ℝ) - 1) * Real.log x * h x with hF
  set f₁ := fun x : ℝ => x ^ ((m : ℝ) - 2) * Real.log x * h x with hf₁
  set f₂ := fun x : ℝ => x ^ ((m : ℝ) - 2) * h x with hf₂
  set f₃ := fun x : ℝ => x ^ ((m : ℝ) - 1) * Real.log x * deriv h x with hf₃
  have hderiv : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt F (((m : ℝ) - 1) * f₁ x + f₂ x + f₃ x) x := fun x hx => by
    have hx0 : (0 : ℝ) < x := hx
    have := ((Real.hasDerivAt_rpow_const (p := (m : ℝ) - 1) (Or.inl hx0.ne')).mul
      (Real.hasDerivAt_log hx0.ne')).mul ((hhd.differentiable (by simp)) x).hasDerivAt
    convert this using 1
    have e : x ^ ((m : ℝ) - 1) * x⁻¹ = x ^ ((m : ℝ) - 2) := by
      rw [← hsplit1 x hx0, mul_assoc, mul_inv_cancel₀ hx0.ne', mul_one]
    rw [show (m : ℝ) - 1 - 1 = (m : ℝ) - 2 by ring, e]
    simp only [hf₁, hf₂, hf₃, Pi.mul_apply]
    ring
  -- integrability of the pieces
  have hc1 : ContinuousOn f₁ (Ioi 0) :=
    fun x hx => (((Real.continuousAt_rpow_const x _ (Or.inl (ne_of_gt hx))).mul
      (Real.continuousAt_log (ne_of_gt hx))).mul hhd.continuous.continuousAt).continuousWithinAt
  have hc2 : ContinuousOn f₂ (Ioi 0) :=
    fun x hx => ((Real.continuousAt_rpow_const x _ (Or.inl (ne_of_gt hx))).mul
      hhd.continuous.continuousAt).continuousWithinAt
  have hc3 : ContinuousOn f₃ (Ioi 0) :=
    fun x hx => (((Real.continuousAt_rpow_const x _ (Or.inl (ne_of_gt hx))).mul
      (Real.continuousAt_log (ne_of_gt hx))).mul hdd.continuous.continuousAt).continuousWithinAt
  have hb1 : ∀ x ∈ Ioc (0 : ℝ) 1, |f₁ x| ≤ (3 * |C₁|) * x ^ (-(1 / 2 : ℝ)) := fun x hx => by
    have hx0 := hx.1
    simp only [hf₁]
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    calc x ^ ((m : ℝ) - 2) * |Real.log x| * |h x|
        ≤ x ^ ((m : ℝ) - 2) * (3 * x ^ (-(1 / 2 : ℝ))) * (|C₁| * x) := by
          gcongr
          · exact hlogb x hx
          · exact hhx x hx
      _ = 3 * |C₁| * x ^ (-(1 / 2 : ℝ)) * (x ^ ((m : ℝ) - 2) * x) := by ring
      _ ≤ 3 * |C₁| * x ^ (-(1 / 2 : ℝ)) * 1 := by
          rw [hsplit1 x hx0]
          gcongr
          exact hpow1 x hx
      _ = (3 * |C₁|) * x ^ (-(1 / 2 : ℝ)) := by ring
  have hb2 : ∀ x ∈ Ioc (0 : ℝ) 1, |f₂ x| ≤ |C₁| * x ^ (-(1 / 2 : ℝ)) := fun x hx => by
    have hx0 := hx.1
    have h1 : (1 : ℝ) ≤ x ^ (-(1 / 2 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx.2 (by norm_num)
    simp only [hf₂]
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    calc x ^ ((m : ℝ) - 2) * |h x| ≤ x ^ ((m : ℝ) - 2) * (|C₁| * x) := by
          gcongr; exact hhx x hx
      _ = |C₁| * (x ^ ((m : ℝ) - 2) * x) := by ring
      _ ≤ |C₁| * 1 := by rw [hsplit1 x hx0]; gcongr; exact hpow1 x hx
      _ ≤ |C₁| * x ^ (-(1 / 2 : ℝ)) := by gcongr
  have hb3 : ∀ x ∈ Ioc (0 : ℝ) 1, |f₃ x| ≤ (3 * |C₂|) * x ^ (-(1 / 2 : ℝ)) := fun x hx => by
    have hx0 := hx.1
    have hdx : |deriv h x| ≤ |C₂| := by
      have := hC₂ x (Ioc_subset_Icc_self hx)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self _)
    simp only [hf₃]
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx0 _)]
    calc x ^ ((m : ℝ) - 1) * |Real.log x| * |deriv h x|
        ≤ 1 * (3 * x ^ (-(1 / 2 : ℝ))) * |C₂| := by
          gcongr
          · exact hpow1 x hx
          · exact hlogb x hx
      _ = (3 * |C₂|) * x ^ (-(1 / 2 : ℝ)) := by ring
  have hi1 : IntegrableOn f₁ (Ioi 0) :=
    integrableOn_Ioi_of_le_rpow hc1 (R := R) (fun x hx => by simp [hf₁, hR x hx]) hb1
  have hi2 : IntegrableOn f₂ (Ioi 0) :=
    integrableOn_Ioi_of_le_rpow hc2 (R := R) (fun x hx => by simp [hf₂, hR x hx]) hb2
  have hi3 : IntegrableOn f₃ (Ioi 0) :=
    integrableOn_Ioi_of_le_rpow hc3 (R := R) (fun x hx => by simp [hf₃, hRd x hx]) hb3
  -- the boundary values of `F`
  have hF0 : F 0 = 0 := by simp [hF]
  have hcont : ContinuousWithinAt F (Ici 0) 0 := by
    rw [ContinuousWithinAt, hF0]
    have hlim : Tendsto (fun x : ℝ => (3 * |C₁|) * x ^ (1 / 2 : ℝ)) (𝓝[Ici 0] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 (1 / 2 : ℝ) (Or.inr (by norm_num))).const_mul
        (3 * |C₁|)).tendsto
      rw [Real.zero_rpow (by norm_num), mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds zero_lt_one)] with x hx
    rcases eq_or_lt_of_le (show (0 : ℝ) ≤ x from hx.1) with h' | h'
    · subst h'; rw [hF0, norm_zero]; positivity
    · have hxI : x ∈ Ioc (0 : ℝ) 1 := ⟨h', hx.2.le⟩
      have := hb1 x hxI
      have e : F x = x * f₁ x := by
        simp only [hF, hf₁]; rw [← hsplit1 x h']; ring
      rw [Real.norm_eq_abs, e, abs_mul, abs_of_pos h']
      calc x * |f₁ x| ≤ x * ((3 * |C₁|) * x ^ (-(1 / 2 : ℝ))) := by gcongr
        _ = (3 * |C₁|) * (x * x ^ (-(1 / 2 : ℝ))) := by ring
        _ = (3 * |C₁|) * x ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_one_add' h'.le (by norm_num)]; norm_num
  have hlimF : Tendsto F atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop R] with x hx
    simp [hF, hR x hx]
  have i12 : IntegrableOn (fun x => ((m : ℝ) - 1) * f₁ x + f₂ x) (Ioi 0) :=
    (hi1.const_mul _).add hi2
  have i123 : IntegrableOn (fun x => ((m : ℝ) - 1) * f₁ x + f₂ x + f₃ x) (Ioi 0) := i12.add hi3
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv i123 hlimF
  rw [hF0, sub_zero, integral_add i12 hi3, integral_add (hi1.const_mul _) hi2,
    integral_const_mul] at hFTC
  -- polar coordinates
  rw [integral_comp_euclideanNorm_mul hm (w := Real.log)
    (integrable_log_euclideanNorm_mul hm (contDiff_coordDeriv hφ j)
      (hasCompactSupport_coordDeriv hcs j))]
  have hpt : EqOn (fun r => r ^ (m - 1) * (Real.log r * sphereIntegralRadial m (coordDeriv j φ) r))
      (fun r => ((m : ℝ) - 1) * f₁ r + f₃ r) (Ioi 0) := fun r hr => by
    have hr0 : (0 : ℝ) < r := hr
    have e := mul_sphereIntegralRadial_coordDeriv hm hφ j hr0
    have hpow : r ^ (m - 1) = r ^ ((m : ℝ) - 2) * r := by
      rw [hsplit1 r hr0, ← Real.rpow_natCast, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    simp only [hf₁, hf₃]
    rw [hpow, ← hsplit1 r hr0]
    linear_combination (r ^ ((m : ℝ) - 2) * Real.log r) * e
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_add (hi1.const_mul _) hi3,
    integral_const_mul]
  -- `⟨U_{−1}, φ⟩ⱼ = ∫₀^∞ r^{m−2} h`
  have hU : radialFinitePartCoord m j (-1) φ = ∫ r in Ioi 0, f₂ r := by
    rw [radialFinitePartCoord, finitePart, show (-1 : ℝ) + m - 1 = (m : ℝ) - 2 by ring]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    have hidx : finitePartIndex ((m : ℝ) - 2) ≤ 1 := by
      rw [finitePartIndex, Int.floor_toNat]
      exact Nat.floor_le_of_le (by push_cast; linarith)
    have hT : taylorAtZero h (finitePartIndex ((m : ℝ) - 2)) x = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hidx with h' | h'
      · rw [h', taylorAtZero_zero]
      · rw [h', hT1]
    show x ^ ((m : ℝ) - 2) * (h x - taylorAtZero h _ x) = _
    rw [hT, sub_zero]
  rw [hU]
  linear_combination -hFTC

/-! ## Proposition 3.1 (iii)–(iv): the angular derivative -/

/-- `∑ⱼ ωⱼ² = 1` on the unit sphere. -/
theorem sum_sq_coord_unitSphere (w : unitSphere m) :
    ∑ k, (w : EuclideanSpace ℝ (Fin m)) k ^ 2 = 1 := by
  have h := sq_euclideanNorm (euclideanSpaceEquiv m (w : EuclideanSpace ℝ (Fin m)))
  rw [euclideanNorm_euclideanSpaceEquiv, mem_unitSphere_iff.1 w.2, one_pow, euclideanNormSq] at h
  simpa [euclideanSpaceEquiv_apply_coord] using h.symm

/-- **The radial derivative of `a_mΣ¹ⱼ[φ]`, times `r`**: `r ∂_r ∫ ωⱼ φ(rω) dσ = ∫ ωⱼ (Eφ)(rω) dσ`,
`E = ∑ₖ xₖ∂ₖ` the Euler operator. -/
theorem mul_deriv_sphereIntegralRadialCoord (hφ : ContDiff ℝ ∞ φ) (j : Fin m) (r : ℝ) :
    r * deriv (sphereIntegralRadialCoord m j φ) r = sphereIntegralRadialCoord m j (eulerOp φ) r := by
  have hd := hasDerivAt_sphereIntegral (n := m)
    (K := fun t w => (w : EuclideanSpace ℝ (Fin m)) j * φ (t • euclideanSpaceEquiv m w))
    (K' := fun t w => (w : EuclideanSpace ℝ (Fin m)) j *
      fderiv ℝ φ (t • euclideanSpaceEquiv m w) (euclideanSpaceEquiv m w))
    (t₀ := r) one_pos (fun t _ => by fun_prop) ?_ (fun t _ w => ?_)
  · have heq : (fun t => ∫ w, (w : EuclideanSpace ℝ (Fin m)) j *
        φ (t • euclideanSpaceEquiv m w) ∂sphereMeasure m) = sphereIntegralRadialCoord m j φ := rfl
    rw [heq] at hd
    rw [hd.deriv, sphereIntegralRadialCoord, ← integral_const_mul]
    congr 1
    funext w
    rw [fderiv_apply_eq_sum_coordDeriv, eulerOp, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, euclideanSpaceEquiv_apply_coord]
    ring
  · exact ((by fun_prop : Continuous fun p : ℝ × unitSphere m =>
      (p.2 : EuclideanSpace ℝ (Fin m)) j).mul (Continuous.clm_apply
        ((hφ.continuous_fderiv (by simp)).comp (by fun_prop)) (by fun_prop))).continuousOn
  · have := ((hφ.differentiable (by simp)) (t • euclideanSpaceEquiv m w)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).smul_const (euclideanSpaceEquiv m w))
    rw [one_smul] at this
    exact this.const_mul _

variable (m) in
/-- **The angular derivative** `∂_ω = r∂ − ωE`, the `j`-th coordinate
`(∂_ωφ)ⱼ(x) = |x| ∂ⱼφ(x) − (xⱼ/|x|) ∑ₖ xₖ∂ₖφ(x)` [BDS04, §2: `∂ = ω∂_r + ∂_ω/r`]. -/
def angularDeriv (j : Fin m) (φ : EuclideanPoint m → ℝ) (x : EuclideanPoint m) : ℝ :=
  euclideanNorm x * coordDeriv j φ x - x j / euclideanNorm x * eulerOp φ x

theorem angularDeriv_smul (j : Fin m) (φ : EuclideanPoint m → ℝ) {r : ℝ} (hr : 0 < r)
    (w : unitSphere m) :
    angularDeriv m j φ (r • euclideanSpaceEquiv m w) =
      r * coordDeriv j φ (r • euclideanSpaceEquiv m w) -
        (w : EuclideanSpace ℝ (Fin m)) j * eulerOp φ (r • euclideanSpaceEquiv m w) := by
  rw [angularDeriv, euclideanNorm_smul_unitSphere, abs_of_pos hr, Pi.smul_apply, smul_eq_mul,
    euclideanSpaceEquiv_apply_coord, mul_div_cancel_left₀ _ hr.ne']

/-- `a_mΣ¹ⱼ[(∂_ωφ)ₖ](r) = r a_mΣ¹ⱼ[∂ₖφ](r) − ∫ ωⱼωₖ (Eφ)(rω) dσ`, `r > 0`. -/
theorem sphereIntegralRadialCoord_angularDeriv (hφ : ContDiff ℝ ∞ φ) (j k : Fin m) {r : ℝ}
    (hr : 0 < r) :
    sphereIntegralRadialCoord m j (angularDeriv m k φ) r =
      r * sphereIntegralRadialCoord m j (coordDeriv k φ) r -
        ∫ w, (w : EuclideanSpace ℝ (Fin m)) j * (w : EuclideanSpace ℝ (Fin m)) k *
          eulerOp φ (r • euclideanSpaceEquiv m w) ∂sphereMeasure m := by
  have hc := (contDiff_coordDeriv hφ k).continuous
  have he := (contDiff_eulerOp hφ).continuous
  rw [sphereIntegralRadialCoord, sphereIntegralRadialCoord, ← integral_const_mul,
    ← integral_sub (integrable_sphereMeasure_of_continuous (by fun_prop))
      (integrable_sphereMeasure_of_continuous (by fun_prop))]
  congr 1
  funext w
  rw [angularDeriv_smul k φ hr]
  ring

/-- **[BDS04, Proposition 3.1 (iii)]**: `Σ⁰[∂_ωφ] = (m − 1)Σ¹[φ]`, in coordinates and times
`a_m`: `∫ (∂_ωφ)ⱼ(rω) dσ = (m − 1)∫ ωⱼφ(rω) dσ`, `r > 0`. -/
theorem sphereIntegralRadial_angularDeriv (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (j : Fin m)
    {r : ℝ} (hr : 0 < r) :
    sphereIntegralRadial m (angularDeriv m j φ) r = ((m : ℝ) - 1) * sphereIntegralRadialCoord m j φ r := by
  have hc := (contDiff_coordDeriv hφ j).continuous
  have he := (contDiff_eulerOp hφ).continuous
  have h1 : sphereIntegralRadial m (angularDeriv m j φ) r =
      r * sphereIntegralRadial m (coordDeriv j φ) r -
        sphereIntegralRadialCoord m j (eulerOp φ) r := by
    rw [sphereIntegralRadial, sphereIntegralRadial, sphereIntegralRadialCoord, ← integral_const_mul,
      ← integral_sub (integrable_sphereMeasure_of_continuous (by fun_prop))
        (integrable_sphereMeasure_of_continuous (by fun_prop))]
    congr 1
    funext w
    rw [angularDeriv_smul j φ hr]
  rw [h1, ← mul_deriv_sphereIntegralRadialCoord hφ j r]
  linear_combination mul_sphereIntegralRadial_coordDeriv hm hφ j hr

/-- **[BDS04, Proposition 3.1 (iv)], the scalar part**: `Σ¹[∂_ωφ] = 0`; its scalar part,
`∑ⱼ ∫ ωⱼ(∂_ωφ)ⱼ(rω) dσ = 0`, `r > 0`, vanishes pointwise. -/
theorem sum_sphereIntegralRadialCoord_angularDeriv (hφ : ContDiff ℝ ∞ φ) {r : ℝ} (hr : 0 < r) :
    ∑ j, sphereIntegralRadialCoord m j (angularDeriv m j φ) r = 0 := by
  have hc : ∀ j, Continuous (coordDeriv j φ) := fun j => (contDiff_coordDeriv hφ j).continuous
  have he := (contDiff_eulerOp hφ).continuous
  simp only [sphereIntegralRadialCoord]
  rw [← integral_finsetSum _ fun j _ => integrable_sphereMeasure_of_continuous (by
    have := hc j
    simp only [angularDeriv]
    exact (by fun_prop : Continuous fun w : unitSphere m => (w : EuclideanSpace ℝ (Fin m)) j).mul
      (by
        refine continuous_iff_continuousAt.2 fun w => ?_
        refine (ContinuousAt.congr (f := fun w : unitSphere m => r * coordDeriv j φ
          (r • euclideanSpaceEquiv m w) - (w : EuclideanSpace ℝ (Fin m)) j *
            eulerOp φ (r • euclideanSpaceEquiv m w)) (by fun_prop) ?_)
        exact Eventually.of_forall fun w => (angularDeriv_smul j φ hr w).symm))]
  refine (integral_congr_ae (Eventually.of_forall fun w => ?_)).trans (integral_zero _ _)
  simp only [angularDeriv_smul _ φ hr]
  have hE : eulerOp φ (r • euclideanSpaceEquiv m w) =
      r * ∑ k, (w : EuclideanSpace ℝ (Fin m)) k * coordDeriv k φ (r • euclideanSpaceEquiv m w) := by
    rw [eulerOp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, euclideanSpaceEquiv_apply_coord]
    ring
  have hs := sum_sq_coord_unitSphere w
  calc ∑ j, (w : EuclideanSpace ℝ (Fin m)) j * (r * coordDeriv j φ (r • euclideanSpaceEquiv m w) -
        (w : EuclideanSpace ℝ (Fin m)) j * eulerOp φ (r • euclideanSpaceEquiv m w))
      = r * ∑ j, (w : EuclideanSpace ℝ (Fin m)) j * coordDeriv j φ (r • euclideanSpaceEquiv m w) -
        (∑ j, (w : EuclideanSpace ℝ (Fin m)) j ^ 2) * eulerOp φ (r • euclideanSpaceEquiv m w) := by
        rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
    _ = 0 := by rw [hs, hE]; ring

/-- **[BDS04, Proposition 3.1 (iv)], the bivector part**: `∫ ωⱼ(∂_ωφ)ₖ(rω) dσ =
∫ ωₖ(∂_ωφ)ⱼ(rω) dσ`, `r > 0`. -/
theorem sphereIntegralRadialCoord_angularDeriv_comm (hφ : ContDiff ℝ ∞ φ) (j k : Fin m) {r : ℝ}
    (hr : 0 < r) :
    sphereIntegralRadialCoord m j (angularDeriv m k φ) r =
      sphereIntegralRadialCoord m k (angularDeriv m j φ) r := by
  rw [sphereIntegralRadialCoord_angularDeriv hφ j k hr, sphereIntegralRadialCoord_angularDeriv hφ k j hr,
    sphereIntegralRadialCoord_coordDeriv_comm hφ k j r]
  congr 2
  funext w
  ring

/-! ## The spherical means `Σ⁰`, `Σ¹` and Propositions 3.2–3.3 -/

variable (m) in
/-- **The spherical mean** `Σ⁰[φ](r) = (1/a_m) ∫ φ(rω) dS(ω)` [BDS04, §3]. -/
def sphericalMean (φ : EuclideanPoint m → ℝ) (r : ℝ) : ℝ :=
  ((sphereMeasure m).real univ)⁻¹ * sphereIntegralRadial m φ r

variable (m) in
/-- **The generalized spherical mean** `Σ¹[φ](r) = (1/a_m) ∫ ωφ(rω) dS(ω)` [BDS04, §3], its
`j`-th coordinate. -/
def sphericalMeanCoord (j : Fin m) (φ : EuclideanPoint m → ℝ) (r : ℝ) : ℝ :=
  ((sphereMeasure m).real univ)⁻¹ * sphereIntegralRadialCoord m j φ r

/-- **[BDS04, Proposition 3.2]**: `Σ⁰[φ]` is an even test function on the `r`-axis, its odd
derivatives vanish at `0`, and `{∂^{2l}φ}_{x=0} = (−1)ˡ C(l){∂_r^{2l}Σ⁰[φ]}_{r=0}`, with
`∂^{2l} = (−Δ)ˡ`. -/
theorem sphericalMean_taylor (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ) :
    (∀ r, sphericalMean m φ (-r) = sphericalMean m φ r) ∧ ContDiff ℝ ∞ (sphericalMean m φ) ∧
      HasCompactSupport (sphericalMean m φ) ∧
      (∀ k : ℕ, Odd k → iteratedDeriv k (sphericalMean m φ) 0 = 0) ∧
      ∀ l : ℕ, (-1) ^ l * (hessianTrace^[l] φ) 0 =
        (-1) ^ l * sphericalMeanCoeff m l * iteratedDeriv (2 * l) (sphericalMean m φ) 0 := by
  have hM := contDiff_sphereIntegralRadial (m := m) hφ
  have hd : ∀ k, iteratedDeriv k (sphericalMean m φ) 0 =
      ((sphereMeasure m).real univ)⁻¹ * iteratedDeriv k (sphereIntegralRadial m φ) 0 := fun k =>
    iteratedDeriv_const_mul _ (hM.contDiffAt.of_le (mod_cast le_top))
  have ha := sphereMeasure_real_univ_pos hm
  refine ⟨fun r => by simp [sphericalMean, sphereIntegralRadial_neg], contDiff_const.mul hM,
    (hasCompactSupport_sphereIntegralRadial hcs).mul_left, fun k hk => by
      rw [hd, iteratedDeriv_sphereIntegralRadial_zero_of_odd hφ hk, mul_zero], fun l => ?_⟩
  rw [hd, iteratedDeriv_two_mul_sphereIntegralRadial_zero_eq_div hm hφ]
  have hC := sphericalMeanCoeff_pos hm l
  unfold sphericalMeanCoeff at hC ⊢
  field_simp

/-- **[BDS04, Proposition 3.3]**: `Σ¹[φ]` is an odd test function on the `r`-axis, its even
derivatives vanish at `0`, and `{∂^{2l+1}φ}_{x=0} = (−1)ˡ C(l + 1){∂_r^{2l+1}Σ¹[φ]}_{r=0}`, in
coordinates, `∂^{2l+1}φ = (−1)ˡ ∂Δˡφ`. -/
theorem sphericalMeanCoord_taylor (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (j : Fin m) :
    (∀ r, sphericalMeanCoord m j φ (-r) = -sphericalMeanCoord m j φ r) ∧
      ContDiff ℝ ∞ (sphericalMeanCoord m j φ) ∧ HasCompactSupport (sphericalMeanCoord m j φ) ∧
      (∀ k : ℕ, Even k → iteratedDeriv k (sphericalMeanCoord m j φ) 0 = 0) ∧
      ∀ l : ℕ, (-1) ^ l * coordDeriv j (hessianTrace^[l] φ) 0 =
        (-1) ^ l * sphericalMeanCoeff m (l + 1) *
          iteratedDeriv (2 * l + 1) (sphericalMeanCoord m j φ) 0 := by
  have hh := contDiff_sphereIntegralRadialCoord hφ j
  have hd : ∀ k, iteratedDeriv k (sphericalMeanCoord m j φ) 0 =
      ((sphereMeasure m).real univ)⁻¹ * iteratedDeriv k (sphereIntegralRadialCoord m j φ) 0 :=
    fun k => iteratedDeriv_const_mul _ (hh.contDiffAt.of_le (mod_cast le_top))
  have ha := sphereMeasure_real_univ_pos hm
  refine ⟨fun r => by simp [sphericalMeanCoord, sphereIntegralRadialCoord_neg], contDiff_const.mul hh,
    (hasCompactSupport_sphereIntegralRadialCoord hcs j).mul_left, fun k hk => by
      rw [hd, iteratedDeriv_sphereIntegralRadialCoord_zero_of_even j φ hk, mul_zero], fun l => ?_⟩
  rw [hd, iteratedDeriv_two_mul_add_one_sphereIntegralRadialCoord_zero_eq_div hm hφ]
  have hC := sphericalMeanCoeff_pos hm (l + 1)
  unfold sphericalMeanCoeff at hC ⊢
  push_cast at hC ⊢
  field_simp

/-- **[BDS04, §3]**: `{Σ⁰[φ]}_{r=0} = φ(0)`, `{Σ¹[φ]}_{r=0} = 0`, and `∫_{S^{m−1}} ω dS(ω) = 0`. -/
theorem sphericalMean_zero (hm : 0 < m) (φ : EuclideanPoint m → ℝ) :
    sphericalMean m φ 0 = φ 0 ∧ (∀ j, sphericalMeanCoord m j φ 0 = 0) ∧
      ∀ j : Fin m, ∫ w : unitSphere m, (w : EuclideanSpace ℝ (Fin m)) j ∂sphereMeasure m = 0 := by
  have ha := (sphereMeasure_real_univ_pos hm).ne'
  refine ⟨by rw [sphericalMean, sphereIntegralRadial_zero, ← mul_assoc, inv_mul_cancel₀ ha, one_mul],
    fun j => ?_, fun j => integral_sphere_clm_eq_zero (EuclideanSpace.proj j)⟩
  have := sphereIntegralRadialCoord_neg j φ 0
  rw [neg_zero] at this
  rw [sphericalMeanCoord, show sphereIntegralRadialCoord m j φ 0 = 0 by linarith, mul_zero]

/-! ## Section 6: the specific distributions -/

/-- **[BDS04, Proposition 5.1]**, `∂T_0 = ∂1 = 0`: `⟨T_0, ∂ⱼφ⟩ = 0`. -/
theorem radialFinitePart_zero_coordDeriv (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (j : Fin m) : radialFinitePart m 0 (coordDeriv j φ) = 0 := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 j
  have := neg_radialFinitePart_coordDeriv_of_ne hφ hcs j (s := 0) fun l h => by
    have : (0 : ℝ) < m := by exact_mod_cast hm
    have : (0 : ℝ) ≤ l := by positivity
    linarith
  linarith

/-- **[BDS04, §6.1]**, `∂T_1 = ∂r = U_0 = ω`: `−⟨T_1, ∂ⱼφ⟩ = ⟨U_0, φ⟩ⱼ`. -/
theorem neg_radialFinitePart_one_coordDeriv (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (j : Fin m) : -radialFinitePart m 1 (coordDeriv j φ) = radialFinitePartCoord m j 0 φ := by
  have := neg_radialFinitePart_coordDeriv_of_ne hφ hcs j (s := 1) fun l h => by
    have : (0 : ℝ) ≤ m := by positivity
    have : (0 : ℝ) ≤ l := by positivity
    linarith
  rw [this, sub_self, one_mul]

/-- **[BDS04, §6.1]**, `∂ω = ω∂ = −(m − 1)T_{−1} = −(m − 1)/r = −Δr`, `m ≥ 2`: the scalar part
`∑ⱼ ⟨U_0, ∂ⱼφ⟩ⱼ = −(m − 1)⟨T_{−1}, φ⟩`, and `⟨T_1, Δφ⟩ = (m − 1)⟨T_{−1}, φ⟩`. -/
theorem sum_radialFinitePartCoord_zero_coordDeriv (hm : 2 ≤ m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) :
    ∑ j, radialFinitePartCoord m j 0 (coordDeriv j φ) = -(((m : ℝ) - 1) * radialFinitePart m (-1) φ) ∧
      radialFinitePart m 1 (hessianTrace φ) = ((m : ℝ) - 1) * radialFinitePart m (-1) φ := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  refine ⟨?_, ?_⟩
  · have := sum_radialFinitePartCoord_coordDeriv_of_ne hφ hcs (s := 0) fun l h => by
      have : (0 : ℝ) ≤ l := by positivity
      linarith
    rw [this, zero_sub, zero_add]
  · rw [radialFinitePart_hessianTrace_of_pos hφ hcs (by linarith),
      show (1 : ℝ) - 2 = -1 by norm_num]
    ring

/-- The coordinates of `a_mΣ¹[∑ₖ fₖ]`. -/
theorem sphereIntegralRadialCoord_finsetSum {ι : Type*} (I : Finset ι)
    {f : ι → EuclideanPoint m → ℝ} (hf : ∀ k ∈ I, Continuous (f k)) (j : Fin m) (r : ℝ) :
    sphereIntegralRadialCoord m j (fun y => ∑ k ∈ I, f k y) r =
      ∑ k ∈ I, sphereIntegralRadialCoord m j (f k) r := by
  simp only [sphereIntegralRadialCoord, Finset.mul_sum]
  exact integral_finsetSum _ fun k hk => integrable_sphereMeasure_of_continuous (by
    have := hf k hk
    fun_prop)

/-- The strip index of a real `μ ∉ {−1, −2, …}`: `−N − 1 < μ < −N` or `N = 0`. -/
theorem finitePartIndex_strip {μ : ℝ} (h : ∀ k : ℕ, 0 < k → μ ≠ -(k : ℝ)) :
    -(finitePartIndex μ : ℝ) - 1 < μ ∧ (finitePartIndex μ = 0 ∨ μ < -(finitePartIndex μ : ℝ)) := by
  rcases lt_or_ge (-1) μ with hμ | hμ
  · rw [finitePartIndex_of_lt hμ]; exact ⟨by simpa using hμ, Or.inl rfl⟩
  · have hfl : finitePartIndex μ = ⌊-μ⌋₊ := by rw [finitePartIndex, Int.floor_toNat]
    have hle : (finitePartIndex μ : ℝ) ≤ -μ := by rw [hfl]; exact Nat.floor_le (by linarith)
    have hlt : -μ < (finitePartIndex μ : ℝ) + 1 := by rw [hfl]; exact Nat.lt_floor_add_one _
    refine ⟨by linarith, Or.inr ?_⟩
    have hpos : 0 < finitePartIndex μ := by
      have : (0 : ℝ) < finitePartIndex μ := by linarith
      exact_mod_cast this
    have hne := h _ hpos
    rcases lt_or_eq_of_le hle with h' | h'
    · linarith
    · exact absurd (by linarith) hne

/-- A finite sum of compactly supported functions on `ℝ^m` has compact support. -/
theorem hasCompactSupport_finsetSum_euclidean {ι : Type*} (I : Finset ι)
    {f : ι → EuclideanPoint m → ℝ} (hc : ∀ k ∈ I, HasCompactSupport (f k)) :
    HasCompactSupport (fun y => ∑ k ∈ I, f k y) := by
  classical
  induction I using Finset.induction_on with
  | empty => exact HasCompactSupport.zero
  | insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hc a (Finset.mem_insert_self a I)).add (ih fun k hk => hc k (Finset.mem_insert_of_mem hk))

/-- **`U_s` is additive** off the exponents `μ = s + m − 1 = −2, −4, …`. -/
theorem radialFinitePartCoord_finsetSum {ι : Type*} (I : Finset ι) {f : ι → EuclideanPoint m → ℝ}
    (hf : ∀ k ∈ I, ContDiff ℝ ∞ (f k)) (hc : ∀ k ∈ I, HasCompactSupport (f k)) (j : Fin m)
    {s : ℝ} (hs : ∀ l : ℕ, s + m - 1 ≠ -((2 * l + 2 : ℕ) : ℝ)) :
    radialFinitePartCoord m j s (fun y => ∑ k ∈ I, f k y) =
      ∑ k ∈ I, radialFinitePartCoord m j s (f k) := by
  have hsum : sphereIntegralRadialCoord m j (fun y => ∑ k ∈ I, f k y) =
      fun r => ∑ k ∈ I, sphereIntegralRadialCoord m j (f k) r :=
    funext (sphereIntegralRadialCoord_finsetSum I (fun k hk => (hf k hk).continuous) j)
  have hsd : ContDiff ℝ ∞ (fun y => ∑ k ∈ I, f k y) := ContDiff.sum fun k hk => hf k hk
  have hsc : HasCompactSupport (fun y => ∑ k ∈ I, f k y) := hasCompactSupport_finsetSum_euclidean I hc
  by_cases hodd : ∃ l : ℕ, s + m - 1 = -((2 * l + 1 : ℕ) : ℝ)
  · obtain ⟨l, hl⟩ := hodd
    rw [radialFinitePartCoord_eq_pseudofunction hsd hsc j hl, hsum,
      pseudofunction_finsetSum _ (fun k hk => contDiff_sphereIntegralRadialCoord (hf k hk) j)
        (fun k hk => hasCompactSupport_sphereIntegralRadialCoord (hc k hk) j)]
    exact Finset.sum_congr rfl fun k hk =>
      (radialFinitePartCoord_eq_pseudofunction (hf k hk) (hc k hk) j hl).symm
  · push Not at hodd
    have hne : ∀ k : ℕ, 0 < k → s + m - 1 ≠ -(k : ℝ) := fun k hk h => by
      rcases Nat.even_or_odd' k with ⟨l, rfl | rfl⟩
      · exact hs (l - 1) (by rw [h]; congr 2; omega)
      · exact hodd l h
    obtain ⟨h1, h2⟩ := finitePartIndex_strip hne
    simp only [radialFinitePartCoord]
    rw [hsum]
    exact finitePart_finsetSum _ (fun k hk => contDiff_sphereIntegralRadialCoord (hf k hk) j)
      (fun k hk => hasCompactSupport_sphereIntegralRadialCoord (hc k hk) j) h1 h2

/-- **`ΔU_s = −∂²U_s`**: `⟨U_s, Δφ⟩ⱼ = (s + m − 1)(s − 1)⟨U_{s−2}, φ⟩ⱼ` for `s + m − 1` off
`{0, −2, −4, …}`, from Propositions 5.2 and 5.1 [BDS04, §6]. -/
theorem radialFinitePartCoord_hessianTrace (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (j : Fin m) {s : ℝ} (hs : ∀ l : ℕ, s + m - 1 ≠ -(2 * (l : ℝ))) :
    radialFinitePartCoord m j s (hessianTrace φ) =
      (s + m - 1) * (s - 1) * radialFinitePartCoord m j (s - 2) φ := by
  have hd : ∀ k, ContDiff ℝ ∞ (coordDeriv k (coordDeriv k φ)) := fun k =>
    contDiff_coordDeriv (contDiff_coordDeriv hφ k) k
  have hdc : ∀ k, HasCompactSupport (coordDeriv k (coordDeriv k φ)) := fun k =>
    hasCompactSupport_coordDeriv (hasCompactSupport_coordDeriv hcs k) k
  rw [hessianTrace_eq_sum_coordDeriv hφ, radialFinitePartCoord_finsetSum _ (fun k _ => hd k)
    (fun k _ => hdc k) j (fun l h => hs (l + 1) (by rw [h]; push_cast; ring))]
  have hk : ∀ k, radialFinitePartCoord m j s (coordDeriv k (coordDeriv k φ)) =
      radialFinitePartCoord m k s (coordDeriv k (coordDeriv j φ)) := fun k => by
    rw [radialFinitePartCoord_coordDeriv_comm (contDiff_coordDeriv hφ k) k j s,
      coordDeriv_comm hφ j k]
  rw [Finset.sum_congr rfl fun k _ => hk k,
    sum_radialFinitePartCoord_coordDeriv_of_ne (contDiff_coordDeriv hφ j)
      (hasCompactSupport_coordDeriv hcs j) (s := s) fun l h => hs l (by rw [h]; ring)]
  have h51 := neg_radialFinitePart_coordDeriv_of_ne hφ hcs j (s := s - 1) fun l h =>
    hs l (by linarith)
  rw [show s - 1 - 1 = s - 2 by ring] at h51
  linear_combination (s + m - 1) * h51

/-- **[BDS04, §6.1]**, `Δω = (m − 1)∂(1/r) = −(m − 1)U_{−2}`, `m ≥ 2`:
`⟨U_0, Δφ⟩ⱼ = −(m − 1)⟨U_{−2}, φ⟩ⱼ`. -/
theorem radialFinitePartCoord_zero_hessianTrace (hm : 2 ≤ m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (j : Fin m) :
    radialFinitePartCoord m j 0 (hessianTrace φ) =
      -(((m : ℝ) - 1) * radialFinitePartCoord m j (-2) φ) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [radialFinitePartCoord_hessianTrace hφ hcs j fun l h => by
    have : (0 : ℝ) ≤ l := by positivity
    linarith]
  norm_num
  ring

/-- **[BDS04, §6.2 (ii)]**, `Pv ω̄/r^m = (1/(m − 1)) ∂(1/r^{m−1})`, `m ≥ 2`, with
`U_{−m} = −Pv ω̄/r^m`: `−⟨U_{−m}, φ⟩ⱼ = (1/(m − 1))(−⟨T_{1−m}, ∂ⱼφ⟩)`. -/
theorem neg_radialFinitePartCoord_neg_eq (hm : 2 ≤ m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (j : Fin m) :
    -radialFinitePartCoord m j (-(m : ℝ)) φ =
      1 / ((m : ℝ) - 1) * -radialFinitePart m (1 - m) (coordDeriv j φ) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  rw [neg_radialFinitePart_coordDeriv_of_ne hφ hcs j fun l h => by
      have : (0 : ℝ) ≤ l := by positivity
      linarith,
    show (1 : ℝ) - m - 1 = -m by ring]
  have h1 : (m : ℝ) - 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **[BDS04, §6.2 (iii)]**, `∂(Pv ω̄/r^m) = −∂U_{−m} = −T_{−m−1} = −Fp 1/r^{m+1}`: the scalar part
`−∑ⱼ ⟨U_{−m}, ∂ⱼφ⟩ⱼ = −⟨T_{−m−1}, φ⟩`. -/
theorem neg_sum_radialFinitePartCoord_neg_coordDeriv (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) :
    -∑ j, radialFinitePartCoord m j (-(m : ℝ)) (coordDeriv j φ) =
      -radialFinitePart m (-(m : ℝ) - 1) φ := by
  rw [sum_radialFinitePartCoord_coordDeriv_of_ne hφ hcs fun l h => by
    have : (2 * l : ℝ) = 1 := by linarith
    have h2 : (2 * l : ℕ) = 1 := by exact_mod_cast this
    omega]
  ring

/-- **[BDS04, §6.2 (iv)]**, `Δ(Pv ω̄/r^m) = ∂T_{−m−1} = −(m + 1)U_{−m−2}`:
`−⟨U_{−m}, Δφ⟩ⱼ = −(m + 1)⟨U_{−m−2}, φ⟩ⱼ`. -/
theorem neg_radialFinitePartCoord_neg_hessianTrace (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (j : Fin m) :
    -radialFinitePartCoord m j (-(m : ℝ)) (hessianTrace φ) =
      -(((m : ℝ) + 1) * radialFinitePartCoord m j (-(m : ℝ) - 2) φ) := by
  rw [radialFinitePartCoord_hessianTrace hφ hcs j fun l h => by
    have : (2 * l : ℝ) = 1 := by linarith
    have h2 : (2 * l : ℕ) = 1 := by exact_mod_cast this
    omega]
  ring

/-- **[BDS04, §6.3]**, `∂²T_{−m+2} = ∂((−m + 2)U_{−m+1})`: `−⟨T_{2−m}, ∂ⱼφ⟩ = (2 − m)⟨U_{1−m}, φ⟩ⱼ`. -/
theorem neg_radialFinitePart_two_sub_coordDeriv (hφ : ContDiff ℝ ∞ φ) (hcs : HasCompactSupport φ)
    (j : Fin m) :
    -radialFinitePart m (2 - m) (coordDeriv j φ) =
      (2 - m) * radialFinitePartCoord m j (1 - m) φ := by
  rw [neg_radialFinitePart_coordDeriv_of_ne hφ hcs j fun l h => by
      have : (0 : ℝ) ≤ l := by positivity
      linarith,
    show (2 : ℝ) - m - 1 = 1 - m by ring]

/-- **[BDS04, §6.2 (i)]**, `r^m ω Pv ω̄/r^m = 1`: with `Pv ω̄/r^m = −U_{−m}`, the scalar part of the
product, `∑ⱼ ⟨U_{−m}, xⱼ|x|^{m−1}φ⟩ⱼ`, is `∫ φ`, the pairing `⟨U_{−m}, ψ⟩ⱼ =
a_m⟨Fp r₊^{−1}, Σ¹ⱼ[ψ]⟩` taken for `ψ = xⱼ|x|^{m−1}φ`; its bivector part vanishes,
`⟨U_{−m}, xⱼ|x|^{m−1}φ⟩ₖ = ⟨U_{−m}, xₖ|x|^{m−1}φ⟩ⱼ`. -/
theorem sum_radialFinitePartCoord_neg_coord_mul (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) :
    ∑ j, radialFinitePartCoord m j (-(m : ℝ)) (fun x => x j * euclideanNorm x ^ (m - 1) * φ x) =
        ∫ y, φ y ∧
      ∀ j k : Fin m,
        radialFinitePartCoord m k (-(m : ℝ)) (fun x => x j * euclideanNorm x ^ (m - 1) * φ x) =
          radialFinitePartCoord m j (-(m : ℝ)) (fun x => x k * euclideanNorm x ^ (m - 1) * φ x) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hφi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hcs
  have hnc : Continuous (euclideanNorm (n := m)) := by
    unfold euclideanNorm euclideanNormSq; fun_prop
  -- `F_j(y) = (yⱼ/|y|)² φ(y)`
  set F : Fin m → EuclideanPoint m → ℝ := fun j y => (y j / euclideanNorm y) ^ 2 * φ y with hF
  have hFi : ∀ j, Integrable (F j) := fun j => by
    refine hφi.mono ?_ (Eventually.of_forall fun y => ?_)
    · exact (((measurable_pi_apply j).div measurable_euclideanNorm).pow_const 2 |>.mul
        hφ.continuous.measurable).aestronglyMeasurable
    · rw [hF, norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      rw [Real.norm_eq_abs, abs_pow, abs_div]
      have h0 : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
      exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ (by
        rw [abs_of_nonneg h0]; exact abs_apply_le_euclideanNorm y j) (abs_nonneg _))
  -- each coordinate is `∫ F_j`
  have hcoord : ∀ j, radialFinitePartCoord m j (-(m : ℝ))
      (fun x => x j * euclideanNorm x ^ (m - 1) * φ x) = ∫ y, F j y := fun j => by
    have h0 : sphereIntegralRadialCoord m j (fun x => x j * euclideanNorm x ^ (m - 1) * φ x) 0 = 0 := by
      simp [sphereIntegralRadialCoord]
    have hint := integral_comp_euclideanNorm_mul hm (w := fun _ => (1 : ℝ)) (ψ := F j)
      (by simpa using hFi j)
    simp only [one_mul] at hint
    rw [hint, radialFinitePartCoord, show -(m : ℝ) + m - 1 = -((1 : ℕ) : ℝ) by push_cast; ring,
      finitePartIndex_neg_natCast, finitePart]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
    have hr0 : (0 : ℝ) < r := hr
    simp only [taylorAtZero, Finset.range_one, Finset.sum_singleton, iteratedDeriv_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, h0, sub_zero]
    rw [sphereIntegralRadialCoord, sphereIntegralRadial, ← integral_const_mul, ← integral_const_mul]
    congr 1
    funext w
    simp only [hF, euclideanNorm_smul_unitSphere, abs_of_pos hr0, Pi.smul_apply, smul_eq_mul,
      euclideanSpaceEquiv_apply_coord, Real.rpow_neg_one]
    rw [mul_div_cancel_left₀ _ hr0.ne']
    obtain ⟨k, hk⟩ : ∃ k, m - 1 = k := ⟨m - 1, rfl⟩
    rw [hk]
    field_simp
  refine ⟨?_, fun j k => ?_⟩
  · rw [Finset.sum_congr rfl fun j _ => hcoord j, ← integral_finsetSum _ fun j _ => hFi j]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ y : EuclideanPoint m, y ≠ 0 := by
      rw [ae_iff]; simp [measure_singleton]
    filter_upwards [hne] with y hy
    have hpos : 0 < euclideanNorm y := by
      rcases (Real.sqrt_nonneg (euclideanNormSq y)).eq_or_lt with h | h
      · exfalso; apply hy
        funext i
        have := abs_apply_le_euclideanNorm y i
        rw [show euclideanNorm y = 0 from h.symm] at this
        simpa using abs_nonpos_iff.1 this
      · exact h
    have hsq := sq_euclideanNorm y
    rw [euclideanNormSq] at hsq
    simp only [hF, div_pow, ← Finset.sum_mul, ← Finset.sum_div, ← hsq]
    rw [div_self (pow_ne_zero 2 hpos.ne'), one_mul]
  · simp only [radialFinitePartCoord]
    congr 1
    funext r
    simp only [sphereIntegralRadialCoord, Pi.smul_apply, smul_eq_mul, euclideanSpaceEquiv_apply_coord]
    congr 1
    funext w
    ring

/-! ## The printed forms that fail -/

/-- **[BDS04, §4], as printed**: `⟨r^λ, φ⟩ = ∫₀^∞ r^μ Σ⁰[φ] dr = ⟨r₊^μ, Σ⁰[φ]⟩`, `μ = λ + m − 1`,
drops the factor `a_m` that the definition `⟨T_λ, φ⟩ = a_m⟨Fp r₊^μ, Σ⁰[φ]⟩` carries; at `m = 2`,
`λ = 0`, a bump `φ ≥ 0` separates `∫ φ` from `(1/2π)∫ φ`. -/
theorem exists_integral_ne_integral_sphericalMean :
    ∃ φ : EuclideanPoint 2 → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∫ y, euclideanNorm y ^ (0 : ℝ) * φ y ≠
        ∫ r in Ioi 0, r ^ ((0 : ℝ) + 2 - 1) * sphericalMean 2 φ r := by
  let b : ContDiffBump (0 : EuclideanPoint 2) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun h => ?_⟩
  have hT := radialFinitePart_eq_integral (m := 2) (by norm_num) b.contDiff b.hasCompactSupport
    (s := 0) (by norm_num)
  rw [radialFinitePart, finitePartIndex_of_lt (by norm_num), finitePart] at hT
  simp only [taylorAtZero_zero, sub_zero] at hT
  have hR : ∫ r in Ioi 0, r ^ ((0 : ℝ) + 2 - 1) * sphericalMean 2 (⇑b) r =
      ((sphereMeasure 2).real univ)⁻¹ * ∫ r in Ioi 0, r ^ ((0 : ℝ) + 2 - 1) *
        sphereIntegralRadial 2 (⇑b) r := by
    rw [← integral_const_mul]
    congr 1; funext r; simp only [sphericalMean]; ring
  push_cast at hT hR h
  have ha2 : (sphereMeasure 2).real univ = 2 * Real.pi := by
    rw [sphereMeasure_real_univ_eq_two_mul]
    push_cast
    rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.Gamma_one, Real.sq_sqrt Real.pi_pos.le]
    ring
  rw [hR, hT, ha2] at h
  simp only [Real.rpow_zero, one_mul] at h
  have hpos : 0 < ∫ y, b y := b.integral_pos
  have hpi : 1 < 2 * Real.pi := by linarith [Real.two_le_pi]
  have : (∫ y, b y) * (1 - (2 * Real.pi)⁻¹) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · linarith
  · have : (2 * Real.pi)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpi
    linarith

/-- **[BDS04, §6.1], as printed**: `Δω = (m − 1)∂(1/r) = −(m − 1)U₂` fails; the correct form is
`Δω = −(m − 1)U_{−2}` (`radialFinitePartCoord_zero_hessianTrace`). For `m ≥ 3`, a bump `φ ≥ 0`
about `e₀/2` separates `⟨U_{−2}, φ⟩₀ = ∫ (y₀/|y|)|y|^{−2}φ` from `⟨U₂, φ⟩₀ = ∫ (y₀/|y|)|y|²φ`. -/
theorem exists_radialFinitePartCoord_zero_hessianTrace_ne_printed (hm : 3 ≤ m) :
    ∃ (j : Fin m) (φ : EuclideanPoint m → ℝ), ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      radialFinitePartCoord m j 0 (hessianTrace φ) ≠ -(((m : ℝ) - 1) * radialFinitePartCoord m j 2 φ) := by
  have hm0 : 0 < m := by omega
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  set j : Fin m := ⟨0, hm0⟩
  let b : ContDiffBump (Pi.single j 3 : EuclideanPoint m) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨j, b, b.contDiff, b.hasCompactSupport, fun h => ?_⟩
  rw [radialFinitePartCoord_zero_hessianTrace (by omega) b.contDiff b.hasCompactSupport] at h
  have heq : radialFinitePartCoord m j (-2) b = radialFinitePartCoord m j 2 b := by
    have hm1 : (m : ℝ) - 1 ≠ 0 := by linarith
    exact mul_left_cancel₀ hm1 (neg_inj.1 h)
  rw [radialFinitePartCoord_eq_integral hm0 b.contDiff b.hasCompactSupport j (by linarith),
    radialFinitePartCoord_eq_integral hm0 b.contDiff b.hasCompactSupport j (by linarith)] at heq
  have hi1 := integrable_euclideanNorm_rpow_mul hm0 b.contDiff b.hasCompactSupport
    (s := -2) (by linarith)
  have hi2 := integrable_euclideanNorm_rpow_mul hm0 b.contDiff b.hasCompactSupport
    (s := 2) (by linarith)
  have hmeas : AEStronglyMeasurable (fun y : EuclideanPoint m => y j / euclideanNorm y) volume :=
    ((measurable_pi_apply j).div measurable_euclideanNorm).aestronglyMeasurable
  have hbd : ∀ y : EuclideanPoint m, ‖y j / euclideanNorm y‖ ≤ 1 := fun y => by
    have h0 : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg h0]
    exact div_le_one_of_le₀ (abs_apply_le_euclideanNorm y j) h0
  have hj1 : Integrable fun y : EuclideanPoint m => y j / euclideanNorm y *
      (euclideanNorm y ^ (-2 : ℝ) * b y) :=
    hi1.bdd_mul hmeas (Eventually.of_forall hbd)
  have hj2 : Integrable fun y : EuclideanPoint m => y j / euclideanNorm y *
      (euclideanNorm y ^ (2 : ℝ) * b y) :=
    hi2.bdd_mul hmeas (Eventually.of_forall hbd)
  have hball : ∀ y ∈ Metric.ball (Pi.single j 3 : EuclideanPoint m) 2,
      1 < y j ∧ 1 < euclideanNorm y := by
    intro y hy
    have hc := (norm_le_pi_norm (y - Pi.single j 3) j).trans_lt
      (by rw [← dist_eq_norm]; exact Metric.mem_ball.1 hy)
    simp only [Pi.sub_apply, Pi.single_eq_same, Real.norm_eq_abs] at hc
    have hyj := abs_lt.1 hc
    exact ⟨by linarith, lt_of_lt_of_le (by linarith) ((le_abs_self _).trans
      (abs_apply_le_euclideanNorm y j))⟩
  set D : EuclideanPoint m → ℝ := fun y => y j / euclideanNorm y *
    ((euclideanNorm y ^ (2 : ℝ) - euclideanNorm y ^ (-2 : ℝ)) * b y) with hD
  have hDeq : D = fun y => y j / euclideanNorm y * (euclideanNorm y ^ (2 : ℝ) * b y) -
      y j / euclideanNorm y * (euclideanNorm y ^ (-2 : ℝ) * b y) := funext fun y => by
    simp only [hD]; ring
  have hpos : ∀ y ∈ Metric.ball (Pi.single j 3 : EuclideanPoint m) 2, 0 < D y := fun y hy => by
    obtain ⟨h1, h2⟩ := hball y hy
    have hb := b.pos_of_mem_ball hy
    have e1 : 1 < euclideanNorm y ^ (2 : ℝ) := Real.one_lt_rpow h2 (by norm_num)
    have e2 : euclideanNorm y ^ (-2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg h2 (by norm_num)
    have : 0 < y j / euclideanNorm y := div_pos (by linarith) (by linarith)
    simp only [hD]
    have : 0 < euclideanNorm y ^ (2 : ℝ) - euclideanNorm y ^ (-2 : ℝ) := by linarith
    positivity
  have hnn : ∀ y, 0 ≤ D y := fun y => by
    by_cases hy : y ∈ Metric.ball (Pi.single j 3 : EuclideanPoint m) 2
    · exact (hpos y hy).le
    · rw [← b.support_eq] at hy
      simp [hD, Function.notMem_support.1 hy]
  have hDi : Integrable D := by rw [hDeq]; exact hj2.sub hj1
  have hint : 0 < ∫ y, D y := by
    rw [integral_pos_iff_support_of_nonneg hnn hDi]
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume (Pi.single j 3 : EuclideanPoint m) two_pos)
      (measure_mono fun y hy => (hpos y hy).ne')
  rw [hDeq, integral_sub hj2 hj1, ← heq, sub_self] at hint
  exact lt_irrefl _ hint

/-! ## `Fp x₊^μ` in the complex `μ`, for real test functions -/

/-- **[BDS04, §1]: `Fp x₊^μ` in the complex `μ`**, for `φ` real, smooth with compact support:
`⟨x₊^μ, φ⟩ = ∫₀^∞ x^μφ` is holomorphic in `Re μ > −1`; its continuation `finitePartCont` is
holomorphic in `ℂ ∖ {−1, −2, …}`, equals the finite part on the real strips, and has at
`μ = −n − 1` a simple pole with residue `(−1)ⁿ/n! ⟨δ⁽ⁿ⁾, φ⟩`. -/
theorem finitePartCont_ofReal {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
    (∀ μ : ℂ, -1 < μ.re → DifferentiableAt ℂ
        (fun μ : ℂ => ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ μ * (φ t : ℂ)) μ) ∧
      (∀ μ : ℂ, (∀ n : ℕ, μ ≠ -(n : ℂ) - 1) →
        DifferentiableAt ℂ (finitePartCont fun x => (φ x : ℂ)) μ) ∧
      (∀ μ : ℂ, -1 < μ.re → finitePartCont (fun x => (φ x : ℂ)) μ =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ μ * (φ t : ℂ)) ∧
      (∀ (N : ℕ) (μ : ℝ), -(N : ℝ) - 1 < μ → (N = 0 ∨ μ < -(N : ℝ)) →
        finitePartCont (fun x => (φ x : ℂ)) μ = finitePart N μ φ) ∧
      ∀ n : ℕ, Tendsto (fun μ : ℂ => (μ + n + 1) * finitePartCont (fun x => (φ x : ℂ)) μ)
        (𝓝[≠] (-(n : ℂ) - 1))
        (𝓝 ((-1) ^ n / (n.factorial : ℂ) * ((-1) ^ n * ((iteratedDeriv n φ 0 : ℝ) : ℂ)))) := by
  have hφc : ContDiff ℝ ∞ (fun x => (φ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hcc : HasCompactSupport (fun x => (φ x : ℂ)) := hc.comp_left Complex.ofReal_zero
  have hdec := isBigO_rpow_of_hasCompactSupport hcc
  have hint := fun (μ : ℂ) (hμ : -1 < μ.re) => finitePartCont_eq_integral hφc hdec hμ
  refine ⟨fun μ hμ => ?_, fun μ hμ => differentiableAt_finitePartCont hφc hdec hμ, hint,
    fun N μ h1 h2 => ?_, fun n => ?_⟩
  · have hU : IsOpen {μ : ℂ | -1 < μ.re} := isOpen_lt continuous_const Complex.continuous_re
    refine (differentiableAt_finitePartCont hφc hdec fun n h => ?_).congr_of_eventuallyEq ?_
    · have := congrArg Complex.re h
      simp at this
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    · filter_upwards [hU.mem_nhds hμ] with ν hν using (hint ν hν).symm
  · have hpole : ∀ k : ℕ, (μ : ℂ) + 1 ≠ -(k : ℂ) := fun k h => by
      have h' : μ + 1 = -(k : ℝ) := by exact_mod_cast h
      rcases h2 with rfl | h2
      · simp at h1; have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith
      · have hkN : k < N := by exact_mod_cast (by linarith : (k : ℝ) < N)
        have hNk : N < k + 1 := by exact_mod_cast (by linarith : (N : ℝ) < k + 1)
        omega
    rw [finitePartCont_eq_halfLinePowerCont hφc hdec (N := N) (by simpa using h1) hpole,
      ofReal_finitePart_eq_halfLinePowerCont hφ hc h1 h2]
  · have := tendsto_mul_finitePartCont hφc hdec n
    rw [halfLineTaylorCoeff, iteratedDeriv_ofReal_comp hφ] at this
    have hsq : ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
    convert this using 2
    rw [div_mul_eq_mul_div, ← mul_assoc, hsq, one_mul]

/-! ## Section 6.2: the principal value as an improper integral, and the convolution -/

/-- **[BDS04, §6.2]**, `⟨U_{−m}, φ⟩ = ∫_{ℝ^m} (ω/r^m)(φ(x) − φ(0)) dV(x)`, the integral being
improper at infinity, `lim_{R→∞} ∫_{|x|<R}`, in coordinates. -/
theorem tendsto_setIntegral_ball_coord_div_rpow_neg (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (j : Fin m) :
    Tendsto (fun R : ℝ => ∫ y in {y : EuclideanPoint m | euclideanNorm y < R},
        y j / euclideanNorm y * (euclideanNorm y ^ (-(m : ℝ)) * (φ y - φ 0)))
      atTop (𝓝 (radialFinitePartCoord m j (-(m : ℝ)) φ)) := by
  obtain ⟨K, hK⟩ := hφ.lipschitzWith_of_hasCompactSupport hcs (by simp)
  have hlip : ∀ y : EuclideanPoint m, |φ y - φ 0| ≤ K * euclideanNorm y := fun y => by
    have h1 := hK.dist_le_mul y 0
    rw [Real.dist_eq, dist_zero_right] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ K.2)
    exact (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
      rw [Real.norm_eq_abs]; exact abs_apply_le_euclideanNorm y i
  obtain ⟨R₀, hR₀, hR₀z⟩ := exists_eq_zero_of_hasCompactSupport hcs
  rw [radialFinitePartCoord_neg_eq_integral j]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop R₀] with R hR
  set F : EuclideanPoint m → ℝ := fun y =>
    y j / euclideanNorm y * (euclideanNorm y ^ (-(m : ℝ)) * (φ y - φ 0)) with hF
  have hmeas : MeasurableSet {y : EuclideanPoint m | euclideanNorm y < R} :=
    measurableSet_lt measurable_euclideanNorm measurable_const
  -- integrability: `|F| ≤ K |y|^{1−m}` on the ball, under a bump
  let b : ContDiffBump (0 : EuclideanPoint m) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hbint := integrable_euclideanNorm_rpow_mul hm b.contDiff b.hasCompactSupport
    (s := 1 - m) (by linarith)
  have hint : Integrable ({y : EuclideanPoint m | euclideanNorm y < R}.indicator F) := by
    refine (hbint.const_mul K).mono' ?_ (Eventually.of_forall fun y => ?_)
    · refine (Measurable.indicator ?_ hmeas).aestronglyMeasurable
      exact ((measurable_pi_apply j).div measurable_euclideanNorm).mul
        ((measurable_euclideanNorm.pow_const _).mul (hφ.continuous.measurable.sub_const _))
    · by_cases hy : euclideanNorm y < R
      · rw [indicator_of_mem (show y ∈ {y : EuclideanPoint m | euclideanNorm y < R} from hy)]
        have h0 : 0 ≤ euclideanNorm y := Real.sqrt_nonneg _
        have hb1 : b y = 1 := b.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right]
          refine ((pi_norm_le_iff_of_nonneg h0).2 fun i => by
            rw [Real.norm_eq_abs]; exact abs_apply_le_euclideanNorm y i).trans ?_
          show euclideanNorm y ≤ R + 1
          linarith)
        rcases h0.eq_or_lt with h0' | hpos
        · simp only [hF, ← h0', div_zero, zero_mul, norm_zero]
          exact mul_nonneg K.2 (mul_nonneg (Real.rpow_nonneg le_rfl _) b.nonneg)
        rw [hb1, mul_one, Real.norm_eq_abs, hF, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos hpos _)]
        have hq : |y j / euclideanNorm y| ≤ 1 := by
          rw [abs_div, abs_of_pos hpos]; exact div_le_one_of_le₀ (abs_apply_le_euclideanNorm y j) h0
        have hpow : euclideanNorm y ^ (-(m : ℝ)) * euclideanNorm y = euclideanNorm y ^ (1 - (m : ℝ)) := by
          rw [← Real.rpow_add_one hpos.ne']; ring_nf
        calc |y j / euclideanNorm y| * (euclideanNorm y ^ (-(m : ℝ)) * |φ y - φ 0|)
            ≤ 1 * (euclideanNorm y ^ (-(m : ℝ)) * (K * euclideanNorm y)) := by
              gcongr; exact hlip y
          _ = K * euclideanNorm y ^ (1 - (m : ℝ)) := by rw [← hpow]; ring
      · rw [indicator_of_notMem (show y ∉ {y : EuclideanPoint m | euclideanNorm y < R} from hy),
          norm_zero]
        exact mul_nonneg K.2 (mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) b.nonneg)
  rw [← integral_indicator hmeas, integral_eq_integral_Ioi_integral_unitSphere hm hint]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
  have h0 : ∫ w : unitSphere m, (w : EuclideanSpace ℝ (Fin m)) j ∂sphereMeasure m = 0 :=
    integral_sphere_clm_eq_zero (EuclideanSpace.proj j)
  by_cases hrR : r < R
  · have hpt : ∀ w : unitSphere m, {y : EuclideanPoint m | euclideanNorm y < R}.indicator F
        (r • euclideanSpaceEquiv m w) = r ^ (-(m : ℝ)) * ((w : EuclideanSpace ℝ (Fin m)) j *
          φ (r • euclideanSpaceEquiv m w)) - r ^ (-(m : ℝ)) * φ 0 *
            (w : EuclideanSpace ℝ (Fin m)) j := fun w => by
      rw [indicator_of_mem (show r • euclideanSpaceEquiv m w ∈
          {y : EuclideanPoint m | euclideanNorm y < R} by
        simp only [mem_ofPred_eq, euclideanNorm_smul_unitSphere, abs_of_pos hr]; exact hrR), hF]
      simp only [euclideanNorm_smul_unitSphere, abs_of_pos hr, Pi.smul_apply, smul_eq_mul,
        euclideanSpaceEquiv_apply_coord]
      rw [mul_div_cancel_left₀ _ hr.ne']
      ring
    have hc1 : Continuous fun w : unitSphere m => (w : EuclideanSpace ℝ (Fin m)) j *
        φ (r • euclideanSpaceEquiv m w) := by
      have := hφ.continuous; fun_prop
    simp only [hpt]
    rw [integral_sub ((integrable_sphereMeasure_of_continuous hc1).const_mul _)
      ((integrable_sphereMeasure_of_continuous (by fun_prop)).const_mul _), integral_const_mul,
      integral_const_mul, h0, mul_zero, sub_zero, smul_eq_mul, ← mul_assoc,
      pow_sub_one_mul_rpow hr hm, show (-(m : ℝ)) + m - 1 = -1 by ring]
    rfl
  · have hz : sphereIntegralRadialCoord m j φ r = 0 :=
      sphereIntegralRadialCoord_eq_zero_of_le hR₀z j (by
        rw [abs_of_pos hr]; linarith [not_lt.1 hrR])
    have hpt : ∀ w : unitSphere m, {y : EuclideanPoint m | euclideanNorm y < R}.indicator F
        (r • euclideanSpaceEquiv m w) = 0 := fun w =>
      indicator_of_notMem (by
        simp only [mem_ofPred_eq, euclideanNorm_smul_unitSphere, abs_of_pos hr]; exact hrR) _
    simp [hpt, hz]

/-- **A convolution with a principal value kernel**: if
`lim_{ε→0⁺} ∫_{|z|>ε} g(z, φ(y − z)) dz = L`, then `lim_{ε→0⁺} ∫_{|y−x|>ε} g(y − x, φ(x)) dx = L`,
by `z = y − x`. -/
theorem tendsto_setIntegral_convolution_of_tendsto {g : EuclideanPoint m → ℝ → ℝ}
    (y : EuclideanPoint m) {L : ℝ}
    (h : Tendsto (fun ε : ℝ => ∫ z in {z : EuclideanPoint m | ε < euclideanNorm z},
      g z (φ (y - z))) (𝓝[>] 0) (𝓝 L)) :
    Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm (y - x)},
      g (y - x) (φ x)) (𝓝[>] 0) (𝓝 L) := by
  refine h.congr' (Eventually.of_forall fun ε => ?_)
  dsimp only
  set f : EuclideanPoint m → ℝ := {z : EuclideanPoint m | ε < euclideanNorm z}.indicator
    (fun z => g z (φ (y - z))) with hf
  rw [← integral_indicator (measurableSet_lt measurable_const measurable_euclideanNorm :
      MeasurableSet {z : EuclideanPoint m | ε < euclideanNorm z}),
    ← integral_indicator (measurableSet_lt measurable_const
      (measurable_euclideanNorm.comp (measurable_const.sub measurable_id)) :
      MeasurableSet {x : EuclideanPoint m | ε < euclideanNorm (y - x)}),
    ← integral_sub_left_eq_self f volume y]
  congr 1
  funext x
  by_cases hx : ε < euclideanNorm (y - x)
  · rw [indicator_of_mem (show x ∈ {x : EuclideanPoint m | ε < euclideanNorm (y - x)} from hx), hf,
      indicator_of_mem (show y - x ∈ {z : EuclideanPoint m | ε < euclideanNorm z} from hx),
      sub_sub_cancel]
  · rw [indicator_of_notMem (show x ∉ {x : EuclideanPoint m | ε < euclideanNorm (y - x)} from hx),
      hf, indicator_of_notMem (show y - x ∉ {z : EuclideanPoint m | ε < euclideanNorm z} from hx)]

/-- **[BDS04, §6.2], the convolution** `(Pv ω̄/r^m ∗ φ)(y) = ⟨Pv ω̄/r^m, φ(y − ·)⟩ =
lim_{ε→0⁺} ∫_{|y−x|>ε} ((y − x)‾/|y − x|) φ(x)/|y − x|^m dV(x)`, in coordinates, with
`Pv ω̄/r^m = −U_{−m}` and `(y − x)‾ⱼ = −(y − x)ⱼ`. -/
theorem tendsto_setIntegral_convolution (hm : 0 < m) (hφ : ContDiff ℝ ∞ φ)
    (hcs : HasCompactSupport φ) (j : Fin m) (y : EuclideanPoint m) :
    Tendsto (fun ε : ℝ => ∫ x in {x : EuclideanPoint m | ε < euclideanNorm (y - x)},
        -((y - x) j / euclideanNorm (y - x)) * (euclideanNorm (y - x) ^ (-(m : ℝ)) * φ x))
      (𝓝[>] 0) (𝓝 (-radialFinitePartCoord m j (-(m : ℝ)) fun z => φ (y - z))) := by
  have hψ : ContDiff ℝ ∞ (fun z => φ (y - z)) := hφ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport (fun z => φ (y - z)) :=
    hcs.comp_homeomorph (Homeomorph.subLeft y)
  refine tendsto_setIntegral_convolution_of_tendsto
    (g := fun z t => -(z j / euclideanNorm z) * (euclideanNorm z ^ (-(m : ℝ)) * t)) y ?_
  simpa only [neg_mul, integral_neg] using (tendsto_setIntegral_coord_div_rpow_neg hm hψ hψc j).neg

end ClassicalAnalysis
