/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import ClassicalAnalysis.NormalizedRadial.Fourier
public import ClassicalAnalysis.PotentialTheory.SolidHarmonic

/-!
# The normalized distributions `T*_{s,Q} = π^{(s+d)/2+p}/Γ((s+d)/2+p) |x|^s Q` and their spectra

[BDKD06, §§3–4]. On a finite-dimensional real inner product space `V` of dimension `d ≥ 1`, with
mathlib's Fourier transform `𝓕φ(ξ) = ∫ e^{−2πi⟨x, ξ⟩} φ(x) dx`, let `Q` be a solid harmonic of
degree `p`: smooth, `Q(tx) = tᵖQ(x)` for every real `t`, `ΔQ = 0` (`IsSolidHarmonic`). The
normalized distributions

`T*_{s,Q} = π^{(s+d)/2+p}/Γ((s+d)/2+p) |x|^s Q(x)`

are built as tempered distributions for every complex `s`, entire in `s`: for `Re s > −d − p` the
locally integrable functions, for `Re s ≤ −d − p` through the Fourier transform,
`T*_{s,Q} = (−i)ᵖ T*_{−s−d−2p,Q} ∘ 𝓕⁻`, as `tStar` is built (`ClassicalAnalysis/NormalizedRadial/Fourier.lean`,
the case `p = 0`). That the two branches agree on the strip `−d − p < Re s < −p` — the classical
formula of Stein–Weiss [BDKD06, (4.1)] — is proved here without it, by induction on `p` through the
product `Q·T*_s` and Euler's identity `∑ⱼ xⱼ∂ⱼQ = pQ`:

* `IsSolidHarmonic` and its basic lemmas (`ClassicalAnalysis/PotentialTheory/SolidHarmonic.lean`);
* `solidMul` — multiplication of a tempered distribution by `Q`; `lineDerivOp_solidMul` — the Leibniz
  rule;
* `pochC_mul_fourier_solidMul_tStar` — **the Fourier transform of `Q·T*_s`** for every complex `s`:
  `(−s/2 − p)_p F[Q T*_s] = (−i)ᵖ ((s + d)/2)_p Q T*_{−s−d−2p}`, `(z)_p = z(z + 1)⋯(z + p − 1)`;
* `solidHarmonicTStar`, `differentiable_solidHarmonicTStar` — **`s ↦ T*_{s,Q}` is entire**;
  `solidHarmonicTStar_apply_of_lt` — the function for `Re s > −d − p`;
  `pochC_mul_solidHarmonicTStar` — `((s + d)/2)_p T*_{s,Q} = πᵖ Q T*_s` for every `s` [BDKD06, (3.2),
  Remark 2];
* `fourier_solidHarmonicTStar` — **[BDKD06, Theorem 2]**, `F[T*_{s,Q}] = (−i)ᵖ T*_{−s−d−2p,Q}` for
  every complex `s`;
* `solidHarmonicTStar_exceptional` — `T*_{−d−2p−2l,Q} = (−1)ˡ l! π^{d/2−l}/(2^{2p+2l}(p+l)!Γ(d/2+p+l))
  QΔ^{p+l}δ`; `solidMul_iterate_laplacian_delta_eq_zero` — `QΔˡδ = 0` for `l < p` [BDKD06, (3.6)];
* `polyDerivOp` — `Q(∂)` through its symbol, `F[Q(∂)T] = (2πi)ᵖ Q F[T]`, with `polyDerivOp_inner` (it is
  `∂_v` for `Q = ⟨·, v⟩`); `solidMul_negLapPowDelta` — **[BDKD06, (3.6)]**,
  `Q ∂^{2l}δ = 2ᵖ l!/(l − p)! Q(∂)∂^{2(l−p)}δ`; `polyDerivOp_normSqPow` — **[BDKD06, (3.5)]**,
  `Q(∂) r^{2l} = 2ᵖ l!/(l − p)! Q r^{2(l−p)}`, `0` for `l < p`.

See the reference key in `references.md`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter Topology Module
open scoped SchwartzMap FourierTransform InnerProductSpace LineDeriv Laplacian ContDiff

namespace ClassicalAnalysis

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-! ## Multiplication by a solid harmonic and the Leibniz rule -/

section Tempered

variable [MeasurableSpace V] [BorelSpace V]

/-- `Qφ` as a Schwartz function, `Q` real of temperate growth. -/
abbrev schwartzMul (Q : V → ℝ) : 𝓢(V, ℂ) →L[ℂ] 𝓢(V, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : V => ((Q x : ℝ) : ℂ))

variable (V) in
/-- **Multiplication of a tempered distribution by a real function `Q`**, `⟨QT, φ⟩ = ⟨T, Qφ⟩`. -/
abbrev solidMul (Q : V → ℝ) : 𝓢'(V, ℂ) →L[ℂ] 𝓢'(V, ℂ) :=
  TemperedDistribution.smulLeftCLM ℂ (fun x : V => ((Q x : ℝ) : ℂ))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem schwartzMul_apply {Q : V → ℝ} (hQ : (fun x : V => (Q x : ℂ)).HasTemperateGrowth)
    (φ : 𝓢(V, ℂ)) (x : V) : schwartzMul Q φ x = Q x * φ x := by
  rw [SchwartzMap.smulLeftCLM_apply_apply hQ, smul_eq_mul]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem solidMul_apply (Q : V → ℝ) (T : 𝓢'(V, ℂ)) (φ : 𝓢(V, ℂ)) :
    solidMul V Q T φ = T (schwartzMul Q φ) := rfl

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- The Leibniz rule `∂_v(Qφ) = (∂_vQ)φ + Q∂_vφ` on Schwartz functions. -/
theorem lineDerivOp_schwartzMul {Q : V → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (hT : (fun x : V => (Q x : ℂ)).HasTemperateGrowth) (v : V)
    (hT' : (fun x : V => (dirDeriv v Q x : ℂ)).HasTemperateGrowth) (φ : 𝓢(V, ℂ)) :
    ∂_{v} (schwartzMul Q φ) = schwartzMul (dirDeriv v Q) φ + schwartzMul Q (∂_{v} φ) := by
  ext x
  have hfun : ⇑(schwartzMul Q φ) = fun x => (Q x : ℂ) * φ x := funext (schwartzMul_apply hT φ)
  have hg : HasFDerivAt (fun x => (Q x : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ Q x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x ((hQ.differentiable (by simp)) x).hasFDerivAt
  have hd : HasFDerivAt (fun y => (Q y : ℂ) * φ y) _ x := hg.mul φ.differentiableAt.hasFDerivAt
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfun, hd.fderiv]
  show _ = schwartzMul (dirDeriv v Q) φ x + schwartzMul Q (∂_{v} φ) x
  rw [schwartzMul_apply hT', schwartzMul_apply hT, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  simp [dirDeriv]
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- **The Leibniz rule on tempered distributions**: `∂_v(QT) = (∂_vQ)T + Q∂_vT`. -/
theorem lineDerivOp_solidMul {Q : V → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (hT : (fun x : V => (Q x : ℂ)).HasTemperateGrowth) (v : V)
    (hT' : (fun x : V => (dirDeriv v Q x : ℂ)).HasTemperateGrowth) (T : 𝓢'(V, ℂ)) :
    ∂_{v} (solidMul V Q T) = solidMul V (dirDeriv v Q) T + solidMul V Q (∂_{v} T) := by
  ext φ
  rw [TemperedDistribution.lineDerivOp_apply_apply, add_apply, solidMul_apply, solidMul_apply,
    solidMul_apply, TemperedDistribution.lineDerivOp_apply_apply,
    lineDerivOp_schwartzMul hQ hT v hT']
  simp only [map_add, map_neg]
  ring

namespace IsSolidHarmonic

variable {p : ℕ} {Q : V → ℝ} (hQ : IsSolidHarmonic p Q)
include hQ

omit [MeasurableSpace V] [BorelSpace V] in
theorem hasTemperateGrowth_dirDeriv (v : V) :
    (fun x : V => (dirDeriv v Q x : ℂ)).HasTemperateGrowth :=
  (hQ.dirDeriv_solid v).hasTemperateGrowth_ofReal

omit [MeasurableSpace V] [BorelSpace V] in
/-- `∑ᵢ (∂_{bᵢ}∂_{bᵢ}Q)φ = 0`. -/
theorem sum_schwartzMul_dirDeriv_dirDeriv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (φ : 𝓢(V, ℂ)) : ∑ i, schwartzMul (dirDeriv (b i) (dirDeriv (b i) Q)) φ = 0 := by
  ext x
  rw [sum_apply]
  simp_rw [schwartzMul_apply ((hQ.dirDeriv_solid (b _)).hasTemperateGrowth_dirDeriv (b _))]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, hQ.sum_dirDeriv_dirDeriv b x]
  simp

omit [MeasurableSpace V] [BorelSpace V] in
/-- Euler's identity on Schwartz functions: `∑ᵢ ⟨x, bᵢ⟩(∂_{bᵢ}Q)φ = pQφ`. -/
theorem sum_inner_schwartzMul_dirDeriv {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (φ : 𝓢(V, ℂ)) : ∑ i, SchwartzMap.smulLeftCLM ℂ (fun x : V => ((⟪x, b i⟫_ℝ : ℝ) : ℂ))
      (schwartzMul (dirDeriv (b i) Q) φ) = (p : ℂ) • schwartzMul Q φ := by
  ext x
  rw [sum_apply, smul_apply, schwartzMul_apply hQ.hasTemperateGrowth_ofReal]
  simp_rw [smulLeftCLM_inner_apply, schwartzMul_apply (hQ.hasTemperateGrowth_dirDeriv _)]
  have h := congrArg (fun r : ℝ => (r : ℂ) * φ x) (hQ.sum_inner_mul_dirDeriv b x)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul] at h
  rw [smul_eq_mul, ← mul_assoc]
  push_cast at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

omit [MeasurableSpace V] [BorelSpace V] in
/-- The same with the factors in the other order. -/
theorem sum_schwartzMul_dirDeriv_inner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (φ : 𝓢(V, ℂ)) : ∑ i, schwartzMul (dirDeriv (b i) Q)
      (SchwartzMap.smulLeftCLM ℂ (fun x : V => ((⟪x, b i⟫_ℝ : ℝ) : ℂ)) φ) =
        (p : ℂ) • schwartzMul Q φ := by
  rw [← hQ.sum_inner_schwartzMul_dirDeriv b φ]
  refine Finset.sum_congr rfl fun i _ => ?_
  ext x
  rw [schwartzMul_apply (hQ.hasTemperateGrowth_dirDeriv _), smulLeftCLM_inner_apply,
    smulLeftCLM_inner_apply, schwartzMul_apply (hQ.hasTemperateGrowth_dirDeriv _)]
  ring

end IsSolidHarmonic

/-! ## Pochhammer symbols -/

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- `((s + d)/2)_p N(s + 2p) = πᵖ N(s)`, `N` the normalizer of `T*`. -/
theorem pochC_mul_radialNormalizer (s : ℂ) (p : ℕ) :
    pochC ((s + finrank ℝ V) / 2) p * radialNormalizer V (s + 2 * p) =
      π ^ p * radialNormalizer V s := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  rw [radialNormalizer, radialNormalizer,
    show (s + 2 * p + finrank ℝ V) / 2 = (s + finrank ℝ V) / 2 + p by ring,
    Complex.cpow_add _ _ hπ, Complex.cpow_natCast]
  have := pochC_mul_inv_Gamma ((s + finrank ℝ V) / 2) p
  linear_combination (↑π ^ ((s + ↑(finrank ℝ V)) / 2) * ↑π ^ p) * this

/-! ## The Fourier transform of `Q·T*_s` -/

variable [Nontrivial V]

/-- **The recursion behind the spectra**: for `Q` a solid harmonic of degree `p` and an orthonormal
basis `b`, `((s + d)/2) ∑ᵢ ∂_{bᵢ}((∂_{bᵢ}Q) T*_{s+2}) = π(s + 2)p Q T*_s`, applied to `χ`; from
`∂T*_{s+2} = (s + 2)U*_{s+1}`, `((s + d)/2)U*_{s+1} = πxT*_s`, `ΔQ = 0` and Euler's identity. -/
theorem IsSolidHarmonic.sum_lineDerivOp_solidMul_tStar {p : ℕ} {Q : V → ℝ}
    (hQ : IsSolidHarmonic p Q) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (s : ℂ)
    (χ : 𝓢(V, ℂ)) :
    (s + finrank ℝ V) / 2 * ∑ i, ∂_{b i} (solidMul V (dirDeriv (b i) Q) (tStar V (s + 2))) χ =
      π * (s + 2) * p * tStar V s (schwartzMul Q χ) := by
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hL : ∀ i, ∂_{b i} (solidMul V (dirDeriv (b i) Q) (tStar V (s + 2))) χ =
      tStar V (s + 2) (schwartzMul (dirDeriv (b i) (dirDeriv (b i) Q)) χ) +
        (s + 2) * uStar V (b i) (s + 1) (schwartzMul (dirDeriv (b i) Q) χ) := fun i => by
    rw [lineDerivOp_solidMul (hQ.contDiff_dirDeriv (b i)) (hQ.hasTemperateGrowth_dirDeriv (b i))
      (b i) ((hQ.dirDeriv_solid (b i)).hasTemperateGrowth_dirDeriv (b i)), add_apply,
      solidMul_apply, solidMul_apply, lineDerivOp_tStar, show s + 2 - 1 = s + 1 by ring,
      smul_apply, smul_eq_mul]
  have hU : ∀ i, (s + finrank ℝ V) / 2 * uStar V (b i) (s + 1) (schwartzMul (dirDeriv (b i) Q) χ) =
      π * tStar V s (SchwartzMap.smulLeftCLM ℂ (fun x : V => ((⟪x, b i⟫_ℝ : ℝ) : ℂ))
        (schwartzMul (dirDeriv (b i) Q) χ)) := fun i => by
    have h := congrArg (fun T : 𝓢'(V, ℂ) => T (schwartzMul (dirDeriv (b i) Q) χ))
      (innerCoordMul_tStar (b i) s)
    simp only [innerCoordMul_apply, smul_apply, smul_eq_mul] at h
    rw [h]
    field_simp
  simp_rw [hL, Finset.sum_add_distrib, ← map_sum, hQ.sum_schwartzMul_dirDeriv_dirDeriv b, map_zero,
    zero_add, Finset.mul_sum]
  have : ∀ i, (s + finrank ℝ V) / 2 * ((s + 2) * uStar V (b i) (s + 1)
      (schwartzMul (dirDeriv (b i) Q) χ)) = (s + 2) * (π * tStar V s
        (SchwartzMap.smulLeftCLM ℂ (fun x : V => ((⟪x, b i⟫_ℝ : ℝ) : ℂ))
          (schwartzMul (dirDeriv (b i) Q) χ))) := fun i => by
    rw [← hU i]; ring
  simp_rw [this, ← Finset.mul_sum, ← map_sum, hQ.sum_inner_schwartzMul_dirDeriv b, map_smul,
    smul_eq_mul]
  ring

/-- **The Fourier transform of `Q·T*_s`** for every complex `s`, `Q` a solid harmonic of degree `p`:
`(−s/2 − p)_p F[Q T*_s] = (−i)ᵖ ((s + d)/2)_p Q T*_{−s−d−2p}`, by induction on `p` through
`sum_lineDerivOp_solidMul_tStar`, `F[∂_vT] = 2πi⟨y, v⟩F[T]` and Euler's identity; `p = 0` is
`F[T*_s] = T*_{−s−d}`. Off the zeros of the Pochhammer symbols this is the Stein–Weiss formula
[BDKD06, (4.1)] continued to every `s`. -/
theorem pochC_mul_fourier_solidMul_tStar : ∀ (p : ℕ) {Q : V → ℝ}, IsSolidHarmonic p Q →
    ∀ (s : ℂ) (φ : 𝓢(V, ℂ)),
    pochC (-s / 2 - p) p * 𝓕 (solidMul V Q (tStar V s)) φ =
      (-Complex.I) ^ p * pochC ((s + finrank ℝ V) / 2) p *
        solidMul V Q (tStar V (-s - finrank ℝ V - 2 * p)) φ
  | 0, Q, hQ, s, φ => by
    set c := Q 0
    have hc : Q = fun _ => c := funext (eq_const_of_homogeneous_zero hQ.homogeneous_smul)
    have hS : ∀ ψ : 𝓢(V, ℂ), schwartzMul Q ψ = (c : ℂ) • ψ := fun ψ => by
      rw [hc]
      ext x
      rw [schwartzMul_apply (Function.HasTemperateGrowth.const _), smul_apply, smul_eq_mul]
    rw [TemperedDistribution.fourier_apply, solidMul_apply, solidMul_apply, hS, hS, map_smul,
      map_smul, ← TemperedDistribution.fourier_apply, fourier_tStar]
    simp
  | p + 1, Q, hQ, s, φ => by
    have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
    set b := stdOrthonormalBasis ℝ V
    have hQi : ∀ i, IsSolidHarmonic p (dirDeriv (b i) Q) := fun i => by
      simpa using hQ.dirDeriv_solid (b i)
    set σ : ℂ := -s - finrank ℝ V - 2 * (p + 1 : ℕ) with hσ
    set ψ : _ → 𝓢(V, ℂ) := fun i => SchwartzMap.smulLeftCLM ℂ
      (fun x : V => ((⟪x, b i⟫_ℝ : ℝ) : ℂ)) φ with hψ
    -- the recursion at `𝓕φ`
    have hR := hQ.sum_lineDerivOp_solidMul_tStar b s (𝓕 φ)
    -- `⟨∂ᵢBᵢ, 𝓕φ⟩ = 2πi ⟨𝓕Bᵢ, xᵢφ⟩`
    have hF : ∀ i, ∂_{b i} (solidMul V (dirDeriv (b i) Q) (tStar V (s + 2))) (𝓕 φ) =
        2 * π * Complex.I * 𝓕 (solidMul V (dirDeriv (b i) Q) (tStar V (s + 2))) (ψ i) := fun i => by
      rw [← TemperedDistribution.fourier_apply, fourier_lineDerivOp_eq_innerCoordMul, smul_apply,
        smul_eq_mul, innerCoordMul_apply]
    -- the induction hypothesis at `s + 2`
    have hI : ∀ i, pochC (-(s + 2) / 2 - p) p *
        𝓕 (solidMul V (dirDeriv (b i) Q) (tStar V (s + 2))) (ψ i) =
          (-Complex.I) ^ p * pochC ((s + 2 + finrank ℝ V) / 2) p *
            tStar V σ (schwartzMul (dirDeriv (b i) Q) (ψ i)) := fun i => by
      rw [pochC_mul_fourier_solidMul_tStar p (hQi i) (s + 2) (ψ i), solidMul_apply,
        show -(s + 2) - (finrank ℝ V : ℂ) - 2 * p = σ by rw [hσ]; push_cast; ring]
    have hE : ∑ i, tStar V σ (schwartzMul (dirDeriv (b i) Q) (ψ i)) =
        ((p + 1 : ℕ) : ℂ) * tStar V σ (schwartzMul Q φ) := by
      rw [← map_sum, hQ.sum_schwartzMul_dirDeriv_inner b φ, map_smul, smul_eq_mul]
    simp_rw [hF] at hR
    rw [TemperedDistribution.fourier_apply, solidMul_apply, solidMul_apply]
    rw [show -(s + 2) / 2 - (p : ℂ) = -s / 2 - ((p + 1 : ℕ) : ℂ) by push_cast; ring] at hI
    rw [show (s + 2 + finrank ℝ V) / 2 = (s + finrank ℝ V) / 2 + 1 by ring] at hI
    have hp1 : pochC (-s / 2 - ((p + 1 : ℕ) : ℂ)) (p + 1) =
        pochC (-s / 2 - ((p + 1 : ℕ) : ℂ)) p * (-s / 2 - 1) := by
      rw [pochC_succ]; push_cast; ring
    have hp2 : pochC ((s + finrank ℝ V) / 2) (p + 1) =
        (s + finrank ℝ V) / 2 * pochC ((s + finrank ℝ V) / 2 + 1) p := pochC_succ' _ _
    rw [hp1, hp2]
    set A := tStar V s (schwartzMul Q (𝓕 φ))
    set Z := tStar V σ (schwartzMul Q φ)
    set c0 := pochC (-s / 2 - ((p + 1 : ℕ) : ℂ)) p
    set c1 := pochC ((s + finrank ℝ V) / 2 + 1) p
    set X := fun i => 𝓕 (solidMul V (dirDeriv (b i) Q) (tStar V (s + 2))) (ψ i)
    set Y := fun i => tStar V σ (schwartzMul (dirDeriv (b i) Q) (ψ i))
    have hsum : c0 * ∑ i, X i = (-Complex.I) ^ p * c1 * ∑ i, Y i := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hI i
    have hR' : (s + finrank ℝ V) / 2 * (2 * π * Complex.I) * ∑ i, X i =
        π * (s + 2) * ((p + 1 : ℕ) : ℂ) * A := by
      rw [← hR, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hE] at hsum
    have hkey : (-2 * π * ((p + 1 : ℕ) : ℂ)) * (c0 * (-s / 2 - 1) * A) =
        (-2 * π * ((p + 1 : ℕ) : ℂ)) * ((-Complex.I) ^ (p + 1) *
          ((s + finrank ℝ V) / 2 * c1) * Z) := by
      linear_combination (-c0) * hR' + ((s + finrank ℝ V) / 2 * (2 * π * Complex.I)) * hsum +
        (0 : ℂ) * Complex.I_sq
    have hne : (-2 * π * ((p + 1 : ℕ) : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) hπ) ?_
      exact_mod_cast Nat.succ_ne_zero p
    exact mul_left_cancel₀ hne hkey

/-! ## The weight `|x|^s Q(x)` -/

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [Nontrivial V] in
theorem norm_cpow_mul_le_of_bound {p : ℕ} {Q : V → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x, |Q x| ≤ C * ‖x‖ ^ p) (s : ℂ) (x : V) :
    ‖(‖x‖ : ℂ) ^ s * (Q x : ℂ)‖ ≤ C * ‖x‖ ^ (s.re + p) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc ‖(‖x‖ : ℂ) ^ s‖ * |Q x| ≤ ‖x‖ ^ s.re * (C * ‖x‖ ^ p) :=
        mul_le_mul (norm_ofReal_cpow_le (norm_nonneg x) s) (hC x) (abs_nonneg _) (by positivity)
    _ = C * (‖x‖ ^ s.re * ‖x‖ ^ p) := by ring
    _ ≤ C * ‖x‖ ^ (s.re + p) := mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_natCast] using Real.le_rpow_add (norm_nonneg x) _ (p : ℝ)) hC0

omit [Nontrivial V] in
theorem aestronglyMeasurable_cpow_norm_mul {Q : V → ℝ} (hQ : Continuous Q) (s : ℂ) :
    AEStronglyMeasurable (fun x : V => (‖x‖ : ℂ) ^ s * (Q x : ℂ)) :=
  (aestronglyMeasurable_cpow_norm s).mul (Complex.continuous_ofReal.comp hQ).aestronglyMeasurable

open Classical in
/-- `φ ↦ ∫ |x|^s Q(x) φ(x) dx`, a tempered functional for `Re s + p > −d` when `Q` is continuous
with `|Q(x)| ≤ C|x|ᵖ` (and `0` otherwise). -/
def solidWeightFunctional (Q : V → ℝ) (p : ℕ) (s : ℂ) : 𝓢(V, ℂ) →L[ℂ] ℂ :=
  if h : -(finrank ℝ V : ℝ) < s.re + p ∧ Continuous Q ∧ ∃ C, 0 ≤ C ∧ ∀ x, |Q x| ≤ C * ‖x‖ ^ p then
    weightCLM (aestronglyMeasurable_cpow_norm_mul h.2.1 s) h.1
      (norm_cpow_mul_le_of_bound h.2.2.choose_spec.1 h.2.2.choose_spec.2 s)
  else 0

omit [Nontrivial V] in
/-- `∫ |x|^s Q φ`, for `Q` continuous with `|Q(x)| ≤ C|x|ᵖ` and `Re s + p > −d`. -/
theorem solidWeightFunctional_apply_of_bound {Q : V → ℝ} {p : ℕ} (hc : Continuous Q) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x, |Q x| ≤ C * ‖x‖ ^ p) {s : ℂ}
    (h : -(finrank ℝ V : ℝ) < s.re + p) (φ : 𝓢(V, ℂ)) :
    solidWeightFunctional Q p s φ = ∫ x, (‖x‖ : ℂ) ^ s * (Q x : ℂ) * φ x := by
  rw [solidWeightFunctional, dite_eq_left ⟨h, hc, C, hC0, hC⟩, weightCLM_apply]

omit [Nontrivial V] in
/-- `|x|^s Q φ` is integrable, for `Q` continuous with `|Q(x)| ≤ C|x|ᵖ` and `Re s + p > −d`. -/
theorem integrable_cpow_norm_mul_of_bound {Q : V → ℝ} {p : ℕ} (hc : Continuous Q) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ x, |Q x| ≤ C * ‖x‖ ^ p) {s : ℂ}
    (h : -(finrank ℝ V : ℝ) < s.re + p) (φ : 𝓢(V, ℂ)) :
    Integrable (fun x => (‖x‖ : ℂ) ^ s * (Q x : ℂ) * φ x) :=
  integrable_weight_mul_schwartz (aestronglyMeasurable_cpow_norm_mul hc s) h
    (norm_cpow_mul_le_of_bound hC0 hC s) φ

/-- `s ↦ ∫ |x|^s Q φ` is holomorphic on `Re s > −d − p`, for `Q` continuous with
`|Q(x)| ≤ C|x|ᵖ`. -/
theorem differentiableOn_solidWeightFunctional_of_bound {Q : V → ℝ} {p : ℕ}
    (hc : Continuous Q) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ x, |Q x| ≤ C * ‖x‖ ^ p) (φ : 𝓢(V, ℂ)) :
    DifferentiableOn ℂ (fun s => solidWeightFunctional Q p s φ)
      {s | -(finrank ℝ V : ℝ) - p < s.re} := by
  have hgm : AEStronglyMeasurable (fun x : V => (Q x : ℂ) * φ x) :=
    (Complex.continuous_ofReal.comp hc).aestronglyMeasurable.mul
      φ.continuous.aestronglyMeasurable
  refine (differentiableOn_integral_cpow_mul Module.finrank_pos hgm
    (a := -(finrank ℝ V : ℝ) - p) fun σ hσ => ?_).congr fun s hs => ?_
  · refine ((integrable_norm_rpow_mul_schwartz φ (σ := σ + p) (by linarith)).const_mul C).mono'
      (((measurable_norm.pow_const σ).aestronglyMeasurable).mul hgm.norm)
      (Eventually.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
      norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖x‖ ^ σ * (|Q x| * ‖φ x‖) ≤ ‖x‖ ^ σ * ((C * ‖x‖ ^ p) * ‖φ x‖) := by
          gcongr; exact hC x
      _ = C * ((‖x‖ ^ σ * ‖x‖ ^ p) * ‖φ x‖) := by ring
      _ ≤ C * (‖x‖ ^ (σ + p) * ‖φ x‖) := by
          gcongr
          simpa only [Real.rpow_natCast] using Real.le_rpow_add (norm_nonneg x) _ (p : ℝ)
  · have hs : -(finrank ℝ V : ℝ) < s.re + p := by simp only [mem_ofPred_eq] at hs; linarith
    rw [solidWeightFunctional_apply_of_bound hc hC0 hC hs]
    simp only [mul_assoc]

omit [Nontrivial V] in
theorem IsSolidHarmonic.solidWeightFunctional_apply {p : ℕ} {Q : V → ℝ}
    (hQ : IsSolidHarmonic p Q) {s : ℂ} (h : -(finrank ℝ V : ℝ) < s.re + p) (φ : 𝓢(V, ℂ)) :
    solidWeightFunctional Q p s φ = ∫ x, (‖x‖ : ℂ) ^ s * (Q x : ℂ) * φ x := by
  obtain ⟨C, hC0, hC⟩ := hQ.exists_abs_le
  exact solidWeightFunctional_apply_of_bound hQ.contDiff.continuous hC0 hC h φ

/-- `s ↦ ∫ |x|^s Q φ` is holomorphic on `Re s > −d − p`. -/
theorem IsSolidHarmonic.differentiableOn_solidWeightFunctional {p : ℕ} {Q : V → ℝ}
    (hQ : IsSolidHarmonic p Q) (φ : 𝓢(V, ℂ)) :
    DifferentiableOn ℂ (fun s => solidWeightFunctional Q p s φ)
      {s | -(finrank ℝ V : ℝ) - p < s.re} := by
  obtain ⟨C, hC0, hC⟩ := hQ.exists_abs_le
  exact differentiableOn_solidWeightFunctional_of_bound hQ.contDiff.continuous hC0 hC φ

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem IsSolidHarmonic.neg {p : ℕ} {Q : V → ℝ} (hQ : IsSolidHarmonic p Q) (x : V) :
    Q (-x) = (-1) ^ p * Q x := by
  have := hQ.homogeneous (-1) x
  rwa [neg_one_smul] at this

omit [Nontrivial V] in
/-- `∫ |x|^s Q 𝓕⁻φ = (−1)ᵖ ∫ |x|^s Q 𝓕φ`: the weight has the parity of `p`. -/
theorem IsSolidHarmonic.solidWeightFunctional_fourierInv {p : ℕ} {Q : V → ℝ}
    (hQ : IsSolidHarmonic p Q) {s : ℂ} (h : -(finrank ℝ V : ℝ) < s.re + p) (φ : 𝓢(V, ℂ)) :
    solidWeightFunctional Q p s (𝓕⁻ φ) = (-1) ^ p * solidWeightFunctional Q p s (𝓕 φ) := by
  rw [hQ.solidWeightFunctional_apply h, hQ.solidWeightFunctional_apply h]
  have hinv : ∀ x, (𝓕⁻ φ : 𝓢(V, ℂ)) x = (𝓕 φ : 𝓢(V, ℂ)) (-x) := fun x => by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, SchwartzMap.fourier_coe]
  simp_rw [hinv]
  have := integral_neg_eq_self (fun x : V => (‖x‖ : ℂ) ^ s * (Q x : ℂ) * (𝓕 φ : 𝓢(V, ℂ)) x) volume
  rw [← this, ← integral_const_mul]
  congr 1; funext x
  simp only [norm_neg, hQ.neg]
  push_cast
  have h2 : ((-1 : ℂ) ^ p) * (-1) ^ p = 1 := by rw [← mul_pow]; norm_num
  linear_combination (-(‖x‖ : ℂ) ^ s * (Q x : ℂ) * (𝓕 φ : 𝓢(V, ℂ)) (-x)) * h2

/-! ## The normalized distributions `T*_{s,Q}` -/

variable (V) in
open Classical in
/-- **`T*_{s,Q}`** [BDKD06, §3.3] as a continuous functional on `𝓢(V, ℂ)`: for `Re s > −d − p` the
function `π^{(s+d)/2+p}/Γ((s+d)/2+p) |x|^s Q(x)`, and otherwise `(−i)ᵖ T*_{−s−d−2p,Q} ∘ 𝓕⁻`, the
second branch being the first through the Fourier transform. -/
def solidHarmonicTStarCLM (Q : V → ℝ) (p : ℕ) (s : ℂ) : 𝓢(V, ℂ) →L[ℂ] ℂ :=
  if -(finrank ℝ V : ℝ) - p < s.re then
    radialNormalizer V (s + 2 * p) • solidWeightFunctional Q p s
  else ((-Complex.I) ^ p * radialNormalizer V (-s - finrank ℝ V)) •
    (solidWeightFunctional Q p (-s - finrank ℝ V - 2 * p)).comp
      (FourierTransform.fourierInvCLM ℂ 𝓢(V, ℂ))

variable (V) in
/-- **`T*_{s,Q}` as a tempered distribution** [BDKD06, §3.3]: for a vector-valued `P_p = ∑ Pₖeₖ`
the coordinates of the source's `T*_{λ,p}` are `T*_{λ,Pₖ}`. -/
def solidHarmonicTStar (Q : V → ℝ) (p : ℕ) (s : ℂ) : 𝓢'(V, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(V, ℂ) ℂ
    (solidHarmonicTStarCLM V Q p s)

omit [Nontrivial V] in
theorem solidHarmonicTStar_apply_of_lt' {Q : V → ℝ} {p : ℕ} {s : ℂ}
    (h : -(finrank ℝ V : ℝ) - p < s.re) (φ : 𝓢(V, ℂ)) :
    solidHarmonicTStar V Q p s φ =
      radialNormalizer V (s + 2 * p) * solidWeightFunctional Q p s φ := by
  change solidHarmonicTStarCLM V Q p s φ = _
  simp only [solidHarmonicTStarCLM, h, ↓reduceIte]; rfl

omit [Nontrivial V] in
theorem solidHarmonicTStar_apply_of_le {Q : V → ℝ} {p : ℕ} {s : ℂ}
    (h : s.re ≤ -(finrank ℝ V : ℝ) - p) (φ : 𝓢(V, ℂ)) :
    solidHarmonicTStar V Q p s φ = (-Complex.I) ^ p * radialNormalizer V (-s - finrank ℝ V) *
      solidWeightFunctional Q p (-s - finrank ℝ V - 2 * p) (𝓕⁻ φ) := by
  change solidHarmonicTStarCLM V Q p s φ = _
  simp only [solidHarmonicTStarCLM, not_lt.2 h, ↓reduceIte]; rfl

variable {p : ℕ} {Q : V → ℝ}

/-- **[BDKD06, (3.2)] on the half-plane of the function**: `((s + d)/2)_p T*_{s,Q} = πᵖ Q T*_s` for
`Re s > −d − p`, from `Re s > 0` by the identity theorem. -/
theorem IsSolidHarmonic.pochC_mul_solidWeightFunctional (hQ : IsSolidHarmonic p Q) {s : ℂ}
    (hs : -(finrank ℝ V : ℝ) - p < s.re) (φ : 𝓢(V, ℂ)) :
    pochC ((s + finrank ℝ V) / 2) p *
        (radialNormalizer V (s + 2 * p) * solidWeightFunctional Q p s φ) =
      π ^ p * tStar V s (schwartzMul Q φ) := by
  have hd := finrank_pos_real (V := V)
  have hp : (0 : ℝ) ≤ p := p.cast_nonneg
  set U : Set ℂ := {s | -(finrank ℝ V : ℝ) - p < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUc : IsPreconnected U := (convex_halfSpace_re_gt _).isPreconnected
  refine eqOn_of_eqOn_real_Ioo hU hUc
    (f := fun s => pochC ((s + finrank ℝ V) / 2) p *
      (radialNormalizer V (s + 2 * p) * solidWeightFunctional Q p s φ))
    (g := fun s => π ^ p * tStar V s (schwartzMul Q φ))
    ((differentiable_pochC_comp (by fun_prop) p).differentiableOn.mul
      (((differentiable_radialNormalizer (V := V)).comp (by fun_prop)).differentiableOn.mul
        (hQ.differentiableOn_solidWeightFunctional φ)))
    ((differentiable_tStar _).const_mul _).differentiableOn
    (a := 0) (b := 1) one_pos (fun x hx _ => by
      show -(finrank ℝ V : ℝ) - p < (x : ℂ).re
      simp only [Complex.ofReal_re]; linarith) (fun x hx _ => ?_) hs
  rw [hQ.solidWeightFunctional_apply (by simp only [Complex.ofReal_re]; linarith),
    tStar_apply_of_lt (by simp only [Complex.ofReal_re]; linarith),
    radialPowerFunctional_apply (by simp only [Complex.ofReal_re]; linarith)]
  simp_rw [schwartzMul_apply hQ.hasTemperateGrowth_ofReal, ← mul_assoc]
  rw [pochC_mul_radialNormalizer]

/-- **The two branches of `T*_{s,Q}` agree on the strip** `−d − p < Re s < −p` [BDKD06, (4.1)]:
`N(s + 2p) ∫ |x|^s Q φ = (−i)ᵖ N(−s − d) ∫ |ξ|^{−s−d−2p} Q 𝓕⁻φ`, from
`pochC_mul_fourier_solidMul_tStar` off the zeros of the Pochhammer symbols, and by continuity. -/
theorem IsSolidHarmonic.solidWeightFunctional_strip (hQ : IsSolidHarmonic p Q) {s₀ : ℂ}
    (h1 : -(finrank ℝ V : ℝ) - p < s₀.re) (h2 : s₀.re < -(p : ℝ)) (φ : 𝓢(V, ℂ)) :
    radialNormalizer V (s₀ + 2 * p) * solidWeightFunctional Q p s₀ φ =
      (-Complex.I) ^ p * radialNormalizer V (-s₀ - finrank ℝ V) *
        solidWeightFunctional Q p (-s₀ - finrank ℝ V - 2 * p) (𝓕⁻ φ) := by
  set U : Set ℂ := {s | -(finrank ℝ V : ℝ) - p < s.re ∧ s.re < -(p : ℝ)}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_re continuous_const)
  have hmaps : MapsTo (fun s : ℂ => -s - finrank ℝ V - 2 * p) U
      {s | -(finrank ℝ V : ℝ) - p < s.re} := fun s hs => by
    have : (-s - (finrank ℝ V : ℂ) - 2 * p).re = -s.re - finrank ℝ V - 2 * p := by simp
    simp only [mem_ofPred_eq, this]
    linarith [hs.2]
  set D : ℂ → ℂ := fun s => radialNormalizer V (s + 2 * p) * solidWeightFunctional Q p s φ -
    (-Complex.I) ^ p * radialNormalizer V (-s - finrank ℝ V) *
      solidWeightFunctional Q p (-s - finrank ℝ V - 2 * p) (𝓕⁻ φ) with hD
  have hDd : DifferentiableOn ℂ D U :=
    ((((differentiable_radialNormalizer (V := V)).comp (by fun_prop)).differentiableOn).mul
      ((hQ.differentiableOn_solidWeightFunctional φ).mono fun s (hs : s ∈ U) => hs.1)).sub
      ((((differentiable_radialNormalizer (V := V)).comp (by fun_prop)).differentiableOn.const_mul
        _).mul ((hQ.differentiableOn_solidWeightFunctional (𝓕⁻ φ)).comp (by fun_prop) hmaps))
  -- `((s + d)/2)_p ((σ + d)/2)_p D(s) = 0` on the strip
  have hzero : ∀ s ∈ U, pochC ((s + finrank ℝ V) / 2) p * pochC (-s / 2 - p) p * D s = 0 := by
    intro s hs
    have e1 := hQ.pochC_mul_solidWeightFunctional hs.1 φ
    have hσ := hmaps hs
    have e2 := hQ.pochC_mul_solidWeightFunctional hσ (𝓕⁻ φ)
    have e3 := pochC_mul_fourier_solidMul_tStar p hQ s (𝓕⁻ φ)
    rw [TemperedDistribution.fourier_apply, solidMul_apply, solidMul_apply,
      FourierTransform.fourier_fourierInv_eq] at e3
    rw [show (-s - finrank ℝ V - 2 * p + finrank ℝ V) / 2 = -s / 2 - p by ring,
      show -s - (finrank ℝ V : ℂ) - 2 * p + 2 * p = -s - finrank ℝ V by ring] at e2
    simp only [hD]
    linear_combination pochC (-s / 2 - p) p * e1 -
      (-Complex.I) ^ p * pochC ((s + finrank ℝ V) / 2) p * e2 + π ^ p * e3
  have hs₀ : s₀ ∈ U := ⟨h1, h2⟩
  have hev : ∀ᶠ s in 𝓝[≠] s₀, D s = 0 := by
    filter_upwards [eventually_pochC_ne (c := 1 / 2) (a := finrank ℝ V / 2) (by norm_num)
      (f := fun s => (s + finrank ℝ V) / 2) (fun s => by ring) p s₀,
      eventually_pochC_ne (c := -1 / 2) (a := -p) (by norm_num) (f := fun s => -s / 2 - p)
        (fun s => by ring) p s₀, nhdsWithin_le_nhds (hU.mem_nhds hs₀)] with s ha hb hsU
    exact (mul_eq_zero.1 (hzero s hsU)).resolve_left (mul_ne_zero ha hb)
  have hc : Tendsto D (𝓝[≠] s₀) (𝓝 (D s₀)) :=
    ((hDd.continuousOn.continuousAt (hU.mem_nhds hs₀)).tendsto).mono_left nhdsWithin_le_nhds
  have : D s₀ = 0 := tendsto_nhds_unique hc (tendsto_const_nhds.congr' (by
    filter_upwards [hev] with s hs using hs.symm))
  simp only [hD] at this
  exact sub_eq_zero.1 this

/-- For `Re s < −p`, `T*_{s,Q} = (−i)ᵖ T*_{−s−d−2p,Q} ∘ 𝓕⁻` (the second branch, by the agreement on the
strip). -/
theorem IsSolidHarmonic.solidHarmonicTStar_apply_of_lt_neg (hQ : IsSolidHarmonic p Q) {s : ℂ}
    (h : s.re < -(p : ℝ)) (φ : 𝓢(V, ℂ)) :
    solidHarmonicTStar V Q p s φ = (-Complex.I) ^ p * radialNormalizer V (-s - finrank ℝ V) *
      solidWeightFunctional Q p (-s - finrank ℝ V - 2 * p) (𝓕⁻ φ) := by
  by_cases h1 : -(finrank ℝ V : ℝ) - p < s.re
  · rw [solidHarmonicTStar_apply_of_lt' h1, hQ.solidWeightFunctional_strip h1 h]
  · exact solidHarmonicTStar_apply_of_le (not_lt.1 h1) φ

omit [Nontrivial V] in
/-- For `Re s > −d − p`, `T*_{s,Q}` is the function `π^{(s+d)/2+p}/Γ((s+d)/2+p) |x|^s Q(x)`. -/
theorem IsSolidHarmonic.solidHarmonicTStar_apply_of_lt (hQ : IsSolidHarmonic p Q) {s : ℂ}
    (h : -(finrank ℝ V : ℝ) - p < s.re) (φ : 𝓢(V, ℂ)) :
    solidHarmonicTStar V Q p s φ = radialNormalizer V (s + 2 * p) *
      ∫ x, (‖x‖ : ℂ) ^ s * (Q x : ℂ) * φ x := by
  rw [solidHarmonicTStar_apply_of_lt' h, hQ.solidWeightFunctional_apply (by linarith)]

/-- **`s ↦ ⟨T*_{s,Q}, φ⟩` is entire** [BDKD06, §3.3]. -/
theorem IsSolidHarmonic.differentiable_solidHarmonicTStar (hQ : IsSolidHarmonic p Q)
    (φ : 𝓢(V, ℂ)) : Differentiable ℂ (fun s => solidHarmonicTStar V Q p s φ) := by
  intro s0
  have hd := finrank_pos_real (V := V)
  by_cases h : -(finrank ℝ V : ℝ) - p < s0.re
  · have hU : IsOpen {s : ℂ | -(finrank ℝ V : ℝ) - p < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    refine (((((differentiable_radialNormalizer (V := V)).comp
      (differentiable_id.add_const (2 * (p : ℂ)))).differentiableOn).mul
      (hQ.differentiableOn_solidWeightFunctional φ)).differentiableAt
        (hU.mem_nhds h)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds h] with s hs using solidHarmonicTStar_apply_of_lt' hs φ
  · have h0 : s0.re < -(p : ℝ) := by linarith [not_lt.1 h]
    have hU : IsOpen {s : ℂ | s.re < -(p : ℝ)} := isOpen_lt Complex.continuous_re continuous_const
    have hmaps : MapsTo (fun s : ℂ => -s - finrank ℝ V - 2 * p) {s | s.re < -(p : ℝ)}
        {s | -(finrank ℝ V : ℝ) - p < s.re} := fun s hs => by
      have : (-s - (finrank ℝ V : ℂ) - 2 * p).re = -s.re - finrank ℝ V - 2 * p := by simp
      simp only [mem_ofPred_eq, this] at hs ⊢
      linarith
    refine ((((((differentiable_radialNormalizer (V := V)).comp
      (differentiable_id.neg.sub_const (finrank ℝ V : ℂ))).differentiableOn).const_mul
      ((-Complex.I) ^ p)).mul ((hQ.differentiableOn_solidWeightFunctional (𝓕⁻ φ)).comp
        ((differentiable_id.neg.sub_const _).sub_const _).differentiableOn
        hmaps)).differentiableAt (hU.mem_nhds h0)).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds h0] with s hs
    rw [hQ.solidHarmonicTStar_apply_of_lt_neg hs]
    simp only [Pi.mul_apply, Function.comp_apply, Pi.neg_apply, id]

/-- **[BDKD06, (3.2) and Remark 2]: `((s + d)/2)_p T*_{s,Q} = πᵖ Q T*_s` for every complex `s`**,
applied to `φ`: the normalized `T*_{λ,p} = π^{(λ+m)/2+p}T_{λ,p}/Γ((λ+m)/2+p)` is `πᵖΓ((λ+m)/2)/
Γ((λ+m)/2+p) T*_λP_p`, i.e. `T_{λ,p} = T_λP_p`, wherever `((λ + m)/2)_p ≠ 0`. -/
theorem IsSolidHarmonic.pochC_mul_solidHarmonicTStar (hQ : IsSolidHarmonic p Q) (s : ℂ)
    (φ : 𝓢(V, ℂ)) :
    pochC ((s + finrank ℝ V) / 2) p * solidHarmonicTStar V Q p s φ =
      π ^ p * tStar V s (schwartzMul Q φ) := by
  have hd := finrank_pos_real (V := V)
  have hp : (0 : ℝ) ≤ p := p.cast_nonneg
  refine eq_of_eqOn_real_Ioo (f := fun s => pochC ((s + finrank ℝ V) / 2) p *
      solidHarmonicTStar V Q p s φ) (g := fun s => π ^ p * tStar V s (schwartzMul Q φ))
    ((differentiable_pochC_comp (by fun_prop) p).mul (hQ.differentiable_solidHarmonicTStar φ))
    ((differentiable_tStar _).const_mul _) (a := 0) (b := 1) one_pos (fun x hx _ => ?_) s
  have hx' : -(finrank ℝ V : ℝ) - p < (x : ℂ).re := by simp only [Complex.ofReal_re]; linarith
  rw [solidHarmonicTStar_apply_of_lt' hx', hQ.pochC_mul_solidWeightFunctional hx']

/-- The tempered form: `((s + d)/2)_p T*_{s,Q} = πᵖ Q T*_s`. -/
theorem IsSolidHarmonic.pochC_smul_solidHarmonicTStar (hQ : IsSolidHarmonic p Q) (s : ℂ) :
    pochC ((s + finrank ℝ V) / 2) p • solidHarmonicTStar V Q p s =
      ((π : ℂ) ^ p) • solidMul V Q (tStar V s) := by
  ext φ
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hQ.pochC_mul_solidHarmonicTStar,
    solidMul_apply]

/-- **[BDKD06, Theorem 2]: `F[T*_{s,Q}] = (−i)ᵖ T*_{−s−d−2p,Q}` for every complex `s`**. -/
theorem IsSolidHarmonic.fourier_solidHarmonicTStar (hQ : IsSolidHarmonic p Q) (s : ℂ) :
    𝓕 (solidHarmonicTStar V Q p s) =
      ((-Complex.I) ^ p) • solidHarmonicTStar V Q p (-s - finrank ℝ V - 2 * p) := by
  ext φ
  rw [TemperedDistribution.fourier_apply, smul_apply, smul_eq_mul]
  have hd := finrank_pos_real (V := V)
  have hp : (0 : ℝ) ≤ p := p.cast_nonneg
  have hre : (-s - (finrank ℝ V : ℂ) - 2 * p).re = -s.re - finrank ℝ V - 2 * p := by simp
  rcases lt_or_ge s.re (-(p : ℝ)) with h | h
  · rw [hQ.solidHarmonicTStar_apply_of_lt_neg h, FourierTransform.fourierInv_fourier_eq,
      solidHarmonicTStar_apply_of_lt' (by rw [hre]; linarith),
      show -s - (finrank ℝ V : ℂ) - 2 * p + 2 * p = -s - finrank ℝ V by ring]
    ring
  · rw [solidHarmonicTStar_apply_of_lt' (by linarith),
      solidHarmonicTStar_apply_of_le (by rw [hre]; linarith),
      show -(-s - (finrank ℝ V : ℂ) - 2 * p) - finrank ℝ V = s + 2 * p by ring,
      show s + 2 * (p : ℂ) - 2 * p = s by ring,
      hQ.solidWeightFunctional_fourierInv (by linarith)]
    have h1 : ((-Complex.I) ^ p) * (-Complex.I) ^ p * (-1) ^ p = 1 := by
      rw [← mul_pow, ← mul_pow]; ring_nf; rw [pow_mul', Complex.I_sq, ← mul_pow]; norm_num
    linear_combination (-(radialNormalizer V (s + 2 * p) * solidWeightFunctional Q p s (𝓕 φ))) * h1

/-! ## The exceptional values -/

/-- **[BDKD06, §3.3], the normalization at the poles**:
`T*_{−d−2p−2l,Q} = (−1)ˡ l! π^{d/2−l}/(2^{2p+2l}(p + l)! Γ(d/2 + p + l)) Q Δ^{p+l}δ`, applied to `φ`:
`⟨QΔ^{p+l}δ, φ⟩ = Δ^{p+l}(Qφ)(0)`. -/
theorem IsSolidHarmonic.solidHarmonicTStar_exceptional (hQ : IsSolidHarmonic p Q) (l : ℕ)
    (φ : 𝓢(V, ℂ)) :
    solidHarmonicTStar V Q p (-(finrank ℝ V : ℂ) - 2 * p - 2 * l) φ =
      (-1) ^ l * (l.factorial : ℂ) * ((π ^ ((finrank ℝ V : ℝ) / 2 - l) /
        (2 ^ (2 * p + 2 * l) * ((p + l).factorial : ℝ) * Real.Gamma (finrank ℝ V / 2 + p + l)) : ℝ) :
          ℂ) * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[p + l] (schwartzMul Q φ)) 0 := by
  have h := hQ.pochC_mul_solidHarmonicTStar (-(finrank ℝ V : ℂ) - 2 * p - 2 * l) φ
  rw [show (-(finrank ℝ V : ℂ) - 2 * p - 2 * l + finrank ℝ V) / 2 = -(p : ℂ) - l by ring,
    pochC_neg_sub, show -(finrank ℝ V : ℂ) - 2 * p - 2 * l = -(finrank ℝ V : ℂ) - 2 * ((p + l : ℕ) : ℂ)
      by push_cast; ring, tStar_neg_finrank_sub_two_mul] at h
  have hl : (l.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
  have hpl : ((p + l).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (p + l)
  have hπ : (0 : ℝ) < π := pi_pos
  have hG : 0 < Real.Gamma (finrank ℝ V / 2 + (p + l : ℕ)) :=
    Real.Gamma_pos_of_pos (by have := finrank_pos_real (V := V); positivity)
  rw [show -(finrank ℝ V : ℂ) - 2 * p - 2 * l = -(finrank ℝ V : ℂ) - 2 * ((p + l : ℕ) : ℂ)
    by push_cast; ring]
  have hne : (-1 : ℂ) ^ p * ((p + l).factorial / l.factorial : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by norm_num)) (div_ne_zero hpl hl)
  refine mul_left_cancel₀ hne ?_
  rw [h]
  have e1 : (π : ℂ) ^ p * ((π ^ ((finrank ℝ V : ℝ) / 2 - (p + l : ℕ)) /
      (2 ^ (2 * (p + l)) * Real.Gamma (finrank ℝ V / 2 + (p + l : ℕ))) : ℝ) : ℂ) =
      ((π ^ ((finrank ℝ V : ℝ) / 2 - l) / (2 ^ (2 * p + 2 * l) *
        Real.Gamma (finrank ℝ V / 2 + p + l)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    congr 1
    rw [show (finrank ℝ V : ℝ) / 2 - l = ((finrank ℝ V : ℝ) / 2 - (p + l : ℕ)) + p by push_cast; ring,
      Real.rpow_add hπ, Real.rpow_natCast, show 2 * (p + l) = 2 * p + 2 * l by ring]
    push_cast
    rw [add_assoc]
    ring
  rw [← mul_assoc, e1]
  have hfac : ((p + l).factorial : ℂ) = (((p + l).factorial : ℝ) : ℂ) := by norm_cast
  rw [hfac]
  have hpl' : ((p + l).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (p + l)
  push_cast
  field_simp
  rw [pow_add]
  ring

/-- **[BDKD06, (3.6)] for `l < p`: `QΔˡδ = 0`**, applied to `φ`: `Δˡ(Qφ)(0) = 0` — from
`((s + d)/2)_p T*_{s,Q} = πᵖ Q T*_s` at `s = −d − 2l`, where `(−l)_p = 0`. -/
theorem IsSolidHarmonic.iterate_laplacian_schwartzMul_apply_zero (hQ : IsSolidHarmonic p Q)
    {l : ℕ} (hl : l < p) (φ : 𝓢(V, ℂ)) :
    ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] (schwartzMul Q φ)) 0 = 0 := by
  have h := hQ.pochC_mul_solidHarmonicTStar (-(finrank ℝ V : ℂ) - 2 * l) φ
  rw [show (-(finrank ℝ V : ℂ) - 2 * l + finrank ℝ V) / 2 = -(l : ℂ) by ring,
    pochC_neg_natCast_eq_zero hl, zero_mul, tStar_neg_finrank_sub_two_mul] at h
  have hπ : (π : ℂ) ^ p ≠ 0 := pow_ne_zero _ (by exact_mod_cast pi_ne_zero)
  have hG : 0 < Real.Gamma (finrank ℝ V / 2 + l) :=
    Real.Gamma_pos_of_pos (by have := finrank_pos_real (V := V); positivity)
  have hc : ((π ^ ((finrank ℝ V : ℝ) / 2 - l) / (2 ^ (2 * l) * Real.Gamma (finrank ℝ V / 2 + l)) : ℝ) :
      ℂ) ≠ 0 := by
    exact_mod_cast (div_pos (Real.rpow_pos_of_pos pi_pos _) (by positivity)).ne'
  have := (mul_eq_zero.1 h.symm).resolve_left hπ
  have := (mul_eq_zero.1 this).resolve_left hc
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (by norm_num))

/-! ## `Q(∂)`, `(−Δ)ˡδ` and `r^{2l}`: [BDKD06, Proposition 2] -/

variable (V) in
/-- **`Q(∂)` for `Q` homogeneous of degree `p`**, through its symbol: `F[Q(∂)T] = (2πi)ᵖ Q F[T]`. -/
def polyDerivOp (Q : V → ℝ) (p : ℕ) (T : 𝓢'(V, ℂ)) : 𝓢'(V, ℂ) :=
  𝓕⁻ (((2 * π * Complex.I) ^ p) • solidMul V Q (𝓕 T))

omit [Nontrivial V] in
theorem fourier_polyDerivOp (Q : V → ℝ) (p : ℕ) (T : 𝓢'(V, ℂ)) :
    𝓕 (polyDerivOp V Q p T) = ((2 * π * Complex.I) ^ p) • solidMul V Q (𝓕 T) :=
  FourierTransform.fourier_fourierInv_eq _

omit [Nontrivial V] in
/-- **`Q(∂)` is the differential operator**: for `Q = ⟨·, v⟩`, `Q(∂) = ∂_v`. -/
theorem polyDerivOp_inner (v : V) (T : 𝓢'(V, ℂ)) :
    polyDerivOp V (fun x => ⟪x, v⟫_ℝ) 1 T = ∂_{v} T := by
  apply tempered_eq_of_fourier_eq
  rw [fourier_polyDerivOp, fourier_lineDerivOp_eq_innerCoordMul, pow_one]

omit [Nontrivial V] in
/-- **`Q(∂)R(∂) = (QR)(∂)`**, so that on polynomials in the coordinates `Q(∂)` is the polynomial in
the `∂_v`. -/
theorem polyDerivOp_mul {Q R : V → ℝ} (hQ : (fun x : V => (Q x : ℂ)).HasTemperateGrowth)
    (hR : (fun x : V => (R x : ℂ)).HasTemperateGrowth) (p q : ℕ) (T : 𝓢'(V, ℂ)) :
    polyDerivOp V Q p (polyDerivOp V R q T) = polyDerivOp V (fun x => Q x * R x) (p + q) T := by
  apply tempered_eq_of_fourier_eq
  rw [fourier_polyDerivOp, fourier_polyDerivOp, fourier_polyDerivOp, map_smul, smul_smul, ← pow_add,
    solidMul, solidMul, solidMul, TemperedDistribution.smulLeftCLM_smulLeftCLM_apply hR hQ]
  congr 3
  funext x
  simp only [Pi.mul_apply]
  push_cast
  ring

omit [Nontrivial V] in
theorem polyDerivOp_smul (Q : V → ℝ) (p : ℕ) (c : ℂ) (T : 𝓢'(V, ℂ)) :
    polyDerivOp V Q p (c • T) = c • polyDerivOp V Q p T := by
  apply tempered_eq_of_fourier_eq
  rw [FourierTransform.fourier_smul, fourier_polyDerivOp, fourier_polyDerivOp,
    FourierTransform.fourier_smul, map_smul, smul_comm]

variable (V) in
/-- **`∂^{2l}δ = (−Δ)ˡδ`** as a tempered distribution. -/
def negLapPowDelta (l : ℕ) : 𝓢'(V, ℂ) :=
  ((-1 : ℂ) ^ l) • (fun S : 𝓢'(V, ℂ) => Δ S)^[l] (TemperedDistribution.delta 0)

omit [MeasurableSpace V] [BorelSpace V] [Nontrivial V] in
theorem negLapPowDelta_apply (l : ℕ) (φ : 𝓢(V, ℂ)) :
    negLapPowDelta V l φ = (-1) ^ l * ((fun ψ : 𝓢(V, ℂ) => Δ ψ)^[l] φ) 0 := by
  rw [negLapPowDelta, smul_apply, iterate_laplacian_tempered_apply,
    TemperedDistribution.delta_apply, smul_eq_mul]

/-- `T*_{−d−2l} = π^{d/2−l}/(2^{2l}Γ(d/2 + l)) (−Δ)ˡδ`, as tempered distributions. -/
theorem tStar_neg_finrank_sub_two_mul_eq (l : ℕ) :
    tStar V (-(finrank ℝ V : ℂ) - 2 * l) =
      ((π ^ ((finrank ℝ V : ℝ) / 2 - l) / (2 ^ (2 * l) * Real.Gamma (finrank ℝ V / 2 + l)) : ℝ) :
        ℂ) • negLapPowDelta V l := by
  ext φ
  rw [tStar_neg_finrank_sub_two_mul, smul_apply, negLapPowDelta_apply, smul_eq_mul]

/-- **The Hobson identity for `T*_s`**: `Q(∂)T*_s = (−2)ᵖ (−s/2)_p T*_{s−2p,Q}` for every complex
`s`, `Q` a solid harmonic of degree `p`; through the Fourier transform from Theorem 2 and
`((s + d)/2)_p T*_{s,Q} = πᵖ Q T*_s`. -/
theorem IsSolidHarmonic.polyDerivOp_tStar (hQ : IsSolidHarmonic p Q) (s : ℂ) :
    polyDerivOp V Q p (tStar V s) =
      ((-2 : ℂ) ^ p * pochC (-s / 2) p) • solidHarmonicTStar V Q p (s - 2 * p) := by
  apply tempered_eq_of_fourier_eq
  rw [fourier_polyDerivOp, fourier_tStar, FourierTransform.fourier_smul,
    hQ.fourier_solidHarmonicTStar, smul_smul,
    show -(s - 2 * (p : ℂ)) - finrank ℝ V - 2 * p = -s - finrank ℝ V by ring]
  have h := hQ.pochC_smul_solidHarmonicTStar (-s - finrank ℝ V)
  rw [show (-s - (finrank ℝ V : ℂ) + finrank ℝ V) / 2 = -s / 2 by ring] at h
  rw [show (-2 : ℂ) ^ p * pochC (-s / 2) p * (-Complex.I) ^ p =
    ((-2 : ℂ) * (-Complex.I)) ^ p * pochC (-s / 2) p by rw [mul_pow]; ring, ← smul_smul, h,
    smul_smul, ← mul_pow]
  congr 2
  ring

/-- **[BDKD06, Proposition 2, (3.6)]**: `Q(x)∂^{2l}δ = 2ᵖ l!/(l − p)! Q(∂)∂^{2(l−p)}δ` for `l ≥ p`,
`∂^{2l}δ = (−Δ)ˡδ`, `Q` a solid harmonic of degree `p`. -/
theorem IsSolidHarmonic.solidMul_negLapPowDelta (hQ : IsSolidHarmonic p Q) {l : ℕ} (hl : p ≤ l) :
    solidMul V Q (negLapPowDelta V l) =
      ((2 : ℂ) ^ p * (l.factorial / (l - p).factorial : ℂ)) •
        polyDerivOp V Q p (negLapPowDelta V (l - p)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Nat.add_sub_cancel_left]
  have hd := finrank_pos_real (V := V)
  have hπ : (0 : ℝ) < π := pi_pos
  set c : ℕ → ℝ := fun l => π ^ ((finrank ℝ V : ℝ) / 2 - l) /
    (2 ^ (2 * l) * Real.Gamma (finrank ℝ V / 2 + l)) with hc
  have hcpos : ∀ l, 0 < c l := fun l => div_pos (Real.rpow_pos_of_pos hπ _)
    (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))
  have hδ : ∀ l, negLapPowDelta V l = ((c l : ℝ) : ℂ)⁻¹ • tStar V (-(finrank ℝ V : ℂ) - 2 * l) :=
    fun l => by
      rw [tStar_neg_finrank_sub_two_mul_eq, smul_smul, inv_mul_cancel₀ (by exact_mod_cast
        (hcpos l).ne'), one_smul]
  -- the left side through `T*_{−d−2(p+k),Q}`
  have hL := hQ.pochC_smul_solidHarmonicTStar (-(finrank ℝ V : ℂ) - 2 * ((p + k : ℕ) : ℂ))
  rw [show (-(finrank ℝ V : ℂ) - 2 * ((p + k : ℕ) : ℂ) + finrank ℝ V) / 2 = -(p : ℂ) - k by
    push_cast; ring, pochC_neg_sub] at hL
  -- the right side through the Hobson identity at `s = −d − 2k`
  have hR := hQ.polyDerivOp_tStar (-(finrank ℝ V : ℂ) - 2 * k)
  rw [show -(finrank ℝ V : ℂ) - 2 * k - 2 * p = -(finrank ℝ V : ℂ) - 2 * ((p + k : ℕ) : ℂ) by
    push_cast; ring, show -(-(finrank ℝ V : ℂ) - 2 * k) / 2 = (((finrank ℝ V : ℝ) / 2 + k : ℝ) : ℂ)
    by push_cast; ring, pochC_ofReal_eq_Gamma_div (by positivity)] at hR
  set T := solidHarmonicTStar V Q p (-(finrank ℝ V : ℂ) - 2 * ((p + k : ℕ) : ℂ))
  rw [hδ, hδ, map_smul]
  have hpoly : polyDerivOp V Q p (((c k : ℝ) : ℂ)⁻¹ • tStar V (-(finrank ℝ V : ℂ) - 2 * k)) =
      ((c k : ℝ) : ℂ)⁻¹ • polyDerivOp V Q p (tStar V (-(finrank ℝ V : ℂ) - 2 * k)) := by
    exact polyDerivOp_smul Q p _ _
  rw [hpoly, hR, smul_smul, smul_smul]
  have hπp : ((π : ℂ) ^ p) ≠ 0 := pow_ne_zero _ (by exact_mod_cast pi_ne_zero)
  have hL' : solidMul V Q (tStar V (-(finrank ℝ V : ℂ) - 2 * ((p + k : ℕ) : ℂ))) =
      (((π : ℂ) ^ p)⁻¹ * ((-1) ^ p * (((p + k).factorial / k.factorial : ℂ)))) • T := by
    rw [mul_smul, hL, smul_smul, inv_mul_cancel₀ hπp, one_smul]
  rw [show (-(finrank ℝ V : ℂ) - 2 * ((p + k : ℕ) : ℂ)) = -(finrank ℝ V : ℂ) - 2 * ((p + k : ℕ) : ℂ)
    from rfl, hL', smul_smul]
  congr 1
  -- the constants
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hGk : 0 < Real.Gamma (finrank ℝ V / 2 + k) := Real.Gamma_pos_of_pos (by positivity)
  have hGpk : 0 < Real.Gamma (finrank ℝ V / 2 + (p + k : ℕ)) :=
    Real.Gamma_pos_of_pos (by positivity)
  simp only [hc]
  rw [show (finrank ℝ V : ℝ) / 2 + k + p = finrank ℝ V / 2 + (p + k : ℕ) by push_cast; ring]
  have e1 : π ^ ((finrank ℝ V : ℝ) / 2 - k) = π ^ ((finrank ℝ V : ℝ) / 2 - (p + k : ℕ)) * π ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hπ]; push_cast; ring_nf
  rw [e1]
  have hpow : (2 : ℝ) ^ (2 * (p + k)) = 2 ^ (2 * k) * 4 ^ p := by
    rw [show 2 * (p + k) = 2 * k + 2 * p by ring, pow_add, pow_mul]; norm_num [pow_mul]
  rw [hpow]
  have hrp : (0 : ℝ) < π ^ ((finrank ℝ V : ℝ) / 2 - (p + k : ℕ)) := Real.rpow_pos_of_pos hπ _
  have hGk' : ((Real.Gamma (finrank ℝ V / 2 + k) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hGk.ne'
  push_cast
  field_simp
  rw [show ((-2 : ℂ)) ^ p = (-1) ^ p * 2 ^ p by rw [← mul_pow]; norm_num,
    show (4 : ℂ) ^ p = 2 ^ p * 2 ^ p by rw [← mul_pow]; norm_num]
  ring_nf
  have h2 : ((Real.Gamma ((finrank ℝ V : ℝ) * (1 / 2) + k) : ℝ) : ℂ) ≠ 0 := by
    rw [show (finrank ℝ V : ℝ) * (1 / 2) = finrank ℝ V / 2 by ring]; exact hGk'
  have h3 : ((Real.Gamma (((finrank ℝ V : ℝ) + 2 * k) / 2) : ℝ) : ℂ) ≠ 0 := by
    rw [show ((finrank ℝ V : ℝ) + 2 * k) / 2 = finrank ℝ V / 2 + k by ring]; exact hGk'
  field_simp

variable (V) in
/-- **`r^{2l}`** as a tempered distribution, `⟨r^{2l}, φ⟩ = ∫ |x|^{2l} φ`. -/
def normSqPowDist (l : ℕ) : 𝓢'(V, ℂ) :=
  ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) 𝓢(V, ℂ) ℂ
    (radialPowerFunctional ((2 * l : ℕ) : ℂ))

theorem normSqPowDist_apply (l : ℕ) (φ : 𝓢(V, ℂ)) :
    normSqPowDist V l φ = ∫ x, (‖x‖ : ℂ) ^ (2 * l) * φ x := by
  have hd := finrank_pos_real (V := V)
  change radialPowerFunctional ((2 * l : ℕ) : ℂ) φ = _
  rw [radialPowerFunctional_apply (by simp only [Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) (2 * l)])]
  simp_rw [Complex.cpow_natCast]

/-- `T*_{2l} = π^{d/2+l}/Γ(d/2 + l) r^{2l}`. -/
theorem tStar_two_mul (l : ℕ) :
    tStar V (2 * l) = radialNormalizer V (2 * l) • normSqPowDist V l := by
  ext φ
  have hd := finrank_pos_real (V := V)
  have hl : (0 : ℝ) ≤ l := l.cast_nonneg
  rw [tStar_apply_of_lt (by simp; linarith), smul_apply, smul_eq_mul, normSqPowDist_apply,
    radialPowerFunctional_apply (by simp; linarith)]
  congr 2; funext x
  rw [show (2 * (l : ℂ)) = ((2 * l : ℕ) : ℂ) by push_cast; ring, Complex.cpow_natCast]

/-- **[BDKD06, Proposition 2, (3.5)]**: `Q(∂)r^{2l} = 2ᵖ l!/(l − p)! Q(x) r^{2(l−p)}` for `l ≥ p`, and
`Q(∂)r^{2l} = 0` for `l < p`, `Q` a solid harmonic of degree `p`; from the Hobson identity. -/
theorem IsSolidHarmonic.polyDerivOp_normSqPowDist (hQ : IsSolidHarmonic p Q) (l : ℕ) :
    polyDerivOp V Q p (normSqPowDist V l) =
      if p ≤ l then ((2 : ℂ) ^ p * (l.factorial / (l - p).factorial : ℂ)) •
        solidMul V Q (normSqPowDist V (l - p)) else 0 := by
  have hd := finrank_pos_real (V := V)
  have hN : radialNormalizer V (2 * l) ≠ 0 := by
    rw [show (2 * (l : ℂ)) = ((2 * l : ℝ) : ℂ) by push_cast; ring, radialNormalizer_ofReal]
    have hl0 : (0 : ℝ) ≤ l := l.cast_nonneg
    exact_mod_cast (div_pos (Real.rpow_pos_of_pos pi_pos _)
      (Real.Gamma_pos_of_pos (by push_cast; linarith))).ne'
  have hT : normSqPowDist V l = (radialNormalizer V (2 * l))⁻¹ • tStar V (2 * l) := by
    rw [tStar_two_mul, smul_smul, inv_mul_cancel₀ hN, one_smul]
  have hpoly : polyDerivOp V Q p (normSqPowDist V l) =
      (radialNormalizer V (2 * l))⁻¹ • polyDerivOp V Q p (tStar V (2 * l)) := by
    rw [hT]; exact polyDerivOp_smul Q p _ _
  rw [hpoly, hQ.polyDerivOp_tStar, show -(2 * (l : ℂ)) / 2 = -(l : ℂ) by ring]
  split_ifs with h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, show -((p + k : ℕ) : ℂ) = -(p : ℂ) - k by push_cast; ring,
      pochC_neg_sub, smul_smul]
    have hfun : solidHarmonicTStar V Q p (2 * ((p + k : ℕ) : ℂ) - 2 * p) =
        radialNormalizer V (2 * ((p + k : ℕ) : ℂ)) • solidMul V Q (normSqPowDist V k) := by
      ext φ
      have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
      rw [hQ.solidHarmonicTStar_apply_of_lt (by simp; linarith), smul_apply, smul_eq_mul,
        solidMul_apply, normSqPowDist_apply, show 2 * ((p + k : ℕ) : ℂ) - 2 * p + 2 * p =
          2 * ((p + k : ℕ) : ℂ) by ring]
      congr 1
      congr 1; funext x
      rw [schwartzMul_apply hQ.hasTemperateGrowth_ofReal,
        show 2 * ((p + k : ℕ) : ℂ) - 2 * p = ((2 * k : ℕ) : ℂ) by push_cast; ring,
        Complex.cpow_natCast]
      ring
    rw [hfun, smul_smul]
    congr 1
    have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    field_simp
    rw [show ((-2 : ℂ)) ^ p = (-1) ^ p * 2 ^ p by rw [← mul_pow]; norm_num]
    ring_nf
    rw [pow_mul', neg_one_sq, one_pow]
    ring
  · rw [pochC_neg_natCast_eq_zero (not_le.1 h), mul_zero]
    ext φ
    simp

/-- **[BDKD06, §3.3], `p = 0`**: `T*_{s,Q} = Q T*_s` for `Q` constant, the normalization of [BDeS04b]. -/
theorem IsSolidHarmonic.solidHarmonicTStar_of_zero {Q : V → ℝ} (hQ : IsSolidHarmonic 0 Q) (s : ℂ) :
    solidHarmonicTStar V Q 0 s = ((Q 0 : ℝ) : ℂ) • tStar V s := by
  have h := hQ.pochC_smul_solidHarmonicTStar s
  rw [pochC_zero, one_smul, pow_zero, one_smul] at h
  rw [h]
  ext φ
  rw [solidMul_apply, smul_apply, smul_eq_mul]
  have hc : Q = fun _ => Q 0 := funext (eq_const_of_homogeneous_zero hQ.homogeneous_smul)
  have : schwartzMul Q φ = ((Q 0 : ℝ) : ℂ) • φ := by
    ext x
    rw [schwartzMul_apply hQ.hasTemperateGrowth_ofReal, smul_apply, smul_eq_mul, hc]
  rw [this, map_smul, smul_eq_mul]

omit [Nontrivial V] in
/-- **`F[1] = δ`**: the Fourier transform of the constant `1` is `δ`. -/
theorem fourier_volume_eq_delta :
    𝓕 (volume.toTemperedDistribution : 𝓢'(V, ℂ)) = TemperedDistribution.delta 0 := by
  ext φ
  rw [TemperedDistribution.fourier_apply, TemperedDistribution.delta_apply,
    schwartz_apply_zero_eq_integral_fourier]
  simp [MeasureTheory.Measure.toTemperedDistribution_apply]

end Tempered

/-- Two entire functions agreeing after multiplication by a function without zeros on `(2, 3)`
agree. -/
theorem eq_of_mul_eq_of_ne_zero_Ioo {f g c : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hc : ∀ x : ℝ, 2 < x → x < 3 → c x ≠ 0) (h : ∀ s, c s * f s = c s * g s) (s : ℂ) :
    f s = g s :=
  eq_of_eqOn_real_Ioo hf hg (by norm_num : (2 : ℝ) < 3)
    (fun x h1 h2 => mul_left_cancel₀ (hc x h1 h2) (h x)) s

theorem re_div_two_sub_one_add_pos {x : ℝ} (hx : 2 < x) (a : ℝ) (ha : 0 ≤ a) (m : ℕ) :
    0 < (((x : ℂ) + m) / 2 - 1 + a).re := by
  simp only [Complex.add_re, Complex.sub_re, Complex.div_re, Complex.ofReal_re, Complex.natCast_re,
    Complex.one_re]
  norm_num
  have : (0 : ℝ) ≤ m := m.cast_nonneg
  have : (0 : ℝ) ≤ ((x : ℂ) + m).im := by simp
  nlinarith

end ClassicalAnalysis
