/-
Copyright (c) 2026 Michael Brackx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Brackx
-/
module

public import CliffordAnalysis.Distribution.PointSupportClasses
import CliffordAnalysis.Distribution.DivisionProblems

/-!
# Closure properties of the library's predicates

Extensions of the library's `IsContinuousD`, `IsTemperedD` and `IsScalarD` (in their namespaces,
for dot notation) that follow from the library alone:

* `IsContinuousD.eulerD`, `.angMomD`, `.gammaD`, `.lapBeltramiD`, `.vecMulD_iterate`,
  `.normSqMulD_iterate` — continuity is kept by `E`, `L_{jk}`, `Γ`, `Δ*`, `xⁿ` and `r^{2n}`;
* `IsTemperedD.vecMulD_iterate`, `.normSqMulD_iterate` — so is temperedness by `xⁿ`, `r^{2n}`;
* `IsScalarD.sub`, `.angMomD`, `.normSqMulD`, `.eulerD`, `.gammaD_gammaD_sub` — scalar
  distributions stay scalar under differences, `L_{jk}`, `r²`, `E`, and `Γ²S − (m − 2)ΓS = −Δ*S`.
-/

@[expose] public section

open scoped Distributions

namespace DivisionByX

open CliffordAnalysis

variable {m : ℕ}

theorem _root_.CliffordAnalysis.IsContinuousD.eulerD {T : CliffordDist m} (hT : IsContinuousD T) :
    IsContinuousD (eulerD T) := by
  rw [eulerD_apply]
  exact IsContinuousD.sum _ fun j _ => (hT.coordDerivD j).coordMulD j

private theorem _root_.CliffordAnalysis.IsContinuousD.angMomD {T : CliffordDist m}
    (hT : IsContinuousD T) (j k : Fin m) : IsContinuousD (angMomD j k T) := by
  rw [CliffordAnalysis.angMomD, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  exact ((hT.coordDerivD k).coordMulD j).sub ((hT.coordDerivD j).coordMulD k)

private theorem _root_.CliffordAnalysis.IsContinuousD.gammaD {T : CliffordDist m}
    (hT : IsContinuousD T) : IsContinuousD (gammaD T) := by
  rw [gammaD_apply]
  exact (IsContinuousD.sum _ fun p _ => (hT.angMomD p.1 p.2).lmulD _).neg

theorem _root_.CliffordAnalysis.IsContinuousD.lapBeltramiD {T : CliffordDist m}
    (hT : IsContinuousD T) : IsContinuousD (lapBeltramiD T) := by
  rw [lapBeltramiD_apply]
  exact (hT.gammaD.smul _).sub hT.gammaD.gammaD

theorem _root_.CliffordAnalysis.IsContinuousD.vecMulD_iterate {S : CliffordDist m}
    (hS : IsContinuousD S) (n : ℕ) :
    IsContinuousD (vecMulD^[n] S) :=
  Function.Iterate.rec (motive := IsContinuousD) (f := ⇑vecMulD) hS (fun _ h => h.vecMulD) n

theorem _root_.CliffordAnalysis.IsContinuousD.normSqMulD_iterate {S : CliffordDist m}
    (hS : IsContinuousD S) (n : ℕ) :
    IsContinuousD (normSqMulD^[n] S) :=
  Function.Iterate.rec (motive := IsContinuousD) (f := ⇑normSqMulD) hS
    (fun _ h => by rw [normSqMulD_eq_neg_vecMulD_vecMulD]; exact h.vecMulD.vecMulD.neg) n

theorem _root_.CliffordAnalysis.IsTemperedD.vecMulD_iterate {S : CliffordDist m}
    (hS : IsTemperedD S) (n : ℕ) :
    IsTemperedD (vecMulD^[n] S) :=
  Function.Iterate.rec (motive := IsTemperedD) (f := ⇑vecMulD) hS (fun _ h => h.vecMulD) n

theorem _root_.CliffordAnalysis.IsTemperedD.normSqMulD_iterate {S : CliffordDist m}
    (hS : IsTemperedD S) (n : ℕ) :
    IsTemperedD (normSqMulD^[n] S) :=
  Function.Iterate.rec (motive := IsTemperedD) (f := ⇑normSqMulD) hS (fun _ h => h.normSqMulD) n

private theorem _root_.CliffordAnalysis.IsScalarD.sub {T T' : CliffordDist m} (hT : IsScalarD T)
    (hT' : IsScalarD T') : IsScalarD (T - T') := by
  obtain ⟨f, rfl⟩ := hT
  obtain ⟨g, rfl⟩ := hT'
  exact ⟨f - g, by ext φ; simp [scalarD, sub_smul]⟩

theorem _root_.CliffordAnalysis.IsScalarD.angMomD {T : CliffordDist m} (hT : IsScalarD T)
    (j k : Fin m) : IsScalarD (angMomD j k T) := by
  rw [CliffordAnalysis.angMomD, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  exact ((hT.coordDerivD k).coordMulD j).sub ((hT.coordDerivD j).coordMulD k)

/-- `r²` keeps scalar distributions scalar. -/
private theorem _root_.CliffordAnalysis.IsScalarD.normSqMulD {T : CliffordDist m}
    (hT : IsScalarD T) :
    IsScalarD (normSqMulD T) := by
  rw [normSqMulD_apply]
  exact IsScalarD.sum _ fun j => (hT.coordMulD j).coordMulD j

/-- `E` keeps scalar distributions scalar. -/
private theorem _root_.CliffordAnalysis.IsScalarD.eulerD {T : CliffordDist m} (hT : IsScalarD T) :
    IsScalarD (eulerD T) := by
  rw [eulerD_apply]
  exact IsScalarD.sum _ fun j => (hT.coordDerivD j).coordMulD j

/-- `Γ²S − (m − 2)ΓS = −Δ*S` is scalar for scalar `S`. -/
theorem _root_.CliffordAnalysis.IsScalarD.gammaD_gammaD_sub {S : CliffordDist m}
    (hS : IsScalarD S) :
    IsScalarD (gammaD (gammaD S) - ((m : ℂ) - 2) • gammaD S) := by
  have h := normSqMulD_lapD S
  rw [lapBeltramiD_apply] at h
  have e : gammaD (gammaD S) - ((m : ℂ) - 2) • gammaD S =
      (-1 : ℂ) • normSqMulD (lapD S) + eulerD (eulerD S) + (-1 : ℂ) • eulerD S +
        ((m : ℂ) - 1) • eulerD S := by
    linear_combination (norm := module) h
  rw [e]
  have hE := IsScalarD.eulerD hS
  exact ((((IsScalarD.normSqMulD hS.lapD).smul _).add (IsScalarD.eulerD hE)).add
    (hE.smul _)).add (hE.smul _)

end DivisionByX
