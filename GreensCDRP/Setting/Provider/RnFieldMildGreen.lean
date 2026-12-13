module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.ContinuousOn
import GreensCDRP.Mild.RnFieldGreen

/-!
# Point-source mild solutions

The heat kernel times the normalized field is the unique continuous point-source mild solution
(`rn:vi`, `eq:Greens`).
-/

@[expose] public section

namespace GreensCDRP.Provider

open MeasureTheory

universe u

/-- `thm:rnreg` (vi) of arXiv:2208.11255v3 , strong form. Let `W` be a white noise
on a probability space and `Z` a continuous modification of the normalized chaos series `𝒵`.
Fix `s, y ∈ ℝ` and `β ≠ 0`. Then, with `J₀(t,x) = ρ(t − s, x − y)` and the filtration
`(𝓕^W_{s,t})_{t ≥ s}`:
(a) every `U` with `U(t,x) = ρ(t − s, x − y) Z((s, y, t, x), β)` for `t > s` is a mild solution
  of `eq:Greens`  in the class `IsMildSolution`;
(b) every mild solution `U` in that class is a modification of it: for all `t > s` and `x`,
  `U(t,x) = ρ(t − s, x − y) Z((s, y, t, x), β)` almost surely;
(c) every mild solution `U` in that class whose paths are almost surely continuous on
  `(s,∞) × ℝ` is indistinguishable from it: almost surely, for all `t > s` and `x`,
  `U(t,x) = ρ(t − s, x − y) Z((s, y, t, x), β)`. -/
theorem greenFunction_mild_characterization :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    ∀ s y β : ℝ, β ≠ 0 →
      (∀ U : ℝ → ℝ → Ω → ℝ,
        (∀ (t : ℝ) (h : s < t) (x : ℝ) (ω : Ω),
          U t x ω = heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) →
        IsMildSolution P W s (noiseFiltration P W s) β (fun t x _ => heat (t - s) (x - y)) U) ∧
      (∀ U : ℝ → ℝ → Ω → ℝ,
        IsMildSolution P W s (noiseFiltration P W s) β (fun t x _ => heat (t - s) (x - y)) U →
        ∀ (t : ℝ) (h : s < t) (x : ℝ),
          U t x =ᵐ[P] fun ω => heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) ∧
      (∀ U : ℝ → ℝ → Ω → ℝ,
        IsMildSolution P W s (noiseFiltration P W s) β (fun t x _ => heat (t - s) (x - y)) U →
        (∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 ω) (Set.Ioi s ×ˢ Set.univ)) →
        ∀ᵐ ω ∂P, ∀ (t : ℝ) (h : s < t) (x : ℝ),
          U t x ω = heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)) :=
  by exact GreensCDRP.isRnField_mildGreen

end GreensCDRP.Provider

end
