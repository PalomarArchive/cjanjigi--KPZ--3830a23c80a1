module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.ContinuousOn

import GreensCDRP.MildSolutions.SuperpositionBG

/-!
# Mild superposition for random continuous data

Post-start mildness, continuity and uniqueness under the BG moment condition (`lem:uniq`,
`eq:BGcond`).
-/

public section
namespace GreensCDRP.Provider
open MeasureTheory
open scoped ENNReal
universe u

/-- Post-start mildness, continuity and uniqueness under the BG moment condition (`lem:uniq`,
`eq:BGcond`). -/
theorem superposition_isMildSolution_and_ae_continuousOn_Ioi_of_exponentially_bounded_initial_moments :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    ∀ (s β : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω), IsNoiseCompatible P W s G →
    ∀ X₀ : Ω → C(ℝ, ℝ), Measurable[G s le_rfl] X₀ →
      (∀ᵐ ω ∂P, ∀ z : ℝ, 0 ≤ X₀ ω z) →
      (∀ᵐ ω ∂P, (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (X₀ ω z)) ∈ icm) →
      (∀ p : ℝ, 0 < p → ∃ a : ℝ, 0 < a ∧
        (⨆ r : ℝ, ENNReal.ofReal (Real.exp (-(a * |r|))) * ∫⁻ ω, ‖X₀ ω r‖ₑ ^ p ∂P) < ⊤) →
      (∀ᵐ ω ∂P, ∀ (t : ℝ), s < t → ∀ x : ℝ,
        Integrable (fun z => heat (t - s) (x - z) * X₀ ω z)) ∧
      (∀ᵐ ω ∂P, ∀ (t : ℝ) (h : s < t) (x : ℝ),
        superposition (Z ω) β s t x h
          ((volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (X₀ ω z))) < ⊤) ∧
      ∀ V : ℝ → ℝ → Ω → ℝ,
        (∀ (t : ℝ) (h : s < t) (x : ℝ) (ω : Ω),
          V t x ω = (superposition (Z ω) β s t x h
            ((volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal (X₀ ω z)))).toReal) →
        IsMildSolution P W s G β (fun t x ω => ∫ z, heat (t - s) (x - z) * X₀ ω z) V ∧
        (∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2 ω) (Set.Ioi s ×ˢ Set.univ)) ∧
        ∀ U : ℝ → ℝ → Ω → ℝ,
          IsMildSolution P W s G β (fun t x ω => ∫ z, heat (t - s) (x - z) * X₀ ω z) U →
          (∀ (t : ℝ), s < t → ∀ x : ℝ, U t x =ᵐ[P] V t x) ∧
          ((∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 ω) (Set.Ioi s ×ˢ Set.univ)) →
            ∀ᵐ ω ∂P, ∀ (t : ℝ), s < t → ∀ x : ℝ, U t x ω = V t x ω) := by
  exact GreensCDRP.isMildSolution_superposition_of_bg

end GreensCDRP.Provider
end
