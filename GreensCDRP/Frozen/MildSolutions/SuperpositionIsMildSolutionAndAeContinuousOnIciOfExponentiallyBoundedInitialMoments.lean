-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.MildSolutions.BG.HasExponentiallyBoundedInitialMoments
public import GreensCDRP.Frozen.MildSolutions.BG.InitialDensityMeasure
public import GreensCDRP.Frozen.MildSolutions.BG.IsSuperpositionProcess
public import GreensCDRP.Frozen.MildSolutions.BG.HasContinuousPathOn
public import GreensCDRP.Frozen.MildSolutions.BG.IsModificationOn
public import GreensCDRP.Frozen.MildSolutions.BG.IsIndistinguishableOn
public import GreensCDRP.Frozen.MildSolutions.BG.InitialHeatIntegrable
public import GreensCDRP.Frozen.MildSolutions.BG.SuperpositionFinite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.MildSolutions.Provider.SuperpositionMildBGV2

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

universe u

theorem superposition_isMildSolution_and_ae_continuousOn_Ici_of_exponentially_bounded_initial_moments :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    ∀ (s β : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω), IsNoiseCompatible P W s G →
    ∀ X₀ : Ω → C(ℝ, ℝ), Measurable[G s le_rfl] X₀ →
      (∀ᵐ ω ∂P, ∀ z : ℝ, 0 ≤ X₀ ω z) →
      (∀ᵐ ω ∂P, initialDensityMeasure (X₀ ω) ∈ icm) →
      HasExponentiallyBoundedInitialMoments P X₀ →
      (∀ᵐ ω ∂P, InitialHeatIntegrable s (X₀ ω)) ∧
      (∀ᵐ ω ∂P, SuperpositionFinite (Z ω) β s (X₀ ω)) ∧
      ∀ V : ℝ → ℝ → Ω → ℝ,
        IsSuperpositionProcess Z β s X₀ V →
        (∀ (x : ℝ) (ω : Ω), V s x ω = X₀ ω x) →
        IsMildSolution P W s G β (fun t x ω => ∫ z, heat (t - s) (x - z) * X₀ ω z) V ∧
        (∀ᵐ ω ∂P,
          InitialHeatIntegrable s (X₀ ω) ∧
          SuperpositionFinite (Z ω) β s (X₀ ω) ∧
          HasContinuousPathOn (Set.Ici s) V ω) ∧
        ∀ U : ℝ → ℝ → Ω → ℝ,
          IsMildSolution P W s G β (fun t x ω => ∫ z, heat (t - s) (x - z) * X₀ ω z) U →
          IsModificationOn P (Set.Ioi s) U V ∧
          ((∀ᵐ ω ∂P, HasContinuousPathOn (Set.Ioi s) U ω) →
            IsIndistinguishableOn P (Set.Ioi s) U V) ∧
          ((∀ᵐ ω ∂P, HasContinuousPathOn (Set.Ici s) U ω) →
            IsIndistinguishableOn P (Set.Ici s) U V) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.superposition_isMildSolution_and_ae_continuousOn_Ici_of_exponentially_bounded_initial_moments
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
