-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.ContinuousOn
import GreensCDRP.MildSolutions.Provider.SuperpositionMildICM

@[expose] public section

namespace GreensCDRP

open MeasureTheory

universe u

theorem superposition_isMildSolution_of_mem_icm :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    ∀ (s β : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω), IsNoiseCompatible P W s G →
    ∀ X : Measure ℝ, X ∈ icm →
      (∀ (t : ℝ), s < t → ∀ x : ℝ, Integrable (fun z => heat (t - s) (x - z)) X) ∧
      (∀ᵐ ω ∂P, ∀ (t : ℝ) (h : s < t) (x : ℝ), superposition (Z ω) β s t x h X < ⊤) ∧
      ∀ V : ℝ → ℝ → Ω → ℝ,
        (∀ (t : ℝ) (h : s < t) (x : ℝ) (ω : Ω),
          V t x ω = (superposition (Z ω) β s t x h X).toReal) →
        IsMildSolution P W s G β (fun t x _ => ∫ z, heat (t - s) (x - z) ∂X) V ∧
        (∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2 ω) (Set.Ioi s ×ˢ Set.univ)) ∧
        ∀ U : ℝ → ℝ → Ω → ℝ,
          IsMildSolution P W s G β (fun t x _ => ∫ z, heat (t - s) (x - z) ∂X) U →
          (∀ (t : ℝ), s < t → ∀ x : ℝ, U t x =ᵐ[P] V t x) ∧
          ((∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 ω) (Set.Ioi s ×ˢ Set.univ)) →
            ∀ᵐ ω ∂P, ∀ (t : ℝ), s < t → ∀ x : ℝ, U t x ω = V t x ω) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.superposition_isMildSolution_of_mem_icm
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
