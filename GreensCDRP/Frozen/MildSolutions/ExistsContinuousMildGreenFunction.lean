-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.ContinuousOn
import GreensCDRP.MildSolutions.Provider.MildGreenExists

@[expose] public section

namespace GreensCDRP

open MeasureTheory

universe u

theorem exists_continuous_mild_greenFunction :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ s y β : ℝ, ∃ U : ℝ → ℝ → Ω → ℝ,
      IsMildSolution P W s (noiseFiltration P W s) β (fun t x _ => heat (t - s) (x - y)) U ∧
      (∀ ω : Ω, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 ω) (Set.Ioi s ×ˢ Set.univ)) ∧
      (∀ U' : ℝ → ℝ → Ω → ℝ,
        IsMildSolution P W s (noiseFiltration P W s) β (fun t x _ => heat (t - s) (x - y)) U' →
        (∀ (t : ℝ), s < t → ∀ x : ℝ, U' t x =ᵐ[P] U t x) ∧
        ((∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℝ => U' p.1 p.2 ω) (Set.Ioi s ×ˢ Set.univ)) →
          ∀ᵐ ω ∂P, ∀ (t : ℝ), s < t → ∀ x : ℝ, U' t x ω = U t x ω)) ∧
      ∃ I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
        (∀ k : ℕ, IsMultipleWienerIntegral P W k (I k)) ∧
        ∀ (t : ℝ), s < t → ∀ x : ℝ, ∃ V : Lp ℝ 2 P,
          HasChaosSeriesSum P I β (fun k q => rhoK k s y t x q) V ∧
          U t x =ᵐ[P] fun ω => heat (t - s) (y - x) + V ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.exists_continuous_mild_greenFunction
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
