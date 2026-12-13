-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.ICMM
public import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
public import GreensCDRP.Frozen.Assumptions.PathHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.TendstoVaguely
public import GreensCDRP.Frozen.Assumptions.FormalTV
public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Polymer.PathLaw
public import GreensCDRP.Topology.ICM.Basic
public import PathLaws.Frozen.Assumptions.PathCentering
public import PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import GaussianAnalysis.Probability.GaussianAbsoluteMoments
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import GreensCDRP.Frozen.Polymer.IsP2PPolymer
import GreensCDRP.Polymer.Provider.P2PMarkov

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

theorem p2pPolymer_condExp_segment_ae (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (β s y u₀ v₀ t x : ℝ)
      (hsu : s < u₀) (huv : u₀ < v₀) (hvt : v₀ < t) (Q : PathLaw s t),
      IsP2PPolymer (Z ω) β s y t x (hsu.trans (huv.trans hvt)) Q → ∀ (Qseg : ℝ → ℝ → PathLaw u₀ v₀),
        (∀ a b : ℝ, IsP2PPolymer (Z ω) β u₀ a v₀ b huv (Qseg a b)) →
      ∀ F : Path u₀ v₀ → ℝ, Measurable F →
        (∃ C : ℝ, ∀ X, |F X| ≤ C) →
        let ambient : MeasurableSpace (Path s t) := inferInstance
        let outside := outsidePathSigma hsu huv hvt
        letI : MeasurableSpace (Path s t) := ambient
        let test : Path s t → ℝ := fun X => F (restrictPath hsu.le hvt.le X)
        let predicted : Path s t → ℝ := fun X =>
          ∫ Y, F Y ∂(Qseg (X ⟨u₀, hsu.le, (huv.trans hvt).le⟩)
            (X ⟨v₀, (hsu.trans huv).le, hvt.le⟩)).toMeasure
        outside ≤ ambient ∧ (∀ a b : ℝ, Integrable F (Qseg a b).toMeasure) ∧
        Integrable test Q.toMeasure ∧ @Measurable _ _ outside inferInstance predicted ∧
        condExp outside Q.toMeasure test =ᵐ[Q.toMeasure] predicted :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.p2pPolymer_condExp_segment_ae_provider Ω P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
