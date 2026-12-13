module

public import GreensCDRP.Polymer.Provider.P2PFiniteDimIncrementMoment
public import GreensCDRP.Polymer.EndpointSupport
public import GreensCDRP.Polymer.EndpointGridMarginal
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
public import GreensCDRP.Polymer.Provider.P2PHolderMomentAux
import GreensCDRP.Polymer.HolderFromIncrements
import GreensCDRP.Chaos.Positivity.Positive
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Tactic

/-! The quantitative KC application in `lem:Qbridge(i)`, with the E5 duration gap. -/

@[expose] public section

namespace GreensCDRP
open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- `lem:Qbridge(i)`. The uncentered Hölder moment has the printed spatial exponent and the E5 positive duration gap. -/
theorem p2pPolymer_lintegral_pathHolderSeminorm_le_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (T B η ε δ : ℝ), 1 < T → 1 < B →
      η ∈ Ioo 0 (1 / 2) → ε ∈ Ioo 0 1 → 0 < δ →
      ∃ K : ℝ, 0 < K ∧
        ∀ (β s y t x : ℝ) (h : s < t), s ∈ Icc (-T) T → t ∈ Icc (-T) T →
          β ∈ Icc (-B) B → δ ≤ t - s →
          ∀ Q : PathLaw s t,
            IsP2PPolymer (Z ω) β s y t x h Q →
              (∫⁻ X, pathHolderSeminorm η X ∂Q.toMeasure) ≤
              ENNReal.ofReal (K * (1 + |x| ^ ((4 + 2 * ε) / (1 - 2 * η) + 16) +
                |y| ^ ((4 + 2 * ε) / (1 - 2 * η) + 16))) := by
  -- Intersect the simultaneous raw increment, endpoint, and positivity events.
  filter_upwards [p2pFiniteDim_increment_moment_le_ae_provider Ω P W hW Z hZ, isP2PPolymer_pins_ae Ω P W hW Z hZ,
    isRnField_ae_positive Ω P W hW Z hZ] with ω hraw hpins hpos
  intro T B η ε δ hT hB hη hε hδ
  exact qbridge_holder_bound_of_raw pathMarginal_eq_fullGrid_provider (Z ω) T B η ε δ hT hη hε
    (fun γ hγ => hraw T B γ δ hT hB hγ hδ) hpos hpins

end GreensCDRP
