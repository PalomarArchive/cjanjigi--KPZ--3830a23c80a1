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

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

def IsM2MPolymer (z : NormalizedGreenFunction) (β s t : ℝ) (h : s < t)
    (μ ζ : Measure ℝ) (Q : ℝ → ℝ → PathLaw s t) (M : PathLaw s t) : Prop :=
  (μ, ζ) ∈ icmm 4 ∧ (∀ y x : ℝ, IsP2PPolymer z β s y t x h (Q y x)) ∧
  0 < measureToMeasurePartitionFunction z β s t h μ ζ ∧ measureToMeasurePartitionFunction z β s t h μ ζ < ∞ ∧
  ∀ A : Set (Path s t), MeasurableSet A →
    Measurable (fun p : ℝ × ℝ => (Q p.1 p.2 : Measure (Path s t)) A) ∧
    (M : Measure (Path s t)) A = (measureToMeasurePartitionFunction z β s t h μ ζ)⁻¹ *
      (∫⁻ y : ℝ, ∫⁻ x : ℝ,
        ENNReal.ofReal (heat (t - s) (x - y) * z (⟨(s, y, t, x), h.le⟩, β)) *
          (Q y x : Measure (Path s t)) A ∂ζ ∂μ)

end GreensCDRP

end
