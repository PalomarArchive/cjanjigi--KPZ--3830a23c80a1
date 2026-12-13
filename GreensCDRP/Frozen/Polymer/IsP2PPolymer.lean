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
public import GreensCDRP.Frozen.Polymer.P2PFiniteDimLaw

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

def IsP2PPolymer : (z : NormalizedGreenFunction) → (β s y t x : ℝ) → (_h : s < t) →
    PathLaw s t → Prop :=
  fun z β s y t x _ Q =>
    ∀ (k : ℕ) (τ : Fin (k + 2) → ↥(Set.Icc s t)) (hτ : StrictMono τ),
      (τ 0).1 = s → (τ (Fin.last (k + 1))).1 = t → ∃ hden hstep,
        (Q : Measure (Path s t)).map
          (fun X => fun i : Fin k => X (τ i.succ.castSucc)) =
        p2pFiniteDimLaw z β y x (fun i => (τ i).1) (Subtype.strictMono_coe _ |>.comp hτ)
          hden hstep

end GreensCDRP

end
