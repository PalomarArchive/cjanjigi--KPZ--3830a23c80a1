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
import GreensCDRP.PathLaw.Provider.ContinuousPathLaw

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

theorem existsUnique_continuousPathLaw_of_increment_moment_bound :
    ∀ (I : Set ℝ), IsClosed I →
    ∀ (S : Type u) [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S]
      [MeasurableSpace S] [BorelSpace S],
    ∀ (P : ∀ F : Finset ↥I, Measure (F → S)) [∀ F, IsProbabilityMeasure (P F)],
      IsProjectiveMeasureFamily (α := fun _ : ↥I => S) P →
      (∀ R : ℝ, 0 < R → ∃ A ν q : ℝ, 0 ≤ A ∧ 0 < ν ∧ 1 < q ∧
        ∀ u v : ↥I, |(u : ℝ)| ≤ R → |(v : ℝ)| ≤ R →
          (∫⁻ z, ENNReal.ofReal (dist (z ⟨u, by simp⟩) (z ⟨v, by simp⟩) ^ ν)
            ∂(P ({u, v} : Finset ↥I))) ≤ ENNReal.ofReal (A * dist u v ^ q)) →
      ∃! Q : ProbabilityMeasure C(↥I, S),
        ∀ F : Finset ↥I, (Q : Measure C(↥I, S)).map (fun f (u : F) => f u) = P F :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.existsUnique_continuousPathLaw_of_increment_moment_bound_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
