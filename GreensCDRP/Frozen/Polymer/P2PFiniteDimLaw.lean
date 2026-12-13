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

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

noncomputable def p2pFiniteDimLaw (z : NormalizedGreenFunction) (β y x : ℝ) {k : ℕ}
    (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ)
    (_hden : 0 < z (⟨(τ 0, y, τ (Fin.last (k + 1)), x), hτ.monotone (Fin.zero_le _)⟩, β))
    (_hstep : ∀ (w : Fin k → ℝ) (i : Fin (k + 1)),
      let q : Fin (k + 2) → ℝ := Fin.cons y (Fin.snoc w x)
      0 < z (⟨(τ i.castSucc, q i.castSucc, τ i.succ, q i.succ),
        (hτ Fin.castSucc_lt_succ).le⟩, β)) : Measure (Fin k → ℝ) :=
  (volume : Measure (Fin k → ℝ)).withDensity (fun w =>
    let q : Fin (k + 2) → ℝ := Fin.cons y (Fin.snoc w x)
    ENNReal.ofReal ((∏ i : Fin (k + 1),
      heat (τ i.succ - τ i.castSucc) (q i.succ - q i.castSucc) *
        z (⟨(τ i.castSucc, q i.castSucc, τ i.succ, q i.succ),
          (hτ Fin.castSucc_lt_succ).le⟩, β)) /
      (heat (τ (Fin.last (k + 1)) - τ 0) (x - y) *
        z (⟨(τ 0, y, τ (Fin.last (k + 1)), x), hτ.monotone (Fin.zero_le _)⟩, β))))

end GreensCDRP

end
