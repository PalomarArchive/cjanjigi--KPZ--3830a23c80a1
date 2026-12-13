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

noncomputable def m2mFiniteDimLaw (z : NormalizedGreenFunction) (β s t : ℝ) (h : s < t)
    (μ ζ : Measure ℝ) (_hμζ : (μ, ζ) ∈ icmm 4) {k : ℕ} (τ : Fin (k + 2) → ↥(Set.Icc s t)) (hτ : StrictMono τ)
    (_hs : (τ 0).1 = s) (_ht : (τ (Fin.last (k + 1))).1 = t) (_hdenPos : 0 < measureToMeasurePartitionFunction z β s t h μ ζ)
    (_hdenFinite : measureToMeasurePartitionFunction z β s t h μ ζ < ∞)
    (_hpartitionField : ∀ y x : ℝ, 0 < z (⟨(s, y, t, x), h.le⟩, β))
    (_hstep : ∀ (q : Fin (k + 2) → ℝ) (i : Fin (k + 1)),
      0 < z (⟨((τ i.castSucc).1, q i.castSucc, (τ i.succ).1, q i.succ),
        (hτ Fin.castSucc_lt_succ).le⟩, β)) : Measure (Fin (k + 2) → ℝ) :=
  (Measure.pi (fun i : Fin (k + 2) =>
    Fin.cases μ (fun j : Fin (k + 1) => Fin.lastCases ζ (fun _ : Fin k => volume) j) i
    )).withDensity (fun q => ENNReal.ofReal (∏ i : Fin (k + 1),
      heat ((τ i.succ).1 - (τ i.castSucc).1) (q i.succ - q i.castSucc) *
        z (⟨((τ i.castSucc).1, q i.castSucc, (τ i.succ).1, q i.succ),
          (hτ Fin.castSucc_lt_succ).le⟩, β)) /
      measureToMeasurePartitionFunction z β s t h μ ζ)

end GreensCDRP

end
