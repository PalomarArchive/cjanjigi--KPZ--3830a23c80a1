module

public import Mathlib
public import PathLaws.Frozen.KM.OCYEnsemble.EnsemblePaths
public import PathLaws.Frozen.KM.OCYGibbs.SegmentPaths
public import PathLaws.Frozen.KM.OCYGibbs.FreeTopBridge
public import PathLaws.Frozen.KM.OCYGibbs.IsTopBridgeWeight

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.Polymer.OCY

def is_top_bridge_tilt (N : ℕ) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (η : EnsemblePaths N)
    (ν : Measure (SegmentPaths a b)) : Prop :=
  ∃ ρ : SegmentPaths a b → ℝ,
    is_top_bridge_weight N a b ha η ρ ∧ Measurable ρ ∧
    Integrable ρ (freeTopBridge N a b ha hab W η : Measure (SegmentPaths a b)) ∧
    0 < (∫ p, ρ p ∂(freeTopBridge N a b ha hab W η : Measure (SegmentPaths a b))) ∧
    ν = (ENNReal.ofReal
      (∫ p, ρ p ∂(freeTopBridge N a b ha hab W η : Measure (SegmentPaths a b))))⁻¹ •
      (freeTopBridge N a b ha hab W η : Measure (SegmentPaths a b)).withDensity
        (fun p => ENNReal.ofReal (ρ p))

end PathLaws.Polymer.OCY

end
