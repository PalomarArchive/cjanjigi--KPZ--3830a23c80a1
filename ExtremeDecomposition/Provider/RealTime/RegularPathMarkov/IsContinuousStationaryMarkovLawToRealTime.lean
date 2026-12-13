module

public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.IsRealTimeStationaryMarkovLaw
public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.IsContinuousStationaryMarkovLaw
public import ExtremeDecomposition.Provider.RealTime.RegularPathMarkov.ContinuousPathToProductMeasurable
import Mathlib.Dynamics.Ergodic.MeasurePreserving

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

/-- A continuous stationary Markov law gives the same stationary law and coordinate
marginals on product paths (Q2 continuous-path consequence of Dynkin's §12.2). -/
theorem IsContinuousStationaryMarkovLaw.to_realTime_provider {E : Type*} [TopologicalSpace E]
    [PolishSpace E] [MeasurableSpace E] [BorelSpace E]
    (p : ℝ≥0 → MarkovKernel E) (ν : ProbabilityMeasure E)
    (P : ProbabilityMeasure (ContinuousMarkovPath E))
    (hP : IsContinuousStationaryMarkovLaw p ν P) :
    IsRealTimeStationaryMarkovLaw p ν (P.map continuousPathToProduct) := by
  have hmap : Measurable (continuousPathToProduct (E := E)) :=
    continuousPathToProduct_measurable_provider
  -- Forgetting continuity preserves the Markov law and intertwines the shifts.
  have hstationary : P.map continuousPathToProduct ∈ realTimeStationaryMarkovLaws p := by
    refine ⟨hP.1.1, ?_⟩
    intro t
    have hshift : Measurable (realTimeShift (E := E) t) :=
      Measurable.of_eval (fun s => measurable_pi_apply (s + t))
    exact MeasurePreserving.of_semiconj ⟨hmap, rfl⟩ (hP.1.2 t) (fun _ => rfl) hshift
  -- Every product coordinate is the corresponding continuous-path evaluation.
  have hmarginal (t : ℝ) : (P.map continuousPathToProduct).map (processCoordinate t) = ν := by
    apply Subtype.ext
    change Measure.map (processCoordinate t) (Measure.map continuousPathToProduct (P : Measure (ContinuousMarkovPath E))) = _
    exact (Measure.map_map (show Measurable (processCoordinate (E := fun _ : ℝ => E) t) from measurable_pi_apply t) hmap).trans
      (congrArg (fun Q : ProbabilityMeasure E => (Q : Measure E)) (hP.2 t))
  exact ⟨hstationary, hmarginal⟩

end ExtremeDecomposition

end
