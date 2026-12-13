module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import ExtremeDecomposition.Frozen.RealTime.RegularPathMarkov.ContinuousPathShift

@[expose] public section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

/-- The continuous-path shift from Dynkin §12.1 is jointly measurable in time and path
(the Q2 continuous-path consequence). -/
theorem continuousPathShift_jointly_measurable_provider {E : Type*} [TopologicalSpace E]
    [PolishSpace E] :
    Measurable (fun z : ℝ × ContinuousMarkovPath E => continuousPathShift z.1 z.2) := by
  borelize E
  -- Coordinate evaluations generate the Borel field of continuous paths.
  apply ContinuousMap.measurable_iff_eval.mpr
  intro s
  -- At coordinate s, the shifted path is joint evaluation at (ω, s + t).
  have htime : Continuous (fun z : ℝ × ContinuousMarkovPath E => s + z.1) :=
    continuous_const.add continuous_fst
  have heval : Continuous (fun z : ℝ × ContinuousMarkovPath E => z.2 (s + z.1)) :=
    continuous_snd.eval htime
  exact heval.measurable

end ExtremeDecomposition

end
