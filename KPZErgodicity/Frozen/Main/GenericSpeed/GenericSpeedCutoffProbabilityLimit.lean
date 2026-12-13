-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.Extension.US
public import KPZErgodicity.Frozen.AppendixC.Extension.RS
public import KPZErgodicity.Frozen.AppendixC.Extension.GammaS
public import KPZErgodicity.Frozen.AppendixC.Extension.IsExtension
public import KPZErgodicity.Frozen.AppendixC.Extension.IsErgodicInitial
public import GreensCDRP.Frozen.Assumptions.CICM
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup
public import KPZErgodicity.Frozen.Main.GenericSpeed.GenericLowerSpeedEvent
public import KPZErgodicity.Frozen.Main.GenericSpeed.GenericLowerSpeedCutoff
public import KPZErgodicity.Main.Provider.GenericSpeed.GenericSpeedCutoffProbabilityLimit

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped ENNReal Topology

theorem generic_speed_cutoff_probability_limit
    (Q : ProbabilityMeasure C(ℝ, ℝ)) (lam : ℝ) (eps : ℚ) (heps : 0 < eps) :
    Tendsto (fun r : ℝ => Q.toMeasure.real (genericLowerSpeedCutoff lam (eps : ℝ) r))
      atBot (𝓝 (Q.toMeasure.real (genericLowerSpeedEvent lam))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
