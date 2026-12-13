-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.InvariantMeasures
public import ExtremeDecomposition.Frozen.Shift.Shift.ShiftKernel
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.MarkovLaws
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.DiscreteTransitions
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.IntegerShift
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryMarkovLaws
import ExtremeDecomposition.Provider.Markov.StationaryMarkov.StationaryMarkovLawsEqShiftInvariants

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem stationaryMarkovLaws_eq_shift_invariants {E : Type*} [MeasurableSpace E]
    (p : MarkovKernel E) :
    stationaryMarkovLaws p = markovLaws (discreteTransitions p) ∩
      invariantMeasures (shiftKernel (integerShift 1) (by
        exact Measurable.of_eval fun s => measurable_pi_apply (s + 1))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.stationaryMarkovLaws_eq_shift_invariants_provider p
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
