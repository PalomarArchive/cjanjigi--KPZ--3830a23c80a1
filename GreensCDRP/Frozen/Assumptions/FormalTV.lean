module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

noncomputable def formalTV (μ ζ : Measure ℝ)
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ζ] : Measure ℝ :=
  ⨆ M : ℕ,
    letI : IsFiniteMeasure (μ.restrict (Set.Icc (-(M : ℝ)) M)) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    letI : IsFiniteMeasure (ζ.restrict (Set.Icc (-(M : ℝ)) M)) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    ((μ.restrict (Set.Icc (-(M : ℝ)) M)).toSignedMeasure -
      (ζ.restrict (Set.Icc (-(M : ℝ)) M)).toSignedMeasure).totalVariation

end GreensCDRP

end
