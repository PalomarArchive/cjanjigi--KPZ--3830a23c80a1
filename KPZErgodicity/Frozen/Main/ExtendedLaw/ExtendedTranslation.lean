module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.Superposition
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.DriftReanchor
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FunProp
public import Mathlib.Probability.Kernel.Defs
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.IdentDistrib
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedSpace

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

noncomputable def extendedTranslation
    {ι : HermiteSobolev.Inclusion} {U : HermiteSobolev.L2Actions}
    (R : HermiteSobolev.TestActions ι U) (D : Set ℝ) (r z : ℝ)
    (p : ExtendedSpace HermiteSobolev.HDual D) : ExtendedSpace HermiteSobolev.HDual D :=
  (HermiteSobolev.dualSymmetry R (.shift r z) p.1,
    fun lam => ⟨fun q => p.2 lam ((r+q.1.1,z+q.1.2),(r+q.2.1,z+q.2.2)),
      (p.2 lam).continuous.comp (by fun_prop)⟩)

end KPZErgodicity

end
