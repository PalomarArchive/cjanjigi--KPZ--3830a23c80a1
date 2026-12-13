module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.StrictTimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.Superposition
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.DriftReanchor
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import KPZErgodicity.Frozen.Main.SignedCocycle.BusemannSign
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.VelocityIntervalType
public import KPZErgodicity.Frozen.Main.TiltedIntegralShape.VelocitySourceInterval
public import KPZErgodicity.Frozen.Main.BusemannIntegralShape.BusemannVelocityIntegrand

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

def is_busemann_velocity_integral (z : GreensCDRP.NormalizedGreenFunction)
    (b : SignedCocycle) (mu : ℝ) (sig : BusemannSign) (I : VelocityInterval)
    (r : Set.Iio (0 : ℝ)) (t x : ℝ) (mass : Set.Ioi (0 : ℝ)) : Prop :=
  ∃ hrt : r.1 < t,
    IntegrableOn (busemannVelocityIntegrand z b mu sig r.1 t x hrt)
      (velocitySourceInterval I r) ∧
    mass.1 = ∫ w in velocitySourceInterval I r,
      busemannVelocityIntegrand z b mu sig r.1 t x hrt w

end KPZErgodicity

end
