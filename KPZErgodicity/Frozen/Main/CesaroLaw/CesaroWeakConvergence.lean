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
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartFamily
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLawSpace
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLawReadout
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLaw
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedSpace
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedFutureRestriction
public import KPZErgodicity.Frozen.Main.CesaroLaw.FiniteStartCesaroLaw
public import KPZErgodicity.Frozen.Main.CesaroLaw.CesaroSequenceFilter

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

def cesaro_weak_convergence
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    (P : Measure Ω) (BM : Measure C(ℝ, ℝ)) (D : Set ℝ) (T : ℝ)
    (U : BrownianStartFamily Ω)
    (hreadout : ∀ R : Set.Iic T,
      AEMeasurable (finiteStartLawReadout D T U R) (P.prod BM))
    (hkernel : Measurable (fun R => finiteStartLaw P BM D T U R (hreadout R)))
    (ν : Measure (ExtendedSpace Ω D)) (S : ℕ → ℝ) : Prop :=
  ∀ f : BoundedContinuousFunction (FiniteStartLawSpace Ω D T) ℝ,
    Integrable f (ν.map (extendedFutureRestriction D T)) ∧
    (∀ R : Set.Iio T, Integrable f (finiteStartCesaroLaw P BM D T U
      hreadout hkernel R)) ∧
    Tendsto (fun R : Set.Iio T => ∫ p, f p ∂finiteStartCesaroLaw P BM D T U
        hreadout hkernel R)
      (cesaroSequenceFilter S T)
      (𝓝 (∫ p, f p ∂ν.map (extendedFutureRestriction D T)))

end KPZErgodicity

end
