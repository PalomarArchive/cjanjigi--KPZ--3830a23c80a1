module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.SHE.SheInitialData
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import PathLaws.Frozen.KH.BrownianTools.IsTwoSidedBrownianWithDrift
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.DriftReanchor
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FunProp
public import KPZErgodicity.Frozen.Main.ExtendedSpace.DenseSlopeIndex
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ContinuousCocycle
public import KPZErgodicity.Frozen.Main.SignedCocycle.BusemannSign

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

def dense_signed_limit (D : Set ℝ) (c : DenseSlopeIndex D → ContinuousCocycle)
    (lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ)) (v : ℝ) : Prop :=
  match sig with
  | .minus => Tendsto (fun mu => c mu q)
      (Filter.comap (fun mu : DenseSlopeIndex D => (mu : ℝ)) (𝓝[<] lam)) (𝓝 v)
  | .plus => Tendsto (fun mu => c mu q)
      (Filter.comap (fun mu : DenseSlopeIndex D => (mu : ℝ)) (𝓝[>] lam)) (𝓝 v)

end KPZErgodicity

end
