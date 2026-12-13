module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.SHE.SheInitialData
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Noise.SpaceTimeNoise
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
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import KPZErgodicity.Frozen.AppendixB.MF
public import KPZErgodicity.Frozen.AppendixB.IsCocycle
public import KPZErgodicity.Frozen.AppendixB.IsShiftCovariant
public import KPZErgodicity.Frozen.AppendixB.CellMoment
public import KPZErgodicity.Frozen.Main.BrownianStart.IsBrownianStartSolution
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartFamily
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLawReadout
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLaw
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedSpace
public import KPZErgodicity.Frozen.Main.CesaroLaw.CesaroWeakConvergence

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

def is_cesaro_limit_law
    {ι : HermiteSobolev.Inclusion} (P : HermiteSobolev.CanonicalMeasure ι)
    (BM : Measure C(ℝ, ℝ)) (D : Set ℝ)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) : Prop :=
  ∃ (U : BrownianStartFamily HermiteSobolev.HDual)
    (hreadout : ∀ (T : ℝ) (Q : Set.Iic T),
      AEMeasurable (finiteStartLawReadout D T U Q) (P.1.prod BM))
    (hkernel : ∀ T : ℝ,
      Measurable (fun Q => finiteStartLaw P.1 BM D T U Q (hreadout T Q))),
    (∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p)) ∧
    ∃ S : ℕ → ℝ, IsProbabilityMeasure ν ∧ Tendsto S atTop atBot ∧
      ∀ T : ℝ, cesaro_weak_convergence P.1 BM D T U
        (hreadout T) (hkernel T) ν S

end KPZErgodicity

end
