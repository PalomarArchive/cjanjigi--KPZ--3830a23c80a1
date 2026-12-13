-- FROZEN_ANCHOR_PREFIX_BEGIN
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
public import KPZErgodicity.Frozen.Main.BrownianStart.IsBrownianStartSolution
public import KPZErgodicity.Frozen.Main.BrownianStart.BrownianStartFamily
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLawReadout
public import KPZErgodicity.Frozen.Main.BrownianRestart.FiniteStartLaw
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedSpace
public import KPZErgodicity.Frozen.Main.CesaroLaw.FiniteStartCesaroLaw
public import KPZErgodicity.Frozen.Main.CesaroLaw.CesaroWeakConvergence
public import KPZErgodicity.Main.Provider.CesaroLaw.ExistsExtendedCesaroLimit

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

theorem exists_extended_cesaro_limit
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D) :
    ∃ (U : BrownianStartFamily HermiteSobolev.HDual)
      (hreadout : ∀ (T : ℝ) (R : Set.Iic T),
        AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
      (hkernel : ∀ T : ℝ,
        Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout T R))),
      (∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
        is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p)) ∧
      ∃ (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) (S : ℕ → ℝ),
        IsProbabilityMeasure ν ∧ Tendsto S atTop atBot ∧
        (∀ (T : ℝ) (R : Set.Iio T),
          IsProbabilityMeasure (finiteStartCesaroLaw P.1 BM D T U
            (hreadout T) (hkernel T) R)) ∧
        ∀ T : ℝ, cesaro_weak_convergence P.1 BM D T U
          (hreadout T) (hkernel T) ν S :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.exists_extended_cesaro_limit_provider ι P W hW Z hZ BM hBM D hdense
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
