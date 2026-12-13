-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.SHE.SheGreen
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Noise.SpaceTimeNoise
public import KPZErgodicity.Frozen.AppendixC.Green
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.CDF
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.StrictEdges.IsBusemannBackwardKernel
public import KPZErgodicity.Main.Provider.StrictEdges.BusemannBackwardKernelOrder

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

theorem busemann_backward_kernel_order
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      ∀ (r t : ℝ) (hrt : r < t) (v y lam mu : ℝ), v ≤ y → lam < mu →
        ∃ Qlm Qlp Qmm Qmp Qym Qyp : ProbabilityMeasure ℝ,
          is_busemann_backward_kernel (Z ω) (B ω) lam .minus r t hrt v Qlm ∧
          is_busemann_backward_kernel (Z ω) (B ω) lam .plus r t hrt v Qlp ∧
          is_busemann_backward_kernel (Z ω) (B ω) mu .minus r t hrt v Qmm ∧
          is_busemann_backward_kernel (Z ω) (B ω) mu .plus r t hrt v Qmp ∧
          is_busemann_backward_kernel (Z ω) (B ω) lam .minus r t hrt y Qym ∧
          is_busemann_backward_kernel (Z ω) (B ω) lam .plus r t hrt y Qyp ∧
          ∀ a : ℝ,
            ProbabilityTheory.cdf (Qmp : Measure ℝ) a ≤
              ProbabilityTheory.cdf (Qmm : Measure ℝ) a ∧
            ProbabilityTheory.cdf (Qmm : Measure ℝ) a ≤
              ProbabilityTheory.cdf (Qlp : Measure ℝ) a ∧
            ProbabilityTheory.cdf (Qlp : Measure ℝ) a ≤
              ProbabilityTheory.cdf (Qlm : Measure ℝ) a ∧
            ProbabilityTheory.cdf (Qym : Measure ℝ) a ≤
              ProbabilityTheory.cdf (Qlm : Measure ℝ) a ∧
            ProbabilityTheory.cdf (Qyp : Measure ℝ) a ≤
              ProbabilityTheory.cdf (Qlp : Measure ℝ) a :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.busemann_backward_kernel_order_provider ι P W hW hrecall Z hZ B hB
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
