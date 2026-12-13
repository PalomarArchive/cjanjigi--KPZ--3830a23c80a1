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
public import Mathlib.Tactic.FunProp
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.MeasureTheory.Constructions.Pi
public import KPZErgodicity.Frozen.AppendixC.VariationNorm
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import HermiteSobolev.Frozen.Space.H
public import HermiteSobolev.Frozen.Space.Inclusion
public import HermiteSobolev.Frozen.Space.HDual
public import HermiteSobolev.Frozen.Gaussian.Evaluation
public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDatum
public import KPZErgodicity.Frozen.AppendixC.InitialData.InitialDataClass
public import KPZErgodicity.Frozen.Main.SignedCocycle.BusemannSign
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycle
public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.Busemann.ExceptionalSlopes
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerLaw
public import KPZErgodicity.Frozen.Main.BackwardPolymer.IsBackwardPolymer
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPathLocallyHolder
public import KPZErgodicity.Frozen.Main.PolymerLimits.HasBackwardSlope
public import KPZErgodicity.Frozen.Main.PolymerLimits.PointPolymerWindowLimit
public import KPZErgodicity.Frozen.Main.PolymerLimits.LinePolymerWindowLimit
public import KPZErgodicity.Frozen.Main.PolymerLimits.BackwardPolymerRootLimit
public import KPZErgodicity.Frozen.Main.PolymerLimits.SignedPolymerWindowLimit
public import KPZErgodicity.Frozen.Main.PolymerSpeed.HasBackwardPolymerSpeed
public import KPZErgodicity.Main.Provider.PolymerSpeed.SemiInfinitePolymers

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology NNReal

theorem semi_infinite_polymers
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
      (∀ (lam : ℝ) (sig : BusemannSign) (t y : ℝ),
        (∃! Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q) ∧
        ∀ Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam sig t y Q →
          ∀ α : ℝ≥0, 0 < α → α < 1 / 2 →
            ∀ᵐ X ∂Q.toMeasure, backward_path_locally_holder t α X) ∧
      (∀ lam : ℝ, lam ∉ exceptionalSlopes (B ω) →
        ∀ (t y : ℝ) (f : AppendixC.InitialDatum), f ∈ AppendixC.initialDataClass lam →
          ∀ p : Set.Iic t → ℝ, has_backward_slope t p lam →
            ∀ (s : ℝ) (hst : s < t) (sig : BusemannSign) (Q : BackwardPolymerLaw t),
              is_backward_polymer (Z ω) (B ω) lam sig t y Q →
              point_polymer_window_limit (Z ω) s t y hst p Q ∧
              line_polymer_window_limit (Z ω) s t y hst f Q) ∧
      (∀ (t y lam : ℝ) (sig : BusemannSign) (Q : BackwardPolymerLaw t),
        is_backward_polymer (Z ω) (B ω) lam sig t y Q →
          Q.toMeasure {X | has_backward_polymer_speed t X (-lam)} = 1) ∧
      (∀ (t y lam : ℝ) (sig : BusemannSign) (Q : ℝ → BackwardPolymerLaw t),
        (∀ x, is_backward_polymer (Z ω) (B ω) lam sig t x (Q x)) →
        backward_polymer_root_limit t y Q) ∧
      ∀ (s t y lam : ℝ), s < t → ∀ side : BusemannSign,
        ∀ Q : BackwardPolymerLaw t, is_backward_polymer (Z ω) (B ω) lam side t y Q →
          signed_polymer_window_limit (Z ω) (B ω) s t y lam side Q :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by sorry
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
