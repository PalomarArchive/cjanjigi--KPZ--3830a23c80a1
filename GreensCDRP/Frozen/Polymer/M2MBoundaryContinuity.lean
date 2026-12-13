-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.ICMM
public import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
public import GreensCDRP.Frozen.Assumptions.PathHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.TendstoVaguely
public import GreensCDRP.Frozen.Assumptions.FormalTV
public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Polymer.PathLaw
public import GreensCDRP.Topology.ICM.Basic
public import PathLaws.Frozen.Assumptions.PathCentering
public import PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import GaussianAnalysis.Probability.GaussianAbsoluteMoments
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
import GreensCDRP.Polymer.Provider.M2MBoundaryContinuity

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

theorem continuous_m2mPolymer_integral_eval_boundary_ae (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r : ℝ) (μ ζ : ↥icm) (f : ℝ → ℝ),
      Continuous f → HasCompactSupport f →
      (∀ (t : ℝ) (hrt : r ≤ t),
        let D := {p : ℝ × ℝ × ℝ // p.2.1 ≤ r ∧ p.2.1 < t}
        ∀ (forward : (p : D) → ProbabilityMeasure C(↥(Icc p.1.2.1 t), ℝ)),
          (∀ p : D, ∃ Q, IsM2MPolymer (Z ω) p.1.1 p.1.2.1 t p.2.2
            (Measure.dirac p.1.2.2) ζ.1 Q (forward p)) →
          let test (p : D) (X : C(↥(Icc p.1.2.1 t), ℝ)) : ℝ :=
            f (X ⟨r, p.2.1, hrt⟩)
          (∀ p : D, Integrable (test p) (forward p).toMeasure) ∧
          Continuous (fun p : D => ∫ X, test p X ∂(forward p).toMeasure)) ∧
      (∀ (s : ℝ) (hsr : s ≤ r),
        let D := {p : ℝ × ℝ × ℝ // r ≤ p.2.1 ∧ s < p.2.1}
        ∀ (backward : (p : D) → ProbabilityMeasure C(↥(Icc s p.1.2.1), ℝ)),
          (∀ p : D, ∃ Q, IsM2MPolymer (Z ω) p.1.1 s p.1.2.1 p.2.2
            μ.1 (Measure.dirac p.1.2.2) Q (backward p)) →
          let test (p : D) (X : C(↥(Icc s p.1.2.1), ℝ)) : ℝ :=
            f (X ⟨r, hsr, p.2.1⟩)
          (∀ p : D, Integrable (test p) (backward p).toMeasure) ∧
          Continuous (fun p : D => ∫ X, test p X ∂(backward p).toMeasure)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.continuous_m2mPolymer_integral_eval_boundary_ae_provider Ω P W hW Z hZ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END
