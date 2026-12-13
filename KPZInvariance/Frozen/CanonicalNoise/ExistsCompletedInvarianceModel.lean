-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Gaussian.IsWhiteNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Setting.GreenFunction
public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import KPZInvariance.CanonicalNoise.Provider.ExistsCompletedInvarianceModel

@[expose] public section

open MeasureTheory ProbabilityTheory HermiteSobolev

namespace KPZInvariance

theorem exists_completed_invariance_model :
    ∃ (ι : Inclusion) (μ : CanonicalMeasure ι) (W : L2 → HDual → ℝ)
      (Q : Measure (ℕ → C(ℝ, ℝ))),
      HermiteSobolev.IsWhiteNoise μ.val W ∧ IsProbabilityMeasure Q ∧
      iIndepFun (fun n (b : ℕ → C(ℝ, ℝ)) => b n) Q ∧
      (∀ n : ℕ, PathLaws.IsTwoSidedBrownianReal
        (fun b : ℕ → C(ℝ, ℝ) => b n) Q) ∧
      (let P₀ := μ.val.prod Q
       letI : MeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) :=
         inferInstanceAs (MeasurableSpace
           (NullMeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) P₀))
       let P : Measure (HDual × (ℕ → C(ℝ, ℝ))) := P₀.completion
       IsProbabilityMeasure P ∧ P.IsComplete ∧
       ∃ S : Setting P,
         S.W = (fun f ω => W f ω.1) ∧ S.B = (fun ω => ω.2 0) ∧
         ∃ Z : GreensCDRP.NormalizedGreenField (HDual × (ℕ → C(ℝ, ℝ))),
           GreensCDRP.IsNormalizedGreenField P S.W Z) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_completed_invariance_model_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
