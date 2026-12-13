-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Gaussian.IsWhiteNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Setting.GreenFunction
public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import KPZInvariance.CanonicalNoise.Provider.ExistsCanonicalProductInvarianceSetting

@[expose] public section

open MeasureTheory ProbabilityTheory HermiteSobolev

namespace KPZInvariance

theorem exists_canonical_product_invariance_setting
    (ι : Inclusion) (μ : CanonicalMeasure ι)
    (W : L2 → HDual → ℝ) (hW : HermiteSobolev.IsWhiteNoise μ.val W)
    (Q : Measure (ℕ → C(ℝ, ℝ))) [IsProbabilityMeasure Q]
    (hBrownian : ∀ n : ℕ, PathLaws.IsTwoSidedBrownianReal
      (fun b : ℕ → C(ℝ, ℝ) => b n) Q) :
    let P₀ := μ.val.prod Q
    letI : MeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) :=
      inferInstanceAs (MeasurableSpace
        (NullMeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) P₀))
    let P : Measure (HDual × (ℕ → C(ℝ, ℝ))) := P₀.completion
    IsProbabilityMeasure P ∧ P.IsComplete ∧
    ∃ S : Setting P,
      S.W = (fun f ω => W f ω.1) ∧ S.B = (fun ω => ω.2 0) ∧
      ∃ Z : GreensCDRP.NormalizedGreenField (HDual × (ℕ → C(ℝ, ℝ))),
        GreensCDRP.IsNormalizedGreenField P S.W Z :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_canonical_product_invariance_setting_provider ι μ W hW Q hBrownian
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
