-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Setting

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZInvariance

theorem exists_brownian_superposition_continuous {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z) (lam s : ℝ) :
    ∃ U : Ω → C(Set.Ici s × ℝ, ℝ), Measurable U ∧
      ∀ᵐ ω ∂P,
        (∀ x : ℝ, U ω (⟨s, le_rfl⟩, x) = initialProfile (S.B ω) lam x) ∧
        (∀ q : Set.Ici s × ℝ, 0 < U ω q) ∧
        ∀ (t : ℝ) (hst : s < t) (x : ℝ),
          Integrable (fun y => GreensCDRP.greenFunction (Z ω) 1 s y t x hst *
            initialProfile (S.B ω) lam y) (volume : Measure ℝ) ∧
          U ω (⟨t, hst.le⟩, x) =
            ∫ y, GreensCDRP.greenFunction (Z ω) 1 s y t x hst *
              initialProfile (S.B ω) lam y :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_brownian_superposition_continuous_provider P S Z hZ lam s
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
