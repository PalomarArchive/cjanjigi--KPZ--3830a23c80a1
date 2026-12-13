-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Setting

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZInvariance

theorem brownian_superposition_ae {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z) (lam s : ℝ) :
    ∀ᵐ ω ∂P, ∀ (t : ℝ) (hst : s < t),
      (∀ x : ℝ,
        Integrable (fun y => GreensCDRP.greenFunction (Z ω) 1 s y t x hst *
          initialProfile (S.B ω) lam y) (volume : Measure ℝ) ∧
        0 < ∫ y, GreensCDRP.greenFunction (Z ω) 1 s y t x hst *
          initialProfile (S.B ω) lam y ∧
        GreensCDRP.superposition (Z ω) 1 s t x hst
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) lam)) < ⊤ ∧
        ENNReal.ofReal (∫ y, GreensCDRP.greenFunction (Z ω) 1 s y t x hst *
          initialProfile (S.B ω) lam y) =
          GreensCDRP.superposition (Z ω) 1 s t x hst
            (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) lam))) ∧
      Continuous (fun x => ∫ y, GreensCDRP.greenFunction (Z ω) 1 s y t x hst *
        initialProfile (S.B ω) lam y) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.brownian_superposition_ae_provider P S Z hZ lam s
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
