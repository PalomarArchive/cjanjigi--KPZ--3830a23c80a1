-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Setting

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZInvariance

theorem exists_brownian_superposition_mild {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z) (lam s : ℝ) :
    (∀ᵐ ω ∂P, GreensCDRP.InitialHeatIntegrable s (initialProfile (S.B ω) lam)) ∧
    ∃ V : ℝ → ℝ → Ω → ℝ,
      GreensCDRP.IsSuperpositionProcess Z 1 s (fun ω => initialProfile (S.B ω) lam) V ∧
      (∀ (x : ℝ) (ω : Ω), V s x ω = initialProfile (S.B ω) lam x) ∧
      GreensCDRP.IsMildSolution P S.W s
        (initialFiltration P S.W (fun ω => initialProfile (S.B ω) lam) s) 1
        (fun t x ω => ∫ y, GreensCDRP.heat (t - s) (x - y) *
          initialProfile (S.B ω) lam y) V ∧
      (∀ᵐ ω ∂P, GreensCDRP.HasContinuousPathOn (Set.Ici s) V ω ∧
        ∀ (t : ℝ), s ≤ t → ∀ x : ℝ, 0 < V t x ω) ∧
      ∀ U : ℝ → ℝ → Ω → ℝ,
        GreensCDRP.IsMildSolution P S.W s
          (initialFiltration P S.W (fun ω => initialProfile (S.B ω) lam) s) 1
          (fun t x ω => ∫ y, GreensCDRP.heat (t - s) (x - y) *
            initialProfile (S.B ω) lam y) U →
        (∀ᵐ ω ∂P, GreensCDRP.HasContinuousPathOn (Set.Ici s) U ω) →
        GreensCDRP.IsIndistinguishableOn P (Set.Ici s) U V :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_brownian_superposition_mild_provider P S Z hZ lam s
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance
-- FROZEN_ANCHOR_SUFFIX_END
