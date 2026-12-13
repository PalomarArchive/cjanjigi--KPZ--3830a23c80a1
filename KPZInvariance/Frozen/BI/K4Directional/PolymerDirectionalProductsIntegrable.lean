-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.DirectionalSections

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem polymer_directional_products_integrable {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (bW : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw)
    (f : SpatialTestFunction) (F : ℝ → ℝ) (hF : GaussianAnalysis.is_bounded_c1 F)
    (x₁ : ℝ) :
    ∃ (Z : Ω → PositiveProfile)
      (Q D : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω → ℝ),
      Measurable Z ∧ Measurable Q ∧ Measurable D ∧
      (∀ x, ∀ᵐ ω ∂P, ω ∈ polymerDomain S bW φ ε s T ν x ∧
        (Z ω).1 x = (mollifiedPartition S bW φ ε s T ν x ω).toReal) ∧
      (∀ᵐ z ∂(referencePathLaw ν T x₁).prod P,
        z.2 ∈ polymerDomain S bW φ ε s T ν x₁ ∧
        D z = pathWeight S bW φ ε s T z.1 z.2 /
          (mollifiedPartition S bW φ ε s T ν x₁ z.2).toReal ∧
        Q z = F (slopePairing f (Z z.2)) * D z) ∧
      Integrable D ((referencePathLaw ν T x₁).prod P) ∧
      (∫ z, D z ∂(referencePathLaw ν T x₁).prod P) = 1 ∧
      Integrable Q ((referencePathLaw ν T x₁).prod P) ∧
      Integrable (fun z => GaussianAnalysis.basisSeriesRepresentative bW S.W
        (pathKernelDerivative φ ε s T z.1) z.2 * Q z)
        ((referencePathLaw ν T x₁).prod P) ∧
      Integrable (fun z => mollifiedSlope φ ε (S.B z.2)
        (z.1 ⟨T, T.2, le_rfl⟩) * Q z) ((referencePathLaw ν T x₁).prod P) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.polymer_directional_products_integrable_provider P S bW φ ε hε s T hT ν f F hF x₁
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
