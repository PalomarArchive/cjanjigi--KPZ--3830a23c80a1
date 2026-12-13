-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.Regularity

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem exists_mollifiedPartition_c1 {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) :
    ∃ Z : Ω → PositiveProfile, Measurable Z ∧
      (∀ ω, ContDiff ℝ 1 (Z ω).1) ∧
      ∀ x : ℝ, ∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x ∧
        ∀ hω : ω ∈ polymerDomain S b φ ε s T ν x,
          Integrable (fun X => pathWeight S b φ ε s T X ω) (referencePathLaw ν T x) ∧
          (Z ω).1 x = (mollifiedPartition S b φ ε s T ν x ω).toReal ∧
          Integrable (fun X => GaussianAnalysis.basisSeriesRepresentative b S.W
            (pathKernelDerivative φ ε s T X) ω) (polymerLaw S b φ ε s T ν x ⟨ω, hω⟩) ∧
          Integrable (fun X => mollifiedSlope φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩))
            (polymerLaw S b φ ε s T ν x ⟨ω, hω⟩) ∧
          HasDerivAt (fun y => Real.log ((Z ω).1 y))
            (∫ X, GaussianAnalysis.basisSeriesRepresentative b S.W
              (pathKernelDerivative φ ε s T X) ω +
                mollifiedSlope φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩)
              ∂polymerLaw S b φ ε s T ν x ⟨ω, hω⟩) x :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_mollifiedPartition_c1_provider P S b φ ε hε s T hT ν
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
