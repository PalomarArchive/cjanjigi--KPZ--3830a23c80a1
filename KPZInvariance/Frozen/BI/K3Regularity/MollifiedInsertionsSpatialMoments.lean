-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.Regularity

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem mollified_insertions_spatial_moments
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) :
    ∃ A₁ A₂ : ℝ → Ω → ℝ,
      Measurable (fun q : ℝ × Ω => A₁ q.1 q.2) ∧
      Measurable (fun q : ℝ × Ω => A₂ q.1 q.2) ∧
      (∀ x ω, 0 ≤ A₁ x ω ∧ 0 ≤ A₂ x ω) ∧
      (∀ x : ℝ, ∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x ∧
        ∀ hω : ω ∈ polymerDomain S b φ ε s T ν x,
          ENNReal.ofReal (A₁ x ω) = forcingAbsInsertion S b φ ε s T ν x ⟨ω, hω⟩ ∧
          ENNReal.ofReal (A₂ x ω) = slopeAbsInsertion S b φ ε s T ν x ⟨ω, hω⟩) ∧
      ∀ (f : SpatialTestFunction) (p : ℝ), 1 ≤ p →
        (∀ᵐ ω ∂P, Integrable (fun x => |f.1 x| * A₁ x ω) ∧
          Integrable (fun x => |f.1 x| * A₂ x ω)) ∧
        MemLp (fun ω => ∫ x, |f.1 x| * A₁ x ω) (ENNReal.ofReal p) P ∧
        MemLp (fun ω => ∫ x, |f.1 x| * A₂ x ω) (ENNReal.ofReal p) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.mollified_insertions_spatial_moments_provider P S b φ ε hε s T hT ν
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
