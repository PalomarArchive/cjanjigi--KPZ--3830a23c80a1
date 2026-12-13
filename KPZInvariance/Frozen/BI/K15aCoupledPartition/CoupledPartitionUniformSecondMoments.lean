-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Limits.CoupledPartition

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

theorem coupledPartition_uniform_second_moments
    (T : ℝ≥0) (hT : (0 : ℝ) < T) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) (ι : Type v) [MeasurableSpace Ω] [Encodable ι]
        (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
        (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
        (φ : GaussianAnalysis.RealMollifier) (s : ℝ) (ν : StandardWienerLaw)
        (Z : GreensCDRP.NormalizedGreenField Ω),
        GreensCDRP.IsNormalizedGreenField P S.W Z → ∀ x : ℝ,
      ((∀ ε : {a : ℝ // 0 < a}, ε.1 ≤ 1 →
        (∀ᵐ ω ∂P,
          ω ∈ polymerDomain S b φ ε s T ν x ∧
          Integrable (fun X => pathWeight S b φ ε s T X ω)
            (referencePathLaw ν T x) ∧
          (mollifiedPartition S b φ ε s T ν x ω).toReal =
            ∫ X, pathWeight S b φ ε s T X ω ∂referencePathLaw ν T x) ∧
        MemLp (fun ω => (mollifiedPartition S b φ ε s T ν x ω).toReal) 2 P ∧
        Integrable (fun ω => (mollifiedPartition S b φ ε s T ν x ω).toReal ^ 2) P ∧
        (∫ ω, (mollifiedPartition S b φ ε s T ν x ω).toReal ^ 2 ∂P) ≤
          C * Real.exp (2 * |x|)) ∧
      (∀ᵐ ω ∂P,
        0 < GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0)) ∧
        GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0)) < ⊤ ∧
        Integrable (fun y => GreensCDRP.greenFunction (Z ω) 1 s y (s + T) x
          (lt_add_of_pos_right s hT) * initialProfile (S.B ω) 0 y) ∧
        (GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal =
          ∫ y, GreensCDRP.greenFunction (Z ω) 1 s y (s + T) x
            (lt_add_of_pos_right s hT) * initialProfile (S.B ω) 0 y) ∧
      MemLp (fun ω => (GreensCDRP.superposition (Z ω) 1 s (s + T) x
        (lt_add_of_pos_right s hT)
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal) 2 P ∧
      Integrable (fun ω => (GreensCDRP.superposition (Z ω) 1 s (s + T) x
        (lt_add_of_pos_right s hT)
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal ^ 2) P ∧
      (∫ ω, (GreensCDRP.superposition (Z ω) 1 s (s + T) x
        (lt_add_of_pos_right s hT)
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal ^ 2 ∂P) ≤
          C * Real.exp (2 * |x|)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.coupledPartition_uniform_second_moments_provider T hT
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
