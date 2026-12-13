-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.IBP.Forcing

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem forcing_frozen_path_ibp {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw)
    (f : SpatialTestFunction) (F : ℝ → ℝ) (hF : GaussianAnalysis.is_bounded_c1 F)
    (x₁ : ℝ) (X₁ : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (hX₁ : X₁ ⟨0, le_rfl, T.2⟩ = x₁) :
    let c := polymerShiftCoefficient φ ε s T
      (polymerInsertionDirection φ ε s T .forcing X₁)
    let D := polymerDomain S b φ ε s T ν x₁
    let μ := P.comap (Subtype.val : D → Ω)
    ∃ (Z : Ω → PositiveProfile) (A : ℝ × Ω → ℝ),
      IsMollifiedPartitionC1Version S b φ ε s T ν Z ∧
      IsPolymerShiftInsertionVersion S b φ ε s T ν c A ∧
      (∀ ω, Integrable (fun x => deriv f.1 x * A (x, ω))) ∧
      let L := fun ω : D => pathWeight S b φ ε s T X₁ ω.1 /
        (mollifiedPartition S b φ ε s T ν x₁ ω.1).toReal
      let Q := fun ω : D => F (slopePairing f (Z ω.1)) * L ω
      let dQ := fun ω : D =>
        (deriv F (slopePairing f (Z ω.1)) *
          (-(∫ x, deriv f.1 x * A (x, ω.1))) +
          F (slopePairing f (Z ω.1)) * (c X₁ - A (x₁, ω.1))) * L ω
      Integrable (fun ω : D => S.W (pathKernelDerivative φ ε s T X₁) ω.1 * Q ω) μ ∧
      Integrable dQ μ ∧
      (∫ ω : D, S.W (pathKernelDerivative φ ε s T X₁) ω.1 * Q ω ∂μ) =
        ∫ ω : D, dQ ω ∂μ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.forcing_frozen_path_ibp_provider P S b φ ε hε s T hT ν f F hF x₁ X₁ hX₁
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
