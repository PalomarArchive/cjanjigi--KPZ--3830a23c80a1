module

public import KPZInvariance.IBP.InitialSlopeAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

/-- Guarded and unguarded almost-sure agreement with the positive finite
partition are equivalent; [BI-3.1a], [BI-5.2]. The deputy/main reconciliation
and unanimous K5 v2 statement-panel freeze of 2026-12-10 retain this
equivalence. The almost-sure domain membership supplies the reverse guard. -/
theorem isMollifiedPartitionC1Version_iff_dependentForm {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι] {P : Measure Ω} (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) (Z : Ω → PositiveProfile) :
    IsMollifiedPartitionC1Version S b φ ε s T ν Z ↔
      (Measurable Z ∧ (∀ ω, ContDiff ℝ 1 (Z ω).1) ∧
        ∀ x, ∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x ∧
          ∀ _hω : ω ∈ polymerDomain S b φ ε s T ν x,
            (Z ω).1 x = (mollifiedPartition S b φ ε s T ν x ω).toReal) := by
  constructor
  · -- Pointwise agreement also holds under an additional domain guard.
    rintro ⟨mZ, hC1, hZ⟩
    refine ⟨mZ, hC1, fun x => ?_⟩
    exact (hZ x).mono fun _ hω => ⟨hω.1, fun _ => hω.2⟩
  · -- Use the domain membership on the same almost-sure event.
    rintro ⟨mZ, hC1, hZ⟩
    refine ⟨mZ, hC1, fun x => ?_⟩
    exact (hZ x).mono fun _ hω => ⟨hω.1, hω.2 hω.1⟩

end KPZInvariance
