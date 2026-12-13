-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import KPZHorizon.Frozen.FiniteLaw.IsNu
public import KPZHorizon.Frozen.QueueChain.IsStandardDriverLaw
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.NullMeasurable
import KPZHorizon.CanonicalNoise.Provider.ExistsCanonicalProductHorizonInputs

@[expose] public section

open MeasureTheory ProbabilityTheory HermiteSobolev PathLaws PathLaws.Queues
open scoped NNReal

namespace KPZHorizon

theorem exists_canonical_product_horizon_inputs
    (ι : Inclusion) (μ : CanonicalMeasure ι)
    (Q : Measure (ℕ → C(ℝ, ℝ))) [IsProbabilityMeasure Q]
    (hInd : iIndepFun (fun n (b : ℕ → C(ℝ, ℝ)) => b n) Q)
    (hBrownian : ∀ n : ℕ, PathLaws.IsTwoSidedBrownianReal
      (fun b : ℕ → C(ℝ, ℝ) => b n) Q) :
    let P₀ := μ.val.prod Q
    letI : MeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) :=
      inferInstanceAs (MeasurableSpace
        (NullMeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) P₀))
    let P : Measure (HDual × (ℕ → C(ℝ, ℝ))) := P₀.completion
    IsProbabilityMeasure P ∧ P.IsComplete ∧
    ∀ (n : ℕ) (lam : OrderedDrifts n) (a : ℝ),
      ∃ (B : HDual × (ℕ → C(ℝ, ℝ)) → PinnedPath)
        (Y : HDual × (ℕ → C(ℝ, ℝ)) → Fin n → PinnedPath)
        (D : HDual × (ℕ → C(ℝ, ℝ)) → ZeroSlopeDriver),
        Measurable B ∧ Measurable Y ∧ Measurable D ∧
        is_two_sided_brownian_with_drift (fun ω => (B ω).1) P 1 a ∧
        is_nu lam (Measure.map Y P) ∧ HasLaw Y (Measure.map Y P) P ∧
        IndepFun B Y P ∧ IsTwoSidedBrownianReal (fun ω => (D ω).1.1) P ∧
        IndepFun D Y P ∧ is_standard_driver_law (Measure.map D P) ∧
        (∀ i : Fin n,
          is_two_sided_brownian_with_drift (fun ω => (Y ω i).1) P 1 (lam.1 i) ∧
          IndepFun B (fun ω => Y ω i) P) ∧
        IndepFun (fun ω => (B ω, Y ω, D ω))
          (fun ω : HDual × (ℕ → C(ℝ, ℝ)) => ω.1) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.exists_canonical_product_horizon_inputs_provider ι μ Q hInd hBrownian
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
