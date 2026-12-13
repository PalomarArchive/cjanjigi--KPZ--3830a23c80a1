module

public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import KPZHorizon.Frozen.FiniteLaw.IsNu
public import KPZHorizon.Frozen.QueueChain.IsStandardDriverLaw
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import KPZHorizon.CanonicalNoise.Inputs

/-!
Reserved provider for `KPZHorizon.exists_completed_horizon_model` in
`KPZHorizon/Frozen/CanonicalNoise/ExistsCompletedHorizonModel.lean` (sec:notation, sec:prob-space, sec:WNsetting).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory HermiteSobolev PathLaws PathLaws.Queues
open scoped NNReal

namespace KPZHorizon

/-- Horizon stochastic inputs exist unconditionally on a canonical completed
whole product (Brownian tools, multiline invariance; sec:prob-space). -/
theorem exists_completed_horizon_model_provider :
    ∃ (ι : Inclusion) (μ : CanonicalMeasure ι) (Q : Measure (ℕ → C(ℝ, ℝ))),
      IsProbabilityMeasure Q ∧
      iIndepFun (fun n (b : ℕ → C(ℝ, ℝ)) => b n) Q ∧
      (∀ n : ℕ, IsTwoSidedBrownianReal (fun b : ℕ → C(ℝ, ℝ) => b n) Q) ∧
      (let P₀ := μ.val.prod Q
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
             (fun ω : HDual × (ℕ → C(ℝ, ℝ)) => ω.1) P) :=
  exists_completed_horizon_model_aux

end KPZHorizon

end
