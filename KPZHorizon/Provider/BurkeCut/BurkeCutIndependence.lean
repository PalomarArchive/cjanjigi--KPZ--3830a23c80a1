module

public import KPZHorizon.Inputs.BurkeCut

@[expose] public section

/-!
Provider for H `thm:ocy`, cut clause, with KH-E56 and KH-E57.
-/

open MeasureTheory ProbabilityTheory PathLaws.Queues PathLaws

universe u

namespace KPZHorizon

/-- H `thm:ocy`, KH-E56–57: at every deterministic cut the reanchored past
output increments are independent of the future workload path. -/
theorem burke_cut_independence_provider
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (β : PositiveTemperature) (a b : ℝ) (hab : a < b)
    (B Y : Ω → PinnedPath)
    (hB : is_two_sided_brownian_with_drift (fun ω => (B ω).1) P 1 a)
    (hY : is_two_sided_brownian_with_drift (fun ω => (Y ω).1) P 1 b)
    (hInd : IndepFun B Y P) :
    ∃ (R D : Ω → PinnedPath) (Q : Ω → C(ℝ, ℝ)),
      (AEMeasurable R P ∧ AEMeasurable D P ∧ AEMeasurable Q P) ∧
      (∀ᵐ ω ∂P,
        is_r β (B ω) (Y ω) (R ω) ∧ is_d β (B ω) (Y ω) (D ω) ∧
          is_q β (B ω) (Y ω) (Q ω)) ∧
      ∀ y : ℝ, Indep (pastOutputIncrementSigma R D y) (futureWorkloadSigma Q y) P :=
  BurkeCut.cut_independence P β a b hab B Y hB hY hInd

end KPZHorizon
