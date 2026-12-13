module

public import KPZInvariance.Frozen.BI.K14aMollifiedExpansion.InitialChronologicalKernelSpace
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace KPZInvariance

def IsInitialChaosAction {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : Ω → C(ℝ, ℝ))
    (I : (n : ℕ) →
      Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (J : (n : ℕ) → initialChronologicalKernelSpace P B n →L[ℝ] Lp ℝ 2 P) : Prop :=
  ∀ (n : ℕ)
    (a : lpMeas ℝ ℝ (MeasurableSpace.comap B inferInstance) 2 P)
    (g : Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)))
    (_hg : ∀ᵐ z : Fin n → ℝ × ℝ ∂volume,
      ¬ StrictMono (fun i => (z i).1) → g z = 0)
    (K : initialChronologicalKernelSpace P B n),
    ((K.1 : Ω → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) =ᵐ[P]
      fun ω => (a.1 : Ω → ℝ) ω • g) →
    (J n K : Ω → ℝ) =ᵐ[P] fun ω => (a.1 : Ω → ℝ) ω * (I n g : Ω → ℝ) ω

end KPZInvariance

end
