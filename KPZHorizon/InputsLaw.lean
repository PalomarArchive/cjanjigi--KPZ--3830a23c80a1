module

public import PathLaws.KH.Provider.StationaryOCYBurke.QueueProductLawOfFull
public import PathLaws.KH.Provider.StationaryOCYBurke.ReciprocalExponentialFunctionalGammaOfFull

@[expose] public section

/-!
# Burke input laws

Sources: H `thm:ocy` (first clause), `lem:int_Gamma`; Z `cor:Burke`.
The input laws are the queue and Gamma consequences of full Burke.
-/

open MeasureTheory ProbabilityTheory Topology
open PathLaws PathLaws.Queues

universe u

namespace KPZHorizon

/-- H `lem:int_Gamma`: the reciprocal exponential functional has the stated Gamma law. -/
theorem reciprocal_exponential_functional_gamma_provider
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → C(ℝ, ℝ)) (hB : IsTwoSidedBrownianReal B P)
    (β : PositiveTemperature) (lam : ℝ) (hlam : 0 < lam) :
    ∃ X : Ω → ℝ,
      (∀ᵐ ω ∂P, is_reciprocal_exponential_functional β lam (B ω) (X ω)) ∧
      HasLaw X (gammaMeasure (lam * β.1⁻¹) (β.1 ^ 2)⁻¹) P := by
  exact PathLaws.StationaryOCY.reciprocal_exponential_functional_gamma_of_full_provider
    P B hB β lam hlam

/-- H `thm:ocy` (first clause): the queue outputs preserve the Brownian product law. -/
theorem burke_product_law_provider
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (β : PositiveTemperature) (a b : ℝ) (hab : a < b)
    (B Y : Ω → PinnedPath)
    (hB : is_two_sided_brownian_with_drift (fun ω => (B ω).1) P 1 a)
    (hY : is_two_sided_brownian_with_drift (fun ω => (Y ω).1) P 1 b)
    (hInd : IndepFun B Y P) :
    ∃ R D : Ω → PinnedPath,
      (∀ᵐ ω ∂P, is_r β (B ω) (Y ω) (R ω) ∧ is_d β (B ω) (Y ω) (D ω)) ∧
      IdentDistrib (fun ω => (R ω, D ω)) (fun ω => (B ω, Y ω)) P P := by
  exact PathLaws.StationaryOCY.queue_product_law_of_full_provider
    P β a b hab B Y hB hY hInd

end KPZHorizon
