module

public import PathLaws.Polymer.StationaryOCY.BurkeFull.QueueProductLaw
public import PathLaws.Polymer.StationaryOneLevel.BrownianModelLaw
public import PathLaws.KH.Provider.StationaryOCYBurke.TwoOutputLawZhangOfFull

@[expose] public section

/-! Proof provider for `PathLaws.StationaryOCY.queue_product_law_of_full`, the frozen anchor
`PathLaws/Frozen/KH/StationaryOCYBurke/QueueProductLawOfFull.lean`. Source: Reflection, common drift addition, and scaling of the Z two-output law give exactly the product-law input used by H, `thm:ocy`, first clause. The queue graphs include all domain and integral guards. -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

/-- Reflection, common drift addition, and scaling of the Z two-output law give exactly the product-law input used by H, `thm:ocy`, first clause. The queue graphs include all domain and integral guards. -/
theorem queue_product_law_of_full_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (β : Queues.PositiveTemperature) (a b : ℝ) (hab : a < b)
    (B Y : Ω → Queues.PinnedPath)
    (hB : is_two_sided_brownian_with_drift (fun ω => (B ω).val) P 1 a)
    (hY : is_two_sided_brownian_with_drift (fun ω => (Y ω).val) P 1 b)
    (hind : IndepFun B Y P) :
    ∃ R D : Ω → Queues.PinnedPath,
      (∀ᵐ ω ∂P, Queues.is_r β (B ω) (Y ω) (R ω) ∧ Queues.is_d β (B ω) (Y ω) (D ω)) ∧
      IdentDistrib (fun ω => (R ω, D ω)) (fun ω => (B ω, Y ω)) P P := by
  exact queue_product_law_of_full_of_deps
    StationaryOneLevel.brownian_model_law two_output_law_zhang_of_full_provider
    P β a b hab B Y hB hY hind

end PathLaws.StationaryOCY

end
