module

public import KPZErgodicity.Frozen.AppendixE.GraphLaw
public import KPZErgodicity.AppendixE.ConditionalLaws
public import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! Marginals and Dirac conditional laws of the graphs in `lm:attr2`. -/

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

/-- The state marginal of a graph law is the law of the graph (`lm:attr2.iii`). -/
theorem graphLaw_state_marginal
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (𝔓 : Measure Ω) (f : Ω → X) (hf : Measurable f) :
    (graphLaw 𝔓 f hf).map Prod.snd = 𝔓.map f := by
  rw [graphLaw, Measure.map_map measurable_snd (show Measurable (fun ω => (ω, f ω)) from measurable_id.prodMk hf)]
  rfl

/-- The graph's conditional probability is its Dirac mass (`lm:attr2.iii`). -/
theorem is_conditional_law_graphLaw
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (𝔓 : Measure Ω) [IsProbabilityMeasure 𝔓] (f : Ω → X) (hf : Measurable f) :
    is_conditional_law (𝔓 := 𝔓) (graphLaw 𝔓 f hf)
      (fun ω => ⟨Measure.dirac (f ω), inferInstance⟩) := by
  have hm : Measurable (fun ω => (⟨Measure.dirac (f ω), inferInstance⟩ : ProbabilityMeasure X)) :=
    (Measure.measurable_dirac.comp hf).subtype_mk
  have hprod : 𝔓 ⊗ₘ conditionalKernel _ hm = graphLaw 𝔓 f hf := by
    change 𝔓 ⊗ₘ Kernel.deterministic f hf = _
    exact Measure.compProd_deterministic hf
  exact hprod ▸ is_conditional_law_compProd 𝔓 _ hm

end KPZErgodicity.AppendixE
