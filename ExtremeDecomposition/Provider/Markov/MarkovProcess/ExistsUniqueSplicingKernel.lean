module

public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsSplicingKernel
public import ExtremeDecomposition.Provider.Markov.MarkovProcess.ExistsUniqueFutureLawKernel
public import Mathlib.Probability.Kernel.Composition.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal ProbabilityTheory

namespace ExtremeDecomposition

/-- Dynkin §9.1, (9.3): sampling the future law at the current state and
retaining the old past defines a unique probability kernel on paths. -/
theorem existsUnique_splicingKernel_provider {S : Type*} [LinearOrder S] [Countable S]
    {E : S → Type*} [∀ s, MeasurableSpace (E s)] [∀ s, StandardBorelSpace (E s)]
    (p : TransitionKernels E) (hp : IsMarkovTransitionFunction p) (s : S) :
    ∃! pi : MarkovKernel (ProcessPath E), IsSplicingKernel p s pi := by
  -- Evaluate the measurable future kernel from (9.2) at the current state.
  obtain ⟨Q, hQ, _⟩ := existsUnique_futureLawKernel_provider p hp s
  let : IsMarkovKernel Q.val := Q.property
  let K : Kernel (ProcessPath E) (FuturePath E s) :=
    Q.val.comap (fun ω => ω s) (measurable_pi_apply s)
  -- Each coordinate of the splice is either a future coordinate or an old one.
  have hsplice : Measurable (fun z : ProcessPath E × FuturePath E s =>
      spliceFuture s z.1 z.2) := by
    apply Measurable.of_eval
    intro t
    by_cases h : s < t
    · simp only [spliceFuture, dite_eq_left h]
      exact (measurable_pi_apply (⟨t, h⟩ : Ioi s)).comp measurable_snd
    · simp only [spliceFuture, dite_eq_right h]
      exact (measurable_pi_apply t).comp measurable_fst
  -- Pair the deterministic old path with the sampled future and splice them.
  let pi : MarkovKernel (ProcessPath E) :=
    ⟨(Kernel.id ×ₖ K).map (fun z => spliceFuture s z.1 z.2),
      Kernel.IsMarkovKernel.map _ hsplice⟩
  have hrow (ω : ProcessPath E) :
      pi.val ω = (Q.val (ω s)).map (spliceFuture s ω) := by
    change ((Kernel.id ×ₖ K).map (fun z => spliceFuture s z.1 z.2)) ω = _
    rw [Kernel.map_apply _ hsplice, Kernel.prod_apply, Kernel.id_apply,
      Measure.dirac_prod, Measure.map_map hsplice measurable_prodMk_left]
    rfl
  have hpi : IsSplicingKernel p s pi := by
    intro ω
    exact ⟨⟨Q.val (ω s), Q.property.isProbabilityMeasure (ω s)⟩, hQ (ω s), hrow ω⟩
  refine ⟨pi, hpi, ?_⟩
  intro R hR
  -- The unique future law fixes every row of any kernel satisfying (9.3).
  apply Subtype.ext
  ext ω : 1
  obtain ⟨μ, hμ, hRrow⟩ := hR ω
  have hfuture : μ = ⟨Q.val (ω s), Q.property.isProbabilityMeasure (ω s)⟩ :=
    (existsUnique_futureLaw_provider p hp s (ω s)).unique hμ (hQ (ω s))
  rw [hRrow, hfuture, hrow]
  rfl

end ExtremeDecomposition

end
