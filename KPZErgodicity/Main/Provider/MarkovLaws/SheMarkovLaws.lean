module

public import KPZErgodicity.Main.Markov.QuotientPathMarkov
public import KPZErgodicity.Main.Markov.NonexplosiveQuotientPath
public import KPZErgodicity.Main.Markov.ContinuousSlicePath

/-! The SHE Markov laws and continuous path laws of `SHE-kernel`, `lm:SHE-MC`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-- `SHE-kernel`, `lm:SHE-MC`: one quotient evolution and transition semigroup
give the SHE Markov laws and continuous path laws for nonexplosive and continuous
initial classes. -/
theorem she_markov_laws_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω) :
    ∃ S : QuotientEvolution Ω,
      (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) ∧
      ∃ π : ℝ≥0 → Kernel AppendixD.RadonQuotient AppendixD.RadonQuotient,
        (∀ t, IsMarkovKernel (π t)) ∧
        (∀ st q, quotientTransitionLaw M.probability S st q =
          π ⟨st.1.2 - st.1.1, sub_nonneg.mpr st.2⟩ q) ∧
        (∀ (s : ℝ) (t : Set.Ici s) (f : AppendixCExtension.State),
          π ⟨t.1 - s, sub_nonneg.mpr t.2⟩ (continuousStateClass f) =
            Measure.map continuousStateClass (AppendixCExtension.sheKernel M s t f)) ∧
        (∀ st q Φ, AppendixCExtension.IsBoundedBorelTest Φ →
          Integrable Φ (π ⟨st.1.2 - st.1.1, sub_nonneg.mpr st.2⟩ q) ∧
          Integrable (fun ω => Φ (S ω st q)) M.probability ∧
          (∫ q', Φ q' ∂π ⟨st.1.2 - st.1.1, sub_nonneg.mpr st.2⟩ q) =
            ∫ ω, Φ (S ω st q) ∂M.probability) ∧

        π 0 = Kernel.id ∧
        (∀ u v, π (u + v) = Kernel.comp (π v) (π u)) ∧

        (∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
          is_quotient_markov_law ν π (quotientPathLaw M.probability ν S)) ∧

        (∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
          ν nonexplosiveClasses = 1 →
          ∃ Q : Measure C(ℝ≥0, AppendixD.RadonQuotient),
            IsProbabilityMeasure Q ∧
            Measure.map (fun p : C(ℝ≥0, AppendixD.RadonQuotient) =>
              fun t => p t) Q = quotientPathLaw M.probability ν S) ∧

        (∀ ν : Measure AppendixD.RadonQuotient, IsProbabilityMeasure ν →
          ν continuousClasses = 1 →
          ∃ Q : Measure C(ℝ≥0, AppendixCExtension.State),
            IsProbabilityMeasure Q ∧
            Measure.map (fun p : C(ℝ≥0, AppendixCExtension.State) =>
              fun t => continuousStateClass (p t)) Q =
                quotientPathLaw M.probability ν S) := by
  -- Retain the same evolution, semigroup and Markov clauses from the accepted result.
  obtain ⟨S, hgraph, hmeas, _, _, _, π, hkernel, hlaw, hslice, htest,
    hzero, hcomp, hpath⟩ :=
    exists_quotient_transition_semigroup_with_path_markov_law M
  refine ⟨S, hgraph, hmeas, π, hkernel, hlaw, hslice, htest, hzero, hcomp, hpath, ?_, ?_⟩
  · -- The same evolution has continuous quotient paths for nonexplosive initial laws.
    exact exists_nonexplosive_quotient_path_law M S hgraph hmeas
  · -- Continuous initial classes lift to continuous physical state paths.
    exact exists_continuous_state_path_law M S hgraph hmeas

end KPZErgodicity

end
