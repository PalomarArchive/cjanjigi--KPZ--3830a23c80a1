-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixD.Cemetery
public import KPZErgodicity.Frozen.AppendixD.RadonQuotientTopology
public import KPZErgodicity.Frozen.AppendixD.AllRadonQuotient
public import KPZErgodicity.Frozen.AppendixD.AllQuotientProjection
public import KPZErgodicity.Frozen.AppendixD.ZeroRadon
public import KPZErgodicity.Frozen.AppendixD.PositiveContinuousDensityClass
public import KPZErgodicity.Frozen.AppendixC.Extension.Normalize
public import KPZErgodicity.Frozen.AppendixC.Extension.Density
public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Topology.CKPZ.ExpLog
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import KPZErgodicity.Frozen.AppendixC.Extension.Sols
public import KPZErgodicity.Frozen.AppendixC.Extension.SheKernel
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.InitialMeasureEvolution
public import Mathlib.MeasureTheory.Measure.WithDensity
public import KPZErgodicity.Frozen.AppendixC.Extension.IsBoundedBorelTest
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import KPZErgodicity.Frozen.Main.StateSpaces.NonexplosiveClasses
public import KPZErgodicity.Frozen.Main.StateSpaces.ContinuousStateClass
public import KPZErgodicity.Frozen.Main.StateSpaces.ContinuousClasses
public import KPZErgodicity.Frozen.Main.MarkovEvolution.IsQuotientEvolution
public import KPZErgodicity.Frozen.Main.MarkovEvolution.QuotientEvolution
public import KPZErgodicity.Frozen.Main.MarkovEvolution.QuotientTransitionLaw
public import KPZErgodicity.Frozen.Main.MarkovEvolution.QuotientPathLaw
public import KPZErgodicity.Frozen.Main.MarkovLaws.IsQuotientMarkovLaw
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadonQuotient
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceRadon
public import KPZErgodicity.Frozen.Main.StateSpaces.InstTopologicalSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstMeasurableSpaceHeightProfile
public import KPZErgodicity.Frozen.Main.StateSpaces.InstBorelSpaceHeightProfile
public import KPZErgodicity.Main.Provider.MarkovLaws.SheMarkovLaws

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

theorem she_markov_laws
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
                quotientPathLaw M.probability ν S) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.she_markov_laws_provider M
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
