module

public import KPZErgodicity.Main.Markov.QuotientChapmanKolmogorov
public import KPZErgodicity.Frozen.AppendixC.Extension.SheKernel
import KPZErgodicity.Frozen.Main.MarkovEvolution.ContinuousSliceEvolution
import KPZErgodicity.Frozen.AppendixC.Extension.SampleProbability
import KPZErgodicity.Frozen.AppendixC.Extension.ReadoutsMeasurable
import KPZErgodicity.Main.State.QuotientReadouts

/-! The continuous-slice law of the quotient transition kernel in `SHE-kernel`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- `Sst`, `SHE-kernel`, `lm:SHE-MC`: the same quotient action and homogeneous
transition semigroup restrict on continuous initial states to the pushforward
of the physical SHE law under the continuous-state embedding. -/
theorem exists_quotient_transition_semigroup_with_continuous_slice
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω) :
    ∃ S : QuotientEvolution Ω,
      (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) ∧
      (∀ ω s q, S ω ⟨(s, s), le_rfl⟩ q = q) ∧
      (∀ ω st, S ω st cemeteryClass = cemeteryClass) ∧
      (∀ᵐ ω ∂M.probability, ∀ (r s t : ℝ) (hrs : r ≤ s) (hst : s ≤ t)
        (q : AppendixD.RadonQuotient),
        S ω ⟨(s, t), hst⟩ (S ω ⟨(r, s), hrs⟩ q) =
          S ω ⟨(r, t), hrs.trans hst⟩ q) ∧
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
        (∀ a b : ℝ≥0, π (a + b) = (π b).comp (π a)) := by
  -- Retain the original witnesses before fixing times or a continuous state.
  obtain ⟨S, hgraph, hmeasurable, hinitial, hcemetery, hcocycle,
    π, hmarkov, hlaw, htest, hzero, hsemigroup⟩ := exists_quotient_transition_semigroup M
  refine ⟨S, hgraph, hmeasurable, hinitial, hcemetery, hcocycle,
    π, hmarkov, hlaw, ?_, htest, hzero, hsemigroup⟩
  intro s t f
  let e := continuousStateClass
  let st : ForwardTimes := ⟨(s, t.1), t.2⟩
  let p : AppendixCExtension.Sample M → Ω := Subtype.val
  -- The original Polish continuous state embeds measurably into the quotient.
  let : PolishSpace AppendixD.RadonQuotient := radon_state_spaces_borel_provider.1
  let : PolishSpace AppendixCExtension.State := AppendixCExtension.normalized_profile_polish.1
  have he : MeasurableEmbedding e :=
    continuous_continuousStateClass.measurableEmbedding injective_continuousStateClass
  have hp : Measurable p := measurable_subtype_coe
  have hprobability : Measure.map p (AppendixCExtension.sampleProbability M) =
      M.probability := (AppendixCExtension.sample_probability M).2.2.1
  -- Restrict the two jointly measurable readouts to the fixed times and state.
  let a : Ω → AppendixD.RadonQuotient := fun ω => S ω st (e f)
  let u : AppendixCExtension.Sample M → AppendixCExtension.State :=
    fun ω => AppendixCExtension.sols M s t ω f
  have ha : Measurable a :=
    (hmeasurable st).comp (measurable_id.prodMk measurable_const)
  have hu : Measurable u :=
    (((AppendixCExtension.readouts_measurable M).1 s).2 t).of_uncurry_right
  -- The sealed slice equivalence identifies the chosen action on every regular sample.
  have hpointwise : a ∘ p = e ∘ u := by
    funext ω
    exact (hgraph (p ω) st (e f) (e (u ω))).mp
      ((continuous_slice_evolution M ω s t f (e (u ω))).mpr rfl)
  calc
    π ⟨t.1 - s, sub_nonneg.mpr t.2⟩ (continuousStateClass f) =
        Measure.map a M.probability := (hlaw st (e f)).symm
    _ = Measure.map a (Measure.map p (AppendixCExtension.sampleProbability M)) :=
      congrArg (Measure.map a) hprobability.symm
    -- First compose the full-measure subtype inclusion with the quotient action.
    _ = Measure.map (a ∘ p) (AppendixCExtension.sampleProbability M) :=
      Measure.map_map ha hp
    _ = Measure.map (e ∘ u) (AppendixCExtension.sampleProbability M) := by
      rw [hpointwise]
    -- Then separate the continuous-state embedding from the physical readout law.
    _ = Measure.map e (Measure.map u (AppendixCExtension.sampleProbability M)) :=
      (Measure.map_map he.measurable hu).symm
    _ = Measure.map continuousStateClass (AppendixCExtension.sheKernel M s t f) := rfl

end KPZErgodicity

end
