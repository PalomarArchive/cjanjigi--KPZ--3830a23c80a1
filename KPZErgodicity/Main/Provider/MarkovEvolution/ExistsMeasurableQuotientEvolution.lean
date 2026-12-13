module

public import KPZErgodicity.Frozen.Main.MarkovEvolution.QuotientEvolution
public import KPZErgodicity.Frozen.Main.StateSpaces.CemeteryClass
public import KPZErgodicity.Main.Provider.MarkovEvolution.QuotientEvolutionExistsUnique
public import KPZErgodicity.Main.Provider.MarkovEvolution.CompactMassExplosionAbsorbing
public import KPZErgodicity.Main.State.QuotientReadouts
public import KPZErgodicity.Main.State.MeasurableRadonState
public import KPZErgodicity.Main.State.VagueMeasureEvaluation
public import KPZErgodicity.Main.Evolution.SheEvolutionMeasurableKernel
public import KPZErgodicity.Main.Evolution.SheEvolutionFullSupport

/-! The measurable Radon quotient action in `Sst`, with the identity and
composition laws of `eq:Solsco` and `cocycle`, using KE5 and KE56. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Set
open scoped ENNReal

private theorem measurable_radonEvolution
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (st : ForwardTimes) :
    Measurable (fun p : Ω × AppendixD.Radon => radonEvolution (M.green p.1) st p.2) := by
  let : TopologicalSpace AppendixD.PositiveRadonMeasure := AppendixD.vagueTopology
  let : MeasurableSpace AppendixD.PositiveRadonMeasure := borel AppendixD.PositiveRadonMeasure
  let : BorelSpace AppendixD.PositiveRadonMeasure := ⟨rfl⟩
  let : TopologicalSpace AppendixD.FullSupportMeasure := AppendixD.fullSupportTopology
  let : MeasurableSpace AppendixD.FullSupportMeasure := borel AppendixD.FullSupportMeasure
  let : BorelSpace AppendixD.FullSupportMeasure := ⟨rfl⟩
  -- Forget the full-support and compact-finiteness certificates measurably.
  have hval : Continuous (Subtype.val : AppendixD.FullSupportMeasure →
      AppendixD.PositiveRadonMeasure) := continuous_induced_dom
  have hmeasure : Measurable (fun μ : AppendixD.FullSupportMeasure => μ.1.1) :=
    AppendixD.measurable_positiveRadon_to_measure.comp hval.measurable
  have hleft : Measurable (fun p : Ω × AppendixD.FullSupportMeasure =>
      radonEvolution (M.green p.1) st (Sum.inl p.2)) := by
    exact measurable_radonState.comp
      (measurable_sheEvolution_of_measurable_measure (M.rnField.1.comp measurable_fst)
        (hmeasure.comp measurable_snd) (fun p => p.2.1.2) st.1.1 st.1.2 st.2)
  have hright : Measurable (fun p : Ω × Unit =>
      radonEvolution (M.green p.1) st (Sum.inr p.2)) := measurable_const
  -- Closed branch embeddings retain the frozen Radon Borel sigma field.
  have hinl : MeasurableEmbedding (Sum.inl : AppendixD.FullSupportMeasure →
      AppendixD.Radon) := Topology.IsClosedEmbedding.inl.measurableEmbedding
  have hinr : MeasurableEmbedding (Sum.inr : Unit → AppendixD.Radon) :=
    Topology.IsClosedEmbedding.inr.measurableEmbedding
  have hcover : univ ⊆
      range (Prod.map (id : Ω → Ω) (Sum.inl : AppendixD.FullSupportMeasure → AppendixD.Radon)) ∪
      range (Prod.map (id : Ω → Ω) (Sum.inr : Unit → AppendixD.Radon)) := by
    rintro ⟨ω, μ | u⟩ _
    · exact Or.inl ⟨(ω, μ), rfl⟩
    · exact Or.inr ⟨(ω, u), rfl⟩
  exact Measurable.of_union_range_cover (MeasurableEmbedding.id.prodMap hinl)
    (MeasurableEmbedding.id.prodMap hinr) hcover hleft hright

private theorem radonEvolution_equal_time (z : GreensCDRP.NormalizedGreenFunction)
    (s : ℝ) (f : AppendixD.Radon) :
    radonEvolution z ⟨(s, s), le_rfl⟩ f = f := by
  classical
  cases f with
  | inl μ =>
    -- The initial measure branch is the original measure with identical certificates.
    change radonState (sheEvolution z s s le_rfl μ.1.1) = Sum.inl μ
    simp only [sheEvolution, GreensCDRP.initialMeasureEvolution, lt_self_iff_false, dite_false]
    rw [radonState, dite_eq_left (show IsFiniteMeasureOnCompacts μ.1.1 ∧
      μ.1.1.support = univ from ⟨μ.1.2, μ.2⟩)]
  | inr u =>
    cases u
    rfl

/-- `Sst`, `eq:Solsco`, `cocycle`: the full Radon quotient evolution has a
measurable realization, fixes the cemetery, and composes on one full event. -/
theorem exists_measurable_quotient_evolution_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω) :
    ∃ S : QuotientEvolution Ω,
      (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) ∧
      (∀ ω s q, S ω ⟨(s, s), le_rfl⟩ q = q) ∧
      (∀ ω st, S ω st cemeteryClass = cemeteryClass) ∧
      (∀ᵐ ω ∂M.probability, ∀ (r s t : ℝ) (hrs : r ≤ s) (hst : s ≤ t)
        (q : AppendixD.RadonQuotient),
        S ω ⟨(s, t), hst⟩ (S ω ⟨(r, s), hrs⟩ q) =
          S ω ⟨(r, t), hrs.trans hst⟩ q) := by
  classical
  -- Choose a Borel representative once, and apply the actual Radon action.
  obtain ⟨σ, hσ, hsection⟩ := exists_borel_radon_section_provider
  let S : QuotientEvolution Ω := fun ω st q =>
    AppendixD.quotientProjection (radonEvolution (M.green ω) st (σ q))
  have hgraph : ∀ ω st q q',
      is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q' := by
    intro ω st q q'
    obtain ⟨T, hT, _⟩ := quotient_evolution_existsUnique_provider (M.green ω)
    have hvalue : T st q = S ω st q :=
      (hT st q (S ω st q)).mp ⟨σ q, hsection q, rfl⟩
    rw [hT, hvalue]
  -- The exact graph permits every representative, including evolved measures.
  have hrepresentative (ω : Ω) (st : ForwardTimes) (f : AppendixD.Radon) :
      S ω st (AppendixD.quotientProjection f) =
        AppendixD.quotientProjection (radonEvolution (M.green ω) st f) :=
    (hgraph ω st _ _).mp ⟨f, rfl, rfl⟩
  have hmeasurable (st : ForwardTimes) :
      Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2) := by
    have hp : Continuous AppendixD.quotientProjection := continuous_coinduced_rng
    exact hp.measurable.comp ((measurable_radonEvolution M st).comp
      (measurable_fst.prodMk (hσ.comp measurable_snd)))
  -- Initial evolution and cemetery absorption hold at every sample.
  have hinitial (ω : Ω) (s : ℝ) (q : AppendixD.RadonQuotient) :
      S ω ⟨(s, s), le_rfl⟩ q = q := by
    refine Quotient.inductionOn q (fun f => ?_)
    change S ω ⟨(s, s), le_rfl⟩ (AppendixD.quotientProjection f) =
      AppendixD.quotientProjection f
    rw [hrepresentative ω ⟨(s, s), le_rfl⟩ f, radonEvolution_equal_time]
  have hcemetery (ω : Ω) (st : ForwardTimes) :
      S ω st cemeteryClass = cemeteryClass :=
    hrepresentative ω st AppendixD.cemetery
  refine ⟨S, hgraph, hmeasurable, hinitial, hcemetery, ?_⟩
  let := M.isProbability
  -- Intersect the three common events before choosing times or initial data.
  filter_upwards [she_evolution_cocycle_provider M.probability M.noise M.whiteNoise
    M.green M.rnField, she_evolution_full_support_ae M,
    compact_mass_explosion_absorbing_provider M] with ω hcomposition hsupport habsorbing
  intro r s t hrs hst q
  by_cases hrsEq : r = s
  · subst s
    rw [hinitial]
  by_cases hstEq : s = t
  · subst t
    rw [hinitial]
  have hrsStrict : r < s := lt_of_le_of_ne hrs hrsEq
  have hstStrict : s < t := lt_of_le_of_ne hst hstEq
  -- Prove composition for actual Radon representatives first.
  have hactual (f : AppendixD.Radon) :
      radonEvolution (M.green ω) ⟨(s, t), hst⟩
          (radonEvolution (M.green ω) ⟨(r, s), hrs⟩ f) =
        radonEvolution (M.green ω) ⟨(r, t), hrs.trans hst⟩ f := by
    cases f with
    | inr _ => rfl
    | inl μ =>
      let ν := sheEvolution (M.green ω) s r hrs μ.1.1
      have hνsupport : ν.support = univ := hsupport μ r s hrsStrict
      by_cases hfinite : IsFiniteMeasureOnCompacts ν
      · -- A finite intermediate measure is the full-support representative itself.
        have hstate : radonState ν = Sum.inl ⟨⟨ν, hfinite⟩, hνsupport⟩ := by
          exact dite_eq_left ⟨hfinite, hνsupport⟩
        change radonEvolution (M.green ω) ⟨(s, t), hst⟩ (radonState ν) = _
        rw [hstate]
        change radonState (sheEvolution (M.green ω) t s hst ν) =
          radonState (sheEvolution (M.green ω) t r (hrs.trans hst) μ.1.1)
        let : IsFiniteMeasureOnCompacts μ.1.1 := μ.1.2
        exact congrArg radonState (hcomposition μ.1.1 r s t hrs hst)
      · -- Failure of compact finiteness supplies a compact interval of infinite mass.
        have hbad : ¬ ∀ n : ℕ, ν (Icc (-(n : ℝ)) n) < ∞ :=
          mt (isFiniteMeasureOnCompacts_iff_Icc_nat ν).mpr hfinite
        obtain ⟨n, hn⟩ := not_forall.mp hbad
        have hmass : ν (Icc (-(n : ℝ)) n) = ⊤ := eq_top_iff.mpr (not_lt.mp hn)
        obtain ⟨hfirst, hdirect⟩ := habsorbing μ r s t hrsStrict hstStrict
          ⟨Icc (-(n : ℝ)) n, isCompact_Icc, hmass⟩
        rw [hfirst, hdirect]
        rfl
  -- Transfer composition to every class using its representative graph identity.
  refine Quotient.inductionOn q (fun f => ?_)
  change S ω ⟨(s, t), hst⟩ (S ω ⟨(r, s), hrs⟩ (AppendixD.quotientProjection f)) =
    S ω ⟨(r, t), hrs.trans hst⟩ (AppendixD.quotientProjection f)
  rw [hrepresentative ω ⟨(r, s), hrs⟩ f,
    hrepresentative ω ⟨(s, t), hst⟩ (radonEvolution (M.green ω) ⟨(r, s), hrs⟩ f),
    hrepresentative ω ⟨(r, t), hrs.trans hst⟩ f, hactual]

end KPZErgodicity

end
