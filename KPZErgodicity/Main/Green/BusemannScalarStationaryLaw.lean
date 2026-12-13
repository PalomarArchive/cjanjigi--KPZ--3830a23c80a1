module

public import KPZErgodicity.Main.Green.BusemannScalarForwardLaw
public import KPZErgodicity.Main.Provider.StationaryTuple.BusemannTupleStationaryTotallyErgodic
public import KPZErgodicity.Main.Green.StationaryStatePath
public import KPZErgodicity.Main.Green.BrownianStateInvariance
public import KPZErgodicity.Frozen.Main.StationaryScalar.BrownianClassLaw

@[expose] public section

namespace KPZErgodicity

open MeasureTheory AppendixCExtension
open scoped NNReal

/-- `busemann_scalar_forward_path_law` and
`busemann_tuple_stationary_totally_ergodic_provider` give the scalar stationary
law of the supplied original-noise process (thm:unique.i). -/
theorem busemann_scalar_stationary_law
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (A : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (lam : ℝ) :
    MeasurableSet (brownianProfileDomain lam) ∧ Q (brownianProfileDomain lam) = 1 ∧
    IsProbabilityMeasure (brownianStateLaw Q lam) ∧
    is_invariant_initial M (brownianStateLaw Q lam) ∧
    ∃ S : QuotientEvolution Ω,
      (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) ∧
    let R := Measure.map (fun p : ℝ → Fin 1 → State => fun t : ℝ => p t 0)
      (busemannTuplePathLaw P.1 B (fun _ : Fin 1 => lam))
    IsProbabilityMeasure R ∧
      Measure.map (fun p => p 0) R = brownianStateLaw Q lam ∧
      Measure.map (fun p : ℝ → State => fun t : Set.Ici (0 : ℝ) => p t) R =
        forwardStateLaw M (brownianStateLaw Q lam) ∧
      Measure.map (fun p : ℝ → State => fun t : ℝ≥0 => continuousStateClass (p t)) R =
        quotientPathLaw M.probability (brownianClassLaw Q lam) S ∧
      (∀ u : ℝ, MeasurePreserving (stateShift u) R R) ∧
      ∀ u : ℝ, u ≠ 0 → Ergodic (stateShift u) R := by
  let L : Fin 1 → ℝ := fun _ => lam
  let T := busemannTuplePathLaw P.1 B L
  let F : (ℝ → Fin 1 → State) → ℝ → State := fun p t => p t 0
  let R := Measure.map F T
  have hF : Measurable F := Measurable.of_eval fun t =>
    (measurable_pi_apply 0).comp (measurable_pi_apply t)
  have ht := busemann_tuple_stationary_totally_ergodic_provider ι P W hW hrecall Z hZ B hB 1 L
  let : IsProbabilityMeasure T := ht.2.2.2.1
  let : IsProbabilityMeasure R := (Measure.isProbabilityMeasure_map_iff hF.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure (brownianStateLaw Q lam) := brownian_state_law_probability Q hQ lam
  let V : (ℝ → State) → (Set.Ici (0 : ℝ) → State) := fun p t => p t
  have hV : Measurable V := Measurable.of_eval fun t => measurable_pi_apply (t : ℝ)
  -- Restrict the literal projection and invoke the forward law on the target model.
  have hf : Measure.map V R = forwardStateLaw M (brownianStateLaw Q lam) := by
    rw [show R = Measure.map F T from rfl, Measure.map_map hV hF]
    exact busemann_scalar_forward_path_law ι U A P W hW hrecall Z hZ B hB Q hQ M lam
  -- Equivariance of the singleton projection transfers each time shift.
  have hs (u : ℝ) : MeasurePreserving (stateShift u) R R := by
    have hm : Measurable (stateShift u) := Measurable.of_eval fun t => measurable_pi_apply (t + u)
    refine ⟨hm, ?_⟩
    rw [show R = Measure.map F T from rfl, Measure.map_map hm hF]
    have hc : stateShift u ∘ F = F ∘ tupleTimeShift u := by funext p t; rfl
    rw [hc, ← Measure.map_map hF (ht.2.2.2.2.2.1 u).measurable,
      (ht.2.2.2.2.2.1 u).map_eq]
  -- The same measurable factor transfers nonzero-shift ergodicity.
  have he (u : ℝ) (hu : u ≠ 0) : Ergodic (stateShift u) R := by
    have hm : Measurable (stateShift u) := Measurable.of_eval fun t => measurable_pi_apply (t + u)
    apply ErgodicTheory.ergodic_ae_factor T (tupleTimeShift u) (stateShift u) F
      (ht.2.2.2.2.2.2.1 u hu) hm hF
    exact Filter.Eventually.of_forall (fun _ => rfl)
  -- Evaluation at zero of the forward solution is its independent initial state.
  let := (sample_probability_provider M).2.1
  have hsol : Measurable (fun z : Sample M × State => fun t : Set.Ici (0 : ℝ) =>
      sols M 0 t z.1 z.2) := Measurable.of_eval (((readouts_measurable_provider M).1 0).2)
  have hi : Measure.map (fun p : ℝ → State => p 0) R = brownianStateLaw Q lam := by
    have h := congrArg (Measure.map (fun p : Set.Ici (0 : ℝ) → State => p ⟨0, le_rfl⟩)) hf
    rw [Measure.map_map (measurable_pi_apply _) hV, forwardStateLaw,
      Measure.map_map (measurable_pi_apply _) hsol] at h
    have hx : (fun z : Sample M × State => sols M 0 ⟨0, le_rfl⟩ z.1 z.2) = Prod.snd := by
      funext z; exact sols_initial M 0 z.1 z.2
    change Measure.map (fun p : ℝ → State => p 0) R =
      Measure.map (fun z : Sample M × State => sols M 0 ⟨0, le_rfl⟩ z.1 z.2) _ at h
    rw [hx, measurePreserving_snd.map_eq] at h
    exact h
  -- Stationarity identifies every nonnegative solution marginal with time zero.
  have hinv : is_invariant_initial M (brownianStateLaw Q lam) := by
    intro t ht
    have hshift := congrArg (Measure.map (fun p : ℝ → State => p 0)) (hs t).map_eq
    rw [Measure.map_map (measurable_pi_apply 0) (hs t).measurable] at hshift
    have hmarg := congrArg (Measure.map (fun p : Set.Ici (0 : ℝ) → State => p ⟨t, ht⟩)) hf
    rw [Measure.map_map (measurable_pi_apply _) hV, forwardStateLaw,
      Measure.map_map (measurable_pi_apply _) hsol] at hmarg
    change Measure.map (fun p : ℝ → State => p t) R =
      Measure.map (fun z : Sample M × State => sols M 0 ⟨t, ht⟩ z.1 z.2) _ at hmarg
    have hshift' : Measure.map (fun p : ℝ → State => p t) R =
        Measure.map (fun p : ℝ → State => p 0) R := by
      simpa only [Function.comp_def, stateShift, zero_add] using hshift
    exact hmarg.symm.trans (hshift'.trans hi)
  -- The measurable quotient evolution agrees with each regular solution class.
  obtain ⟨S, hg, hm, _⟩ := exists_measurable_quotient_evolution_provider M
  have hc : Measurable continuousStateClass := continuous_continuousStateClass.measurable
  let b : Sample M × State → Ω × AppendixD.RadonQuotient := Prod.map Subtype.val continuousStateClass
  have hb : Measurable b := measurable_subtype_coe.prodMap hc
  have htransport : Measure.map b ((sampleProbability M).prod (brownianStateLaw Q lam)) =
      M.probability.prod ((brownianStateLaw Q lam).map continuousStateClass) := by
    rw [← Measure.map_prod_map _ _ measurable_subtype_coe hc,
      (sample_probability_provider M).2.2.1]
  let D : Ω × AppendixD.RadonQuotient → (ℝ≥0 → AppendixD.RadonQuotient) :=
    fun z t => S z.1 ⟨(0, t), t.2⟩ z.2
  have hD : Measurable D := Measurable.of_eval fun t => hm ⟨(0, t), t.2⟩
  let C : (Set.Ici (0 : ℝ) → State) → (ℝ≥0 → AppendixD.RadonQuotient) :=
    fun p t => continuousStateClass (p ⟨t, t.2⟩)
  have hC : Measurable C := Measurable.of_eval fun t => hc.comp (measurable_pi_apply _)
  have hpoint : C ∘ (fun z : Sample M × State => fun t => sols M 0 t z.1 z.2) = D ∘ b := by
    funext z t
    exact ((hg z.1.1 ⟨(0, t), t.2⟩ (continuousStateClass z.2) _).mp
      ((continuous_slice_evolution_provider M z.1 0 ⟨t, t.2⟩ z.2 _).mpr rfl)).symm
  have hquot : Measure.map (fun p : ℝ → State => fun t : ℝ≥0 =>
      continuousStateClass (p t)) R = quotientPathLaw M.probability (brownianClassLaw Q lam) S := by
    change Measure.map (C ∘ V) R = Measure.map D _
    rw [← Measure.map_map hC hV, hf, forwardStateLaw,
      Measure.map_map hC hsol, hpoint, ← Measure.map_map hD hb, htransport]
    rfl
  exact ⟨measurableSet_brownian_profile_domain lam,
    brownian_profile_domain_measure_one Q hQ lam, inferInstance,
    hinv,
    S, hg, hm, inferInstance, hi, hf, hquot, hs, he⟩

end KPZErgodicity

end
