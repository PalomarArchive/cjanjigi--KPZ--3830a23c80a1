module

public import KPZErgodicity.AppendixC.Provider.Extension.ExistsUniqueExtension
public import KPZErgodicity.Main.Evolution.SHECocycleAux
public import KPZInvariance.StateSpace.Slice
public import KPZErgodicity.Frozen.AppendixC.Extension.StateShift
public import KPZErgodicity.Main.Provider.MarkovEvolution.ContinuousSliceEvolution
public import KPZErgodicity.Main.Provider.MarkovEvolution.ExistsMeasurableQuotientEvolution
public import KPZErgodicity.Frozen.Main.MarkovEvolution.QuotientPathLaw
public import KPZErgodicity.Frozen.AppendixC.Extension.ForwardStateLaw

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory
universe u

/-- The normalized-slice retraction of `exists_measurable_cicmSlice_retraction`
gives a measurable readout of the extension, equivariant under every shift. -/
theorem exists_stationary_state_readout :
    ∃ F : Gamma → ℝ → State, Measurable F ∧
      (∀ u p, F (theta u p) = stateShift u (F p)) ∧
      (∃ G : GammaS 0 → (Set.Ici (0 : ℝ) → State), Measurable G ∧
        (∀ p, G (restrictS 0 p) = fun t : Set.Ici (0 : ℝ) => F p t) ∧
        ∀ {Ω : Type u} [MeasurableSpace Ω] (M : SHEModel Ω)
          (z : Sample M × State) (t : Set.Ici (0 : ℝ)),
          G (jointS M 0 z) t = sols M 0 t z.1 z.2) ∧
      ∀ {Ω : Type u} [MeasurableSpace Ω] (M : SHEModel Ω)
        (p : Gamma) (z : Sample M × State), restrictS 0 p = jointS M 0 z →
        ∀ t : Set.Ici (0 : ℝ), F p t = sols M 0 t z.1 z.2 := by
  obtain ⟨r, hr, hrid, _⟩ := KPZInvariance.exists_measurable_cicmSlice_retraction
  let profile (p : Gamma) (t : ℝ) : C(ℝ, ℝ) :=
    ⟨fun x => Real.exp (p.2 (t, 0, t, x)), by fun_prop⟩
  let F : Gamma → ℝ → State := fun p t => ⟨(r (profile p t)).1, (r (profile p t)).2⟩
  have hm (t : ℝ) : Measurable (fun p => profile p t) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    exact ((ContinuousMap.measurable_eval (t, 0, t, x)).comp measurable_snd).exp
  refine ⟨F, Measurable.of_eval fun t => (hr.comp (hm t)), ?_, ?_, ?_⟩
  · -- Both time entries in theta become t + u, with spatial entries fixed.
    intro u p
    funext t
    rfl
  · -- The forward readout factors through the zero-window restriction.
    let wprofile (q : GammaS 0) (t : Set.Ici (0 : ℝ)) : C(ℝ, ℝ) :=
      ⟨fun x => Real.exp (q.2 ⟨(t.1, 0, t.1, x), t.2, t.2⟩), by fun_prop⟩
    let G : GammaS 0 → (Set.Ici (0 : ℝ) → State) := fun q t =>
      ⟨(r (wprofile q t)).1, (r (wprofile q t)).2⟩
    have hw (t : Set.Ici (0 : ℝ)) : Measurable (fun q => wprofile q t) := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro x
      exact ((ContinuousMap.measurable_eval (⟨(t.1, 0, t.1, x), t.2, t.2⟩ : RS 0)).comp measurable_snd).exp
    refine ⟨G, Measurable.of_eval fun t => hr.comp (hw t), ?_, ?_⟩
    · intro p
      rfl
    · -- The joint window stores the same logarithmic normalized profile.
      intro Ω _ M z t
      have hp : wprofile (jointS M 0 z) t =
          KPZInvariance.cicmSliceInclusion ⟨(sols M 0 t z.1 z.2).1, (sols M 0 t z.1 z.2).2⟩ := by
        apply ContinuousMap.ext
        intro x
        change Real.exp (bS M 0 z.1 z.2 ⟨(t.1, 0, t.1, x), t.2, t.2⟩) = _
        rw [← log_sols_eq_bS, Real.exp_log ((sols M 0 t z.1 z.2).1.2.2.1 x)]
        rfl
      change (⟨(r (wprofile (jointS M 0 z) t)).1, (r (wprofile (jointS M 0 z) t)).2⟩ : State) = _
      rw [hp]
      apply Subtype.ext
      exact congrArg Subtype.val (hrid ⟨(sols M 0 t z.1 z.2).1, (sols M 0 t z.1 z.2).2⟩)
  · -- Restriction at zero identifies the logarithmic profile on every horizon.
    intro Ω _ M p z hp t
    have hprofile : profile p t = KPZInvariance.cicmSliceInclusion ⟨(sols M 0 t z.1 z.2).1, (sols M 0 t z.1 z.2).2⟩ := by
      apply ContinuousMap.ext
      intro x
      have he := congrArg (fun q : GammaS 0 => q.2 ⟨(t.1, 0, t.1, x), t.2, t.2⟩) hp
      change Real.exp (p.2 (t.1, 0, t.1, x)) = _
      rw [show p.2 (t.1, 0, t.1, x) = bS M 0 z.1 z.2 ⟨(t.1, 0, t.1, x), t.2, t.2⟩ from he]
      rw [← log_sols_eq_bS, Real.exp_log ((sols M 0 t z.1 z.2).1.2.2.1 x)]
      rfl
    change (⟨(r (profile p t)).1, (r (profile p t)).2⟩ : State) = _
    rw [hprofile]
    apply Subtype.ext
    exact congrArg Subtype.val (hrid ⟨(sols M 0 t z.1 z.2).1, (sols M 0 t z.1 z.2).2⟩)


end KPZErgodicity.AppendixCExtension

namespace KPZErgodicity

open MeasureTheory AppendixCExtension
open scoped NNReal

/-- `continuous_slice_evolution_provider`: a supplied extension readout has the path laws. -/
theorem stationary_state_quotient_path_of_readout
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (P : Measure State) [IsProbabilityMeasure P]
    (Q : Measure Gamma) (hQ : IsExtension M P Q)
    (hQshift : ∀ u, Measure.map (theta u) Q = Q)
    (F : Gamma → ℝ → State) (hF : Measurable F)
    (hshift : ∀ u p, F (theta u p) = stateShift u (F p))
    (G : GammaS 0 → (Set.Ici (0 : ℝ) → State)) (hG : Measurable G)
    (hfactor : ∀ p, G (restrictS 0 p) = fun t : Set.Ici (0 : ℝ) => F p t)
    (hjoint : ∀ (z : Sample M × State) (t : Set.Ici (0 : ℝ)),
      G (jointS M 0 z) t = sols M 0 t z.1 z.2) :
    ∃ S : QuotientEvolution Ω,
      (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) ∧
    IsProbabilityMeasure (Q.map F) ∧
      Measure.map (fun p => p 0) (Q.map F) = P ∧
      Measure.map (fun p : ℝ → State => fun t : Set.Ici (0 : ℝ) => p t) (Q.map F) =
        forwardStateLaw M P ∧
      Measure.map (fun p : ℝ → State => fun t : ℝ≥0 => continuousStateClass (p t)) (Q.map F) =
        quotientPathLaw M.probability (P.map continuousStateClass) S ∧
      (∀ u : ℝ, MeasurePreserving (stateShift u) (Q.map F) (Q.map F)) := by
  let := M.isProbability
  let := (sample_probability_provider M).2.1
  obtain ⟨S, hgraph, hmeas, _⟩ := exists_measurable_quotient_evolution_provider M
  let := hQ.1
  let R := Measure.map F Q
  let V : (ℝ → State) → (Set.Ici (0 : ℝ) → State) := fun p t => p t
  have hV : Measurable V := Measurable.of_eval fun t => measurable_pi_apply (t : ℝ)
  have hJ := ((readouts_measurable_provider M).1 0).1
  have hsol : Measurable (fun z : Sample M × State => fun t : Set.Ici (0 : ℝ) =>
      sols M 0 t z.1 z.2) := Measurable.of_eval (((readouts_measurable_provider M).1 0).2)
  -- Restriction at zero is the exact joint law, with the same sample and state.
  have hforward : Measure.map V R = forwardStateLaw M P := by
    calc
      Measure.map V R = Measure.map (G ∘ restrictS 0) Q := by
        rw [show R = Measure.map F Q from rfl, Measure.map_map hV hF]
        congr 1
        funext p
        exact (hfactor p).symm
      _ = Measure.map G (pS M P 0) := by
        rw [← Measure.map_map hG (continuous_restrictS 0).measurable, hQ.2 0]
      _ = forwardStateLaw M P := by
        rw [pS, Measure.map_map hG hJ, forwardStateLaw]
        congr 1
        funext z t
        change G (jointS M 0 z) t = _
        exact hjoint z t
  -- Initial evaluation of the whole path is the second independent coordinate.
  have hinitial : Measure.map (fun p : ℝ → State => p 0) R = P := by
    have heval : Measurable (fun p : Set.Ici (0 : ℝ) → State => p ⟨0, le_rfl⟩) :=
      measurable_pi_apply _
    have h := congrArg (Measure.map (fun p : Set.Ici (0 : ℝ) → State => p ⟨0, le_rfl⟩)) hforward
    rw [Measure.map_map heval hV, forwardStateLaw, Measure.map_map heval hsol] at h
    have heq : (fun z : Sample M × State => sols M 0 ⟨0, le_rfl⟩ z.1 z.2) = Prod.snd := by
      funext z
      exact sols_initial M 0 z.1 z.2
    change Measure.map (fun p : ℝ → State => p 0) R =
      Measure.map (fun z : Sample M × State => sols M 0 ⟨0, le_rfl⟩ z.1 z.2) _ at h
    rw [heq, measurePreserving_snd.map_eq] at h
    exact h
  -- Push the independent sample/state pair to noise and quotient class.
  have hc : Measurable continuousStateClass := continuous_continuousStateClass.measurable
  let b : Sample M × State → Ω × AppendixD.RadonQuotient :=
    Prod.map Subtype.val continuousStateClass
  have hb : Measurable b := measurable_subtype_coe.prodMap hc
  have htransport : Measure.map b ((sampleProbability M).prod P) =
      M.probability.prod (P.map continuousStateClass) := by
    rw [← Measure.map_prod_map _ _ measurable_subtype_coe hc,
      (sample_probability_provider M).2.2.1]
  let A : Ω × AppendixD.RadonQuotient → (ℝ≥0 → AppendixD.RadonQuotient) :=
    fun z t => S z.1 ⟨(0, t), t.2⟩ z.2
  have hA : Measurable A := Measurable.of_eval fun t => hmeas ⟨(0, t), t.2⟩
  let C : (Set.Ici (0 : ℝ) → State) → (ℝ≥0 → AppendixD.RadonQuotient) :=
    fun p t => continuousStateClass (p ⟨t, t.2⟩)
  have hC : Measurable C := Measurable.of_eval fun t => hc.comp (measurable_pi_apply _)
  have hpoint : C ∘ (fun z : Sample M × State => fun t => sols M 0 t z.1 z.2) = A ∘ b := by
    funext z t
    exact ((hgraph z.1.1 ⟨(0, t), t.2⟩ (continuousStateClass z.2) _).mp
      ((continuous_slice_evolution_provider M z.1 0 ⟨t, t.2⟩ z.2 _).mpr rfl)).symm
  -- Apply the slice graph simultaneously to the complete forward path.
  have hquot : Measure.map (fun p : ℝ → State => fun t : ℝ≥0 =>
      continuousStateClass (p t)) R = quotientPathLaw M.probability (P.map continuousStateClass) S := by
    change Measure.map (C ∘ V) R = Measure.map A _
    rw [← Measure.map_map hC hV, hforward, forwardStateLaw,
      Measure.map_map hC hsol, hpoint, ← Measure.map_map hA hb, htransport]
  refine ⟨S, hgraph, hmeas, inferInstance, hinitial, hforward, hquot, ?_⟩
  -- Translation commutes pointwise with the readout; the extension law is invariant.
  intro u
  have hsu : Measurable (stateShift u) := Measurable.of_eval fun t => measurable_pi_apply (t + u)
  refine ⟨hsu, ?_⟩
  rw [Measure.map_map hsu hF]
  have heq : stateShift u ∘ F = F ∘ theta u := by
    funext p
    exact (hshift u p).symm
  rw [heq]
  have ht : Measurable (theta u) :=
    (continuous_theta.comp (continuous_const.prodMk continuous_id)).measurable
  rw [← Measure.map_map hF ht, hQshift u]

/-- `exists_unique_extension_provider` and `continuous_slice_evolution_provider`:
an invariant initial law admits a stationary state path with its literal quotient law. -/
theorem exists_stationary_state_quotient_path
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (P : Measure State) [IsProbabilityMeasure P] (hP : is_invariant_initial M P) :
    ∃ S : QuotientEvolution Ω,
      (∀ ω st q q', is_quotient_evolution (M.green ω) st q q' ↔ S ω st q = q') ∧
      (∀ st, Measurable (fun p : Ω × AppendixD.RadonQuotient => S p.1 st p.2)) ∧
    ∃ R : Measure (ℝ → State), IsProbabilityMeasure R ∧
      Measure.map (fun p => p 0) R = P ∧
      Measure.map (fun p : ℝ → State => fun t : Set.Ici (0 : ℝ) => p t) R =
        forwardStateLaw M P ∧
      Measure.map (fun p : ℝ → State => fun t : ℝ≥0 => continuousStateClass (p t)) R =
        quotientPathLaw M.probability (P.map continuousStateClass) S ∧
      (∀ u : ℝ, MeasurePreserving (stateShift u) R R) := by
  -- Choose the unique extension and its equivariant readout.
  obtain ⟨Q, hQ, _⟩ := (exists_unique_extension_provider M P hP).2.1
  have hQshift := (exists_unique_extension_provider M P hP).2.2 Q hQ
  obtain ⟨F, hF, hshift, ⟨G, hG, hfactor, hjoint⟩, _⟩ := exists_stationary_state_readout
  -- Transfer the supplied-readout path laws to these witnesses.
  obtain ⟨S, hg, hm, hp, hi, hf, hq, hs⟩ :=
    stationary_state_quotient_path_of_readout M P Q hQ hQshift F hF hshift G hG hfactor (hjoint M)
  exact ⟨S, hg, hm, Q.map F, hp, hi, hf, hq, hs⟩

end KPZErgodicity

end
