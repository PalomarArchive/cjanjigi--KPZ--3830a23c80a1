module

public import KPZErgodicity.Main.Green.StationaryStatePath
public import KPZErgodicity.Main.State.QuotientReadouts
public import KPZErgodicity.Frozen.Main.HeightClassification.IsInvariantHeightInitial
public import KPZErgodicity.Frozen.Main.HeightClassification.HeightPathLaw
public import KPZErgodicity.Frozen.Main.StationaryTuple.TupleTimeShift
public import ErgodicTheory.AEFactor

@[expose] public section

namespace KPZErgodicity

open MeasureTheory AppendixCExtension

private noncomputable def pathLog : (ℝ → State) → (ℝ → HeightState) :=
  fun p t => logDensityState (p t)

private noncomputable def forwardLog : (Set.Ici (0 : ℝ) → State) → (Set.Ici (0 : ℝ) → HeightState) :=
  fun p t => logDensityState (p t)

private theorem log_measurable : Measurable logDensityState :=
  exp_log_homeomorphisms_provider.2.2.2.2.2.2.2.measurable

private theorem pathLog_measurable : Measurable pathLog :=
  Measurable.of_eval fun t => log_measurable.comp (measurable_pi_apply t)

private theorem forwardLog_measurable : Measurable forwardLog :=
  Measurable.of_eval fun t => log_measurable.comp (measurable_pi_apply t)

private noncomputable def stateReadout {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) :
    Sample M × State → (Set.Ici (0 : ℝ) → State) := fun z t => sols M 0 t z.1 z.2

private noncomputable def heightReadout {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) :
    Sample M × HeightState → (Set.Ici (0 : ℝ) → HeightState) :=
  fun z t => heightStateEvolution M 0 t z.1 z.2

private theorem stateReadout_measurable {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) :
    Measurable (stateReadout M) := Measurable.of_eval (((readouts_measurable_provider M).1 0).2)

private theorem heightReadout_measurable {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) :
    Measurable (heightReadout M) := by
  have hexp : Measurable expHeightState := exp_log_homeomorphisms_provider.2.2.2.2.2.2.1.measurable
  have hpair : Measurable (fun z : Sample M × HeightState => (z.1, expHeightState z.2)) :=
    measurable_fst.prodMk (hexp.comp measurable_snd)
  let C : Sample M × HeightState → Sample M × State := fun z => (z.1, expHeightState z.2)
  have hC : Measurable C := hpair
  have heq : heightReadout M = forwardLog ∘ stateReadout M ∘ C := by
    funext z t
    rfl
  rw [heq]
  exact forwardLog_measurable.comp ((stateReadout_measurable M).comp hC)

private theorem readout_commutes {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) :
    forwardLog ∘ stateReadout M = heightReadout M ∘ Prod.map id logDensityState := by
  -- Exponentiation cancels the initial logarithm at each fixed time.
  funext z t
  change logDensityState (sols M 0 t z.1 z.2) =
    logDensityState (sols M 0 t z.1 (expHeightState (logDensityState z.2)))
  rw [exp_log_homeomorphisms_provider.2.2.2.2.2.1 z.2]

private theorem forward_log_law {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (P : Measure State) [IsProbabilityMeasure P] : Measure.map forwardLog (forwardStateLaw M P) =
      heightPathLaw M (P.map logDensityState) := by
  let := (sample_probability_provider M).2.1
  let A : Sample M × State → (Set.Ici (0 : ℝ) → State) := stateReadout M
  let B : Sample M × HeightState → (Set.Ici (0 : ℝ) → HeightState) := heightReadout M
  let C : Sample M × State → Sample M × HeightState := Prod.map id logDensityState
  have hA : Measurable A := stateReadout_measurable M
  have hC : Measurable C := measurable_id.prodMap log_measurable
  have hB : Measurable B := heightReadout_measurable M
  have hpoint : forwardLog ∘ A = B ∘ C := readout_commutes M
  -- The product law maps to the independent sample and height law.
  have hprod : Measure.map C ((sampleProbability M).prod P) =
      (sampleProbability M).prod (P.map logDensityState) := by
    rw [← Measure.map_prod_map _ _ measurable_id log_measurable, Measure.map_id]
  -- Compose the two readouts before transferring the product law.
  calc
    Measure.map forwardLog (forwardStateLaw M P) =
        Measure.map forwardLog (Measure.map A ((sampleProbability M).prod P)) := rfl
    _ = Measure.map (forwardLog ∘ A) ((sampleProbability M).prod P) :=
      Measure.map_map forwardLog_measurable hA
    _ = Measure.map (B ∘ C) ((sampleProbability M).prod P) := by rw [hpoint]
    _ = Measure.map B (Measure.map C ((sampleProbability M).prod P)) :=
      (Measure.map_map hB hC).symm
    _ = heightPathLaw M (P.map logDensityState) := by rw [hprod]; rfl

private theorem pathLog_shift (R : Measure (ℝ → State)) (r : ℝ)
    (hshift : MeasurePreserving (stateShift r) R R) :
    MeasurePreserving (tupleTimeShift r) (R.map pathLog) (R.map pathLog) := by
  -- The logarithmic readout commutes with time translation.
  have hs : Measurable (tupleTimeShift r : (ℝ → HeightState) → ℝ → HeightState) :=
    Measurable.of_eval fun t => measurable_pi_apply (t + r)
  exact ErgodicTheory.measurePreserving_ae_factor R (stateShift r) (tupleTimeShift r) pathLog
    hshift hs pathLog_measurable (ae_of_all _ fun _ => rfl)

private theorem pathLog_ergodic (R : Measure (ℝ → State)) (r : ℝ)
    (herg : Ergodic (stateShift r) R) : Ergodic (tupleTimeShift r) (R.map pathLog) := by
  -- The same equivariance transfers ergodicity to the factor.
  have hs : Measurable (tupleTimeShift r : (ℝ → HeightState) → ℝ → HeightState) :=
    Measurable.of_eval fun t => measurable_pi_apply (t + r)
  exact ErgodicTheory.ergodic_ae_factor R (stateShift r) (tupleTimeShift r) pathLog
    herg hs pathLog_measurable (ae_of_all _ fun _ => rfl)

/-- `forwardStateLaw`, `heightPathLaw`, and `ergodic_ae_factor`: the logarithmic
image of a stationary, totally ergodic state path has the corresponding height laws. -/
theorem stationary_height_path_transport
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (P : Measure State) [IsProbabilityMeasure P] (hP : is_invariant_initial M P)
    (R : Measure (ℝ → State)) [IsProbabilityMeasure R]
    (hzero : Measure.map (fun p : ℝ → State => p 0) R = P)
    (hforward : Measure.map (fun p : ℝ → State => fun t : Set.Ici (0 : ℝ) => p t) R =
      forwardStateLaw M P)
    (hshift : ∀ r : ℝ, MeasurePreserving (stateShift r) R R)
    (herg : ∀ r : ℝ, r ≠ 0 → Ergodic (stateShift r) R) :
    IsProbabilityMeasure (P.map logDensityState) ∧
    is_invariant_height_initial M (P.map logDensityState) ∧
    IsProbabilityMeasure (R.map (fun (p : ℝ → State) t => logDensityState (p t))) ∧
    Measure.map (fun p : ℝ → HeightState => p 0)
      (R.map (fun (p : ℝ → State) t => logDensityState (p t))) = P.map logDensityState ∧
    Measure.map (fun p : ℝ → HeightState => fun t : Set.Ici (0 : ℝ) => p t)
      (R.map (fun (p : ℝ → State) t => logDensityState (p t))) = heightPathLaw M (P.map logDensityState) ∧
    (∀ r : ℝ, MeasurePreserving (tupleTimeShift r)
      (R.map (fun (p : ℝ → State) t => logDensityState (p t))) (R.map (fun (p : ℝ → State) t => logDensityState (p t)))) ∧
    ∀ r : ℝ, r ≠ 0 → Ergodic (tupleTimeShift r) (R.map (fun (p : ℝ → State) t => logDensityState (p t))) := by
  have hexp : Measurable expHeightState := exp_log_homeomorphisms_provider.2.2.2.2.2.2.1.measurable
  -- Exponentiation recovers the initial state law.
  have hinitial : (P.map logDensityState).map expHeightState = P := by
    rw [Measure.map_map hexp log_measurable]
    have heq : expHeightState ∘ logDensityState = id :=
      funext exp_log_homeomorphisms_provider.2.2.2.2.2.1
    rw [heq, Measure.map_id]
  have hprob : IsProbabilityMeasure (P.map logDensityState) :=
    (Measure.isProbabilityMeasure_map_iff log_measurable.aemeasurable).2 inferInstance
  have hRprob : IsProbabilityMeasure (R.map pathLog) :=
    (Measure.isProbabilityMeasure_map_iff pathLog_measurable.aemeasurable).2 inferInstance
  refine ⟨hprob, ?_, hRprob, ?_, ?_, ?_, ?_⟩
  · simpa only [is_invariant_height_initial, hinitial] using hP
  · -- Evaluation at zero commutes with the logarithmic readout.
    change Measure.map (fun p : ℝ → HeightState => p 0) (R.map pathLog) = _
    calc
      Measure.map (fun p : ℝ → HeightState => p 0) (R.map pathLog) =
          Measure.map (logDensityState ∘ (fun p : ℝ → State => p 0)) R := by
            rw [Measure.map_map (measurable_pi_apply 0) pathLog_measurable]
            rfl
      _ = Measure.map logDensityState (Measure.map (fun p : ℝ → State => p 0) R) :=
        (Measure.map_map log_measurable (measurable_pi_apply 0)).symm
      _ = P.map logDensityState := by rw [hzero]
  · -- Restriction commutes with the logarithmic readout, then use the forward law.
    let V : (ℝ → State) → (Set.Ici (0 : ℝ) → State) := fun p t => p t
    let U : (ℝ → HeightState) → (Set.Ici (0 : ℝ) → HeightState) := fun p t => p t
    have hV : Measurable V := Measurable.of_eval fun t => measurable_pi_apply (t : ℝ)
    have hU : Measurable U := Measurable.of_eval fun t => measurable_pi_apply (t : ℝ)
    change Measure.map U (R.map pathLog) = _
    calc
      Measure.map U (R.map pathLog) = Measure.map (U ∘ pathLog) R :=
        Measure.map_map hU pathLog_measurable
      _ = Measure.map (forwardLog ∘ V) R := rfl
      _ = Measure.map forwardLog (Measure.map V R) :=
        (Measure.map_map forwardLog_measurable hV).symm
      _ = heightPathLaw M (P.map logDensityState) := by rw [hforward]; exact forward_log_law M P
  · exact fun r => pathLog_shift R r (hshift r)
  · exact fun r hr => pathLog_ergodic R r (herg r hr)

end KPZErgodicity

end
