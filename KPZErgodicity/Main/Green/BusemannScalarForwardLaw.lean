module

public import KPZErgodicity.Main.Green.BusemannStateFutureIndependence
public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Main.Green.BusemannQuotientEvolution
public import KPZErgodicity.Main.Green.BusemannTupleDomainEvent
public import KPZErgodicity.Main.Green.BoundedStateCylinders
public import KPZErgodicity.Main.Green.BusemannStatePathFactor
public import KPZErgodicity.AppendixC.Provider.Extension.ShiftedRestart
public import KPZErgodicity.AppendixC.Provider.Extension.ReadoutsMeasurable
public import KPZErgodicity.Frozen.AppendixC.Extension.ForwardStateLaw
public import KPZErgodicity.AppendixC.Provider.Extension.SampleProbability
import GreensCDRP.Analysis.HeatMeasurable

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory

/-- `normalizedGreenField_identDistrib_of_whiteNoise`: restriction to the future
preserves the law of the entire normalized Green field. -/
theorem future_normalized_green_identDistrib
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) (P' : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (W : GreensCDRP.SpaceTimeNoise Ω) (W' : GreensCDRP.SpaceTimeNoise Ω')
    (hW : GreensCDRP.IsWhiteNoise P W) (hW' : GreensCDRP.IsWhiteNoise P' W')
    (Z : GreensCDRP.NormalizedGreenField Ω) (Z' : GreensCDRP.NormalizedGreenField Ω')
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (hZ' : GreensCDRP.IsNormalizedGreenField P' W' Z') (s : ℝ) :
    IdentDistrib (fun ω => futureNormalizedGreen (Z ω) s)
      (fun ω => futureNormalizedGreen (Z' ω) s) P P' := by
  -- Restriction is measurable because all continuous-map evaluations are measurable.
  let : LocallyCompactSpace GreensCDRP.timeOrderedQuadruples :=
    (show IsClosed GreensCDRP.timeOrderedQuadruples from
      isClosed_le continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd))).locallyCompactSpace
  let : LocallyCompactSpace (FutureNormalizedGreenDomain s) :=
    (show IsClosed {q : GreensCDRP.timeOrderedQuadruples | s ≤ q.1.1} from
      isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).locallyCompactSpace
  have hm : Measurable (fun z : GreensCDRP.NormalizedGreenFunction =>
      futureNormalizedGreen z s) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    exact ContinuousMap.measurable_eval (q.1, 1)
  -- Apply the same deterministic restriction to the universal joint field law.
  exact (normalizedGreenField_identDistrib_of_whiteNoise P P' W W' hW hW' Z Z' hZ hZ').comp hm


open AppendixCExtension
open scoped ENNReal

/-- `NEind`: the positive-time superposition uses only the future Green
restriction and the initial normalized state. -/
noncomputable def futureGreenSuperposition
    (z : C(FutureNormalizedGreenDomain 0, ℝ)) (f : State)
    (t x : ℝ) (ht : 0 < t) : ℝ≥0∞ :=
  ∫⁻ y, ENNReal.ofReal (f.1.1 y) *
    ENNReal.ofReal (GreensCDRP.heat t (x - y) *
      z ⟨⟨(0, y, t, x), ht.le⟩, le_rfl⟩)

/-- `NEind`: future Green superposition is jointly measurable in the future
field and the initial state, for each fixed positive time and position. -/
theorem measurable_futureGreenSuperposition (t x : ℝ) (ht : 0 < t) :
    Measurable (fun p : C(FutureNormalizedGreenDomain 0, ℝ) × State =>
      futureGreenSuperposition p.1 p.2 t x ht) := by
  -- Evaluation of both continuous paths is jointly measurable in the source point.
  have hz : Measurable (fun p : (C(FutureNormalizedGreenDomain 0, ℝ) × State) × ℝ =>
      p.1.1 ⟨⟨(0, p.2, t, x), ht.le⟩, le_rfl⟩) := by
    have h : Measurable (Function.uncurry fun y : ℝ =>
        fun p : C(FutureNormalizedGreenDomain 0, ℝ) × State =>
          p.1 ⟨⟨(0, y, t, x), ht.le⟩, le_rfl⟩) := by
      apply measurable_uncurry_of_continuous_of_measurable
      · intro p
        exact p.1.continuous.comp (by fun_prop)
      · intro y
        exact (ContinuousMap.measurable_eval _).comp measurable_fst
    exact h.comp measurable_swap
  have hf : Measurable (fun p : (C(FutureNormalizedGreenDomain 0, ℝ) × State) × ℝ =>
      p.1.2.1.1 p.2) := by
    have hrepr : Measurable (fun f : State => (⟨f.1.1, f.1.2.1⟩ : C(ℝ, ℝ))) :=
      (continuous_iff_le_induced.mpr GreensCDRP.cicmTopology_le_induced_val).measurable.comp
        continuous_subtype_val.measurable
    have h : Measurable (Function.uncurry fun y : ℝ =>
        fun p : C(FutureNormalizedGreenDomain 0, ℝ) × State => p.2.1.1 y) := by
      apply measurable_uncurry_of_continuous_of_measurable
      · intro p
        exact p.2.1.2.1
      · intro y
        exact (ContinuousMap.measurable_eval y).comp (hrepr.comp measurable_snd)
    exact h.comp measurable_swap
  have hh : Measurable (fun p : (C(FutureNormalizedGreenDomain 0, ℝ) × State) × ℝ =>
      GreensCDRP.heat t (x - p.2)) :=
    GreensCDRP.measurable_heat.comp (measurable_const.prodMk (measurable_const.sub measurable_snd))
  -- Integrating the nonnegative jointly measurable kernel preserves measurability.
  exact (hf.ennreal_ofReal.mul ((hh.mul hz).ennreal_ofReal)).lintegral_prod_right'

/-- `NEind` and `Superposition`: the restricted-field integral is exactly the
literal superposition against the density of the initial state. -/
theorem futureGreenSuperposition_eq (z : GreensCDRP.NormalizedGreenFunction)
    (f : State) (t x : ℝ) (ht : 0 < t) :
    futureGreenSuperposition (futureNormalizedGreen z 0) f t x ht =
      GreensCDRP.superposition z 1 0 t x ht (density f.1) := by
  -- Move the initial density inside the nonnegative Green integral.
  have hf : Measurable (fun y : ℝ => ENNReal.ofReal (f.1.1 y)) :=
    f.1.2.1.measurable.ennreal_ofReal
  have hz : Measurable (fun y : ℝ => ENNReal.ofReal
      (GreensCDRP.heat t (x - y) * z (⟨(0, y, t, x), ht.le⟩, 1))) := by
    apply Measurable.ennreal_ofReal
    apply Measurable.mul
    · exact GreensCDRP.measurable_heat.comp
        (measurable_const.prodMk (measurable_const.sub measurable_id))
    · exact ((z.continuous.comp (by fun_prop))).measurable
  change (∫⁻ y, ENNReal.ofReal (f.1.1 y) * ENNReal.ofReal
    (GreensCDRP.heat t (x - y) * z (⟨(0, y, t, x), ht.le⟩, 1))) = _
  symm
  simpa only [GreensCDRP.superposition, density, sub_zero, Pi.mul_apply] using
    (lintegral_withDensity_eq_lintegral_mul _ hf hz)


/-- `state_borel_rational_evaluations`: the raw rational evaluations embed State
measurably into the countable product of real lines. -/
theorem measurableEmbedding_stateRationalCoordinates :
    MeasurableEmbedding (fun f : State => fun q : ℚ => f.1.1 q) := by
  let : PolishSpace State := normalized_profile_polish.1
  have hc : Continuous (fun f : State => fun q : ℚ => f.1.1 q) := by
    apply continuous_pi
    intro q
    exact continuous_profile_value_provider.comp (continuous_subtype_val.prodMk continuous_const)
  have hi : Function.Injective (fun f : State => fun q : ℚ => f.1.1 q) := by
    intro f g h
    apply Subtype.ext
    apply Subtype.ext
    funext x
    refine Rat.denseRange_cast.induction_on x (isClosed_eq f.1.2.1 g.1.2.1) ?_
    intro q
    exact congrFun h q
  -- Polish injectivity makes the coordinate inverse measurable on its range.
  exact hc.measurableEmbedding hi

/-- `state_borel_rational_evaluations`: rational state coordinates have a
measurable retraction, with the supplied state used outside their range. -/
theorem exists_measurable_stateRationalRetraction (f₀ : State) :
    ∃ R : (ℚ → ℝ) → State, Measurable R ∧
      ∀ f : State, R (fun q : ℚ => f.1.1 q) = f := by
  -- Extend the inverse of the measurable embedding by a fixed state.
  obtain ⟨R, hR, heq⟩ := measurableEmbedding_stateRationalCoordinates.exists_measurable_extend
    (measurable_id : Measurable (fun f : State => f)) (fun _ => ⟨f₀⟩)
  exact ⟨R, hR, fun f => congrFun heq f⟩

/-- `NEind`, `Sst`: at positive times the normalized physical evolution is
read from two future Green superposition coordinates. -/
theorem sols_futureGreen_ratio {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (ω : Sample M) (f : State) (t x : ℝ) (ht : 0 < t) :
    (sols M 0 ⟨t, ht.le⟩ ω f).1.1 x =
      (futureGreenSuperposition (futureNormalizedGreen (M.green ω.1) 0) f t x ht).toReal /
      (futureGreenSuperposition (futureNormalizedGreen (M.green ω.1) 0) f t 0 ht).toReal := by
  -- Expand normalized physical evolution and replace each superposition.
  rw [futureGreenSuperposition_eq, futureGreenSuperposition_eq]
  simp only [sols, AppendixCExtension.normalize, solutionProfile, physicalSolution, dite_eq_left ht]


/-- `NEind`, `Sst`, and `state_borel_rational_evaluations`: a measurable
forward readout of the future field and initial state agrees with every regular
SHE evolution, including its initial value. -/
theorem exists_futureGreen_statePath_readout (f₀ : State) :
    ∃ F : C(FutureNormalizedGreenDomain 0, ℝ) × State → (Set.Ici (0 : ℝ) → State),
      Measurable F ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (ω : Sample M) (f : State),
        F (futureNormalizedGreen (M.green ω.1) 0, f) = fun t => sols M 0 t ω f) ∧
      (∀ z f, F (z, f) ⟨0, le_rfl⟩ = f) ∧
      ∀ z f (t : Set.Ioi (0 : ℝ)) (g : State),
        (∀ q : ℚ, (futureGreenSuperposition z f t.1 q t.2).toReal /
          (futureGreenSuperposition z f t.1 0 t.2).toReal = g.1.1 q) →
        F (z, f) ⟨t.1, t.2.le⟩ = g := by
  obtain ⟨R, hR, hRid⟩ := exists_measurable_stateRationalRetraction f₀
  let V : C(FutureNormalizedGreenDomain 0, ℝ) × State →
      Set.Ici (0 : ℝ) → ℚ → ℝ := fun p t q =>
    if ht : 0 < t.1 then
      (futureGreenSuperposition p.1 p.2 t.1 q ht).toReal /
        (futureGreenSuperposition p.1 p.2 t.1 0 ht).toReal
    else p.2.1.1 q
  have hV : Measurable V := by
    apply Measurable.of_eval
    intro t
    apply Measurable.of_eval
    intro q
    by_cases ht : 0 < t.1
    · -- Each positive-time coordinate is a measurable ratio of two integrals.
      have hm := (measurable_futureGreenSuperposition t.1 q ht).ennreal_toReal.div
        (measurable_futureGreenSuperposition t.1 0 ht).ennreal_toReal
      change Measurable (fun p : C(FutureNormalizedGreenDomain 0, ℝ) × State =>
        (futureGreenSuperposition p.1 p.2 t.1 q ht).toReal /
          (futureGreenSuperposition p.1 p.2 t.1 0 ht).toReal) at hm
      simpa only [V, dite_eq_left ht] using hm
    · -- At zero the coordinate is the initial state's evaluation.
      have hm := (measurable_state_iff (fun p : C(FutureNormalizedGreenDomain 0, ℝ) × State => p.2)).mp
        measurable_snd q
      simpa only [V, dite_eq_right ht] using hm
  refine ⟨fun p t => R (V p t), Measurable.of_eval fun t =>
    hR.comp ((measurable_pi_apply t).comp hV), ?_, ?_, ?_⟩
  · intro Ω _ M ω f
    funext t
    change R (V (futureNormalizedGreen (M.green ω.1) 0, f) t) = sols M 0 t ω f
    by_cases ht : 0 < t.1
    · -- The retraction sees the exact rational coordinates of the regular solution.
      have hv : V (futureNormalizedGreen (M.green ω.1) 0, f) t =
          fun q : ℚ => (sols M 0 t ω f).1.1 q := by
        funext q
        simpa only [V, dite_eq_left ht] using (sols_futureGreen_ratio M ω f t.1 q ht).symm
      rw [hv, hRid]
    · -- A nonnegative time that is not positive equals zero.
      have hz : t = ⟨0, le_rfl⟩ := Subtype.ext (le_antisymm (le_of_not_gt ht) t.2)
      subst t
      simp only [V, lt_self_iff_false, dite_false, hRid, sols_initial]
  · intro z f
    change R (V (z, f) ⟨0, le_rfl⟩) = f
    simp only [V, lt_self_iff_false, dite_false, hRid]
  · intro z f t g hg
    change R (V (z, f) ⟨t.1, t.2.le⟩) = g
    have hv : V (z, f) ⟨t.1, t.2.le⟩ = fun q : ℚ => g.1.1 q := by
      funext q
      change (if ht : 0 < t.1 then
        (futureGreenSuperposition z f t.1 q ht).toReal /
          (futureGreenSuperposition z f t.1 0 ht).toReal else f.1.1 q) = g.1.1 q
      have ht : (0 : ℝ) < (t : ℝ) := t.2
      rw [dite_eq_left ht]
      exact hg q
    rw [hv, hRid]


/-- `busemann_raw_superposition` and `original_busemann_path_event`: recovery
and additivity identify each positive-time ratio with the terminal Busemann state. -/
theorem busemann_futureGreen_ratio {n : ℕ} (lam : Fin n → ℝ)
    (b : busemannTupleDomain lam) (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (i : Fin n) (t : ℝ) (ht : 0 < t)
    (hadd : ∀ x : ℝ, b.1 (lam i) .minus ((0,0),(t,0)) +
      b.1 (lam i) .minus ((t,0),(t,x)) = b.1 (lam i) .minus ((0,0),(t,x)))
    (hrec : ∀ x : ℝ,
      Integrable (signedRecoveryIntegrand z (b.1 (lam i) .minus) 0 0 0 t x ht) ∧
      Real.exp (b.1 (lam i) .minus ((0,0),(t,x))) =
        ∫ w, signedRecoveryIntegrand z (b.1 (lam i) .minus) 0 0 0 t x ht w)
    (x : ℝ) :
    (futureGreenSuperposition (futureNormalizedGreen z 0) (busemannTupleState lam b 0 i)
      t x ht).toReal /
    (futureGreenSuperposition (futureNormalizedGreen z 0) (busemannTupleState lam b 0 i)
      t 0 ht).toReal = (busemannTupleState lam b t i).1.1 x := by
  -- Recovery identifies both superpositions as exponentials of cocycle values.
  have hraw (y : ℝ) : futureGreenSuperposition (futureNormalizedGreen z 0)
      (busemannTupleState lam b 0 i) t y ht =
      ENNReal.ofReal (Real.exp (b.1 (lam i) .minus ((0,0),(t,y)))) := by
    rw [futureGreenSuperposition_eq]
    exact busemann_raw_superposition (b.1 (lam i) .minus) z hz 0 t ht (b.2.2 0 i).1 hrec y
  rw [hraw x, hraw 0, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, ← hadd x, Real.exp_add]
  -- Cancel the strictly positive value at the spatial anchor.
  change Real.exp (b.1 (lam i) .minus ((0,0),(t,0))) *
    Real.exp (b.1 (lam i) .minus ((t,0),(t,x))) /
      Real.exp (b.1 (lam i) .minus ((0,0),(t,0))) = _
  exact mul_div_cancel_left₀ _ (Real.exp_ne_zero _)


/-- `original_busemann_path_event`, `busemann_futureGreen_ratio`, and `Sst`:
one measurable readout realizes both the actual Busemann path on a common full
sample event and the regular SHE evolution of any model. -/
theorem exists_futureGreen_busemann_readout
    (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P W Z B)
    {n : ℕ} (lam : Fin n → ℝ) (i : Fin n) (f₀ : State) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
    ∃ F : C(FutureNormalizedGreenDomain 0, ℝ) × State → (Set.Ici (0 : ℝ) → State),
      Measurable F ∧
      (∀ {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (ω : Sample M) (f : State),
        F (futureNormalizedGreen (M.green ω.1) 0, f) = fun t => sols M 0 t ω f) ∧
      ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
        ∀ hdom : B ω ∈ busemannTupleDomain lam,
          F (futureNormalizedGreen (Z ω) 0, busemannTupleState lam ⟨B ω, hdom⟩ 0 i) =
            fun t => busemannTupleState lam ⟨B ω, hdom⟩ t.1 i := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P) := ⟨measure_univ (μ := P)⟩
  obtain ⟨F, hF, hmodel, hzero, hratio⟩ := exists_futureGreen_statePath_readout f₀
  refine ⟨F, hF, hmodel, ?_⟩
  obtain ⟨E, hEm, hE, hpath⟩ := original_busemann_path_event P W hW Z hZ B hB
  have hEae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P, ω ∈ E :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hEm).mpr hE)
  have hpos : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
      GreensCDRP.HasStrictlyTotallyPositiveGreenFunction (Z ω) :=
    @GreensCDRP.Provider.greenFunction_strict_total_positivity_ae _
      HermiteSobolev.instMeasurableSpaceHDual P ‹IsProbabilityMeasure P› W hW Z hZ
  -- A single event supplies additivity, all recovery identities, and positivity.
  filter_upwards [hEae, hpos] with ω hω hz
  intro hdom
  obtain ⟨_, _, hadd, _, hrec⟩ := hpath ω hω
  funext t
  by_cases ht : 0 < t.1
  · -- At positive times recovery identifies every rational coordinate.
    apply hratio (futureNormalizedGreen (Z ω) 0)
      (busemannTupleState lam ⟨B ω, hdom⟩ 0 i) ⟨t.1, ht⟩
      (busemannTupleState lam ⟨B ω, hdom⟩ t.1 i)
    intro q
    apply busemann_futureGreen_ratio lam ⟨B ω, hdom⟩ (Z ω) hz i t.1 ht
    · intro x
      exact hadd (lam i) .minus 0 0 t.1 0 t.1 x
    · intro x
      exact ⟨(hrec 0 t.1 0 0 x (lam i) .minus ht).1,
        (hrec 0 t.1 0 0 x (lam i) .minus ht).2.2⟩
  · -- The only remaining nonnegative time is the identity time.
    have ht0 : t = ⟨0, le_rfl⟩ := Subtype.ext (le_antisymm (le_of_not_gt ht) t.2)
    subst t
    exact hzero _ _


/-- `sample_probability_provider`, `NEind`, and `Sst`: pushing the independent
future Green field and initial state through the readout gives the literal
forward state law of the given SHE model. -/
theorem futureGreen_readout_forwardStateLaw {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (P : Measure State) [IsProbabilityMeasure P]
    (F : C(FutureNormalizedGreenDomain 0, ℝ) × State → (Set.Ici (0 : ℝ) → State))
    (hF : Measurable F)
    (hmodel : ∀ (ω : Sample M) (f : State),
      F (futureNormalizedGreen (M.green ω.1) 0, f) = fun t => sols M 0 t ω f) :
    Measure.map F ((Measure.map (fun ω => futureNormalizedGreen (M.green ω) 0)
      M.probability).prod P) = forwardStateLaw M P := by
  let := M.isProbability
  let := (sample_probability_provider M).2.1
  let : LocallyCompactSpace GreensCDRP.timeOrderedQuadruples :=
    (show IsClosed GreensCDRP.timeOrderedQuadruples from
      isClosed_le continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd))).locallyCompactSpace
  let : LocallyCompactSpace (FutureNormalizedGreenDomain 0) :=
    (show IsClosed {q : GreensCDRP.timeOrderedQuadruples | (0 : ℝ) ≤ q.1.1} from
      isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).locallyCompactSpace
  let G : Ω → C(FutureNormalizedGreenDomain 0, ℝ) :=
    fun ω => futureNormalizedGreen (M.green ω) 0
  have hG : Measurable G := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    exact (ContinuousMap.measurable_eval (q.1, 1)).comp M.rnField.1
  have hsample : Measure.map (fun ω : Sample M => G ω.1) (sampleProbability M) =
      Measure.map G M.probability := by
    change Measure.map (G ∘ (Subtype.val : Sample M → Ω)) _ = _
    rw [← Measure.map_map hG measurable_subtype_coe, (sample_probability_provider M).2.2.1]
  -- Map the regular-sample product to the future field and unchanged initial state.
  have hproduct : Measure.map (fun z : Sample M × State => (G z.1.1, z.2))
      ((sampleProbability M).prod P) = (Measure.map G M.probability).prod P := by
    rw [← hsample]
    change Measure.map (Prod.map (G ∘ (Subtype.val : Sample M → Ω)) id) _ = _
    rw [← Measure.map_prod_map _ _ (hG.comp measurable_subtype_coe) measurable_id]
    simp only [Measure.map_id]
    rfl
  have hp : Measurable (fun z : Sample M × State => (G z.1.1, z.2)) :=
    (hG.comp measurable_fst.subtype_coe).prodMk measurable_snd
  -- The readout agrees simultaneously with the regular solution path.
  rw [← hproduct, Measure.map_map hF hp, forwardStateLaw]
  apply congrArg (fun g => Measure.map g ((sampleProbability M).prod P))
  funext z
  exact hmodel z.1 z.2


/-- `stationary_busemann_state_future_product_law`, `original_busemann_path_event`,
and `normalizedGreenField_identDistrib_of_whiteNoise`: the scalar projection of
the singleton Busemann tuple has the given model's forward Brownian state law
(thm:unique.i). -/
theorem busemann_scalar_forward_path_law
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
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
    Measure.map (fun p : ℝ → Fin 1 → State => fun t : Set.Ici (0 : ℝ) => p t.1 0)
      (busemannTuplePathLaw P.1 B (fun _ : Fin 1 => lam)) =
        forwardStateLaw M (brownianStateLaw Q lam) := by
  let : IsProbabilityMeasure P.1 := P.2.1
  have hWc := GreensCDRP.isWhiteNoise_completion hW
  have hZc := GreensCDRP.isNormalizedGreenField_completion hZ
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let μ := HermiteSobolev.completedMeasure P.1
  let : IsProbabilityMeasure μ := ⟨measure_univ (μ := P.1)⟩
  let : IsProbabilityMeasure (brownianStateLaw Q lam) := brownian_state_law_probability Q hQ lam
  let L : Fin 1 → ℝ := fun _ => lam
  have hdom := busemann_tuple_domain_event ι U R P W hW hrecall Z hZ B hB Q hQ L
  obtain ⟨ω₀, hω₀⟩ := hdom.2.exists
  let f₀ : State := busemannTupleState L ⟨B ω₀, hω₀⟩ 0 0
  obtain ⟨F, hF, hmodel, hread⟩ :=
    exists_futureGreen_busemann_readout P.1 W hW Z hZ B hB L 0 f₀
  obtain ⟨I, hIpast, hIval, hprod⟩ :=
    stationary_busemann_state_future_product_law ι U R P W hW hrecall Z hZ B hB Q hQ 0 lam
  -- The past-state and future-field maps are measurable in the completed space.
  have hbase := original_busemann_past_noise ι P W hW hrecall Z hZ B hB 0
  have hpast : busemannPastSigma B 0 ≤ HermiteSobolev.completedSigma P.1 := by
    apply hbase.1.trans
    apply (iInf_le_of_le ((0 : ℝ) + 1) (iInf_le_of_le (show (0 : ℝ) < 0 + 1 by norm_num) le_rfl)).trans
    exact GreensCDRP.noiseSigma_le μ W hWc.1 _ _ _
  have hI : Measurable I := hIpast.mono hpast le_rfl
  let G : HermiteSobolev.HDual → C(FutureNormalizedGreenDomain 0, ℝ) :=
    fun ω => futureNormalizedGreen (Z ω) 0
  have hfuture : originalFutureNoise P.1 W 0 ≤ HermiteSobolev.completedSigma P.1 := by
    apply (iInf_le_of_le ((0 : ℝ) - 1) (iInf_le_of_le (show (0 : ℝ) - 1 < 0 by norm_num) le_rfl)).trans
    exact GreensCDRP.noiseSigma_le μ W hWc.1 _ _ _
  have hG : Measurable G := (measurable_originalFutureNoise_green P.1 W Z hZ 0).mono hfuture le_rfl
  have hJ : Measurable (fun ω => (G ω, I ω)) := hG.prodMk hI
  -- Swap the independent product to put the future field first.
  have hJlaw : Measure.map (fun ω => (G ω, I ω)) μ =
      (Measure.map G μ).prod (brownianStateLaw Q lam) := by
    have hpair : Measurable (fun ω => (I ω, G ω)) := hI.prodMk hG
    calc
      _ = Measure.map Prod.swap (Measure.map (fun ω => (I ω, G ω)) μ) := by
        rw [Measure.map_map measurable_swap hpair]
        rfl
      _ = _ := by
        rw [hprod]
        exact Measure.measurePreserving_swap.map_eq
  -- The full tuple-domain inclusion returns the completed sample measure.
  have hsub : Measure.map (Subtype.val : BusemannTupleSample P.1 B L →
      @NullMeasurableSpace HermiteSobolev.HDual HermiteSobolev.instMeasurableSpaceHDual P.1) (busemannTupleSampleMeasure P.1 B L) = μ := by
    change Measure.map (Subtype.val : BusemannTupleSample P.1 B L → _) (Measure.comap Subtype.val μ) = μ
    exact (map_comap_subtype_coe hdom.1 _).trans (Measure.restrict_eq_self_of_ae_mem hdom.2)
  have hq : Measure.QuasiMeasurePreserving
      (Subtype.val : BusemannTupleSample P.1 B L → @NullMeasurableSpace HermiteSobolev.HDual HermiteSobolev.instMeasurableSpaceHDual P.1)
      (busemannTupleSampleMeasure P.1 B L) μ := ⟨measurable_subtype_coe, hsub ▸ Measure.absolutelyContinuous_rfl⟩
  have ha := hq.ae (hread.and hIval)
  let V : (ℝ → Fin 1 → State) → (Set.Ici (0 : ℝ) → State) := fun p t => p t.1 0
  have hV : Measurable V := Measurable.of_eval fun t => (measurable_pi_apply 0).comp (measurable_pi_apply t.1)
  let T : BusemannTupleSample P.1 B L → (ℝ → Fin 1 → State) :=
    fun ω => busemannTupleState L ⟨B ω.1, ω.2⟩
  have hT : Measurable T := (busemannTupleState_measurable L).comp
    ((hB.1.comp measurable_subtype_coe).subtype_mk)
  have heq : (V ∘ T) =ᵐ[busemannTupleSampleMeasure P.1 B L]
      (fun ω => F (G ω.1, I ω.1)) := by
    filter_upwards [ha] with ω hω
    obtain ⟨hi, hv⟩ := hω.2
    have he : I ω.1 = busemannTupleState L ⟨B ω.1, ω.2⟩ 0 0 := by
      rw [hv]
      rfl
    rw [he, hω.1 ω.2]
    rfl
  -- Read the same whole path on the full subtype and on the product space.
  have hpath : Measure.map V (busemannTuplePathLaw P.1 B L) =
      Measure.map F ((Measure.map G μ).prod (brownianStateLaw Q lam)) := by
    change Measure.map V (Measure.map T _) = _
    rw [Measure.map_map hV hT, Measure.map_congr heq]
    change Measure.map ((F ∘ (fun ω => (G ω, I ω))) ∘
      (Subtype.val : BusemannTupleSample P.1 B L →
        @NullMeasurableSpace HermiteSobolev.HDual HermiteSobolev.instMeasurableSpaceHDual P.1)) _ = _
    calc
      _ = Measure.map (F ∘ (fun ω => (G ω, I ω)))
          (Measure.map (Subtype.val : BusemannTupleSample P.1 B L →
            @NullMeasurableSpace HermiteSobolev.HDual HermiteSobolev.instMeasurableSpaceHDual P.1)
            (busemannTupleSampleMeasure P.1 B L)) :=
        (Measure.map_map (g := F ∘ (fun ω => (G ω, I ω)))
          (f := (Subtype.val : BusemannTupleSample P.1 B L →
            @NullMeasurableSpace HermiteSobolev.HDual HermiteSobolev.instMeasurableSpaceHDual P.1))
          (hF.comp hJ) measurable_subtype_coe).symm
      _ = Measure.map (F ∘ (fun ω => (G ω, I ω))) μ :=
        congrArg (Measure.map (F ∘ (fun ω => (G ω, I ω)))) hsub
      _ = _ := by rw [← Measure.map_map hF hJ, hJlaw]
  -- Transfer the entire restricted field law to the given SHE realization.
  have hlaw : Measure.map G μ = Measure.map (fun ω => futureNormalizedGreen (M.green ω) 0)
      M.probability := by
    let := M.isProbability
    exact (future_normalized_green_identDistrib μ M.probability W M.noise
      hWc M.whiteNoise Z M.green hZc M.rnField 0).map_eq
  rw [hlaw] at hpath
  exact hpath.trans (futureGreen_readout_forwardStateLaw M _ F hF (hmodel M))

end KPZErgodicity
end
