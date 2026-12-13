module

public import KPZErgodicity.Main.Green.NormalizedGreenUniversalLaw
public import KPZErgodicity.Main.Shape.GreenShortGap
public import KPZErgodicity.Main.Green.BrownianStateInvariance
import GreensCDRP.MeasureTheory.ContinuousMapEvaluation
import GreensCDRP.Analysis.HeatMeasurable

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The literal Brownian-weighted Green superposition from `brownianStartValue_solution`. -/
noncomputable def brownianGreenIntegral (s t : ℝ) (hst : s < t) (lam x : ℝ)
    (p : GreensCDRP.NormalizedGreenFunction × C(ℝ, ℝ)) : ℝ≥0∞ :=
  ∫⁻ v : ℝ, ENNReal.ofReal
    (GreensCDRP.heat (t - s) (x - v) * p.1 (⟨(s, v, t, x), hst.le⟩, 1)) *
      ENNReal.ofReal (Real.exp (p.2 v + lam * v))

/-- Joint evaluation and `Measurable.lintegral_prod_right'` make the literal
superposition in `brownianStartValue_solution` measurable. -/
theorem measurable_brownianGreenIntegral (s t : ℝ) (hst : s < t) (lam x : ℝ) :
    Measurable (brownianGreenIntegral s t hst lam x) := by
  let : LocallyCompactSpace ↥GreensCDRP.timeOrderedQuadruples :=
    GreensCDRP.isClosed_orderedQuad.locallyCompactSpace
  -- The Green field and Brownian path are jointly evaluated at the integration variable.
  have hg : Continuous (fun q : (GreensCDRP.NormalizedGreenFunction × C(ℝ, ℝ)) × ℝ =>
      q.1.1 (⟨(s, q.2, t, x), hst.le⟩, 1)) := by
    exact continuous_eval.comp (continuous_fst.fst.prodMk
      (((continuous_const.prodMk (continuous_snd.prodMk
        (continuous_const.prodMk continuous_const))).subtype_mk _).prodMk continuous_const))
  have hb : Continuous (fun q : (GreensCDRP.NormalizedGreenFunction × C(ℝ, ℝ)) × ℝ =>
      q.1.2 q.2) := continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd)
  have hh : Measurable (fun q : (GreensCDRP.NormalizedGreenFunction × C(ℝ, ℝ)) × ℝ =>
      GreensCDRP.heat (t - s) (x - q.2)) :=
    GreensCDRP.measurable_heat.comp (measurable_const.prodMk (measurable_const.sub measurable_snd))
  -- Integrate the measurable nonnegative integrand over Lebesgue measure.
  exact ((hh.mul hg.measurable).ennreal_ofReal.mul
    ((hb.measurable.add (measurable_const.mul measurable_snd)).exp.ennreal_ofReal)).lintegral_prod_right'

/-- `brownianStartValue_solution` identifies the literal integral with the
physical superposition used by a Brownian-start solution. -/
theorem brownianGreenIntegral_eq_superposition
    (s t : ℝ) (hst : s < t) (lam x : ℝ)
    (z : GreensCDRP.NormalizedGreenFunction) (b : C(ℝ, ℝ)) :
    brownianGreenIntegral s t hst lam x (z, b) =
      GreensCDRP.superposition z 1 s t x hst (brownianInitialMeasure b lam) := by
  -- Expand the Brownian density and move it into the Lebesgue integral.
  change _ = ∫⁻ v, ENNReal.ofReal
    (GreensCDRP.heat (t - s) (x - v) * z (⟨(s, v, t, x), hst.le⟩, 1))
      ∂(volume.withDensity (fun v => ENNReal.ofReal (Real.exp (b v + lam * v))))
  have hf : Continuous (fun v : ℝ => Real.exp (b v + lam * v)) := by fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ hf.measurable.ennreal_ofReal]
  · simp only [brownianGreenIntegral, Pi.mul_apply, mul_comm]
  · exact ((GreensCDRP.measurable_heat.comp
      (measurable_const.prodMk (measurable_const.sub measurable_id))).mul
      (z.continuous.comp (by fun_prop)).measurable).ennreal_ofReal

/-- `brownianStartValue_solution` identifies each positive-time value with the
literal Brownian-weighted integral. -/
theorem brownianStartValue_eq_brownianGreenIntegral
    (s t : ℝ) (hst : s < t) (lam x : ℝ)
    (z : GreensCDRP.NormalizedGreenFunction) (b : C(ℝ, ℝ))
    (v : BrownianStartSolution) (hv : is_brownian_start_solution z b lam s v) :
    brownianStartValue s v t hst.le x =
      (brownianGreenIntegral s t hst lam x (z, b)).toReal := by
  -- The physical solution certificate gives the superposition value.
  rw [brownianGreenIntegral_eq_superposition]
  exact (brownianStartValue_solution z b lam s v hv t hst x).2.2.2.2.2.1

/-- `greenTimeShift` translates both endpoints of the literal Brownian
superposition, preserving the elapsed heat kernel and the initial weight. -/
theorem brownianGreenIntegral_timeShift
    (s t u : ℝ) (hst : s < t) (lam x : ℝ)
    (z : GreensCDRP.NormalizedGreenFunction) (b : C(ℝ, ℝ)) :
    brownianGreenIntegral s t hst lam x (z.comp (greenTimeShift u), b) =
      brownianGreenIntegral (s + u) (t + u) (add_lt_add_of_lt_of_le hst le_rfl) lam x (z, b) := by
  -- Translation changes neither the elapsed duration nor the spatial variables.
  simp only [brownianGreenIntegral, ContinuousMap.comp_apply, greenTimeShift,
    ContinuousMap.coe_mk, add_sub_add_right_eq_sub]

/-- `brownian_restart_state_pointwise` and `brownianStartValue_solution` identify
an evolved state's ratio with the literal superposition ratio. -/
theorem brownian_restart_state_ratio_pointwise
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (lam : ℝ) (b : brownianProfileDomain lam) (ω : AppendixCExtension.Sample M)
    (v : BrownianStartSolution)
    (hv : is_brownian_start_solution (M.green ω.1) b.1 lam 0 v)
    (t : ℝ) (ht : 0 < t) (x y : ℝ) :
    (AppendixCExtension.sols M 0 ⟨t, ht.le⟩ ω
      (AppendixCExtension.normalize ⟨fun q => KPZInvariance.initialProfile b.1 lam q, b.2⟩)).1.1 y /
    (AppendixCExtension.sols M 0 ⟨t, ht.le⟩ ω
      (AppendixCExtension.normalize ⟨fun q => KPZInvariance.initialProfile b.1 lam q, b.2⟩)).1.1 x =
    (brownianGreenIntegral 0 t ht lam y (M.green ω.1, b.1)).toReal /
    (brownianGreenIntegral 0 t ht lam x (M.green ω.1, b.1)).toReal := by
  -- Both evaluations share the same normalization at spatial zero.
  rw [brownian_restart_state_pointwise M lam b ω v hv t ht y,
    brownian_restart_state_pointwise M lam b ω v hv t ht x,
    ← brownianStartValue_eq_brownianGreenIntegral 0 t ht lam y (M.green ω.1) b.1 v hv,
    ← brownianStartValue_eq_brownianGreenIntegral 0 t ht lam x (M.green ω.1) b.1 v hv]
  change Real.exp (Real.log (brownianStartValue 0 v t ht.le y) -
      Real.log (brownianStartValue 0 v t ht.le 0)) /
    Real.exp (Real.log (brownianStartValue 0 v t ht.le x) -
      Real.log (brownianStartValue 0 v t ht.le 0)) = _
  -- Strict positivity permits cancellation of the common anchor.
  have hp (a : ℝ) : 0 < brownianStartValue 0 v t ht.le a := v.2 _
  rw [Real.exp_sub, Real.exp_sub, Real.exp_log (hp y), Real.exp_log (hp 0),
    Real.exp_log (hp x)]
  field_simp [(hp x).ne', (hp 0).ne']

/-- `brownian_sample_domain_product_law` extends to two Brownian coordinates
with one shared regular sample. -/
theorem brownian_sample_two_domain_product_law
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) (lam : ℝ) :
    Measure.map (fun z : AppendixCExtension.Sample M ×
      (brownianProfileDomain lam × brownianProfileDomain lam) =>
        (z.1.1, (z.2.1.1, z.2.2.1)))
      ((AppendixCExtension.sampleProbability M).prod
        ((Measure.comap (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) Q).prod
         (Measure.comap (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) Q))) =
      M.probability.prod (Q.prod Q) := by
  let D := Measure.comap (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) Q
  let := (AppendixCExtension.sample_probability_provider M).2.1
  let : IsProbabilityMeasure D :=
    (MeasurableEmbedding.subtype_coe (measurableSet_brownian_profile_domain lam)).isProbabilityMeasure_comap
      (show ∀ᵐ b ∂Q, b ∈ Set.range (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) from by
        filter_upwards [brownian_profile_domain_ae Q hQ lam] with b hb
        exact ⟨⟨b, hb⟩, rfl⟩)
  -- Each full-measure Brownian domain inclusion carries D back to Q.
  have hd : Measure.map (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) D = Q := by
    rw [map_comap_subtype_coe (measurableSet_brownian_profile_domain lam),
      Measure.restrict_eq_self_of_ae_mem (brownian_profile_domain_ae Q hQ lam)]
  -- Apply the product-map calculation first to the pair, then to the sample.
  change Measure.map (Prod.map (Subtype.val : AppendixCExtension.Sample M → Ω)
    (Prod.map (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) Subtype.val)) _ = _
  rw [← Measure.map_prod_map _ _ measurable_subtype_coe
    (show Measurable (Prod.map (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) Subtype.val) from
      (measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd)),
    ← Measure.map_prod_map D D measurable_subtype_coe measurable_subtype_coe,
    (AppendixCExtension.sample_probability_provider M).2.2.1, hd]

/-- `brownian_sample_state_product_law` extends to two independently sampled
Brownian states while retaining one regular sample. -/
theorem brownian_sample_two_state_product_law
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q) (lam : ℝ) :
    Measure.map (fun z : AppendixCExtension.Sample M ×
      (brownianProfileDomain lam × brownianProfileDomain lam) =>
        (z.1, (AppendixCExtension.normalize
          ⟨fun x => KPZInvariance.initialProfile z.2.1.1 lam x, z.2.1.2⟩,
          AppendixCExtension.normalize
          ⟨fun x => KPZInvariance.initialProfile z.2.2.1 lam x, z.2.2.2⟩)))
      ((AppendixCExtension.sampleProbability M).prod
        ((Measure.comap (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) Q).prod
         (Measure.comap (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) Q))) =
      (AppendixCExtension.sampleProbability M).prod
        ((brownianStateLaw Q lam).prod (brownianStateLaw Q lam)) := by
  let D := Measure.comap (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) Q
  let N : brownianProfileDomain lam → AppendixCExtension.State := fun b =>
    AppendixCExtension.normalize ⟨fun x => KPZInvariance.initialProfile b.1 lam x, b.2⟩
  let := (AppendixCExtension.sample_probability_provider M).2.1
  let : IsProbabilityMeasure D :=
    (MeasurableEmbedding.subtype_coe (measurableSet_brownian_profile_domain lam)).isProbabilityMeasure_comap
      (show ∀ᵐ b ∂Q, b ∈ Set.range (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) from by
        filter_upwards [brownian_profile_domain_ae Q hQ lam] with b hb
        exact ⟨⟨b, hb⟩, rfl⟩)
  have hN : Measurable N := measurable_brownian_normalized_profile lam
  -- Map the Brownian pair to normalized states and leave the sample fixed.
  change Measure.map (Prod.map id (Prod.map N N)) _ = _
  rw [← Measure.map_prod_map _ _ measurable_id (show Measurable (Prod.map N N) from
      (hN.comp measurable_fst).prodMk (hN.comp measurable_snd)),
    ← Measure.map_prod_map D D hN hN, Measure.map_id]
  rfl

/-- `Measure.map_prod_map` transfers two measurable readouts of one shared
field and two independent coordinates along equality of the field laws. -/
theorem shared_field_two_readout_product_law
    {Ω Ω' E B : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace E] [MeasurableSpace B]
    (P : Measure Ω) (P' : Measure Ω') (Q : Measure B)
    [SFinite P] [SFinite P'] [SFinite Q]
    (X : Ω → E) (Y : Ω' → E) (hX : Measurable X) (hY : Measurable Y)
    (hXY : IdentDistrib X Y P P') (R : E × B → ℝ)
    (hR : Measurable R) :
    IdentDistrib
      (fun p : Ω × (B × B) => (R (X p.1, p.2.1), R (X p.1, p.2.2)))
      (fun p : Ω' × (B × B) => (R (Y p.1, p.2.1), R (Y p.1, p.2.2)))
      (P.prod (Q.prod Q)) (P'.prod (Q.prod Q)) := by
  -- Adjoin both coordinates to the same field before applying either readout.
  have hp : IdentDistrib
      (fun p : Ω × (B × B) => (X p.1, p.2))
      (fun p : Ω' × (B × B) => (Y p.1, p.2))
      (P.prod (Q.prod Q)) (P'.prod (Q.prod Q)) := by
    refine ⟨((hX.comp measurable_fst).prodMk measurable_snd).aemeasurable,
      ((hY.comp measurable_fst).prodMk measurable_snd).aemeasurable, ?_⟩
    change Measure.map (Prod.map X id) _ = Measure.map (Prod.map Y id) _
    rw [← Measure.map_prod_map P (Q.prod Q) hX measurable_id,
      ← Measure.map_prod_map P' (Q.prod Q) hY measurable_id, hXY.map_eq]
  -- A single measurable map forms the ordered pair of readouts.
  have hm : Measurable (fun p : E × (B × B) =>
      (R (p.1, p.2.1), R (p.1, p.2.2))) :=
    (hR.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
      (hR.comp (measurable_fst.prodMk measurable_snd.snd))
  exact hp.comp hm

/-- `normalizedGreenField_identDistrib_of_whiteNoise` and
`normalizedGreenField_timeShift_identDistrib` transfer any measurable pair of
readouts from a white-noise field to a time-shifted model field. -/
theorem shared_green_two_readout_timeShift_law
    {Ω Ω' B : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace B] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (M : AppendixCExtension.SHEModel Ω') (Q : Measure B) [SFinite Q]
    (u : ℝ) (R : GreensCDRP.NormalizedGreenFunction × B → ℝ)
    (hR : Measurable R) :
    IdentDistrib
      (fun p : Ω × (B × B) => (R (Z p.1, p.2.1), R (Z p.1, p.2.2)))
      (fun p : Ω' × (B × B) =>
        (R ((M.green p.1).comp (greenTimeShift u), p.2.1),
         R ((M.green p.1).comp (greenTimeShift u), p.2.2)))
      (P.prod (Q.prod Q)) (M.probability.prod (Q.prod Q)) := by
  let := M.isProbability
  let : LocallyCompactSpace ↥GreensCDRP.timeOrderedQuadruples :=
    GreensCDRP.isClosed_orderedQuad.locallyCompactSpace
  -- The shifted field is measurable by evaluation of the original field.
  have hm : Measurable (fun ω => (M.green ω).comp (greenTimeShift u)) :=
    ContinuousMap.measurable_iff_eval.2 fun q =>
      (ContinuousMap.measurable_eval (greenTimeShift u q)).comp M.rnField.1
  -- Universal field law followed by stationarity supplies the shared law.
  have hlaw := (normalizedGreenField_identDistrib_of_whiteNoise P M.probability
    W M.noise hW M.whiteNoise Z M.green hZ M.rnField).trans
      (normalizedGreenField_timeShift_identDistrib M.probability M.noise
        M.whiteNoise M.green M.rnField u).symm
  exact shared_field_two_readout_product_law P M.probability Q Z
    (fun ω => (M.green ω).comp (greenTimeShift u)) hZ.1 hm hlaw R hR

/-- `shared_green_two_readout_timeShift_law` transfers the two literal
Brownian superposition ratios from times `(-u, 0)` to `(0, u)`. -/
theorem brownianGreenIntegral_two_ratio_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (M : AppendixCExtension.SHEModel Ω')
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (u : ℝ) (hu : 0 < u) (lam x y : ℝ) :
    IdentDistrib
      (fun p : Ω × (C(ℝ, ℝ) × C(ℝ, ℝ)) =>
        ((brownianGreenIntegral (-u) 0 (neg_lt_zero.mpr hu) lam y (Z p.1, p.2.1)).toReal /
         (brownianGreenIntegral (-u) 0 (neg_lt_zero.mpr hu) lam x (Z p.1, p.2.1)).toReal,
         (brownianGreenIntegral (-u) 0 (neg_lt_zero.mpr hu) lam y (Z p.1, p.2.2)).toReal /
         (brownianGreenIntegral (-u) 0 (neg_lt_zero.mpr hu) lam x (Z p.1, p.2.2)).toReal))
      (fun p : Ω' × (C(ℝ, ℝ) × C(ℝ, ℝ)) =>
        ((brownianGreenIntegral 0 u hu lam y (M.green p.1, p.2.1)).toReal /
         (brownianGreenIntegral 0 u hu lam x (M.green p.1, p.2.1)).toReal,
         (brownianGreenIntegral 0 u hu lam y (M.green p.1, p.2.2)).toReal /
         (brownianGreenIntegral 0 u hu lam x (M.green p.1, p.2.2)).toReal))
      (P.prod (Q.prod Q)) (M.probability.prod (Q.prod Q)) := by
  -- The two ratios are measurable readouts of the same field and distinct paths.
  let R : GreensCDRP.NormalizedGreenFunction × C(ℝ, ℝ) → ℝ := fun p =>
    (brownianGreenIntegral (-u) 0 (neg_lt_zero.mpr hu) lam y p).toReal /
    (brownianGreenIntegral (-u) 0 (neg_lt_zero.mpr hu) lam x p).toReal
  have hR : Measurable R :=
    (measurable_brownianGreenIntegral _ _ _ _ _).ennreal_toReal.div
      (measurable_brownianGreenIntegral _ _ _ _ _).ennreal_toReal
  have h := shared_green_two_readout_timeShift_law P W hW Z hZ M Q u R hR
  -- Translation preserves the heat duration and the Brownian exponential weights.
  simpa only [R, brownianGreenIntegral_timeShift, neg_add_cancel, zero_add] using h

/-- `brownianStartValue_solution` transfers the shared-noise pair of physical
Brownian-start ratios to the literal integral pair. -/
theorem brownian_start_two_ratio_integral_law
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZm : Measurable Z)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (V : BrownianStartFamily Ω) (u : ℝ) (hu : 0 < u) (lam x y : ℝ)
    (hV : ∀ᵐ p ∂P.prod Q, is_brownian_start_solution (Z p.1) p.2 lam (-u)
      (V (-u, lam) p)) :
    IdentDistrib
      (fun p : Ω × (C(ℝ, ℝ) × C(ℝ, ℝ)) =>
        (brownianStartValue (-u) (V (-u, lam) (p.1, p.2.1)) 0 ((neg_lt_zero.mpr hu).le) y /
          brownianStartValue (-u) (V (-u, lam) (p.1, p.2.1)) 0 ((neg_lt_zero.mpr hu).le) x,
         brownianStartValue (-u) (V (-u, lam) (p.1, p.2.2)) 0 ((neg_lt_zero.mpr hu).le) y /
          brownianStartValue (-u) (V (-u, lam) (p.1, p.2.2)) 0 ((neg_lt_zero.mpr hu).le) x))
      (fun p : Ω × (C(ℝ, ℝ) × C(ℝ, ℝ)) =>
        ((brownianGreenIntegral (-u) 0 (neg_lt_zero.mpr hu) lam y (Z p.1, p.2.1)).toReal /
         (brownianGreenIntegral (-u) 0 (neg_lt_zero.mpr hu) lam x (Z p.1, p.2.1)).toReal,
         (brownianGreenIntegral (-u) 0 (neg_lt_zero.mpr hu) lam y (Z p.1, p.2.2)).toReal /
         (brownianGreenIntegral (-u) 0 (neg_lt_zero.mpr hu) lam x (Z p.1, p.2.2)).toReal))
      (P.prod (Q.prod Q)) (P.prod (Q.prod Q)) := by
  let F : Ω × (C(ℝ, ℝ) × C(ℝ, ℝ)) → ℝ × ℝ := fun p =>
    ((brownianGreenIntegral (-u) 0 (neg_lt_zero.mpr hu) lam y (Z p.1, p.2.1)).toReal /
     (brownianGreenIntegral (-u) 0 (neg_lt_zero.mpr hu) lam x (Z p.1, p.2.1)).toReal,
     (brownianGreenIntegral (-u) 0 (neg_lt_zero.mpr hu) lam y (Z p.1, p.2.2)).toReal /
     (brownianGreenIntegral (-u) 0 (neg_lt_zero.mpr hu) lam x (Z p.1, p.2.2)).toReal)
  have hm (i : Bool) : Measurable (fun p : Ω × (C(ℝ, ℝ) × C(ℝ, ℝ)) =>
      (Z p.1, if i then p.2.1 else p.2.2)) := by
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (hZm.comp measurable_fst).prodMk measurable_snd.snd
    · exact (hZm.comp measurable_fst).prodMk measurable_snd.fst
  have hread : Measurable (fun p : GreensCDRP.NormalizedGreenFunction × C(ℝ, ℝ) =>
      (brownianGreenIntegral (-u) 0 (neg_lt_zero.mpr hu) lam y p).toReal /
      (brownianGreenIntegral (-u) 0 (neg_lt_zero.mpr hu) lam x p).toReal) :=
    (measurable_brownianGreenIntegral _ _ _ _ _).ennreal_toReal.div
      (measurable_brownianGreenIntegral _ _ _ _ _).ennreal_toReal
  have hF : Measurable F := (hread.comp (hm true)).prodMk (hread.comp (hm false))
  -- Project each Brownian coordinate while preserving the shared source law.
  have hp1 := (MeasurePreserving.id P).prod
    (measurePreserving_fst (μ := Q) (ν := Q))
  have hp2 := (MeasurePreserving.id P).prod
    (measurePreserving_snd (μ := Q) (ν := Q))
  have h1 := hp1.quasiMeasurePreserving.ae hV
  have h2 := hp2.quasiMeasurePreserving.ae hV
  apply (IdentDistrib.of_ae_eq hF.aemeasurable ?_).symm
  filter_upwards [h1, h2] with p hp1 hp2
  -- The same physical certificate identifies numerator and denominator on each path.
  dsimp only [F, Prod.map, id] at *
  rw [brownianStartValue_eq_brownianGreenIntegral _ _ _ _ y _ _ _ hp1,
    brownianStartValue_eq_brownianGreenIntegral _ _ _ _ x _ _ _ hp1,
    brownianStartValue_eq_brownianGreenIntegral _ _ _ _ y _ _ _ hp2,
    brownianStartValue_eq_brownianGreenIntegral _ _ _ _ x _ _ _ hp2]

private theorem measurable_sols_ratio
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (u : ℝ) (hu : 0 < u) (x y : ℝ) :
    Measurable (fun z : AppendixCExtension.Sample M × AppendixCExtension.State =>
      (AppendixCExtension.sols M 0 ⟨u, hu.le⟩ z.1 z.2).1.1 y /
      (AppendixCExtension.sols M 0 ⟨u, hu.le⟩ z.1 z.2).1.1 x) := by
  -- State evaluations are measurable after the measurable evolution map.
  have hsol : Measurable (fun z : AppendixCExtension.Sample M × AppendixCExtension.State =>
      AppendixCExtension.sols M 0 ⟨u, hu.le⟩ z.1 z.2) :=
    ((AppendixCExtension.readouts_measurable_provider M).1 0).2 ⟨u, hu.le⟩
  have heval (q : ℝ) : Measurable (fun f : AppendixCExtension.State => f.1.1 q) :=
    AppendixCExtension.continuous_profile_value_provider.measurable.comp
      (continuous_subtype_val.measurable.prodMk measurable_const)
  exact ((heval y).comp hsol).div ((heval x).comp hsol)

private theorem measurable_shared_pair {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] {f : A × B → C} (hf : Measurable f) :
    Measurable (fun z : A × (B × B) => (f (z.1, z.2.1), f (z.1, z.2.2))) := by
  -- The two coordinate projections retain the same first component.
  exact (hf.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk
    (hf.comp (measurable_fst.prodMk measurable_snd.snd))

private theorem measurable_sols_two_ratios
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (u : ℝ) (hu : 0 < u) (x y : ℝ) :
    Measurable (fun z : AppendixCExtension.Sample M ×
      (AppendixCExtension.State × AppendixCExtension.State) =>
      ((AppendixCExtension.sols M 0 ⟨u, hu.le⟩ z.1 z.2.1).1.1 y /
       (AppendixCExtension.sols M 0 ⟨u, hu.le⟩ z.1 z.2.1).1.1 x,
       (AppendixCExtension.sols M 0 ⟨u, hu.le⟩ z.1 z.2.2).1.1 y /
       (AppendixCExtension.sols M 0 ⟨u, hu.le⟩ z.1 z.2.2).1.1 x)) := by
  -- Both evaluations use the same sample and their respective states.
  exact measurable_shared_pair (measurable_sols_ratio M u hu x y)

/-- `brownian_sample_two_domain_product_law`, `brownian_sample_two_state_product_law`
and `brownian_restart_state_ratio_pointwise` identify the two literal
superposition ratios with the two evolved state ratios on one model sample. -/
theorem brownian_model_two_ratio_integral_law
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
    (u : ℝ) (hu : 0 < u) (lam x y : ℝ) :
    IdentDistrib
      (fun p : Ω × (C(ℝ, ℝ) × C(ℝ, ℝ)) =>
        ((brownianGreenIntegral 0 u hu lam y (M.green p.1, p.2.1)).toReal /
         (brownianGreenIntegral 0 u hu lam x (M.green p.1, p.2.1)).toReal,
         (brownianGreenIntegral 0 u hu lam y (M.green p.1, p.2.2)).toReal /
         (brownianGreenIntegral 0 u hu lam x (M.green p.1, p.2.2)).toReal))
      (fun p : AppendixCExtension.Sample M × (AppendixCExtension.State × AppendixCExtension.State) =>
        ((AppendixCExtension.sols M 0 ⟨u, hu.le⟩ p.1 p.2.1).1.1 y /
         (AppendixCExtension.sols M 0 ⟨u, hu.le⟩ p.1 p.2.1).1.1 x,
         (AppendixCExtension.sols M 0 ⟨u, hu.le⟩ p.1 p.2.2).1.1 y /
         (AppendixCExtension.sols M 0 ⟨u, hu.le⟩ p.1 p.2.2).1.1 x))
      (M.probability.prod (Q.prod Q))
      ((AppendixCExtension.sampleProbability M).prod
        ((brownianStateLaw Q lam).prod (brownianStateLaw Q lam))) := by
  let := M.isProbability
  let := (AppendixCExtension.sample_probability_provider M).2.1
  let D := Measure.comap (Subtype.val : brownianProfileDomain lam → C(ℝ, ℝ)) Q
  let A := (AppendixCExtension.sampleProbability M).prod (D.prod D)
  let E : AppendixCExtension.Sample M × (brownianProfileDomain lam × brownianProfileDomain lam) →
      Ω × (C(ℝ, ℝ) × C(ℝ, ℝ)) := fun z => (z.1.1, (z.2.1.1, z.2.2.1))
  let N : brownianProfileDomain lam → AppendixCExtension.State := fun b =>
    AppendixCExtension.normalize ⟨fun q => KPZInvariance.initialProfile b.1 lam q, b.2⟩
  let J : AppendixCExtension.Sample M × (brownianProfileDomain lam × brownianProfileDomain lam) →
      AppendixCExtension.Sample M × (AppendixCExtension.State × AppendixCExtension.State) :=
    fun z => (z.1, (N z.2.1, N z.2.2))
  let R : Ω × (C(ℝ, ℝ) × C(ℝ, ℝ)) → ℝ × ℝ := fun p =>
    ((brownianGreenIntegral 0 u hu lam y (M.green p.1, p.2.1)).toReal /
     (brownianGreenIntegral 0 u hu lam x (M.green p.1, p.2.1)).toReal,
     (brownianGreenIntegral 0 u hu lam y (M.green p.1, p.2.2)).toReal /
     (brownianGreenIntegral 0 u hu lam x (M.green p.1, p.2.2)).toReal)
  let S : AppendixCExtension.Sample M × (AppendixCExtension.State × AppendixCExtension.State) → ℝ × ℝ := fun p =>
    ((AppendixCExtension.sols M 0 ⟨u, hu.le⟩ p.1 p.2.1).1.1 y /
     (AppendixCExtension.sols M 0 ⟨u, hu.le⟩ p.1 p.2.1).1.1 x,
     (AppendixCExtension.sols M 0 ⟨u, hu.le⟩ p.1 p.2.2).1.1 y /
     (AppendixCExtension.sols M 0 ⟨u, hu.le⟩ p.1 p.2.2).1.1 x)
  have hE : Measurable E := measurable_fst.subtype_coe.prodMk
    (measurable_snd.fst.subtype_coe.prodMk measurable_snd.snd.subtype_coe)
  have hN : Measurable N := measurable_brownian_normalized_profile lam
  have hJ : Measurable J := measurable_fst.prodMk
    ((hN.comp measurable_snd.fst).prodMk (hN.comp measurable_snd.snd))
  have hE_map : Measure.map E A = M.probability.prod (Q.prod Q) :=
    brownian_sample_two_domain_product_law M Q hQ lam
  have hJ_map : Measure.map J A = (AppendixCExtension.sampleProbability M).prod
      ((brownianStateLaw Q lam).prod (brownianStateLaw Q lam)) :=
    brownian_sample_two_state_product_law M Q hQ lam
  -- Readout measurability comes from the literal integral and state evaluations.
  have hread : Measurable (fun p : GreensCDRP.NormalizedGreenFunction × C(ℝ, ℝ) =>
      (brownianGreenIntegral 0 u hu lam y p).toReal /
      (brownianGreenIntegral 0 u hu lam x p).toReal) :=
    (measurable_brownianGreenIntegral _ _ _ _ _).ennreal_toReal.div
      (measurable_brownianGreenIntegral _ _ _ _ _).ennreal_toReal
  have hR : Measurable R :=
    (hread.comp ((M.rnField.1.comp measurable_fst).prodMk measurable_snd.fst)).prodMk
    (hread.comp ((M.rnField.1.comp measurable_fst).prodMk measurable_snd.snd))
  have hS : Measurable S := measurable_sols_two_ratios M u hu x y
  -- Pull both physical certificates back through the common sample and path map.
  have hd := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider Q (fun b => b)).mp hQ
  obtain ⟨V, _, hV⟩ := exists_measurable_brownian_start_family_provider M.probability
    M.noise M.whiteNoise M.green M.rnField Q hd
  have hp1 := (MeasurePreserving.id M.probability).prod
    (measurePreserving_fst (μ := Q) (ν := Q))
  have hp2 := (MeasurePreserving.id M.probability).prod
    (measurePreserving_snd (μ := Q) (ν := Q))
  have hEP : MeasurePreserving E A (M.probability.prod (Q.prod Q)) := ⟨hE, hE_map⟩
  have h1 := hEP.quasiMeasurePreserving.ae (hp1.quasiMeasurePreserving.ae (hV 0 lam))
  have h2 := hEP.quasiMeasurePreserving.ae (hp2.quasiMeasurePreserving.ae (hV 0 lam))
  have heq : (R ∘ E) =ᵐ[A] (S ∘ J) := by
    filter_upwards [h1, h2] with z hz1 hz2
    change is_brownian_start_solution (M.green z.1.1) z.2.1.1 lam 0 _ at hz1
    change is_brownian_start_solution (M.green z.1.1) z.2.2.1 lam 0 _ at hz2
    dsimp only [E, J, N, R, S, Function.comp_apply]
    exact Prod.ext
      (brownian_restart_state_ratio_pointwise M lam z.2.1 z.1 _ hz1 u hu x y).symm
      (brownian_restart_state_ratio_pointwise M lam z.2.2 z.1 _ hz2 u hu x y).symm
  -- Push the almost-sure pair equality through the two actual product laws.
  change IdentDistrib R S (M.probability.prod (Q.prod Q)) _
  refine ⟨hR.aemeasurable, hS.aemeasurable, ?_⟩
  calc
    Measure.map R (M.probability.prod (Q.prod Q)) = Measure.map (R ∘ E) A := by
      rw [← Measure.map_map hR hE, hE_map]
    _ = Measure.map (S ∘ J) A := Measure.map_congr heq
    _ = Measure.map S _ := by rw [← Measure.map_map hS hJ, hJ_map]

/-- `brownian_start_two_ratio_integral_law`, `brownianGreenIntegral_two_ratio_law`,
and `brownian_model_two_ratio_integral_law` transfer the physical pair of
Brownian-start ratios to the evolved states with one shared noise sample. -/
theorem brownian_shared_noise_coupling_law_transfer
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (M : AppendixCExtension.SHEModel Ω')
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
    (V : BrownianStartFamily Ω) (u : ℝ) (hu : 0 < u) (lam x y : ℝ)
    (hV : ∀ᵐ p ∂P.prod Q, is_brownian_start_solution (Z p.1) p.2 lam (-u)
      (V (-u, lam) p)) :
    IdentDistrib
      (fun p : Ω × (C(ℝ, ℝ) × C(ℝ, ℝ)) =>
        (brownianStartValue (-u) (V (-u, lam) (p.1, p.2.1)) 0 (neg_lt_zero.mpr hu).le y /
          brownianStartValue (-u) (V (-u, lam) (p.1, p.2.1)) 0 (neg_lt_zero.mpr hu).le x,
         brownianStartValue (-u) (V (-u, lam) (p.1, p.2.2)) 0 (neg_lt_zero.mpr hu).le y /
          brownianStartValue (-u) (V (-u, lam) (p.1, p.2.2)) 0 (neg_lt_zero.mpr hu).le x))
      (fun p : AppendixCExtension.Sample M × (AppendixCExtension.State × AppendixCExtension.State) =>
        ((AppendixCExtension.sols M 0 ⟨u, hu.le⟩ p.1 p.2.1).1.1 y /
         (AppendixCExtension.sols M 0 ⟨u, hu.le⟩ p.1 p.2.1).1.1 x,
         (AppendixCExtension.sols M 0 ⟨u, hu.le⟩ p.1 p.2.2).1.1 y /
         (AppendixCExtension.sols M 0 ⟨u, hu.le⟩ p.1 p.2.2).1.1 x))
      (P.prod (Q.prod Q))
      ((AppendixCExtension.sampleProbability M).prod
        ((brownianStateLaw Q lam).prod (brownianStateLaw Q lam))) := by
  -- Identify the physical pair with the literal superposition ratios.
  have hphysical := brownian_start_two_ratio_integral_law P Z hZ.1 Q V u hu lam x y hV
  -- Translate the common Green field, then identify the actual evolved states.
  exact hphysical.trans ((brownianGreenIntegral_two_ratio_law P W hW Z hZ M Q u hu lam x y).trans
    (brownian_model_two_ratio_integral_law M Q hQ u hu lam x y))

end KPZErgodicity

end
