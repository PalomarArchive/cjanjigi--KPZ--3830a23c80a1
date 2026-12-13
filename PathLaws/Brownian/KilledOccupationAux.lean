module

public import PathLaws.Frozen.BI.P9KilledOccupation.IntervalPotentialOccupation
public import PathLaws.Frozen.BI.P9KilledOccupation.OrderedKilledPotentialOccupation
public import PathLaws.Frozen.BI.P9KilledOccupation.KilledPotentialOccupation
public import PathLaws.Frozen.BI.P9KilledOccupation.KilledSurvivalEvent
public import PathLaws.Frozen.BI.P9KilledOccupation.VarianceTwoPathEvalReal

public import PathLaws.Brownian.KilledHalfLine
public import PathLaws.Brownian.OccupationExponential

@[expose] public section

namespace PathLaws
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
attribute [local instance] Measure.Subtype.measureSpace

/-- The first-zero time is jointly measurable in the start and path,
as required for killed conditioning in [BI-4.7]. -/
theorem KilledOccupationAux.measurable_firstZeroTime_joint :
    Measurable (fun p : ℝ≥0 × C(ℝ≥0, ℝ) => firstZeroTime p.1 p.2) := by
  apply measurable_of_Iic
  intro t
  cases t with
  | top => simp only [Iic_top, preimage_univ, MeasurableSet.univ]
  | coe t =>
    have hc : IsClosed {p : ℝ≥0 × C(ℝ≥0, ℝ) | ∃ u : Icc (0 : ℝ≥0) t, varianceTwoPathEval p.1 u p.2 = 0} := by
      have hp := isClosedMap_fst_of_compactSpace {q : (ℝ≥0 × C(ℝ≥0, ℝ)) × Icc (0 : ℝ≥0) t |
          varianceTwoPathEval q.1.1 q.2 q.1.2 = 0}
        (isClosed_eq (by unfold varianceTwoPathEval; fun_prop) continuous_const)
      convert hp using 1
      ext p
      exact ⟨fun ⟨u, hu⟩ => ⟨(p, u), hu, rfl⟩, fun ⟨⟨q, u⟩, hu, hqp⟩ => hqp ▸ ⟨u, hu⟩⟩
    convert hc.measurableSet using 1
    ext p
    rw [mem_preimage, mem_Iic, firstZeroTime,
      hittingAfter_le_iff_hitBy (varianceTwoPathEval p.1) ({0} : Set ℝ) isClosed_singleton t p.2
        (continuous_const.add (continuous_const.mul p.2.continuous))]
    exact ⟨fun ⟨u, hu, hroot⟩ => ⟨⟨u, zero_le, hu⟩, hroot⟩, fun ⟨u, hroot⟩ => ⟨u, u.2.2, hroot⟩⟩

/-- The first-zero time is measurable in the path; [BI-4.7]. -/
theorem KilledOccupationAux.measurable_firstZeroTime (a : ℝ≥0) : Measurable (firstZeroTime a) :=
  measurable_firstZeroTime_joint.comp (measurable_const.prodMk measurable_id)

/-- Measurable killed-path integration helper for [BI-4.7]. -/
theorem KilledOccupationAux.killed_endpoint_lintegral (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (v : Ioi (0 : ℝ)) (a : ℝ≥0)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ w in killedSurvivalEvent a v.1.toNNReal, f (varianceTwoPathEval a v.1.toNNReal w) ∂W.toMeasure) =
      ∫⁻ b : ℝ in Ioi 0, f b * ENNReal.ofReal (killedHalfLineDensity v a b) := by
  let D := varianceTwoPathEval a v.1.toNNReal
  have hD : Measurable D := measurable_const.add (measurable_const.mul (ContinuousMap.measurable_eval _))
  have hd : Measurable (fun b => ENNReal.ofReal (killedHalfLineDensity v a b)) := by
      unfold killedHalfLineDensity
      exact (Measurable.indicator (by fun_prop) measurableSet_Ioi).ennreal_ofReal
  -- The endpoint-set law identifies the entire surviving endpoint measure.
  have hlaw : (W.toMeasure.restrict (killedSurvivalEvent a v.1.toNNReal)).map D =
      volume.withDensity (fun b => ENNReal.ofReal (killedHalfLineDensity v a b)) := by
    ext A hA
    rw [Measure.map_apply hD hA, Measure.restrict_apply (hA.preimage hD), withDensity_apply _ hA]
    have hset : D ⁻¹' A ∩ killedSurvivalEvent a v.1.toNNReal = survivalEndpointEvent v a A := by
      ext w
      exact and_comm
    rw [hset, (brownian_killedHalfLine_transition_provider W hW v a A hA).2]
    exact ofReal_integral_eq_lintegral_ofReal (killedHalfLineDensity_subprobability_provider v a).2.1.integrableOn
      (Filter.Eventually.of_forall fun b =>
        (killedHalfLineDensity_subprobability_provider v a).1 b)
  -- Integrate the test function and remove the zero density outside the half-line.
  rw [← lintegral_map hf hD, hlaw, lintegral_withDensity_eq_lintegral_mul volume hd hf]
  rw [← lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro b
  change ENNReal.ofReal (killedHalfLineDensity v a b) * f b =
    (Ioi (0 : ℝ)).indicator (fun b => f b * ENNReal.ofReal (killedHalfLineDensity v a b)) b
  by_cases hb : b ∈ Ioi (0 : ℝ)
  · rw [indicator_of_mem hb]
    exact mul_comm _ _
  · rw [indicator_of_notMem hb, killedHalfLineDensity, indicator_of_notMem hb,
      ENNReal.ofReal_zero, zero_mul]

/-- Measurable killed-path integration helper for [BI-4.7]. -/
theorem KilledOccupationAux.killed_occupation_expectation (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (V : ℝ → ℝ≥0) (hV : Measurable V) (a : ℝ≥0) :
    (∫⁻ w, killedPotentialOccupation V a w ∂W.toMeasure) = ∫⁻ b : ℝ in Ioi 0, (V b : ℝ≥0∞) *
        ENNReal.ofReal (halfLineGreenKernel a b.toNNReal) := by
  let F : Ioi (0 : ℝ) × C(ℝ≥0, ℝ) → ℝ≥0∞ := fun p =>
    {q : Ioi (0 : ℝ) × C(ℝ≥0, ℝ) | (q.1.1.toNNReal : WithTop ℝ≥0) < firstZeroTime a q.2}.indicator
      (fun q => (V (varianceTwoPathEval a q.1.1.toNNReal q.2) : ℝ≥0∞)) p
  have hF : Measurable F := by
    apply Measurable.indicator
    · apply Measurable.coe_nnreal_ennreal
      apply hV.comp
      unfold varianceTwoPathEval
      fun_prop
    · exact measurableSet_lt (by fun_prop)
        ((KilledOccupationAux.measurable_firstZeroTime a).comp measurable_snd)
  have hpath (w : C(ℝ≥0, ℝ)) : killedPotentialOccupation V a w = ∫⁻ v : Ioi (0 : ℝ), F (v, w) := by
    change killedPotentialOccupation V a w = ∫⁻ v : Ioi (0 : ℝ),
        {u : ℝ | (u.toNNReal : WithTop ℝ≥0) < firstZeroTime a w}.indicator
          (fun u => (V (varianceTwoPathEval a u.toNNReal w) : ℝ≥0∞)) v.1
    rw [Measure.Subtype.volume_def]
    rw [lintegral_subtype_comap (μ := (volume : Measure ℝ)) measurableSet_Ioi
      (fun v : ℝ => {u : ℝ | (u.toNNReal : WithTop ℝ≥0) < firstZeroTime a w}.indicator
        (fun u => (V (varianceTwoPathEval a u.toNNReal w) : ℝ≥0∞)) v)]
    rw [lintegral_indicator (measurableSet_lt (by fun_prop) measurable_const)]
    rw [killedPotentialOccupation, Measure.restrict_restrict (measurableSet_lt (by fun_prop) measurable_const)]
    have he : {v : ℝ | 0 < v ∧ (v.toNNReal : WithTop ℝ≥0) < firstZeroTime a w} =
        {v : ℝ | (v.toNNReal : WithTop ℝ≥0) < firstZeroTime a w} ∩ Ioi 0 := by
      ext v
      exact and_comm
    rw [he]
  have hinner (v : Ioi (0 : ℝ)) : (∫⁻ w, F (v, w) ∂W.toMeasure) = ∫⁻ b : ℝ in Ioi 0, (V b : ℝ≥0∞) *
          ENNReal.ofReal (killedHalfLineDensity v a b) := by
    change (∫⁻ w, (killedSurvivalEvent a v.1.toNNReal).indicator
      (fun w => (V (varianceTwoPathEval a v.1.toNNReal w) : ℝ≥0∞)) w ∂W.toMeasure) = _
    rw [lintegral_indicator (show MeasurableSet (killedSurvivalEvent a v.1.toNNReal) from
      measurableSet_lt measurable_const (KilledOccupationAux.measurable_firstZeroTime a))]
    exact KilledOccupationAux.killed_endpoint_lintegral W hW v a (fun b => (V b : ℝ≥0∞)) hV.coe_nnreal_ennreal
  have hd : Measurable (fun p : Ioi (0 : ℝ) × ℝ =>
      (V p.2 : ℝ≥0∞) * ENNReal.ofReal (killedHalfLineDensity p.1 a p.2)) := by
    apply (hV.comp measurable_snd).coe_nnreal_ennreal.mul
    unfold killedHalfLineDensity
    apply Measurable.ennreal_ofReal
    apply Measurable.indicator
    · fun_prop
    · exact measurableSet_Ioi.preimage measurable_snd
  -- Tonelli exchanges the time, path, and spatial integrals.
  calc
    _ = ∫⁻ w, (∫⁻ v : Ioi (0 : ℝ), F (v, w)) ∂W.toMeasure := by
      apply lintegral_congr
      exact hpath
    _ = ∫⁻ v : Ioi (0 : ℝ), ∫⁻ w, F (v, w) ∂W.toMeasure :=
      lintegral_lintegral_swap (hF.comp measurable_swap).aemeasurable
    _ = ∫⁻ v : Ioi (0 : ℝ), ∫⁻ b : ℝ in Ioi 0, (V b : ℝ≥0∞) * ENNReal.ofReal (killedHalfLineDensity v a b) := by
      apply lintegral_congr
      exact hinner
    _ = ∫⁻ b : ℝ in Ioi 0, ∫⁻ v : Ioi (0 : ℝ), (V b : ℝ≥0∞) * ENNReal.ofReal (killedHalfLineDensity v a b) :=
      lintegral_lintegral_swap hd.aemeasurable
    _ = _ := by
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro b hb
      dsimp only
      have hdv : Measurable (fun v : Ioi (0 : ℝ) =>
          ENNReal.ofReal (killedHalfLineDensity v a b)) := by
        unfold killedHalfLineDensity
        by_cases hb : b ∈ Ioi (0 : ℝ)
        · simp only [indicator_of_mem hb]
          fun_prop
        · simp only [indicator_of_notMem hb, ENNReal.ofReal_zero]
          exact measurable_const
      rw [lintegral_const_mul _ hdv]
      congr 1
      -- The common Green identity evaluates the positive-time integral.
      have hb' : (b.toNNReal : ℝ) = b := Real.coe_toNNReal b hb.le
      conv_lhs => rw [← hb']
      exact lintegral_killedHalfLineDensity_positiveTime a b.toNNReal

/-- Integrating the killed transition against a potential is bounded by
its first spatial moment, uniformly in the starting point; [BI-4.7]. -/
theorem KilledOccupationAux.integrated_kernel_le (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmoment : IntegrableOn (fun b : ℝ => b * (V b : ℝ)) (Ioi 0) volume)
    (a : ℝ≥0) :
    (∫⁻ v : Ioi (0 : ℝ), ∫⁻ b : ℝ in Ioi 0, (V b : ℝ≥0∞) * ENNReal.ofReal (killedHalfLineDensity v a b)) ≤
      ENNReal.ofReal (∫ b : ℝ in Ioi 0, b * (V b : ℝ)) := by
  have hd : Measurable (fun p : Ioi (0 : ℝ) × ℝ =>
      (V p.2 : ℝ≥0∞) * ENNReal.ofReal (killedHalfLineDensity p.1 a p.2)) := by
    apply (hV.comp measurable_snd).coe_nnreal_ennreal.mul
    unfold killedHalfLineDensity
    apply Measurable.ennreal_ofReal
    exact (by fun_prop : Measurable (fun p : Ioi (0 : ℝ) × ℝ =>
      gaussianPDFReal 0 (2 * p.1.1.toNNReal) (p.2 - a) - gaussianPDFReal 0 (2 * p.1.1.toNNReal) (p.2 + a))).indicator
          (measurableSet_Ioi.preimage measurable_snd)
  rw [lintegral_lintegral_swap hd.aemeasurable, ofReal_integral_eq_lintegral_ofReal hmoment
      (ae_restrict_of_forall_mem measurableSet_Ioi fun b hb =>
        mul_nonneg hb.le (V b).coe_nonneg)]
  apply setLIntegral_mono' measurableSet_Ioi
  intro b hb
  have hdv : Measurable (fun v : Ioi (0 : ℝ) =>
      ENNReal.ofReal (killedHalfLineDensity v a b)) := by
    unfold killedHalfLineDensity
    simp only [indicator_of_mem hb]
    fun_prop
  rw [lintegral_const_mul _ hdv]
  have he : (∫⁻ v : Ioi (0 : ℝ), ENNReal.ofReal (killedHalfLineDensity v a b)) =
      ENNReal.ofReal (halfLineGreenKernel a b.toNNReal) := by
    conv_lhs => rw [← Real.coe_toNNReal b hb.le]
    exact lintegral_killedHalfLineDensity_positiveTime a b.toNNReal
  rw [he, ENNReal.ofReal_mul hb.le, ENNReal.ofReal_coe_nnreal]
  have hle := (halfLineGreenKernel_nonneg_le_provider a b.toNNReal).2
  rw [Real.coe_toNNReal b hb.le] at hle
  exact (mul_le_mul le_rfl (ENNReal.ofReal_le_ofReal hle) (by positivity) (by positivity)).trans_eq (mul_comm _ _)

/-- Ordering the time insertions produces the factorial occupation
expansion, pathwise and including order zero; [BI-4.7]. -/
theorem KilledOccupationAux.killed_pow_eq_ordered (V : ℝ → ℝ≥0) (hV : Measurable V) (a : ℝ≥0) (w : C(ℝ≥0, ℝ)) (n : ℕ) :
    killedPotentialOccupation V a w ^ n = (n.factorial : ℝ≥0∞) * orderedKilledPotentialOccupation V a w n := by
  let S := {v : ℝ | 0 < v ∧ (v.toNNReal : WithTop ℝ≥0) < firstZeroTime a w}
  have hf : Measurable (fun v : ℝ => (V (varianceTwoPathEval a v.toNNReal w) : ℝ≥0∞)) := by
    apply Measurable.coe_nnreal_ennreal
    apply hV.comp
    unfold varianceTwoPathEval
    fun_prop
  have h := OccupationExponentialAux.pow_lintegral_eq_factorial_ordered (volume.restrict S) _ hf n
  have hmono : MeasurableSet {u : Fin n → ℝ | StrictMono u} := by
    simp only [StrictMono, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  rw [← Measure.restrict_pi_pi, Measure.restrict_restrict hmono] at h
  have hset : {u : Fin n → ℝ | StrictMono u} ∩ univ.pi (fun _ : Fin n => S) =
      {v : Fin n → ℝ | StrictMono v ∧ ∀ i, 0 < v i ∧ ((v i).toNNReal : WithTop ℝ≥0) < firstZeroTime a w} := by
    ext u
    simp only [S, mem_inter_iff, mem_univ_pi, mem_ofPred_eq]
  rw [hset] at h
  exact h

/-- Strict survival is measurable in the observed past; [BI-4.7]. -/
theorem KilledOccupationAux.measurableSet_survival_past (a s : ℝ≥0) :
    MeasurableSet[brownianNaturalFiltration s] (killedSurvivalEvent a s) := by
  have ha : Adapted brownianNaturalFiltration (varianceTwoPathEval a) := by
    intro u
    have hu : Measurable[brownianNaturalFiltration u] (fun w : C(ℝ≥0, ℝ) => w u) := by
      apply measurable_iff_comap_le.mpr
      exact le_iSup₂_of_le u le_rfl le_rfl
    exact measurable_const.add (measurable_const.mul hu)
  have hh := measurableSet_hit_of_continuous_provider brownianNaturalFiltration
    (varianceTwoPathEval a) {0} s isClosed_singleton
    (fun w => continuous_const.add (continuous_const.mul w.continuous)) ha
  have hset : killedSurvivalEvent a s = (hitBy (varianceTwoPathEval a) {0} s)ᶜ := by
    ext w
    exact lt_iff_not_ge.trans
      (not_congr (hittingAfter_le_iff_hitBy (varianceTwoPathEval a) ({0} : Set ℝ) isClosed_singleton s w
        (continuous_const.add (continuous_const.mul w.continuous))))
  rw [hset]
  exact hh.compl

/-- The potential insertion with its positive-time survival guard, for
the ordered-time induction of [BI-4.7]. -/
noncomputable def KilledOccupationAux.insertion (V : ℝ → ℝ≥0) (a : ℝ≥0) (t : ℝ) (w : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  {p : ℝ × C(ℝ≥0, ℝ) | 0 < p.1 ∧ (p.1.toNNReal : WithTop ℝ≥0) < firstZeroTime a p.2}.indicator
      (fun p => (V (varianceTwoPathEval a p.1.toNNReal p.2) : ℝ≥0∞)) (t, w)

/-- The guarded insertion is jointly measurable in time and path;
this permits Tonelli in [BI-4.7]. -/
theorem KilledOccupationAux.measurable_insertion (V : ℝ → ℝ≥0) (hV : Measurable V) (a : ℝ≥0) :
    Measurable (Function.uncurry (insertion V a)) := by
  apply Measurable.indicator
  · apply Measurable.coe_nnreal_ennreal
    apply hV.comp
    unfold varianceTwoPathEval
    fun_prop
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt (by fun_prop) ((measurable_firstZeroTime a).comp measurable_snd))

/-- At an observed time the guarded insertion belongs to the observed
past, as needed for the induction of [BI-4.7]. -/
theorem KilledOccupationAux.measurable_insertion_past (V : ℝ → ℝ≥0) (hV : Measurable V) (a : ℝ≥0) (t : ℝ) :
    Measurable[brownianNaturalFiltration t.toNNReal] (insertion V a t) := by
  by_cases ht : 0 < t
  · have he : Measurable[brownianNaturalFiltration t.toNNReal]
        (fun w : C(ℝ≥0, ℝ) => w t.toNNReal) := by
      apply measurable_iff_comap_le.mpr
      exact le_iSup₂_of_le t.toNNReal le_rfl le_rfl
    have hf : Measurable[brownianNaturalFiltration t.toNNReal] ((killedSurvivalEvent a t.toNNReal).indicator
          (fun w => (V (varianceTwoPathEval a t.toNNReal w) : ℝ≥0∞))) := ((hV.comp (measurable_const.add (measurable_const.mul he))).coe_nnreal_ennreal).indicator
      (measurableSet_survival_past a t.toNNReal)
    convert hf using 1
    funext w
    unfold insertion
    by_cases hw : w ∈ killedSurvivalEvent a t.toNNReal
    · have hp : (t, w) ∈ {p : ℝ × C(ℝ≥0, ℝ) | 0 < p.1 ∧
          (p.1.toNNReal : WithTop ℝ≥0) < firstZeroTime a p.2} := ⟨ht, hw⟩
      rw [indicator_of_mem hp, indicator_of_mem hw]
    · have hp : (t, w) ∉ {p : ℝ × C(ℝ≥0, ℝ) | 0 < p.1 ∧
          (p.1.toNNReal : WithTop ℝ≥0) < firstZeroTime a p.2} := fun h => hw h.2
      rw [indicator_of_notMem hp, indicator_of_notMem hw]
  · have hz : insertion V a t = 0 := by
      funext w
      exact indicator_of_notMem (fun h => ht h.1) _
    rw [hz]
    exact measurable_const

/-- The guarded insertion in P7's ordered integral is exactly the
ordered killed occupation of [BI-4.7]. -/
theorem KilledOccupationAux.orderedAfter_eq (V : ℝ → ℝ≥0) (a : ℝ≥0) (w : C(ℝ≥0, ℝ)) (n : ℕ) :
    OccupationExponential.orderedAfter volume (insertion V a) n (0 : ℝ) w =
      orderedKilledPotentialOccupation V a w n := by
  classical
  let A := {u : Fin n → ℝ | StrictMono u ∧ ∀ i, 0 < u i}
  let S := {u : Fin n → ℝ | ∀ i, ((u i).toNNReal : WithTop ℝ≥0) < firstZeroTime a w}
  have hS : MeasurableSet S := by
    simp only [S, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt (by fun_prop) measurable_const
  have hset : S ∩ A = {u : Fin n → ℝ | StrictMono u ∧
      ∀ i, 0 < u i ∧ ((u i).toNNReal : WithTop ℝ≥0) < firstZeroTime a w} := by
    ext u
    simp only [S, A, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨hs, hm, hp⟩
      exact ⟨hm, fun i => ⟨hp i, hs i⟩⟩
    · rintro ⟨hm, h⟩
      exact ⟨fun i => (h i).2, hm, fun i => (h i).1⟩
  change (∫⁻ u in A, ∏ i, insertion V a (u i) w ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ))) = _
  rw [orderedKilledPotentialOccupation, ← hset, ← Measure.restrict_restrict hS, ← lintegral_indicator hS]
  apply setLIntegral_congr_fun
  · have hm : MeasurableSet {u : Fin n → ℝ | StrictMono u} := by
      simp only [StrictMono, Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
    have hp : MeasurableSet {u : Fin n → ℝ | ∀ i, 0 < u i} := by
      simp only [Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
    exact hm.inter hp
  · intro u hu
    by_cases hs : u ∈ S
    · rw [indicator_of_mem hs]
      apply Finset.prod_congr rfl
      intro i _
      exact indicator_of_mem (show (u i, w) ∈ {p : ℝ × C(ℝ≥0, ℝ) | 0 < p.1 ∧
        (p.1.toNNReal : WithTop ℝ≥0) < firstZeroTime a p.2} from ⟨hu.2 i, hs i⟩) _
    · rw [indicator_of_notMem hs]
      have hex : ∃ i, ¬((u i).toNNReal : WithTop ℝ≥0) < firstZeroTime a w := by
        simpa only [S, mem_ofPred_eq, not_forall] using hs
      obtain ⟨i, hi⟩ := hex
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      exact indicator_of_notMem (show (u i, w) ∉ {p : ℝ × C(ℝ≥0, ℝ) | 0 < p.1 ∧
        (p.1.toNNReal : WithTop ℝ≥0) < firstZeroTime a p.2} from fun h => hi h.2) _

/-- The killed occupation is a measurable path functional for every
nonnegative Borel potential. This supplies the expectations in [BI-4.7]. -/
theorem measurable_killedPotentialOccupation_provider (V : ℝ → ℝ≥0) (hV : Measurable V) (a : ℝ≥0) :
    Measurable (killedPotentialOccupation V a) := by
  have he (w : C(ℝ≥0, ℝ)) : killedPotentialOccupation V a w = ∫⁻ v : ℝ, KilledOccupationAux.insertion V a v w := by
    have hs : MeasurableSet {v : ℝ | 0 < v ∧ (v.toNNReal : WithTop ℝ≥0) < firstZeroTime a w} :=
      (measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_lt (show Measurable (fun v : ℝ => (v.toNNReal : WithTop ℝ≥0)) from by fun_prop)
          measurable_const)
    rw [killedPotentialOccupation, ← lintegral_indicator hs]
    rfl
  rw [funext he]
  exact (KilledOccupationAux.measurable_insertion V hV a).lintegral_prod_left

/-- A bounded Borel potential on a continuous path is integrable on each
finite interval, and its nonnegative occupation equals the ordinary real
integral. This identifies the occupations and their squares in [BI-4.7]
and [BI-4.8] without defining a real function on infinite occupations. -/
theorem intervalPotentialOccupation_real_formula_provider {Ω : Type*} (V : ℝ → ℝ≥0) (hV : Measurable V)
    (K : ℝ≥0) (hbound : ∀ y, V y ≤ K)
    (X : ℝ≥0 → Ω → ℝ) (hX : HasContinuousPaths X)
    (σ τ : Ω → ℝ≥0) (ω : Ω) :
    IntegrableOn (fun v : ℝ => (V (X v.toNNReal ω) : ℝ)) (Ioc (σ ω : ℝ) (τ ω : ℝ)) volume ∧
      intervalPotentialOccupation V X σ τ ω ≠ ⊤ ∧
      intervalPotentialOccupation V X σ τ ω = ENNReal.ofReal (∫ v : ℝ in Ioc (σ ω : ℝ) (τ ω : ℝ),
          (V (X v.toNNReal ω) : ℝ)) := by
  -- Boundedness on a finite interval gives the ordinary integrability.
  have hm : Measurable (fun v : ℝ => V (X v.toNNReal ω)) :=
    hV.comp (((hX ω).comp (by fun_prop : Continuous (fun v : ℝ => v.toNNReal))).measurable)
  have hi : IntegrableOn (fun v : ℝ => (V (X v.toNNReal ω) : ℝ)) (Ioc (σ ω : ℝ) (τ ω : ℝ)) volume := by
    apply Measure.integrableOn_of_bounded (measure_Ioc_lt_top.ne) hm.coe_nnreal_real.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun v => by
      rw [Real.norm_eq_abs, abs_of_nonneg (V _).coe_nonneg]
      exact_mod_cast hbound (X v.toNNReal ω)
  -- The nonnegative and real integrals agree, so occupation is finite.
  have he := lintegral_coe_eq_integral (fun v : ℝ => V (X v.toNNReal ω)) hi
  exact ⟨hi, he.trans_ne ENNReal.ofReal_ne_top, he⟩

/-- The Green kernel gives the expected occupation up to killing, bounded
uniformly in the start by the first spatial moment of the potential.
The spatial and almost surely temporal real integrals are integrable.
This is the first-moment step of [BI-4.7], including the zero start. -/
theorem brownian_killedPotentialOccupation_first_moment_provider (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmoment : IntegrableOn (fun b : ℝ => b * (V b : ℝ)) (Ioi 0) volume)
    (a : ℝ≥0) :
    IntegrableOn (fun b : ℝ => halfLineGreenKernel a b.toNNReal * (V b : ℝ)) (Ioi 0) volume ∧
      (∫⁻ w, killedPotentialOccupation V a w ∂W.toMeasure) = ENNReal.ofReal (∫ b : ℝ in Ioi 0,
          halfLineGreenKernel a b.toNNReal * (V b : ℝ)) ∧
      (∫⁻ w, killedPotentialOccupation V a w ∂W.toMeasure) ≤ ENNReal.ofReal (∫ b : ℝ in Ioi 0, b * (V b : ℝ)) ∧
      (∀ᵐ w ∂W.toMeasure, IntegrableOn (fun v : ℝ =>
            (V (varianceTwoPathEval a v.toNNReal w) : ℝ))
          {v | 0 < v ∧ (v.toNNReal : WithTop ℝ≥0) < firstZeroTime a w} volume ∧
        killedPotentialOccupation V a w ≠ ⊤) := by
  -- The Green kernel is bounded by the endpoint distance.
  have hn (b : ℝ) : 0 ≤ halfLineGreenKernel a b.toNNReal * (V b : ℝ) :=
    mul_nonneg (halfLineGreenKernel_nonneg_le_provider a b.toNNReal).1 (V b).coe_nonneg
  have hle (b : ℝ) (hb : b ∈ Ioi (0 : ℝ)) : halfLineGreenKernel a b.toNNReal * (V b : ℝ) ≤ b * (V b : ℝ) := by
    have hg := (halfLineGreenKernel_nonneg_le_provider a b.toNNReal).2
    rw [Real.coe_toNNReal b hb.le] at hg
    exact mul_le_mul_of_nonneg_right hg (V b).coe_nonneg
  have hm : Measurable (fun b : ℝ => halfLineGreenKernel a b.toNNReal * (V b : ℝ)) := by
    unfold halfLineGreenKernel
    exact (measurable_const.min (by fun_prop)).mul hV.coe_nnreal_real
  have hi : IntegrableOn (fun b : ℝ => halfLineGreenKernel a b.toNNReal * (V b : ℝ)) (Ioi 0) volume := by
    apply hmoment.mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    rw [Real.norm_eq_abs, abs_of_nonneg (hn b)]
    exact hle b hb
  -- Tonelli and the integrated killed density give the expected occupation.
  have he : (∫⁻ w, killedPotentialOccupation V a w ∂W.toMeasure) = ENNReal.ofReal (∫ b : ℝ in Ioi 0,
        halfLineGreenKernel a b.toNNReal * (V b : ℝ)) := by
    rw [KilledOccupationAux.killed_occupation_expectation W hW V hV a]
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hn)]
    apply lintegral_congr
    intro b
    rw [ENNReal.ofReal_mul (halfLineGreenKernel_nonneg_le_provider a b.toNNReal).1, ENNReal.ofReal_coe_nnreal, mul_comm]
  have hb : (∫⁻ w, killedPotentialOccupation V a w ∂W.toMeasure) ≤
      ENNReal.ofReal (∫ b : ℝ in Ioi 0, b * (V b : ℝ)) := by
    rw [he]
    apply ENNReal.ofReal_le_ofReal
    exact integral_mono_ae hi hmoment (ae_restrict_of_forall_mem measurableSet_Ioi hle)
  -- Finite expectation gives finite occupation and ordinary temporal integrability.
  have hfinite : ∀ᵐ w ∂W.toMeasure, killedPotentialOccupation V a w ≠ ⊤ :=
    (ae_lt_top (measurable_killedPotentialOccupation_provider V hV a)
      (he.trans_ne ENNReal.ofReal_ne_top)).mono fun _ hw => hw.ne
  refine ⟨hi, he, hb, ?_⟩
  filter_upwards [hfinite] with w hw
  refine ⟨?_, hw⟩
  have hv : Measurable (fun v : ℝ => V (varianceTwoPathEval a v.toNNReal w)) := by
    apply hV.comp
    unfold varianceTwoPathEval
    fun_prop
  change Integrable (fun v : ℝ => (V (varianceTwoPathEval a v.toNNReal w) : ℝ))
    (volume.restrict {v | 0 < v ∧ (v.toNNReal : WithTop ℝ≥0) < firstZeroTime a w})
  rw [Integrable, and_iff_right hv.coe_nnreal_real.aestronglyMeasurable.restrict,
    hasFiniteIntegral_iff_ofNNReal, lt_top_iff_ne_top]
  exact hw
private theorem killed_survival_iff (a u : ℝ≥0) (w : C(ℝ≥0, ℝ)) :
    w ∈ killedSurvivalEvent a u ↔ ∀ r ≤ u, varianceTwoPathEval a r w ≠ 0 := by
  have hc : HasContinuousPaths (varianceTwoPathEval a) := fun w =>
    continuous_const.add (continuous_const.mul w.continuous)
  change (u : WithTop ℝ≥0) < firstZeroTime a w ↔ _
  rw [lt_iff_not_ge]
  rw [firstZeroTime, hittingAfter_le_iff_hitBy _ _ isClosed_singleton u w (hc w)]
  simp only [hitBy, mem_ofPred_eq, mem_singleton_iff, not_exists, not_and]

/-- Survival comparison for killed conditioning in [BI-4.7]. -/
theorem KilledOccupationAux.killed_survival_positive (a s : ℝ≥0) (w : C(ℝ≥0, ℝ))
    (hzero : w 0 = 0) (hs : w ∈ killedSurvivalEvent a s) :
    0 < varianceTwoPathEval a s w := by
  exact varianceTwoPathEval_pos_of_survival a s w hzero hs

/-- Survival comparison for killed conditioning in [BI-4.7]. -/
theorem KilledOccupationAux.killed_survival_split (a s t : ℝ≥0) (w : C(ℝ≥0, ℝ)) (hzero : w 0 = 0) :
    w ∈ killedSurvivalEvent a (s + t) ↔ w ∈ killedSurvivalEvent a s ∧ brownianIncrementPath s w ∈
          killedSurvivalEvent (varianceTwoPathEval a s w).toNNReal t := by
  have hstep (hs : w ∈ killedSurvivalEvent a s) (r : ℝ≥0) : varianceTwoPathEval (varianceTwoPathEval a s w).toNNReal r
        (brownianIncrementPath s w) = varianceTwoPathEval a (s + r) w := by
    rw [varianceTwoPathEval, Real.coe_toNNReal _ (KilledOccupationAux.killed_survival_positive a s w hzero hs).le]
    change varianceTwoPathEval a s w + Real.sqrt 2 * (w (s + r) - w s) = _
    unfold varianceTwoPathEval
    ring
  constructor
  · intro h
    have hn := (killed_survival_iff a (s + t) w).mp h
    have hs : w ∈ killedSurvivalEvent a s := (killed_survival_iff a s w).mpr fun r hr => hn r (hr.trans (le_self_add))
    refine ⟨hs, (killed_survival_iff _ t _).mpr ?_⟩
    intro r hr
    rw [hstep hs]
    exact hn (s + r) (add_le_add le_rfl hr)
  · rintro ⟨hs, ht⟩
    apply (killed_survival_iff a (s + t) w).mpr
    intro r hr
    by_cases hrs : r ≤ s
    · exact (killed_survival_iff a s w).mp hs r hrs
    · have hsr : s ≤ r := le_of_not_ge hrs
      have hrt : r - s ≤ t := tsub_le_iff_right.mpr (by simpa only [add_comm] using hr)
      have hn := (killed_survival_iff _ t _).mp ht (r - s) hrt
      rw [hstep hs, add_tsub_cancel_of_le hsr] at hn
      exact hn
end PathLaws
