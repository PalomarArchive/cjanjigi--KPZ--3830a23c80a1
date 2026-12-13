module

public import PathLaws.Brownian.KilledOccupationAux
public import PathLaws.Brownian.MaximalTailAux

@[expose] public section

namespace PathLaws
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
attribute [local instance] Measure.Subtype.measureSpace

/-- Killed Markov conditioning with a nonnegative past weight; [BI-4.7]. -/
theorem brownian_killed_weighted_transition_provider (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (a s : ℝ≥0) (v : Ioi (0 : ℝ))
    (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (g : C(ℝ≥0, ℝ) → ℝ≥0∞)
    (hg : Measurable[brownianNaturalFiltration s] g) :
    (∫⁻ w in killedSurvivalEvent a (s + v.1.toNNReal),
      g w * f (varianceTwoPathEval a (s + v.1.toNNReal) w) ∂W.toMeasure) =
      ∫⁻ w in killedSurvivalEvent a s, g w * (∫⁻ b : ℝ in Ioi 0, f b * ENNReal.ofReal (killedHalfLineDensity v
            (varianceTwoPathEval a s w).toNNReal b)) ∂W.toMeasure := by
  let U := fun w => (varianceTwoPathEval a s w).toNNReal
  let Z := brownianIncrementPath s
  let Φ : ℝ≥0 × C(ℝ≥0, ℝ) → ℝ≥0∞ := fun p =>
    {q : ℝ≥0 × C(ℝ≥0, ℝ) | (v.1.toNNReal : WithTop ℝ≥0) < firstZeroTime q.1 q.2}.indicator
      (fun q => f (varianceTwoPathEval q.1 v.1.toNNReal q.2)) p
  have hΦ : Measurable Φ := by
    apply Measurable.indicator
    · apply hf.comp
      unfold varianceTwoPathEval
      fun_prop
    · exact measurableSet_lt measurable_const
        KilledOccupationAux.measurable_firstZeroTime_joint
  have he : Measurable[brownianNaturalFiltration s] (fun w : C(ℝ≥0, ℝ) => w s) := by
    apply measurable_iff_comap_le.mpr
    exact le_iSup₂_of_le s le_rfl le_rfl
  have hU : Measurable[brownianNaturalFiltration s] U := (measurable_const.add (measurable_const.mul he)).real_toNNReal
  have hs := KilledOccupationAux.measurableSet_survival_past a s
  have hZ : Measurable Z := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  -- Strong Markov at the constant time gives the independent future path.
  obtain ⟨hlaw, hind⟩ := brownian_strong_markov_provider W hW (fun _ => s)
    (isStoppingTime_const brownianNaturalFiltration s)
  have hi : Indep (MeasurableSpace.comap Z inferInstance) (brownianNaturalFiltration s) W.toMeasure := by
    simpa only [Z, IsStoppingTime.measurableSpace_const, BorelSpace.measurable_eq] using hind.symm
  have hfreeze := OccupationExponentialAux.lintegral_freeze_independent (brownianNaturalFiltration.le s) hU hZ hi Φ hΦ
    ((killedSurvivalEvent a s).indicator g) (hg.indicator hs)
  have hkernel (x : ℝ≥0) : (∫⁻ w, Φ (x, w) ∂W.toMeasure) =
      ∫⁻ b : ℝ in Ioi 0, f b * ENNReal.ofReal (killedHalfLineDensity v x b) := by
    change (∫⁻ w, (killedSurvivalEvent x v.1.toNNReal).indicator
      (fun w => f (varianceTwoPathEval x v.1.toNNReal w)) w ∂W.toMeasure) = _
    rw [lintegral_indicator (show MeasurableSet (killedSurvivalEvent x v.1.toNNReal) from
      measurableSet_lt measurable_const (KilledOccupationAux.measurable_firstZeroTime x))]
    exact KilledOccupationAux.killed_endpoint_lintegral W hW v x f hf
  have hs' : MeasurableSet (killedSurvivalEvent a s) := (brownianNaturalFiltration.le s) _ hs
  have hst : MeasurableSet (killedSurvivalEvent a (s + v.1.toNNReal)) :=
    measurableSet_lt measurable_const (KilledOccupationAux.measurable_firstZeroTime a)
  rw [← lintegral_indicator hst, ← lintegral_indicator hs']
  calc
    _ = ∫⁻ w, (killedSurvivalEvent a s).indicator g w * Φ (U w, Z w) ∂W.toMeasure := by
      apply lintegral_congr_ae
      filter_upwards [hW.eval_zero_ae_eq_zero] with w hw
      by_cases hs : w ∈ killedSurvivalEvent a s
      · have hx : varianceTwoPathEval (U w) v.1.toNNReal (Z w) =
            varianceTwoPathEval a (s + v.1.toNNReal) w := by
          dsimp [U, Z, brownianIncrementPath]
          rw [varianceTwoPathEval, Real.coe_toNNReal _ (KilledOccupationAux.killed_survival_positive a s w hw hs).le]
          change varianceTwoPathEval a s w + Real.sqrt 2 * (w (s + v.1.toNNReal) - w s) = _
          unfold varianceTwoPathEval
          ring
        have hiff := KilledOccupationAux.killed_survival_split a s v.1.toNNReal w hw
        by_cases ht : w ∈ killedSurvivalEvent a (s + v.1.toNNReal)
        · have hz := (hiff.mp ht).2
          simp only [indicator_of_mem ht, indicator_of_mem hs, Φ, show (U w, Z w) ∈ {q : ℝ≥0 × C(ℝ≥0, ℝ) |
              (v.1.toNNReal : WithTop ℝ≥0) < firstZeroTime q.1 q.2} from hz,
            indicator_of_mem, hx]
        · have hz : ¬ Z w ∈ killedSurvivalEvent (U w) v.1.toNNReal :=
            fun hz => ht (hiff.mpr ⟨hs, hz⟩)
          have hq : (U w, Z w) ∉ {q : ℝ≥0 × C(ℝ≥0, ℝ) | (v.1.toNNReal : WithTop ℝ≥0) < firstZeroTime q.1 q.2} := hz
          simp only [indicator_of_notMem ht, indicator_of_mem hs, Φ, indicator_of_notMem hq, mul_zero]
      · have ht : w ∉ killedSurvivalEvent a (s + v.1.toNNReal) :=
          fun ht => hs ((KilledOccupationAux.killed_survival_split a s v.1.toNNReal w hw).mp ht).1
        simp only [indicator_of_notMem ht, indicator_of_notMem hs, zero_mul]
    _ = ∫⁻ w, (killedSurvivalEvent a s).indicator g w * (∫⁻ z, Φ (U w, z) ∂W.toMeasure) ∂W.toMeasure := by
      rw [show W.toMeasure.map Z = W.toMeasure from hlaw.map_eq] at hfreeze
      exact hfreeze
    _ = _ := by
      apply lintegral_congr
      intro w
      rw [hkernel]
      by_cases hw : w ∈ killedSurvivalEvent a s
      · rw [indicator_of_mem hw, indicator_of_mem hw]
      · rw [indicator_of_notMem hw, indicator_of_notMem hw, zero_mul]
private theorem killed_weighted_future_le (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmoment : IntegrableOn (fun b : ℝ => b * (V b : ℝ)) (Ioi 0) volume)
    (a s : ℝ≥0) (g : C(ℝ≥0, ℝ) → ℝ≥0∞)
    (hg : Measurable[brownianNaturalFiltration s] g) :
    (∫⁻ v : Ioi (0 : ℝ), ∫⁻ w in killedSurvivalEvent a (s + v.1.toNNReal),
      g w * (V (varianceTwoPathEval a (s + v.1.toNNReal) w) : ℝ≥0∞) ∂W.toMeasure) ≤
      ENNReal.ofReal (∫ b : ℝ in Ioi 0, b * (V b : ℝ)) * ∫⁻ w, g w ∂W.toMeasure := by
  let U := fun w => (varianceTwoPathEval a s w).toNNReal
  let G := (killedSurvivalEvent a s).indicator g
  let K := fun (v : Ioi (0 : ℝ)) (w : C(ℝ≥0, ℝ)) =>
    ∫⁻ b : ℝ in Ioi 0, (V b : ℝ≥0∞) * ENNReal.ofReal (killedHalfLineDensity v (U w) b)
  have hU : Measurable U :=
    (measurable_const.add (measurable_const.mul (ContinuousMap.measurable_eval s))).real_toNNReal
  have hG : Measurable G := (hg.mono (brownianNaturalFiltration.le s) le_rfl).indicator
    (measurableSet_lt measurable_const (KilledOccupationAux.measurable_firstZeroTime a))
  have hK : Measurable (Function.uncurry K) := by
    apply Measurable.lintegral_prod_right
    change Measurable (fun p : (Ioi (0 : ℝ) × C(ℝ≥0, ℝ)) × ℝ =>
      (V p.2 : ℝ≥0∞) * ENNReal.ofReal (killedHalfLineDensity p.1.1 (U p.1.2) p.2))
    apply (hV.comp measurable_snd).coe_nnreal_ennreal.mul
    unfold killedHalfLineDensity
    apply Measurable.ennreal_ofReal
    apply Measurable.indicator
    · fun_prop
    · exact measurableSet_Ioi.preimage measurable_snd
  -- Killed conditioning at the observed time leaves the surviving past weight.
  have he (v : Ioi (0 : ℝ)) : (∫⁻ w in killedSurvivalEvent a (s + v.1.toNNReal),
        g w * (V (varianceTwoPathEval a (s + v.1.toNNReal) w) : ℝ≥0∞) ∂W.toMeasure) =
        ∫⁻ w, G w * K v w ∂W.toMeasure := by
    rw [brownian_killed_weighted_transition_provider W hW a s v _ hV.coe_nnreal_ennreal g hg]
    rw [← lintegral_indicator (show MeasurableSet (killedSurvivalEvent a s) from
        measurableSet_lt measurable_const (KilledOccupationAux.measurable_firstZeroTime a))]
    apply lintegral_congr
    intro w
    by_cases hw : w ∈ killedSurvivalEvent a s
    · simp only [indicator_of_mem hw, G, K, U]
    · simp only [indicator_of_notMem hw, G, zero_mul]
  calc
    _ = ∫⁻ v : Ioi (0 : ℝ), ∫⁻ w, G w * K v w ∂W.toMeasure := by
      apply lintegral_congr
      exact he
    _ = ∫⁻ w, (∫⁻ v : Ioi (0 : ℝ), G w * K v w) ∂W.toMeasure :=
      lintegral_lintegral_swap ((hG.comp measurable_snd).mul hK).aemeasurable
    _ = ∫⁻ w, G w * (∫⁻ v : Ioi (0 : ℝ), K v w) ∂W.toMeasure := by
      apply lintegral_congr
      intro w
      exact lintegral_const_mul _ hK.of_uncurry_right
    _ ≤ ∫⁻ w, g w * ENNReal.ofReal (∫ b : ℝ in Ioi 0, b * (V b : ℝ)) ∂W.toMeasure := by
      apply lintegral_mono
      intro w
      exact mul_le_mul ((indicator_le_self _ _) w) (KilledOccupationAux.integrated_kernel_le V hV hmoment (U w))
        (by positivity) (by positivity)
    _ = _ := by
      rw [lintegral_mul_const _ (hg.mono (brownianNaturalFiltration.le s) le_rfl), mul_comm]
private theorem killed_weighted_real_future_le (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmoment : IntegrableOn (fun b : ℝ => b * (V b : ℝ)) (Ioi 0) volume)
    (a s : ℝ≥0) (g : C(ℝ≥0, ℝ) → ℝ≥0∞)
    (hg : Measurable[brownianNaturalFiltration s] g) :
    (∫⁻ t : ℝ in Ioi (s : ℝ), ∫⁻ w, g w * KilledOccupationAux.insertion V a t w ∂W.toMeasure) ≤
      ENNReal.ofReal (∫ b : ℝ in Ioi 0, b * (V b : ℝ)) * ∫⁻ w, g w ∂W.toMeasure := by
  let H := fun t : ℝ => ∫⁻ w, g w * KilledOccupationAux.insertion V a t w ∂W.toMeasure
  have hH : Measurable H := Measurable.lintegral_prod_right
    (((hg.mono (brownianNaturalFiltration.le s) le_rfl).comp measurable_snd).mul
      (KilledOccupationAux.measurable_insertion V hV a))
  have hpre : (fun u : ℝ => (s : ℝ) + u) ⁻¹' Ioi (s : ℝ) = Ioi 0 := by
    ext u
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith only [h]
  have he := (measurePreserving_add_left (volume : Measure ℝ) (s : ℝ)).setLIntegral_comp_preimage
    (s := Ioi (s : ℝ)) measurableSet_Ioi hH
  rw [hpre] at he
  change (∫⁻ t in Ioi (s : ℝ), H t) ≤ _
  rw [← he, ← lintegral_subtype_comap measurableSet_Ioi]
  change (∫⁻ u : Ioi (0 : ℝ), H ((s : ℝ) + u.1)) ≤ _
  have hterm (u : Ioi (0 : ℝ)) : H ((s : ℝ) + u.1) = ∫⁻ w in killedSurvivalEvent a (s + u.1.toNNReal),
        g w * (V (varianceTwoPathEval a (s + u.1.toNNReal) w) : ℝ≥0∞) ∂W.toMeasure := by
    rw [← lintegral_indicator (show MeasurableSet (killedSurvivalEvent a (s + u.1.toNNReal)) from
        measurableSet_lt measurable_const (KilledOccupationAux.measurable_firstZeroTime a))]
    apply lintegral_congr
    intro w
    unfold KilledOccupationAux.insertion
    have ht : 0 < (s : ℝ) + u.1 := add_pos_of_nonneg_of_pos s.coe_nonneg u.2
    have hu : ((s : ℝ) + u.1).toNNReal = s + u.1.toNNReal := by
      rw [Real.toNNReal_add s.coe_nonneg u.2.le, Real.toNNReal_coe]
    by_cases hw : w ∈ killedSurvivalEvent a (s + u.1.toNNReal)
    · have hp : ((s : ℝ) + u.1, w) ∈ {p : ℝ × C(ℝ≥0, ℝ) |
          0 < p.1 ∧ (p.1.toNNReal : WithTop ℝ≥0) < firstZeroTime a p.2} := ⟨ht, hu ▸ hw⟩
      rw [indicator_of_mem hp, indicator_of_mem hw, hu]
    · have hp : ((s : ℝ) + u.1, w) ∉ {p : ℝ × C(ℝ≥0, ℝ) |
          0 < p.1 ∧ (p.1.toNNReal : WithTop ℝ≥0) < firstZeroTime a p.2} :=
        fun h => hw (hu ▸ h.2)
      rw [indicator_of_notMem hp, indicator_of_notMem hw, mul_zero]
  simp_rw [hterm]
  exact killed_weighted_future_le W hW V hV hmoment a s g hg
private theorem killed_ordered_moment_le (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmoment : IntegrableOn (fun b : ℝ => b * (V b : ℝ)) (Ioi 0) volume)
    (a : ℝ≥0) (n : ℕ) :
    (∫⁻ w, OccupationExponential.orderedAfter volume (KilledOccupationAux.insertion V a) n (0 : ℝ) w ∂W.toMeasure) ≤
      ENNReal.ofReal (∫ b : ℝ in Ioi 0, b * (V b : ℝ)) ^ n := by
  let F : Filtration ℝ (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) := ⟨fun t => brownianNaturalFiltration t.toNNReal,
      fun _ _ h => brownianNaturalFiltration.mono (Real.toNNReal_mono h),
      fun t => brownianNaturalFiltration.le t.toNNReal⟩
  let X := KilledOccupationAux.insertion V a
  have hfirst (s : ℝ) (g : C(ℝ≥0, ℝ) → ℝ≥0∞) (hg : Measurable[F s] g) :
      (∫⁻ t in Ioi s, ∫⁻ w, g w * X t w ∂W.toMeasure) ≤
        ENNReal.ofReal (∫ b : ℝ in Ioi 0, b * (V b : ℝ)) * ∫⁻ w, g w ∂W.toMeasure := by
    by_cases hs : 0 ≤ s
    · have hh := killed_weighted_real_future_le W hW V hV hmoment a s.toNNReal g hg
      rwa [Real.coe_toNNReal s hs] at hh
    · have hzero (t : ℝ) (ht : ¬0 < t) : X t = 0 := by
        funext w
        exact indicator_of_notMem (fun h => ht h.1) _
      have he : (∫⁻ t in Ioi s, ∫⁻ w, g w * X t w ∂W.toMeasure) = ∫⁻ t in Ioi 0, ∫⁻ w, g w * X t w ∂W.toMeasure := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
        apply lintegral_congr
        intro t
        by_cases ht : 0 < t
        · rw [indicator_of_mem (show t ∈ Ioi s from (lt_of_not_ge hs).trans ht),
            indicator_of_mem (show t ∈ Ioi (0 : ℝ) from ht)]
        · have hz : (∫⁻ w, g w * X t w ∂W.toMeasure) = 0 := by
            simp only [hzero t ht, Pi.zero_apply, mul_zero, lintegral_zero]
          by_cases hst : s < t
          · rw [indicator_of_mem (show t ∈ Ioi s from hst), indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht), hz]
          · rw [indicator_of_notMem (show t ∉ Ioi s from hst), indicator_of_notMem (show t ∉ Ioi (0 : ℝ) from ht)]
      rw [he]
      have hg0 : Measurable[brownianNaturalFiltration 0] g := by
        change Measurable[brownianNaturalFiltration s.toNNReal] g at hg
        rwa [Real.toNNReal_of_nonpos (le_of_not_ge hs)] at hg
      exact killed_weighted_real_future_le W hW V hV hmoment a 0 g hg0
  -- Apply P7's ordered-time induction to the adapted killed insertions.
  have hb := OccupationExponential.weighted_orderedAfter_le volume F X X
    (KilledOccupationAux.measurable_insertion V hV a)
    (KilledOccupationAux.measurable_insertion_past V hV a)
    (Filter.Eventually.of_forall fun _ _ => rfl)
    (ENNReal.ofReal (∫ b : ℝ in Ioi 0, b * (V b : ℝ))) hfirst n 0 (fun _ => 1) measurable_const
  simpa only [one_mul, lintegral_const, measure_univ, mul_one] using hb

/-- Ordered-time conditioning bounds all integer killed occupation moments; [BI-4.7]. -/
theorem brownian_killedPotentialOccupation_factorial_moments_provider (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmoment : IntegrableOn (fun b : ℝ => b * (V b : ℝ)) (Ioi 0) volume)
    (a : ℝ≥0) (n : ℕ) :
    (∀ w, killedPotentialOccupation V a w ^ n = (n.factorial : ℝ≥0∞) * orderedKilledPotentialOccupation V a w n) ∧
      (∀ᵐ w ∂W.toMeasure, killedPotentialOccupation V a w ≠ ⊤) ∧
      (∫⁻ w, killedPotentialOccupation V a w ^ n ∂W.toMeasure) ≤ (n.factorial : ℝ≥0∞) *
          ENNReal.ofReal (∫ b : ℝ in Ioi 0, b * (V b : ℝ)) ^ n ∧
      Integrable (fun w => (killedPotentialOccupation V a w).toReal ^ n) W.toMeasure ∧
      (∫ w, (killedPotentialOccupation V a w).toReal ^ n ∂W.toMeasure) ≤
        (n.factorial : ℝ) * (∫ b : ℝ in Ioi 0, b * (V b : ℝ)) ^ n := by
  have hpow := KilledOccupationAux.killed_pow_eq_ordered V hV a
  have hord : (∫⁻ w, orderedKilledPotentialOccupation V a w n ∂W.toMeasure) ≤
      ENNReal.ofReal (∫ b : ℝ in Ioi 0, b * (V b : ℝ)) ^ n := by
    simpa only [KilledOccupationAux.orderedAfter_eq] using killed_ordered_moment_le W hW V hV hmoment a n
  -- Restore the factorial after the killed ordered-time induction.
  have hb : (∫⁻ w, killedPotentialOccupation V a w ^ n ∂W.toMeasure) ≤
      (n.factorial : ℝ≥0∞) * ENNReal.ofReal (∫ b : ℝ in Ioi 0, b * (V b : ℝ)) ^ n := by
    simp_rw [hpow _ n]
    rw [lintegral_const_mul' _ _ (by finiteness)]
    exact mul_le_mul le_rfl hord (by positivity) (by positivity)
  have hm := (measurable_killedPotentialOccupation_provider V hV a).pow_const n
  have hfin : (∫⁻ w, killedPotentialOccupation V a w ^ n ∂W.toMeasure) ≠ ⊤ := ne_top_of_le_ne_top (by finiteness) hb
  have hi : Integrable (fun w => (killedPotentialOccupation V a w).toReal ^ n) W.toMeasure := by
    simpa only [ENNReal.toReal_pow] using integrable_toReal_of_lintegral_ne_top hm.aemeasurable hfin
  have hnonneg : 0 ≤ ∫ b : ℝ in Ioi 0, b * (V b : ℝ) :=
    integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun b hb => mul_nonneg hb.le (V b).coe_nonneg)
  -- Taking real parts is legitimate after the finite moment bound.
  have hr := ENNReal.toReal_mono (by finiteness) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofReal hnonneg] at hr
  have he := integral_toReal hm.aemeasurable (ae_lt_top hm hfin)
  simp only [ENNReal.toReal_pow] at he
  refine ⟨fun w => hpow w n, ?_, hb, hi, he.trans_le hr⟩
  exact ((brownian_killedPotentialOccupation_first_moment_provider W hW V hV hmoment a).2.2.2).mono fun _ hw => hw.2

/-- Integer moments bound every finite real-order killed occupation norm; [BI-4.7]. -/
theorem brownian_killedPotentialOccupation_eLpNorm_le_provider (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ≥0, ∀ (W : ProbabilityMeasure C(ℝ≥0, ℝ)), IsBrownianReal (fun u w => w u) W.toMeasure →
      ∀ (V : ℝ → ℝ≥0), Measurable V →
      IntegrableOn (fun b : ℝ => b * (V b : ℝ)) (Ioi 0) volume →
      ∀ a : ℝ≥0, (∀ᵐ w ∂W.toMeasure, killedPotentialOccupation V a w ≠ ⊤) ∧
        MemLp (fun w => (killedPotentialOccupation V a w).toReal) (ENNReal.ofReal p) W.toMeasure ∧
        eLpNorm (fun w => (killedPotentialOccupation V a w).toReal) (ENNReal.ofReal p) W.toMeasure ≤
          ENNReal.ofReal ((C : ℝ) * ∫ b : ℝ in Ioi 0, b * (V b : ℝ)) := by
  let n := ⌈p⌉₊
  have hpn : p ≤ (n : ℝ) := Nat.le_ceil p
  have hn : 0 < n := by exact_mod_cast (lt_of_lt_of_le (by linarith only [hp] : 0 < p) hpn)
  let C : ℝ≥0 := (n.factorial : ℝ≥0) ^ (1 / (n : ℝ))
  refine ⟨C, ?_⟩
  intro W hW V hV hmoment a
  obtain ⟨_, hfinite, hb, _, _⟩ := brownian_killedPotentialOccupation_factorial_moments_provider W hW V hV hmoment a n
  have hm := (measurable_killedPotentialOccupation_provider V hV a).ennreal_toReal
  have hq0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast hn.ne'
  have hqtop : (n : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  -- The integer norm is the root of the already bounded integer moment.
  have he : eLpNorm (fun w => (killedPotentialOccupation V a w).toReal) (n : ℝ≥0∞) W.toMeasure =
        (∫⁻ w, killedPotentialOccupation V a w ^ n ∂W.toMeasure) ^ (1 / (n : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqtop hm.aestronglyMeasurable, ENNReal.toReal_natCast]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hfinite] with w hw
    rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hw, ENNReal.rpow_natCast]
  have hroot : ((n.factorial : ℝ≥0∞) * ENNReal.ofReal (∫ b : ℝ in Ioi 0, b * (V b : ℝ)) ^ n) ^ (1 / (n : ℝ)) =
        ENNReal.ofReal ((C : ℝ) * ∫ b : ℝ in Ioi 0, b * (V b : ℝ)) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast_mul,
      mul_one_div_cancel hnreal, ENNReal.rpow_one, ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
    congr 1
    exact (ENNReal.coe_rpow_of_nonneg _ (by positivity)).symm
  have hbound : eLpNorm (fun w => (killedPotentialOccupation V a w).toReal) (ENNReal.ofReal p) W.toMeasure ≤
        ENNReal.ofReal ((C : ℝ) * ∫ b : ℝ in Ioi 0, b * (V b : ℝ)) := by
    calc
      _ ≤ eLpNorm (fun w => (killedPotentialOccupation V a w).toReal)
          (n : ℝ≥0∞) W.toMeasure := eLpNorm_le_eLpNorm_of_exponent_le (by
            exact_mod_cast ENNReal.ofReal_le_ofReal hpn)
      _ ≤ _ := he.trans_le ((ENNReal.rpow_le_rpow hb (by positivity)).trans_eq hroot)
  exact ⟨hfinite, hbound.trans_lt ENNReal.ofReal_lt_top, hbound⟩

/-- Restricting to an interval before killing decreases occupation; [BI-4.7]. -/
theorem intervalPotentialOccupation_le_killed (V : ℝ → ℝ≥0) (a : ℝ≥0) (T : ℝ≥0) (σ τ : C(ℝ≥0, ℝ) → ℝ≥0) (w : C(ℝ≥0, ℝ))
    (ht : τ w ≤ hittingBtwn (varianceTwoPathEvalReal a) ({0} : Set ℝ) 0 T w) :
    intervalPotentialOccupation V (varianceTwoPathEvalReal a) σ τ w ≤ killedPotentialOccupation V a w := by
  have heval : varianceTwoPathEvalReal a = varianceTwoPathEval a := by
    funext u w
    simp only [varianceTwoPathEvalReal, varianceTwoPathEval, NNReal.coe_zero, zero_add]
  have hτ : (τ w : WithTop ℝ≥0) ≤ firstZeroTime a w := by
    have hh := hittingBtwn_coe_eq_min_hittingAfter_provider (varianceTwoPathEvalReal a) ({0} : Set ℝ) T w
    rw [heval] at hh ht
    exact (WithTop.coe_le_coe.mpr ht).trans (hh.trans_le (min_le_right _ _))
  unfold intervalPotentialOccupation
  rw [heval, ← restrict_Ioo_eq_restrict_Ioc]
  apply lintegral_mono_set
  intro v hv
  have hv0 : 0 < v := lt_of_le_of_lt (σ w).coe_nonneg hv.1
  refine ⟨hv0, ?_⟩
  have hvτ : v.toNNReal < τ w := by
    exact_mod_cast (show (v.toNNReal : ℝ) < (τ w : ℝ) by
      rw [Real.coe_toNNReal v hv0.le]
      exact hv.2)
  exact (WithTop.coe_lt_coe.mpr hvτ).trans_le hτ

/-- Measurable endpoints give measurable signed interval occupation; [BI-4.7]. -/
theorem measurable_intervalOccupation (V : ℝ → ℝ≥0) (hV : Measurable V)
    (d : ℝ) (σ τ : C(ℝ≥0, ℝ) → ℝ≥0) (hσ : Measurable σ) (hτ : Measurable τ) :
    Measurable (intervalPotentialOccupation V (varianceTwoPathEvalReal d) σ τ) := by
  have hx : Measurable (fun p : ℝ × C(ℝ≥0, ℝ) =>
      varianceTwoPathEvalReal d p.1.toNNReal p.2) := by
    unfold varianceTwoPathEvalReal varianceTwoPathEval
    fun_prop
  have hs : MeasurableSet {p : ℝ × C(ℝ≥0, ℝ) | (σ p.2 : ℝ) < p.1 ∧ p.1 ≤ (τ p.2 : ℝ)} :=
    (measurableSet_lt (hσ.coe_nnreal_real.comp measurable_snd) measurable_fst).inter
      (measurableSet_le measurable_fst (hτ.coe_nnreal_real.comp measurable_snd))
  have hm := ((hV.comp hx).coe_nnreal_ennreal).indicator hs
  have he (w : C(ℝ≥0, ℝ)) : intervalPotentialOccupation V (varianceTwoPathEvalReal d) σ τ w =
      ∫⁻ v : ℝ, {p : ℝ × C(ℝ≥0, ℝ) | (σ p.2 : ℝ) < p.1 ∧ p.1 ≤ (τ p.2 : ℝ)}.indicator
        (fun p => (V (varianceTwoPathEvalReal d p.1.toNNReal p.2) : ℝ≥0∞)) (v, w) := by
    rw [intervalPotentialOccupation, ← lintegral_indicator measurableSet_Ioc]
    rfl
  rw [funext he]
  exact Measurable.lintegral_prod_left (f := fun v w =>
    {p : ℝ × C(ℝ≥0, ℝ) | (σ p.2 : ℝ) < p.1 ∧ p.1 ≤ (τ p.2 : ℝ)}.indicator
      (fun p => (V (varianceTwoPathEvalReal d p.1.toNNReal p.2) : ℝ≥0∞)) (v, w)) hm

/-- Mass and support bound the first spatial moment; [BI-4.7]. -/
theorem potential_first_moment_le (V : ℝ → ℝ≥0) (hV : Measurable V) (L M : ℝ≥0) (hmass : (∫⁻ b : ℝ, (V b : ℝ≥0∞)) ≤ M)
    (hsupport : ∀ b : ℝ, (L : ℝ) < |b| → V b = 0) :
    IntegrableOn (fun b : ℝ => b * (V b : ℝ)) (Ioi 0) volume ∧ (∫ b : ℝ in Ioi 0, b * (V b : ℝ)) ≤ (L : ℝ) * M := by
  have hi : Integrable (fun b => (V b : ℝ)) volume := by
    rw [Integrable, and_iff_right hV.coe_nnreal_real.aestronglyMeasurable, hasFiniteIntegral_iff_ofNNReal]
    exact hmass.trans_lt ENNReal.coe_lt_top
  have hle (b : ℝ) (hb : b ∈ Ioi (0 : ℝ)) : b * (V b : ℝ) ≤ (L : ℝ) * V b := by
    by_cases hL : (L : ℝ) < |b|
    · rw [hsupport b hL, NNReal.coe_zero, mul_zero, mul_zero]
    · apply mul_le_mul_of_nonneg_right _ (V b).coe_nonneg
      rw [abs_of_pos hb] at hL
      exact le_of_not_gt hL
  have hj : IntegrableOn (fun b : ℝ => b * (V b : ℝ)) (Ioi 0) volume := by
    apply (hi.const_mul (L : ℝ)).integrableOn.mono' (measurable_id.mul hV.coe_nnreal_real).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with b hb
    change ‖b * (V b : ℝ)‖ ≤ (L : ℝ) * V b
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.le (V b).coe_nonneg)]
    exact hle b hb
  have hmassreal : (∫ b : ℝ, (V b : ℝ)) ≤ (M : ℝ) := (lintegral_coe_le_coe_iff_integral_le hi).mp hmass
  refine ⟨hj, ?_⟩
  calc
    _ ≤ ∫ b : ℝ in Ioi 0, (L : ℝ) * V b := integral_mono_ae hj (hi.const_mul (L : ℝ)).integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ioi hle)
    _ ≤ ∫ b : ℝ, (L : ℝ) * V b := integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall fun b => mul_nonneg L.coe_nonneg (V b).coe_nonneg)
      (hi.const_mul (L : ℝ))
    _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hmassreal L.coe_nonneg

/-- An interval before killing has at most the killed occupation norm; [BI-4.7]. -/
theorem nonnegative_interval_norm_bound (p : ℝ) (hp : 1 ≤ p) : ∃ C : ℝ≥0, ∀ (W : ProbabilityMeasure C(ℝ≥0, ℝ)),
      IsBrownianReal (fun u w => w u) W.toMeasure →
      ∀ (V : ℝ → ℝ≥0), Measurable V →
      ∀ B : ℝ≥0, (∀ b, V b ≤ B) →
      IntegrableOn (fun b : ℝ => b * (V b : ℝ)) (Ioi 0) volume →
      ∀ (a T : ℝ≥0) (σ τ : C(ℝ≥0, ℝ) → ℝ≥0),
      Measurable σ → Measurable τ →
      (∀ᵐ w ∂W.toMeasure, τ w ≤ hittingBtwn (varianceTwoPathEvalReal a) ({0} : Set ℝ) 0 T w) →
      (∀ w, intervalPotentialOccupation V (varianceTwoPathEvalReal a) σ τ w ≠ ⊤) ∧
      eLpNorm (fun w => (intervalPotentialOccupation V (varianceTwoPathEvalReal a) σ τ w).toReal)
        (ENNReal.ofReal p) W.toMeasure ≤ ENNReal.ofReal ((C : ℝ) * ∫ b : ℝ in Ioi 0, b * (V b : ℝ)) := by
  obtain ⟨C, hC⟩ := brownian_killedPotentialOccupation_eLpNorm_le_provider p hp
  refine ⟨C, ?_⟩
  intro W hW V hV B hB hmoment a T σ τ hσ hτ hstop
  have hc : HasContinuousPaths (varianceTwoPathEvalReal (a : ℝ)) := fun w => by
    unfold varianceTwoPathEvalReal varianceTwoPathEval
    fun_prop
  have hfinite (w : C(ℝ≥0, ℝ)) := (intervalPotentialOccupation_real_formula_provider V hV B hB
      (varianceTwoPathEvalReal a) hc σ τ w).2.1
  have hm := (measurable_intervalOccupation V hV a σ τ hσ hτ).ennreal_toReal
  obtain ⟨hkill, _, hnorm⟩ := hC W hW V hV hmoment a
  refine ⟨hfinite, (eLpNorm_mono_ae hm.aestronglyMeasurable ?_).trans hnorm⟩
  filter_upwards [hstop, hkill] with w hw hk
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono hk (intervalPotentialOccupation_le_killed V a T σ τ w hw)

/-- Reflection gives signed-start bounds without an even potential; [BI-4.7]. -/
theorem signed_interval_norm_bound (p : ℝ) (hp : 1 ≤ p) : ∃ C : ℝ≥0, ∀ (W : ProbabilityMeasure C(ℝ≥0, ℝ)),
      IsBrownianReal (fun u w => w u) W.toMeasure →
      ∀ (V : ℝ → ℝ≥0), Measurable V →
      ∀ B : ℝ≥0, (∀ b, V b ≤ B) →
      IntegrableOn (fun b : ℝ => b * (V b : ℝ)) (Ioi 0) volume →
      IntegrableOn (fun b : ℝ => b * (V (-b) : ℝ)) (Ioi 0) volume →
      ∀ (d : ℝ) (T : ℝ≥0) (σ τ : C(ℝ≥0, ℝ) → ℝ≥0),
      Measurable σ → Measurable τ →
      (∀ᵐ w ∂W.toMeasure, τ w ≤ hittingBtwn (varianceTwoPathEvalReal d) ({0} : Set ℝ) 0 T w) →
      (∀ w, intervalPotentialOccupation V (varianceTwoPathEvalReal d) σ τ w ≠ ⊤) ∧
      eLpNorm (fun w => (intervalPotentialOccupation V (varianceTwoPathEvalReal d) σ τ w).toReal)
        (ENNReal.ofReal p) W.toMeasure ≤ ENNReal.ofReal ((C : ℝ) *
          max (∫ b : ℝ in Ioi 0, b * (V b : ℝ)) (∫ b : ℝ in Ioi 0, b * (V (-b) : ℝ))) := by
  obtain ⟨C, hC⟩ := nonnegative_interval_norm_bound p hp
  refine ⟨C, ?_⟩
  intro W hW V hV B hB hplus hminus d T σ τ hσ hτ hstop
  by_cases hd : 0 ≤ d
  · have h := hC W hW V hV B hB hplus d.toNNReal T σ τ hσ hτ
    rw [Real.coe_toNNReal d hd] at h
    obtain ⟨hf, hn⟩ := h hstop
    exact ⟨hf, hn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_left _ _) C.coe_nonneg))⟩
  · let a := (-d).toNNReal
    have ha : (a : ℝ) = -d := Real.coe_toNNReal _ (neg_nonneg.mpr (le_of_not_ge hd))
    have heval (t : ℝ≥0) (w : C(ℝ≥0, ℝ)) : varianceTwoPathEvalReal a t (-w) = -varianceTwoPathEvalReal d t w := by
      unfold varianceTwoPathEvalReal varianceTwoPathEval
      rw [ha]
      simp only [NNReal.coe_zero, zero_add, ContinuousMap.neg_apply]
      ring
    have hhit (w : C(ℝ≥0, ℝ)) : hittingBtwn (varianceTwoPathEvalReal a) ({0} : Set ℝ) 0 T (-w) =
          hittingBtwn (varianceTwoPathEvalReal d) ({0} : Set ℝ) 0 T w := by
      have hroot (t : ℝ≥0) : varianceTwoPathEvalReal a t (-w) ∈ ({0} : Set ℝ) ↔
          varianceTwoPathEvalReal d t w ∈ ({0} : Set ℝ) := by
        change varianceTwoPathEvalReal a t (-w) = 0 ↔ varianceTwoPathEvalReal d t w = 0
        rw [heval, neg_eq_zero]
      have hsets : {t | varianceTwoPathEvalReal a t (-w) ∈ ({0} : Set ℝ)} =
          {t | varianceTwoPathEvalReal d t w ∈ ({0} : Set ℝ)} := by
        ext t
        exact hroot t
      have hex : (∃ j ∈ Icc 0 T, varianceTwoPathEvalReal a j (-w) ∈ ({0} : Set ℝ)) ↔
          ∃ j ∈ Icc 0 T, varianceTwoPathEvalReal d j w ∈ ({0} : Set ℝ) := by
        exact exists_congr fun t => and_congr_right fun _ => hroot t
      unfold hittingBtwn
      rw [hsets]
      by_cases h : ∃ j ∈ Icc 0 T, varianceTwoPathEvalReal a j (-w) ∈ ({0} : Set ℝ)
      · rw [ite_eq_left h, ite_eq_left (hex.mp h)]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h (hex.mpr h'))]
    let Wneg : ProbabilityMeasure C(ℝ≥0, ℝ) := W.map (fun w => -w)
    have hWneg : IsBrownianReal (fun u w => w u) Wneg.toMeasure :=
      brownian_continuousPath_map W.toMeasure (fun w => -w) hW.neg
    have hstop' : ∀ᵐ w ∂Wneg.toMeasure, τ (-w) ≤ hittingBtwn (varianceTwoPathEvalReal a) ({0} : Set ℝ) 0 T w := by
      apply measurableEmbedding_neg.ae_map_iff.mpr
      filter_upwards [hstop] with w hw
      simpa only [neg_neg, hhit] using hw
    have hmneg : Measurable (fun w : C(ℝ≥0, ℝ) => -w) := measurable_neg
    obtain ⟨hf, hn⟩ := hC Wneg hWneg (fun b => V (-b)) (hV.comp measurable_neg) B
      (fun b => hB (-b)) hminus a T (fun w => σ (-w)) (fun w => τ (-w))
      (hσ.comp hmneg) (hτ.comp hmneg) hstop'
    have he (w : C(ℝ≥0, ℝ)) : intervalPotentialOccupation (fun b => V (-b)) (varianceTwoPathEvalReal a)
          (fun w => σ (-w)) (fun w => τ (-w)) (-w) =
        intervalPotentialOccupation V (varianceTwoPathEvalReal d) σ τ w := by
      unfold intervalPotentialOccupation
      simp only [neg_neg]
      apply lintegral_congr
      intro t
      rw [heval, neg_neg]
    have hm := (measurable_intervalOccupation (fun b => V (-b)) (hV.comp measurable_neg) a
      (fun w => σ (-w)) (fun w => τ (-w)) (hσ.comp hmneg) (hτ.comp hmneg)).ennreal_toReal
    rw [show Wneg.toMeasure = W.toMeasure.map (fun w => -w) from rfl,
      eLpNorm_map_measure hm.aestronglyMeasurable hmneg.aemeasurable] at hn
    have hefun : (fun w => (intervalPotentialOccupation (fun b => V (-b)) (varianceTwoPathEvalReal a)
        (fun w => σ (-w)) (fun w => τ (-w)) (-w)).toReal) =
        (fun w => (intervalPotentialOccupation V (varianceTwoPathEvalReal d) σ τ w).toReal) :=
      funext fun w => congrArg ENNReal.toReal (he w)
    change eLpNorm (fun w => (intervalPotentialOccupation (fun b => V (-b)) (varianceTwoPathEvalReal a)
      (fun w => σ (-w)) (fun w => τ (-w)) (-w)).toReal) _ _ ≤ _ at hn
    rw [hefun] at hn
    exact ⟨fun w => (he w) ▸ hf (-w), hn.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (le_max_right _ _) C.coe_nonneg))⟩

/-- Mass and support bound both half-line spatial moments; [BI-4.7]. -/
theorem potential_two_moments_le (V : ℝ → ℝ≥0) (hV : Measurable V) (L M : ℝ≥0) (hmass : (∫⁻ b : ℝ, (V b : ℝ≥0∞)) ≤ M)
    (hsupport : ∀ b : ℝ, (L : ℝ) < |b| → V b = 0) :
    IntegrableOn (fun b : ℝ => b * (V b : ℝ)) (Ioi 0) volume ∧
      IntegrableOn (fun b : ℝ => b * (V (-b) : ℝ)) (Ioi 0) volume ∧
      max (∫ b : ℝ in Ioi 0, b * (V b : ℝ)) (∫ b : ℝ in Ioi 0, b * (V (-b) : ℝ)) ≤ (L : ℝ) * M := by
  have hm : (∫⁻ b : ℝ, (V (-b) : ℝ≥0∞)) ≤ M := by
    rw [(Measure.measurePreserving_neg (volume : Measure ℝ)).lintegral_comp_emb
      measurableEmbedding_neg (fun b => (V b : ℝ≥0∞))]
    exact hmass
  obtain ⟨hi, hb⟩ := potential_first_moment_le V hV L M hmass hsupport
  obtain ⟨hi', hb'⟩ := potential_first_moment_le (fun b => V (-b)) (hV.comp measurable_neg)
    L M hm (fun b h => hsupport (-b) (by simpa only [abs_neg] using h))
  exact ⟨hi, hi', max_le hb hb'⟩

/-- Uniform scale bounds for interval occupation and squared-potential occupation; [BI-4.7, BI-4.8]. -/
theorem brownian_intervalPotentialOccupation_uniform_bounds_provider (p : ℝ) (hp : 1 ≤ p) (A K : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (W : ProbabilityMeasure C(ℝ≥0, ℝ)), IsBrownianReal (fun u w => w u) W.toMeasure → ∀ ε : ℝ≥0, 0 < ε →
      ∀ (V : ℝ → ℝ≥0), Measurable V →
      (∫⁻ b : ℝ, (V b : ℝ≥0∞)) ≤ 1 →
      (∀ b : ℝ, (A : ℝ) * (ε : ℝ) < |b| → V b = 0) →
      (∀ b : ℝ, V b ≤ K / ε) →
      ∀ (d : ℝ) (T : ℝ≥0) (σ τ : C(ℝ≥0, ℝ) → ℝ≥0),
      Measurable σ → Measurable τ →
      (∀ᵐ w ∂W.toMeasure, σ w ≤ τ w ∧ τ w ≤ hittingBtwn (varianceTwoPathEvalReal d) ({0} : Set ℝ) 0 T w) →
      (∀ w, intervalPotentialOccupation V (varianceTwoPathEvalReal d) σ τ w ≠ ⊤ ∧
        intervalPotentialOccupation (fun b => V b ^ 2) (varianceTwoPathEvalReal d) σ τ w ≠ ⊤) ∧
      MemLp (fun w =>
        (intervalPotentialOccupation V (varianceTwoPathEvalReal d) σ τ w).toReal)
        (ENNReal.ofReal p) W.toMeasure ∧
      MemLp (fun w =>
        (intervalPotentialOccupation (fun b => V b ^ 2) (varianceTwoPathEvalReal d) σ τ w).toReal)
        (ENNReal.ofReal p) W.toMeasure ∧
      eLpNorm (fun w =>
          (intervalPotentialOccupation V (varianceTwoPathEvalReal d) σ τ w).toReal)
          (ENNReal.ofReal p) W.toMeasure ≤ (C * ε : ℝ≥0) ∧
      eLpNorm (fun w =>
          (intervalPotentialOccupation (fun b => V b ^ 2) (varianceTwoPathEvalReal d) σ τ w).toReal)
          (ENNReal.ofReal p) W.toMeasure ≤ (C : ℝ≥0∞) := by
  obtain ⟨D, hD⟩ := signed_interval_norm_bound p hp
  let C := D * A * (1 + K)
  refine ⟨C, ?_⟩
  intro W hW ε hε V hV hmass hsupport hbound d T σ τ hσ hτ hstop
  let L := A * ε
  let B := K / ε
  have hs : ∀ b : ℝ, (L : ℝ) < |b| → V b = 0 := by
    simpa only [L, NNReal.coe_mul] using hsupport
  have hmass2 : (∫⁻ b : ℝ, ((V b ^ 2 : ℝ≥0) : ℝ≥0∞)) ≤ B := by
    calc
      _ ≤ ∫⁻ b : ℝ, (B : ℝ≥0∞) * (V b : ℝ≥0∞) := by
        apply lintegral_mono
        intro b
        change ((V b ^ 2 : ℝ≥0) : ℝ≥0∞) ≤ (B : ℝ≥0∞) * (V b : ℝ≥0∞)
        rw [← ENNReal.coe_mul]
        apply ENNReal.coe_le_coe.mpr
        rw [pow_two]
        exact mul_le_mul (hbound b) le_rfl (by positivity) (by positivity)
      _ = (B : ℝ≥0∞) * ∫⁻ b : ℝ, (V b : ℝ≥0∞) := lintegral_const_mul _ hV.coe_nnreal_ennreal
      _ ≤ _ := by simpa only [mul_one] using (mul_le_mul le_rfl hmass (by positivity) (by positivity))
  have hs2 : ∀ b : ℝ, (L : ℝ) < |b| → V b ^ 2 = 0 := fun b hb => by
    rw [hs b hb, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  obtain ⟨hi, hi', hm⟩ := potential_two_moments_le V hV L 1 hmass hs
  obtain ⟨hi2, hi2', hm2⟩ := potential_two_moments_le (fun b => V b ^ 2) (hV.pow_const 2) L B hmass2 hs2
  have hb2 : ∀ b, V b ^ 2 ≤ B ^ 2 := fun b => by
    simp only [pow_two]
    exact mul_le_mul (hbound b) (hbound b) (by positivity) (by positivity)
  have hτstop := hstop.mono fun _ hw => hw.2
  obtain ⟨hf, hn⟩ := hD W hW V hV B hbound hi hi' d T σ τ hσ hτ hτstop
  obtain ⟨hf2, hn2⟩ := hD W hW (fun b => V b ^ 2) (hV.pow_const 2) (B ^ 2) hb2 hi2 hi2' d T σ τ hσ hτ hτstop
  have hscale : L * B = A * K := by
    dsimp [L, B]
    calc
      A * ε * (K / ε) = A * (K / ε * ε) := by ring
      _ = A * K := by rw [div_mul_cancel₀ K hε.ne']
  have hc1 : (D : ℝ) * ((L : ℝ) * 1) ≤ ((C * ε : ℝ≥0) : ℝ) := by
    change (D : ℝ) * ((A : ℝ) * ε * 1) ≤ ((D * A * (1 + K) * ε : ℝ≥0) : ℝ)
    push_cast
    nlinarith only [mul_nonneg (mul_nonneg D.coe_nonneg A.coe_nonneg) (mul_nonneg K.coe_nonneg ε.coe_nonneg)]
  have hc2 : (D : ℝ) * ((L : ℝ) * B) ≤ (C : ℝ) := by
    rw [← NNReal.coe_mul, hscale]
    change (D : ℝ) * ((A * K : ℝ≥0) : ℝ) ≤ ((D * A * (1 + K) : ℝ≥0) : ℝ)
    push_cast
    nlinarith only [mul_nonneg D.coe_nonneg A.coe_nonneg]
  have hn' : eLpNorm (fun w => (intervalPotentialOccupation V
      (varianceTwoPathEvalReal d) σ τ w).toReal) (ENNReal.ofReal p) W.toMeasure ≤ (C * ε : ℝ≥0) := by
    apply hn.trans
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left hm D.coe_nonneg).trans hc1
  have hn2' : eLpNorm (fun w => (intervalPotentialOccupation (fun b => V b ^ 2)
      (varianceTwoPathEvalReal d) σ τ w).toReal) (ENNReal.ofReal p) W.toMeasure ≤ (C : ℝ≥0∞) := by
    apply hn2.trans
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left hm2 D.coe_nonneg).trans hc2
  exact ⟨fun w => ⟨hf w, hf2 w⟩, hn'.trans_lt ENNReal.coe_lt_top, hn2'.trans_lt ENNReal.coe_lt_top, hn', hn2'⟩
end PathLaws
