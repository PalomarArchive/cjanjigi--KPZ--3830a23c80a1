module

public import ExtremeDecomposition.Frozen.Core.SufficientField.IsMeasurableMarkovSemigroup
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeStationaryDistributions
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RationalTimeStationaryDistributions
public import ExtremeDecomposition.Provider.Core.Sufficiency.AllProbabilitiesIsSeparableClass
public import ExtremeDecomposition.Proofs.PositiveRationalPeriods
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Prod

/-!
The measurable real-time repair of Dynkin §12.2: rational stationarity determines
stationarity at every real time, without continuity or an identity assumption at zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ExtremeDecomposition

private theorem invariant_iff_bind_eq {E : Type*} [MeasurableSpace E]
    (Q : MarkovKernel E) (ν : ProbabilityMeasure E) :
    IsInvariantMeasure Q ν ↔ (ν : Measure E).bind Q.val = (ν : Measure E) := by
  constructor
  · intro h
    apply Measure.ext
    intro A hA
    rw [Measure.bind_apply hA Q.val.aemeasurable]
    exact (h A hA).2.symm
  · intro h A hA
    refine ⟨Q.val.measurable_coe hA, ?_⟩
    rw [← Measure.bind_apply hA Q.val.aemeasurable, h]

private theorem semigroup_bind_add {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p)
    (ν : Measure E) (s t : ℝ≥0) :
    ν.bind (p (s + t)).val = (ν.bind (p s).val).bind (p t).val := by
  rw [hp.1 s t, Measure.bind_bind (p s).val.aemeasurable (p t).val.aemeasurable]
  rfl

private theorem semigroup_eval_measurable {E : Type*} [m : MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) (hp : IsMeasurableMarkovSemigroup p)
    (ν : ProbabilityMeasure E) (A : Set E) (hA : MeasurableSet A) :
    Measurable (fun t : ℝ≥0 => ((ν : Measure E).bind (p t).val A).toReal) := by
  -- Apply the bounded-test premise to the indicator of the event.
  have hf : IsBoundedMeasurable m (A.indicator (fun _ => (1 : ℝ))) := by
    refine ⟨measurable_const.indicator hA, 1, ?_⟩
    intro x
    by_cases hx : x ∈ A <;> simp [hx]
  obtain ⟨Vf, hVf, hVfm⟩ := hp.2 _ hf
  have heq (t : ℝ≥0) (x : E) : ENNReal.ofReal (Vf t x) = (p t).val x A := by
    let : IsMarkovKernel (p t).val := (p t).property
    rw [(hVf t x).2]
    change ENNReal.ofReal (∫ y, A.indicator 1 y ∂(p t).val x) = _
    rw [integral_indicator_one hA, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hkernel : Measurable (fun z : ℝ≥0 × E => (p z.1).val z.2 A) := by
    have hfun : (fun z : ℝ≥0 × E => ENNReal.ofReal (Vf z.1 z.2)) =
        (fun z : ℝ≥0 × E => (p z.1).val z.2 A) := funext fun z => heq z.1 z.2
    rw [← hfun]
    exact hVfm.ennreal_ofReal
  -- Parameterized integration gives measurability of the orbit evaluation.
  have hint : Measurable (fun t : ℝ≥0 => ∫⁻ x, (p t).val x A ∂(ν : Measure E)) :=
    hkernel.lintegral_prod_right'
  have hfun : (fun t : ℝ≥0 => ((ν : Measure E).bind (p t).val A).toReal) =
      (fun t : ℝ≥0 => (∫⁻ x, (p t).val x A ∂(ν : Measure E)).toReal) :=
    funext fun t => congrArg ENNReal.toReal (Measure.bind_apply hA (p t).val.aemeasurable)
  rw [hfun]
  exact hint.ennreal_toReal

/-- Rational stationarity equals real-time stationarity in the measurable
semigroup of Dynkin §12.2. The common conull orbit law is first shown stationary,
then identified with the initial distribution at a positive rational time. -/
theorem rationalTimeStationaryDistributions_eq_realTime_provider {E : Type*}
    [MeasurableSpace E] [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) :
    rationalTimeStationaryDistributions p = realTimeStationaryDistributions p := by
  classical
  ext ν
  constructor
  · intro hν
    have hrat (q : ℚ) (hq : 0 ≤ q) :
        (ν : Measure E).bind (p (NNReal.mk (q : ℝ) (Rat.cast_nonneg.mpr hq))).val = ν :=
      (invariant_iff_bind_eq _ ν).mp (hν q hq)
    have hone : (ν : Measure E).bind (p 1).val = ν := by
      simpa only [Rat.cast_one, NNReal.mk_one] using hrat 1 zero_le_one
    let orbit : ℝ≥0 → ProbabilityMeasure E := fun t =>
      ⟨(ν : Measure E).bind (p t).val,
        isProbabilityMeasure_bind (p t).val.aemeasurable
          (ae_of_all _ (fun x => (p t).property.isProbabilityMeasure x))⟩
    have horbit (t : ℝ≥0) : (orbit t : Measure E) =
        (ν : Measure E).bind (p t).val := rfl
    -- Rational stationarity and composition make each orbit evaluation periodic.
    have hperiod (q : ℚ) (hq : 0 ≤ q) (t : ℝ) (ht : 0 < t) :
        orbit (t + (q : ℝ)).toNNReal = orbit t.toNNReal := by
      apply ProbabilityMeasure.toMeasure_injective
      let r : ℝ≥0 := NNReal.mk (q : ℝ) (Rat.cast_nonneg.mpr hq)
      have htime : (t + (q : ℝ)).toNNReal =
          r + t.toNNReal := by
        apply NNReal.coe_injective
        simp only [NNReal.coe_add, Real.coe_toNNReal _ ht.le,
          Real.coe_toNNReal _ (add_nonneg ht.le (Rat.cast_nonneg.mpr hq))]
        exact add_comm _ _
      rw [horbit, htime, semigroup_bind_add p hp, hrat q hq]
      rfl
    obtain ⟨C, hcount, hmeas, hsep⟩ :=
      all_probabilities_isSeparableClass_provider (Ω := E)
    let : Countable C := hcount.to_subtype
    -- Each determining evaluation is bounded, measurable and constant a.e.
    have hscalar (A : C) : ∃ c : ℝ,
        ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
          ((orbit t.toNNReal : Measure E) A.val).toReal = c := by
      apply ae_eq_const_of_positive_rat_periodic
      · exact (semigroup_eval_measurable p hp ν A.val (hmeas _ A.property)).comp
          measurable_real_toNNReal
      · refine ⟨1, fun t => ?_⟩
        rw [abs_of_nonneg ENNReal.toReal_nonneg]
        change _ ≤ (1 : ℝ≥0∞).toReal
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      · intro q hq t ht
        rw [hperiod q hq t ht]
    choose c hc using hscalar
    have hcommon : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        ∀ A : C, ((orbit t.toNNReal : Measure E) A.val).toReal = c A :=
      (ae_all_iff).mpr hc
    obtain ⟨u, _hu, huc⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (show volume (Ioi (0 : ℝ)) ≠ 0 by simp) hcommon
    let ρ := orbit u.toNNReal
    -- Countably many evaluations identify one probability law at almost every time.
    have hgood : ∀ᵐ (t : ℝ) ∂volume, 0 < t → orbit t.toNNReal = ρ := by
      apply (ae_restrict_iff' measurableSet_Ioi).mp
      filter_upwards [hcommon] with t ht
      apply hsep _ (mem_univ _) _ (mem_univ _)
      intro A hA
      apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
      exact (ht ⟨A, hA⟩).trans (huc ⟨A, hA⟩).symm
    -- Good times t and t+s show that the common law is invariant, including s=0.
    have hrho (s : ℝ≥0) : (ρ : Measure E).bind (p s).val = ρ := by
      have hshift : ∀ᵐ t ∂volume, 0 < t + (s : ℝ) →
          orbit (t + (s : ℝ)).toNNReal = ρ :=
        (measurePreserving_add_right volume (s : ℝ)).quasiMeasurePreserving.ae hgood
      obtain ⟨t, ht, htg, htsg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
        (show volume (Ioo (0 : ℝ) 1) ≠ 0 by simp)
        ((hgood.and hshift).filter_mono ae_restrict_le)
      have ht0 : 0 < t := ht.1
      have hts0 : 0 < t + (s : ℝ) := add_pos_of_pos_of_nonneg ht0 s.coe_nonneg
      have htime : (t + (s : ℝ)).toNNReal = t.toNNReal + s := by
        apply NNReal.coe_injective
        simp only [NNReal.coe_add, Real.coe_toNNReal _ ht0.le, Real.coe_toNNReal _ hts0.le]
      have heq := congrArg (fun R : ProbabilityMeasure E => (R : Measure E)) (htsg hts0)
      rw [horbit, htime, semigroup_bind_add p hp, ← horbit, htg ht0] at heq
      exact heq
    -- A good time before the rational time 1 identifies the common law with ν.
    obtain ⟨t, ht, htg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      (show volume (Ioo (0 : ℝ) 1) ≠ 0 by simp) (hgood.filter_mono ae_restrict_le)
    have htime : (1 : ℝ≥0) = t.toNNReal + (1 - t).toNNReal := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_one, NNReal.coe_add, Real.coe_toNNReal _ ht.1.le,
        Real.coe_toNNReal _ (sub_nonneg.mpr ht.2.le)]
      ring
    have hνρ : (ν : Measure E) = ρ := by
      calc
        (ν : Measure E) = (ν : Measure E).bind (p 1).val := hone.symm
        _ = ((ν : Measure E).bind (p t.toNNReal).val).bind (p (1 - t).toNNReal).val := by
          rw [htime, semigroup_bind_add p hp]
        _ = (ρ : Measure E).bind (p (1 - t).toNNReal).val := by rw [← horbit, htg ht.1]
        _ = ρ := hrho _
    intro s
    apply (invariant_iff_bind_eq (p s) ν).mpr
    rw [hνρ]
    exact hrho s
  · intro hν q hq
    exact hν ⟨(q : ℝ), Rat.cast_nonneg.mpr hq⟩

end ExtremeDecomposition

end
