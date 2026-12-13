module

public import ExtremeDecomposition.Proofs.RationalInvariantTailPullbackAux
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RationalTimeStationaryDistributionsEqRealTime

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

open RationalTailPullback

private theorem invariant_of_bind {E : Type*} [MeasurableSpace E]
    (K : MarkovKernel E) (ν : ProbabilityMeasure E)
    (h : (ν : Measure E).bind K.val = ν) : IsInvariantMeasure K ν := by
  intro C hC
  refine ⟨K.val.measurable_coe hC, ?_⟩
  rw [← Measure.bind_apply hC K.val.aemeasurable, h]

private theorem bind_of_invariant {E : Type*} [MeasurableSpace E]
    (K : MarkovKernel E) (ν : ProbabilityMeasure E) (h : IsInvariantMeasure K ν) :
    (ν : Measure E).bind K.val = ν := by
  apply Measure.ext
  intro C hC
  rw [Measure.bind_apply hC K.val.aemeasurable]
  exact (h C hC).2.symm

/-- Dynkin Theorem 12.1, with the DY-A2 repair: a positive rational invariant-tail
restriction is a stationary real-time Markov probability. -/
theorem rationalInvariantTail_normalized_restriction {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p)
    (B : Set (ProcessPath (fun _ : ℚ => E)))
    (hB : MeasurableSet[rationalTimeInvariantTailField E] B)
    (P : realTimeStationaryMarkovLaws p)
    (hpos : (P.val : Measure _) (rationalSkeleton ⁻¹' B) ≠ 0) :
    ∃ R : realTimeStationaryMarkovLaws p, (R.val : Measure _) =
      ((P.val : Measure _) (rationalSkeleton ⁻¹' B))⁻¹ •
        (P.val : Measure _).restrict (rationalSkeleton ⁻¹' B) := by
  let A := rationalSkeleton (E := E) ⁻¹' B
  let μ : Measure (ℝ → E) := P.val
  have hBq := MeasurableSpace.measurableSet_iInf.mp hB
  have htail : MeasurableSet[realTimeTailField E] A := pullback_tail (hBq 0).1
  have hpast (s : ℝ) : MeasurableSet[pastLE (fun _ : ℝ => E) s] A :=
    MeasurableSpace.measurableSet_iInf.mp htail s
  have hA : MeasurableSet A := past_le 0 _ (hpast 0)
  -- Normalize the restriction and absorb the event into (9.4)'s past tests.
  have hprob : IsProbabilityMeasure ((μ A)⁻¹ • μ.restrict A) := by
    constructor
    rw [Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos (measure_ne_top _ _)
  let R : ProbabilityMeasure (ℝ → E) := ⟨(μ A)⁻¹ • μ.restrict A, hprob⟩
  have hR : (R : Measure _) = (μ A)⁻¹ • μ.restrict A := rfl
  have hmarkov : R ∈ realTimeMarkovLaws p :=
    normalized_markov (realTimeTransitions p) P.val R P.property.1 A hpast hpos hR
  -- Literal rational invariance of B makes its pullback rational-shift invariant.
  have hAq (q : ℚ) : realTimeShift (q : ℝ) ⁻¹' A = A := by
    have heq : rationalSkeleton ∘ realTimeShift (q : ℝ) =
        rationalTimeShift q ∘ rationalSkeleton (E := E) := by
      funext ω r
      change ω ((r : ℝ) + (q : ℝ)) = ω ((r + q : ℚ) : ℝ)
      rw [Rat.cast_add]
    change (rationalSkeleton ∘ realTimeShift (q : ℝ)) ⁻¹' B = _
    rw [heq, Set.preimage_comp, (hBq q).2]
  have hshift (q : ℚ) : MeasurePreserving (realTimeShift (E := E) (q : ℝ))
      (R : Measure (ℝ → E)) (R : Measure (ℝ → E)) :=
    normalized_shift P.val R (q : ℝ) (P.property.2 (q : ℝ)) A hA (hAq q) hR
  let ν := R.map (processCoordinate (0 : ℝ))
  have hratmarg (q : ℚ) : R.map (processCoordinate (q : ℝ)) = ν := by
    simpa only [zero_add] using marginal_shift R (q : ℝ) (hshift q) 0
  -- The two-time Markov identity makes the common rational marginal invariant.
  have hpositive (q : ℚ) (hq : 0 < q) :
      (ν : Measure E).bind (p (NNReal.mk (q : ℝ) (Rat.cast_pos.mpr hq).le)).val = ν := by
    have hid := markovLaw_marginal_bind (realTimeTransitions p) R hmarkov
      (s := 0) (t := (q : ℝ)) (Rat.cast_pos.mpr hq)
    rw [hratmarg q] at hid
    change (ν : Measure E).bind
      (p (NNReal.mk ((q : ℝ) - 0) (sub_pos.mpr (Rat.cast_pos.mpr hq)).le)).val = ν at hid
    have htime : NNReal.mk ((q : ℝ) - 0) (sub_pos.mpr (Rat.cast_pos.mpr hq)).le =
        NNReal.mk (q : ℝ) (Rat.cast_pos.mpr hq).le := by
      apply NNReal.coe_injective
      exact sub_zero _
    rw [htime] at hid
    exact hid
  have hone : (ν : Measure E).bind (p 1).val = ν := by
    simpa only [Rat.cast_one, NNReal.mk_one] using hpositive 1 zero_lt_one
  have hzero : (ν : Measure E).bind (p 0).val = ν := by
    calc
      _ = ((ν : Measure E).bind (p 1).val).bind (p 0).val := by rw [hone]
      _ = (ν : Measure E).bind (p (1 + 0)).val := by
        rw [hp.1 1 0, Measure.bind_bind (p 1).val.aemeasurable (p 0).val.aemeasurable]
        rfl
      _ = ν := by rw [add_zero, hone]
  have hνrat : ν ∈ rationalTimeStationaryDistributions p := by
    intro q hq
    change IsInvariantMeasure (p (NNReal.mk (q : ℝ) (Rat.cast_nonneg.mpr hq))) ν
    apply invariant_of_bind
    rcases eq_or_lt_of_le hq with hq0 | hqpos
    · subst q
      simpa only [Rat.cast_zero, NNReal.mk_zero] using hzero
    · exact hpositive q hqpos
  have hνreal : ν ∈ realTimeStationaryDistributions p := by
    rw [← rationalTimeStationaryDistributions_eq_realTime_provider p hp]
    exact hνrat
  -- Start before each real observation at a rational time; its marginal is ν.
  have hmarg (t : ℝ) : R.map (processCoordinate t) = ν := by
    obtain ⟨q, hq⟩ := exists_rat_lt t
    have hid := markovLaw_marginal_bind (realTimeTransitions p) R hmarkov hq
    rw [hratmarg q] at hid
    apply ProbabilityMeasure.toMeasure_injective
    exact hid.symm.trans (bind_of_invariant _ ν (hνreal ⟨t - q, (sub_pos.mpr hq).le⟩))
  -- Constant marginals and unchanged transition gaps determine stationary cylinders.
  have hcyl (t : ℝ) (ts : List ℝ) (ht : (t :: ts).IsChain (· < ·))
      (C : ℝ → Set E) (hC : ∀ s, MeasurableSet (C s)) :
      (R : Measure (ℝ → E)) {ω | ∀ s ∈ t :: ts, ω s ∈ C s} =
        ∫⁻ x, cylinderKernel (realTimeTransitions p) C hC t ts ht x univ
          ∂((ν : Measure E).restrict (C t)) := by
    have hid := (markovLaw_ordered_cylinder (realTimeTransitions p) R hmarkov
      t ts ht C hC).2
    rwa [hmarg t] at hid
  exact ⟨⟨R, hmarkov, stationary_of_entrance_cylinders p ν R hcyl⟩, hR⟩

/-- Dynkin Theorem 12.1, with the DY-A2 repair: a rational invariant-tail event
pulls back to the common real invariant past tail, and its positive normalized
restrictions remain stationary Markov laws. -/
theorem rationalInvariantTail_pullback_and_restrict {E : Type*} [MeasurableSpace E]
    [StandardBorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p)
    (B : Set (ProcessPath (fun _ : ℚ => E)))
    (hB : MeasurableSet[rationalTimeInvariantTailField E] B) :
    let A := rationalSkeleton ⁻¹' B
    MeasurableSet[realTimeInvariantTailField p] A ∧
      ∀ P : realTimeStationaryMarkovLaws p, (P.val : Measure _) A ≠ 0 →
        ∃ R : realTimeStationaryMarkovLaws p,
          (R.val : Measure _) = ((P.val : Measure _) A)⁻¹ • (P.val : Measure _).restrict A := by
  let A := rationalSkeleton (E := E) ⁻¹' B
  have htail : MeasurableSet[realTimeTailField E] A :=
    pullback_tail (MeasurableSpace.measurableSet_iInf.mp hB 0).1
  have hA : MeasurableSet A := past_le 0 _ (MeasurableSpace.measurableSet_iInf.mp htail 0)
  have hrestrict := rationalInvariantTail_normalized_restriction p hp B hB
  refine ⟨⟨htail, hA, ?_⟩, hrestrict⟩
  intro P hP t
  let μ : Measure (ℝ → E) := P
  have hshift := hP.2 t
  have hpre : MeasurableSet (realTimeShift t ⁻¹' A) := hA.preimage hshift.measurable
  have hmass : μ (realTimeShift t ⁻¹' A) = μ A := hshift.measure_preimage hA.nullMeasurableSet
  by_cases hzero : μ A = 0
  · -- A null event and each of its translates both vanish almost surely.
    have hnA := measure_eq_zero_iff_ae_notMem.mp hzero
    have hnpre := measure_eq_zero_iff_ae_notMem.mp (hmass.trans hzero)
    filter_upwards [hnA, hnpre] with ω hω hωpre
    exact ⟨fun h => (hω h).elim, fun h => (hωpre h).elim⟩
  · -- Stationarity of the normalized restriction identifies the intersection mass.
    obtain ⟨R, hR⟩ := hrestrict ⟨P, hP⟩ hzero
    have hRmass := (R.property.2 t).measure_preimage hA.nullMeasurableSet
    rw [hR, Measure.smul_apply, Measure.smul_apply,
      Measure.restrict_apply hpre, Measure.restrict_apply hA, Set.inter_self] at hRmass
    change (μ A)⁻¹ * μ (realTimeShift t ⁻¹' A ∩ A) = (μ A)⁻¹ * μ A at hRmass
    have hinter : μ (realTimeShift t ⁻¹' A ∩ A) = μ A := by
      have hid := congrArg (fun x : ℝ≥0∞ => μ A * x) hRmass
      simpa only [smul_eq_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel hzero (measure_ne_top _ _), one_mul] using hid
    -- Equal masses turn both inclusions of the intersection into a.e. equalities.
    have hleft : realTimeShift t ⁻¹' A ∩ A =ᵐ[μ] A :=
      ae_eq_of_subset_of_measure_ge inter_subset_right hinter.ge
        (hpre.inter hA).nullMeasurableSet (measure_ne_top _ _)
    have hright : realTimeShift t ⁻¹' A ∩ A =ᵐ[μ] realTimeShift t ⁻¹' A :=
      ae_eq_of_subset_of_measure_ge inter_subset_left (hmass.trans hinter.symm).le
        (hpre.inter hA).nullMeasurableSet (measure_ne_top _ _)
    filter_upwards [hleft.symm.trans hright] with ω hω
    exact Iff.of_eq hω

end ExtremeDecomposition

end
