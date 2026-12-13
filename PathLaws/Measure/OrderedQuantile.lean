module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Ordered inverse distribution functions

The inverse distribution function is defined only for levels strictly between zero and one.
Its rational threshold tests give joint measurability for probability kernels.
-/

@[expose] public section

open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology

namespace PathLaws

/-- The inverse distribution function at an interior probability level. -/
noncomputable def orderedQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : Ioo (0 : ℝ) 1) : ℝ :=
  sSup {x : ℝ | cdf μ x < u.1}

private lemma quantile_set_nonempty (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : Ioo (0 : ℝ) 1) :
    {x : ℝ | cdf μ x < u.1}.Nonempty :=
  ((tendsto_cdf_atBot μ).eventually_lt_const u.2.1).exists

private lemma quantile_set_bddAbove (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : Ioo (0 : ℝ) 1) :
    BddAbove {x : ℝ | cdf μ x < u.1} := by
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop μ).eventually_const_lt u.2.2).exists
  refine ⟨b, fun x hx => ?_⟩
  by_contra! h
  exact (not_lt_of_ge ((monotone_cdf μ h.le).trans hx.le)) hb

/-- The inverse CDF is at most a threshold exactly when the level is at most the CDF there
(the inverse distribution theorem). General helper for the inverse-CDF coupling at `L-char`. -/
theorem orderedQuantile_le_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : Ioo (0 : ℝ) 1) (x : ℝ) :
    orderedQuantile μ u ≤ x ↔ u.1 ≤ cdf μ x := by
  constructor
  · intro h
    -- Right continuity turns the inequalities strictly to the right into the endpoint inequality.
    have hright : ∀ y ∈ Ioi x, u.1 ≤ cdf μ y := by
      intro y hy
      by_contra! hlt
      have := le_csSup (quantile_set_bddAbove μ u) hlt
      exact (not_le_of_gt hy) (this.trans h)
    exact le_of_tendsto_of_tendsto (b := 𝓝[>] x)
      (g := cdf μ) continuousWithinAt_const
      (continuousWithinAt_Ioi_iff_Ici.mpr ((cdf μ).right_continuous x))
      (eventually_nhdsWithin_of_forall hright)
  · intro h
    -- Monotonicity bounds every point in the defining lower set.
    apply csSup_le (quantile_set_nonempty μ u)
    intro y hy
    by_contra! hxy
    exact (not_lt_of_ge (h.trans (monotone_cdf μ hxy.le))) hy

/-- Strict lower threshold tests for the inverse CDF are rational tests
(the rational threshold form of the inverse distribution theorem).
General helper for the measurable inverse-CDF coupling at `L-char`. -/
theorem lt_orderedQuantile_iff (μ : Measure ℝ) [IsProbabilityMeasure μ] (u : Ioo (0 : ℝ) 1) (x : ℝ) :
    x < orderedQuantile μ u ↔ ∃ q : ℚ, x < (q : ℝ) ∧ cdf μ q < u.1 := by
  constructor
  · intro h
    obtain ⟨q, hxq, hqu⟩ := exists_rat_btwn h
    exact ⟨q, hxq, lt_of_not_ge (fun hu => not_le_of_gt hqu
      ((orderedQuantile_le_iff μ u q).2 hu))⟩
  · rintro ⟨q, hxq, hq⟩
    exact hxq.trans_le (le_csSup (quantile_set_bddAbove μ u) hq)

/-- Reversing the CDF inequality orders the inverse distribution functions
(the stochastic domination quantile comparison).
General helper for the ordered coupling at `L-char` and `lm:Q-mono`. -/
theorem orderedQuantile_le_of_cdf_le (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ x, cdf ν x ≤ cdf μ x) (u : Ioo (0 : ℝ) 1) :
    orderedQuantile μ u ≤ orderedQuantile ν u := by
  apply (orderedQuantile_le_iff μ u _).2
  exact ((orderedQuantile_le_iff ν u _).1 le_rfl).trans (h _)

/-- A CDF gap across two distinct positions separates their inverse distribution functions
(the strict quantile comparison criterion).
General helper for the strict inverse-CDF comparison at `L-char`. -/
theorem orderedQuantile_lt_of_cdf_gap (μ ν : Measure ℝ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (u : Ioo (0 : ℝ) 1)
    {x y : ℝ} (hxy : x < y) (hμ : u.1 ≤ cdf μ x) (hν : cdf ν y < u.1) :
    orderedQuantile μ u < orderedQuantile ν u := by
  have hleft := (orderedQuantile_le_iff μ u x).2 hμ
  have hright := le_csSup (quantile_set_bddAbove ν u) hν
  exact hleft.trans_lt (hxy.trans_le hright)

/-- Inverse CDFs of a probability kernel are jointly measurable
(the rational threshold construction).
General helper for the inverse-CDF coupling at `L-char` and `lm:Q-mono`. -/
theorem measurable_orderedQuantile {A : Type*} [MeasurableSpace A]
    (κ : Kernel A ℝ) [IsMarkovKernel κ] :
    Measurable (fun p : A × Ioo (0 : ℝ) 1 => orderedQuantile (κ p.1) p.2) := by
  apply measurable_of_Ioi
  intro x
  have hset : {p : A × Ioo (0 : ℝ) 1 | x < orderedQuantile (κ p.1) p.2} =
      ⋃ (q : ℚ) (_ : x < (q : ℝ)), {p | cdf (κ p.1) q < p.2.1} := by
    ext p
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop, lt_orderedQuantile_iff]
  change MeasurableSet {p : A × Ioo (0 : ℝ) 1 | x < orderedQuantile (κ p.1) p.2}
  rw [hset]
  refine MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => ?_
  simp_rw [cdf_eq_real, measureReal_def]
  exact measurableSet_lt
    ((κ.measurable_coe measurableSet_Iic).comp measurable_fst).ennreal_toReal
    measurable_snd.subtype_val

/-- Applying the inverse CDF to an interior uniform level gives the original probability
distribution (the inverse transform theorem).
General helper for the inverse-CDF coupling at `L-char` and `lm:Q-mono`. -/
theorem map_orderedQuantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (volume.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ)).map (orderedQuantile μ) = μ := by
  let e : MeasurableEmbedding ((↑) : Ioo (0 : ℝ) 1 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioo
  have hprob : IsProbabilityMeasure (volume.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ)) := by
    constructor
    rw [e.comap_apply]
    simp only [Subtype.range_coe, image_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  let := hprob
  have hmeas : Measurable (orderedQuantile μ) :=
    (measurable_orderedQuantile (Kernel.const Unit μ)).comp
      (show Measurable (fun u : Ioo (0 : ℝ) 1 => ((), u)) from
        measurable_const.prodMk measurable_id)
  apply Measure.ext_of_Iic _ μ
  intro x
  rw [Measure.map_apply hmeas measurableSet_Iic, e.comap_apply, ← ofReal_cdf μ x]
  have himage : ((↑) : Ioo (0 : ℝ) 1 → ℝ) ''
      ((orderedQuantile μ) ⁻¹' Iic x) = Ioo (0 : ℝ) 1 ∩ Iic (cdf μ x) := by
    ext u
    simp only [mem_image, mem_preimage, mem_Iic, orderedQuantile_le_iff, mem_inter_iff,
      Subtype.exists, exists_and_right, exists_prop, exists_eq_right]
  rw [himage]
  -- The two possible endpoint conventions have the same Lebesgue measure.
  apply le_antisymm
  · calc
      volume (Ioo (0 : ℝ) 1 ∩ Iic (cdf μ x)) ≤ volume (Ioc 0 (cdf μ x)) :=
        measure_mono (fun _ h => ⟨h.1.1, h.2⟩)
      _ = ENNReal.ofReal (cdf μ x) := by rw [Real.volume_Ioc, sub_zero]
  · calc
      ENNReal.ofReal (cdf μ x) = volume (Ioo 0 (cdf μ x)) := by
        rw [Real.volume_Ioo, sub_zero]
      _ ≤ volume (Ioo (0 : ℝ) 1 ∩ Iic (cdf μ x)) :=
        measure_mono (fun _ h => ⟨⟨h.1, h.2.trans_le (cdf_le_one μ x)⟩, h.2.le⟩)

end PathLaws
