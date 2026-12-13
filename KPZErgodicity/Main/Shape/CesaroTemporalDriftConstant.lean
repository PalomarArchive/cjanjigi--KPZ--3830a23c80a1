module

public import KPZErgodicity.Main.Shape.CesaroDenseTemporalMoments
public import KPZErgodicity.Main.Busemann.CesaroLimitTranslation
public import KPZErgodicity.Main.Busemann.CesaroLimitCocycle
public import KPZErgodicity.Main.Shape.CesaroDenseSpatialShape
public import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
public import ErgodicTheory.Endomorphism.Pointwise
public import Mathlib.Dynamics.Ergodic.Function

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators

namespace KPZErgodicity

private theorem temporal_iterate_edge
    {ι : HermiteSobolev.Inclusion} {A : HermiteSobolev.L2Actions}
    (R : HermiteSobolev.TestActions ι A) (D : Set ℝ)
    (p : ExtendedSpace HermiteSobolev.HDual D) (lam : D) (n : ℕ)
    (a b : ℝ × ℝ) :
    extendedBusemann ((extendedTranslation R D 1 0)^[n] p) lam (a, b) =
      extendedBusemann p lam (((n : ℝ) + a.1, a.2), ((n : ℝ) + b.1, b.2)) := by
  -- Each iterate shifts both temporal coordinates by one.
  induction n generalizing a b with
  | zero => simp [extendedBusemann]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [extendedBusemann, extendedTranslation, ContinuousMap.coe_mk] at *
    rw [ih]
    push_cast
    congr 2 <;> ring_nf

private theorem temporal_telescope
    {ι : HermiteSobolev.Inclusion} {A : HermiteSobolev.L2Actions}
    (R : HermiteSobolev.TestActions ι A) (D : Set ℝ)
    (p : ExtendedSpace HermiteSobolev.HDual D) (lam : D)
    (hc : ∀ a b c : ℝ × ℝ, extendedBusemann p lam (a, b) +
      extendedBusemann p lam (b, c) = extendedBusemann p lam (a, c))
    (hz : extendedBusemann p lam ((0, 0), (0, 0)) = 0) (n : ℕ) :
    (∑ j ∈ Finset.range n, extendedBusemann ((extendedTranslation R D 1 0)^[j] p)
      lam ((0, 0), (1, 0))) = extendedBusemann p lam ((0, 0), (n, 0)) := by
  -- Add successive translated edges using cocycle additivity.
  induction n with
  | zero => simpa using hz.symm
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, temporal_iterate_edge]
    simpa only [add_zero, Nat.cast_add, Nat.cast_one] using hc (0, 0) (n, 0) (n + 1, 0)

/-- The CDRP temporal edge averages converge to their time-invariant conditional
expectation, by `cesaro_dense_temporal_edge_memLp_four` and
`ErgodicTheory.tendsto_cesaro_of_measurePreserving` (KE40). -/
theorem cesaro_temporal_edge_condExp_limit
    (ι : HermiteSobolev.Inclusion) (A : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι A) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) (lam : D) :
    letI : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    ∀ᵐ p ∂extendedProbability ν, Tendsto (fun n : ℕ =>
      (((n + 1 : ℕ) : ℝ)⁻¹ * ∑ j ∈ Finset.range (n + 1),
        extendedBusemann ((extendedTranslation R D 1 0)^[j] p) lam ((0, 0), (1, 0))))
      atTop (𝓝 ((extendedProbability ν)[(fun p => extendedBusemann p lam ((0, 0), (1, 0))) |
        MeasurableSpace.invariants (extendedTranslation R D 1 0)] p)) := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  obtain ⟨U, hreadout, hkernel, hU, S, hprob, hS, hweak⟩ := hconstructed
  let : IsProbabilityMeasure ν := hprob
  let : IsProbabilityMeasure (extendedProbability ν) :=
    ⟨(Measure.completion_apply ν Set.univ).trans measure_univ⟩
  -- Translation preserves the completed constructed law.
  have hT := extended_cesaro_limit_translation_measurePreserving ι A R P W hW hrecall
    Z hZ BM hBM D U hU hreadout hkernel ν S hS hweak 1 0
  -- The fourth moment gives integrability of the temporal edge.
  have hf := (cesaro_dense_temporal_edge_memLp_four ι P W hW Z hZ BM hBM D ν
    ⟨U, hreadout, hkernel, hU, S, hprob, hS, hweak⟩ lam).integrable (by norm_num)
  exact ErgodicTheory.tendsto_cesaro_of_measurePreserving _ _ hT _ hf

/-- Cocycle additivity telescopes the time-shift orbit in
`cesaro_temporal_edge_condExp_limit` to the temporal increment (KE40). -/
theorem cesaro_temporal_increment_condExp_limit
    (ι : HermiteSobolev.Inclusion) (A : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι A) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) (lam : D) :
    letI : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    ∀ᵐ p ∂extendedProbability ν, Tendsto (fun n : ℕ =>
      (((n + 1 : ℕ) : ℝ)⁻¹ * extendedBusemann p lam ((0, 0), (n + 1, 0))))
      atTop (𝓝 ((extendedProbability ν)[(fun p => extendedBusemann p lam ((0, 0), (1, 0))) |
        MeasurableSpace.invariants (extendedTranslation R D 1 0)] p)) := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  obtain ⟨U, hreadout, hkernel, hU, S, hprob, hS, hweak⟩ := hconstructed
  let : IsProbabilityMeasure ν := hprob
  -- The constructed law has a common completed cocycle event.
  have hc := cesaro_limit_cocycle_completed_ae ι P BM D U hreadout hkernel ν S hS hweak
  have ht := cesaro_temporal_edge_condExp_limit ι A R P W hW hrecall Z hZ BM hBM D ν
    ⟨U, hreadout, hkernel, hU, S, hprob, hS, hweak⟩ lam
  filter_upwards [hc, ht] with p hp ht
  -- Replace each orbit sum with its telescoped increment.
  have he : (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (n + 1), extendedBusemann ((extendedTranslation R D 1 0)^[j] p)
        lam ((0, 0), (1, 0)))) =
      (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹ * extendedBusemann p lam ((0, 0), (n + 1, 0)))) := by
    funext n
    rw [temporal_telescope R D p lam (hp lam).1 ((hp lam).2.1 (0, 0))]
    push_cast
    rfl
  rw [he] at ht
  exact ht

/-- The temporal conditional expectation has a measurable time-zero future-pair
version, by `cesaro_temporal_increment_condExp_limit` (KE40). -/
theorem cesaro_temporal_condExp_futurePair_version
    (ι : HermiteSobolev.Inclusion) (A : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι A) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) (lam : D) :
    letI : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    ∃ F : FutureGreenCocycle 0 → ℝ, Measurable F ∧
      (fun p => F (extendedFuturePair Z 0 lam p)) =ᵐ[extendedProbability ν]
        (extendedProbability ν)[(fun p => extendedBusemann p lam ((0, 0), (1, 0))) |
          MeasurableSpace.invariants (extendedTranslation R D 1 0)] := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  let f (n : ℕ) (q : FutureGreenCocycle 0) : ℝ :=
    (((n + 1 : ℕ) : ℝ)⁻¹ * q.2 ((⟨0, le_rfl⟩, 0), (⟨n + 1, by change (0 : ℝ) ≤ (n : ℝ) + 1; positivity⟩, 0)))
  have hf (n : ℕ) : Measurable (f n) :=
    measurable_const.mul ((ContinuousMap.measurable_eval _).comp measurable_snd)
  -- The pointwise limit selector is measurable on the future-pair target.
  refine ⟨fun q => limUnder atTop (fun n => f n q),
    (MeasureTheory.StronglyMeasurable.limUnder (fun n => (hf n).stronglyMeasurable)).measurable, ?_⟩
  -- The actual increment sequence converges to the original conditional expectation.
  filter_upwards [cesaro_temporal_increment_condExp_limit ι A R P W hW hrecall
    Z hZ BM hBM D ν hconstructed lam] with p hp
  have he : ∀ n, f n (extendedFuturePair Z 0 lam p) =
      (((n + 1 : ℕ) : ℝ)⁻¹ * extendedBusemann p lam ((0, 0), (n + 1, 0))) := by
    intro n
    rfl
  simp_rw [he]
  exact hp.limUnder_eq

/-- The same-time unit spatial increment is sublinear along positive integer
times, by `cesaro_dense_spatial_shape_ae` (KE39, lm:Bus54). -/
theorem cesaro_unit_spatial_increment_sublinear
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) (lam : D) :
    letI : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    ∀ᵐ p ∂extendedProbability ν, Tendsto (fun n : ℕ =>
      extendedBusemann p lam (((n + 1, 0)), ((n + 1, 1))) / (n + 1 : ℝ)) atTop (𝓝 0) := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  filter_upwards [cesaro_dense_spatial_shape_ae ι P W hW Z hZ BM hBM D ν hconstructed] with p hp
  -- The centered unit increment divided by time tends to zero.
  have hc : Tendsto (fun n : ℕ =>
      (extendedBusemann p lam (((n + 1, 0)), ((n + 1, 1))) - (lam : ℝ)) /
        (n + 1 : ℝ)) atTop (𝓝 0) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hp lam 1 ε hε
    refine ⟨N, fun n hn => ?_⟩
    let m : ℕ+ := ⟨n + 1, Nat.zero_lt_succ n⟩
    have hm : N ≤ (m : ℕ) := by dsimp [m]; omega
    have ht : |(((n + 1 : ℕ) : ℤ) : ℝ)| ≤ 1 * (m : ℝ) := by
      simp [m, abs_of_nonneg (show (0 : ℝ) ≤ n + 1 by positivity)]
    have hx : |(1 : ℝ)| ≤ 1 * (m : ℝ) := by dsimp [m]; simp
    have hb := hN m hm ((n + 1 : ℕ) : ℤ) ht 1 hx
    have hd : (0 : ℝ) < n + 1 := by positivity
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hd, div_lt_iff₀ hd]
    simpa [m] using hb
  -- The deterministic slope divided by time also tends to zero.
  have hd : Tendsto (fun n : ℕ => (lam : ℝ) / (n + 1 : ℝ)) atTop (𝓝 0) := by
    convert
      (tendsto_const_div_atTop_nhds_zero_nat (lam : ℝ)).comp (tendsto_add_atTop_nat 1) using 1; simp [Function.comp_def]
  have hsum := hc.add hd
  convert hsum using 1
  · funext n
    ring
  · simp

/-- The temporal increments at spatial positions zero and one have vanishing
normalized difference, by `cesaro_unit_spatial_increment_sublinear` and
`cesaro_limit_cocycle_completed_ae` (KE40). -/
theorem cesaro_temporal_unit_shift_difference
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) (lam : D) :
    letI : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    ∀ᵐ p ∂extendedProbability ν, Tendsto (fun n : ℕ =>
      (extendedBusemann p lam ((0, 1), (n + 1, 1)) -
        extendedBusemann p lam ((0, 0), (n + 1, 0))) / (n + 1 : ℝ)) atTop (𝓝 0) := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  obtain ⟨U, hr, hk, hU, S, hprob, hS, hw⟩ := hconstructed
  let : IsProbabilityMeasure ν := hprob
  have hc := cesaro_limit_cocycle_completed_ae ι P BM D U hr hk ν S hS hw
  have hs := cesaro_unit_spatial_increment_sublinear ι P W hW Z hZ BM hBM D ν
    ⟨U, hr, hk, hU, S, hprob, hS, hw⟩ lam
  filter_upwards [hc, hs] with p hp hs
  -- The fixed initial spatial increment vanishes after division by time.
  have hfixed : Tendsto (fun n : ℕ => extendedBusemann p lam ((0, 0), (0, 1)) /
      (n + 1 : ℝ)) atTop (𝓝 0) := by
    convert (tendsto_const_div_atTop_nhds_zero_nat
      (extendedBusemann p lam ((0, 0), (0, 1)))).comp (tendsto_add_atTop_nat 1) using 1
    simp [Function.comp_def]
  have hlim := hs.sub hfixed
  -- The cocycle relates the two temporal edges to the terminal and initial increments.
  have he (n : ℕ) :
      extendedBusemann p lam ((0, 1), (n + 1, 1)) -
        extendedBusemann p lam ((0, 0), (n + 1, 0)) =
      extendedBusemann p lam ((n + 1, 0), (n + 1, 1)) -
        extendedBusemann p lam ((0, 0), (0, 1)) := by
    have h₁ := (hp lam).1 (0, 0) (0, 1) (n + 1, 1)
    have h₂ := (hp lam).1 (0, 0) (n + 1, 0) (n + 1, 1)
    linarith
  convert hlim using 1
  · funext n
    rw [he, sub_div]
  · simp

/-- The temporal invariant conditional expectation is almost surely unchanged
by the unit spatial translation, by `cesaro_temporal_unit_shift_difference`
and `cesaro_temporal_increment_condExp_limit` (KE40). -/
theorem cesaro_temporal_condExp_spatial_invariant
    (ι : HermiteSobolev.Inclusion) (A : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι A) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) (lam : D) :
    letI : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    (extendedProbability ν)[(fun p => extendedBusemann p lam ((0, 0), (1, 0))) |
      MeasurableSpace.invariants (extendedTranslation R D 1 0)] =ᵐ[extendedProbability ν]
      (fun p => (extendedProbability ν)[(fun p => extendedBusemann p lam ((0, 0), (1, 0))) |
        MeasurableSpace.invariants (extendedTranslation R D 1 0)] (extendedTranslation R D 0 1 p)) := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  obtain ⟨U, hr, hk, hU, S, hprob, hS, hw⟩ := hconstructed
  let : IsProbabilityMeasure ν := hprob
  -- The spatial translation preserves the actual completed law.
  have hsp := extended_cesaro_limit_translation_measurePreserving ι A R P W hW hrecall
    Z hZ BM hBM D U hU hr hk ν S hS hw 0 1
  have ht := cesaro_temporal_increment_condExp_limit ι A R P W hW hrecall Z hZ BM hBM D ν
    ⟨U, hr, hk, hU, S, hprob, hS, hw⟩ lam
  have hd := cesaro_temporal_unit_shift_difference ι P W hW Z hZ BM hBM D ν
    ⟨U, hr, hk, hU, S, hprob, hS, hw⟩ lam
  filter_upwards [ht, hsp.quasiMeasurePreserving.ae ht, hd] with p hp hshift hdiff
  -- The shifted limit differs from the original by a vanishing sequence.
  have hcompare := hp.add hdiff
  have hseq : (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹ *
      extendedBusemann (extendedTranslation R D 0 1 p) lam ((0, 0), (n + 1, 0)))) =
      (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹ * extendedBusemann p lam ((0, 0), (n + 1, 0))) +
        (extendedBusemann p lam ((0, 1), (n + 1, 1)) -
          extendedBusemann p lam ((0, 0), (n + 1, 0))) / (n + 1 : ℝ)) := by
    funext n
    simp only [extendedBusemann, extendedTranslation, ContinuousMap.coe_mk, zero_add, add_zero]
    push_cast
    ring
  rw [hseq] at hshift
  have heq := tendsto_nhds_unique hcompare hshift
  simpa only [add_zero] using heq

/-- The dense constancy step for `a_mu`: the time-generator invariant conditional
expectation of the unit temporal edge equals its mean, using
`cesaro_limit_map_futurePair` and `terminal_start_futurePair_unit_shift_ergodic`. -/
theorem cesaro_temporal_drift_constant
    (ι : HermiteSobolev.Inclusion) (A : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι A) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) (lam : D) :
    letI : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    Integrable (fun p => extendedBusemann p lam ((0, 0), (1, 0))) (extendedProbability ν) ∧
      (extendedProbability ν)[(fun p => extendedBusemann p lam ((0, 0), (1, 0))) |
        MeasurableSpace.invariants (extendedTranslation R D 1 0)] =ᵐ[extendedProbability ν]
        (fun _ => ∫ p, extendedBusemann p lam ((0, 0), (1, 0)) ∂extendedProbability ν) := by
  obtain ⟨U, hr, hk, hU, S, hprob, hS, hw⟩ := hconstructed
  let : IsProbabilityMeasure ν := hprob
  let Q := extendedFuturePair Z 0 lam
  let μ := ν.map Q
  -- Identify the pair law with the terminal-start law and transfer unit-shift ergodicity.
  have hlaw := cesaro_limit_map_futurePair ι P W hW Z hZ BM hBM D 0 U hU
    (hr 0) (hk 0) ν S hS (hw 0) lam
  have herg : Ergodic (futurePairSpatialTranslation 0 1) μ := by
    change Ergodic _ (ν.map (extendedFuturePair Z 0 lam))
    rw [hlaw]
    exact terminal_start_futurePair_unit_shift_ergodic ι A R P W hW hrecall Z hZ BM hBM
      lam 0 (U (0, lam)) (hU 0 lam)
  have hg : Measurable (fun ω => brownianFutureGreen (Z ω) 0) :=
    (measurable_futureGreen_noiseSigma P.1 W Z hZ 0).mono
      (GreensCDRP.noiseSigma_le P.1 W hW.1 _ _ _) le_rfl
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
  have hQ : Measurable Q :=
    (hg.comp measurable_fst).prodMk (((measurable_pi_apply lam).comp measurable_snd).comp
      (continuous_extendedFutureRestriction D 0).measurable)
  have hmap := map_completion_of_aemeasurable ν hQ.aemeasurable
  have hbase := cesaro_limit_completed_base ι P BM D 0 U (hr 0) (hk 0) ν S hS (hw 0)
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  let : IsProbabilityMeasure (extendedProbability ν) :=
    ⟨(Measure.completion_apply ν Set.univ).trans measure_univ⟩
  have hQμ : Measure.map Q (extendedProbability ν) = μ := hmap
  have hQc : AEMeasurable Q (extendedProbability ν) :=
    (hQ.mono (fun _ hs => hs.nullMeasurableSet) le_rfl).aemeasurable
  let θ := extendedTranslation R D 0 1
  let τ := futurePairSpatialTranslation 0 1
  have hθ := extended_cesaro_limit_translation_measurePreserving ι A R P W hW hrecall
    Z hZ BM hBM D U hU hr hk ν S hS hw 0 1
  -- Lift the Green covariance through the base marginal; the cocycle shifts pointwise.
  have hgreen := stationary_spatial_shift_green_ae ι A R P W hW hrecall Z hZ 1
  have hcov : (fun p => Q (θ p)) =ᵐ[extendedProbability ν] (fun p => τ (Q p)) := by
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    filter_upwards [hbase.quasiMeasurePreserving.ae (show ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∀ (s y t x : ℝ) (h : s < t),
        GreensCDRP.greenFunction (Z (HermiteSobolev.dualSymmetry R (.shift 0 1) ω))
          1 s y t x h = GreensCDRP.greenFunction (Z ω) 1 s (y + 1) t (x + 1) h from hgreen)]
      with p hp
    apply Prod.ext
    · ext q
      exact hp q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2 q.1.2
    · ext q
      simp only [Q, θ, τ, extendedFuturePair, extendedFutureRestriction, extendedTranslation,
        futurePairSpatialTranslation, ContinuousMap.coe_mk, zero_add, add_comm (1 : ℝ)]
  obtain ⟨F, hF, hver⟩ := cesaro_temporal_condExp_futurePair_version ι A R P W hW hrecall
    Z hZ BM hBM D ν ⟨U, hr, hk, hU, S, hprob, hS, hw⟩ lam
  have hinv := cesaro_temporal_condExp_spatial_invariant ι A R P W hW hrecall
    Z hZ BM hBM D ν ⟨U, hr, hk, hU, S, hprob, hS, hw⟩ lam
  -- Push invariance of the version through the completed future-pair readout.
  have hFshift : F =ᵐ[μ] F ∘ τ := by
    rw [← hQμ]
    apply (ae_map_iff hQc (measurableSet_eq_fun hF (hF.comp herg.toMeasurePreserving.measurable))).mpr
    filter_upwards [hver, hθ.quasiMeasurePreserving.ae hver, hinv, hcov] with p hp hs hi hc
    exact hp.trans (hi.trans (hs.symm.trans (congrArg F hc)))
  obtain ⟨c, hc⟩ := herg.ae_eq_const_of_ae_eq_comp₀ hF.nullMeasurable hFshift.symm
  have hFc : (fun p => F (Q p)) =ᵐ[extendedProbability ν] fun _ => c := by
    have hcMap : ∀ᵐ q ∂Measure.map Q (extendedProbability ν), F q = c := by
      rwa [hQμ]
    exact ae_of_ae_map hQc hcMap
  have hconst := hver.symm.trans hFc
  -- The fourth moment gives integrability, and integration identifies the constant.
  let f (p : ExtendedSpace HermiteSobolev.HDual D) := extendedBusemann p lam ((0, 0), (1, 0))
  let m := MeasurableSpace.invariants (extendedTranslation R D 1 0)
  have hf : Integrable f (extendedProbability ν) :=
    (cesaro_dense_temporal_edge_memLp_four ι P W hW Z hZ BM hBM D ν
      ⟨U, hr, hk, hU, S, hprob, hS, hw⟩ lam).integrable (by norm_num)
  refine ⟨hf, ?_⟩
  have hmean : (∫ p, f p ∂extendedProbability ν) = c := calc
    _ = ∫ p, ((extendedProbability ν)[f | m]) p ∂extendedProbability ν :=
      (integral_condExp (@MeasurableSpace.invariants_le _ (extendedSigma ν)
        (extendedTranslation R D 1 0))).symm
    _ = ∫ _ : ExtendedSpace HermiteSobolev.HDual D, c ∂extendedProbability ν :=
      integral_congr_ae hconst
    _ = c := by simp
  exact hmean.symm ▸ hconst

/-- Normalized temporal increments converge almost surely to the mean of the
unit temporal edge, by `cesaro_temporal_increment_condExp_limit` and
`cesaro_temporal_drift_constant` (KE40). -/
theorem cesaro_temporal_increment_mean_limit
    (ι : HermiteSobolev.Inclusion) (A : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι A) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) (lam : D) :
    letI : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    Integrable (fun p => extendedBusemann p lam ((0, 0), (1, 0))) (extendedProbability ν) ∧
      ∀ᵐ p ∂extendedProbability ν, Tendsto (fun n : ℕ =>
        (((n + 1 : ℕ) : ℝ)⁻¹ * extendedBusemann p lam ((0, 0), (n + 1, 0))))
        atTop (𝓝 (∫ q, extendedBusemann q lam ((0, 0), (1, 0)) ∂extendedProbability ν)) := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  obtain ⟨hf, hc⟩ := cesaro_temporal_drift_constant ι A R P W hW hrecall Z hZ BM hBM D ν
    hconstructed lam
  refine ⟨hf, ?_⟩
  -- Replace the Birkhoff limit by the mean on the common almost-sure event.
  filter_upwards [cesaro_temporal_increment_condExp_limit ι A R P W hW hrecall Z hZ BM hBM
    D ν hconstructed lam, hc] with p hp he
  exact he ▸ hp

end KPZErgodicity

end
