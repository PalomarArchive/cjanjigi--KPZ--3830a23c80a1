module

public import KPZErgodicity.Main.Shape.CesaroTemporalDriftConstant
public import KPZErgodicity.Main.Shape.CesaroTemporalDriftShear
public import KPZErgodicity.Main.Shape.CesaroTemporalEdgeMean

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace KPZErgodicity

/-- The normalized positive temporal increments have the calibrated slope,
by `cesaro_temporal_increment_condExp_limit` and
`cesaro_temporal_increment_condExp_eq_drift` (KE40). -/
theorem cesaro_positive_temporal_slope_ae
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
    (hconstructed : is_cesaro_limit_law P BM D Z ν) :
    letI : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    ∀ᵐ p ∂extendedProbability ν, ∀ lam : D, Tendsto (fun n : ℕ =>
      (((n + 1 : ℕ) : ℝ)⁻¹ * extendedBusemann p lam ((0, 0), (n + 1, 0))))
      atTop (𝓝 (-1 / 24 + (lam : ℝ) ^ 2 / 2)) := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  -- Intersect the calibrated one-slope limits over the countable slope set.
  apply ae_all_iff.mpr
  intro lam
  have ht := cesaro_temporal_increment_condExp_limit ι A R P W hW hrecall Z hZ BM hBM
    D ν hconstructed lam
  have heq := cesaro_temporal_increment_condExp_eq_drift ι A R P W hW hrecall Z hZ BM hBM
    D ν hconstructed lam
  -- On the shared event, substitute the calibrated value for the conditional expectation.
  filter_upwards [ht, heq] with p hp he
  rw [he] at hp
  have hconst : (lam : ℝ) ^ 2 / 2 - 1 / 24 = -1 / 24 + (lam : ℝ) ^ 2 / 2 := by ring
  rw [hconst] at hp
  exact hp


private theorem backward_iterate_edge
    {ι : HermiteSobolev.Inclusion} {A : HermiteSobolev.L2Actions}
    (R : HermiteSobolev.TestActions ι A) (D : Set ℝ)
    (p : ExtendedSpace HermiteSobolev.HDual D) (lam : D) (n : ℕ)
    (a b : ℝ × ℝ) :
    extendedBusemann ((extendedTranslation R D (-1) 0)^[n] p) lam (a, b) =
      extendedBusemann p lam ((-(n : ℝ) + a.1, a.2), (-(n : ℝ) + b.1, b.2)) := by
  -- Each iteration shifts both temporal coordinates by minus one.
  induction n generalizing a b with
  | zero => simp [extendedBusemann]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    simp only [extendedBusemann, extendedTranslation, ContinuousMap.coe_mk] at *
    rw [ih]
    push_cast
    congr 2 <;> ring_nf

private theorem backward_telescope
    {ι : HermiteSobolev.Inclusion} {A : HermiteSobolev.L2Actions}
    (R : HermiteSobolev.TestActions ι A) (D : Set ℝ)
    (p : ExtendedSpace HermiteSobolev.HDual D) (lam : D)
    (hc : ∀ a b c : ℝ × ℝ, extendedBusemann p lam (a, b) +
      extendedBusemann p lam (b, c) = extendedBusemann p lam (a, c))
    (hz : extendedBusemann p lam ((0, 0), (0, 0)) = 0) (n : ℕ) :
    (∑ j ∈ Finset.range n, extendedBusemann ((extendedTranslation R D (-1) 0)^[j] p)
      lam ((-1, 0), (0, 0))) = extendedBusemann p lam ((-(n : ℝ), 0), (0, 0)) := by
  -- Add each new edge at the left end of the preceding path.
  induction n with
  | zero => simpa using hz.symm
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, backward_iterate_edge]
    have he := hc (-(n : ℝ) - 1, 0) (-(n : ℝ), 0) (0, 0)
    push_cast
    simp only [add_zero, neg_add, sub_eq_add_neg] at *
    linarith only [he]


private theorem tendstoInMeasure_comp_measurePreserving
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℕ → Ω → ℝ) (T : ℕ → Ω → Ω) (c : ℝ)
    (hf : ∀ n, Measurable (f n)) (hT : ∀ n, MeasurePreserving (T n) μ μ)
    (hlim : TendstoInMeasure μ f atTop (fun _ => c)) :
    TendstoInMeasure μ (fun n p => f n (T n p)) atTop (fun _ => c) := by
  -- The deviation event is the preimage of the forward event at each index.
  rw [tendstoInMeasure_iff_dist] at hlim ⊢
  intro ε hε
  convert hlim ε hε using 1
  funext n
  exact (hT n).measure_preimage
    ((measurableSet_le measurable_const ((hf n).dist measurable_const)).nullMeasurableSet)


private theorem measurable_extended_edge {D : Set ℝ} (lam : D)
    (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    Measurable (fun p : ExtendedSpace HermiteSobolev.HDual D => extendedBusemann p lam q) := by
  exact (ContinuousMap.measurable_eval q).comp ((measurable_pi_apply lam).comp measurable_snd)

/-- Backward CDRP temporal increments have the same calibrated limit as the
forward increments, by `cesaro_positive_temporal_slope_ae` and
`ErgodicTheory.tendsto_cesaro_of_measurePreserving` (KE40). -/
theorem cesaro_backward_temporal_slope_ae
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
    (hconstructed : is_cesaro_limit_law P BM D Z ν) :
    letI : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    ∀ᵐ p ∂extendedProbability ν, ∀ lam : D, Tendsto (fun n : ℕ =>
      (((n + 1 : ℕ) : ℝ)⁻¹ * extendedBusemann p lam ((-((n + 1 : ℕ) : ℝ), 0), (0, 0))))
      atTop (𝓝 (-1 / 24 + (lam : ℝ) ^ 2 / 2)) := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  obtain ⟨U, hr, hk, hU, S, hprob, hS, hw⟩ := hconstructed
  let : IsProbabilityMeasure ν := hprob
  let : IsProbabilityMeasure (extendedProbability ν) :=
    ⟨(Measure.completion_apply ν Set.univ).trans measure_univ⟩
  have hT (r : ℝ) := extended_cesaro_limit_translation_measurePreserving ι A R P W hW hrecall
    Z hZ BM hBM D U hU hr hk ν S hS hw r 0
  have hc := cesaro_limit_cocycle_completed_ae ι P BM D U hr hk ν S hS hw
  apply ae_all_iff.mpr
  intro lam
  let f (n : ℕ) (p : ExtendedSpace HermiteSobolev.HDual D) : ℝ :=
    (((n + 1 : ℕ) : ℝ)⁻¹ * extendedBusemann p lam ((0, 0), (n + 1, 0)))
  let b (n : ℕ) (p : ExtendedSpace HermiteSobolev.HDual D) : ℝ :=
    (((n + 1 : ℕ) : ℝ)⁻¹ * extendedBusemann p lam ((-((n + 1 : ℕ) : ℝ), 0), (0, 0)))
  let edge (p : ExtendedSpace HermiteSobolev.HDual D) : ℝ :=
    extendedBusemann p lam ((-1, 0), (0, 0))
  -- Evaluation is measurable before completion and remains so after completion.
  have heval (q : (ℝ × ℝ) × (ℝ × ℝ)) :
      Measurable (fun p : ExtendedSpace HermiteSobolev.HDual D => extendedBusemann p lam q) := by
    exact fun s hs => ((measurable_extended_edge lam q) hs).nullMeasurableSet
  have hf (n : ℕ) : Measurable (f n) := measurable_const.mul (heval _)
  have hb (n : ℕ) : Measurable (b n) := measurable_const.mul (heval _)
  -- The backward edge is the forward edge evaluated after the minus-one shift.
  have hedge : edge = (fun p => extendedBusemann p lam ((0, 0), (1, 0))) ∘
      extendedTranslation R D (-1) 0 := by
    funext p
    simp [edge, extendedBusemann, extendedTranslation]
  -- The forward unit edge is integrable by its calibrated mean statement.
  have hi := (cesaro_temporal_unit_edge_mean ι A R P W hW hrecall Z hZ BM hBM D ν
    ⟨U, hr, hk, hU, S, hprob, hS, hw⟩ lam).1
  have hie : Integrable edge (extendedProbability ν) := by
    rw [hedge]
    exact (hT (-1)).integrable_comp_of_integrable hi
  -- Birkhoff supplies the backward almost-sure limit.
  have hbir := ErgodicTheory.tendsto_cesaro_of_measurePreserving (extendedProbability ν)
    (extendedTranslation R D (-1) 0) (hT (-1)) edge hie
  have hback : ∀ᵐ p ∂extendedProbability ν, Tendsto (fun n => b n p) atTop
      (𝓝 ((extendedProbability ν)[edge | MeasurableSpace.invariants
        (extendedTranslation R D (-1) 0)] p)) := by
    filter_upwards [hc, hbir] with p hp ht
    have he : (fun n : ℕ => (((n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (n + 1), edge ((extendedTranslation R D (-1) 0)^[j] p))) =
        (fun n => b n p) := by
      funext n
      dsimp [edge, b]
      rw [backward_telescope R D p lam (hp lam).1 ((hp lam).2.1 (0, 0))]
    rw [he] at ht
    exact ht
  -- Translate each forward increment by the negative of its own length.
  have hforward : ∀ᵐ p ∂extendedProbability ν, Tendsto (fun n => f n p) atTop
      (𝓝 (-1 / 24 + (lam : ℝ) ^ 2 / 2)) := by
    filter_upwards [cesaro_positive_temporal_slope_ae ι A R P W hW hrecall Z hZ BM hBM D ν
      ⟨U, hr, hk, hU, S, hprob, hS, hw⟩] with p hp
    exact hp lam
  have hfm := tendstoInMeasure_of_tendsto_ae (fun n => (hf n).aestronglyMeasurable) hforward
  have hbm : TendstoInMeasure (extendedProbability ν) b atTop
      (fun _ => -1 / 24 + (lam : ℝ) ^ 2 / 2) := by
    have hm := tendstoInMeasure_comp_measurePreserving (extendedProbability ν) f
      (fun n => extendedTranslation R D (-((n + 1 : ℕ) : ℝ)) 0) _ hf
      (fun n => hT _) hfm
    convert hm using 1
    funext n p
    simp [f, b, extendedBusemann, extendedTranslation]
  -- Uniqueness in measure identifies the Birkhoff limit with the constant.
  have hbm' := tendstoInMeasure_of_tendsto_ae (fun n => (hb n).aestronglyMeasurable) hback
  have heq := tendstoInMeasure_ae_unique hbm' hbm
  filter_upwards [hback, heq] with p hp he
  rw [← he]
  exact hp


private theorem uniform_sublinear_nat (f : ℕ → ℝ)
    (hf : Tendsto (fun k => f k / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0))
    (C ε : ℝ) (hC : 0 < C) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ k : ℕ,
      ((k + 1 : ℕ) : ℝ) ≤ C * (n : ℝ) → |f k| < ε * (n : ℝ) := by
  -- The normalized error is small beyond a fixed index.
  let δ := ε / (2 * (C + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hf) δ hδ
  let K : ℝ := ∑ k ∈ Finset.range M, |f k|
  obtain ⟨N, hN⟩ := exists_nat_gt (K / ε)
  refine ⟨N, ?_⟩
  intro n hn k hk
  have hnpos : (0 : ℝ) < n := by exact_mod_cast n.pos
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hkm : k < M
  · -- The finitely many initial errors fit inside a fixed bound.
    have hbound : |f k| ≤ K := by
      dsimp [K]
      exact Finset.single_le_sum (fun j _ => abs_nonneg (f j)) (Finset.mem_range.mpr hkm)
    have hlarge : K < ε * (n : ℝ) := by
      have := (div_lt_iff₀ hε).mp hN
      nlinarith only [this, hnN, hε]
    exact hbound.trans_lt hlarge
  · -- Beyond the cutoff, the interval radius controls the normalized error.
    have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hsmall := hM k (Nat.le_of_not_gt hkm)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hkpos] at hsmall
    have hsmall' : |f k| < δ * ((k + 1 : ℕ) : ℝ) := (div_lt_iff₀ hkpos).mp hsmall
    have hδC : δ * C < ε := by
      dsimp [δ]
      have hden : 0 < 2 * (C + 1) := by positivity
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden]
      nlinarith only [hC, hε]
    calc
      |f k| < δ * ((k + 1 : ℕ) : ℝ) := hsmall'
      _ ≤ δ * (C * (n : ℝ)) := mul_le_mul_of_nonneg_left hk (le_of_lt hδ)
      _ = (δ * C) * (n : ℝ) := by ring
      _ < ε * (n : ℝ) := mul_lt_mul_of_pos_right hδC hnpos


/-- The CDRP temporal increments have uniform two-sided integer-time drift on
expanding intervals, by `cesaro_positive_temporal_slope_ae` and
`cesaro_backward_temporal_slope_ae` (KE40). -/
theorem cesaro_two_sided_temporal_shape_ae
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
    (hconstructed : is_cesaro_limit_law P BM D Z ν) :
    letI : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    ∀ᵐ p ∂extendedProbability ν, ∀ (lam : D) (C ε : ℝ), 0 < C → 0 < ε →
      ∃ N : ℕ, ∀ n : ℕ+, N ≤ (n : ℕ) → ∀ t : ℤ,
        |(t : ℝ)| ≤ C * (n : ℝ) →
        |extendedBusemann p lam ((0, 0), ((t : ℝ), 0)) -
          (-1 / 24 + (lam : ℝ) ^ 2 / 2) * (t : ℝ)| < ε * (n : ℝ) := by
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  obtain ⟨U, hr, hk, hU, S, hprob, hS, hw⟩ := hconstructed
  let : IsProbabilityMeasure ν := hprob
  have hc := cesaro_limit_cocycle_completed_ae ι P BM D U hr hk ν S hS hw
  have hp := cesaro_positive_temporal_slope_ae ι A R P W hW hrecall Z hZ BM hBM D ν
    ⟨U, hr, hk, hU, S, hprob, hS, hw⟩
  have hm := cesaro_backward_temporal_slope_ae ι A R P W hW hrecall Z hZ BM hBM D ν
    ⟨U, hr, hk, hU, S, hprob, hS, hw⟩
  filter_upwards [hc, hp, hm] with p hc hp hm
  intro lam C ε hC hε
  let d : ℝ := -1 / 24 + (lam : ℝ) ^ 2 / 2
  let fp (k : ℕ) : ℝ := extendedBusemann p lam ((0, 0), (k + 1, 0)) - d * (k + 1)
  let fm (k : ℕ) : ℝ := extendedBusemann p lam ((-((k + 1 : ℕ) : ℝ), 0), (0, 0)) -
    d * ((k + 1 : ℕ) : ℝ)
  -- Center both normalized limits at zero.
  have hfp : Tendsto (fun k => fp k / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h := (hp lam).sub (tendsto_const_nhds (x := d))
    dsimp [d] at h
    simp only [sub_self] at h
    convert h using 1
    funext k
    dsimp [fp, d]
    have hk : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    push_cast
    field_simp
  have hfm : Tendsto (fun k => fm k / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h := (hm lam).sub (tendsto_const_nhds (x := d))
    dsimp [d] at h
    simp only [sub_self] at h
    convert h using 1
    funext k
    dsimp [fm, d]
    have hk : (((k + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp
  -- Absorb each finite initial segment and take the larger cutoff.
  obtain ⟨Np, hNp⟩ := uniform_sublinear_nat fp hfp C ε hC hε
  obtain ⟨Nm, hNm⟩ := uniform_sublinear_nat fm hfm C ε hC hε
  refine ⟨max Np Nm, ?_⟩
  intro n hn t ht
  have hnp : Np ≤ (n : ℕ) := (le_max_left _ _).trans hn
  have hnm : Nm ≤ (n : ℕ) := (le_max_right _ _).trans hn
  cases t with
  | ofNat k =>
    cases k with
    | zero =>
      simp only [Int.ofNat_eq_natCast, Nat.cast_zero, Int.cast_zero]
      change |extendedBusemann p lam ((0, 0), (0, 0)) - d * 0| < ε * (n : ℝ)
      rw [(hc lam).2.1]
      simp only [mul_zero, sub_zero, abs_zero]
      positivity
    | succ k =>
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast] at ht ⊢
      have ht' : ((k + 1 : ℕ) : ℝ) ≤ C * (n : ℝ) := by
        have hh := abs_le.mp ht
        push_cast at hh ⊢
        linarith
      simpa [fp, d] using hNp n hnp k ht'
  | negSucc k =>
    simp only [Int.cast_negSucc] at ht ⊢
    have ht' : ((k + 1 : ℕ) : ℝ) ≤ C * (n : ℝ) := by
        have hh := abs_le.mp ht
        push_cast at hh ⊢
        linarith
    have hbound := hNm n hnm k ht'
    have hasym := (hc lam).2.2 (0, 0) (-((k + 1 : ℕ) : ℝ), 0)
    change |extendedBusemann p lam ((0, 0), (-((k + 1 : ℕ) : ℝ), 0)) -
      d * (-((k + 1 : ℕ) : ℝ))| < ε * (n : ℝ)
    rw [hasym]
    convert hbound using 1
    dsimp [fm]
    rw [← abs_neg]
    congr 1
    ring

end KPZErgodicity

end
