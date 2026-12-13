module

public import KPZErgodicity.AppendixC.ExtensionMarkovSemigroup
public import KPZErgodicity.AppendixC.WindowApproximation
public import KPZErgodicity.AppendixC.SeparatedWindowCorrelations
public import ErgodicTheory.TimeMeans
public import KPZErgodicity.AppendixC.Provider.Extension.DaPratoZabczykErgodicityCriterion
public import KPZErgodicity.Frozen.AppendixC.Extension.IsShiftErgodic

/-! Separated-window time averages and ergodicity of the extension in `pr:bfP3(b)`. -/

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory ProbabilityTheory Filter ErgodicTheory
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `pr:bfP3(b)`, `aux68` and `aux78`: bounded separated-window tests have
Cesàro-factorizing correlations under an ergodic initial law. -/
theorem separated_window_time_mean (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (hP : is_ergodic_initial M P)
    (Q : Measure Gamma) (hQ : IsExtension M P Q)
    (S T : ℝ) (hST : S ≤ T) (a b : GammaS S → ℝ)
    (ha : Measurable a) (hb : Measurable b)
    (haB : ∀ p, |a p| ≤ 1) (hbB : ∀ p, |b p| ≤ 1)
    (haHist : Measurable[history M S T] (fun z => a (jointS M S z))) :
    Integrable (fun p => a (restrictS S p)) Q ∧
    Integrable (fun p => b (restrictS S p)) Q ∧
    (∀ t, Integrable (fun p => a (restrictS S p) * b (restrictS S (theta t p))) Q) ∧
    (∀ R : ℝ, 0 < R → IntegrableOn
      (fun t => ∫ p, a (restrictS S p) * b (restrictS S (theta t p)) ∂Q)
      (Set.Icc 0 R)) ∧
    Tendsto (fun R : ℝ => R⁻¹ * ∫ t in Set.Icc 0 R,
      ∫ p, a (restrictS S p) * b (restrictS S (theta t p)) ∂Q) atTop
      (𝓝 ((∫ p, a (restrictS S p) ∂Q) * ∫ p, b (restrictS S p) ∂Q)) := by
  let : PolishSpace State := normalized_profile_polish.1
  let : MetricSpace State := TopologicalSpace.metrizableSpaceMetric State
  let := hQ.1
  let := (sample_probability_provider M).2.1
  let μ := (sampleProbability M).prod P
  let x := fun z : Sample M × State => sols M S ⟨T, hST⟩ z.1 z.2
  let Y := fun z : Sample M × State => a (jointS M S z)
  have hbb : IsBoundedBorelTest b := ⟨hb, 1, hbB⟩
  have hab : IsBoundedBorelTest a := ⟨ha, 1, haB⟩
  let ψ := fun g : State => (windowMean M S b hbb g).1
  obtain ⟨K, hread, hK⟩ := extension_markov_semigroup M P hP.1
  obtain ⟨Rpath, hRpath⟩ := extension_ergodic_state_path M P hP K hread
  have hmB := (window_average_bounded M S b hbb).2.1
  have hbB' (g : State) : |ψ g| ≤ 1 := by
    change |∫ ω, b (jointS M S (ω, g)) ∂sampleProbability M| ≤ 1
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := sampleProbability M)
        (f := fun ω => b (jointS M S (ω, g))) (C := 1)
        (ae_of_all _ fun ω => hbB (jointS M S (ω, g)))
  let J : Kernel (ℝ × State) State :=
    ⟨fun q => K (Real.toNNReal q.1) q.2,
      hK.2.1.comp (measurable_fst.real_toNNReal.prodMk measurable_snd)⟩
  have hJF : Measurable (fun q : ℝ × State => ∫ g, ψ g ∂J q) :=
    hmB.stronglyMeasurable.integral_kernel.measurable
  have hbound (t : ℝ) (g : State) : |∫ y, ψ y ∂K (Real.toNNReal t) g| ≤ 1 := by
    let := hK.1 (Real.toNNReal t)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := K (Real.toNNReal t) g)
        (f := ψ) (C := 1) (ae_of_all _ hbB')
  let f := fun t : ℝ => ∫ p, a (restrictS S p) * b (restrictS S (theta t p)) ∂Q
  have hr := (continuous_restrictS S).measurable
  have hθ := continuous_theta.measurable
  have hf : Measurable f :=
    (((ha.comp hr).comp measurable_snd).mul
      ((hb.comp hr).comp hθ)).stronglyMeasurable.integral_prod_right.measurable
  have hfB (t : ℝ) : |f t| ≤ 1 := by
    change ‖∫ p, a (restrictS S p) * b (restrictS S (theta t p)) ∂Q‖ ≤ 1
    apply (norm_integral_le_of_norm_le_const (C := 1) (ae_of_all _ fun p => ?_)).trans_eq
      (by simp only [probReal_univ, mul_one])
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (haB _) (hbB _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  -- aux68: the separated correlation uses elapsed time shifted by T − S.
  have hid (t : ℝ) (ht : 0 ≤ t) : f (t + (T - S)) =
      ∫ z, Y z * (∫ y, ψ y ∂K (Real.toNNReal t) (x z)) ∂μ := by
    have hsep : T ≤ S + (t + (T - S)) := by linarith
    have he := (separated_window_identity M P Q hQ S T (t + (T - S)) hST hsep
      a b hab hbb haHist).2.2.2.2
    change f (t + (T - S)) = _ at he
    rw [he]
    apply integral_congr_ae
    filter_upwards [] with z
    congr 2
    have htime : (⟨S + (t + (T - S)), hsep⟩ : Set.Ici T) =
        ⟨T + ((Real.toNNReal t : ℝ≥0) : ℝ),
          le_add_of_nonneg_right (Real.toNNReal t).2⟩ := by
      apply Subtype.ext
      change S + (t + (T - S)) = T + (Real.toNNReal t : ℝ)
      rw [Real.coe_toNNReal t ht]
      ring
    rw [htime, sheKernel_time_homogeneous, ← hread]
  -- b560: apply the cited L² mean theorem to the bounded fresh-noise mean.
  have hmean := KPZErgodicity.General.Ergodic.kernel_mean_L2
    ⟨P, inferInstance⟩ K hK Rpath hRpath ψ (fresh_window_memLp M P S b hbb).2
  -- aux78: the restart marginal and weighted L² error transfer the limit.
  have hx := extension_restart_preserving M P hP.1 S T hST
  have hY : Measurable Y := ha.comp (measurable_jointS M S)
  obtain ⟨_, _, _, _, _, hweighted⟩ := ErgodicTheory.weighted_time_mean μ P x hx Y hY (fun z => haB _)
    (fun t g => ∫ y, ψ y ∂K (Real.toNNReal t) g) hJF hbound
    (∫ g, ψ g ∂P) hmean.2.2
  have hshift : Tendsto (fun R : PositiveRadius => (R : ℝ)⁻¹ *
      ∫ t in Set.Icc 0 (R : ℝ), f (t + (T - S))) radiusAtTop
      (𝓝 ((∫ g, ψ g ∂P) * ∫ z, Y z ∂μ)) := by
    apply hweighted.congr
    intro R
    congr 1
    exact setIntegral_congr_fun measurableSet_Icc (fun t ht => (hid t ht.1).symm)
  -- aux68: remove the fixed overlap, retaining the corrected radius R − (T − S).
  obtain ⟨_, hi, hlim⟩ := ErgodicTheory.time_mean_of_shift f hf hfB (T - S) (sub_nonneg.mpr hST) _ hshift
  -- Factorization: identify both fresh-noise means with their extension means.
  have hMa := (fresh_window_mean M P Q hQ S a hab).2.2.2
  have hMb : (∫ g, ψ g ∂P) = ∫ p, b (restrictS S p) ∂Q :=
    (fresh_window_mean M P Q hQ S b hbb).2.2.2
  have hYa : (∫ z, Y z ∂μ) = ∫ p, a (restrictS S p) ∂Q := by
    rw [integral_prod_symm _ (show Integrable Y μ from
      ⟨hY.aestronglyMeasurable, HasFiniteIntegral.of_bounded (ae_of_all _ fun z => haB _)⟩)]
    exact hMa
  rw [hYa, hMb, mul_comm] at hlim
  refine ⟨(fresh_window_mean M P Q hQ S a hab).2.2.1,
    (fresh_window_mean M P Q hQ S b hbb).2.2.1, ?_, hi, hlim⟩
  intro t
  have hm : Measurable (fun p => a (restrictS S p) * b (restrictS S (theta t p))) :=
    (ha.comp hr).mul ((hb.comp hr).comp (hθ.comp (measurable_const.prodMk measurable_id)))
  refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) (ae_of_all _ fun p => ?_)⟩
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (haB _) (hbB _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem event_correlation_integral (Q : Measure Gamma) [IsProbabilityMeasure Q]
    (A B : Set Gamma) (hA : MeasurableSet A) (hB : MeasurableSet B) (t : ℝ) :
    Integrable (fun p => A.indicator (fun _ => (1 : ℝ)) p *
      B.indicator (fun _ => (1 : ℝ)) (theta t p)) Q ∧
    (∫ p, A.indicator (fun _ => (1 : ℝ)) p *
      B.indicator (fun _ => (1 : ℝ)) (theta t p) ∂Q) =
      (Q (A ∩ theta t ⁻¹' B)).toReal := by
  classical
  have ht := continuous_theta.measurable.comp
    (measurable_const.prodMk measurable_id : Measurable (fun p : Gamma => (t, p)))
  have he : (fun p => A.indicator (fun _ => (1 : ℝ)) p *
      B.indicator (fun _ => (1 : ℝ)) (theta t p)) =
      (A ∩ theta t ⁻¹' B).indicator (fun _ => (1 : ℝ)) := by
    funext p
    by_cases h : p ∈ A <;> by_cases h' : theta t p ∈ B <;> simp [h, h']
  rw [he]
  exact ⟨(integrable_const (1 : ℝ)).indicator (hA.inter (hB.preimage ht)),
    integral_indicator_one (hA.inter (hB.preimage ht))⟩

private theorem event_correlation_measurable (Q : Measure Gamma) [IsProbabilityMeasure Q]
    (A B : Set Gamma) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Measurable (fun t : ℝ => (Q (A ∩ theta t ⁻¹' B)).toReal) := by
  have hset : MeasurableSet {q : ℝ × Gamma | q.2 ∈ A ∧ theta q.1 q.2 ∈ B} :=
    (hA.preimage measurable_snd).inter (hB.preimage continuous_theta.measurable)
  exact (measurable_measure_prodMk_left (ν := Q) hset).ennreal_toReal

private theorem window_event_mean (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (hP : is_ergodic_initial M P)
    (Q : Measure Gamma) (hQ : IsExtension M P Q) (n : ℕ)
    (C D : Set (BoundedWindowIndex n → ℝ)) (hC : MeasurableSet C) (hD : MeasurableSet D) :
    let A := boundedWindow n ⁻¹' C
    let B := boundedWindow n ⁻¹' D
    (∀ R : ℝ, 0 < R → IntegrableOn
      (fun t => (Q (A ∩ theta t ⁻¹' B)).toReal) (Set.Icc 0 R)) ∧
    Tendsto (fun R : ℝ => R⁻¹ * ∫ t in Set.Icc 0 R,
      (Q (A ∩ theta t ⁻¹' B)).toReal) atTop (𝓝 ((Q A).toReal * (Q B).toReal)) := by
  classical
  let := hQ.1
  let a := fun p : GammaS (-(n : ℝ)) => C.indicator (fun _ => (1 : ℝ)) (boundedWindowS n p)
  let b := fun p : GammaS (-(n : ℝ)) => D.indicator (fun _ => (1 : ℝ)) (boundedWindowS n p)
  have ha : Measurable a := (measurable_const.indicator hC).comp (measurable_boundedWindowS n)
  have hb : Measurable b := (measurable_const.indicator hD).comp (measurable_boundedWindowS n)
  have haB (p) : |a p| ≤ 1 := by dsimp [a]; by_cases h : boundedWindowS n p ∈ C <;> simp [h]
  have hbB (p) : |b p| ≤ 1 := by dsimp [b]; by_cases h : boundedWindowS n p ∈ D <;> simp [h]
  have haHist : Measurable[history M (-(n : ℝ)) n]
      (fun z => a (jointS M (-(n : ℝ)) z)) :=
    (measurable_const.indicator hC).comp (measurable_boundedWindowS_jointS M n)
  obtain ⟨_, _, _, hi, hm⟩ := separated_window_time_mean M P hP Q hQ (-(n : ℝ)) n
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) a b ha hb haB hbB haHist
  have hA := (measurable_boundedWindow n) hC
  have hB := (measurable_boundedWindow n) hD
  have he (t : ℝ) : (∫ p, a (restrictS (-(n : ℝ)) p) *
      b (restrictS (-(n : ℝ)) (theta t p)) ∂Q) =
      (Q ((boundedWindow n ⁻¹' C) ∩ theta t ⁻¹' (boundedWindow n ⁻¹' D))).toReal :=
    (event_correlation_integral Q _ _ hA hB t).2
  have hma : (∫ p, a (restrictS (-(n : ℝ)) p) ∂Q) = (Q (boundedWindow n ⁻¹' C)).toReal :=
    integral_indicator_one hA
  have hmb : (∫ p, b (restrictS (-(n : ℝ)) p) ∂Q) = (Q (boundedWindow n ⁻¹' D)).toReal :=
    integral_indicator_one hB
  simp only [he, hma, hmb] at hi hm
  exact ⟨hi, hm⟩

private theorem correlation_approximation_bound (Q : Measure Gamma) [IsProbabilityMeasure Q]
    (hQ : is_shift_invariant Q) (A B C D : Set Gamma)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) (hD : MeasurableSet D)
    (t : ℝ) :
    |(Q (A ∩ theta t ⁻¹' B)).toReal - (Q (C ∩ theta t ⁻¹' D)).toReal| ≤
      (Q (symmDiff A C)).toReal + (Q (symmDiff B D)).toReal := by
  have hp : MeasurePreserving (theta t) Q Q :=
    ⟨continuous_theta.measurable.comp (measurable_const.prodMk measurable_id), hQ t⟩
  have hsub : symmDiff (A ∩ theta t ⁻¹' B) (C ∩ theta t ⁻¹' D) ⊆
      symmDiff A C ∪ theta t ⁻¹' symmDiff B D := by
    intro p
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union, Set.mem_preimage]
    tauto
  calc
    _ ≤ Q.real (symmDiff (A ∩ theta t ⁻¹' B) (C ∩ theta t ⁻¹' D)) :=
      abs_measureReal_sub_le_measureReal_symmDiff
        (hA.inter (hB.preimage hp.measurable)).nullMeasurableSet
        (hC.inter (hD.preimage hp.measurable)).nullMeasurableSet
    _ ≤ Q.real (symmDiff A C ∪ theta t ⁻¹' symmDiff B D) := measureReal_mono hsub
    _ ≤ Q.real (symmDiff A C) + Q.real (theta t ⁻¹' symmDiff B D) := measureReal_union_le _ _
    _ = _ := by
      rw [hp.measureReal_preimage (hB.symmDiff hD).nullMeasurableSet]
      rfl

/-- `pr:bfP3(b)`: ergodicity of the initial state law transfers to its joint extension. -/
theorem extension_ergodic_provider {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (P : Measure State) [IsProbabilityMeasure P]
    (hP : is_ergodic_initial M P) (Q : Measure Gamma) (hQ : IsExtension M P Q) :
    is_shift_ergodic Q := by
  let := hQ.1
  -- Part (a) gives invariance; part (b) uses its correlation criterion.
  have hInv := (exists_unique_extension_provider M P hP.1).2.2 Q hQ
  apply (da_prato_zabczyk_ergodicity_criterion_provider Q hInv).mpr
  intro A B hA hB
  have hfi : ∀ R : ℝ, 0 < R → IntegrableOn
      (fun t => (Q (A ∩ theta t ⁻¹' B)).toReal) (Set.Icc 0 R) := by
    intro R _
    exact ⟨(event_correlation_measurable Q A B hA hB).aestronglyMeasurable.restrict,
      HasFiniteIntegral.of_bounded (C := 1) (ae_of_all _ fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact measureReal_le_one)⟩
  refine ⟨hfi, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  -- Approximate both events in one bounded window.
  have hδ : 0 < ε / 8 := by positivity
  obtain ⟨n, C, D, hC, hD, heC, heD⟩ := exists_common_boundedWindow_approx Q A B hA hB
    (ENNReal.ofReal_pos.mpr hδ)
  let A' := boundedWindow n ⁻¹' C
  let B' := boundedWindow n ⁻¹' D
  have hA' : MeasurableSet A' := (measurable_boundedWindow n) hC
  have hB' : MeasurableSet B' := (measurable_boundedWindow n) hD
  let dA := (Q (symmDiff A A')).toReal
  let dB := (Q (symmDiff B B')).toReal
  have hdA : dA < ε / 8 := by
    exact (ENNReal.toReal_lt_toReal (measure_ne_top Q _) ENNReal.ofReal_ne_top).mpr heC |>.trans_eq
      (ENNReal.toReal_ofReal hδ.le)
  have hdB : dB < ε / 8 := by
    exact (ENNReal.toReal_lt_toReal (measure_ne_top Q _) ENNReal.ofReal_ne_top).mpr heD |>.trans_eq
      (ENNReal.toReal_ofReal hδ.le)
  obtain ⟨hgi, hgm⟩ := window_event_mean M P hP Q hQ n C D hC hD
  -- Invariance makes the symmetric-difference error uniform in the time shift.
  have herr (t : ℝ) :
      |(Q (A ∩ theta t ⁻¹' B)).toReal - (Q (A' ∩ theta t ⁻¹' B')).toReal| ≤ dA + dB :=
    correlation_approximation_bound Q hInv A B A' B' hA hB hA' hB' t
  have havg (R : ℝ) (hR : 0 < R) :
      |R⁻¹ * (∫ t in Set.Icc 0 R, (Q (A ∩ theta t ⁻¹' B)).toReal) -
        R⁻¹ * (∫ t in Set.Icc 0 R, (Q (A' ∩ theta t ⁻¹' B')).toReal)| ≤ dA + dB := by
    have hn := norm_integral_le_of_norm_le_const
      (μ := volume.restrict (Set.Icc 0 R))
      (f := fun t => (Q (A ∩ theta t ⁻¹' B)).toReal - (Q (A' ∩ theta t ⁻¹' B')).toReal)
      (C := dA + dB) (ae_of_all _ herr)
    simp only [measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le hR.le,
      sub_zero, Real.norm_eq_abs] at hn
    rw [← mul_sub, ← integral_sub (hfi R hR) (hgi R hR), abs_mul,
      abs_of_pos (inv_pos.mpr hR)]
    calc
      _ ≤ R⁻¹ * ((dA + dB) * R) := mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr hR.le)
      _ = dA + dB := by field_simp
  have hprod : |(Q A').toReal * (Q B').toReal - (Q A).toReal * (Q B).toReal| ≤ dA + dB := by
    rw [abs_sub_comm]
    have he : (Q A).toReal * (Q B).toReal - (Q A').toReal * (Q B').toReal =
        ((Q A).toReal - (Q A').toReal) * (Q B).toReal +
          (Q A').toReal * ((Q B).toReal - (Q B').toReal) := by ring
    rw [he]
    calc
      _ ≤ |(Q A).toReal - (Q A').toReal| * (Q B).toReal +
          (Q A').toReal * |(Q B).toReal - (Q B').toReal| := by
        simpa only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using abs_add_le
          (((Q A).toReal - (Q A').toReal) * (Q B).toReal)
          ((Q A').toReal * ((Q B).toReal - (Q B').toReal))
      _ ≤ dA * 1 + 1 * dB := by
        apply add_le_add
        · exact mul_le_mul (abs_measureReal_sub_le_measureReal_symmDiff hA.nullMeasurableSet
            hA'.nullMeasurableSet) measureReal_le_one ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        · exact mul_le_mul measureReal_le_one
            (abs_measureReal_sub_le_measureReal_symmDiff hB.nullMeasurableSet hB'.nullMeasurableSet)
            (abs_nonneg _) zero_le_one
      _ = dA + dB := by ring
  -- The window limit and the two uniform approximation errors give the Borel limit.
  filter_upwards [Metric.tendsto_nhds.mp hgm (ε / 2) (by positivity),
    eventually_gt_atTop (0 : ℝ)] with R hlim hR
  have ht := dist_triangle
    (R⁻¹ * ∫ t in Set.Icc 0 R, (Q (A ∩ theta t ⁻¹' B)).toReal)
    (R⁻¹ * ∫ t in Set.Icc 0 R, (Q (A' ∩ theta t ⁻¹' B')).toReal)
    ((Q A).toReal * (Q B).toReal)
  have ht' := dist_triangle
    (R⁻¹ * ∫ t in Set.Icc 0 R, (Q (A' ∩ theta t ⁻¹' B')).toReal)
    ((Q A').toReal * (Q B').toReal) ((Q A).toReal * (Q B).toReal)
  simp only [Real.dist_eq] at ht ht' hlim ⊢
  have ha := havg R hR
  linarith

end KPZErgodicity.AppendixCExtension
