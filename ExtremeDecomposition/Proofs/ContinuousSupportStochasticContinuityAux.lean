module

public import ExtremeDecomposition.Proofs.ContinuousSupportRationalPrediction
public import ExtremeDecomposition.Frozen.Core.SufficientField.IsMeasurableMarkovSemigroup
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory Pointwise

namespace ExtremeDecomposition

/-- The separable-orbit argument used for the Q2 completion of Dynkin §9.2:
a translation-invariant orbit with measurable distances is continuous at zero.
Countably many translates of each small-distance set cover the line, so that
set has positive measure; Steinhaus and the triangle inequality finish. -/
theorem tendsto_dist_zero_of_separable_orbit {X : Type*} [PseudoMetricSpace X]
    (f : ℝ → X) (hsep : TopologicalSpace.IsSeparable (range f))
    (hshift : ∀ s t : ℝ, dist (f s) (f t) = dist (f (s - t)) (f 0))
    (hmeas : Measurable (fun t => dist (f t) (f 0))) :
    Tendsto (fun t => dist (f t) (f 0)) (𝓝 0) (𝓝 0) := by
  classical
  -- A countable dense subset of the orbit supplies countably many translates.
  obtain ⟨D, hDsub, hDcount, hDdense⟩ := hsep.exists_countable_dense_subset
  have : Countable D := hDcount.to_subtype
  have htime (y : D) : ∃ t : ℝ, f t = y.val := hDsub y.property
  choose τ hτ using htime
  have hpos (r : ℝ) (hr : 0 < r) :
      0 < volume {t : ℝ | dist (f t) (f 0) < r} := by
    let S := {t : ℝ | dist (f t) (f 0) < r}
    have hS : MeasurableSet S := measurableSet_lt hmeas measurable_const
    have hcover : (⋃ y : D, (fun t : ℝ => t - τ y) ⁻¹' S) = univ := by
      apply eq_univ_of_forall
      intro t
      obtain ⟨y, hyD, hty⟩ := Metric.mem_closure_iff.mp (hDdense (mem_range_self t)) r hr
      refine mem_iUnion.mpr ⟨⟨y, hyD⟩, ?_⟩
      change dist (f (t - τ ⟨y, hyD⟩)) (f 0) < r
      rw [← hshift, hτ]
      exact hty
    by_contra hn
    have hzero : volume S = 0 := le_antisymm (not_lt.mp hn) bot_le
    have hnull (y : D) : volume ((fun t : ℝ => t - τ y) ⁻¹' S) = 0 := by
      rw [(measurePreserving_sub_right volume (τ y)).measure_preimage hS.nullMeasurableSet, hzero]
    have hall := measure_iUnion_null hnull
    rw [hcover] at hall
    exact ENNReal.top_ne_zero (Real.volume_univ ▸ hall)
  -- Steinhaus turns positive measure into a neighborhood of zero.
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let S := {t : ℝ | dist (f t) (f 0) < ε / 2}
  have hS : MeasurableSet S := measurableSet_lt hmeas measurable_const
  have hnhds : S - S ∈ 𝓝 (0 : ℝ) :=
    MeasureTheory.Measure.sub_mem_nhds_zero_of_addHaar_pos volume S hS
      (hpos (ε / 2) (half_pos hε))
  filter_upwards [hnhds] with t ht
  obtain ⟨s, hs, u, hu, rfl⟩ := ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, ← hshift]
  exact (dist_triangle (f s) (f 0) (f u)).trans_lt
    (by rw [dist_comm (f 0) (f u)]; exact add_lt_add hs hu |>.trans_eq (add_halves ε))

/-- Bounded coordinate observations lie in the path-law Hilbert space. This is
the integrability input to the Q2 orbit argument following Dynkin §9.2. -/
theorem realTime_observation_memLp_two {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (b : BoundedContinuousFunction E ℝ) (t : ℝ) :
    MemLp (fun ω : ProcessPath (fun _ : ℝ => E) => b (ω t)) 2 (P : Measure _) :=
  MemLp.of_bound (b.continuous.measurable.comp (measurable_pi_apply t)).aestronglyMeasurable
    ‖b‖ (ae_of_all _ fun ω => b.norm_coe_le_norm (ω t))

/-- The squared Hilbert distance of two observations is their mean-square
increment, as used in the Q2 completion of Dynkin §9.2. -/
theorem dist_toLp_observation_sq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g : Ω → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω => (f ω - g ω) ^ 2) μ ∧
      dist (hf.toLp f) (hg.toLp g) ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂μ := by
  refine ⟨(hf.sub hg).integrable_sq, ?_⟩
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g), hf.coeFn_toLp, hg.coeFn_toLp]
    with ω hsub hfn hgn
  simp only [hsub, Pi.sub_apply, hfn, hgn, inner_self_eq_norm_sq_to_K,
    Real.norm_eq_abs, sq_abs, RCLike.ofReal_real_eq_id, id_eq]

/-- Stationarity makes squared increments depend only on their time gap.
This is the translation step of the Q2 completion of Dynkin §9.2. -/
theorem realTime_integral_squared_increment_translate {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (P : realTimeStationaryMarkovLaws p) (b : BoundedContinuousFunction E ℝ)
    (s t : ℝ) :
    Integrable (fun ω : ProcessPath (fun _ : ℝ => E) =>
      (b (ω s) - b (ω t)) ^ 2) (P.val : Measure _) ∧
    Integrable (fun ω : ProcessPath (fun _ : ℝ => E) =>
      (b (ω (s - t)) - b (ω 0)) ^ 2) (P.val : Measure _) ∧
    (∫ ω : ProcessPath (fun _ : ℝ => E), (b (ω s) - b (ω t)) ^ 2 ∂(P.val : Measure _)) =
      ∫ ω : ProcessPath (fun _ : ℝ => E),
        (b (ω (s - t)) - b (ω 0)) ^ 2 ∂(P.val : Measure _) := by
  refine ⟨realTime_integrable_squared_increment P.val b t s,
    realTime_integrable_squared_increment P.val b 0 (s - t), ?_⟩
  let F (ω : ProcessPath (fun _ : ℝ => E)) := (b (ω (s - t)) - b (ω 0)) ^ 2
  have hF : StronglyMeasurable F :=
    ((b.continuous.measurable.comp (measurable_pi_apply (s - t))).sub
      (b.continuous.measurable.comp (measurable_pi_apply 0))).pow_const 2 |>.stronglyMeasurable
  have heq (ω : ProcessPath (fun _ : ℝ => E)) :
      (b (ω s) - b (ω t)) ^ 2 = F (realTimeShift t ω) := by
    change (b (ω s) - b (ω t)) ^ 2 = (b (ω (s - t + t)) - b (ω (0 + t))) ^ 2
    rw [sub_add_cancel, zero_add]
  simp_rw [heq]
  rw [← integral_map_of_stronglyMeasurable (P.property.2 t).measurable hF,
    (P.property.2 t).map_eq]

/-- The two-time mean-square increment is a measurable function of its gap.
This is the semigroup-test step in the Q2 completion of Dynkin §9.2. The
conditional-variance identity expresses it using measurable transition tests. -/
theorem realTime_squared_increment_measurable {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] (p : ℝ≥0 → MarkovKernel E)
    (hp : IsMeasurableMarkovSemigroup p) (P : realTimeStationaryMarkovLaws p)
    (b : BoundedContinuousFunction E ℝ) :
    (∀ t : ℝ, Integrable (fun ω : ProcessPath (fun _ : ℝ => E) =>
      (b (ω t) - b (ω 0)) ^ 2) (P.val : Measure _)) ∧
    Measurable (fun t : ℝ => ∫ ω : ProcessPath (fun _ : ℝ => E),
      (b (ω t) - b (ω 0)) ^ 2 ∂(P.val : Measure _)) := by
  refine ⟨fun t => realTime_integrable_squared_increment P.val b 0 t, ?_⟩
  let μ : Measure (ProcessPath (fun _ : ℝ => E)) := P.val
  let g (ω : ProcessPath (fun _ : ℝ => E)) : ℝ := b (ω 0)
  have hg : MemLp g 2 μ := realTime_observation_memLp_two P.val b 0
  -- Jointly measurable semigroup tests supply the predictions at positive times.
  obtain ⟨V, hV, hVm⟩ := hp.2 b
    ⟨b.continuous.measurable, ‖b‖, fun x => b.norm_coe_le_norm x⟩
  let K (t : ℝ) (ω : ProcessPath (fun _ : ℝ => E)) : ℝ := V t.toNNReal (ω 0)
  have hKm : Measurable (fun z : ℝ × ProcessPath (fun _ : ℝ => E) => K z.1 z.2) :=
    hVm.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk
      ((measurable_pi_apply 0).comp measurable_snd))
  let H (t : ℝ) := (∫ ω, g ω ^ 2 ∂μ) - (∫ ω, K t ω ^ 2 ∂μ) +
    ∫ ω, (K t ω - g ω) ^ 2 ∂μ
  have hHm : Measurable H := by
    have hgm : Measurable (fun z : ℝ × ProcessPath (fun _ : ℝ => E) => g z.2) := by
      change Measurable (fun z : ℝ × (ℝ → E) => b (z.2 0))
      exact b.continuous.measurable.comp ((measurable_pi_apply (0 : ℝ)).comp measurable_snd)
    exact (measurable_const.sub
      ((hKm.pow_const 2).stronglyMeasurable.integral_prod_right'.measurable)).add
      (((hKm.sub hgm).pow_const 2).stronglyMeasurable.integral_prod_right'.measurable)
  have hformula (t : ℝ) (ht : 0 < t) :
      (∫ ω : ProcessPath (fun _ : ℝ => E), (b (ω t) - b (ω 0)) ^ 2 ∂μ) = H t := by
    let f (ω : ProcessPath (fun _ : ℝ => E)) : ℝ := b (ω t)
    let m := pastLE (fun _ : ℝ => E) 0
    have hm : m ≤ MeasurableSpace.pi := RealPastTailReduction.past_le 0
    have hf : MemLp f 2 μ := realTime_observation_memLp_two P.val b t
    have hgm : StronglyMeasurable[m] g :=
      b.continuous.measurable.stronglyMeasurable.comp_measurable
        (measurable_iff_comap_le.mpr
          (le_iSup_of_le (⟨0, le_rfl⟩ : Iic (0 : ℝ)) le_rfl))
    have hce : μ[f | m] =ᵐ[μ] K t := by
      have h := (realTime_condExp_observation p P.val P.property.1 b ht).2.2.2
      have hgap : (⟨t - 0, (sub_pos.mpr ht).le⟩ : ℝ≥0) = t.toNNReal := by
        apply Subtype.ext
        change t - 0 = _
        rw [sub_zero]
        exact (Real.coe_toNNReal t ht.le).symm
      filter_upwards [h] with ω hω
      exact hω.trans (by rw [hgap]; exact (hV t.toNNReal (ω 0)).2.symm)
    have hcediff : μ[f - g | m] =ᵐ[μ] (K t - g) := by
      have h := condExp_sub (hf.integrable one_le_two) (hg.integrable one_le_two) m
      rw [condExp_of_stronglyMeasurable hm hgm (hg.integrable one_le_two)] at h
      exact h.trans (hce.sub (EventuallyEq.rfl))
    -- Subtracting the time-zero observation leaves the same prediction residual.
    have hres : (∫ ω, ((f - g) ω - μ[f - g | m] ω) ^ 2 ∂μ) =
        ∫ ω, (f ω - μ[f | m] ω) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hce, hcediff] with ω hω hω'
      rw [hω, hω']
      simp only [Pi.sub_apply]
      ring
    have hpred : (∫ ω, μ[f | m] ω ^ 2 ∂μ) = ∫ ω, K t ω ^ 2 ∂μ :=
      integral_congr_ae (hce.fun_comp (fun x : ℝ => x ^ 2))
    have hpredDiff : (∫ ω, μ[f - g | m] ω ^ 2 ∂μ) =
        ∫ ω, (K t ω - g ω) ^ 2 ∂μ :=
      integral_congr_ae (hcediff.fun_comp (fun x : ℝ => x ^ 2))
    have hnorm : (∫ ω, f ω ^ 2 ∂μ) = ∫ ω, g ω ^ 2 ∂μ := by
      let : MeasurableSpace (ProcessPath (fun _ : ℝ => E)) := MeasurableSpace.pi
      have hmeas : StronglyMeasurable (fun ω : ProcessPath (fun _ : ℝ => E) => g ω ^ 2) :=
        (hgm.mono hm).pow 2
      have hpoint (ω : ProcessPath (fun _ : ℝ => E)) : f ω ^ 2 = g (realTimeShift t ω) ^ 2 := by
        change b (ω t) ^ 2 = b (ω (0 + t)) ^ 2
        rw [zero_add]
      simp_rw [hpoint]
      rw [← integral_map_of_stronglyMeasurable (P.property.2 t).measurable hmeas,
        (P.property.2 t).map_eq]
    have he := (integral_squared_prediction_error (mΩ := MeasurableSpace.pi) μ m hm f hf).2.2.2
    have hd := (integral_squared_prediction_error (mΩ := MeasurableSpace.pi)
      μ m hm (f - g) (hf.sub hg)).2.2.2
    rw [hres, hpredDiff] at hd
    simp only [Pi.sub_apply] at hd
    rw [hnorm, hpred] at he
    change (∫ ω, (f ω - g ω) ^ 2 ∂μ) = H t
    dsimp only [H]
    linarith only [he, hd]
  -- Negative gaps have the same squared increment, by stationarity and symmetry.
  have heven (t : ℝ) :
      (∫ ω : ProcessPath (fun _ : ℝ => E), (b (ω t) - b (ω 0)) ^ 2 ∂μ) =
        ∫ ω : ProcessPath (fun _ : ℝ => E), (b (ω (-t)) - b (ω 0)) ^ 2 ∂μ := by
    have h := (realTime_integral_squared_increment_translate p P b 0 t).2.2
    rw [zero_sub] at h
    simpa only [sub_sq_comm] using h
  have hmfinal : Measurable (fun t : ℝ => if t = 0 then (0 : ℝ) else H |t|) :=
    Measurable.ite (measurableSet_singleton 0) measurable_const
      (hHm.comp continuous_abs.measurable)
  convert hmfinal using 1
  ext t
  by_cases ht : t = 0
  · subst t
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), integral_zero, ↓reduceIte]
  · rw [ite_eq_right ht]
    rcases lt_or_gt_of_ne ht with hn | hp
    · rw [abs_of_neg hn, heven t]
      exact hformula (-t) (neg_pos.mpr hn)
    · rw [abs_of_pos hp]
      exact hformula t hp

end ExtremeDecomposition

end
