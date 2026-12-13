module

public import PathLaws.Polymer.OCY.TodaEntranceCompactWeakLimitAux
public import PathLaws.Polymer.OCY.Ensemble

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace PathLaws.Polymer.OCY

/-- Section 8: for each pinned driver, bounded tests of the finite-start row
are integrable and converge after integrating over the shifted entrance triangle, by
`finiteStartTrianglePath_centered_compact_prod_tendsto` and
`shifted_entranceLaw_ball_compl_tendsto_zero`. -/
theorem finiteStartTrianglePath_centered_integral_tendsto (N : ℕ) (T : ℝ≥0)
    (δ : ℝ) (hδ : 0 < δ) (u : TriangleCoordinates N)
    (hu : ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v)
    (f : InputPaths N) (hf : ∀ i, f i 0 = 0) (F : OCYTransform N)
    (g : BoundedContinuousFunction (C(Icc δ (T : ℝ), Fin (N + 1) → ℝ)) ℝ) :
    (∀ n : ℕ, Integrable (fun v => g (entranceCompactPath N T δ
      (finiteStartTrianglePath N T (entranceRow N (n : ℝ))
        (v - (n : ℝ) • entranceRho N) f))) (Measure.map (entranceShift N (n : ℝ))
          (entranceLaw N (entranceRow N (n : ℝ)) 1))) ∧
    Tendsto (fun n : ℕ => ∫ v, g (entranceCompactPath N T δ
      (finiteStartTrianglePath N T (entranceRow N (n : ℝ))
        (v - (n : ℝ) • entranceRho N) f)) ∂(Measure.map (entranceShift N (n : ℝ))
          (entranceLaw N (entranceRow N (n : ℝ)) 1))) atTop
      (𝓝 (g (ocyCompactPath N T δ hδ (F.1 f)))) := by
  -- The shifted entrance laws are probabilities and concentrate at the minimum.
  have hprob (n : ℕ) : IsProbabilityMeasure (Measure.map (entranceShift N (n : ℝ))
      (entranceLaw N (entranceRow N (n : ℝ)) 1)) := by
    rw [entranceLaw_map]
    exact entranceLaw_probability N 0 _ (Real.exp_pos _)
  constructor
  · intro n
    let : IsProbabilityMeasure (Measure.map (entranceShift N (n : ℝ))
        (entranceLaw N (entranceRow N (n : ℝ)) 1)) := hprob n
    -- Measurability and the uniform test bound give integrability.
    apply (integrable_const ‖g‖).mono' _ (Eventually.of_forall fun v => g.norm_coe_le_norm _)
    apply Measurable.aestronglyMeasurable
    apply g.continuous.measurable.comp
    apply (measurable_entranceCompactPath N T δ).comp
    exact (measurable_finiteStartTrianglePath N T).comp
      (measurable_const.prodMk ((measurable_id.sub measurable_const).prodMk measurable_const))
  ·
    apply PathLaws.tendsto_integral_of_prod_tendsto_of_ball_compl u
      (fun n => Measure.map (entranceShift N (n : ℝ))
        (entranceLaw N (entranceRow N (n : ℝ)) 1)) hprob
      (fun q => g (entranceCompactPath N T δ
        (finiteStartTrianglePath N T (entranceRow N (q.1 : ℝ))
          (q.2 - (q.1 : ℝ) • entranceRho N) f))) _ ‖g‖
    · intro n
      apply g.continuous.measurable.comp
      apply (measurable_entranceCompactPath N T δ).comp
      exact (measurable_finiteStartTrianglePath N T).comp
        (measurable_const.prodMk ((measurable_id.sub measurable_const).prodMk measurable_const) :
          Measurable (fun v : TriangleCoordinates N => (entranceRow N (n : ℝ),
            v - (n : ℝ) • entranceRho N, f)))
    · intro n v
      exact g.norm_coe_le_norm _
    · -- The deterministic product limit remains valid after the continuous test.
      exact g.continuous.continuousAt.tendsto.comp
        (finiteStartTrianglePath_centered_compact_prod_tendsto N T δ hδ u hu f hf F)
    · exact shifted_entranceLaw_ball_compl_tendsto_zero N u hu

/-- Section 8: the shifted sections, their Brownian averages, and the limiting
test are integrable, and the averages converge, by
`finiteStartTrianglePath_centered_integral_tendsto`. -/
theorem finiteStartTrianglePath_centered_averaged_tendsto (N : ℕ) (T : ℝ≥0)
    (δ : ℝ) (hδ : 0 < δ) (u : TriangleCoordinates N)
    (hu : ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) W.toMeasure) (F : OCYTransform N)
    (g : BoundedContinuousFunction (C(Icc δ (T : ℝ), Fin (N + 1) → ℝ)) ℝ) :
    (∀ (n : ℕ) (f : InputPaths N), Integrable (fun v => g (entranceCompactPath N T δ
      (finiteStartTrianglePath N T (entranceRow N (n : ℝ))
        (v - (n : ℝ) • entranceRho N) f))) (Measure.map (entranceShift N (n : ℝ))
          (entranceLaw N (entranceRow N (n : ℝ)) 1))) ∧
    (∀ n : ℕ, Integrable (fun f => ∫ v, g (entranceCompactPath N T δ
      (finiteStartTrianglePath N T (entranceRow N (n : ℝ))
        (v - (n : ℝ) • entranceRho N) f)) ∂(Measure.map (entranceShift N (n : ℝ))
          (entranceLaw N (entranceRow N (n : ℝ)) 1))) (brownianInputLaw N W)) ∧
    Integrable (fun f => g (ocyCompactPath N T δ hδ (F.1 f))) (brownianInputLaw N W) ∧
    Tendsto (fun n : ℕ => ∫ f, ∫ v, g (entranceCompactPath N T δ
      (finiteStartTrianglePath N T (entranceRow N (n : ℝ))
        (v - (n : ℝ) • entranceRho N) f)) ∂(Measure.map (entranceShift N (n : ℝ))
          (entranceLaw N (entranceRow N (n : ℝ)) 1)) ∂brownianInputLaw N W) atTop
      (𝓝 (∫ f, g (ocyCompactPath N T δ hδ (F.1 f)) ∂brownianInputLaw N W)) := by
  -- Brownian paths are simultaneously pinned at zero in all coordinates.
  have hpin : ∀ᵐ f ∂brownianInputLaw N W, ∀ i, f i 0 = 0 := by
    apply Filter.eventually_all.mpr
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin (N + 1) => W.toMeasure)
      (i := i)).eventually hW.eval_zero_ae_eq_zero
  -- Joint measurability gives measurable inner integrals for each start.
  have hm (n : ℕ) : Measurable (fun p : InputPaths N × TriangleCoordinates N =>
      g (entranceCompactPath N T δ (finiteStartTrianglePath N T (entranceRow N (n : ℝ))
        (p.2 - (n : ℝ) • entranceRho N) p.1))) := by
    apply g.continuous.measurable.comp
    apply (measurable_entranceCompactPath N T δ).comp
    exact (measurable_finiteStartTrianglePath N T).comp
      (measurable_const.prodMk ((measurable_snd.sub measurable_const).prodMk measurable_fst) :
        Measurable (fun p : InputPaths N × TriangleCoordinates N =>
          (entranceRow N (n : ℝ), p.2 - (n : ℝ) • entranceRho N, p.1)))
  -- The probability masses bound every inner integral by the test norm.
  have hprob (n : ℕ) : IsProbabilityMeasure (Measure.map (entranceShift N (n : ℝ))
      (entranceLaw N (entranceRow N (n : ℝ)) 1)) := by
    rw [entranceLaw_map]
    exact entranceLaw_probability N 0 _ (Real.exp_pos _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Each section is bounded and measurable, independently of pinning.
    intro n f
    let : IsProbabilityMeasure (Measure.map (entranceShift N (n : ℝ))
        (entranceLaw N (entranceRow N (n : ℝ)) 1)) := hprob n
    exact (integrable_const ‖g‖).mono'
      ((hm n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun v => g.norm_coe_le_norm _)
  · -- Integrating a bounded section gives a bounded measurable Brownian test.
    intro n
    let : IsProbabilityMeasure (Measure.map (entranceShift N (n : ℝ))
        (entranceLaw N (entranceRow N (n : ℝ)) 1)) := hprob n
    apply (integrable_const ‖g‖).mono' (hm n).aestronglyMeasurable.integral_prod_right'
    filter_upwards [] with f
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := Measure.map (entranceShift N (n : ℝ))
        (entranceLaw N (entranceRow N (n : ℝ)) 1))
        (Eventually.of_forall fun v => g.norm_coe_le_norm _))
  · -- The limiting test is measurable and has the same bound.
    exact (integrable_const ‖g‖).mono'
      ((g.continuous.measurable.comp ((measurable_ocyCompactPath N T δ hδ).comp
        (measurable_ocy_transform_provider N F))).aestronglyMeasurable)
      (Eventually.of_forall fun f => g.norm_coe_le_norm _)
  ·
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖)
    · filter_upwards [] with n
      let : IsProbabilityMeasure (Measure.map (entranceShift N (n : ℝ))
        (entranceLaw N (entranceRow N (n : ℝ)) 1)) := hprob n
      exact (hm n).aestronglyMeasurable.integral_prod_right'
    · filter_upwards [] with n
      let : IsProbabilityMeasure (Measure.map (entranceShift N (n : ℝ))
          (entranceLaw N (entranceRow N (n : ℝ)) 1)) := hprob n
      filter_upwards [] with f
      simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
        (norm_integral_le_of_norm_le_const (μ := Measure.map (entranceShift N (n : ℝ))
          (entranceLaw N (entranceRow N (n : ℝ)) 1))
          (Eventually.of_forall fun v => g.norm_coe_le_norm _))
    · exact integrable_const _
    · filter_upwards [hpin] with f hf
      exact (finiteStartTrianglePath_centered_integral_tendsto N T δ hδ u hu f hf F g).2

/-- Section 8: bounded tests under the triangle-first product and the limiting
Brownian law are integrable, and the product tests converge, by
`finiteStartTrianglePath_centered_averaged_tendsto` and the entrance shift. -/
theorem finiteStartTrianglePath_product_integral_tendsto (N : ℕ) (T : ℝ≥0)
    (δ : ℝ) (hδ : 0 < δ) (u : TriangleCoordinates N)
    (hu : ∀ v, whittakerEnergy N 0 u ≤ whittakerEnergy N 0 v)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) W.toMeasure) (F : OCYTransform N)
    (g : BoundedContinuousFunction (C(Icc δ (T : ℝ), Fin (N + 1) → ℝ)) ℝ) :
    (∀ n : ℕ, Integrable (fun p : TriangleCoordinates N × InputPaths N =>
      g (entranceCompactPath N T δ
        (finiteStartTrianglePath N T (entranceRow N (n : ℝ)) p.1 p.2)))
      ((entranceLaw N (entranceRow N (n : ℝ)) 1).prod (brownianInputLaw N W))) ∧
    Integrable (fun f => g (ocyCompactPath N T δ hδ (F.1 f))) (brownianInputLaw N W) ∧
    Tendsto (fun n : ℕ => ∫ p, g (entranceCompactPath N T δ
      (finiteStartTrianglePath N T (entranceRow N (n : ℝ)) p.1 p.2))
      ∂((entranceLaw N (entranceRow N (n : ℝ)) 1).prod (brownianInputLaw N W))) atTop
      (𝓝 (∫ f, g (ocyCompactPath N T δ hδ (F.1 f)) ∂brownianInputLaw N W)) := by
  -- The triangle-first product has a bounded jointly measurable test.
  have hm (n : ℕ) : Measurable (fun p : TriangleCoordinates N × InputPaths N =>
      g (entranceCompactPath N T δ
        (finiteStartTrianglePath N T (entranceRow N (n : ℝ)) p.1 p.2))) := by
    apply g.continuous.measurable.comp
    apply (measurable_entranceCompactPath N T δ).comp
    exact (measurable_finiteStartTrianglePath N T).comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd) :
        Measurable (fun p : TriangleCoordinates N × InputPaths N =>
          (entranceRow N (n : ℝ), p.1, p.2)))
  -- This is also the integrability required by Fubini below.
  have hi (n : ℕ) : Integrable (fun p : TriangleCoordinates N × InputPaths N =>
      g (entranceCompactPath N T δ
        (finiteStartTrianglePath N T (entranceRow N (n : ℝ)) p.1 p.2)))
      ((entranceLaw N (entranceRow N (n : ℝ)) 1).prod (brownianInputLaw N W)) := by
    let : IsProbabilityMeasure (entranceLaw N (entranceRow N (n : ℝ)) 1) :=
      entranceLaw_probability N _ 1 zero_lt_one
    exact (integrable_const ‖g‖).mono' (hm n).aestronglyMeasurable
      (Eventually.of_forall fun p => g.norm_coe_le_norm _)
  have heq (n : ℕ) : (∫ p, g (entranceCompactPath N T δ
      (finiteStartTrianglePath N T (entranceRow N (n : ℝ)) p.1 p.2))
      ∂((entranceLaw N (entranceRow N (n : ℝ)) 1).prod (brownianInputLaw N W))) =
      ∫ f, ∫ v, g (entranceCompactPath N T δ
        (finiteStartTrianglePath N T (entranceRow N (n : ℝ))
          (v - (n : ℝ) • entranceRho N) f)) ∂(Measure.map (entranceShift N (n : ℝ))
            (entranceLaw N (entranceRow N (n : ℝ)) 1)) ∂brownianInputLaw N W := by
    let : IsProbabilityMeasure (entranceLaw N (entranceRow N (n : ℝ)) 1) :=
      entranceLaw_probability N _ 1 zero_lt_one
    -- Fubini changes the order, then the exact shift cancels in the path.
    rw [integral_prod_symm _ (hi n)]
    apply integral_congr_ae
    filter_upwards [] with f
    have hsection : Measurable (fun v : TriangleCoordinates N => g (entranceCompactPath N T δ
        (finiteStartTrianglePath N T (entranceRow N (n : ℝ))
          (v - (n : ℝ) • entranceRho N) f))) := by
      apply g.continuous.measurable.comp
      apply (measurable_entranceCompactPath N T δ).comp
      exact (measurable_finiteStartTrianglePath N T).comp
        (measurable_const.prodMk ((measurable_id.sub measurable_const).prodMk measurable_const) :
          Measurable (fun v : TriangleCoordinates N => (entranceRow N (n : ℝ),
            v - (n : ℝ) • entranceRho N, f)))
    have hshift : Measurable (entranceShift N (n : ℝ)) :=
      (continuous_id.add continuous_const).measurable
    rw [integral_map hshift.aemeasurable hsection.aestronglyMeasurable]
    simp only [entranceShift, add_sub_cancel_right]
  -- Transfer the averaged limit through the equality of the tested integrals.
  refine ⟨hi, (finiteStartTrianglePath_centered_averaged_tendsto N T δ hδ u hu W hW F g).2.2.1, ?_⟩
  simpa only [heq] using
    (finiteStartTrianglePath_centered_averaged_tendsto N T δ hδ u hu W hW F g).2.2.2

/-- O'Connell, Section 8: the Whittaker-weighted finite-start Brownian laws
converge on a positive compact window to all curves of the OCY transform,
using `finiteStartTrianglePath_weighted_law` and
`finiteStartTrianglePath_product_integral_tendsto`. -/
theorem whittaker_doob_compact_weak_tendsto_ocy (N : ℕ) (T : ℝ≥0)
    (δ : ℝ) (hδ : 0 < δ) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) W.toMeasure)
    (ψ : TodaState N → ℝ) (hψ : ∀ x, whittaker_value N x (ψ x))
    (F : OCYTransform N) :
    (∀ n : ℕ, ∀ w : InputPaths N, IntervalIntegrable (fun s : ℝ => ∑ i : Fin N,
      Real.exp ((entranceRow N (n : ℝ) i.succ + w i.succ s.toNNReal) -
        (entranceRow N (n : ℝ) i.castSucc + w i.castSucc s.toNNReal)))
      volume 0 (T : ℝ)) ∧
    ∃ (P : ℕ → ProbabilityMeasure (C(Icc δ (T : ℝ), Fin (N + 1) → ℝ)))
      (Q : ProbabilityMeasure (C(Icc δ (T : ℝ), Fin (N + 1) → ℝ))),
      (∀ n, (P n : Measure _) =
        ((brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal
          (Real.exp (-(∫ s : ℝ in 0..(T : ℝ), ∑ i : Fin N,
            Real.exp ((entranceRow N (n : ℝ) i.succ + w i.succ s.toNNReal) -
              (entranceRow N (n : ℝ) i.castSucc + w i.castSucc s.toNNReal)))) *
            ψ (fun i => entranceRow N (n : ℝ) i + w i T) / ψ (entranceRow N (n : ℝ))))).map
          (fun w => entranceCompactPath N T δ
            (⟨fun u => WithLp.toLp 2 (fun i : Fin (N + 1) =>
                entranceRow N (n : ℝ) i + w i (0 + u.1)),
              (PiLp.continuous_toLp 2 (fun _ : Fin (N + 1) => ℝ)).comp
                (continuous_pi fun i => continuous_const.add
                  ((w i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩))) ∧
      (Q : Measure _) = (brownianInputLaw N W).map
        (fun w => ocyCompactPath N T δ hδ (F.1 w)) ∧ Tendsto P atTop (𝓝 Q) := by
  -- The finite-start identity supplies the killing integral certificate.
  refine ⟨fun n => (finiteStartTrianglePath_weighted_law N W hW ψ hψ T
    (entranceRow N (n : ℝ))).1, ?_⟩
  let A (n : ℕ) := ((entranceLaw N (entranceRow N (n : ℝ)) 1).prod
    (brownianInputLaw N W)).map (fun p => entranceCompactPath N T δ
      (finiteStartTrianglePath N T (entranceRow N (n : ℝ)) p.1 p.2))
  let B := (brownianInputLaw N W).map (fun w => ocyCompactPath N T δ hδ (F.1 w))
  have hm (n : ℕ) : Measurable (fun p : TriangleCoordinates N × InputPaths N =>
      entranceCompactPath N T δ (finiteStartTrianglePath N T (entranceRow N (n : ℝ)) p.1 p.2)) :=
    (measurable_entranceCompactPath N T δ).comp ((measurable_finiteStartTrianglePath N T).comp
      (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
  have hb : Measurable (fun w => ocyCompactPath N T δ hδ (F.1 w)) :=
    (measurable_ocyCompactPath N T δ hδ).comp (measurable_ocy_transform_provider N F)
  have hp (n : ℕ) : IsProbabilityMeasure (A n) := by
    let : IsProbabilityMeasure (entranceLaw N (entranceRow N (n : ℝ)) 1) :=
      entranceLaw_probability N _ 1 zero_lt_one
    exact (Measure.isProbabilityMeasure_map_iff (hm n).aemeasurable).2 inferInstance
  have hq : IsProbabilityMeasure B :=
    (Measure.isProbabilityMeasure_map_iff hb.aemeasurable).2 inferInstance
  let P : ℕ → ProbabilityMeasure _ := fun n => ⟨A n, hp n⟩
  let Q : ProbabilityMeasure _ := ⟨B, hq⟩
  refine ⟨P, Q, ?_, rfl, ?_⟩
  · intro n
    -- Push the weighted Brownian identity through compact restriction.
    change A n = _
    dsimp only [A]
    have hpath : Measurable (fun p : TriangleCoordinates N × InputPaths N =>
        finiteStartTrianglePath N T (entranceRow N (n : ℝ)) p.1 p.2) :=
      (measurable_finiteStartTrianglePath N T).comp
        (measurable_const.prodMk (measurable_fst.prodMk measurable_snd))
    have hlaw := congrArg (Measure.map (entranceCompactPath N T δ))
      (finiteStartTrianglePath_weighted_law N W hW ψ hψ T (entranceRow N (n : ℝ))).2
    rw [Measure.map_map (measurable_entranceCompactPath N T δ) hpath] at hlaw
    rw [Measure.map_map (measurable_entranceCompactPath N T δ) (by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro t
      apply (PiLp.continuous_toLp 2 (fun _ : Fin (N + 1) => ℝ)).measurable.comp
      apply Measurable.of_eval
      intro i
      exact measurable_const.add ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)))] at hlaw
    exact hlaw
  · -- Bounded continuous tests converge under the product law.
    obtain ⟨u, hu⟩ := exists_whittaker_energy_minimum N
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro g
    have h := (finiteStartTrianglePath_product_integral_tendsto N T δ hδ u hu W hW F g).2.2
    change Tendsto (fun n => ∫ z, g z ∂A n) atTop (𝓝 (∫ z, g z ∂B))
    simp only [A, B, integral_map (hm _).aemeasurable g.continuous.aestronglyMeasurable,
      integral_map hb.aemeasurable g.continuous.aestronglyMeasurable]
    exact h

end PathLaws.Polymer.OCY
