module

public import KPZErgodicity.Main.Busemann.CesaroLimitCocycle
public import KPZErgodicity.Main.Busemann.FiniteStartOrder

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

local instance (T : ℝ) : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace

/-- The finite-start order `finite_start_increments_mono_provider` passes to the
window limit through `cesaro_weak_convergence`. -/
theorem cesaro_limit_window_slope_order
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (T : ℝ)
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (hreadout : ∀ R : Set.Iic T, AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
    (hkernel : Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout R)))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hweak : cesaro_weak_convergence P.1 BM D T U hreadout hkernel ν S)
    (l m : D) (hlm : (l : ℝ) ≤ m) (t : Set.Ici T) (x y : ℝ) (hxy : x ≤ y) :
    ∀ᵐ p ∂ν.map (extendedFutureRestriction D T),
      p.2 l ((t,x),(t,y)) ≤ p.2 m ((t,x),(t,y)) := by
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let : NeBot (cesaroSequenceFilter S T) := cesaroSequenceFilter_neBot S hS T
  let f : FiniteStartLawSpace HermiteSobolev.HDual D T → ℝ := fun p =>
    min 1 (max 0 (p.2 l ((t,x),(t,y)) - p.2 m ((t,x),(t,y))))
  have hfcont : Continuous f := by
    dsimp [f]
    fun_prop
  have hbound (p) : 0 ≤ f p ∧ f p ≤ 1 :=
    ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  let F : BoundedContinuousFunction (FiniteStartLawSpace HermiteSobolev.HDual D T) ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨f, hfcont⟩ 1 (by
      intro x y
      rw [Real.dist_eq, abs_le]
      have hx := hbound x
      have hy := hbound y
      change -1 ≤ f x - f y ∧ f x - f y ≤ 1
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
  -- Apply finite-start monotonicity on the common product sample.
  have hzero (R : Set.Iic T) : ∀ᵐ p ∂finiteStartLaw P.1 BM D T U R (hreadout R), f p = 0 := by
    rw [finiteStartLaw, Measure.mapₗ_apply_of_measurable (hreadout R).measurable_mk]
    apply (ae_map_iff (hreadout R).measurable_mk.aemeasurable
      (isClosed_singleton.preimage hfcont).measurableSet).2
    by_cases hl : l = m
    · subst m
      filter_upwards [(hreadout R).ae_eq_mk] with p hp
      rw [← hp]
      simp [f]
    by_cases hx : x = y
    · subst y
      filter_upwards [(hreadout R).ae_eq_mk] with p hp
      rw [← hp]
      simp [f, finiteStartLawReadout, finiteStartIncrements]
    have hlt : (l : ℝ) < m := lt_of_le_of_ne hlm (fun h => hl (Subtype.ext h))
    have horder := finite_start_increments_mono_provider P.1 W hW Z hZ BM hBM R.1 m l hlt
    filter_upwards [(hreadout R).ae_eq_mk, horder, hU R.1 m, hU R.1 l] with p hp ho hu hv
    rw [← hp]
    have h := ho (U (R.1, m) p) (U (R.1, l) p) hu hv x y t.1
      (lt_of_le_of_ne hxy hx) (R.2.trans t.2)
    have h' : finiteStartIncrements R.1 T R.2 (U (R.1, l) p) ((t,x),(t,y)) ≤
        finiteStartIncrements R.1 T R.2 (U (R.1, m) p) ((t,x),(t,y)) := by
      simpa only [finiteStartIncrements, ContinuousMap.coe_mk] using h
    change min 1 (max 0 (finiteStartIncrements R.1 T R.2 (U (R.1, l) p) ((t,x),(t,y)) -
      finiteStartIncrements R.1 T R.2 (U (R.1, m) p) ((t,x),(t,y)))) = 0
    rw [max_eq_left (sub_nonpos.mpr h')]
    norm_num
  -- Bind the zero events through the Cesàro kernel.
  have hces (R : Set.Iio T) : ∀ᵐ p ∂finiteStartCesaroLaw P.1 BM D T U hreadout hkernel R, f p = 0 := by
    rw [ae_iff]
    have hbad : MeasurableSet {p | ¬ f p = 0} := (isClosed_singleton.preimage hfcont).measurableSet.compl
    rw [finiteStartCesaroLaw, Measure.smul_apply, Measure.bind_apply hbad
      (finiteStartLawKernel P.1 BM D T U hreadout hkernel).aemeasurable]
    have hz : ∀ Q : Set.Iic T, finiteStartLawKernel P.1 BM D T U hreadout hkernel Q
        {p | ¬ f p = 0} = 0 := fun Q => ae_iff.mp (hzero Q)
    simp only [hz, lintegral_zero, smul_zero]
  have hc (R : Set.Iio T) : ∫ p, F p ∂finiteStartCesaroLaw P.1 BM D T U hreadout hkernel R = 0 :=
    integral_eq_zero_of_ae (hces R)
  -- Weak convergence and nonnegativity yield the limiting order.
  have hl := (hweak F).2.2
  have hlzero : Tendsto (fun R : Set.Iio T => ∫ p, F p ∂finiteStartCesaroLaw P.1 BM D T U hreadout hkernel R)
      (cesaroSequenceFilter S T) (𝓝 0) := by
    simp_rw [hc]
    exact tendsto_const_nhds
  have hi : ∫ p, F p ∂ν.map (extendedFutureRestriction D T) = 0 := tendsto_nhds_unique hl hlzero
  have hae : ∀ᵐ p ∂ν.map (extendedFutureRestriction D T), F p = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun p => (hbound p).1) (hweak F).1).1 hi
  filter_upwards [hae] with p hp
  change min 1 (max 0 (p.2 l ((t,x),(t,y)) - p.2 m ((t,x),(t,y)))) = 0 at hp
  have hz : max 0 (p.2 l ((t,x),(t,y)) - p.2 m ((t,x),(t,y))) = 0 := by
    rcases min_choice (1 : ℝ) (max 0 (p.2 l ((t,x),(t,y)) - p.2 m ((t,x),(t,y)))) with h | h
    · rw [h] at hp
      norm_num at hp
    · rw [h] at hp
      exact hp
  exact sub_nonpos.mp ((le_max_right _ _).trans (le_of_eq hz))

/-- Restriction of `cesaro_limit_window_slope_order` gives the fixed spatial order. -/
theorem cesaro_limit_slope_order_fixed
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D]
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (hreadout : ∀ T (R : Set.Iic T), AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
    (hkernel : ∀ T, Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout T R)))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hweak : ∀ T, cesaro_weak_convergence P.1 BM D T U (hreadout T) (hkernel T) ν S)
    (l m : D) (hlm : (l : ℝ) ≤ m) (t x y : ℝ) (hxy : x ≤ y) :
    ∀ᵐ p ∂ν, extendedBusemann p l ((t,x),(t,y)) ≤
      extendedBusemann p m ((t,x),(t,y)) := by
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  -- Pull the closed order event back from the window beginning at t.
  have hc : Continuous (extendedFutureRestriction (Ω := HermiteSobolev.HDual) D t) := by
    apply continuous_fst.prodMk
    apply continuous_pi
    intro l
    let g : C(BrownianFuturePoint t × BrownianFuturePoint t, (ℝ × ℝ) × (ℝ × ℝ)) :=
      ⟨fun q => ((q.1.1.1, q.1.2), (q.2.1.1, q.2.2)), by fun_prop⟩
    change Continuous (fun p : ExtendedSpace HermiteSobolev.HDual D => (p.2 l).comp g)
    exact (ContinuousMap.continuous_precomp g).comp ((continuous_apply l).comp continuous_snd)
  have hevent : MeasurableSet {p : FiniteStartLawSpace HermiteSobolev.HDual D t |
      p.2 l ((⟨t, le_rfl⟩,x),(⟨t, le_rfl⟩,y)) ≤
        p.2 m ((⟨t, le_rfl⟩,x),(⟨t, le_rfl⟩,y))} := by
    apply (isClosed_le ?_ ?_).measurableSet <;> fun_prop
  exact (ae_map_iff hc.measurable.aemeasurable hevent).1
    (cesaro_limit_window_slope_order ι P W hW Z hZ BM hBM D t U hU
      (hreadout t) (hkernel t) ν S hS (hweak t) l m hlm ⟨t, le_rfl⟩ x y hxy)

/-- Completion preserves the fixed order of `cesaro_limit_slope_order_fixed`. -/
theorem cesaro_limit_slope_order_fixed_completed
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D]
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (hreadout : ∀ T (R : Set.Iic T), AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
    (hkernel : ∀ T, Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout T R)))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hweak : ∀ T, cesaro_weak_convergence P.1 BM D T U (hreadout T) (hkernel T) ν S)
    (l m : D) (hlm : (l : ℝ) ≤ m) (t x y : ℝ) (hxy : x ≤ y) :
    ∀ᵐ p ∂extendedProbability ν, extendedBusemann p l ((t,x),(t,y)) ≤
      extendedBusemann p m ((t,x),(t,y)) := by
  -- Completion preserves the almost-everywhere filter.
  change ∀ᵐ p ∂ν.completion, _
  rw [Measure.ae_completion]
  exact cesaro_limit_slope_order_fixed ι P W hW Z hZ BM hBM D U hU hreadout hkernel ν S hS hweak l m hlm t x y hxy

/-- One event gives the spatial order for all dense slopes and real coordinates,
by `cesaro_limit_slope_order_fixed` and continuity. -/
theorem cesaro_limit_slope_order_ae
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D]
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (hreadout : ∀ T (R : Set.Iic T), AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
    (hkernel : ∀ T, Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout T R)))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hweak : ∀ T, cesaro_weak_convergence P.1 BM D T U (hreadout T) (hkernel T) ν S)
    : ∀ᵐ p ∂ν, ∀ (l m : D), (l : ℝ) ≤ m → ∀ t x y : ℝ, x ≤ y →
      extendedBusemann p l ((t,x),(t,y)) ≤ extendedBusemann p m ((t,x),(t,y)) := by
  -- Intersect the countable rational grid, using a nonnegative displacement.
  have hgrid : ∀ᵐ p ∂ν, ∀ (l m : D), (l : ℝ) ≤ m → ∀ t x d : ℚ,
      extendedBusemann p l (((t : ℝ),(x : ℝ)),((t : ℝ),(x : ℝ) + max 0 (d : ℝ))) ≤
      extendedBusemann p m (((t : ℝ),(x : ℝ)),((t : ℝ),(x : ℝ) + max 0 (d : ℝ))) := by
    simp only [ae_all_iff]
    intro l m hlm t x d
    exact cesaro_limit_slope_order_fixed ι P W hW Z hZ BM hBM D U hU hreadout hkernel ν S hS hweak
      l m hlm t x (x + max 0 (d : ℝ)) (le_add_of_nonneg_right (le_max_left _ _))
  filter_upwards [hgrid] with p hp
  intro l m hlm t x y hxy
  -- The order set is closed; density extends the grid to real displacements.
  let cast : ℚ × ℚ × ℚ → ℝ × ℝ × ℝ := fun q => (q.1, q.2.1, q.2.2)
  have hd : DenseRange cast := Rat.denseRange_cast.prodMap (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
  have hc₁ : Continuous (fun q : ℝ × ℝ × ℝ =>
      extendedBusemann p l ((q.1,q.2.1),(q.1,q.2.1 + max 0 q.2.2))) := by
    change Continuous (fun q : ℝ × ℝ × ℝ => (p.2 l) ((q.1,q.2.1),(q.1,q.2.1 + max 0 q.2.2)))
    fun_prop
  have hc₂ : Continuous (fun q : ℝ × ℝ × ℝ =>
      extendedBusemann p m ((q.1,q.2.1),(q.1,q.2.1 + max 0 q.2.2))) := by
    change Continuous (fun q : ℝ × ℝ × ℝ => (p.2 m) ((q.1,q.2.1),(q.1,q.2.1 + max 0 q.2.2)))
    fun_prop
  have hh := hd.induction_on (p := fun q =>
      extendedBusemann p l ((q.1,q.2.1),(q.1,q.2.1 + max 0 q.2.2)) ≤
      extendedBusemann p m ((q.1,q.2.1),(q.1,q.2.1 + max 0 q.2.2)))
      (t,x,y-x) (isClosed_le hc₁ hc₂) (fun q => hp l m hlm q.1 q.2.1 q.2.2)
  simpa only [max_eq_right (sub_nonneg.mpr hxy), add_sub_cancel] using hh

/-- Completion preserves the common event in `cesaro_limit_slope_order_ae`. -/
theorem cesaro_limit_slope_order_completed_ae
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D]
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (hreadout : ∀ T (R : Set.Iic T), AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
    (hkernel : ∀ T, Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout T R)))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hweak : ∀ T, cesaro_weak_convergence P.1 BM D T U (hreadout T) (hkernel T) ν S)
    : ∀ᵐ p ∂extendedProbability ν, ∀ (l m : D), (l : ℝ) ≤ m → ∀ t x y : ℝ, x ≤ y →
      extendedBusemann p l ((t,x),(t,y)) ≤ extendedBusemann p m ((t,x),(t,y)) := by
  -- Completion has the same almost-everywhere filter.
  change ∀ᵐ p ∂ν.completion, _
  rw [Measure.ae_completion]
  exact cesaro_limit_slope_order_ae ι P W hW Z hZ BM hBM D U hU hreadout hkernel ν S hS hweak

end KPZErgodicity
end
