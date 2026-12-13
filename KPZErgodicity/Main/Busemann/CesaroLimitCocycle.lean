module

public import KPZErgodicity.Main.Busemann.CesaroLimitMarginals

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

local instance (T : ℝ) : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace

/-- Each literal finite-start increment is additive, by the definition of
`finiteStartIncrements` (the finite-start law in `lm:tight`). -/
theorem finiteStartIncrements_cocycle (S T : ℝ) (hST : S ≤ T)
    (u : BrownianStartSolution) (a b c : BrownianFuturePoint T) :
    finiteStartIncrements S T hST u (a, b) +
      finiteStartIncrements S T hST u (b, c) = finiteStartIncrements S T hST u (a, c) := by
  -- Cancel the common logarithms at the middle endpoint.
  simp only [finiteStartIncrements, ContinuousMap.coe_mk]
  ring


/-- The actual weak limit obeys the additive identity at fixed points in a
future window, by `cesaro_weak_convergence` and the finite-start law (`eq:weaklim`). -/
theorem cesaro_limit_window_cocycle
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (D : Set ℝ) [Countable D] (T : ℝ)
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hreadout : ∀ R : Set.Iic T, AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
    (hkernel : Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout R)))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hweak : cesaro_weak_convergence P.1 BM D T U hreadout hkernel ν S)
    (lam : D) (a b c : BrownianFuturePoint T) :
    ∀ᵐ p ∂ν.map (extendedFutureRestriction D T),
      p.2 lam (a, b) + p.2 lam (b, c) = p.2 lam (a, c) := by
  classical
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  let : NeBot (cesaroSequenceFilter S T) := cesaroSequenceFilter_neBot S hS T
  let f : FiniteStartLawSpace HermiteSobolev.HDual D T → ℝ := fun p =>
    min 1 |p.2 lam (a, b) + p.2 lam (b, c) - p.2 lam (a, c)|
  have hfcont : Continuous f := by
    dsimp [f]
    fun_prop
  have hbound (p) : 0 ≤ f p ∧ f p ≤ 1 := by
    exact ⟨le_min (by norm_num) (abs_nonneg _), min_le_left _ _⟩
  let F : BoundedContinuousFunction (FiniteStartLawSpace HermiteSobolev.HDual D T) ℝ :=
    BoundedContinuousFunction.mkOfBound ⟨f, hfcont⟩ 1 (by
      intro x y
      rw [Real.dist_eq, abs_le]
      have hx := hbound x
      have hy := hbound y
      change -1 ≤ f x - f y ∧ f x - f y ≤ 1
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2])
  -- The measurable representative agrees almost everywhere with the literal readout.
  have hzero (R : Set.Iic T) : ∀ᵐ p ∂finiteStartLaw P.1 BM D T U R (hreadout R), f p = 0 := by
    rw [finiteStartLaw, Measure.mapₗ_apply_of_measurable (hreadout R).measurable_mk]
    apply (ae_map_iff (hreadout R).measurable_mk.aemeasurable
      (isClosed_singleton.preimage hfcont).measurableSet).2
    filter_upwards [(hreadout R).ae_eq_mk] with p hp
    rw [← hp]
    dsimp [f, finiteStartLawReadout]
    have hadd := finiteStartIncrements_cocycle R.1 T R.2 (U (R.1, lam) p) a b c
    change min 1 |finiteStartIncrements R.1 T R.2 (U (R.1, lam) p) (a, b) +
      finiteStartIncrements R.1 T R.2 (U (R.1, lam) p) (b, c) -
      finiteStartIncrements R.1 T R.2 (U (R.1, lam) p) (a, c)| = 0
    rw [hadd]
    simp only [sub_self, abs_zero, min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
  -- The kernel assigns zero mass to the residual event at every start.
  have hces (R : Set.Iio T) : ∀ᵐ p ∂finiteStartCesaroLaw P.1 BM D T U hreadout hkernel R, f p = 0 := by
    rw [ae_iff]
    have hbad : MeasurableSet {p | ¬ f p = 0} := (isClosed_singleton.preimage hfcont).measurableSet.compl
    rw [finiteStartCesaroLaw, Measure.smul_apply, Measure.bind_apply
      hbad
      (finiteStartLawKernel P.1 BM D T U hreadout hkernel).aemeasurable]
    have hz : ∀ Q : Set.Iic T, finiteStartLawKernel P.1 BM D T U hreadout hkernel Q
        {p | ¬ f p = 0} = 0 := by
      intro Q
      exact (ae_iff.mp (hzero Q))
    simp only [hz, lintegral_zero, smul_zero]
  have hc (R : Set.Iio T) : ∫ p, F p ∂finiteStartCesaroLaw P.1 BM D T U hreadout hkernel R = 0 := by
    apply integral_eq_zero_of_ae
    exact hces R
  -- Uniqueness of the weak limit gives zero integral for the bounded test.
  have hl := (hweak F).2.2
  have hlzero : Tendsto (fun R : Set.Iio T => ∫ p, F p ∂finiteStartCesaroLaw P.1 BM D T U hreadout hkernel R)
      (cesaroSequenceFilter S T) (𝓝 0) := by
    simp_rw [hc]
    exact tendsto_const_nhds
  have hi : ∫ p, F p ∂ν.map (extendedFutureRestriction D T) = 0 := tendsto_nhds_unique hl hlzero
  -- Nonnegativity converts the zero integral into the pointwise identity.
  have hae : ∀ᵐ p ∂ν.map (extendedFutureRestriction D T), F p = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun p => (hbound p).1) (hweak F).1).1 hi
  filter_upwards [hae] with p hp
  change min 1 |p.2 lam (a, b) + p.2 lam (b, c) - p.2 lam (a, c)| = 0 at hp
  have : |p.2 lam (a, b) + p.2 lam (b, c) - p.2 lam (a, c)| = 0 := by
    rcases min_choice (1 : ℝ) |p.2 lam (a, b) + p.2 lam (b, c) - p.2 lam (a, c)| with h | h
    · rw [h] at hp
      norm_num at hp
    · rw [h] at hp
      exact hp
  exact sub_eq_zero.mp (abs_eq_zero.mp this)


/-- Restriction of the weak limit yields the literal fixed-triple identity on
extended space, using `cesaro_limit_window_cocycle` (`eq:weaklim`). -/
theorem cesaro_limit_cocycle_fixed
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (D : Set ℝ) [Countable D]
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hreadout : ∀ T (R : Set.Iic T), AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
    (hkernel : ∀ T, Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout T R)))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hweak : ∀ T, cesaro_weak_convergence P.1 BM D T U (hreadout T) (hkernel T) ν S)
    (lam : D) (a b c : ℝ × ℝ) :
    ∀ᵐ p ∂ν, extendedBusemann p lam (a, b) + extendedBusemann p lam (b, c) =
      extendedBusemann p lam (a, c) := by
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  -- Select a window containing all three given endpoints.
  let T := min a.1 (min b.1 c.1)
  let aa : BrownianFuturePoint T := (⟨a.1, min_le_left _ _⟩, a.2)
  let bb : BrownianFuturePoint T := (⟨b.1, (min_le_right _ _).trans (min_le_left _ _)⟩, b.2)
  let cc : BrownianFuturePoint T := (⟨c.1, (min_le_right _ _).trans (min_le_right _ _)⟩, c.2)
  have hc : Continuous (extendedFutureRestriction (Ω := HermiteSobolev.HDual) D T) := by
    apply continuous_fst.prodMk
    apply continuous_pi
    intro l
    let g : C(BrownianFuturePoint T × BrownianFuturePoint T, (ℝ × ℝ) × (ℝ × ℝ)) :=
      ⟨fun q => ((q.1.1.1, q.1.2), (q.2.1.1, q.2.2)), by fun_prop⟩
    change Continuous (fun p : ExtendedSpace HermiteSobolev.HDual D => (p.2 l).comp g)
    exact (ContinuousMap.continuous_precomp g).comp ((continuous_apply l).comp continuous_snd)
  have hevent : MeasurableSet {p : FiniteStartLawSpace HermiteSobolev.HDual D T |
      p.2 lam (aa, bb) + p.2 lam (bb, cc) = p.2 lam (aa, cc)} := by
    apply (isClosed_eq ?_ ?_).measurableSet <;> fun_prop
  -- Pull the almost-everywhere identity back through the continuous restriction.
  have h := (ae_map_iff hc.measurable.aemeasurable hevent).1
    (cesaro_limit_window_cocycle ι P BM D T U (hreadout T) (hkernel T) ν S hS (hweak T) lam aa bb cc)
  exact h


/-- The actual limit has one common cocycle event on every dense slope, with
zero diagonal and antisymmetry, by `cesaro_limit_cocycle_fixed` and continuity
(`eq:weaklim`). -/
theorem cesaro_limit_cocycle_ae
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (D : Set ℝ) [Countable D]
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hreadout : ∀ T (R : Set.Iic T), AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
    (hkernel : ∀ T, Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout T R)))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hweak : ∀ T, cesaro_weak_convergence P.1 BM D T U (hreadout T) (hkernel T) ν S) :
    ∀ᵐ p ∂ν, ∀ lam : D,
      (∀ a b c : ℝ × ℝ, extendedBusemann p lam (a,b) + extendedBusemann p lam (b,c) =
        extendedBusemann p lam (a,c)) ∧
      (∀ a : ℝ × ℝ, extendedBusemann p lam (a,a) = 0) ∧
      (∀ a b : ℝ × ℝ, extendedBusemann p lam (a,b) = -extendedBusemann p lam (b,a)) := by
  -- Intersect the fixed-triple events over the countable rational grid and slopes.
  have hgrid : ∀ᵐ p ∂ν, ∀ (lam : D) (a b c : ℚ × ℚ),
      extendedBusemann p lam (((a.1 : ℝ), a.2), ((b.1 : ℝ), b.2)) +
      extendedBusemann p lam (((b.1 : ℝ), b.2), ((c.1 : ℝ), c.2)) =
      extendedBusemann p lam (((a.1 : ℝ), a.2), ((c.1 : ℝ), c.2)) := by
    simp only [ae_all_iff]
    intro lam a b c
    exact cesaro_limit_cocycle_fixed ι P BM D U hreadout hkernel ν S hS hweak lam _ _ _
  filter_upwards [hgrid] with p hp
  intro lam
  -- The equality set is closed and contains the dense rational triples.
  let cast : (ℚ × ℚ) × (ℚ × ℚ) × (ℚ × ℚ) → (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) :=
    fun q => (((q.1.1 : ℝ), q.1.2), ((q.2.1.1 : ℝ), q.2.1.2),
      ((q.2.2.1 : ℝ), q.2.2.2))
  have hd : DenseRange cast := (Rat.denseRange_cast.prodMap Rat.denseRange_cast).prodMap
    ((Rat.denseRange_cast.prodMap Rat.denseRange_cast).prodMap
      (Rat.denseRange_cast.prodMap Rat.denseRange_cast))
  have hc₁ : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
      extendedBusemann p lam (q.1,q.2.1) + extendedBusemann p lam (q.2.1,q.2.2)) := by
    change Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => (p.2 lam) (q.1,q.2.1) + (p.2 lam) (q.2.1,q.2.2))
    fun_prop
  have hc₂ : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) =>
      extendedBusemann p lam (q.1,q.2.2)) := by
    change Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ) => (p.2 lam) (q.1,q.2.2))
    fun_prop
  have he := hd.equalizer hc₁ hc₂ (funext (fun q => hp lam q.1 q.2.1 q.2.2))
  have hadd (a b c : ℝ × ℝ) : extendedBusemann p lam (a,b) + extendedBusemann p lam (b,c) =
      extendedBusemann p lam (a,c) := congr_fun he (a,b,c)
  -- The diagonal and reverse identities follow algebraically from additivity.
  refine ⟨hadd, ?_, ?_⟩
  · intro a
    have h := hadd a a a
    linarith
  · intro a b
    have h := hadd a b a
    have hz := hadd a a a
    linarith

/-- Completion preserves the common cocycle event from
`cesaro_limit_cocycle_ae` (`eq:weaklim`). -/
theorem cesaro_limit_cocycle_completed_ae
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (D : Set ℝ) [Countable D]
    (U : BrownianStartFamily HermiteSobolev.HDual)
    (hreadout : ∀ T (R : Set.Iic T), AEMeasurable (finiteStartLawReadout D T U R) (P.1.prod BM))
    (hkernel : ∀ T, Measurable (fun R => finiteStartLaw P.1 BM D T U R (hreadout T R)))
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D)) [IsProbabilityMeasure ν]
    (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hweak : ∀ T, cesaro_weak_convergence P.1 BM D T U (hreadout T) (hkernel T) ν S) :
    ∀ᵐ p ∂extendedProbability ν, ∀ lam : D,
      (∀ a b c : ℝ × ℝ, extendedBusemann p lam (a,b) + extendedBusemann p lam (b,c) =
        extendedBusemann p lam (a,c)) ∧
      (∀ a : ℝ × ℝ, extendedBusemann p lam (a,a) = 0) ∧
      (∀ a b : ℝ × ℝ, extendedBusemann p lam (a,b) = -extendedBusemann p lam (b,a)) := by
  -- Completion leaves the almost-everywhere filter unchanged.
  change ∀ᵐ p ∂ν.completion, _
  rw [Measure.ae_completion]
  exact cesaro_limit_cocycle_ae ι P BM D U hreadout hkernel ν S hS hweak

end KPZErgodicity
end
