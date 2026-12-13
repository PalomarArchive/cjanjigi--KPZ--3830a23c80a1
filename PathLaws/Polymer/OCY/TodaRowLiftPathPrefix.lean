module

public import PathLaws.Polymer.OCY.TodaRowLiftContainment

@[expose] public section

/-! # Restriction of finite-start Toda row-lift paths -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PathLaws.Polymer.OCY

open RowLiftAux

/-- The joint path restricts pointwise to the old driver arcs, using prefix
coherence from `exists_toda_row_lift_path` and the pinned `scalarArc`. -/
theorem toda_row_lift_joint_path_prefix_apply (n : ℕ) (s q : ℝ≥0)
    (z : TodaState (n + 1) × TodaState n)
    (input : InputPaths n × C(ℝ≥0, ℝ)) (u : Iic s) :
    let A := fun t : ℝ≥0 => C(Iic t, EuclideanSpace ℝ (Fin (n + 1)))
    let S := fun (t : ℝ≥0) (y : TodaState n) (v : InputPaths n) =>
      (⟨fun r => WithLp.toLp 2 (fun i => y i + v i (0 + r.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ : A t)
    let F := Classical.choose (exists_toda_row_lift_path n)
    let pre : C(Iic s, Iic (s + q)) :=
      ⟨fun r => ⟨r.1, r.2.trans (show s ≤ s + q from le_self_add)⟩,
        continuous_subtype_val.subtype_mk _⟩
    (F (s + q) z.1 (S (s + q) z.2 input.1) (scalarArc 0 (s + q) input.2) (pre u),
      fun i => S (s + q) z.2 input.1 (pre u) i) =
    (F s z.1 (S s z.2 input.1) (scalarArc 0 s input.2) u,
      fun i => S s z.2 input.1 u i) := by
  intro A S F pre
  -- Both old arcs are literal restrictions with the same origin.
  have hp : (S (s + q) z.2 input.1).comp pre = S s z.2 input.1 := by
    ext r
    rfl
  have hw : (scalarArc 0 (s + q) input.2).comp pre = scalarArc 0 s input.2 := by
    ext r
    rfl
  -- Apply coherence to the upper row and retain the lower coordinate.
  have hc := ((Classical.choose_spec (exists_toda_row_lift_path n)).2.2.2.2
    s q z.1 (S (s + q) z.2 input.1) (scalarArc 0 (s + q) input.2)).1
  rw [hp, hw] at hc
  exact Prod.ext (congrArg (fun f : C(Iic s, TodaState (n + 1)) => f u) hc) rfl

/-- The finite-start laws from `exists_finite_start_toda_row_lift_transition`
are consistent under restriction of the full joint path. -/
theorem exists_finite_start_toda_row_lift_path_prefix (n : ℕ) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let A := fun t : ℝ≥0 => C(Iic t, EuclideanSpace ℝ (Fin (n + 1)))
    let B := fun t : ℝ≥0 => C(Iic t, ℝ)
    let F := Classical.choose (exists_toda_row_lift_path n)
    ∃ ψ : V → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ y, whittaker_value n y (ψ y)) ∧
      ∀ W : ProbabilityMeasure C(ℝ≥0, ℝ),
        IsBrownianReal (fun u w => w u) W.toMeasure →
        let R := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
          Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
            Real.exp ((y i.succ + v i.succ r.toNNReal) -
              (y i.castSucc + v i.castSucc r.toNNReal)))) *
            ψ (fun i => y i + v i t) / ψ y
        (∀ (y : V) (t : ℝ≥0),
          (∀ v : InputPaths n,
            Integrable (fun u : Iic t => ∑ i : Fin n,
              Real.exp ((y i.succ + v i.succ u.1) -
                (y i.castSucc + v i.castSucc u.1))) (occupationTimeMeasure t) ∧
            IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
              Real.exp ((y i.succ + v i.succ r.toNNReal) -
                (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
          (∀ v, 0 < R t y v) ∧ Integrable (R t y) (brownianInputLaw n W) ∧
          (∫ v, R t y v ∂brownianInputLaw n W) = 1) ∧
        ∃ K : ℝ≥0 → Kernel V V, is_conservative_transition_semigroup n K ∧
          (∀ t y, K t y = ((brownianInputLaw n W).withDensity
            (fun v => ENNReal.ofReal (R t y v))).map (fun v => fun i => y i + v i t)) ∧
          let Q := fun t y => (brownianInputLaw n W).withDensity
            (fun v => ENNReal.ofReal (R t y v))
          let S := fun (s t : ℝ≥0) (y : V) (v : InputPaths n) =>
            (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (s + u.1)),
              (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
                (continuous_pi fun i => continuous_const.add
                  ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ : A t)
          let e := fun (t : ℝ≥0) (p : A t) => fun i => p ⟨t, le_rfl⟩ i
          let μ := fun t => W.toMeasure.map (scalarArc 0 t)
          let M := fun (t : ℝ≥0) (z : U × V) => (Q t z.2).prod W.toMeasure
          let T := fun (t : ℝ≥0) (z : U × V) (input : InputPaths n × C(ℝ≥0, ℝ)) =>
            (F t z.1 (S 0 t z.2 input.1) (scalarArc 0 t input.2) ⟨t, le_rfl⟩,
              e t (S 0 t z.2 input.1))
          ∃ L : (t : ℝ≥0) → Kernel V (A t),
            (∀ t, IsMarkovKernel (L t)) ∧
            (∀ t y, L t y = (Q t y).map (S 0 t y)) ∧
            (∀ t y, (L t y).map (e t) = K t y) ∧
            ∃ P : ℝ≥0 → Kernel (U × V) (U × V),
              (∀ t, IsMarkovKernel (P t)) ∧ P 0 = Kernel.id ∧
              (∀ s q, P (s + q) = Kernel.comp (P q) (P s)) ∧
              (∀ t z, P t z = ((L t z.2).prod (μ t)).map
                (fun pw => (F t z.1 pw.1 pw.2 ⟨t, le_rfl⟩, e t pw.1))) ∧
              (∀ t z, (M t z).map (T t z) = P t z ∧ (P t z).map Prod.snd = K t z.2) ∧
              (∀ (s q : ℝ≥0) (z : U × V),
                let O := fun input : InputPaths n × C(ℝ≥0, ℝ) =>
                  (S 0 s z.2 input.1, scalarArc 0 s input.2)
                let I := fun input : InputPaths n × C(ℝ≥0, ℝ) =>
                  (S s q z.2 input.1, scalarArc s q input.2)
                let Z := fun o : A s × B s => (F s z.1 o.1 o.2 ⟨s, le_rfl⟩, e s o.1)
                ∃ D : Kernel (A s × B s) (A q × B q), IsMarkovKernel D ∧
                  (∀ o, D o = (L q (e s o.1)).prod (μ q)) ∧
                  (M (s + q) z).map (fun input => (O input, I input)) = ((M s z).map O) ⊗ₘ D ∧
                  (M (s + q) z).map O = (M s z).map O ∧
                  (∀ input : InputPaths n × C(ℝ≥0, ℝ),
                    (F (s + q) z.1 (S 0 (s + q) z.2 input.1) (scalarArc 0 (s + q) input.2)
                      ⟨s, (show s ≤ s + q from le_self_add)⟩,
                    fun i => S 0 (s + q) z.2 input.1
                      ⟨s, (show s ≤ s + q from le_self_add)⟩ i) = Z (O input)) ∧
                  ∃ hZ : Measurable Z,
                    (M (s + q) z).map (fun input => (O input, T (s + q) z input)) =
                      ((M s z).map O) ⊗ₘ ((P q).comap Z hZ)) ∧
              let X := fun (t : ℝ≥0) (z : U × V)
                  (a : InputPaths n × C(ℝ≥0, ℝ)) =>
                (⟨fun u => (F t z.1 (S 0 t z.2 a.1) (scalarArc 0 t a.2) u,
                    fun i => S 0 t z.2 a.1 u i),
                  (toda_row_lift_joint_path_continuous n t).comp
                    ((continuous_const : Continuous (fun _ : Iic t => (z, a))).prodMk continuous_id)⟩ : C(Iic t, U × V))
              ∀ (s q : ℝ≥0) (z : U × V),
                let pre : C(Iic s, Iic (s + q)) :=
                  ⟨fun u => ⟨u.1, u.2.trans (show s ≤ s + q from le_self_add)⟩,
                    continuous_subtype_val.subtype_mk _⟩
                (M (s + q) z).map (fun a => (X (s + q) z a).comp pre) =
                  (M s z).map (X s z) ∧
                IsProbabilityMeasure ((M (s + q) z).map (fun a => (X (s + q) z a).comp pre)) ∧
                IsProbabilityMeasure ((M s z).map (X s z)) ∧
                ((M s z).map (X s z)).map (fun p => p ⟨s, le_rfl⟩) = P s z := by
  classical
  intro U V A B F
  obtain ⟨ψ, hψsmooth, hψ, htransition⟩ := exists_finite_start_toda_row_lift_transition n
  refine ⟨ψ, hψsmooth, hψ, ?_⟩
  intro W hW R
  obtain ⟨hR, K, hKsem, hK, hrest⟩ := htransition W hW
  refine ⟨hR, K, hKsem, hK, ?_⟩
  intro Q S e μ M T
  obtain ⟨L, hL, hLS, hLe, P, hP, hPzero, hPcomp, hPform, hterm, hrestart⟩ := hrest
  refine ⟨L, hL, hLS, hLe, P, hP, hPzero, hPcomp,
    hPform, hterm, hrestart, ?_⟩
  intro X s q z pre
  let O := fun a : InputPaths n × C(ℝ≥0, ℝ) =>
    (S 0 s z.2 a.1, scalarArc 0 s a.2)
  let G := fun o : A s × B s =>
    (⟨fun u => (F s z.1 o.1 o.2 u, fun i => o.1 u i),
      (F s z.1 o.1 o.2).continuous.prodMk
        (continuous_pi fun i =>
          (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).comp o.1.continuous)⟩ :
      C(Iic s, U × V))
  -- The past arc and its lifted path are measurable observations.
  have hO : Measurable O := by
    apply Measurable.prodMk
    · apply ContinuousMap.measurable_iff_eval.2
      intro u
      apply (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp
      exact Measurable.of_eval fun i => measurable_const.add
        ((ContinuousMap.measurable_eval (0 + u.1)).comp (measurable_pi_apply i |>.comp measurable_fst))
    · exact (measurable_scalarArc 0 s).comp measurable_snd
  have hG : Measurable G := by
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    apply Measurable.prodMk
    · exact (continuous_eval_const u).measurable.comp
        (((Classical.choose_spec (exists_toda_row_lift_path n)).1 s).measurable.comp
          (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
    · apply Measurable.of_eval
      intro i
      exact (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).measurable.comp
        ((ContinuousMap.measurable_eval u).comp measurable_fst)
  have hX (t : ℝ≥0) : Measurable (X t z) := by
    apply Continuous.measurable
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (toda_row_lift_joint_path_continuous n t).comp
      ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
  have hpre : Measurable (fun p : C(Iic (s + q), U × V) => p.comp pre) :=
    (ContinuousMap.continuous_precomp pre).measurable
  -- Prefix coherence turns the long joint path into a function of the old arcs.
  have hlong : (fun a => (X (s + q) z a).comp pre) = G ∘ O := by
    funext a
    apply ContinuousMap.ext
    intro u
    exact toda_row_lift_joint_path_prefix_apply n s q z a u
  have hshort : X s z = G ∘ O := by
    funext a
    rfl
  obtain ⟨_, _, _, _, hpast, _⟩ := hrestart s q z
  -- Map the accepted old-arc equality through the measurable lift.
  have hlaw : (M (s + q) z).map (fun a => (X (s + q) z a).comp pre) =
      (M s z).map (X s z) := by
    rw [hlong, hshort, ← Measure.map_map hG hO, ← Measure.map_map hG hO, hpast]
  -- Terminal evaluation recovers the given transition kernel and its total mass.
  have hT (t : ℝ≥0) : Measurable (T t z) := by
    exact (ContinuousMap.measurable_eval (⟨t, le_rfl⟩ : Iic t)).comp (hX t)
  have hprob (t : ℝ≥0) : IsProbabilityMeasure (M t z) := by
    have : IsMarkovKernel (P t) := hP t
    have : IsProbabilityMeasure ((M t z).map (T t z)) := by
      rw [(hterm t z).1]
      infer_instance
    exact Measure.isProbabilityMeasure_of_map (hT t).aemeasurable
  have : IsProbabilityMeasure (M s z) := hprob s
  have : IsProbabilityMeasure (M (s + q) z) := hprob (s + q)
  have hlongmeas := hpre.comp (hX (s + q))
  have hlongprob : IsProbabilityMeasure
      ((M (s + q) z).map (fun a => (X (s + q) z a).comp pre)) :=
    (Measure.isProbabilityMeasure_map_iff hlongmeas.aemeasurable).2 (hprob (s + q))
  refine ⟨hlaw, hlongprob, inferInstance, ?_⟩
  rw [Measure.map_map (ContinuousMap.measurable_eval ⟨s, le_rfl⟩) (hX s)]
  exact (hterm s z).1

end PathLaws.Polymer.OCY
