module

public import PathLaws.Polymer.OCY.TodaFiniteStartObservedHistory
public import PathLaws.Polymer.OCY.TodaRowLiftCompactStochastic
public import Mathlib.Probability.Kernel.WithDensity

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ContDiff

namespace PathLaws.Polymer.OCY

open RowLiftAux

/-- The mixed driver in `exists_toda_finite_start_observed_history` is a
Markov kernel with the literal lower Whittaker weight and independent scalar
Brownian input, as in O'Connell, Section 8. -/
theorem exists_toda_finite_start_driver_kernel (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) (t : ℝ≥0) :
    let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let R := fun (y : TodaState n) (v : InputPaths n) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)))) *
        ψ (fun i => y i + v i t) / ψ y
    (∀ (y : TodaState n) (v : InputPaths n), IntervalIntegrable (fun r : ℝ =>
      ∑ i : Fin n, Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    ∃ D : Kernel (TodaState (n + 1) × TodaState n)
        (InputPaths n × C(ℝ≥0, ℝ)), IsMarkovKernel D ∧
      (∀ z, D z = ((brownianInputLaw n W).withDensity
        (fun v => ENNReal.ofReal (R z.2 v))).prod W.toMeasure) ∧
      ∀ z (g : InputPaths n × C(ℝ≥0, ℝ) → ℝ≥0∞), Measurable g →
        ∫⁻ a, g a ∂D z = ∫⁻ v, ∫⁻ w, g (v, w) ∂W.toMeasure
          ∂((brownianInputLaw n W).withDensity (fun v => ENNReal.ofReal (R z.2 v))) := by
  classical
  intro ψ R
  -- Uniqueness identifies the chosen lower function with the restart witness.
  obtain ⟨φ, _, hφ, hrestart⟩ := exists_smooth_whittaker_doob_path_restart n
  have hψ : ∀ y, whittaker_value n y (ψ y) :=
    (Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh n)).2.1
  have heq : φ = ψ := funext fun y => (existsUnique_whittaker_value n y).unique (hφ y) (hψ y)
  subst φ
  have hcert := (hrestart W hW).1
  refine ⟨fun y v => (hcert y t).1 v |>.2, ?_⟩
  -- The established joint continuity makes the density a measurable kernel weight.
  have hR : Measurable (fun p : (TodaState (n + 1) × TodaState n) × InputPaths n =>
      ENNReal.ofReal (R p.1.2 p.2)) := by
    have hm : Measurable (fun p : (TodaState (n + 1) × TodaState n) × InputPaths n =>
        (p.1.2, (t, p.2))) :=
      measurable_fst.snd.prodMk (measurable_const.prodMk measurable_snd)
    have hh := (toda_row_lift_density_joint_continuous n ψ hψ).measurable.comp hm
    exact hh.ennreal_ofReal
  let Q : Kernel (TodaState (n + 1) × TodaState n) (InputPaths n) :=
    Kernel.withDensity (Kernel.const _ (brownianInputLaw n W))
      (fun z v => ENNReal.ofReal (R z.2 v))
  have hQ (z : TodaState (n + 1) × TodaState n) :
      Q z = (brownianInputLaw n W).withDensity (fun v => ENNReal.ofReal (R z.2 v)) := by
    rw [show Q = Kernel.withDensity (Kernel.const _ (brownianInputLaw n W)) _ from rfl,
      Kernel.withDensity_apply _ hR]
    rfl
  -- The shared-noise generator certifies the exact weighted probability law.
  have hprob (z : TodaState (n + 1) × TodaState n) : IsProbabilityMeasure (Q z) := by
    rw [hQ]
    exact (toda_row_lift_shared_noise_generator n ψ hψ W hW).1 t z.2
  have hmarkov : IsMarkovKernel Q := ⟨hprob⟩
  let : IsMarkovKernel Q := hmarkov
  let D := Q.prod (Kernel.const (TodaState (n + 1) × TodaState n) W.toMeasure)
  refine ⟨D, inferInstance, ?_, ?_⟩
  · intro z
    rw [show D = Q.prod (Kernel.const _ W.toMeasure) from rfl, Kernel.prod_apply, hQ]
    rfl
  · intro z g hg
    rw [show D = Q.prod (Kernel.const _ W.toMeasure) from rfl,
      Kernel.lintegral_prod _ _ _ hg, hQ]
    rfl

/-- The upper row path in `exists_toda_finite_start_observed_history` is
jointly measurable in its initial rows and both driving paths, as used in
O'Connell, Section 8. -/
theorem measurable_toda_finite_start_upper_path (n : ℕ) (t : ℝ≥0) :
    let F := Classical.choose (exists_toda_row_lift_path n)
    let S := fun (y : TodaState n) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    Measurable (fun p : (TodaState (n + 1) × TodaState n) ×
        (InputPaths n × C(ℝ≥0, ℝ)) =>
      F t p.1.1 (S p.1.2 p.2.1) (scalarArc 0 t p.2.2)) := by
  intro F S
  -- Evaluate the translated lower Brownian arc at each compact time.
  have hS : Measurable (fun p : TodaState n × InputPaths n => S p.1 p.2) := by
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    apply (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp
    exact Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_fst).add
      ((ContinuousMap.measurable_eval (0 + u.1)).comp
        ((measurable_pi_apply i).comp measurable_snd))
  -- Compose the accepted continuous row lift with both measurable arcs.
  have hF := (Classical.choose_spec (exists_toda_row_lift_path n)).1 t
  exact hF.measurable.comp (measurable_fst.fst.prodMk
    ((hS.comp (measurable_fst.snd.prodMk measurable_snd.fst)).prodMk
      ((measurable_scalarArc 0 t).comp measurable_snd.snd)))

/-- The literal normalized Brownian path law in
`exists_smooth_whittaker_doob_path_restart` starts at its prescribed row;
in particular its zero-duration terminal test is evaluated at that row. -/
theorem toda_doob_weighted_initial_and_zero_cylinder (N : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (ψ : TodaState N → ℝ) (hψ : ∀ x, whittaker_value N x (ψ x)) :
    let R := fun (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) =>
      Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
        Real.exp ((x i.succ + w i.succ s.toNNReal) -
          (x i.castSucc + w i.castSucc s.toNNReal)))) *
        ψ (fun i => x i + w i t) / ψ x
    let Q := fun t x => (brownianInputLaw N W).withDensity
      (fun w => ENNReal.ofReal (R t x w))
    ∀ (t : ℝ≥0) (x : TodaState N),
      (∀ w : InputPaths N, IntervalIntegrable (fun s : ℝ => ∑ i : Fin N,
        Real.exp ((x i.succ + w i.succ s.toNNReal) -
          (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
      IsProbabilityMeasure (Q t x) ∧
      (∀ᵐ w ∂Q t x, (fun i => x i + w i 0) = x) ∧
      (∀ (f : TodaState N → ℝ≥0∞) (g : InputPaths N → ℝ≥0∞), Measurable g →
        (∫⁻ w, f (fun i => x i + w i 0) * g w ∂Q t x) =
          f x * ∫⁻ w, g w ∂Q t x) ∧
      ∀ h : TodaState N → ℝ≥0∞, (∫⁻ w, h (fun i => x i + w i 0) ∂Q 0 x) = h x := by
  classical
  intro R Q
  -- Identify the supplied Whittaker function with the normalized restart witness.
  obtain ⟨φ, _, hφ, hrestart⟩ := exists_smooth_whittaker_doob_path_restart N
  have heq : φ = ψ := funext fun x => (existsUnique_whittaker_value N x).unique (hφ x) (hψ x)
  subst φ
  have hcert := (hrestart W hW).1
  have hprob (t : ℝ≥0) (x : TodaState N) : IsProbabilityMeasure (Q t x) := by
    exact (toda_row_lift_shared_noise_generator N ψ hψ W hW).1 t x
  -- Brownian pinning survives the change of measure by absolute continuity.
  have hzero : ∀ᵐ w ∂brownianInputLaw N W, ∀ i, w i 0 = 0 :=
    ae_all_iff.mpr fun i =>
      (measurePreserving_eval (fun _ : Fin (N + 1) => W.toMeasure) i).quasiMeasurePreserving.ae
        hW.eval_zero_ae_eq_zero
  have hstart (t : ℝ≥0) (x : TodaState N) :
      ∀ᵐ w ∂Q t x, (fun i => x i + w i 0) = x := by
    filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le hzero] with w hw
    funext i
    rw [hw i, add_zero]
  intro t x
  refine ⟨fun w => ((hcert x t).1 w).2, hprob t x, hstart t x, ?_, ?_⟩
  · -- The initial observation is constant under the full-horizon weighted law.
    intro f g hg
    calc
      _ = ∫⁻ w, f x * g w ∂Q t x :=
        lintegral_congr_ae ((hstart t x).mono fun w hw => by rw [hw])
      _ = _ := lintegral_const_mul _ hg
  intro h
  -- Normalization and the pinned initial row give the empty-schedule tower.
  let : IsProbabilityMeasure (Q 0 x) := hprob 0 x
  calc
    _ = ∫⁻ _ : InputPaths N, h x ∂Q 0 x :=
      lintegral_congr_ae ((hstart 0 x).mono fun _ hw => congrArg h hw)
    _ = h x := by simp

/-- The actual mixed compact upper-row law has the observable cylinder tower
of `exists_toda_finite_start_observed_history`, including the terminal test,
as in O'Connell, Proposition 8.1. -/
theorem exists_toda_finite_start_mixed_compact_cylinders (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let F := Classical.choose (exists_toda_row_lift_path n)
    let S := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let M := fun (t : ℝ≥0) (z : U × V) =>
      ((brownianInputLaw n W).withDensity (fun v => ENNReal.ofReal
        (Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
          Real.exp ((z.2 i.succ + v i.succ r.toNNReal) -
            (z.2 i.castSucc + v i.castSucc r.toNNReal)))) *
          ψ (fun i => z.2 i + v i t) / ψ z.2))).prod W.toMeasure
    let H := fun (t : ℝ≥0) (p : (U × V) × (InputPaths n × C(ℝ≥0, ℝ))) =>
      (⟨fun u => WithLp.toLp 2 (F t p.1.1 (S t p.1.2 p.2.1)
          (scalarArc 0 t p.2.2) u),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 2) => ℝ)).comp
          (F t p.1.1 (S t p.1.2 p.2.1) (scalarArc 0 t p.2.2)).continuous⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 2))))
    (∀ (t : ℝ≥0) (y : V) (v : InputPaths n), IntervalIntegrable (fun r : ℝ =>
      ∑ i : Fin n, Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    ∃ ψU : U → ℝ, ContDiff ℝ ∞ ψU ∧ (∀ x, whittaker_value (n + 1) x (ψU x)) ∧
      ∃ K : ℝ≥0 → Kernel U U, is_conservative_transition_semigroup (n + 1) K ∧
      (∀ (t : ℝ≥0) (x : U), (∀ w : InputPaths (n + 1), IntervalIntegrable (fun s : ℝ =>
        ∑ i : Fin (n + 1), Real.exp ((x i.succ + w i.succ s.toNNReal) -
          (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
        K t x = Measure.map (fun w : InputPaths (n + 1) => fun i => x i + w i t)
        ((brownianInputLaw (n + 1) W).withDensity (fun w => ENNReal.ofReal
          (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin (n + 1),
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal)))) *
                ψU (fun i => x i + w i t) / ψU x)))) ∧
      ∃ Λ : Kernel U (U × V), IsMarkovKernel Λ ∧
      (∀ x, Λ x = ((volume : Measure V).withDensity (fun y => ENNReal.ofReal
        (Real.exp (-∑ i : Fin (n + 1),
          (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψ y / ψU x))).map
            (fun y => (x, y))) ∧
      ∀ (t : ℝ≥0), ∃ D : Kernel (U × V) (InputPaths n × C(ℝ≥0, ℝ)),
        IsMarkovKernel D ∧ (∀ z, D z = M t z) ∧ Measurable (H t) ∧
        ∀ x, let μ := ((Λ x) ⊗ₘ D).map (H t)
          IsProbabilityMeasure μ ∧
          (∀ g : C(Iic t, EuclideanSpace ℝ (Fin (n + 2))) → ℝ≥0∞, Measurable g →
            ∫⁻ p, g p ∂μ = ∫⁻ z, ∫⁻ a, g (H t (z, a)) ∂M t z ∂Λ x) ∧
          ∀ (l : List (ℝ≥0 × (U → ℝ≥0∞))), (∀ p ∈ l, Measurable p.2) →
            (l.map Prod.fst).sum = t → ∀ (h : U → ℝ≥0∞), Measurable h →
            (∫⁻ p, rowLinkPastProduct
              (fun r => fun i => p ⟨min r t, min_le_right _ _⟩ i) 0 l *
              h (fun i => p ⟨t, le_rfl⟩ i) ∂μ) = rowLinkObservableTower K h l x := by
  classical
  intro U V ψ F S M H
  -- Retain the exact Whittaker and link witnesses of the observed history.
  obtain ⟨hlower, ψU, hs, hψU, K, hsem, hK, Λ, hΛ, hlink, _, hhistory⟩ :=
    exists_toda_finite_start_observed_history n W hW
  refine ⟨hlower, ψU, hs, hψU, K, hsem, hK, Λ, hΛ, hlink, ?_⟩
  intro t
  obtain ⟨_, D, hD, hDM, _⟩ := exists_toda_finite_start_driver_kernel n W hW t
  have hH : Measurable (H t) := by
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    exact (WithLp.measurable_toLp 2 (Fin (n + 2) → ℝ)).comp
      ((ContinuousMap.measurable_eval u).comp (measurable_toda_finite_start_upper_path n t))
  refine ⟨D, hD, hDM, hH, ?_⟩
  let : IsMarkovKernel Λ := hΛ
  let : IsMarkovKernel D := hD
  intro x μ
  have hμ : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (((Λ x) ⊗ₘ D).map (H t))
    infer_instance
  -- Map and disintegrate the literal product of the link and driver.
  have hformula (g : C(Iic t, EuclideanSpace ℝ (Fin (n + 2))) → ℝ≥0∞)
      (hg : Measurable g) :
      ∫⁻ p, g p ∂μ = ∫⁻ z, ∫⁻ a, g (H t (z, a)) ∂M t z ∂Λ x := by
    calc
      _ = ∫⁻ p, (g ∘ H t) p ∂((Λ x) ⊗ₘ D) :=
        lintegral_map (μ := (Λ x) ⊗ₘ D) (f := g) (g := H t) hg hH
      _ = ∫⁻ z, ∫⁻ a, g (H t (z, a)) ∂D z ∂Λ x :=
        Measure.lintegral_compProd (hg.comp hH)
      _ = _ := by
        apply lintegral_congr
        intro z
        rw [hDM z]
  refine ⟨hμ, hformula, ?_⟩
  · intro l hl hsum h hh
    -- The observed-history identity applies to these same path evaluations.
    have heval (u : Iic t) : Measurable (fun p : C(Iic t, EuclideanSpace ℝ (Fin (n + 2))) =>
        (fun i => p u i : U)) := by
      apply Measurable.of_eval
      intro i
      exact (PiLp.continuous_apply 2 (fun _ : Fin (n + 2) => ℝ) i).measurable.comp
        (ContinuousMap.measurable_eval u)
    have hpast (r : ℝ≥0) : Measurable (fun p : C(Iic t, EuclideanSpace ℝ (Fin (n + 2))) =>
        (fun i => p ⟨min r t, min_le_right _ _⟩ i : U)) := heval _
    have hprod : ∀ (l : List (ℝ≥0 × (U → ℝ≥0∞))),
        (∀ p ∈ l, Measurable p.2) → ∀ r,
        Measurable (fun p : C(Iic t, EuclideanSpace ℝ (Fin (n + 2))) =>
          rowLinkPastProduct (fun s => fun i => p ⟨min s t, min_le_right _ _⟩ i) r l) := by
      intro l
      induction l with
      | nil => intro _ _; exact measurable_const
      | cons a l ih =>
        intro ha r
        exact ((ha a (List.mem_cons_self)).comp (hpast r)).mul
          (ih (fun b hb => ha b (List.mem_cons_of_mem _ hb)) (r + a.1))
    let G : C(Iic t, EuclideanSpace ℝ (Fin (n + 2))) → ℝ≥0∞ := fun p =>
      rowLinkPastProduct (fun s => fun i => p ⟨min s t, min_le_right _ _⟩ i) 0 l *
        h (fun i => p ⟨t, le_rfl⟩ i)
    have hg : Measurable G := (hprod l hl 0).mul (hh.comp (heval ⟨t, le_rfl⟩))
    calc
      _ = ∫⁻ z, ∫⁻ a, G (H t (z, a)) ∂M t z ∂Λ x := hformula G hg
      _ = _ := by
        subst t
        exact hhistory x l hl h hh

private theorem rowLinkPastProduct_shift {U : Type*} (a : ℝ≥0 → U)
    (s r : ℝ≥0) (l : List (ℝ≥0 × (U → ℝ≥0∞))) :
    rowLinkPastProduct a (s + r) l =
      rowLinkPastProduct (fun u => a (s + u)) r l := by
  -- Shift each successive observation by the same prefix duration.
  induction l generalizing r with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨d, f⟩
    simp only [rowLinkPastProduct, add_assoc, ih]

/-- The literal compact law from `exists_smooth_whittaker_doob_path_restart`
has the observable cylinder tower of O'Connell, Proposition 8.1, for the
same endpoint kernel as `exists_toda_finite_start_mixed_compact_cylinders`. -/
theorem toda_doob_compact_cylinders (N : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (ψ : TodaState N → ℝ) (hψ : ∀ x, whittaker_value N x (ψ x))
    (K : ℝ≥0 → Kernel (TodaState N) (TodaState N)) :
    let Q := fun (t : ℝ≥0) (x : TodaState N) =>
      (brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal
        (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
          Real.exp ((x i.succ + w i.succ s.toNNReal) -
            (x i.castSucc + w i.castSucc s.toNNReal)))) *
          ψ (fun i => x i + w i t) / ψ x))
    let A := fun t : ℝ≥0 => C(Iic t, EuclideanSpace ℝ (Fin (N + 1)))
    let S := fun (s t : ℝ≥0) (x : TodaState N) (w : InputPaths N) =>
      (⟨fun u => WithLp.toLp 2 (fun i => x i + w i (s + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (N + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((w i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ : A t)
    (∀ t x, K t x = (Q t x).map (fun w : InputPaths N => fun i => x i + w i t)) →
    (∀ (t : ℝ≥0) (x : TodaState N) (w : InputPaths N),
      IntervalIntegrable (fun s : ℝ => ∑ i : Fin N,
        Real.exp ((x i.succ + w i.succ s.toNNReal) -
          (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
    ∀ (t : ℝ≥0) (x : TodaState N) (l : List (ℝ≥0 × (TodaState N → ℝ≥0∞))),
      (∀ p ∈ l, Measurable p.2) → (l.map Prod.fst).sum = t →
      ∀ (h : TodaState N → ℝ≥0∞), Measurable h →
        (∫⁻ p, rowLinkPastProduct
          (fun r => fun i => p ⟨min r t, min_le_right _ _⟩ i) 0 l *
          h (fun i => p ⟨t, le_rfl⟩ i) ∂(Q t x).map (S 0 t x)) =
          rowLinkObservableTower K h l x := by
  classical
  intro Q A S hK
  -- Identify the restart witnesses by Whittaker uniqueness and endpoint pushforward.
  obtain ⟨φ, _, hφ, hrestart⟩ := exists_smooth_whittaker_doob_path_restart N
  have hψφ : φ = ψ := funext fun x => (existsUnique_whittaker_value N x).unique (hφ x) (hψ x)
  subst φ
  obtain ⟨hcert, J, _, hJ, L, _, hL, hendpoint, hsplit⟩ := hrestart W hW
  have hJK : J = K := by
    funext t
    exact Kernel.ext fun x => (hJ t x).trans (hK t x).symm
  subst J
  refine ⟨fun t x w => ((hcert x t).1 w).2, ?_⟩
  let E := fun (t : ℝ≥0) (u : Iic t) (p : A t) => (fun i => p u i : TodaState N)
  let e := fun (t : ℝ≥0) => E t ⟨t, le_rfl⟩
  change ∀ q y, L q y = (Q q y).map (S 0 q y) at hL
  let a := fun (t : ℝ≥0) (p : A t) (r : ℝ≥0) => E t ⟨min r t, min_le_right _ _⟩ p
  let G := fun (t : ℝ≥0) (l : List (ℝ≥0 × (TodaState N → ℝ≥0∞)))
      (h : TodaState N → ℝ≥0∞) (p : A t) =>
    rowLinkPastProduct (a t p) 0 l * h (e t p)
  -- Compact evaluations and finite products give measurable cylinder tests.
  have hE (t : ℝ≥0) (u : Iic t) : Measurable (E t u) :=
    Measurable.of_eval fun i =>
      (PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) i).measurable.comp
        (ContinuousMap.measurable_eval u)
  have hS (s t : ℝ≥0) (x : TodaState N) : Measurable (S s t x) := by
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    apply (WithLp.measurable_toLp 2 (Fin (N + 1) → ℝ)).comp
    exact Measurable.of_eval fun i => measurable_const.add
      ((ContinuousMap.measurable_eval (s + u.1)).comp (measurable_pi_apply i))
  have hG (t : ℝ≥0) (l : List (ℝ≥0 × (TodaState N → ℝ≥0∞)))
      (hl : ∀ p ∈ l, Measurable p.2) (h : TodaState N → ℝ≥0∞) (hh : Measurable h) :
      Measurable (G t l h) := by
    have hpast (r : ℝ≥0) :
        Measurable (fun p : A t => rowLinkPastProduct (a t p) r l) := by
      induction l generalizing r with
      | nil => exact measurable_const
      | cons p l ih =>
        rcases p with ⟨d, f⟩
        exact ((hl _ List.mem_cons_self).comp (hE t _)).mul
          (ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) (r + d))
    exact (hpast 0).mul (hh.comp (hE t _))
  have htower (h : TodaState N → ℝ≥0∞) (hh : Measurable h)
      (l : List (ℝ≥0 × (TodaState N → ℝ≥0∞))) (hl : ∀ p ∈ l, Measurable p.2) :
      Measurable (rowLinkObservableTower K h l) := by
    induction l with
    | nil => exact hh
    | cons p l ih =>
      rcases p with ⟨s, f⟩
      exact (hl _ List.mem_cons_self).mul
        ((ih (fun b hb => hl b (List.mem_cons_of_mem _ hb))).lintegral_kernel (κ := K s))
  intro t x l hl hsum h hh
  subst t
  change (∫⁻ p, G (l.map Prod.fst).sum l h p ∂(Q _ x).map (S 0 _ x)) = _
  induction l generalizing x with
  | nil =>
    -- The empty schedule tests the terminal row at time zero.
    change (∫⁻ p, G 0 [] h p ∂(Q 0 x).map (S 0 0 x)) = h x
    rw [lintegral_map (hG 0 [] hl h hh) (hS 0 0 x)]
    change (∫⁻ w, 1 * h (fun i => x i + w i (0 + 0)) ∂Q 0 x) = h x
    rw [zero_add]
    simp only [one_mul]
    exact (toda_doob_weighted_initial_and_zero_cylinder N W hW ψ hψ 0 x).2.2.2.2 h
  | cons p l ih =>
    rcases p with ⟨s, f⟩
    let q := (l.map Prod.fst).sum
    have hl' : ∀ p ∈ l, Measurable p.2 := fun p hp => hl p (List.mem_cons_of_mem _ hp)
    change (∫⁻ p, G (s + q) ((s, f) :: l) h p ∂(Q (s + q) x).map (S 0 (s + q) x)) =
      f x * ∫⁻ y, rowLinkObservableTower K h l y ∂K s x
    obtain ⟨_, C, hC, hCL, hjoint, _, _⟩ := hsplit x s q
    change ∀ p, C p = L q (e s p) at hCL
    change (Q (s + q) x).map (fun w => (S 0 s x w, S s q x w)) =
      ((Q s x).map (S 0 s x)) ⊗ₘ C at hjoint
    let : IsMarkovKernel C := hC
    let : IsProbabilityMeasure (Q s x) :=
      (toda_doob_weighted_initial_and_zero_cylinder N W hW ψ hψ s x).2.1
    -- A clamped suffix evaluation is the shifted evaluation of the whole arc.
    have hshift (w : InputPaths N) (r : ℝ≥0) :
        a (s + q) (S 0 (s + q) x w) (s + r) = a q (S s q x w) r := by
      have hmin : min (s + r) (s + q) = s + min r q := by
        by_cases hr : r ≤ q
        · rw [min_eq_left hr, min_eq_left (add_le_add_right hr s)]
        · have hqr := le_of_not_ge hr
          rw [min_eq_right hqr, min_eq_right (add_le_add_right hqr s)]
      funext i
      change x i + w i (0 + min (s + r) (s + q)) = x i + w i (s + min r q)
      rw [zero_add, hmin]
    have hfactor (w : InputPaths N) :
        G (s + q) ((s, f) :: l) h (S 0 (s + q) x w) =
          f (fun i => x i + w i 0) * G q l h (S s q x w) := by
      have hpast := rowLinkPastProduct_shift (a (s + q) (S 0 (s + q) x w)) s 0 l
      rw [show (fun r => a (s + q) (S 0 (s + q) x w) (s + r)) =
        a q (S s q x w) from funext (hshift w), add_zero] at hpast
      have hzero : a (s + q) (S 0 (s + q) x w) 0 = (fun i => x i + w i 0) := by
        funext i
        change x i + w i (0 + min 0 (s + q)) = x i + w i 0
        rw [min_eq_left (show 0 ≤ s + q from zero_le), add_zero]
      have hend : e (s + q) (S 0 (s + q) x w) = e q (S s q x w) := by
        funext i
        change x i + w i (0 + (s + q)) = x i + w i (s + q)
        rw [zero_add]
      simp only [G, rowLinkPastProduct, zero_add, hzero, hpast, hend, mul_assoc]
    -- Factor out the pinned initial test, then disintegrate the actual suffix.
    have hinner (p : A s) :
        (∫⁻ v, G q l h v ∂C p) = rowLinkObservableTower K h l (e s p) := by
      rw [hCL, hL]
      exact ih (e s p) hl'
    calc
      _ = ∫⁻ w, f (fun i => x i + w i 0) * G q l h (S s q x w) ∂Q (s + q) x := by
        rw [lintegral_map (hG (s + q) _ hl h hh) (hS 0 (s + q) x)]
        exact lintegral_congr hfactor
      _ = f x * ∫⁻ w, G q l h (S s q x w) ∂Q (s + q) x :=
        (toda_doob_weighted_initial_and_zero_cylinder N W hW ψ hψ (s + q) x).2.2.2.1
          f _ ((hG q l hl' h hh).comp (hS s q x))
      _ = f x * ∫⁻ p, ∫⁻ v, G q l h v ∂C p ∂(Q s x).map (S 0 s x) := by
        congr 1
        let H : A s × A q → ℝ≥0∞ := fun p => G q l h p.2
        have hH : Measurable H := (hG q l hl' h hh).comp measurable_snd
        calc
          _ = ∫⁻ p, H p ∂(Q (s + q) x).map (fun w => (S 0 s x w, S s q x w)) :=
            (lintegral_map hH ((hS 0 s x).prodMk (hS s q x))).symm
          _ = _ := by rw [hjoint, Measure.lintegral_compProd hH]
      _ = _ := by
        -- Apply the induction hypothesis inside the prefix integral, then map to K.
        simp_rw [hinner]
        have heS : Measurable (e s) := hE s _
        have hmap : ((Q s x).map (S 0 s x)).map (e s) = K s x := by
          rw [← hL]
          exact hendpoint s x
        rw [← hmap, lintegral_map (htower h hh l hl') heS]

end PathLaws.Polymer.OCY

end
