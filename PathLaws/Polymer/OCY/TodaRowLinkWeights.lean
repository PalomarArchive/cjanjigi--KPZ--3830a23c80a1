module

public import PathLaws.Polymer.OCY.TodaRowLinkC12ForwardIdentities

@[expose] public section

/-! # Pointwise weights for the Toda row link -/

open MeasureTheory
open ProbabilityTheory
open scoped NNReal ENNReal
namespace PathLaws.Polymer.OCY

/-- Cancel the initial lower Whittaker value in the two densities of
`exists_toda_row_link_two_c12_moving_forward_identities`. -/
theorem toda_row_link_lower_weight_cancel (n : ℕ)
    (ψU : TodaState (n + 1) → ℝ) (ψL : TodaState n → ℝ)
    (hU : ∀ x, whittaker_value (n + 1) x (ψU x))
    (hL : ∀ y, whittaker_value n y (ψL y))
    (x : TodaState (n + 1)) (y y' : TodaState n) (k : ℝ) :
    (Real.exp (-∑ i : Fin (n + 1),
      (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψL y / ψU x) *
      (k * ψL y' / ψL y) =
    Real.exp (-∑ i : Fin (n + 1),
      (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) *
      k * ψL y' / ψU x := by
  -- Positivity makes the initial lower value available for cancellation.
  have hLy : ψL y ≠ 0 := ne_of_gt (hL y).2.1
  have hUx : ψU x ≠ 0 := ne_of_gt (hU x).2.1
  field_simp

/-- Cancel the terminal upper Whittaker value in the two densities of
`exists_toda_row_link_two_c12_moving_forward_identities`. -/
theorem toda_row_link_upper_weight_cancel (n : ℕ)
    (ψU : TodaState (n + 1) → ℝ) (ψL : TodaState n → ℝ)
    (hU : ∀ x, whittaker_value (n + 1) x (ψU x))
    (x x' : TodaState (n + 1)) (y : TodaState n) (k : ℝ) :
    (k * ψU x' / ψU x) *
      (Real.exp (-∑ i : Fin (n + 1),
        (Real.exp (y i - x' i.castSucc) + Real.exp (x' i.succ - y i))) *
        ψL y / ψU x') =
    k * Real.exp (-∑ i : Fin (n + 1),
      (Real.exp (y i - x' i.castSucc) + Real.exp (x' i.succ - y i))) *
      ψL y / ψU x := by
  -- Positivity makes the terminal upper value available for cancellation.
  have hUx' : ψU x' ≠ 0 := ne_of_gt (hU x').2.1
  have hUx : ψU x ≠ 0 := ne_of_gt (hU x).2.1
  field_simp

/-- The lower and upper Doob weights in `exists_toda_row_link_two_c12_moving_forward_identities` are measurable at every horizon, including zero; their running potentials are interval integrable. -/
theorem toda_row_link_doob_weight_measurable (n : ℕ) (ψ : TodaState n → ℝ)
    (hψ : Continuous ψ) (t : ℝ≥0) (y : TodaState n) :
    (∀ v : InputPaths n, IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) MeasureTheory.volume 0 (t : ℝ)) ∧
    Measurable (fun v : InputPaths n => ENNReal.ofReal
      (Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)))) *
        ψ (fun i => y i + v i t) / ψ y)) := by
  -- Restrict the jointly continuous density to the chosen horizon.
  refine ⟨(row_lift_density_continuous n ψ hψ y).1 t, ?_⟩
  exact (((row_lift_density_continuous n ψ hψ y).2.comp
    (continuous_const.prodMk (continuous_id.prodMk
      (continuous_const : Continuous (fun _ : InputPaths n => (0 : C(ℝ≥0, ℝ))))))).measurable.ennreal_ofReal)

/-- The lower-row density cancellation in `exists_toda_row_link_two_c12_moving_forward_identities` holds for nonnegative integration weights. -/
theorem toda_row_link_lower_ennreal_weight_cancel (n : ℕ)
    (ψU : TodaState (n + 1) → ℝ) (ψL : TodaState n → ℝ)
    (hU : ∀ x, whittaker_value (n + 1) x (ψU x))
    (hL : ∀ y, whittaker_value n y (ψL y))
    (x : TodaState (n + 1)) (y y' : TodaState n) (k : ℝ) :
    ENNReal.ofReal (Real.exp (-∑ i : Fin (n + 1),
      (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψL y / ψU x) *
      ENNReal.ofReal (k * ψL y' / ψL y) =
    ENNReal.ofReal (Real.exp (-∑ i : Fin (n + 1),
      (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) *
      k * ψL y' / ψU x) := by
  -- Combine nonnegative link density with the lower Doob density, then cancel.
  have hposL : 0 < ψL y := (hL y).2.1
  have hposU : 0 < ψU x := (hU x).2.1
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤
    Real.exp (-∑ i : Fin (n + 1),
      (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψL y / ψU x)]
  rw [toda_row_link_lower_weight_cancel n ψU ψL hU hL x y y' k]

/-- The upper-row density cancellation in `exists_toda_row_link_two_c12_moving_forward_identities` holds for nonnegative killing weights. -/
theorem toda_row_link_upper_ennreal_weight_cancel (n : ℕ)
    (ψU : TodaState (n + 1) → ℝ) (ψL : TodaState n → ℝ)
    (hU : ∀ x, whittaker_value (n + 1) x (ψU x))
    (x x' : TodaState (n + 1)) (y : TodaState n) (k : ℝ) (hk : 0 ≤ k) :
    ENNReal.ofReal (k * ψU x' / ψU x) *
      ENNReal.ofReal (Real.exp (-∑ i : Fin (n + 1),
        (Real.exp (y i - x' i.castSucc) + Real.exp (x' i.succ - y i))) *
        ψL y / ψU x') =
    ENNReal.ofReal (k * Real.exp (-∑ i : Fin (n + 1),
      (Real.exp (y i - x' i.castSucc) + Real.exp (x' i.succ - y i))) *
      ψL y / ψU x) := by
  -- Combine the upper Doob density with the link density, then cancel.
  have hposU : 0 < ψU x := (hU x).2.1
  have hposU' : 0 < ψU x' := (hU x').2.1
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ k * ψU x' / ψU x)]
  rw [toda_row_link_upper_weight_cancel n ψU ψL hU x x' y k]

/-- The fiber density in `exists_toda_row_link_two_c12_moving_forward_identities` is measurable for each upper row. -/
theorem toda_row_link_fiber_weight_measurable (n : ℕ)
    (ψU : TodaState (n + 1) → ℝ) (ψL : TodaState n → ℝ)
    (hL : Continuous ψL) (x : TodaState (n + 1)) :
    Measurable (fun y : TodaState n => ENNReal.ofReal
      (Real.exp (-∑ i : Fin (n + 1),
        (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) *
        ψL y / ψU x)) := by
  -- The finite link potential and the Whittaker value are continuous in the fiber.
  apply Measurable.ennreal_ofReal
  apply Continuous.measurable
  fun_prop

/-- Unfold the initial link fiber in the first composition of
`exists_toda_row_link_two_c12_moving_forward_identities`. -/
theorem toda_row_link_joint_comp_fiber (n : ℕ)
    (ψU : TodaState (n + 1) → ℝ) (ψL : TodaState n → ℝ)
    (hL : Continuous ψL)
    (Λ : ProbabilityTheory.Kernel (TodaState (n + 1)) (TodaState (n + 1) × TodaState n))
    (P : ProbabilityTheory.Kernel (TodaState (n + 1) × TodaState n)
      (TodaState (n + 1) × TodaState n))
    (hfiber : ∀ x, Λ x = ((volume : Measure (TodaState n)).withDensity (fun y =>
      ENNReal.ofReal (Real.exp (-∑ i : Fin (n + 1),
        (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) *
          ψL y / ψU x))).map (fun y => (x, y)))
    (f : TodaState (n + 1) × TodaState n → ℝ≥0∞) (hf : Measurable f)
    (x : TodaState (n + 1)) :
    (∫⁻ z, f z ∂(ProbabilityTheory.Kernel.comp P Λ) x) =
      ∫⁻ y, ENNReal.ofReal (Real.exp (-∑ i : Fin (n + 1),
        (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) *
          ψL y / ψU x) * (∫⁻ z, f z ∂P (x, y)) := by
  -- Composition first integrates over the link, then over the joint transition.
  rw [ProbabilityTheory.Kernel.lintegral_comp P Λ x hf, hfiber x]
  have hm : Measurable (fun y : TodaState n =>
      ∫⁻ z, f z ∂P (x, y)) :=
    hf.lintegral_kernel.comp (measurable_const.prodMk measurable_id)
  -- The map and density formulas expose volume on the initial lower row.
  rw [lintegral_map (f := fun p => ∫⁻ z, f z ∂P p) (g := fun y : TodaState n => (x, y)) hf.lintegral_kernel (measurable_const.prodMk measurable_id),
    lintegral_withDensity_eq_lintegral_mul _
      (toda_row_link_fiber_weight_measurable n ψU ψL hL x) hm]
  rfl

/-- The upper-first composition in `exists_toda_row_link_two_c12_moving_forward_identities`
uses the upper Brownian endpoint and the link fiber at that endpoint. -/
theorem toda_row_link_upper_brownian_weight (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (ψU : TodaState (n + 1) → ℝ) (ψL : TodaState n → ℝ)
    (hUc : Continuous ψU) (hLc : Continuous ψL)
    (hU : ∀ x, whittaker_value (n + 1) x (ψU x))
    (Λ : ProbabilityTheory.Kernel (TodaState (n + 1)) (TodaState (n + 1) × TodaState n))
    (K : ℝ≥0 → ProbabilityTheory.Kernel (TodaState (n + 1)) (TodaState (n + 1)))
    (hfiber : ∀ x, Λ x = ((volume : Measure (TodaState n)).withDensity (fun y =>
      ENNReal.ofReal (Real.exp (-∑ i : Fin (n + 1),
        (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) *
          ψL y / ψU x))).map (fun y => (x, y)))
    (hK : ∀ (t : ℝ≥0) (x : TodaState (n + 1)), K t x =
      Measure.map (fun w : InputPaths (n + 1) => fun i => x i + w i t)
        ((brownianInputLaw (n + 1) W).withDensity (fun w => ENNReal.ofReal
          (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin (n + 1),
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal)))) *
                ψU (fun i => x i + w i t) / ψU x))))
    (f : TodaState (n + 1) × TodaState n → ℝ≥0∞) (hf : Measurable f)
    (t : ℝ≥0) (x : TodaState (n + 1)) :
    (∀ w : InputPaths (n + 1), IntervalIntegrable (fun s : ℝ => ∑ i : Fin (n + 1),
        Real.exp ((x i.succ + w i.succ s.toNNReal) -
          (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
    (∫⁻ z, f z ∂(ProbabilityTheory.Kernel.comp Λ (K t)) x) =
      ∫⁻ w : InputPaths (n + 1), ∫⁻ y : TodaState n,
        ENNReal.ofReal
          (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin (n + 1),
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal)))) *
            Real.exp (-∑ i : Fin (n + 1),
              (Real.exp (y i - (x i.castSucc + w i.castSucc t)) +
                Real.exp ((x i.succ + w i.succ t) - y i))) * ψL y / ψU x) *
          f ((fun i => x i + w i t), y) ∂volume ∂(brownianInputLaw (n + 1) W) := by
  constructor
  · -- The running upper potential is integrable for every driver.
    exact (toda_row_link_doob_weight_measurable (n + 1) ψU hUc t x).1
  · -- The kernel composition first samples the upper endpoint.
    rw [ProbabilityTheory.Kernel.lintegral_comp Λ (K t) x hf, hK t x]
    have hX : Measurable (fun w : InputPaths (n + 1) => fun i => x i + w i t) := by
      exact (continuous_pi fun i => continuous_const.add ((continuous_eval_const t).comp (continuous_apply i))).measurable
    rw [lintegral_map (f := fun z => ∫⁻ p, f p ∂Λ z) (g := fun w : InputPaths (n + 1) =>
        fun i => x i + w i t) hf.lintegral_kernel hX]
    rw [lintegral_withDensity_eq_lintegral_mul _
      (toda_row_link_doob_weight_measurable (n + 1) ψU hUc t x).2 (g := fun w => ∫⁻ p, f p ∂Λ (fun i => x i + w i t))
      (hf.lintegral_kernel.comp hX)]
    apply lintegral_congr
    intro w
    let x' : TodaState (n + 1) := fun i => x i + w i t
    let k : ℝ := Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin (n + 1),
      Real.exp ((x i.succ + w i.succ s.toNNReal) -
        (x i.castSucc + w i.castSucc s.toNNReal))))
    change ENNReal.ofReal (k * ψU x' / ψU x) * (∫⁻ p, f p ∂Λ x') = _
    -- Unfold the link at the random upper endpoint.
    rw [hfiber x', lintegral_map (f := f) (g := fun y : TodaState n => (x', y))
      hf (measurable_const.prodMk measurable_id),
      lintegral_withDensity_eq_lintegral_mul _
        (toda_row_link_fiber_weight_measurable n ψU ψL hLc x') (g := fun y => f (x', y))
        (hf.comp (measurable_const.prodMk measurable_id))]
    have hm : Measurable (fun y : TodaState n =>
        ENNReal.ofReal (Real.exp (-∑ i : Fin (n + 1),
          (Real.exp (y i - x' i.castSucc) + Real.exp (x' i.succ - y i))) *
            ψL y / ψU x') * f (x', y)) :=
      (toda_row_link_fiber_weight_measurable n ψU ψL hLc x').mul
        (hf.comp (measurable_const.prodMk measurable_id))
    simp only [Pi.mul_apply]
    rw [← lintegral_const_mul _ hm]
    apply lintegral_congr
    intro y
    -- Positivity cancels the terminal upper Whittaker value inside the integral.
    rw [← mul_assoc, toda_row_link_upper_ennreal_weight_cancel n ψU ψL hU x x' y k (le_of_lt (Real.exp_pos _))]

/-- The joint-first composition in `exists_toda_row_link_two_c12_moving_forward_identities`
uses the actual lifted endpoint and cancels the initial lower Whittaker value. -/
theorem toda_row_link_joint_brownian_weight (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (ψU : TodaState (n + 1) → ℝ) (ψL : TodaState n → ℝ)
    (hLc : Continuous ψL)
    (hU : ∀ x, whittaker_value (n + 1) x (ψU x))
    (hL : ∀ y, whittaker_value n y (ψL y))
    (Λ : Kernel (TodaState (n + 1)) (TodaState (n + 1) × TodaState n))
    (P : Kernel (TodaState (n + 1) × TodaState n) (TodaState (n + 1) × TodaState n))
    (hfiber : ∀ x, Λ x = ((volume : Measure (TodaState n)).withDensity (fun y =>
      ENNReal.ofReal (Real.exp (-∑ i : Fin (n + 1),
        (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) *
          ψL y / ψU x))).map (fun y => (x, y)))
    (t : ℝ≥0) (x : TodaState (n + 1)) :
    let S := fun (y : TodaState n) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Set.Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let H := fun (y : TodaState n) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      (Classical.choose (exists_toda_row_lift_path n) t x (S y a.1)
        (RowLiftAux.scalarArc 0 t a.2) ⟨t, le_rfl⟩, fun i => S y a.1 ⟨t, le_rfl⟩ i)
    (∀ y, P (x, y) = (((brownianInputLaw n W).withDensity (fun v => ENNReal.ofReal
      (Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)))) *
            ψL (fun i => y i + v i t) / ψL y))).prod W.toMeasure).map (H y)) →
    ∀ (f : TodaState (n + 1) × TodaState n → ℝ≥0∞), Measurable f →
      (∀ (y : TodaState n) (v : InputPaths n), IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
      (∫⁻ z, f z ∂(Kernel.comp P Λ) x) =
      ∫⁻ y : TodaState n, ∫⁻ v : InputPaths n, ∫⁻ b : C(ℝ≥0, ℝ),
        ENNReal.ofReal (Real.exp (-∑ i : Fin (n + 1),
          (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) *
          Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
            Real.exp ((y i.succ + v i.succ r.toNNReal) -
              (y i.castSucc + v i.castSucc r.toNNReal)))) *
          ψL (fun i => y i + v i t) / ψU x) * f (H y (v, b))
            ∂W.toMeasure ∂(brownianInputLaw n W) ∂volume := by
  classical
  intro S H hP f hf
  constructor
  · -- The lower running potential is integrable for every initial row and driver.
    intro y
    exact (toda_row_link_doob_weight_measurable n ψL hLc t y).1
  · -- Unfold the link and then the joint endpoint law.
    rw [toda_row_link_joint_comp_fiber n ψU ψL hLc Λ P hfiber f hf x]
    apply lintegral_congr
    intro y
    rw [hP y]
    have hH : Measurable (H y) := by
      apply Continuous.measurable
      have hc := (toda_row_lift_joint_path_continuous n t).comp
        (((continuous_const : Continuous (fun _ : InputPaths n × C(ℝ≥0, ℝ) => (x, y))).prodMk continuous_id).prodMk
          (continuous_const : Continuous (fun _ : InputPaths n × C(ℝ≥0, ℝ) =>
            (⟨t, le_rfl⟩ : Set.Iic t))))
      exact hc
    rw [lintegral_map hf hH]
    have hm : Measurable (fun a : InputPaths n × C(ℝ≥0, ℝ) => f (H y a)) := hf.comp hH
    -- Disintegrate the product driver and expose the lower Doob density.
    rw [lintegral_prod _ hm.aemeasurable]
    have hm' : Measurable (fun v : InputPaths n => ∫⁻ b, f (H y (v, b)) ∂W.toMeasure) :=
      hm.lintegral_prod_right'
    rw [lintegral_withDensity_eq_lintegral_mul _
      (toda_row_link_doob_weight_measurable n ψL hLc t y).2 hm']
    simp only [Pi.mul_apply]
    rw [← lintegral_const_mul _ (f := fun v : InputPaths n => ENNReal.ofReal
      (Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)))) *
            ψL (fun i => y i + v i t) / ψL y) *
        (∫⁻ b, f (H y (v, b)) ∂W.toMeasure))
      ((toda_row_link_doob_weight_measurable n ψL hLc t y).2.mul hm')]
    apply lintegral_congr
    intro v
    have hsec : Measurable (fun b : C(ℝ≥0, ℝ) => f (H y (v, b))) :=
      hm.comp (measurable_const.prodMk measurable_id)
    rw [← mul_assoc, ← lintegral_const_mul _ hsec]
    apply lintegral_congr
    intro b
    -- Cancel the initial lower value while retaining the terminal one.
    rw [toda_row_link_lower_ennreal_weight_cancel n ψU ψL hU hL x y
      (fun i => y i + v i t)]

open Classical in
/-- The witnesses of `exists_toda_row_link_two_c12_moving_forward_identities` give
both O'Connell §8 row-link compositions as weighted Brownian integrals for every
nonnegative measurable test and every time, including zero. -/
theorem exists_toda_row_link_two_brownian_weights (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    let ψL := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let P := Classical.choose (exists_finite_start_toda_row_lift_joint_dynkin n W hW)
    let U := TodaState (n + 1)
    let V := TodaState n
    ∃ (ψU : U → ℝ) (K : ℝ≥0 → Kernel U U) (Λ : Kernel U (U × V)),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψU ∧ (∀ x, whittaker_value (n + 1) x (ψU x)) ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψL ∧ (∀ y, whittaker_value n y (ψL y)) ∧
      is_conservative_transition_semigroup (n + 1) K ∧ IsMarkovKernel Λ ∧
      (∀ t, IsMarkovKernel (P t)) ∧
      (∀ x, Λ x = ((volume : Measure V).withDensity (fun y =>
        ENNReal.ofReal (Real.exp (-∑ i : Fin (n + 1),
          (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) *
            ψL y / ψU x))).map (fun y => (x, y))) ∧
      (∀ (t : ℝ≥0) (x : U), K t x =
        Measure.map (fun w : InputPaths (n + 1) => fun i => x i + w i t)
          ((brownianInputLaw (n + 1) W).withDensity (fun w => ENNReal.ofReal
            (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin (n + 1),
              Real.exp ((x i.succ + w i.succ s.toNNReal) -
                (x i.castSucc + w i.castSucc s.toNNReal)))) *
                  ψU (fun i => x i + w i t) / ψU x)))) ∧
      ∀ (t : ℝ≥0) (x : U) (f : U × V → ℝ≥0∞), Measurable f →
        let S := fun (y : V) (v : InputPaths n) =>
          (⟨fun s => WithLp.toLp 2 (fun i => y i + v i (0 + s.1)),
            (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
              (continuous_pi fun i => continuous_const.add
                ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
            C(Set.Iic t, EuclideanSpace ℝ (Fin (n + 1))))
        let H := fun (y : V) (v : InputPaths n) (b : C(ℝ≥0, ℝ)) =>
          (Classical.choose (exists_toda_row_lift_path n) t x (S y v)
            (RowLiftAux.scalarArc 0 t b) ⟨t, le_rfl⟩, fun i => S y v ⟨t, le_rfl⟩ i)
        (∀ (y : TodaState n) (v : InputPaths n), IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
        (∀ w : InputPaths (n + 1), IntervalIntegrable (fun s : ℝ => ∑ i : Fin (n + 1),
        Real.exp ((x i.succ + w i.succ s.toNNReal) -
          (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
        ((∫⁻ z, f z ∂(Kernel.comp (P t) Λ) x) =
          ∫⁻ y : V, ∫⁻ v : InputPaths n, ∫⁻ b : C(ℝ≥0, ℝ),
            ENNReal.ofReal (Real.exp (-∑ i : Fin (n + 1),
              (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) *
              Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
                Real.exp ((y i.succ + v i.succ r.toNNReal) -
                  (y i.castSucc + v i.castSucc r.toNNReal)))) *
              ψL (fun i => y i + v i t) / ψU x) * f (H y v b)
                ∂W.toMeasure ∂(brownianInputLaw n W) ∂volume) ∧
        ((∫⁻ z, f z ∂(Kernel.comp Λ (K t)) x) =
          ∫⁻ w : InputPaths (n + 1), ∫⁻ y : V,
            ENNReal.ofReal
              (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin (n + 1),
                Real.exp ((x i.succ + w i.succ s.toNNReal) -
                  (x i.castSucc + w i.castSucc s.toNNReal)))) *
                Real.exp (-∑ i : Fin (n + 1),
                  (Real.exp (y i - (x i.castSucc + w i.castSucc t)) +
                    Real.exp ((x i.succ + w i.succ t) - y i))) * ψL y / ψU x) *
              f ((fun i => x i + w i t), y) ∂volume ∂(brownianInputLaw (n + 1) W)) := by
  intro ψL P U V
  -- Take the upper Whittaker function and both kernels from the same accepted witnesses.
  obtain ⟨ψU, hUc, hU, hLc, hL, K, hsem, hK, Λ, hΛ, hfiber, _, _,
    hP, _, _, hmarg, _⟩ :=
    exists_toda_row_link_two_c12_moving_forward_identities n W hW
  refine ⟨ψU, K, Λ, hUc, hU, hLc, hL, hsem, hΛ, hP, hfiber, hK, ?_⟩
  intro t x f hf S H
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- The lower potential is integrable for every starting row and driver.
    intro y
    exact (toda_row_link_doob_weight_measurable n ψL hLc.continuous t y).1
  · -- The upper potential is integrable for every driver.
    exact (toda_row_link_doob_weight_measurable (n + 1) ψU hUc.continuous t x).1
  · -- Evaluate the accepted joint path law at its own horizon before cancelling.
    exact toda_row_link_joint_brownian_weight n W ψU ψL hLc.continuous hU hL
      Λ (P t) hfiber t x (fun y => (hmarg t (x, y) ⟨t, le_rfl⟩).symm) f hf |>.2
  · -- Use the accepted upper endpoint law and the link fiber at that endpoint.
    exact toda_row_link_upper_brownian_weight n W ψU ψL hUc.continuous hLc.continuous
      hU Λ K hfiber hK f hf t x |>.2

end PathLaws.Polymer.OCY
