module

public import PathLaws.Polymer.OCY.TodaTwoCurveExpMoments

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PathLaws.Polymer.OCY

/-- The unweighted terminal link has the joint exponential moment supplied by
`toda_initial_link_joint_majorant`. -/
theorem toda_cancelled_terminal_link_majorant (n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧ ∀ x : TodaState (n + 1),
      Integrable (fun y : TodaState n =>
        Real.exp (-∑ i : Fin (n + 1),
          (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) *
        Real.exp (a * (‖x‖ + ‖y‖))) ∧
      (∫ y : TodaState n,
        Real.exp (-∑ i : Fin (n + 1),
          (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) *
        Real.exp (a * (‖x‖ + ‖y‖))) ≤ C * Real.exp (D * ‖x‖) := by
  -- Specialize the accepted initial-link bound with unit coefficient.
  obtain ⟨C, D, hC, hD, hbound⟩ :=
    toda_initial_link_joint_majorant n 1 a (by norm_num) ha
  refine ⟨C, D, hC, hD, ?_⟩
  intro x
  simpa only [one_mul] using hbound x


-- Integrate a pointwise nonnegative inner bound against an integrable majorant.
private theorem lintegral_inner_majorant {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    (F : β → α → ℝ≥0∞) (r g : β → ℝ)
    (hr : ∀ y, 0 ≤ r y) (hg : ∀ y, 0 ≤ g y)
    (hi : Integrable (fun y => r y * g y) ν)
    (hF : ∀ y, (∫⁻ p, F y p ∂μ) ≤ ENNReal.ofReal (g y)) :
    (∫⁻ y, ENNReal.ofReal (r y) * (∫⁻ p, F y p ∂μ) ∂ν) ≤
      ENNReal.ofReal (∫ y, r y * g y ∂ν) := by
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (r y) * ENNReal.ofReal (g y) ∂ν :=
      lintegral_mono fun y => mul_le_mul' le_rfl (hF y)
    _ = ∫⁻ y, ENNReal.ofReal (r y * g y) ∂ν := by
      apply lintegral_congr
      intro y
      exact (ENNReal.ofReal_mul (hr y)).symm
    _ = _ := (ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun y => mul_nonneg (hr y) (hg y))).symm

-- A finite nonnegative integral bound gives both real integrability and the bound.
private theorem integrable_of_lintegral_bound {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : α → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (B : ℝ) (hB : 0 ≤ B) (h : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal B) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ B := by
  -- Finiteness yields real integrability; translate the bound back to an integral.
  have hi : Integrable f μ := (lintegral_ofReal_ne_top_iff_integrable
    hf.aestronglyMeasurable (ae_of_all _ hf0)).1
      (ne_of_lt (lt_of_le_of_lt h ENNReal.ofReal_lt_top))
  refine ⟨hi, ?_⟩
  have hh := h
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf0)] at hh
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 hh


/-- The terminal fiber and free upper endpoint have a finite uniform joint
moment, by `toda_cancelled_terminal_link_majorant` and
`toda_free_endpoint_exp_moment`. -/
theorem toda_cancelled_upper_brownian_link_lintegral_bound (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (T : ℝ≥0) (a : ℝ) (ha : 0 ≤ a) (x : TodaState (n + 1)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ≥0, t ≤ T →
      (∫⁻ w : InputPaths (n + 1), ∫⁻ y : TodaState n,
        ENNReal.ofReal (Real.exp (-∑ i : Fin (n + 1),
          (Real.exp (y i - (x i.castSucc + w i.castSucc t)) +
            Real.exp ((x i.succ + w i.succ t) - y i))) *
          Real.exp (a * (‖(fun i => x i + w i t : TodaState (n + 1))‖ + ‖y‖)))
        ∂volume ∂(brownianInputLaw (n + 1) W)) ≤ ENNReal.ofReal B := by
  -- Bound the link at each upper endpoint, then use the free Brownian moment.
  obtain ⟨C, D, hC, hD, hfiber⟩ := toda_cancelled_terminal_link_majorant n a ha
  obtain ⟨E, hE, hfree⟩ := toda_free_endpoint_exp_moment (n + 1) W hW T D hD x
  refine ⟨C * E, mul_nonneg hC hE, ?_⟩
  intro t ht
  let z := fun w : InputPaths (n + 1) => (fun i => x i + w i t : TodaState (n + 1))
  let g := fun w : InputPaths (n + 1) => C * Real.exp (D * ‖z w‖)
  let F := fun (w : InputPaths (n + 1)) (y : TodaState n) =>
    ENNReal.ofReal (Real.exp (-∑ i : Fin (n + 1),
      (Real.exp (y i - (z w) i.castSucc) + Real.exp ((z w) i.succ - y i))) *
      Real.exp (a * (‖z w‖ + ‖y‖)))
  have hg0 (w : InputPaths (n + 1)) : 0 ≤ g w := mul_nonneg hC (Real.exp_nonneg _)
  have hg : Integrable g (brownianInputLaw (n + 1) W) := (hfree t ht).1.const_mul C
  have hinner (w : InputPaths (n + 1)) :
      (∫⁻ y, F w y ∂volume) ≤ ENNReal.ofReal (g w) := by
    have hpos (y : TodaState n) : 0 ≤
        Real.exp (-∑ i : Fin (n + 1),
          (Real.exp (y i - (z w) i.castSucc) + Real.exp ((z w) i.succ - y i))) *
          Real.exp (a * (‖z w‖ + ‖y‖)) := by
      positivity
    -- Integrate the fiber pointwise at the actual random upper endpoint.
    rw [← ofReal_integral_eq_lintegral_ofReal (hfiber (z w)).1 (ae_of_all _ hpos)]
    exact ENNReal.ofReal_le_ofReal (hfiber (z w)).2
  have hmajor := lintegral_inner_majorant volume (brownianInputLaw (n + 1) W) F
    (fun _ => 1) g (fun _ => by norm_num) hg0 (by simpa only [one_mul] using hg) hinner
  have houter : (∫ w, g w ∂(brownianInputLaw (n + 1) W)) ≤ C * E := by
    dsimp only [g]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hfree t ht).2 hC
  -- Apply Tonelli's comparison and the uniform free-driver bound.
  calc
    _ = ∫⁻ w, ENNReal.ofReal 1 * (∫⁻ y, F w y ∂volume)
        ∂(brownianInputLaw (n + 1) W) := by simp only [ENNReal.ofReal_one, one_mul, F, z]
    _ ≤ ENNReal.ofReal (∫ w, 1 * g w ∂(brownianInputLaw (n + 1) W)) := hmajor
    _ ≤ ENNReal.ofReal (C * E) := ENNReal.ofReal_le_ofReal (by simpa only [one_mul] using houter)



/-- The initial link and the free joint endpoint have a finite uniform
moment, by `toda_initial_link_joint_majorant` and
`toda_joint_endpoint_exp_moment`. -/
theorem toda_cancelled_joint_brownian_link_lintegral_bound (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (T : ℝ≥0) (a : ℝ) (ha : 0 ≤ a) (x : TodaState (n + 1)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ≥0, t ≤ T →
      let S := fun (y : TodaState n) (v : InputPaths n) =>
        (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
          (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
            (continuous_pi fun i => continuous_const.add
              ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
          C(Set.Iic t, EuclideanSpace ℝ (Fin (n + 1))))
      let H := fun (y : TodaState n) (v : InputPaths n) (b : C(ℝ≥0, ℝ)) =>
        (Classical.choose (exists_toda_row_lift_path n) t x (S y v)
          (RowLiftAux.scalarArc 0 t b) ⟨t, le_rfl⟩,
            (fun i => S y v ⟨t, le_rfl⟩ i : TodaState n))
      (∫⁻ y : TodaState n, ENNReal.ofReal (Real.exp (-∑ i : Fin (n + 1),
        (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)))) *
        (∫⁻ v : InputPaths n, ∫⁻ b : C(ℝ≥0, ℝ),
          ENNReal.ofReal (Real.exp (a * (‖(H y v b).1‖ + ‖(H y v b).2‖)))
          ∂W.toMeasure ∂(brownianInputLaw n W)) ∂volume) ≤ ENNReal.ofReal B := by
  -- Integrate the free joint endpoint estimate against the initial link.
  obtain ⟨A, D, hA, hD, hm⟩ := toda_joint_endpoint_exp_moment n W hW T a ha
  obtain ⟨C, E, hC, hE, hlink⟩ := toda_initial_link_joint_majorant n A D hA hD
  refine ⟨C * Real.exp (E * ‖x‖), mul_nonneg hC (Real.exp_nonneg _), ?_⟩
  intro t ht S H
  let r := fun y : TodaState n => Real.exp (-∑ i : Fin (n + 1),
    (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)))
  let g := fun y : TodaState n => A * Real.exp (D * (‖x‖ + ‖y‖))
  let F := fun (y : TodaState n) (p : InputPaths n × C(ℝ≥0, ℝ)) =>
    ENNReal.ofReal (Real.exp (a * (‖(H y p.1 p.2).1‖ + ‖(H y p.1 p.2).2‖)))
  have hinner (y : TodaState n) :
      (∫⁻ p, F y p ∂((brownianInputLaw n W).prod W.toMeasure)) ≤ ENNReal.ofReal (g y) := by
    let f := fun p : InputPaths n × C(ℝ≥0, ℝ) => Real.exp (a * (‖(H y p.1 p.2).1‖ + ‖(H y p.1 p.2).2‖))
    have hf0 (p : InputPaths n × C(ℝ≥0, ℝ)) : 0 ≤ f p := by
      dsimp only [f]
      exact Real.exp_nonneg _
    rw [← ofReal_integral_eq_lintegral_ofReal (hm x y t ht).1 (ae_of_all _ hf0)]
    exact ENNReal.ofReal_le_ofReal (hm x y t ht).2
  have hmajor := lintegral_inner_majorant ((brownianInputLaw n W).prod W.toMeasure)
    volume F r g (fun _ => Real.exp_nonneg _)
    (fun _ => mul_nonneg hA (Real.exp_nonneg _)) (hlink x).1 hinner
  have hmeas (y : TodaState n) : Measurable (F y) := by
    have hH : Measurable (fun p : InputPaths n × C(ℝ≥0, ℝ) => H y p.1 p.2) :=
      (toda_row_lift_endpoint_joint_measurable n).comp
        (show Measurable (fun p : InputPaths n × C(ℝ≥0, ℝ) => (t, ((x, y), p))) by fun_prop)
    exact (((hH.fst.norm.add hH.snd.norm).const_mul a).exp).ennreal_ofReal
  -- Tonelli identifies the iterated free-driver integral with the product law.
  calc
    _ = ∫⁻ y, ENNReal.ofReal (r y) *
        (∫⁻ p, F y p ∂((brownianInputLaw n W).prod W.toMeasure)) ∂volume := by
      apply lintegral_congr
      intro y
      rw [lintegral_prod _ (hmeas y).aemeasurable]
    _ ≤ ENNReal.ofReal (∫ y, r y * g y ∂volume) := hmajor
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hlink x).2



/-- The upper-first law from `toda_row_link_upper_brownian_weight` has a
uniform exponential moment after cancelling the terminal lower value. -/
theorem toda_cancelled_upper_first_exp_moment (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (ψU : TodaState (n + 1) → ℝ) (ψL : TodaState n → ℝ)
    (hUc : Continuous ψU) (hLc : Continuous ψL)
    (hU : ∀ x, whittaker_value (n + 1) x (ψU x))
    (hL : ∀ y, whittaker_value n y (ψL y))
    (Λ : Kernel (TodaState (n + 1)) (TodaState (n + 1) × TodaState n))
    (K : ℝ≥0 → Kernel (TodaState (n + 1)) (TodaState (n + 1)))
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
    (T : ℝ≥0) (a : ℝ) (ha : 0 ≤ a) (x : TodaState (n + 1)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ≥0, t ≤ T →
      Integrable (fun z : TodaState (n + 1) × TodaState n =>
        Real.exp (a * (‖z.1‖ + ‖z.2‖)) / ψL z.2) ((Kernel.comp Λ (K t)) x) ∧
      (∫ z, Real.exp (a * (‖z.1‖ + ‖z.2‖)) / ψL z.2 ∂((Kernel.comp Λ (K t)) x)) ≤ B := by
  obtain ⟨B, hB, hbound⟩ := toda_cancelled_upper_brownian_link_lintegral_bound n W hW T a ha x
  have hp : 0 < ψU x := (hU x).2.1
  refine ⟨(1 / ψU x) * B, mul_nonneg (by positivity) hB, ?_⟩
  intro t ht
  let f := fun z : TodaState (n + 1) × TodaState n => Real.exp (a * (‖z.1‖ + ‖z.2‖)) / ψL z.2
  have hf : Measurable f := (((measurable_fst.norm.add measurable_snd.norm).const_mul a).exp).div (hLc.measurable.comp measurable_snd)
  have hweight := (toda_row_link_upper_brownian_weight n W ψU ψL hUc hLc hU Λ K
    hfiber hK (fun z => ENNReal.ofReal (f z)) hf.ennreal_ofReal t x).2
  let F := fun (w : InputPaths (n + 1)) (y : TodaState n) =>
    ENNReal.ofReal (Real.exp (-∑ i : Fin (n + 1),
      (Real.exp (y i - (x i.castSucc + w i.castSucc t)) +
        Real.exp ((x i.succ + w i.succ t) - y i))) *
      Real.exp (a * (‖(fun i => x i + w i t : TodaState (n + 1))‖ + ‖y‖)))
  let c := ENNReal.ofReal (1 / ψU x)
  -- Cancel the positive terminal lower value, then bound the killing factor by one.
  have hpoint (w : InputPaths (n + 1)) (y : TodaState n) :
      ENNReal.ofReal
        (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin (n + 1),
          Real.exp ((x i.succ + w i.succ s.toNNReal) -
            (x i.castSucc + w i.castSucc s.toNNReal)))) *
          Real.exp (-∑ i : Fin (n + 1),
            (Real.exp (y i - (x i.castSucc + w i.castSucc t)) +
              Real.exp ((x i.succ + w i.succ t) - y i))) * ψL y / ψU x) *
        ENNReal.ofReal (f ((fun i => x i + w i t), y)) ≤ c * F w y := by
    let k := Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin (n + 1),
      Real.exp ((x i.succ + w i.succ s.toNNReal) -
        (x i.castSucc + w i.castSucc s.toNNReal))))
    have hk : k ≤ 1 := (row_lift_killing_factor_le_one (n + 1) t x w).2.2
    have hk0 : 0 ≤ k := Real.exp_nonneg _
    have hl : 0 ≤ ψL y := (hL y).2.1.le
    dsimp only [c, F, f]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ k * _ * ψL y / ψU x),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / ψU x)]
    apply ENNReal.ofReal_le_ofReal
    have he : 0 ≤ Real.exp (-∑ i : Fin (n + 1),
      (Real.exp (y i - (x i.castSucc + w i.castSucc t)) +
        Real.exp ((x i.succ + w i.succ t) - y i))) := Real.exp_nonneg _
    have hf0 : 0 ≤ Real.exp (a * (‖(fun i => x i + w i t : TodaState (n + 1))‖ + ‖y‖)) := Real.exp_nonneg _
    have hne : ψL y ≠ 0 := ne_of_gt (hL y).2.1
    have hh := mul_le_mul_of_nonneg_right hk (mul_nonneg he hf0)
    convert mul_le_mul_of_nonneg_left hh (show 0 ≤ 1 / ψU x by positivity) using 1 <;>
      field_simp
  have hlim : (∫⁻ z, ENNReal.ofReal (f z) ∂((Kernel.comp Λ (K t)) x)) ≤
      ENNReal.ofReal ((1 / ψU x) * B) := by
    rw [hweight]
    calc
      _ ≤ ∫⁻ w, ∫⁻ y, c * F w y ∂volume ∂(brownianInputLaw (n + 1) W) :=
        lintegral_mono fun w => lintegral_mono fun y => hpoint w y
      _ = c * (∫⁻ w, ∫⁻ y, F w y ∂volume ∂(brownianInputLaw (n + 1) W)) := by
        simp_rw [lintegral_const_mul' c _ (by dsimp [c]; exact ENNReal.ofReal_ne_top)]
      _ ≤ c * ENNReal.ofReal B := mul_le_mul' le_rfl (hbound t ht)
      _ = _ := (ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / ψU x)).symm
  exact integrable_of_lintegral_bound _ f hf (fun z => div_nonneg (Real.exp_nonneg _) (hL z.2).2.1.le) _
    (mul_nonneg (by positivity) hB) hlim



/-- The actual finite-start row-lift and upper-first laws from
`exists_toda_row_link_two_brownian_weights` have uniform exponential endpoint
moments after cancelling the terminal lower Whittaker value, including at time zero. -/
theorem exists_toda_two_curve_cancelled_exp_moments (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    let ψL := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let P := Classical.choose (exists_finite_start_toda_row_lift_joint_dynkin n W hW)
    ∃ (ψU : TodaState (n + 1) → ℝ)
      (K : ℝ≥0 → Kernel (TodaState (n + 1)) (TodaState (n + 1)))
      (Λ : Kernel (TodaState (n + 1)) (TodaState (n + 1) × TodaState n)),
      (∀ x, whittaker_value (n + 1) x (ψU x)) ∧
      is_conservative_transition_semigroup (n + 1) K ∧ IsMarkovKernel Λ ∧
      (∀ t, IsMarkovKernel (P t)) ∧
      (∀ x, Λ x = ((volume : Measure (TodaState n)).withDensity (fun y =>
        ENNReal.ofReal (Real.exp (-∑ i : Fin (n + 1),
          (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψL y / ψU x))).map
            (fun y => (x, y))) ∧
      (∀ (t : ℝ≥0) (x : TodaState (n + 1)), K t x =
        Measure.map (fun w : InputPaths (n + 1) => fun i => x i + w i t)
          ((brownianInputLaw (n + 1) W).withDensity (fun w => ENNReal.ofReal
            (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin (n + 1),
              Real.exp ((x i.succ + w i.succ s.toNNReal) -
                (x i.castSucc + w i.castSucc s.toNNReal)))) *
                  ψU (fun i => x i + w i t) / ψU x)))) ∧
      ∀ (T : ℝ≥0) (x : TodaState (n + 1)) (a : ℝ), 0 ≤ a →
        ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ≥0, t ≤ T →
          let f := fun z : TodaState (n + 1) × TodaState n =>
            Real.exp (a * (‖z.1‖ + ‖z.2‖)) / ψL z.2
          Integrable f ((Kernel.comp (P t) Λ) x) ∧
          (∫ z, f z ∂((Kernel.comp (P t) Λ) x)) ≤ B ∧
          Integrable f ((Kernel.comp Λ (K t)) x) ∧
          (∫ z, f z ∂((Kernel.comp Λ (K t)) x)) ≤ B := by
  intro ψL P
  -- Use the common witnesses and the literal finite-start row lift.
  obtain ⟨ψU, K, Λ, hUc, hU, hLc, hL, hsem, hΛ, hP, hfiber, hK, hweights⟩ :=
    exists_toda_row_link_two_brownian_weights n W hW
  refine ⟨ψU, K, Λ, hU, hsem, hΛ, hP, hfiber, hK, ?_⟩
  intro T x a ha
  obtain ⟨B₁, hB₁, hbound₁⟩ :=
    toda_cancelled_joint_brownian_link_lintegral_bound n W hW T a ha x
  obtain ⟨B₂, hB₂, hbound₂⟩ :=
    toda_cancelled_upper_first_exp_moment n W hW ψU ψL hUc.continuous hLc.continuous hU hL
      Λ K hfiber hK T a ha x
  have hp : 0 < ψU x := (hU x).2.1
  let b := (1 / ψU x) * B₁
  refine ⟨max b B₂, le_trans hB₂ (le_max_right _ _), ?_⟩
  intro t ht f
  have hf : Measurable f := (((measurable_fst.norm.add measurable_snd.norm).const_mul a).exp).div (hLc.continuous.measurable.comp measurable_snd)
  have hw := (hweights t x (fun z => ENNReal.ofReal (f z)) hf.ennreal_ofReal).2.2.1
  let S := fun (y : TodaState n) (v : InputPaths n) =>
    (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
      (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
        (continuous_pi fun i => continuous_const.add
          ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
      C(Set.Iic t, EuclideanSpace ℝ (Fin (n + 1))))
  let H := fun (y : TodaState n) (v : InputPaths n) (w : C(ℝ≥0, ℝ)) =>
    (Classical.choose (exists_toda_row_lift_path n) t x (S y v)
      (RowLiftAux.scalarArc 0 t w) ⟨t, le_rfl⟩,
        (fun i => S y v ⟨t, le_rfl⟩ i : TodaState n))
  let r := fun y : TodaState n => Real.exp (-∑ i : Fin (n + 1),
    (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i)))
  let F := fun (y : TodaState n) (v : InputPaths n) (w : C(ℝ≥0, ℝ)) =>
    ENNReal.ofReal (Real.exp (a * (‖(H y v w).1‖ + ‖(H y v w).2‖)))
  let c := ENNReal.ofReal (1 / ψU x)
  -- Cancel the positive terminal lower value, then drop the killing factor.
  have hpoint (y : TodaState n) (v : InputPaths n) (w : C(ℝ≥0, ℝ)) :
      ENNReal.ofReal (r y * Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ s.toNNReal) -
          (y i.castSucc + v i.castSucc s.toNNReal)))) *
        ψL (fun i => y i + v i t) / ψU x) * ENNReal.ofReal (f (H y v w)) ≤
          c * (ENNReal.ofReal (r y) * F y v w) := by
    let k := Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ s.toNNReal) -
        (y i.castSucc + v i.castSucc s.toNNReal))))
    have hk : k ≤ 1 := (row_lift_killing_factor_le_one n t y v).2.2
    have hk0 : 0 ≤ k := Real.exp_nonneg _
    have hr : 0 ≤ r y := Real.exp_nonneg _
    have hl : 0 ≤ ψL (H y v w).2 := (hL _).2.1.le
    have hf0 : 0 ≤ Real.exp (a * (‖(H y v w).1‖ + ‖(H y v w).2‖)) := Real.exp_nonneg _
    have heq : (fun i => y i + v i t : TodaState n) = (H y v w).2 := by
      ext i
      change y i + v i t = y i + v i (0 + t)
      rw [zero_add]
    rw [heq]
    dsimp only [c, F, f]
    rw [← ENNReal.ofReal_mul hr,
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / ψU x),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ r y * k * ψL (H y v w).2 / ψU x)]
    apply ENNReal.ofReal_le_ofReal
    have hne : ψL (H y v w).2 ≠ 0 := ne_of_gt (hL _).2.1
    have hh := mul_le_mul_of_nonneg_right hk (mul_nonneg hr hf0)
    convert mul_le_mul_of_nonneg_left hh (show 0 ≤ 1 / ψU x by positivity) using 1 <;>
      field_simp
  -- Tonelli combines the initial link with the free joint endpoint estimate.
  have hlim : (∫⁻ z, ENNReal.ofReal (f z) ∂((Kernel.comp (P t) Λ) x)) ≤
      ENNReal.ofReal b := by
    rw [hw]
    calc
      _ ≤ ∫⁻ y, ∫⁻ v, ∫⁻ w, c * (ENNReal.ofReal (r y) * F y v w)
          ∂W.toMeasure ∂(brownianInputLaw n W) ∂volume :=
        lintegral_mono fun y => lintegral_mono fun v => lintegral_mono fun w => hpoint y v w
      _ = c * (∫⁻ y, ENNReal.ofReal (r y) *
          (∫⁻ v, ∫⁻ w, F y v w ∂W.toMeasure ∂(brownianInputLaw n W)) ∂volume) := by
        simp_rw [lintegral_const_mul' c _ (by dsimp [c]; exact ENNReal.ofReal_ne_top),
          lintegral_const_mul' (ENNReal.ofReal (r _)) _ ENNReal.ofReal_ne_top]
      _ ≤ c * ENNReal.ofReal B₁ := mul_le_mul' le_rfl (hbound₁ t ht)
      _ = ENNReal.ofReal b := (ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / ψU x)).symm
  -- The finite nonnegative bound supplies real integrability for both laws.
  have hfirst := integrable_of_lintegral_bound _ f hf (fun z => div_nonneg (Real.exp_nonneg _) (hL z.2).2.1.le) b
    (mul_nonneg (by positivity) hB₁) hlim
  obtain ⟨hsecond, hsecondbound⟩ := hbound₂ t ht
  exact ⟨hfirst.1, hfirst.2.trans (le_max_left _ _), hsecond,
    hsecondbound.trans (le_max_right _ _)⟩

end PathLaws.Polymer.OCY
