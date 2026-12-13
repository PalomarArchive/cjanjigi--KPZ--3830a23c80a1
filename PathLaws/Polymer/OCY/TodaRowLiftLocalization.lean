module

public import PathLaws.Polymer.OCY.TodaRowLiftPath

@[expose] public section

/-! # Local path estimates for the finite-start Toda row lift

O'Connell, Section 8: the coordinate integral equations identify the correction
to the shared free drivers. Localization uses the continuous solution map on
one fixed compact horizon.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PathLaws.Polymer.OCY

open RowLiftAux

/-- O'Connell, Section 8: for pinned lower and scalar inputs, the chosen
upper row differs from the free terminal state by the triangular drift
integral, with its coordinate integrability certificates. -/
theorem toda_row_lift_pinned_integral (n : ℕ) (t : ℝ≥0)
    (x : TodaState (n + 1)) (y : TodaState n)
    (v : InputPaths n) (w : C(ℝ≥0, ℝ))
    (hv : ∀ i, v i 0 = 0) (hw : w 0 = 0) :
    let F := Classical.choose (exists_toda_row_lift_path n)
    let p : C(Iic t, EuclideanSpace ℝ (Fin (n + 1))) :=
      ⟨fun u => WithLp.toLp 2 (fun i => y i + v i u.1),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp continuous_subtype_val))⟩
    let b := fun (u : Iic t) (i : Fin (n + 1)) =>
      Real.exp (F t x p (scalarArc 0 t w) u i.succ - (y i + v i u.1))
    let d : Iic t → TodaState (n + 1) := fun u =>
      (Fin.snoc (b u) 0 : TodaState (n + 1)) - Fin.cons 0 (b u)
    ∀ j : Fin (n + 2),
      Integrable (fun u : Iic t => d u j) (occupationTimeMeasure t) ∧
      F t x p (scalarArc 0 t w) ⟨t, le_rfl⟩ j =
        (x + (Fin.snoc (fun i => v i t) (w t) : TodaState (n + 1))) j +
          ∫ u : Iic t, d u j ∂occupationTimeMeasure t := by
  intro F p b d j
  -- Specialize the coordinate certificate of the actual chosen solution.
  have hi := (Classical.choose_spec (exists_toda_row_lift_path n)).2.2.2.1
    t x p (scalarArc 0 t w) ⟨t, le_rfl⟩ j
  -- Brownian pinning changes the prescribed increments into the free formula.
  have hD : (Fin.snoc (fun i => p ⟨t, le_rfl⟩ i - p ⟨0, t.2⟩ i)
      (scalarArc 0 t w ⟨t, le_rfl⟩ - scalarArc 0 t w ⟨0, t.2⟩) :
        TodaState (n + 1)) = Fin.snoc (fun i => v i t) (w t) := by
    funext j
    cases j using Fin.lastCases with
    | cast i =>
      simp only [Fin.snoc_castSucc]
      change (y i + v i t) - (y i + v i 0) = v i t
      rw [hv i, add_zero, add_sub_cancel_left]
    | last =>
      simp only [Fin.snoc_last]
      change (w (0 + t) - w 0) - (w (0 + 0) - w 0) = w t
      rw [zero_add, zero_add, sub_self, sub_zero, hw, sub_zero]
  change Integrable (fun u : Iic t => d u j) (occupationTimeMeasure t) ∧
    F t x p (scalarArc 0 t w) ⟨t, le_rfl⟩ j = x j +
      (Fin.snoc (fun i => p ⟨t, le_rfl⟩ i - p ⟨0, t.2⟩ i)
        (scalarArc 0 t w ⟨t, le_rfl⟩ - scalarArc 0 t w ⟨0, t.2⟩) :
          TodaState (n + 1)) j + ∫ u : Iic t, d u j ∂occupationTimeMeasure t at hi
  rw [hD] at hi
  exact hi

/-- O'Connell, Section 8: on a fixed horizon, the triangular drift of the
chosen solution is continuous jointly in the input arcs and elapsed time.
Its value at zero inputs and zero time is the initial triangular drift. -/
theorem toda_row_lift_drift_continuousAt_zero (n : ℕ)
    (z : TodaState (n + 1) × TodaState n) :
    let A := C(Iic (1 : ℝ≥0), TodaState n)
    let B := C(Iic (1 : ℝ≥0), ℝ)
    let F := Classical.choose (exists_toda_row_lift_path n)
    let p := fun a : A =>
      (⟨fun u => WithLp.toLp 2 (z.2 + a u),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_const.add a.continuous)⟩ :
        C(Iic (1 : ℝ≥0), EuclideanSpace ℝ (Fin (n + 1))))
    let b := fun (au : (A × B) × Iic (1 : ℝ≥0)) (i : Fin (n + 1)) =>
      Real.exp (F 1 z.1 (p au.1.1) au.1.2 au.2 i.succ -
        (z.2 i + au.1.1 au.2 i))
    let d := fun au =>
      (Fin.snoc (b au) 0 : TodaState (n + 1)) - Fin.cons 0 (b au)
    ContinuousAt d ((0, 0), ⟨0, zero_le_one⟩) ∧
      d ((0, 0), ⟨0, zero_le_one⟩) =
        (Fin.snoc (fun i => Real.exp (z.1 i.succ - z.2 i)) 0 : TodaState (n + 1)) -
          Fin.cons 0 (fun i => Real.exp (z.1 i.succ - z.2 i)) := by
  intro A B F p b d
  -- Continuous dependence and terminal evaluation control the drift jointly.
  have hp : Continuous p := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
      (continuous_const.add continuous_eval)
  have hF := (Classical.choose_spec (exists_toda_row_lift_path n)).1 1
  have hX : Continuous (fun au : (A × B) × Iic (1 : ℝ≥0) =>
      F 1 z.1 (p au.1.1) au.1.2 au.2) :=
    continuous_eval.comp ((hF.comp (continuous_const.prodMk
      ((hp.comp continuous_fst.fst).prodMk continuous_fst.snd))).prodMk continuous_snd)
  have hb (i : Fin (n + 1)) : Continuous (fun au => b au i) :=
    (((continuous_apply i.succ).comp hX).sub
      (continuous_const.add ((continuous_apply i).comp
        (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd))))).rexp
  have hd : Continuous d := by
    apply continuous_pi
    intro j
    have hs : Continuous (fun au : (A × B) × Iic (1 : ℝ≥0) =>
        (Fin.snoc (b au) 0 : TodaState (n + 1)) j) := by
      cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using (continuous_const : Continuous (fun _ :
          (A × B) × Iic (1 : ℝ≥0) => (0 : ℝ)))
      | cast i => simpa only [Fin.snoc_castSucc] using hb i
    have hc : Continuous (fun au : (A × B) × Iic (1 : ℝ≥0) =>
        (Fin.cons 0 (b au) : TodaState (n + 1)) j) := by
      cases j using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using (continuous_const : Continuous (fun _ :
          (A × B) × Iic (1 : ℝ≥0) => (0 : ℝ)))
      | succ i => simpa only [Fin.cons_succ] using hb i
    exact hs.sub hc
  refine ⟨hd.continuousAt, ?_⟩
  have hzero := (Classical.choose_spec (exists_toda_row_lift_path n)).2.1
    1 z.1 (p 0) 0
  change (Fin.snoc (b ((0, 0), ⟨0, zero_le_one⟩)) 0 : TodaState (n + 1)) -
    Fin.cons 0 (b ((0, 0), ⟨0, zero_le_one⟩)) = _
  have hbzero : b ((0, 0), ⟨0, zero_le_one⟩) =
      fun i => Real.exp (z.1 i.succ - z.2 i) := by
    funext i
    change Real.exp (F 1 z.1 (p 0) 0 ⟨0, zero_le_one⟩ i.succ - (z.2 i + 0)) = _
    rw [hzero, add_zero]
  rw [hbzero]

/-- O'Connell, Section 8: stopping both drivers at the elapsed time allows
the chosen row map to be evaluated on horizon one. Prefix coherence makes
its value at every elapsed point equal to the original shorter solution. -/
theorem toda_row_lift_stopped_prefix (n : ℕ) (T t : ℝ≥0) (ht : t ≤ T)
    (x : TodaState (n + 1)) (y : TodaState n)
    (v : InputPaths n) (w : C(ℝ≥0, ℝ)) :
    let F := Classical.choose (exists_toda_row_lift_path n)
    let p := fun (q : ℝ≥0) =>
      (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (min u.1 t)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_subtype_val.min continuous_const)))⟩ :
        C(Iic q, EuclideanSpace ℝ (Fin (n + 1))))
    let a : C(Iic T, ℝ) :=
      ⟨fun u => w (min u.1 t) - w 0,
        ((w.continuous.comp (continuous_subtype_val.min continuous_const)).sub
          continuous_const)⟩
    ∀ u : Iic t,
      F T x (p T) a ⟨u.1, u.2.trans ht⟩ =
        F t x (p t) (scalarArc 0 t w) u := by
  obtain ⟨q, rfl⟩ := exists_add_of_le ht
  intro F p a u
  -- Restrict the stopped drivers along the literal prefix in the certificate.
  have hcoh := (Classical.choose_spec (exists_toda_row_lift_path n)).2.2.2.2 t q x
  have hpre := (hcoh (p (t + q)) a).1
  have hp : (p (t + q)).comp
      (⟨fun r : Iic t => ⟨r.1, r.2.trans ht⟩,
        continuous_subtype_val.subtype_mk _⟩ : C(Iic t, Iic (t + q))) = p t := by
    apply ContinuousMap.ext
    intro r
    rfl
  have ha : a.comp
      (⟨fun r : Iic t => ⟨r.1, r.2.trans ht⟩,
        continuous_subtype_val.subtype_mk _⟩ : C(Iic t, Iic (t + q))) =
        scalarArc 0 t w := by
    apply ContinuousMap.ext
    intro r
    change w (min r.1 t) - w 0 = w (0 + r.1) - w 0
    rw [show min r.1 t = r.1 from min_eq_left r.2, zero_add]
  have he := congrArg (fun h : C(Iic t, TodaState (n + 1)) => h u) hpre
  change F (t + q) x (p (t + q)) a ⟨u.1, u.2.trans ht⟩ = _ at he
  rw [hp, ha] at he
  exact he

/-- O'Connell, Section 8: an average of the coordinate drift stays within
the same uniform error of its initial value. The occupation measure has
mass exactly equal to elapsed time. -/
theorem row_lift_drift_average_bound (t : ℝ≥0) (ht : 0 < t)
    (g : Iic t → ℝ) (hg : Integrable g (occupationTimeMeasure t))
    (c ε : ℝ) (hgc : ∀ u, ‖g u - c‖ ≤ ε) :
    ‖(∫ u, g u ∂occupationTimeMeasure t) / (t : ℝ) - c‖ ≤ ε := by
  have hmass := FeynmanKacRegularityAux.occupationTimeMeasure_real_univ t
  -- Subtract the constant drift before bounding its time integral.
  have hbound : ‖∫ u, (g u - c) ∂occupationTimeMeasure t‖ ≤ (t : ℝ) * ε := by
    calc
      _ ≤ ∫ u, ‖g u - c‖ ∂occupationTimeMeasure t := norm_integral_le_integral_norm _
      _ ≤ ∫ _u : Iic t, ε ∂occupationTimeMeasure t :=
        integral_mono (hg.sub (integrable_const c)).norm (integrable_const ε) hgc
      _ = (t : ℝ) * ε := by rw [integral_const, hmass, smul_eq_mul]
  have hreal : (0 : ℝ) < t := ht
  rw [integral_sub hg (integrable_const c), integral_const, hmass, smul_eq_mul] at hbound
  have he : (∫ u, g u ∂occupationTimeMeasure t) / (t : ℝ) - c =
      ((∫ u, g u ∂occupationTimeMeasure t) - (t : ℝ) * c) / (t : ℝ) := by
    field_simp
  rw [he, norm_div, Real.norm_eq_abs (t : ℝ), abs_of_pos hreal]
  exact (div_le_iff₀ hreal).2 (hbound.trans_eq (mul_comm _ _))

/-- O'Connell, Section 8: the mean of a continuous coordinate drift on a
shrinking occupation interval converges to its starting value. Clamping
retains the compact path domain and both time-integrability certificates. -/
theorem row_lift_coordinate_average_tendsto (T : ℝ≥0) (g : C(Iic T, ℝ)) :
    (∀ q : ℝ≥0,
      Integrable (fun u : Iic q => g (rowClamp T (u.1 : ℝ))) (occupationTimeMeasure q) ∧
      IntervalIntegrable (fun r : ℝ => g (rowClamp T r)) volume 0 (q : ℝ)) ∧
    Tendsto (fun t : ℝ =>
      (∫ u : Iic t.toNNReal, g (rowClamp T (u.1 : ℝ))
        ∂occupationTimeMeasure t.toNNReal) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (g ⟨0, T.coe_nonneg⟩)) := by
  have hc : Continuous (fun r : ℝ => g (rowClamp T r)) :=
    g.continuous.comp (rowClamp T).continuous
  have hcert (q : ℝ≥0) :=
    FeynmanKacRegularityAux.occupation_integral_eq_interval _ hc q
  refine ⟨fun q => ⟨(hcert q).1, (hcert q).2.1⟩, ?_⟩
  -- The fundamental theorem identifies the limit of shrinking time averages.
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable 0 0) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hzero : rowClamp T 0 = ⟨0, T.coe_nonneg⟩ := by
    apply Subtype.ext
    change min (0 : ℝ).toNNReal T = 0
    rw [Real.toNNReal_zero, min_eq_left (show (0 : ℝ≥0) ≤ T from bot_le)]
  have hm : Tendsto (fun t : ℝ => (∫ r : ℝ in 0..t, g (rowClamp T r)) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (g ⟨0, T.coe_nonneg⟩)) := by
    simpa only [zero_add, intervalIntegral.integral_same, sub_zero, smul_eq_mul,
      div_eq_mul_inv, mul_comm, hzero] using hd.tendsto_slope_zero_right
  apply hm.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [(hcert t.toNNReal).2.2, Real.coe_toNNReal t (show 0 ≤ t from le_of_lt ht)]

/-- O'Connell, Section 8: along each fixed pair of driving arcs, the upper
correction divided by time converges to its initial triangular drift. This
uses the coordinate integral equations of the actual chosen path map. -/
theorem toda_row_lift_scaled_displacement_tendsto (n : ℕ)
    (x : TodaState (n + 1))
    (p : C(Iic (1 : ℝ≥0), EuclideanSpace ℝ (Fin (n + 1))))
    (w : C(Iic (1 : ℝ≥0), ℝ)) :
    let F := Classical.choose (exists_toda_row_lift_path n)
    let D : Iic (1 : ℝ≥0) → TodaState (n + 1) := fun u =>
      Fin.snoc (fun i => p u i - p ⟨0, zero_le_one⟩ i)
        (w u - w ⟨0, zero_le_one⟩)
    let b₀ := fun i : Fin (n + 1) => Real.exp (x i.succ - p ⟨0, zero_le_one⟩ i)
    Tendsto (fun t : ℝ => t⁻¹ •
      (F 1 x p w (rowClamp 1 t) - (x + D (rowClamp 1 t))))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((Fin.snoc b₀ 0 : TodaState (n + 1)) - Fin.cons 0 b₀)) := by
  intro F D b₀
  let b := fun (u : Iic (1 : ℝ≥0)) (i : Fin (n + 1)) =>
    Real.exp (F 1 x p w u i.succ - p u i)
  let d : Iic (1 : ℝ≥0) → TodaState (n + 1) := fun u =>
    (Fin.snoc (b u) 0 : TodaState (n + 1)) - Fin.cons 0 (b u)
  have hb : Continuous b := continuous_pi fun i =>
    (((continuous_apply i.succ).comp (F 1 x p w).continuous).sub
      ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).comp p.continuous)).rexp
  have hs : Continuous (fun u : Iic (1 : ℝ≥0) =>
      (Fin.snoc (b u) 0 : TodaState (n + 1))) := hb.finSnoc continuous_const
  have hc : Continuous (fun u : Iic (1 : ℝ≥0) =>
      (Fin.cons 0 (b u) : TodaState (n + 1))) := continuous_const.finCons hb
  have hd : Continuous d := hs.sub hc
  have hzero := (Classical.choose_spec (exists_toda_row_lift_path n)).2.1 1 x p w
  have hd₀ : d ⟨0, zero_le_one⟩ =
      (Fin.snoc b₀ 0 : TodaState (n + 1)) - Fin.cons 0 b₀ := by
    dsimp only [d, b, b₀]
    rw [hzero]
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t.toNNReal ≤ 1 := by
    have h : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      (eventually_lt_nhds (show (0 : ℝ) < 1 from zero_lt_one)).filter_mono nhdsWithin_le_nhds
    exact h.mono fun t ht => Real.toNNReal_le_iff_le_coe.mpr ht.le
  apply tendsto_pi_nhds.2
  intro j
  let g : C(Iic (1 : ℝ≥0), ℝ) := ⟨fun u => d u j, (continuous_apply j).comp hd⟩
  -- Each coordinate correction is an average of its continuous drift.
  have hm := (row_lift_coordinate_average_tendsto 1 g).2
  change Tendsto _ _ (𝓝 (d ⟨0, zero_le_one⟩ j)) at hm
  rw [hd₀] at hm
  apply hm.congr'
  filter_upwards [hsmall] with t ht
  let u : Iic (1 : ℝ≥0) := ⟨t.toNNReal, ht⟩
  have hu : rowClamp 1 t = u := by
    apply Subtype.ext
    exact min_eq_left ht
  have hclamp (v : Iic t.toNNReal) :
      rowClamp 1 (v.1 : ℝ) = (⟨v.1, v.2.trans ht⟩ : Iic (1 : ℝ≥0)) := by
    apply Subtype.ext
    change min (v.1 : ℝ).toNNReal 1 = v.1
    rw [Real.toNNReal_coe]
    exact min_eq_left (show v.1 ≤ (1 : ℝ≥0) from v.2.trans ht)
  have he : (∫ v : Iic t.toNNReal, g (rowClamp 1 (v.1 : ℝ))
      ∂occupationTimeMeasure t.toNNReal) =
      ∫ v : Iic t.toNNReal, d ⟨v.1, v.2.trans ht⟩ j
        ∂occupationTimeMeasure t.toNNReal :=
    integral_congr_ae (ae_of_all _ fun v => congrArg (fun r => d r j) (hclamp v))
  have hi := (Classical.choose_spec (exists_toda_row_lift_path n)).2.2.2.1 1 x p w u j
  change Integrable (fun v : Iic t.toNNReal => d ⟨v.1, v.2.trans ht⟩ j)
      (occupationTimeMeasure t.toNNReal) ∧
    F 1 x p w u j = x j + D u j +
      ∫ v : Iic t.toNNReal, d ⟨v.1, v.2.trans ht⟩ j ∂occupationTimeMeasure t.toNNReal at hi
  change (∫ v : Iic t.toNNReal, g (rowClamp 1 (v.1 : ℝ))
      ∂occupationTimeMeasure t.toNNReal) / t =
    t⁻¹ * (F 1 x p w (rowClamp 1 t) j - (x j + D (rowClamp 1 t) j))
  rw [he, hu, hi.2]
  ring

/-- O'Connell, Section 8: the local Taylor step for the drift comparison.
When two terminal states approach the same start and their displacement
divided by elapsed time converges, the compact test difference has the
corresponding first derivative. Continuous differentiability supplies the
uniform remainder estimate between the two terminal states. -/
theorem row_lift_test_tendsto_of_scaled_displacement
    {α E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : Filter α) (X H : α → E) (τ : α → ℝ) (z d : E)
    (f : E → ℝ) (hf : ContDiff ℝ ∞ f)
    (hX : Tendsto X l (𝓝 z)) (hH : Tendsto H l (𝓝 z))
    (hd : Tendsto (fun a => (τ a)⁻¹ • (X a - H a)) l (𝓝 d)) :
    Tendsto (fun a => (f (X a) - f (H a)) / τ a) l (𝓝 (fderiv ℝ f z d)) := by
  -- Continuous differentiability bounds the remainder between both endpoints.
  have hr := (hf.hasStrictFDerivAt (by norm_num)).isLittleO.comp_tendsto
    (hX.prodMk_nhds hH)
  have hs := (Asymptotics.isBigO_refl (fun a => (τ a)⁻¹) l).smul_isLittleO hr
  have hzero : Tendsto (fun a => (τ a)⁻¹ *
      (f (X a) - f (H a) - fderiv ℝ f z (X a - H a))) l (𝓝 0) := by
    exact (Asymptotics.isLittleO_one_iff ℝ).1 (hs.trans_isBigO (hd.isBigO_one ℝ))
  have hlinear := (fderiv ℝ f z).continuous.tendsto d |>.comp hd
  have heq (a : α) : (f (X a) - f (H a)) / τ a =
      (τ a)⁻¹ * (f (X a) - f (H a) - fderiv ℝ f z (X a - H a)) +
        fderiv ℝ f z ((τ a)⁻¹ • (X a - H a)) := by
    rw [map_smul]
    simp only [smul_eq_mul, div_eq_mul_inv]
    ring
  simpa only [Function.comp_apply, ← heq, zero_add] using hzero.add hlinear

/-- O'Connell, Section 8: on each fixed pair of compact driving arcs, the
smooth test difference between the lifted and free terminal states, divided
by elapsed time, converges to the initial triangular directional derivative. -/
theorem toda_row_lift_path_test_tendsto (n : ℕ)
    (x : TodaState (n + 1))
    (p : C(Iic (1 : ℝ≥0), EuclideanSpace ℝ (Fin (n + 1))))
    (w : C(Iic (1 : ℝ≥0), ℝ))
    (f : TodaState (n + 1) × TodaState n → ℝ) (hf : ContDiff ℝ ∞ f) :
    let F := Classical.choose (exists_toda_row_lift_path n)
    let Y := fun u : Iic (1 : ℝ≥0) => (fun i => p u i : TodaState n)
    let D : Iic (1 : ℝ≥0) → TodaState (n + 1) := fun u =>
      Fin.snoc (fun i => p u i - p ⟨0, zero_le_one⟩ i)
        (w u - w ⟨0, zero_le_one⟩)
    let b₀ := fun i : Fin (n + 1) => Real.exp (x i.succ - p ⟨0, zero_le_one⟩ i)
    let d₀ := (Fin.snoc b₀ 0 : TodaState (n + 1)) - Fin.cons 0 b₀
    Tendsto (fun t : ℝ =>
      (f (F 1 x p w (rowClamp 1 t), Y (rowClamp 1 t)) -
        f (x + D (rowClamp 1 t), Y (rowClamp 1 t))) / t)
      (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ f (x, Y ⟨0, zero_le_one⟩) (d₀, (0 : TodaState n)))) := by
  intro F Y D b₀ d₀
  have hY : Continuous Y := continuous_pi fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).comp p.continuous
  have hD : Continuous D := (hY.sub continuous_const).finSnoc
    (w.continuous.sub continuous_const)
  have hD₀ : D ⟨0, zero_le_one⟩ = 0 := by
    funext j
    cases j using Fin.lastCases with
    | last => simp only [D, Fin.snoc_last, sub_self, Pi.zero_apply]
    | cast i => simp only [D, Fin.snoc_castSucc, sub_self, Pi.zero_apply]
  have hclamp₀ : rowClamp 1 0 = (⟨0, zero_le_one⟩ : Iic (1 : ℝ≥0)) := by
    apply Subtype.ext
    change min (0 : ℝ).toNNReal (1 : ℝ≥0) = 0
    rw [Real.toNNReal_zero, min_eq_left zero_le_one]
  have hclamp : Tendsto (rowClamp 1) (𝓝[>] (0 : ℝ))
      (𝓝 (⟨0, zero_le_one⟩ : Iic (1 : ℝ≥0))) := by
    have h : Tendsto (rowClamp 1) (𝓝[>] (0 : ℝ)) (𝓝 (rowClamp 1 0)) :=
      ((rowClamp 1).continuous.tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [hclamp₀] at h
  have hzero := (Classical.choose_spec (exists_toda_row_lift_path n)).2.1 1 x p w
  change F 1 x p w ⟨0, zero_le_one⟩ = x at hzero
  have hX : Tendsto (fun t : ℝ => (F 1 x p w (rowClamp 1 t), Y (rowClamp 1 t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (x, Y ⟨0, zero_le_one⟩)) := by
    have h := (((F 1 x p w).continuous.prodMk hY).tendsto ⟨0, zero_le_one⟩).comp hclamp
    simpa only [Function.comp_def, hzero] using h
  have hH : Tendsto (fun t : ℝ => (x + D (rowClamp 1 t), Y (rowClamp 1 t)))
      (𝓝[>] (0 : ℝ)) (𝓝 (x, Y ⟨0, zero_le_one⟩)) := by
    have hHc : Continuous (fun u : Iic (1 : ℝ≥0) => (x + D u, Y u)) :=
      (continuous_const.add hD).prodMk hY
    have h := (hHc.tendsto ⟨0, zero_le_one⟩).comp hclamp
    simpa only [Function.comp_def, hD₀, add_zero] using h
  have hd := toda_row_lift_scaled_displacement_tendsto n x p w
  have hpair : Tendsto (fun t : ℝ => t⁻¹ •
      ((F 1 x p w (rowClamp 1 t), Y (rowClamp 1 t)) -
        (x + D (rowClamp 1 t), Y (rowClamp 1 t))))
      (𝓝[>] (0 : ℝ)) (𝓝 (d₀, (0 : TodaState n))) := by
    change Tendsto (fun t : ℝ =>
      (t⁻¹ • (F 1 x p w (rowClamp 1 t) - (x + D (rowClamp 1 t))),
        t⁻¹ • (Y (rowClamp 1 t) - Y (rowClamp 1 t)))) _ _
    simpa only [sub_self, smul_zero] using
      hd.prodMk_nhds (tendsto_const_nhds (x := (0 : TodaState n)))
  exact row_lift_test_tendsto_of_scaled_displacement _ _ _ id _ _ f hf hX hH hpair

/-- O'Connell, Section 8: on a neighborhood of zero driving arcs, the
upper correction is bounded by a fixed constant times elapsed time. The
bound holds simultaneously at every elapsed point of the fixed horizon. -/
theorem toda_row_lift_local_correction_bound (n : ℕ)
    (z : TodaState (n + 1) × TodaState n) :
    let A := C(Iic (1 : ℝ≥0), TodaState n)
    let B := C(Iic (1 : ℝ≥0), ℝ)
    let F := Classical.choose (exists_toda_row_lift_path n)
    let p := fun a : A =>
      (⟨fun u => WithLp.toLp 2 (z.2 + a u),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_const.add a.continuous)⟩ :
        C(Iic (1 : ℝ≥0), EuclideanSpace ℝ (Fin (n + 1))))
    let D := fun (a : A) (w : B) (u : Iic (1 : ℝ≥0)) =>
      (Fin.snoc (fun i => a u i - a ⟨0, zero_le_one⟩ i)
        (w u - w ⟨0, zero_le_one⟩) : TodaState (n + 1))
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (a : A) (w : B) (u : Iic (1 : ℝ≥0)),
        ‖a‖ ≤ δ → ‖w‖ ≤ δ → (u.1 : ℝ) ≤ δ →
        ‖F 1 z.1 (p a) w u - (z.1 + D a w u)‖ ≤ C * (u.1 : ℝ) := by
  intro A B F p D
  let b := fun (au : (A × B) × Iic (1 : ℝ≥0)) (i : Fin (n + 1)) =>
    Real.exp (F 1 z.1 (p au.1.1) au.1.2 au.2 i.succ - (z.2 i + au.1.1 au.2 i))
  let d := fun au : (A × B) × Iic (1 : ℝ≥0) =>
    (Fin.snoc (b au) 0 : TodaState (n + 1)) - Fin.cons 0 (b au)
  let o : (A × B) × Iic (1 : ℝ≥0) := ((0, 0), ⟨0, zero_le_one⟩)
  have hdc : ContinuousAt d o := (toda_row_lift_drift_continuousAt_zero n z).1
  -- One neighborhood bounds the drift at every elapsed point of every small input.
  obtain ⟨r, hr, hclose⟩ := Metric.continuousAt_iff.mp hdc 1 zero_lt_one
  let C := 1 + ‖d o‖
  have hC : 0 ≤ C := add_nonneg zero_le_one (norm_nonneg _)
  refine ⟨r / 2, half_pos hr, C, hC, ?_⟩
  intro a w u ha hw hu
  have hsmall (v : Iic u.1) :
      ‖d ((a, w), ⟨v.1, v.2.trans u.2⟩)‖ ≤ C := by
    have hv : (v.1 : ℝ) ≤ r / 2 :=
      (show (v.1 : ℝ) ≤ u.1 from v.2).trans hu
    have hdist : dist (((a, w), ⟨v.1, v.2.trans u.2⟩) :
        (A × B) × Iic (1 : ℝ≥0)) o < r := by
      rw [Prod.dist_eq, Prod.dist_eq]
      change max (max ‖a‖ ‖w‖) |(v.1 : ℝ) - 0| < r
      rw [sub_zero, abs_of_nonneg v.1.coe_nonneg]
      exact (max_le (max_le ha hw) hv).trans_lt (half_lt_self hr)
    have h := hclose hdist
    rw [dist_eq_norm] at h
    calc
      _ = ‖(d ((a, w), ⟨v.1, v.2.trans u.2⟩) - d o) + d o‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖d ((a, w), ⟨v.1, v.2.trans u.2⟩) - d o‖ + ‖d o‖ := norm_add_le _ _
      _ ≤ C := add_le_add h.le le_rfl
  have hD : (Fin.snoc (fun i => p a u i - p a ⟨0, zero_le_one⟩ i)
      (w u - w ⟨0, zero_le_one⟩) : TodaState (n + 1)) = D a w u := by
    funext j
    cases j using Fin.lastCases with
    | last => simp only [D, Fin.snoc_last]
    | cast i =>
      simp only [D, Fin.snoc_castSucc]
      change (z.2 i + a u i) - (z.2 i + a ⟨0, zero_le_one⟩ i) =
        a u i - a ⟨0, zero_le_one⟩ i
      ring
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC u.1.coe_nonneg)).2
  intro j
  -- Integrate the common drift bound using the certified coordinate equations.
  have hi := (Classical.choose_spec (exists_toda_row_lift_path n)).2.2.2.1 1 z.1 (p a) w u j
  change Integrable (fun v : Iic u.1 => d ((a, w), ⟨v.1, v.2.trans u.2⟩) j)
      (occupationTimeMeasure u.1) ∧
    F 1 z.1 (p a) w u j = z.1 j +
      (Fin.snoc (fun i => p a u i - p a ⟨0, zero_le_one⟩ i)
        (w u - w ⟨0, zero_le_one⟩) : TodaState (n + 1)) j +
      ∫ v : Iic u.1, d ((a, w), ⟨v.1, v.2.trans u.2⟩) j ∂occupationTimeMeasure u.1 at hi
  rw [hD] at hi
  have he : (F 1 z.1 (p a) w u - (z.1 + D a w u)) j =
      ∫ v : Iic u.1, d ((a, w), ⟨v.1, v.2.trans u.2⟩) j ∂occupationTimeMeasure u.1 := by
    change F 1 z.1 (p a) w u j - (z.1 j + D a w u j) = _
    rw [hi.2, add_sub_cancel_left]
  rw [he]
  have hbnd := norm_integral_le_of_norm_le_const (μ := occupationTimeMeasure u.1)
    (f := fun v : Iic u.1 => d ((a, w), ⟨v.1, v.2.trans u.2⟩) j)
    (ae_of_all _ fun v => (norm_le_pi_norm _ j).trans (hsmall v))
  rwa [FeynmanKacRegularityAux.occupationTimeMeasure_real_univ] at hbnd

/-- O'Connell, Section 8: literal prefix coherence identifies terminal
evaluation at a short horizon with evaluation of a fixed longer path. -/
theorem toda_row_lift_prefix_terminal (n : ℕ) (T t : ℝ≥0) (ht : t ≤ T)
    (x : TodaState (n + 1))
    (p : C(Iic T, EuclideanSpace ℝ (Fin (n + 1)))) (w : C(Iic T, ℝ)) :
    let F := Classical.choose (exists_toda_row_lift_path n)
    let pre : C(Iic t, Iic T) :=
      ⟨fun u => ⟨u.1, u.2.trans ht⟩, continuous_subtype_val.subtype_mk _⟩
    F T x p w ⟨t, ht⟩ = F t x (p.comp pre) (w.comp pre) ⟨t, le_rfl⟩ := by
  obtain ⟨q, rfl⟩ := exists_add_of_le ht
  intro F pre
  exact congrArg (fun h : C(Iic t, TodaState (n + 1)) => h ⟨t, le_rfl⟩)
    ((Classical.choose_spec (exists_toda_row_lift_path n)).2.2.2.2 t q x p w).1

/-- O'Connell, Section 8: pinned full driving paths give the triangular
directional derivative for the actual short-horizon test difference. -/
theorem toda_row_lift_input_test_tendsto (n : ℕ)
    (z : TodaState (n + 1) × TodaState n)
    (v : InputPaths n) (w : C(ℝ≥0, ℝ))
    (hv : ∀ i, v i 0 = 0) (hw : w 0 = 0)
    (f : TodaState (n + 1) × TodaState n → ℝ) (hf : ContDiff ℝ ∞ f) :
    let F := Classical.choose (exists_toda_row_lift_path n)
    let p := fun t : ℝ≥0 =>
      (⟨fun u => WithLp.toLp 2 (fun i => z.2 i + v i u.1),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp continuous_subtype_val))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let b := fun i : Fin (n + 1) => Real.exp (z.1 i.succ - z.2 i)
    let d := (Fin.snoc b 0 : TodaState (n + 1)) - Fin.cons 0 b
    Tendsto (fun t : ℝ =>
      (f (F t.toNNReal z.1 (p t.toNNReal)
          (RowLiftAux.scalarArc 0 t.toNNReal w) ⟨t.toNNReal, le_rfl⟩,
            ((fun i => z.2 i + v i t.toNNReal) : TodaState n)) -
        f (z.1 + (Fin.snoc (fun i => v i t.toNNReal) (w t.toNNReal) :
          TodaState (n + 1)), ((fun i => z.2 i + v i t.toNNReal) : TodaState n))) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ f z (d, (0 : TodaState n)))) := by
  intro F p b d
  have h := toda_row_lift_path_test_tendsto n z.1 (p 1)
    (RowLiftAux.scalarArc 0 1 w) f hf
  have hy : (fun i => p 1 ⟨0, zero_le_one⟩ i : TodaState n) = z.2 := by
    funext i
    change z.2 i + v i 0 = z.2 i
    rw [hv i, add_zero]
  dsimp only at h
  rw [hy] at h
  have hb : (fun i : Fin (n + 1) =>
      Real.exp (z.1 i.succ - p 1 ⟨0, zero_le_one⟩ i)) = b := by
    funext i
    rw [show p 1 ⟨0, zero_le_one⟩ i = z.2 i from congrFun hy i]
  rw [hb] at h
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t.toNNReal ≤ 1 :=
    ((eventually_lt_nhds (show (0 : ℝ) < 1 from zero_lt_one)).filter_mono
      nhdsWithin_le_nhds).mono fun t ht => Real.toNNReal_le_iff_le_coe.mpr ht.le
  apply h.congr'
  filter_upwards [hsmall] with t ht
  have hclamp : RowLiftAux.rowClamp 1 t = (⟨t.toNNReal, ht⟩ : Iic (1 : ℝ≥0)) := by
    apply Subtype.ext
    exact min_eq_left ht
  rw [hclamp]
  have he := toda_row_lift_prefix_terminal n 1 t.toNNReal ht z.1 (p 1)
    (RowLiftAux.scalarArc 0 1 w)
  change F 1 z.1 (p 1) (RowLiftAux.scalarArc 0 1 w) ⟨t.toNNReal, ht⟩ =
    F t.toNNReal z.1 (p t.toNNReal)
      (RowLiftAux.scalarArc 0 t.toNNReal w) ⟨t.toNNReal, le_rfl⟩ at he
  rw [he]
  have hD : (Fin.snoc (fun i => p 1 ⟨t.toNNReal, ht⟩ i - p 1 ⟨0, zero_le_one⟩ i)
      (RowLiftAux.scalarArc 0 1 w ⟨t.toNNReal, ht⟩ -
        RowLiftAux.scalarArc 0 1 w ⟨0, zero_le_one⟩) : TodaState (n + 1)) =
      Fin.snoc (fun i => v i t.toNNReal) (w t.toNNReal) := by
    funext j
    cases j using Fin.lastCases with
    | last => simp only [Fin.snoc_last, RowLiftAux.scalarArc, ContinuousMap.coe_mk,
        zero_add, hw, sub_zero]
    | cast i =>
      simp only [Fin.snoc_castSucc]
      change (z.2 i + v i t.toNNReal) - (z.2 i + v i 0) = v i t.toNNReal
      rw [hv i, add_zero, add_sub_cancel_left]
  rw [hD]
  rfl

end PathLaws.Polymer.OCY
