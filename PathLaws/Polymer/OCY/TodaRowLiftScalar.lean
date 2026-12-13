module

public import PathLaws.Polymer.OCY.EnsembleAux
public import PathLaws.Brownian.FeynmanKacRegularity.ContinuousPaths
public import PathLaws.Brownian.FeynmanKacRegularity.PathCalculus

@[expose] public section

/-! # The finite-start triangular Toda equations

The positive-factor calculation and the pinned scalar Brownian restart supply
the scalar ingredients for O’Connell’s triangular equations in Section 8.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace PathLaws.Polymer.OCY.RowLiftAux

/-- O’Connell, Section 8: Clamp real times to the compact path domain, preserving every elapsed point. -/
def rowClamp (t : ℝ≥0) : C(ℝ, Iic t) :=
  ⟨fun r => ⟨min r.toNNReal t, min_le_right _ _⟩,
    (continuous_real_toNNReal.min continuous_const).subtype_mk _⟩

private theorem rowClamp_coe {t : ℝ≥0} (u : Iic t) :
    rowClamp t (u.1 : ℝ) = u := by
  apply Subtype.ext
  exact (congrArg (fun r => min r t) Real.toNNReal_coe).trans (min_eq_left u.2)

/-- O’Connell, Section 8: The continuous running primitive retains its real-interval integrability certificate. -/
noncomputable def rowPrimitiveData (t : ℝ≥0) (f : C(Iic t, ℝ)) :
    {F : C(Iic t, ℝ) // ∀ u : Iic t,
      IntervalIntegrable (fun r => f (rowClamp t r)) volume 0 (u.1 : ℝ) ∧
      F u = ∫ r in (0 : ℝ)..(u.1 : ℝ), f (rowClamp t r)} :=
  ⟨⟨fun u => ∫ r in (0 : ℝ)..(u.1 : ℝ), f (rowClamp t r),
    (intervalIntegral.continuous_primitive
      (fun a b => (f.continuous.comp (rowClamp t).continuous).intervalIntegrable a b) 0).comp
      (NNReal.continuous_coe.comp continuous_subtype_val)⟩,
    fun u => ⟨(f.continuous.comp (rowClamp t).continuous).intervalIntegrable 0 (u.1 : ℝ), rfl⟩⟩

/-- O’Connell, Section 8: The certified running primitive of a compact continuous scalar path. -/
noncomputable def rowPrimitive (t : ℝ≥0) (f : C(Iic t, ℝ)) : C(Iic t, ℝ) :=
  (rowPrimitiveData t f).1

/-- O’Connell, Section 8: A running primitive starts at zero, including a zero-length horizon. -/
theorem rowPrimitive_zero (t : ℝ≥0) (f : C(Iic t, ℝ)) :
    rowPrimitive t f ⟨0, t.2⟩ = 0 := intervalIntegral.integral_same

/-- O’Connell, Section 8: The running primitive equals the integral on the literal compact prefix, with integrability. -/
theorem rowPrimitive_occupation (t : ℝ≥0) (f : C(Iic t, ℝ)) (u : Iic t) :
    Integrable (fun v : Iic u.1 => f ⟨v.1, v.2.trans u.2⟩)
      (occupationTimeMeasure u.1) ∧
    rowPrimitive t f u = ∫ v : Iic u.1, f ⟨v.1, v.2.trans u.2⟩
      ∂occupationTimeMeasure u.1 := by
  have he := FeynmanKacRegularityAux.occupation_integral_eq_interval
    (fun r => f (rowClamp t r)) (f.continuous.comp (rowClamp t).continuous) u.1
  have hv (v : Iic u.1) : rowClamp t (v.1 : ℝ) = ⟨v.1, v.2.trans u.2⟩ :=
    rowClamp_coe ⟨v.1, v.2.trans u.2⟩
  simpa only [hv, rowPrimitive, rowPrimitiveData, ContinuousMap.coe_mk] using
    And.intro he.1 he.2.2.symm

/-- O’Connell, Section 8: Running primitives depend continuously on the input path in the continuous-map topology. -/
theorem continuous_rowPrimitive (t : ℝ≥0) : Continuous (rowPrimitive t) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun fu : C(Iic t, ℝ) × Iic t =>
    ∫ r in (0 : ℝ)..(fu.2.1 : ℝ), fu.1 (rowClamp t r))
  have hc : Continuous (fun fur : (C(Iic t, ℝ) × Iic t) × ℝ =>
      fur.1.1 (rowClamp t fur.2)) :=
    continuous_eval.comp (continuous_fst.fst.prodMk
      ((rowClamp t).continuous.comp continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hc
    (NNReal.continuous_coe.comp continuous_snd.subtype_val)

/-- O’Connell, Section 8: The positive factor is one plus the primitive of the exponential free input. -/
noncomputable def rowFactor (t : ℝ≥0) (a p : C(Iic t, ℝ)) : C(Iic t, ℝ) :=
  ContinuousMap.const _ 1 + rowPrimitive t (⟨fun u => Real.exp (a u - p u), by fun_prop⟩)

/-- O’Connell, Section 8: The exponential primitive is nonnegative, so its factor is strictly positive before taking a logarithm. -/
theorem rowFactor_pos (t : ℝ≥0) (a p : C(Iic t, ℝ)) (u : Iic t) :
    0 < rowFactor t a p u := by
  have hn : 0 ≤ ∫ r in (0 : ℝ)..(u.1 : ℝ),
      Real.exp (a (rowClamp t r) - p (rowClamp t r)) :=
    intervalIntegral.integral_nonneg_of_forall u.1.2 (fun _ => (Real.exp_pos _).le)
  exact add_pos_of_pos_of_nonneg zero_lt_one hn

/-- O’Connell, Section 8: Subtract the logarithm of the positive factor from the free scalar input. -/
noncomputable def rowScalar (t : ℝ≥0) (a p : C(Iic t, ℝ)) : C(Iic t, ℝ) :=
  a - ⟨fun u => Real.log (rowFactor t a p u),
    (rowFactor t a p).continuous.log (fun u => (rowFactor_pos t a p u).ne')⟩

/-- O’Connell, Section 8: The scalar correction preserves its prescribed initial value. -/
theorem rowScalar_zero (t : ℝ≥0) (a p : C(Iic t, ℝ)) :
    rowScalar t a p ⟨0, t.2⟩ = a ⟨0, t.2⟩ := by
  change a _ - Real.log (1 + rowPrimitive t _ _) = a _
  rw [rowPrimitive_zero, add_zero, Real.log_one, sub_zero]

/-- O’Connell, Section 8: The scalar correction depends jointly continuously on the free input and lower path. -/
theorem continuous_rowScalar (t : ℝ≥0) :
    Continuous (fun ap : C(Iic t, ℝ) × C(Iic t, ℝ) => rowScalar t ap.1 ap.2) := by
  have hexp : Continuous (fun ap : C(Iic t, ℝ) × C(Iic t, ℝ) =>
      (⟨fun u => Real.exp (ap.1 u - ap.2 u), by fun_prop⟩ : C(Iic t, ℝ))) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)).sub
      (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd))).rexp
  have hG : Continuous (fun ap : C(Iic t, ℝ) × C(Iic t, ℝ) =>
      rowFactor t ap.1 ap.2) := continuous_const.add ((continuous_rowPrimitive t).comp hexp)
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (continuous_eval.comp (continuous_fst.fst.prodMk continuous_snd)).sub
    ((continuous_eval.comp ((hG.comp continuous_fst).prodMk continuous_snd)).log
      (fun apu => (rowFactor_pos t apu.1.1 apu.1.2 apu.2).ne'))

/-- O’Connell, Section 8: The logarithmic correction supplies the negative exponential drift, with literal prefix integrability. -/
theorem rowScalar_integral (t : ℝ≥0) (a p : C(Iic t, ℝ)) (u : Iic t) :
    Integrable (fun v : Iic u.1 =>
      Real.exp (rowScalar t a p ⟨v.1, v.2.trans u.2⟩ - p ⟨v.1, v.2.trans u.2⟩))
      (occupationTimeMeasure u.1) ∧
    rowScalar t a p u = a u - ∫ v : Iic u.1,
      Real.exp (rowScalar t a p ⟨v.1, v.2.trans u.2⟩ - p ⟨v.1, v.2.trans u.2⟩)
      ∂occupationTimeMeasure u.1 := by
  -- Clamp only the continuous inputs; the running integral is differentiated on ℝ.
  let h : ℝ → ℝ := fun r => Real.exp (a (rowClamp t r) - p (rowClamp t r))
  have hh : Continuous h := by dsimp only [h]; fun_prop
  let G : ℝ → ℝ := fun r => 1 + ∫ v in (0 : ℝ)..r, h v
  have hG : Continuous G := continuous_const.add
    (intervalIntegral.continuous_primitive (fun c d => hh.intervalIntegrable c d) 0)
  have hpos (r : ℝ) (hr : 0 ≤ r) : 0 < G r :=
    add_pos_of_pos_of_nonneg zero_lt_one
      (intervalIntegral.integral_nonneg_of_forall hr (fun _ => (Real.exp_pos _).le))
  have hderiv (r : ℝ) (hr : 0 ≤ r) :
      HasDerivAt (fun r => Real.log (G r)) (h r / G r) r := by
    exact ((hh.integral_hasStrictDerivAt 0 r).hasDerivAt.const_add 1).log (hpos r hr).ne'
  -- Positivity precedes the logarithm and also certifies the FTC integrand.
  have hi : IntervalIntegrable (fun r => h r / G r) volume 0 (u.1 : ℝ) := by
    apply ContinuousOn.intervalIntegrable
    exact hh.continuousOn.div hG.continuousOn (fun r hr =>
      (hpos r ((uIcc_of_le u.1.2) ▸ hr).1).ne')
  have hlog := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hderiv r ((uIcc_of_le u.1.2) ▸ hr).1) hi
  have hz : G 0 = 1 := by simp only [G, intervalIntegral.integral_same, add_zero]
  have hf : Continuous (fun r : ℝ =>
      Real.exp (rowScalar t a p (rowClamp t r) - p (rowClamp t r))) := by fun_prop
  have he := FeynmanKacRegularityAux.occupation_integral_eq_interval _ hf u.1
  have hv (v : Iic u.1) : rowClamp t (v.1 : ℝ) = ⟨v.1, v.2.trans u.2⟩ :=
    rowClamp_coe ⟨v.1, v.2.trans u.2⟩
  refine ⟨by simpa only [hv] using he.1, ?_⟩
  have heq : (∫ r in (0 : ℝ)..(u.1 : ℝ),
      Real.exp (rowScalar t a p (rowClamp t r) - p (rowClamp t r))) =
      ∫ r in (0 : ℝ)..(u.1 : ℝ), h r / G r := by
    apply intervalIntegral.integral_congr
    intro r hr
    have hr0 : 0 ≤ r := ((uIcc_of_le u.1.2) ▸ hr).1
    have hrt : r.toNNReal ≤ t :=
      Real.toNNReal_le_iff_le_coe.mpr
        ((((uIcc_of_le u.1.2) ▸ hr).2).trans (NNReal.coe_le_coe.mpr u.2))
    have hc : ((rowClamp t r).1 : ℝ) = r := by
      change ((min r.toNNReal t : ℝ≥0) : ℝ) = r
      rw [min_eq_left hrt, Real.toNNReal_of_nonneg hr0]
      rfl
    change Real.exp ((a (rowClamp t r) - Real.log (rowFactor t a p (rowClamp t r))) -
      p (rowClamp t r)) = h r / G r
    have hfac : rowFactor t a p (rowClamp t r) = G r := by
      change 1 + (∫ v in (0 : ℝ)..((rowClamp t r).1 : ℝ), h v) = G r
      rw [hc]
    rw [hfac, sub_right_comm, Real.exp_sub, Real.exp_log (hpos r hr0)]
  rw [← heq, hz, Real.log_one, sub_zero] at hlog
  have he' := he.2.2
  simp only [hv] at he'
  rw [← he'] at hlog
  change a u - Real.log (G (u.1 : ℝ)) = a u - _
  rw [hlog]

/-- O’Connell, Section 8: Restrict a compact path by the literal closed-prefix inclusion. -/
def rowPrefix {E : Type*} [TopologicalSpace E] (s q : ℝ≥0)
    (f : C(Iic (s + q), E)) : C(Iic s, E) :=
  f.comp ⟨fun u : Iic s => ⟨u.1, u.2.trans (show s ≤ s + q from le_self_add)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- O’Connell, Section 8: Reindex the closed tail by adding the split time to each elapsed point. -/
def rowTail {E : Type*} [TopologicalSpace E] (s q : ℝ≥0)
    (f : C(Iic (s + q), E)) : C(Iic q, E) :=
  f.comp ⟨fun u : Iic q => ⟨s + u.1, add_le_add (le_refl s) u.2⟩,
    (continuous_const.add continuous_subtype_val).subtype_mk _⟩

/-- O’Connell, Section 8: Restriction preserves the running primitive on every closed prefix. -/
theorem rowPrimitive_prefix (s q : ℝ≥0) (f : C(Iic (s + q), ℝ)) :
    rowPrimitive s (rowPrefix s q f) = rowPrefix s q (rowPrimitive (s + q) f) := by
  apply ContinuousMap.ext
  intro u
  rw [(rowPrimitive_occupation s _ u).2]
  exact (rowPrimitive_occupation (s + q) f
    ⟨u.1, u.2.trans (show s ≤ s + q from le_self_add)⟩).2.symm

/-- O’Connell, Section 8: Split a running primitive at the restart time, retaining both interval endpoints. -/
theorem rowPrimitive_tail (s q : ℝ≥0) (f : C(Iic (s + q), ℝ)) (u : Iic q) :
    rowPrimitive (s + q) f ⟨s + u.1, add_le_add (le_refl s) u.2⟩ =
      rowPrimitive (s + q) f ⟨s, (show s ≤ s + q from le_self_add)⟩ +
        rowPrimitive q (rowTail s q f) u := by
  have hf : Integrable f (occupationTimeMeasure (s + q)) :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he := FeynmanKacRegularityAux.integral_prefix_add_interval f hf
    ⟨s, (show s ≤ s + q from le_self_add)⟩ ⟨s + u.1, add_le_add (le_refl s) u.2⟩
    (show s ≤ s + u.1 from le_self_add)
  rw [(rowPrimitive_occupation (s + q) f _).2,
    (rowPrimitive_occupation (s + q) f ⟨s, (show s ≤ s + q from le_self_add)⟩).2,
    (rowPrimitive_occupation q (rowTail s q f) u).2]
  convert! he using 1
  simp only [OccupationExponential.prefixTime, OccupationExponential.intervalTime]
  congr 1
  let H := fun r : ℝ≥0 => ∫ v : Iic r,
    f (rowClamp (s + q) ((s + v.1 : ℝ≥0) : ℝ)) ∂occupationTimeMeasure r
  calc
    _ = H u.1 := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro v
      exact (congrArg f (rowClamp_coe
        (⟨s + v.1, add_le_add (le_refl s) (v.2.trans u.2)⟩ : Iic (s + q)))).symm
    _ = H (s + u.1 - s) := congrArg H (add_tsub_cancel_left s u.1).symm
    _ = _ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro v
      exact congrArg f (rowClamp_coe (⟨s + v.1, by
        have hv := add_le_add (le_refl s) v.2
        rw [add_tsub_cancel_of_le (show s ≤ s + u.1 from le_self_add)] at hv
        exact hv.trans (add_le_add (le_refl s) u.2)⟩ : Iic (s + q)))

/-- O’Connell, Section 8: Restriction commutes with the scalar positive-factor construction. -/
theorem rowScalar_prefix (s q : ℝ≥0) (a p : C(Iic (s + q), ℝ)) :
    rowScalar s (rowPrefix s q a) (rowPrefix s q p) = rowPrefix s q (rowScalar (s + q) a p) := by
  have hG (u : Iic s) : rowFactor s (rowPrefix s q a) (rowPrefix s q p) u =
      rowFactor (s + q) a p ⟨u.1, u.2.trans (show s ≤ s + q from le_self_add)⟩ := by
    exact congrArg (fun f : C(Iic s, ℝ) => 1 + f u)
      (rowPrimitive_prefix s q (⟨fun v => Real.exp (a v - p v), by fun_prop⟩ :
        C(Iic (s + q), ℝ)))
  apply ContinuousMap.ext
  intro u
  change a _ - Real.log (rowFactor s _ _ u) = a _ - Real.log (rowFactor (s + q) _ _ _)
  rw [hG]
  rfl

private theorem rowScalar_tail (s q : ℝ≥0) (a p : C(Iic (s + q), ℝ)) :
    let c := rowFactor (s + q) a p ⟨s, (show s ≤ s + q from le_self_add)⟩
    rowScalar q (rowTail s q a - ContinuousMap.const _ (Real.log c)) (rowTail s q p) =
      rowTail s q (rowScalar (s + q) a p) := by
  intro c
  let a' := rowTail s q a - ContinuousMap.const _ (Real.log c)
  let p' := rowTail s q p
  let h : C(Iic (s + q), ℝ) := ⟨fun v => Real.exp (a v - p v), by fun_prop⟩
  have hc : 0 < c := rowFactor_pos (s + q) a p _
  have hfactor (u : Iic q) : rowFactor q a' p' u =
      rowFactor (s + q) a p ⟨s + u.1, add_le_add (le_refl s) u.2⟩ / c := by
    have hexp : rowPrimitive q
        (⟨fun v => Real.exp (a' v - p' v), by fun_prop⟩ : C(Iic q, ℝ)) u =
        rowPrimitive q (rowTail s q h) u / c := by
      rw [(rowPrimitive_occupation q _ u).2,
        (rowPrimitive_occupation q (rowTail s q h) u).2, ← integral_div]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro v
      change Real.exp ((a _ - Real.log c) - p _) = Real.exp (a _ - p _) / c
      rw [sub_right_comm, Real.exp_sub, Real.exp_log hc]
    have hsplit := rowPrimitive_tail s q h u
    change 1 + rowPrimitive q _ u = _
    rw [hexp]
    change 1 + rowPrimitive q (rowTail s q h) u / c =
      (1 + rowPrimitive (s + q) h ⟨s + u.1, add_le_add (le_refl s) u.2⟩) / c
    rw [hsplit]
    have hstart : c = 1 + rowPrimitive (s + q) h
        ⟨s, (show s ≤ s + q from le_self_add)⟩ := rfl
    apply (eq_div_iff hc.ne').mpr
    rw [add_mul, one_mul, div_mul_cancel₀ _ hc.ne', hstart]
    exact add_assoc _ _ _
  apply ContinuousMap.ext
  intro u
  change (a _ - Real.log c) - Real.log (rowFactor q a' p' u) =
    a _ - Real.log (rowFactor (s + q) a p _)
  rw [hfactor, Real.log_div (rowFactor_pos (s + q) a p _).ne' hc.ne']
  dsimp only [rowTail, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  ring

/-- O’Connell, Section 8: restarting a scalar coordinate shifts its free
input by its accumulated logarithmic correction. -/
theorem rowScalar_tail_offset (s q : ℝ≥0) (a p : C(Iic (s + q), ℝ)) :
    let r : Iic (s + q) := ⟨s, (show s ≤ s + q from le_self_add)⟩
    rowScalar q (rowTail s q a + ContinuousMap.const _ (rowScalar (s + q) a p r - a r))
      (rowTail s q p) = rowTail s q (rowScalar (s + q) a p) := by
  intro r
  have he : rowTail s q a + ContinuousMap.const _ (rowScalar (s + q) a p r - a r) =
      rowTail s q a - ContinuousMap.const _ (Real.log (rowFactor (s + q) a p r)) := by
    apply ContinuousMap.ext
    intro u
    change a _ + ((a r - Real.log (rowFactor (s + q) a p r)) - a r) = a _ - _
    simp only [ContinuousMap.const_apply]
    ring
  rw [he]
  exact rowScalar_tail s q a p

end PathLaws.Polymer.OCY.RowLiftAux

namespace PathLaws.Polymer.OCY.RowLiftAux

/-- O’Connell, Section 8: the additional Brownian input is pinned at the
beginning of its literal closed time arc. -/
def scalarArc (s q : ℝ≥0) (w : C(ℝ≥0, ℝ)) : C(Iic q, ℝ) :=
  ⟨fun u => w (s + u.1) - w s,
    (w.continuous.comp (continuous_const.add continuous_subtype_val)).sub continuous_const⟩

/-- O’Connell, Section 8: pinned scalar arcs are measurable observations. -/
theorem measurable_scalarArc (s q : ℝ≥0) : Measurable (scalarArc s q) :=
  ContinuousMap.measurable_iff_eval.2 fun u =>
    (ContinuousMap.measurable_eval (s + u.1)).sub (ContinuousMap.measurable_eval s)

/-- O’Connell, Section 8: the whole pinned scalar future arc is independent
of the whole scalar prefix and has the fresh pinned Brownian arc law. -/
theorem scalar_arc_restart (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) (s q : ℝ≥0) :
    W.toMeasure.map (fun w => (scalarArc 0 s w, scalarArc s q w)) =
      (W.toMeasure.map (scalarArc 0 s)).prod (W.toMeasure.map (scalarArc 0 q)) := by
  let P := Measure.pi (fun _ : Fin 1 => W.toMeasure)
  let ℱ := brownianVectorNaturalFiltration (ι := Fin 1)
  have hB := isBrownianVectorOn_pi_provider (fun _ : Fin 1 => W) (fun _ => hW) (s + q)
  let Z := FeynmanKacRegularityAux.vectorIncrementPathOn (ι := Fin 1) s q
  let U := fun v : Fin 1 → C(ℝ≥0, ℝ) => scalarArc 0 s (v 0)
  let V := fun v : Fin 1 → C(ℝ≥0, ℝ) => scalarArc s q (v 0)
  let c := fun (t : ℝ≥0) (p : C(Iic t, EuclideanSpace ℝ (Fin 1))) =>
    (⟨fun u => p u 0, (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp p.continuous⟩ :
      C(Iic t, ℝ))
  have hc (t : ℝ≥0) : Measurable (c t) :=
    ContinuousMap.measurable_iff_eval.2 fun u =>
      (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable.comp
        (ContinuousMap.measurable_eval u)
  -- The accepted vector theorem supplies the full future path law and independence.
  obtain ⟨hlaw, hindep⟩ :=
    FeynmanKacRegularityAux.vectorIncrementPathOn_law_indep hB s q le_rfl
  have hV : Measurable V := (measurable_scalarArc s q).comp (measurable_pi_apply 0)
  have hU : Measurable[ℱ s] U := by
    let : MeasurableSpace (Fin 1 → C(ℝ≥0, ℝ)) := ℱ s
    have hev (r : ℝ≥0) (hr : r ≤ s) : Measurable[ℱ s]
        (fun v : Fin 1 → C(ℝ≥0, ℝ) => v 0 r) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable.comp
        ((hB.adapted ⟨r, hr.trans (show s ≤ s + q from le_self_add)⟩).mono (ℱ.mono hr) le_rfl)
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    change Measurable[ℱ s] (fun v => v 0 (0 + u.1) - v 0 0)
    simp only [zero_add]
    exact measurable_sub.comp ((hev u.1 u.2).prodMk (hev 0 (show 0 ≤ s from zero_le)))
  have hVZ : Measurable[MeasurableSpace.comap Z inferInstance] V := by
    have hm : Measurable[MeasurableSpace.comap Z inferInstance] Z :=
      measurable_iff_comap_le.mpr le_rfl
    exact (hc q).comp hm
  have hi : IndepFun U V P :=
    (IndepFun_iff_Indep U V P).mpr
      (indep_of_indep_of_le hindep hVZ.comap_le hU.comap_le).symm
  have hp := hi.map_prod_eq_prod_map_map
    (hU.mono (ℱ.le s) le_rfl).aemeasurable hV.aemeasurable
  -- The zero convention identifies the unpinned reference arc with J(0,q).
  have hz : ∀ᵐ v ∂P, v 0 0 = 0 :=
    (measurePreserving_eval (fun _ : Fin 1 => W.toMeasure) 0).quasiMeasurePreserving.ae
      hW.eval_zero_ae_eq_zero
  have he : (fun v => c q (FeynmanKacRegularityAux.vectorPathOn q v)) =ᵐ[P]
      (fun v => scalarArc 0 q (v 0)) := by
    filter_upwards [hz] with v hv
    apply ContinuousMap.ext
    intro u
    change v 0 u.1 = v 0 (0 + u.1) - v 0 0
    rw [zero_add, hv, sub_zero]
  have hv : P.map V = P.map (fun v => scalarArc 0 q (v 0)) :=
    ((hlaw.comp (hc q)).map_eq).trans (Measure.map_congr he)
  have hproj : P.map (fun v : Fin 1 → C(ℝ≥0, ℝ) => v 0) = W.toMeasure :=
    (measurePreserving_piUnique (fun _ : Fin 1 => W.toMeasure)).map_eq
  have hmap {E : Type} [MeasurableSpace E] (f : C(ℝ≥0, ℝ) → E) (hf : Measurable f) :
      P.map (fun v => f (v 0)) = W.toMeasure.map f := by
    change P.map (f ∘ (fun v => v 0)) = W.toMeasure.map f
    rw [← Measure.map_map hf (measurable_pi_apply 0), hproj]
  rw [hv] at hp
  exact (hmap (fun w => (scalarArc 0 s w, scalarArc s q w))
    ((measurable_scalarArc 0 s).prodMk (measurable_scalarArc s q))).symm.trans
      (hp.trans (congrArg₂ Measure.prod (hmap _ (measurable_scalarArc 0 s))
        (hmap _ (measurable_scalarArc 0 q))))

end PathLaws.Polymer.OCY.RowLiftAux
