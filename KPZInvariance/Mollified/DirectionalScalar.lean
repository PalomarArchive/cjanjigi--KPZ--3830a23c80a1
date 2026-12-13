module

public import KPZInvariance.Mollified.DirectionalSections

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace KPZInvariance

/-- The residual spatial pairing is jointly measurable and has C¹ scalar
sections on its good residual set, as constructed in [BI-5.2]. -/
theorem measurable_residual_pairing {R : Type*} [MeasurableSpace R]
    (ν : StandardWienerLaw) (T : ℝ≥0)
    (L₀ : C(Icc (0 : ℝ) (T : ℝ), ℝ) → R → ℝ)
    (mL₀ : Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × R => L₀ q.1 q.2))
    (pL₀ : ∀ X r, 0 < L₀ X r)
    (c : C(Icc (0 : ℝ) (T : ℝ), ℝ) → ℝ) (mc : Measurable c)
    (M : ℝ) (hM : ∀ X, |c X| ≤ M) (f : SpatialTestFunction) (x₁ : ℝ) :
    let E := residualPolymerGoodSet ν T L₀ c f x₁
    ∃ Y : ℝ × E → ℝ, Measurable Y ∧
      (∀ a r, Y (a, r) = -(∫ x in residualPositiveStarts ν T L₀ c 0 r.1,
        deriv f.1 x * Real.log (shiftedPathPartition (referencePathLaw ν T x)
          (fun X => L₀ X r.1) c a).toReal)) ∧
      ∀ r, ContDiff ℝ 1 (fun a => Y (a, r)) := by
  intro E
  let Y : ℝ × E → ℝ := fun q => -(∫ x in residualPositiveStarts ν T L₀ c 0 q.2.1,
    deriv f.1 x * Real.log (shiftedPathPartition (referencePathLaw ν T x)
      (fun X => L₀ X q.2.1) c q.1).toReal)
  have mw : Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × (ℝ × E) =>
      shiftedPathWeight (fun X => L₀ X q.2.2.1) c q.2.1 q.1) :=
    (mL₀.comp (measurable_fst.prodMk (measurable_subtype_coe.comp measurable_snd.snd))).mul
      ((measurable_snd.fst.mul (mc.comp measurable_fst)).exp)
  have mz := lintegral_referencePathLaw_measurable T ν
    (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × (ℝ × E) => ENNReal.ofReal
      (shiftedPathWeight (fun X => L₀ X q.2.2.1) c q.2.1 q.1)) mw.ennreal_ofReal
  have mz₀ : Measurable (fun q : ℝ × (ℝ × E) => shiftedPathPartition
      (referencePathLaw ν T q.1) (fun X => L₀ X q.2.2.1) c 0) :=
    mz.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd.snd))
  have mV : MeasurableSet {q : ℝ × (ℝ × E) |
      q.1 ∈ residualPositiveStarts ν T L₀ c 0 q.2.2.1} :=
    (measurableSet_lt measurable_const mz₀).inter (measurableSet_lt mz₀ measurable_const)
  have mi := (((f.2.1.continuous_deriv (by simp)).measurable.comp measurable_fst).mul
    mz.ennreal_toReal.log).indicator mV
  have mY : Measurable Y := by
    convert (mi.stronglyMeasurable.integral_prod_left' (μ := (volume : Measure ℝ))).measurable.neg using 1
    funext q
    change -(∫ x in residualPositiveStarts ν T L₀ c 0 q.2.1, _) = -(_)
    congr 1
    have hsec : MeasurableSet (residualPositiveStarts ν T L₀ c 0 q.2.1) :=
      mV.preimage (measurable_prodMk_right (y := q))
    rw [← integral_indicator hsec]
    rfl
  refine ⟨Y, mY, fun _ _ => rfl, ?_⟩
  intro r
  obtain ⟨Y', hY', hy⟩ := (exists_shifted_pairing_c1_provider ν T
    (fun X => L₀ X r.1) c (mL₀.comp measurable_prodMk_right) (fun X => pL₀ X r.1)
    mc M hM f x₁ r.2).2
  have heq : (fun a => Y (a, r)) = Y' := funext fun a => (hy a).2.2.1.symm
  exact heq.symm ▸ hY'

/-- The zero-off-good-set normalized residual weight has measurable C¹ scalar
sections, the scalar representative construction of [BI-5.2]. -/
theorem measurable_residual_scalar_sections {R : Type*} [MeasurableSpace R]
    (ν : StandardWienerLaw) (T : ℝ≥0)
    (L₀ : C(Icc (0 : ℝ) (T : ℝ), ℝ) → R → ℝ)
    (mL₀ : Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × R => L₀ q.1 q.2))
    (pL₀ : ∀ X r, 0 < L₀ X r)
    (c : C(Icc (0 : ℝ) (T : ℝ), ℝ) → ℝ) (mc : Measurable c)
    (M : ℝ) (hM : ∀ X, |c X| ≤ M) (f : SpatialTestFunction) (x₁ : ℝ)
    (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (X₁ : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (Y : ℝ × residualPolymerGoodSet ν T L₀ c f x₁ → ℝ) (mY : Measurable Y)
    (hY : ∀ r, ContDiff ℝ 1 (fun a => Y (a, r))) :
    let E := residualPolymerGoodSet ν T L₀ c f x₁
    ∃ q : ℝ × R → ℝ, Measurable q ∧
      (∀ a (r : E), q (a, r.1) = F (Y (a, r)) *
        shiftedPathWeight (fun X => L₀ X r.1) c a X₁ /
          (shiftedPathPartition (referencePathLaw ν T x₁) (fun X => L₀ X r.1) c a).toReal) ∧
      (∀ a r, r ∉ E → q (a, r) = 0) ∧
      ∀ r, ContDiff ℝ 1 (fun a => q (a, r)) := by
  classical
  intro E
  let q : ℝ × R → ℝ := fun z => if hr : z.2 ∈ E then F (Y (z.1, ⟨z.2, hr⟩)) *
    shiftedPathWeight (fun X => L₀ X z.2) c z.1 X₁ /
      (shiftedPathPartition (referencePathLaw ν T x₁) (fun X => L₀ X z.2) c z.1).toReal else 0
  have mw : Measurable (fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × (ℝ × R) =>
      shiftedPathWeight (fun X => L₀ X z.2.2) c z.2.1 z.1) :=
    (mL₀.comp (measurable_fst.prodMk measurable_snd.snd)).mul
      ((measurable_snd.fst.mul (mc.comp measurable_fst)).exp)
  have mn : Measurable (fun z : ℝ × R => shiftedPathWeight (fun X => L₀ X z.2) c z.1 X₁) :=
    mw.comp (measurable_const.prodMk measurable_id)
  have mp : Measurable (fun z : ℝ × R =>
      (shiftedPathPartition (referencePathLaw ν T x₁) (fun X => L₀ X z.2) c z.1).toReal) :=
    ((lintegral_referencePathLaw_measurable T ν _ mw.ennreal_ofReal).comp
      (measurable_const.prodMk measurable_id)).ennreal_toReal
  have mE := measurable_residual_good_set ν T L₀ mL₀ c f x₁
  have mbranch : Measurable (fun z : {z : ℝ × R // z.2 ∈ E} =>
      F (Y (z.1.1, ⟨z.1.2, z.2⟩)) * shiftedPathWeight (fun X => L₀ X z.1.2) c z.1.1 X₁ /
        (shiftedPathPartition (referencePathLaw ν T x₁) (fun X => L₀ X z.1.2) c z.1.1).toReal) :=
    ((hF.continuous.measurable.comp (mY.comp
      (measurable_subtype_coe.fst.prodMk (measurable_subtype_coe.snd.subtype_mk)))).mul
      (mn.comp measurable_subtype_coe)).div (mp.comp measurable_subtype_coe)
  have mq : Measurable q := mbranch.dite
    (measurable_const : Measurable (fun _ : {z : ℝ × R // z.2 ∉ E} => (0 : ℝ)))
    (mE.preimage measurable_snd)
  refine ⟨q, mq, ?_, ?_, ?_⟩
  · intro a r
    exact dite_eq_left r.2
  · intro a r hr
    exact dite_eq_right hr
  · intro r
    by_cases hr : r ∈ E
    · have : IsProbabilityMeasure (referencePathLaw ν T x₁) := by unfold referencePathLaw; infer_instance
      have ml : Measurable (fun X => L₀ X r) := mL₀.comp measurable_prodMk_right
      have hi : Integrable (fun X => L₀ X r) (referencePathLaw ν T x₁) := by
        apply (lintegral_ofReal_ne_top_iff_integrable ml.aestronglyMeasurable
          (Filter.Eventually.of_forall fun X => (pL₀ X r).le)).mp
        have hh := hr.1.2.ne
        simpa only [shiftedPathPartition, shiftedPathWeight, zero_mul, Real.exp_zero, mul_one] using hh
      have hh := shifted_partition_log_density_derivatives_provider (referencePathLaw ν T x₁)
        (fun X => L₀ X r) c ml (fun X => pL₀ X r) hi mc M hM
      obtain ⟨_, _, _, _, _, _, hp⟩ := hh.2.2.2 0
      have heq : (fun a => q (a, r)) = fun a => F (Y (a, ⟨r, hr⟩)) *
          (shiftedPathWeight (fun X => L₀ X r) c a X₁ /
            (shiftedPathPartition (referencePathLaw ν T x₁) (fun X => L₀ X r) c a).toReal) := by
        funext a
        simp only [q, dite_eq_left hr, mul_div_assoc]
      rw [heq]
      exact (hF.comp (hY ⟨r, hr⟩)).mul (hp X₁).2.2.2.1
    · have heq : (fun a => q (a, r)) = fun _ => (0 : ℝ) := by
        funext a
        exact dite_eq_right hr
      rw [heq]
      exact contDiff_const

/-- A measurable residual pairing satisfying its integral formula has the
full scalar calculus characterization of [BI-5.2]. -/
theorem residual_pairing_spec {R : Type*} [MeasurableSpace R]
    (ν : StandardWienerLaw) (T : ℝ≥0)
    (L₀ : C(Icc (0 : ℝ) (T : ℝ), ℝ) → R → ℝ)
    (mL₀ : Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × R => L₀ q.1 q.2))
    (pL₀ : ∀ X r, 0 < L₀ X r)
    (c : C(Icc (0 : ℝ) (T : ℝ), ℝ) → ℝ) (mc : Measurable c)
    (M : ℝ) (hM : ∀ X, |c X| ≤ M) (f : SpatialTestFunction) (x₁ : ℝ)
    (Y : ℝ × residualPolymerGoodSet ν T L₀ c f x₁ → ℝ)
    (hY : ∀ a r, Y (a, r) = -(∫ x in residualPositiveStarts ν T L₀ c 0 r.1,
      deriv f.1 x * Real.log (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) c a).toReal)) :
    ∀ r, ContDiff ℝ 1 (fun a => Y (a, r)) ∧ ∀ a : ℝ,
      let V₀ := residualPositiveStarts ν T L₀ c 0 r.1
      residualPositiveStarts ν T L₀ c a r.1 = V₀ ∧
      IntegrableOn (fun x => deriv f.1 x * Real.log
        (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) c a).toReal) V₀ ∧
      Y (a, r) = -(∫ x in V₀, deriv f.1 x * Real.log
        (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) c a).toReal) ∧
      (∀ x ∈ V₀, Integrable (fun X => c X * shiftedPathWeight (fun X => L₀ X r.1) c a X /
        (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) c a).toReal) (referencePathLaw ν T x)) ∧
      IntegrableOn (fun x => deriv f.1 x * (∫ X, c X * shiftedPathWeight (fun X => L₀ X r.1) c a X /
        (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) c a).toReal ∂referencePathLaw ν T x)) V₀ ∧
      HasDerivAt (fun b => Y (b, r)) (-(∫ x in V₀, deriv f.1 x *
        (∫ X, c X * shiftedPathWeight (fun X => L₀ X r.1) c a X /
          (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) c a).toReal ∂referencePathLaw ν T x))) a ∧
      |deriv (fun b => Y (b, r)) a| ≤ M * ∫ x, |deriv f.1 x| := by
  intro r
  obtain ⟨Y', hY', hy⟩ := (exists_shifted_pairing_c1_provider ν T (fun X => L₀ X r.1) c
    (mL₀.comp measurable_prodMk_right) (fun X => pL₀ X r.1) mc M hM f x₁ r.2).2
  have heq : Y' = fun a => Y (a, r) := funext fun a => (hy a).2.2.1.trans (hY a r).symm
  rw [heq] at hY' hy
  exact ⟨hY', hy⟩

end KPZInvariance
