module

public import PathLaws.Polymer.OCY.TodaRowLiftTransition
public import PathLaws.Polymer.OCY.TodaRowLiftLocalization
public import PathLaws.Polymer.OCY.TodaRowLiftMaxTail

@[expose] public section

/-! # Compact test estimates for the finite-start Toda drift

O'Connell, Section 8: the common lower endpoint localizes both terminal
test values to one compact projection of the support.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PathLaws.Polymer.OCY

open RowLiftAux

/-- O'Connell, Section 8: localization of the normalized weighted test
difference under the original product Brownian law gives its triangular
directional derivative. Gaussian maximum tails remove the localization;
the killing-potential integrability certificates are retained. -/
theorem row_lift_weighted_test_integral_tendsto (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : Continuous ψ)
    (z : TodaState (n + 1) × TodaState n) (hψz : 0 < ψ z.2)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let F := Classical.choose (exists_toda_row_lift_path n)
    let p := fun (t : ℝ≥0) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => z.2 i + v i u.1),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp continuous_subtype_val))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let X := fun (t : ℝ≥0) (v : Ω) =>
      F t z.1 (p t v.1) (RowLiftAux.scalarArc 0 t v.2) ⟨t, le_rfl⟩
    let X' := fun (t : ℝ≥0) (v : Ω) =>
      z.1 + (Fin.snoc (fun i => v.1 i t) (v.2 t) : TodaState (n + 1))
    let Y := fun (t : ℝ≥0) (v : Ω) => ((fun i => z.2 i + v.1 i t) : TodaState n)
    let R := fun (t : ℝ≥0) (v : Ω) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((z.2 i.succ + v.1 i.succ r.toNNReal) -
          (z.2 i.castSucc + v.1 i.castSucc r.toNNReal)))) * ψ (Y t v) / ψ z.2
    let b := fun i : Fin (n + 1) => Real.exp (z.1 i.succ - z.2 i)
    let d := (Fin.snoc b 0 : TodaState (n + 1)) - Fin.cons 0 b
    let g := fun (t : ℝ≥0) (v : Ω) => R t v *
      (f (X t v, Y t v) - f (X' t v, Y t v))
    (∀ (t : ℝ≥0) (v : Ω), IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((z.2 i.succ + v.1 i.succ r.toNNReal) -
        (z.2 i.castSucc + v.1 i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    (∀ t : ℝ≥0, 0 < t → Integrable (g t) μ) ∧
    Tendsto (fun t : ℝ => (∫ v, g t.toNNReal v ∂μ) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ f z (d, (0 : TodaState n)))) := by
  classical
  intro Ω μ F p X X' Y R b d g
  have hX (t : ℝ≥0) : Measurable (X t) :=
    (row_lift_input_terminal_continuous n t z).measurable
  have hX' (t : ℝ≥0) : Measurable (X' t) := by
    apply Measurable.add measurable_const
    apply Measurable.of_eval
    intro j
    cases j using Fin.lastCases with
    | last =>
      simpa only [Fin.snoc_last, Function.comp_def] using
        ((ContinuousMap.measurable_eval t).comp (measurable_snd : Measurable (Prod.snd : Ω → _)))
    | cast i =>
      simpa only [Fin.snoc_castSucc, Function.comp_def] using ((ContinuousMap.measurable_eval t).comp
        ((measurable_pi_apply i).comp (measurable_fst : Measurable (Prod.fst : Ω → _))))
  obtain ⟨δ, hδ, C, hC, hcorr⟩ := toda_row_lift_input_correction_bound n z
  obtain ⟨D, hD, hdiff⟩ := row_lift_weighted_test_lipschitz_bound n ψ hψ z.2 hψz f hf hfc
  let E := fun (t : ℝ≥0) => {v : Ω | ∃ j : Fin (n + 2),
    δ ≤ pathAbsMax t (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v.1 v.2 j)}
  have hE (t : ℝ≥0) : MeasurableSet (E t) := by
    change MeasurableSet {v : Ω | ∃ j : Fin (n + 2),
      δ ≤ pathAbsMax t (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v.1 v.2 j)}
    simp only [ofPred_exists]
    apply MeasurableSet.iUnion
    intro j
    apply measurableSet_le measurable_const
    apply Measurable.norm
    apply (ContinuousMap.continuous_restrict (Icc 0 t)).measurable.comp
    cases j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using (measurable_snd : Measurable (Prod.snd : Ω → _))
    | cast i =>
      simpa only [Fin.snoc_castSucc, Function.comp_def] using
        ((measurable_pi_apply i).comp (measurable_fst : Measurable (Prod.fst : Ω → _)))
  obtain ⟨hpotential, hi, htail⟩ := row_lift_discarded_test_div_time_tendsto n ψ hψ z.2 hψz
    f hf.continuous hfc W hW X X' hX hX' δ hδ
  change (∀ t : ℝ≥0, 0 < t → Integrable (g t) μ ∧ IntegrableOn (g t) (E t) μ) at hi
  refine ⟨hpotential, fun t ht => (hi t ht).1, ?_⟩
  let c := fderiv ℝ f z (d, (0 : TodaState n))
  let G := fun (t : ℝ) => (E t.toNNReal)ᶜ.indicator (fun v => g t.toNNReal v / t)
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t.toNNReal ≤ 1 ∧ t ≤ δ := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
      (eventually_lt_nhds hδ).filter_mono nhdsWithin_le_nhds] with t ht ht₁ htδ
    exact ⟨ht, Real.toNNReal_le_iff_le_coe.mpr ht₁.le, htδ.le⟩
  have hpin := row_lift_inputs_zero_ae n W hW
  have hmeas : ∀ᶠ t : ℝ in 𝓝[>] 0, AEStronglyMeasurable (G t) μ := by
    filter_upwards [hsmall] with t ht
    exact (((hi t.toNNReal (Real.toNNReal_pos.mpr ht.1)).1.div_const t).aestronglyMeasurable).indicator
      (hE t.toNNReal).compl
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ v ∂μ, ‖G t v‖ ≤ D * C := by
    filter_upwards [hsmall] with t ht
    filter_upwards [hpin] with v hv
    by_cases he : v ∈ (E t.toNNReal)ᶜ
    · dsimp only [G]
      rw [indicator_of_mem he, norm_div, Real.norm_of_nonneg ht.1.le]
      have hmax : ∀ j : Fin (n + 2),
          pathAbsMax t.toNNReal (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v.1 v.2 j) ≤ δ := by
        intro j
        exact (lt_of_not_ge (fun hj => he ⟨j, hj⟩)).le
      have hc := hcorr t.toNNReal v.1 v.2 ht.2.1
        (by simpa only [Real.coe_toNNReal t ht.1.le] using ht.2.2) hv.1 hv.2 hmax
      have hd := hdiff _ (row_lift_killing_factor_le_one n t.toNNReal z.2 v.1).2.1.le
        (row_lift_killing_factor_le_one n t.toNNReal z.2 v.1).2.2
        (X t.toNNReal v) (X' t.toNNReal v) (Y t.toNNReal v)
      change ‖g t.toNNReal v‖ ≤ D * ‖X t.toNNReal v - X' t.toNNReal v‖ at hd
      rw [Real.coe_toNNReal t ht.1.le] at hc
      exact (div_le_iff₀ ht.1).2 ((hd.trans (mul_le_mul_of_nonneg_left hc hD)).trans_eq
        (mul_assoc D C t).symm)
    · dsimp only [G]
      rw [indicator_of_notMem he, norm_zero]
      exact mul_nonneg hD hC
  have hlim : ∀ᵐ v ∂μ, Tendsto (fun t : ℝ => G t v) (𝓝[>] 0) (𝓝 c) := by
    filter_upwards [hpin] with v hv
    have htest := toda_row_lift_input_test_tendsto n z v.1 v.2 hv.1 hv.2 f hf
    have hR := ((row_lift_density_continuous n ψ hψ z.2).2.comp
      (continuous_id.prodMk (continuous_const : Continuous (fun _ : ℝ≥0 => v)))).tendsto 0
    have hY₀ : Y 0 v = z.2 := by
      funext i
      exact (congrArg (fun r => z.2 i + r) (hv.1 i)).trans (add_zero _)
    change Tendsto (fun t : ℝ≥0 => R t v) (𝓝 0) (𝓝 (R 0 v)) at hR
    have hR₀ : R 0 v = 1 := by
      simp only [R, NNReal.coe_zero, intervalIntegral.integral_same, neg_zero,
        Real.exp_zero, one_mul, hY₀, div_self hψz.ne']
    rw [hR₀] at hR
    have htime : Tendsto (fun t : ℝ => t.toNNReal) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.toNNReal_zero] using
        (continuous_real_toNNReal.tendsto 0).mono_left nhdsWithin_le_nhds
    have hRt := hR.comp htime
    have hproduct := hRt.mul htest
    simp only [one_mul] at hproduct
    apply hproduct.congr'
    have hmax : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j : Fin (n + 2),
        pathAbsMax t.toNNReal (Fin.snoc (α := fun _ => C(ℝ≥0, ℝ)) v.1 v.2 j) < δ := by
      apply eventually_all.2
      intro j
      apply row_lift_path_max_eventually_small _ _ δ hδ
      cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using hv.2
      | cast i => simpa only [Fin.snoc_castSucc] using hv.1 i
    filter_upwards [hmax] with t ht
    have he : v ∈ (E t.toNNReal)ᶜ := fun ⟨j, hj⟩ => (ht j).not_ge hj
    dsimp only [G]
    rw [indicator_of_mem he]
    change R t.toNNReal v * (_ / t) = (R t.toNNReal v * _) / t
    exact (mul_div_assoc _ _ _).symm
  have hlocal := tendsto_integral_filter_of_dominated_convergence
    (fun _ : Ω => D * C) hmeas hbound (integrable_const _) hlim
  have : IsProbabilityMeasure μ := inferInstance
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hlocal
  have hsum := htail.add hlocal
  simp only [zero_add] at hsum
  apply hsum.congr'
  filter_upwards [hsmall] with t ht
  rw [show (∫ v, G t v ∂μ) =
      (∫ v in (E t.toNNReal)ᶜ, g t.toNNReal v ∂μ) / t by
        dsimp only [G]
        rw [integral_indicator (hE _).compl, integral_div], ← add_div,
    integral_add_compl (hE _) (hi t.toNNReal (Real.toNNReal_pos.mpr ht.1)).1]

/-- O'Connell, Section 8: the finite-start transitions have the triangular
drift derivative and retain restart on the whole driver past for the same kernel. -/
theorem exists_finite_start_toda_row_lift_drift_restart (n : ℕ) :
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
              let b := fun (z : U × V) (i : Fin (n + 1)) =>
                Real.exp (z.1 i.succ - z.2 i)
              let d : U × V → U := fun z => (Fin.snoc (b z) 0 : U) - Fin.cons 0 (b z)
              let H := fun (t : ℝ≥0) (z : U × V) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
                (z.1 + (Fin.snoc (fun i => a.1 i t) (a.2 t) : U),
                  ((fun i => z.2 i + a.1 i t) : V))
              ∀ (z : U × V) (f : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
                (∀ t, Integrable f (P t z) ∧ Integrable (fun a => f (H t z a)) (M t z)) ∧
                Tendsto (fun t : ℝ =>
                  ((∫ p, f p ∂P t.toNNReal z) -
                   (∫ a, f (H t.toNNReal z a) ∂M t.toNNReal z)) / t)
                  (𝓝[>] (0 : ℝ))
                  (𝓝 (∑ j : Fin (n + 2),
                    d z j * fderiv ℝ f z (Pi.single j 1, (0 : V)))) := by
  classical
  intro U V A B F
  -- Keep the predecessor's witnesses and its restart certificate together.
  obtain ⟨ψ, hs, hψ, htrans⟩ := exists_finite_start_toda_row_lift_transition n
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW R
  obtain ⟨hcert, K, hsem, hK, hrest⟩ := htrans W hW
  refine ⟨hcert, K, hsem, hK, ?_⟩
  intro Q S e μ M T
  obtain ⟨L, hL, hLS, hLe, P, hP, hP₀, hPcomp, hPf, hterm, hpast⟩ := hrest
  refine ⟨L, hL, hLS, hLe, P, hP, hP₀, hPcomp, hPf, hterm, hpast, ?_⟩
  intro b d H z f hf hfc
  have hQ (t : ℝ≥0) (y : V) : IsProbabilityMeasure (Q t y) := by
    constructor
    change (brownianInputLaw n W).withDensity (fun v => ENNReal.ofReal (R t y v)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hcert y t).2.2.1
        (ae_of_all _ fun v => ((hcert y t).2.1 v).le),
      (hcert y t).2.2.2, ENNReal.ofReal_one]
  have : ∀ t y, IsProbabilityMeasure (Q t y) := hQ
  have : ∀ t, IsMarkovKernel (P t) := hP
  have hY (t : ℝ≥0) : Continuous (fun a : InputPaths n × C(ℝ≥0, ℝ) =>
      ((fun i => z.2 i + a.1 i t) : V)) := by
    apply continuous_pi
    intro i
    exact continuous_const.add ((continuous_eval_const t).comp
      ((continuous_apply i).comp continuous_fst))
  have hT (t : ℝ≥0) : Measurable (T t z) := by
    have hx := (row_lift_input_terminal_continuous n t z).measurable
    dsimp only at hx
    have heS (a : InputPaths n × C(ℝ≥0, ℝ)) : e t (S 0 t z.2 a.1) =
        ((fun i => z.2 i + a.1 i t) : V) := by
      funext i
      change z.2 i + a.1 i (0 + t) = z.2 i + a.1 i t
      rw [zero_add]
    dsimp only [T]
    simp_rw [heS]
    simpa only [S, F, zero_add] using hx.prodMk (hY t).measurable
  have hH (t : ℝ≥0) : Continuous (H t z) := by
    apply Continuous.prodMk _ (hY t)
    apply continuous_const.add
    apply continuous_pi
    intro j
    cases j using Fin.lastCases with
    | last => simpa only [Fin.snoc_last, Function.comp_def] using
        ((continuous_eval_const t).comp (continuous_snd : Continuous
          (Prod.snd : InputPaths n × C(ℝ≥0, ℝ) → _)))
    | cast i => simpa only [Fin.snoc_castSucc, Function.comp_def] using
        ((continuous_eval_const t).comp ((continuous_apply i).comp
          (continuous_fst : Continuous (Prod.fst : InputPaths n × C(ℝ≥0, ℝ) → _))))
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hfi (t : ℝ≥0) : Integrable f (P t z) :=
    (integrable_const C).mono' hf.continuous.aestronglyMeasurable (ae_of_all _ hC)
  have hHi (t : ℝ≥0) : Integrable (fun a => f (H t z a)) (M t z) :=
    (integrable_const C).mono' (hf.continuous.comp (hH t)).aestronglyMeasurable
      (ae_of_all _ fun a => hC _)
  refine ⟨fun t => ⟨hfi t, hHi t⟩, ?_⟩
  -- Convert both expectations to the same original product Brownian law.
  let ν := (brownianInputLaw n W).prod W.toMeasure
  have hR (t : ℝ≥0) : Measurable (fun a : InputPaths n × C(ℝ≥0, ℝ) => R t z.2 a.1) := by
    exact ((row_lift_density_continuous n ψ hs.continuous z.2).2.comp
      (continuous_const.prodMk continuous_id)).measurable
  have hM (t : ℝ≥0) : M t z = ν.withDensity
      (fun a => ENNReal.ofReal (R t z.2 a.1)) := by
    apply prod_withDensity_left
    exact ((hR t).comp (measurable_id.prodMk
      (measurable_const : Measurable (fun _ : InputPaths n => (0 : C(ℝ≥0, ℝ)))))).ennreal_ofReal
  have hI (t : ℝ≥0) :
      (∫ p, f p ∂P t z) - (∫ a, f (H t z a) ∂M t z) =
        ∫ a, R t z.2 a.1 * (f (T t z a) - f (H t z a)) ∂ν := by
    have hTi : Integrable (fun a => f (T t z a)) (M t z) := by
      have hfit := hfi t
      rw [← (hterm t z).1] at hfit
      exact (integrable_map_measure hf.continuous.aestronglyMeasurable (hT t).aemeasurable).1 hfit
    rw [← (hterm t z).1, integral_map (hT t).aemeasurable hf.continuous.aestronglyMeasurable,
      ← integral_sub hTi (hHi t), hM t,
      integral_withDensity_eq_integral_toReal_smul (hR t).ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [] with a
    rw [ENNReal.toReal_ofReal ((hcert z.2 t).2.1 a.1).le, smul_eq_mul]
  have hlim := (row_lift_weighted_test_integral_tendsto n ψ hs.continuous z
    (hψ z.2).2.1 W hW f hf hfc).2.2
  dsimp only at hlim
  have hsum : fderiv ℝ f z (d z, (0 : V)) =
      ∑ j : Fin (n + 2), d z j * fderiv ℝ f z (Pi.single j 1, (0 : V)) := by
    have hd : (d z, (0 : V)) =
        ∑ j : Fin (n + 2), d z j • (Pi.single j 1, (0 : V)) := by
      apply Prod.ext
      · simpa only [Prod.fst_sum, Prod.smul_fst] using pi_eq_sum_univ' (d z)
      · simp only [Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero]
    rw [hd, map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [← hsum]
  apply hlim.congr'
  filter_upwards [] with t
  rw [hI]
  simp only [T, S, e, H, F, R, ν, zero_add]
  rfl

/-- O'Connell, Section 8: the triangular drift contribution to the finite-start
joint Toda transition, using the actual normalized lower law and scalar input. -/
theorem exists_finite_start_toda_row_lift_drift (n : ℕ) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let A := fun t : ℝ≥0 => C(Iic t, EuclideanSpace ℝ (Fin (n + 1)))
    let B := fun t : ℝ≥0 => C(Iic t, ℝ)
    let F : (t : ℝ≥0) → U → A t → B t → C(Iic t, U) :=
      Classical.choose (exists_toda_row_lift_path n)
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
              let b := fun (z : U × V) (i : Fin (n + 1)) =>
                Real.exp (z.1 i.succ - z.2 i)
              let d : U × V → U := fun z => (Fin.snoc (b z) 0 : U) - Fin.cons 0 (b z)
              let H := fun (t : ℝ≥0) (z : U × V) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
                (z.1 + (Fin.snoc (fun i => a.1 i t) (a.2 t) : U),
                  ((fun i => z.2 i + a.1 i t) : V))
              ∀ (z : U × V) (f : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
                (∀ t, Integrable f (P t z) ∧ Integrable (fun a => f (H t z a)) (M t z)) ∧
                Tendsto (fun t : ℝ =>
                  ((∫ p, f p ∂P t.toNNReal z) -
                   (∫ a, f (H t.toNNReal z a) ∂M t.toNNReal z)) / t)
                  (𝓝[>] (0 : ℝ))
                  (𝓝 (∑ j : Fin (n + 2),
                    d z j * fderiv ℝ f z (Pi.single j 1, (0 : V)))) := by
  intro U V A B F
  obtain ⟨ψ, hs, hψ, h⟩ := exists_finite_start_toda_row_lift_drift_restart n
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW R
  obtain ⟨hcert, K, hsem, hK, h⟩ := h W hW
  refine ⟨hcert, K, hsem, hK, ?_⟩
  intro Q S e μ M T
  obtain ⟨L, hL, hLS, hLe, P, hP, hP₀, hPcomp, hPf, hterm, _, hdrift⟩ := h
  exact ⟨L, hL, hLS, hLe, P, hP, hP₀, hPcomp, hPf, hterm, hdrift⟩

end PathLaws.Polymer.OCY
