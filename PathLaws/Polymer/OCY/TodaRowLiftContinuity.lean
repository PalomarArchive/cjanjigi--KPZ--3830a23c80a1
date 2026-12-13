module

public import PathLaws.Polymer.OCY.TodaRowLiftGenerator

@[expose] public section

/-! # Compact-test continuity of the finite-start Toda row lift -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PathLaws.Polymer.OCY

open RowLiftAux

/-- O'Connell, Section 8: the finite-start joint Toda transition has the
unit-noise generator on smooth compact tests and continuous expectations of
continuous compact tests, with its endpoint, density, Chapman–Kolmogorov
and full-driver restart certificates retained. -/
theorem exists_finite_start_toda_row_lift_generator_continuous (n : ℕ) :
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
              (∀ (t : ℝ≥0) (f : U × V → ℝ), Continuous f → HasCompactSupport f →
                (∀ z, Integrable f (P t z)) ∧
                Continuous (fun z : U × V => ∫ p, f p ∂P t z)) ∧
              let b := fun (z : U × V) (i : Fin (n + 1)) =>
                Real.exp (z.1 i.succ - z.2 i)
              let d : U × V → U := fun z => (Fin.snoc (b z) 0 : U) - Fin.cons 0 (b z)
              let H := fun (t : ℝ≥0) (z : U × V) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
                (z.1 + (Fin.snoc (fun i => a.1 i t) (a.2 t) : U),
                  ((fun i => z.2 i + a.1 i t) : V))
              let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
              let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
              let γ := fun (y : V) (i : Fin (n + 1)) =>
                fderiv ℝ ψ y (Pi.single i 1) / ψ y
              ∀ (z : U × V) (f : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
                (∀ t, Integrable f (P t z) ∧ Integrable (fun a => f (H t z a)) (M t z)) ∧
                Tendsto (fun t : ℝ => ((∫ p, f p ∂P t.toNNReal z) - f z) / t)
                  (𝓝[>] (0 : ℝ))
                  (𝓝 ((1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
                    fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
                    ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
                    (∑ i : Fin (n + 1),
                      fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
                    (∑ j : Fin (n + 2), d z j * fderiv ℝ f z (X j)) +
                    ∑ i : Fin (n + 1), γ z.2 i *
                      (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc)))) := by
  classical
  intro U V A B F
  -- Choose once, retaining the generator's complete certificates.
  obtain ⟨ψ, hs, hψ, htrans⟩ := exists_finite_start_toda_row_lift_generator n
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW R
  obtain ⟨hcert, K, hsem, hK, hrest⟩ := htrans W hW
  refine ⟨hcert, K, hsem, hK, ?_⟩
  intro Q S e μ M T
  obtain ⟨L, hL, hLS, hLe, P, hP, hP₀, hPcomp, hPf, hterm, hpast, hgen⟩ := hrest
  refine ⟨L, hL, hLS, hLe, P, hP, hP₀, hPcomp, hPf, hterm, hpast, ?_, hgen⟩
  intro t f hf hfc
  have : IsMarkovKernel (P t) := hP t
  obtain ⟨Bf, hBf⟩ := hfc.exists_bound_of_continuous hf
  have hfi (z : U × V) : Integrable f (P t z) :=
    (integrable_const Bf).mono' hf.aestronglyMeasurable (ae_of_all _ hBf)
  refine ⟨hfi, ?_⟩
  let Ω := InputPaths n × C(ℝ≥0, ℝ)
  let ν := (brownianInputLaw n W).prod W.toMeasure
  -- Joint continuity uses the very same chosen path map F.
  have hp : Continuous (fun q : (U × V) × Ω => S 0 t q.1.2 q.2.1) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
    apply continuous_pi
    intro i
    simp only [zero_add]
    exact
      (((continuous_apply i).comp continuous_fst.fst.snd).add
        (continuous_eval.comp (((continuous_apply i).comp continuous_fst.snd.fst).prodMk
          continuous_snd.subtype_val)))
  have hw : Continuous (scalarArc 0 t) := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (continuous_eval.comp (continuous_fst.prodMk
      (continuous_const.add continuous_snd.subtype_val))).sub
        ((continuous_eval_const 0).comp continuous_fst)
  have hY : Continuous (fun q : (U × V) × Ω => (T t q.1 q.2).2) := by
    apply continuous_pi
    intro i
    change Continuous (fun a : (U × V) × Ω => a.1.2 i + a.2.1 i (0 + t))
    simp only [zero_add]
    exact
      (((continuous_apply i).comp continuous_fst.snd).add
        ((continuous_eval_const t).comp ((continuous_apply i).comp continuous_snd.fst)))
  have hT : Continuous (fun q : (U × V) × Ω => T t q.1 q.2) := by
    apply Continuous.prodMk _ hY
    exact (continuous_eval_const (⟨t, le_rfl⟩ : Iic t)).comp
      (((Classical.choose_spec (exists_toda_row_lift_path n)).1 t).comp
        (continuous_fst.fst.prodMk (hp.prodMk (hw.comp continuous_snd.snd))))
  -- The killing integral is continuous jointly in the initial point and paths.
  let J := fun q : (U × V) × Ω => ∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
    Real.exp ((q.1.2 i.succ + q.2.1 i.succ r.toNNReal) -
      (q.1.2 i.castSucc + q.2.1 i.castSucc r.toNNReal))
  have hJ : Continuous J := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' _ 0 (t : ℝ)
    apply continuous_finsetSum
    intro i _
    exact ((((continuous_apply i.succ).comp continuous_fst.fst.snd).add
      (continuous_eval.comp (((continuous_apply i.succ).comp continuous_fst.snd.fst).prodMk
        (continuous_real_toNNReal.comp continuous_snd)))).sub
      (((continuous_apply i.castSucc).comp continuous_fst.fst.snd).add
        (continuous_eval.comp (((continuous_apply i.castSucc).comp continuous_fst.snd.fst).prodMk
          (continuous_real_toNNReal.comp continuous_snd))))).rexp
  let G := fun (z : U × V) (a : Ω) =>
    Real.exp (-J (z, a)) * ψ (T t z a).2 * f (T t z a)
  have hG : Continuous (fun q : (U × V) × Ω => G q.1 q.2) :=
    (hJ.neg.rexp.mul (hs.continuous.comp hY)).mul (hf.comp hT)
  -- Compact lower support bounds the numerator; no global bound on ψ is needed.
  obtain ⟨D, hD₀, hD⟩ := row_lift_lower_support_bound n ψ hs.continuous f hfc
  have hB₀ : 0 ≤ Bf := (norm_nonneg (f (0, 0))).trans (hBf _)
  have hGb (z : U × V) (a : Ω) : ‖G z a‖ ≤ D * Bf := by
    by_cases hz : f (T t z a) = 0
    · simp only [G, hz, mul_zero, norm_zero]
      exact mul_nonneg hD₀ hB₀
    obtain ⟨_, hk₀, hk₁⟩ := row_lift_killing_factor_le_one n t z.2 a.1
    have hk : ‖Real.exp (-J (z, a))‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact hk₁
    change ‖Real.exp (-J (z, a)) * ψ (T t z a).2 * f (T t z a)‖ ≤ D * Bf
    rw [norm_mul, norm_mul]
    have hψb := hD (T t z a).1 (T t z a).2 hz
    exact (mul_le_mul (mul_le_mul hk hψb (norm_nonneg _) (by positivity))
      (hBf _) (norm_nonneg _) (by simpa only [one_mul] using hD₀)).trans_eq (by ring)
  have hGI : Continuous (fun z : U × V => ∫ a, G z a ∂ν) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply continuousAt_of_dominated (bound := fun _ => D * Bf)
    · exact Filter.Eventually.of_forall fun z =>
        (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z => ae_of_all _ (hGb z)
    · exact integrable_const _
    · exact ae_of_all _ fun a =>
        (hG.comp (continuous_id.prodMk continuous_const)).continuousAt
  -- Recover the expectation from the literal density and terminal map.
  have hI (z : U × V) : (∫ p, f p ∂P t z) = (∫ a, G z a ∂ν) / ψ z.2 := by
    have hR : Measurable (fun a : Ω => R t z.2 a.1) :=
      ((row_lift_density_continuous n ψ hs.continuous z.2).2.comp
        (continuous_const.prodMk continuous_id)).measurable
    have hM : M t z = ν.withDensity (fun a : Ω => ENNReal.ofReal (R t z.2 a.1)) := by
      apply prod_withDensity_left
      exact (hR.comp (measurable_id.prodMk
        (measurable_const : Measurable (fun _ : InputPaths n => (0 : C(ℝ≥0, ℝ)))))).ennreal_ofReal
    have hTz : Continuous (T t z) := hT.comp (continuous_const.prodMk continuous_id)
    rw [← (hterm t z).1]
    rw [integral_map hTz.aemeasurable hf.aestronglyMeasurable]
    change (∫ a, f (T t z a) ∂M t z) = _
    rw [hM, integral_withDensity_eq_integral_toReal_smul hR.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
    apply integral_congr_ae
    filter_upwards [] with a
    rw [ENNReal.toReal_ofReal ((hcert z.2 t).2.1 a.1).le, smul_eq_mul]
    change (Real.exp (-J (z, a)) * ψ (fun i => z.2 i + a.1 i t) / ψ z.2) *
      f (T t z a) = G z a / ψ z.2
    have hYeq : (T t z a).2 = fun i => z.2 i + a.1 i t := by
      funext i
      change z.2 i + a.1 i (0 + t) = z.2 i + a.1 i t
      rw [zero_add]
    change (Real.exp (-J (z, a)) * ψ (fun i => z.2 i + a.1 i t) / ψ z.2) *
      f (T t z a) = (Real.exp (-J (z, a)) * ψ (T t z a).2 * f (T t z a)) / ψ z.2
    rw [hYeq]
    ring
  exact (hGI.div (hs.continuous.comp continuous_snd)
    (fun z => ne_of_gt (hψ z.2).2.1)).congr (fun z => (hI z).symm)

end PathLaws.Polymer.OCY
