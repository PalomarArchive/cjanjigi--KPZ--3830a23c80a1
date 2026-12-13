module

public import PathLaws.Polymer.OCY.TodaRowLiftCompactGenerator
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff NNReal Topology

namespace PathLaws.Polymer.OCY
open RowLiftAux

/-- Bounded pair tests can be integrated against the past/endpoint law from
`exists_finite_start_toda_row_lift_compact_generator`. -/
theorem localized_step_pair_test
    {Ω A X : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure A) [IsProbabilityMeasure ν]
    (K : Kernel A X) [IsMarkovKernel K] (O : Ω → A) (T : Ω → X)
    (hO : Measurable O) (hT : Measurable T)
    (hlaw : μ.map (fun input => (O input, T input)) = ν ⊗ₘ K)
    (H : A × X → ℝ) (hH : Measurable H) (C : ℝ) (hbound : ∀ p, ‖H p‖ ≤ C) :
    Integrable (fun input => H (O input, T input)) μ ∧
      (∀ a, Integrable (fun x => H (a, x)) (K a)) ∧
      Integrable (fun a => ∫ x, H (a, x) ∂K a) ν ∧
      (∫ input, H (O input, T input) ∂μ) = ∫ a, ∫ x, H (a, x) ∂K a ∂ν := by
  -- Boundedness gives joint and section integrability under probability laws.
  have hjoint : Integrable H (ν ⊗ₘ K) :=
    ⟨hH.aestronglyMeasurable, HasFiniteIntegral.of_bounded (ae_of_all _ hbound)⟩
  have hsection (a : A) : Integrable (fun x => H (a, x)) (K a) :=
    ⟨(hH.comp measurable_prodMk_left).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (ae_of_all _ fun x => hbound (a, x))⟩
  have houter : Integrable (fun a => ∫ x, H (a, x) ∂K a) ν :=
    ⟨hH.stronglyMeasurable.integral_kernel_prod_right'.aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (ae_of_all _ fun a => by
        simpa using norm_integral_le_of_norm_le_const
          (μ := K a) (ae_of_all _ fun x => hbound (a, x)))⟩
  -- Transfer the joint law and apply Fubini to the bounded pair test.
  have hpair := hO.prodMk hT
  have hinput : Integrable (fun input => H (O input, T input)) μ := by
    rw [← hlaw] at hjoint
    exact (integrable_map_measure hH.aestronglyMeasurable hpair.aemeasurable).1 hjoint
  refine ⟨hinput, hsection, houter, ?_⟩
  rw [← Measure.integral_compProd (by simpa only [← hlaw] using hjoint), ← hlaw,
    integral_map hpair.aemeasurable hH.aestronglyMeasurable]

/-- The past/endpoint law in `exists_finite_start_toda_row_lift_compact_generator`
transports bounded weights of the full past through a single increment. -/
theorem localized_step_weighted_increment
    {Ω A X : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure A) [IsProbabilityMeasure ν]
    (K : Kernel A X) [IsMarkovKernel K] (O : Ω → A) (T : Ω → X) (Z : A → X)
    (hO : Measurable O) (hT : Measurable T) (hZ : Measurable Z)
    (hlaw : μ.map (fun input => (O input, T input)) = ν ⊗ₘ K)
    (a : A → ℝ) (ha : Measurable a) (ha_bound : ∀ o, |a o| ≤ 1)
    (f : X → ℝ) (hf : Measurable f) (C : ℝ) (hf_bound : ∀ x, ‖f x‖ ≤ C) :
    (∀ o, Integrable f (K o)) ∧
    Integrable (fun input => a (O input) * (f (T input) - f (Z (O input)))) μ ∧
    Integrable (fun o => a o * ((∫ x, f x ∂K o) - f (Z o))) ν ∧
    (∫ input, a (O input) * (f (T input) - f (Z (O input))) ∂μ) =
      ∫ o, a o * ((∫ x, f x ∂K o) - f (Z o)) ∂ν := by
  -- Apply bounded Fubini to the pair test, keeping the whole past as its first argument.
  let H : A × X → ℝ := fun p => a p.1 * (f p.2 - f (Z p.1))
  have hH : Measurable H := (ha.comp measurable_fst).mul
    ((hf.comp measurable_snd).sub (hf.comp (hZ.comp measurable_fst)))
  have hbound (p : A × X) : ‖H p‖ ≤ 2 * C := by
    dsimp only [H]
    rw [Real.norm_eq_abs, abs_mul]
    have hs : |f p.2 - f (Z p.1)| ≤ 2 * C := by
      have h₁ := hf_bound p.2
      have h₂ := hf_bound (Z p.1)
      rw [Real.norm_eq_abs] at h₁ h₂
      linarith [abs_sub (f p.2) (f (Z p.1))]
    calc
      |a p.1| * |f p.2 - f (Z p.1)| ≤ 1 * |f p.2 - f (Z p.1)| :=
        mul_le_mul_of_nonneg_right (ha_bound p.1) (abs_nonneg _)
      _ ≤ 2 * C := by simpa only [one_mul] using hs
  obtain ⟨hi, _, ho, he⟩ := localized_step_pair_test μ ν K O T hO hT hlaw H hH (2 * C) hbound
  -- Every section is integrable, so constants can be pulled out of its integral.
  have hfint (o : A) : Integrable f (K o) :=
    ⟨hf.aestronglyMeasurable, HasFiniteIntegral.of_bounded (ae_of_all _ hf_bound)⟩
  have hsection (o : A) : (∫ x, H (o, x) ∂K o) =
      a o * ((∫ x, f x ∂K o) - f (Z o)) := by
    dsimp only [H]
    rw [integral_const_mul, integral_sub (hfint o) (integrable_const _), integral_const]
    simp only [probReal_univ, one_smul]
  exact ⟨hfint, hi, by simpa only [hsection] using ho, by simpa only [hsection] using he⟩

/-- The compact-uniform estimate in `exists_finite_start_toda_row_lift_compact_generator`
remains valid after averaging against a bounded weight supported over the compact set. -/
theorem localized_step_average_bound
    {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (ν : Measure A) [IsProbabilityMeasure ν] (Z : A → X) (hZ : Measurable Z)
    (D : Set X) (a : A → ℝ) (ha : Measurable a) (ha_bound : ∀ o, |a o| ≤ 1)
    (ha_support : ∀ o, Z o ∉ D → a o = 0)
    (u g : X → ℝ) (hg : Measurable g) (B : ℝ)
    (hg_bound : ∀ x ∈ D, ‖g x‖ ≤ B)
    (hu : Integrable (fun o => a o * u (Z o)) ν)
    (q ε : ℝ) (hq : 0 ≤ q) (hε : 0 ≤ ε)
    (herr : ∀ x ∈ D, |u x - q * g x| ≤ ε * q) :
    Integrable (fun o => a o * g (Z o)) ν ∧
      |(∫ o, a o * u (Z o) ∂ν) - q * (∫ o, a o * g (Z o) ∂ν)| ≤ ε * q := by
  -- The weight vanishes outside the region on which the generator is bounded.
  have hgb (o : A) : ‖a o * g (Z o)‖ ≤ max B 0 := by
    by_cases hz : Z o ∈ D
    · rw [norm_mul, Real.norm_eq_abs]
      calc
        |a o| * ‖g (Z o)‖ ≤ 1 * B :=
          mul_le_mul (ha_bound o) (hg_bound _ hz) (norm_nonneg _) (by norm_num)
        _ ≤ max B 0 := by simpa only [one_mul] using le_max_left B 0
    · simp only [ha_support o hz, zero_mul, norm_zero, le_max_right]
  have hgi : Integrable (fun o => a o * g (Z o)) ν :=
    ⟨(ha.mul (hg.comp hZ)).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded (ae_of_all _ hgb)⟩
  refine ⟨hgi, ?_⟩
  -- Integrate the pointwise error; probability mass is one.
  have he (o : A) : ‖a o * u (Z o) - q * (a o * g (Z o))‖ ≤ ε * q := by
    by_cases hz : Z o ∈ D
    · rw [show a o * u (Z o) - q * (a o * g (Z o)) =
        a o * (u (Z o) - q * g (Z o)) by ring, norm_mul, Real.norm_eq_abs,
        Real.norm_eq_abs]
      calc
        |a o| * |u (Z o) - q * g (Z o)| ≤ 1 * (ε * q) :=
          mul_le_mul (ha_bound o) (herr _ hz) (abs_nonneg _) (by norm_num)
        _ = ε * q := one_mul _
    · simp only [ha_support o hz, zero_mul, mul_zero, sub_self, norm_zero]
      exact mul_nonneg hε hq
  rw [← integral_const_mul, ← integral_sub hu (hgi.const_mul q)]
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
    (norm_integral_le_of_norm_le_const (μ := ν) (ae_of_all _ he))

/-- The generator displayed in `exists_finite_start_toda_row_lift_compact_generator`
is continuous for smooth tests and the positive smooth Whittaker witness. -/
theorem toda_row_lift_generator_expression_continuous (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hpos : ∀ y, 0 < ψ y)
    (f : TodaState (n + 1) × TodaState n → ℝ) (hf : ContDiff ℝ ∞ f) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (z : U × V) (i : Fin (n + 1)) => Real.exp (z.1 i.succ - z.2 i)
    let d : U × V → U := fun z => (Fin.snoc (b z) 0 : U) - Fin.cons 0 (b z)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    Continuous (fun z : U × V =>
      (1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
        fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
        ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
      (∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
      (∑ j : Fin (n + 2), d z j * fderiv ℝ f z (X j)) +
      ∑ i : Fin (n + 1), γ z.2 i *
        (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc))) := by
  intro U V X Y b d γ
  -- Smoothness supplies continuity of each first and second directional derivative.
  have hfirst (v : U × V) : ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  have hsecond (v w : U × V) : Continuous (fun z => fderiv ℝ (fun p => fderiv ℝ f p v) z w) :=
    (((hfirst v).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  have hgamma (i : Fin (n + 1)) : Continuous (fun z : U × V => γ z.2 i) := by
    have hn : Continuous (fun y : V => fderiv ℝ ψ y (Pi.single i 1)) :=
      ((hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
    exact (hn.comp continuous_snd).div (hψ.continuous.comp continuous_snd)
      (fun z => (hpos z.2).ne')
  -- The triangular drift and all finite sums preserve continuity.
  have hb (i : Fin (n + 1)) : Continuous (fun z : U × V => b z i) := by
     exact Real.continuous_exp.comp (((continuous_apply i.succ).comp (continuous_fst : Continuous (Prod.fst : U × V → U))).sub
      ((continuous_apply i).comp (continuous_snd : Continuous (Prod.snd : U × V → V))))
  have hd (j : Fin (n + 2)) : Continuous (fun z : U × V => d z j) := by
    change Continuous (fun z : U × V => (Fin.snoc (b z) 0 : U) j - (Fin.cons 0 (b z) : U) j)
    apply Continuous.sub
    · cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using (continuous_const : Continuous (fun _ : U × V => (0 : ℝ)))
      | cast i => simpa only [Fin.snoc_castSucc] using hb i
    · cases j using Fin.cases with
      | zero => simpa only [Fin.cons_zero] using (continuous_const : Continuous (fun _ : U × V => (0 : ℝ)))
      | succ i => simpa only [Fin.cons_succ] using hb i
  exact (((continuous_const.mul ((continuous_finsetSum _ fun j _ => hsecond (X j) (X j)).add
    (continuous_finsetSum _ fun i _ => hsecond (Y i) (Y i)))).add
    (continuous_finsetSum _ fun i _ => hsecond (X i.castSucc) (Y i))).add
    (continuous_finsetSum _ fun j _ => (hd j).mul (hfirst (X j)).continuous)).add
    (continuous_finsetSum _ fun i _ => (hgamma i).mul
      ((hfirst (Y i)).continuous.add (hfirst (X i.castSucc)).continuous))

/-- The full-past weighted one-step consequence of
`exists_finite_start_toda_row_lift_compact_generator`, on the same witnesses. -/
theorem exists_finite_start_toda_row_lift_localized_step (n : ℕ) :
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
              let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
              let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
              let γ := fun (y : V) (i : Fin (n + 1)) =>
                fderiv ℝ ψ y (Pi.single i 1) / ψ y
              (∀ (z : U × V) (f : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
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
                      (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc))))) ∧
              (∀ (f : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
                ∀ (D : Set (U × V)), IsCompact D →
                ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
                  ∀ t : ℝ, 0 < t → t < η → ∀ z ∈ D,
                    |((∫ p, f p ∂P t.toNNReal z) - f z) / t -
                      ((1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
                        fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
                        ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
                        (∑ i : Fin (n + 1),
                          fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
                        (∑ j : Fin (n + 2), d z j * fderiv ℝ f z (X j)) +
                        ∑ i : Fin (n + 1), γ z.2 i *
                          (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc)))| < ε) ∧
              ∀ (f : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
                let G := fun z : U × V =>
                  (1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
                    fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
                    ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
                  (∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
                  (∑ j : Fin (n + 2), d z j * fderiv ℝ f z (X j)) +
                  ∑ i : Fin (n + 1), γ z.2 i *
                    (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc))
                (∀ (s q : ℝ≥0) (z : U × V),
                  let O := fun input : InputPaths n × C(ℝ≥0, ℝ) =>
                    (S 0 s z.2 input.1, scalarArc 0 s input.2)
                  let Z := fun o : A s × B s => (F s z.1 o.1 o.2 ⟨s, le_rfl⟩, e s o.1)
                  ∀ a : A s × B s → ℝ, Measurable a → (∀ o, |a o| ≤ 1) →
                  Integrable (fun input => a (O input) *
                    (f (T (s + q) z input) - f (Z (O input)))) (M (s + q) z) ∧
                  Integrable (fun o => a o * ((∫ x, f x ∂P q (Z o)) - f (Z o))) ((M s z).map O) ∧
                  (∫ input, a (O input) * (f (T (s + q) z input) - f (Z (O input))) ∂M (s + q) z) =
                    ∫ o, a o * ((∫ x, f x ∂P q (Z o)) - f (Z o)) ∂((M s z).map O)) ∧
                ∀ D : Set (U × V), IsCompact D → ∀ ε : ℝ, 0 < ε →
                  ∃ δ : ℝ, 0 < δ ∧ ∀ (s q : ℝ≥0) (z : U × V),
                    0 < q → (q : ℝ) < δ →
                    let O := fun input : InputPaths n × C(ℝ≥0, ℝ) =>
                      (S 0 s z.2 input.1, scalarArc 0 s input.2)
                    let Z := fun o : A s × B s => (F s z.1 o.1 o.2 ⟨s, le_rfl⟩, e s o.1)
                    ∀ a : A s × B s → ℝ, Measurable a → (∀ o, |a o| ≤ 1) →
                    (∀ o, Z o ∉ D → a o = 0) →
                    Integrable (fun o => a o * G (Z o)) ((M s z).map O) ∧
                    |(∫ input, a (O input) * (f (T (s + q) z input) - f (Z (O input))) ∂M (s + q) z) -
                      (q : ℝ) * (∫ o, a o * G (Z o) ∂((M s z).map O))| ≤ ε * (q : ℝ) := by
  classical
  intro U V A B F
  -- Retain the accepted witnesses and their endpoint and full-driver certificates.
  obtain ⟨ψ, hs, hψ, htrans⟩ := exists_finite_start_toda_row_lift_compact_generator n
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW R
  obtain ⟨hcert, K, hsem, hK, hrest⟩ := htrans W hW
  refine ⟨hcert, K, hsem, hK, ?_⟩
  intro Q S e μ M T
  obtain ⟨L, hL, hLS, hLe, P, hP, hP₀, hPcomp, hPf, hterm, hpast, hgen⟩ := hrest
  refine ⟨L, hL, hLS, hLe, P, hP, hP₀, hPcomp, hPf, hterm, hpast, ?_⟩
  intro b d H X Y γ
  refine ⟨hgen.1, hgen.2, ?_⟩
  intro f hf hfc G
  have : ∀ t, IsMarkovKernel (P t) := hP
  -- Evaluation of the literal input paths supplies measurable past and endpoint maps.
  have hS (s t : ℝ≥0) (y : V) : Measurable (S s t y) := by
    -- Check each time evaluation of the lower input arc.
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    apply (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp
    exact Measurable.of_eval fun i => measurable_const.add
      ((ContinuousMap.measurable_eval (s + u.1)).comp (measurable_pi_apply i))
  have he (t : ℝ≥0) : Measurable (e t) := Measurable.of_eval fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).measurable.comp
      (ContinuousMap.measurable_eval (⟨t, le_rfl⟩ : Set.Iic t))
  have hZ (t : ℝ≥0) (z : U × V) : Measurable
      (fun o : A t × B t => (F t z.1 o.1 o.2 ⟨t, le_rfl⟩, e t o.1)) := by
    -- Compose continuous row lifting with terminal evaluation.
    have hft := (continuous_eval_const (⟨t, le_rfl⟩ : Set.Iic t)).measurable.comp
      ((Classical.choose_spec (exists_toda_row_lift_path n)).1 t).measurable
    exact (hft.comp (measurable_const.prodMk
      (measurable_fst.prodMk measurable_snd))).prodMk ((he t).comp measurable_fst)
  have hO (t : ℝ≥0) (z : U × V) : Measurable
      (fun input : InputPaths n × C(ℝ≥0, ℝ) => (S 0 t z.2 input.1, scalarArc 0 t input.2)) :=
    ((hS 0 t z.2).comp measurable_fst).prodMk
      ((measurable_scalarArc 0 t).comp measurable_snd)
  have hT (t : ℝ≥0) (z : U × V) : Measurable (T t z) := (hZ t z).comp (hO t z)
  -- The endpoint law has mass one, hence so does the full-driver law and its past marginal.
  have hM (t : ℝ≥0) (z : U × V) : IsProbabilityMeasure (M t z) := by
    -- Pull probability mass back through the measurable endpoint law.
    have : IsProbabilityMeasure ((M t z).map (T t z)) := by rw [(hterm t z).1]; infer_instance
    exact Measure.isProbabilityMeasure_of_map (hT t z).aemeasurable
  have : ∀ t z, IsProbabilityMeasure (M t z) := hM
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hstep (s q : ℝ≥0) (z : U × V) :
      let O := fun input : InputPaths n × C(ℝ≥0, ℝ) =>
        (S 0 s z.2 input.1, scalarArc 0 s input.2)
      let Z := fun o : A s × B s => (F s z.1 o.1 o.2 ⟨s, le_rfl⟩, e s o.1)
      ∀ a : A s × B s → ℝ, Measurable a → (∀ o, |a o| ≤ 1) →
        Integrable (fun input => a (O input) *
          (f (T (s + q) z input) - f (Z (O input)))) (M (s + q) z) ∧
        Integrable (fun o => a o * ((∫ x, f x ∂P q (Z o)) - f (Z o))) ((M s z).map O) ∧
        (∫ input, a (O input) * (f (T (s + q) z input) - f (Z (O input))) ∂M (s + q) z) =
          ∫ o, a o * ((∫ x, f x ∂P q (Z o)) - f (Z o)) ∂((M s z).map O) := by
    intro O Z a ha hab
    -- Use the accepted joint past/endpoint law for bounded pair-test Fubini.
    obtain ⟨D, _, _, _, _, _, hZm, hlaw⟩ := hpast s q z
    exact (localized_step_weighted_increment (M (s + q) z)
      ((M s z).map (fun input => (S 0 s z.2 input.1, scalarArc 0 s input.2)))
      ((P q).comap _ hZm) _ (T (s + q) z) _ (hO s z) (hT (s + q) z) hZm hlaw
      a ha hab f hf.continuous.measurable C hC).2
  constructor
  · -- Bounded pair-test Fubini gives the exact identity, including zero increments.
    intro s q z O Z a ha hab
    exact hstep s q z a ha hab
  · intro D hD ε hε
    have hGc : Continuous G :=
      toda_row_lift_generator_expression_continuous n ψ hs (fun y => (hψ y).2.1) f hf
    -- Choose the compact generator threshold before the time, start and full-past weight.
    obtain ⟨δ, hδ, hδgen⟩ := hgen.2 f hf hfc D hD ε hε
    refine ⟨δ, hδ, ?_⟩
    intro s q z hq hqδ O Z a ha hab has
    -- Bound the actual generator on the compact set and integrate the pointwise error.
    obtain ⟨B₀, hB₀⟩ := hD.exists_bound_of_continuousOn hGc.continuousOn
    have hqreal : 0 < (q : ℝ) := by exact_mod_cast hq
    have herr (x : U × V) (hx : x ∈ D) :
        |((∫ y, f y ∂P q x) - f x) - (q : ℝ) * G x| ≤ ε * (q : ℝ) := by
      -- Multiply the normalized compact error by the positive increment.
      have h := hδgen (q : ℝ) hqreal hqδ x hx
      rw [Real.toNNReal_coe] at h
      have heq : ((∫ y, f y ∂P q x) - f x) - (q : ℝ) * G x =
          (q : ℝ) * (((∫ y, f y ∂P q x) - f x) / (q : ℝ) - G x) := by
        field_simp
      rw [heq, abs_mul, abs_of_pos hqreal]
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left h.le hqreal.le
    obtain ⟨_, hui, hid⟩ := hstep s q z a ha hab
    have havg := localized_step_average_bound ((M s z).map O) Z (hZ s z) D
      a ha hab has (fun x => (∫ y, f y ∂P q x) - f x) G hGc.measurable B₀ hB₀
      hui q ε hqreal.le hε.le herr
    exact ⟨havg.1, by rw [hid]; exact havg.2⟩

end PathLaws.Polymer.OCY
