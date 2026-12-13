module

public import PathLaws.Polymer.OCY.TodaRowLiftTransitionSpatialDerivatives
public import PathLaws.Polymer.OCY.TodaRowLiftTransition
public import PathLaws.Brownian.FeynmanKacRegularity.PathCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

/-! # Twice differentiating the finite-start Toda transition -/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PathLaws.Polymer.OCY

open RowLiftAux

noncomputable local instance todaC2FirstNormed (n : ℕ) :
    NormedAddCommGroup ((TodaState (n + 1) × TodaState n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance todaC2SecondNormed (n : ℕ) :
    NormedAddCommGroup ((TodaState (n + 1) × TodaState n) →L[ℝ]
      (TodaState (n + 1) × TodaState n) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup

private theorem jet_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) (b : ℝ)
    (h : ‖f x‖ ≤ b ∧ ‖fderiv ℝ f x‖ ≤ b ∧ ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ b) :
    ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i f x‖ ≤ b := by
  -- Identify the three iterated differential norms with value, gradient and Hessian.
  intro i hi
  interval_cases i
  · simpa only [norm_iteratedFDeriv_zero] using h.1
  · simpa only [norm_iteratedFDeriv_one] using h.2.1
  · rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
    exact h.2.2

private theorem jet_mul_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : E → ℝ) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : E) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfa : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i f x‖ ≤ a)
    (hgb : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i g x‖ ≤ b) :
    ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i (fun y => f y * g y) x‖ ≤ 4 * a * b := by
  -- The product rule has total binomial coefficient at most four through order two.
  intro i hi
  have h := norm_iteratedFDeriv_mul_le hf hg x (show (i : WithTop ℕ∞) ≤ 2 by exact_mod_cast hi)
  have hb' : (∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) *
      ‖iteratedFDeriv ℝ j f x‖ * ‖iteratedFDeriv ℝ (i - j) g x‖) ≤
      ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * a * b := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    gcongr
    · exact hfa j (hj'.trans hi)
    · exact hgb (i - j) ((Nat.sub_le _ _).trans hi)
  apply h.trans (hb'.trans _)
  interval_cases i <;> norm_num [Finset.sum_range_succ] <;> nlinarith only [mul_nonneg ha hb]

private theorem jet_comp_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (g : F → ℝ)
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (x : E) (b D : ℝ)
    (hb : 0 ≤ b) (hD : 1 ≤ D)
    (hgb : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i g (f x)‖ ≤ b)
    (hfd : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) :
    ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i (g ∘ f) x‖ ≤ 2 * b * D ^ 2 := by
  -- The chain rule gives the factorial estimate; only orders zero, one and two occur.
  intro i hi
  have h := norm_iteratedFDeriv_comp_le hg hf
    (show (i : WithTop ℕ∞) ≤ 2 by exact_mod_cast hi) x
    (fun j hj => hgb j (hj.trans hi)) (fun j hj hj' => hfd j hj (hj'.trans hi))
  apply h.trans
  interval_cases i <;> norm_num
  · nlinarith only [hb, hD, sq_nonneg (D - 1)]
  · nlinarith only [hb, hD, mul_nonneg hb (sub_nonneg.mpr hD), sq_nonneg (D - 1)]

/-- The normalized integrand from `exists_finite_start_toda_row_lift_transition`
has value, first and second differential bounds uniform in time and drivers. The interval
integrability of its killing potential is retained; O'Connell, Section 8. -/
theorem toda_normalized_integrand_uniform_time_bounds (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hv : ∀ y, whittaker_value n y (ψ y))
    (F : TodaState (n + 1) × TodaState n → ℝ)
    (hF : ContDiff ℝ 2 F) (hFc : HasCompactSupport F) :
    let E := TodaState (n + 1) × TodaState n
    ∀ x : E, ∃ b : ℝ, 0 ≤ b ∧ ∀ (t : ℝ≥0) (p : C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
      (w : C(Iic t, ℝ)) (v : InputPaths n),
      let H := fun z : E => (Classical.choose (exists_toda_row_lift_path n) t z.1
        (p + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.2)) w ⟨t, le_rfl⟩,
        fun i => z.2 i + p ⟨t, le_rfl⟩ i)
      let f := fun z : E => (ψ z.2)⁻¹ * Real.exp (-(∫ r : ℝ in 0..(t : ℝ),
        ∑ i : Fin n, Real.exp ((z.2 i.succ + v i.succ r.toNNReal) -
          (z.2 i.castSucc + v i.castSucc r.toNNReal)))) * (ψ (H z).2 * F (H z))
      ContDiff ℝ 2 f ∧ ∀ z ∈ Metric.closedBall x 1,
        IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
          Real.exp ((z.2 i.succ + v i.succ r.toNNReal) -
            (z.2 i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ) ∧
        ‖f z‖ ≤ b ∧ ‖fderiv ℝ f z‖ ≤ b ∧ ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ b := by
  intro E
  -- Bound the compact terminal numerator and the local initial reciprocal separately.
  let q := fun z : E => (ψ z.2)⁻¹
  let G := fun z : E => ψ z.2 * F z
  obtain ⟨hG, _, c, hc, hcb⟩ := toda_whittaker_terminal_test_bounds n ψ hψ F hF hFc
  obtain ⟨hq, hqb⟩ := toda_whittaker_reciprocal_local_bounds n ψ hψ hv
  intro x
  obtain ⟨a, ha, hab⟩ := hqb x
  let D : ℝ := 1 + 32 * ((n + 1 : ℕ) : ℝ) ^ 2
  have hD : 1 ≤ D := by dsimp only [D]; linarith [sq_nonneg (((n + 1 : ℕ) : ℝ))]
  refine ⟨4 * (4 * a * 80) * (2 * c * D ^ 2), by positivity, ?_⟩
  intro t p w v H f
  let J := fun (v : InputPaths n) (z : E) => Real.exp (-(∫ r : ℝ in 0..(t : ℝ),
    ∑ i : Fin n, Real.exp ((z.2 i.succ + v i.succ r.toNNReal) -
      (z.2 i.castSucc + v i.castSucc r.toNNReal))))
  have hH : ContDiff ℝ 2 H := contDiff_chosen_toda_joint_endpoint n t 2 p w
  have hK : ContDiff ℝ 2 (J v) := (contDiff_toda_killing_factor n t v 2).2.comp contDiff_snd
  refine ⟨(hq.mul hK).mul (hG.comp hH), fun z hz => ?_⟩
  -- The endpoint bounds control the compact terminal product by the chain rule.
  have hHb := chosen_toda_joint_endpoint_operator_bounds n t p w z
  have hHd : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i H z‖ ≤ D ^ i := by
    intro i hi hi'
    interval_cases i
    · rw [norm_iteratedFDeriv_one, pow_one]
      apply hHb.1.trans
      dsimp only [D]
      have hn : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      nlinarith
    · rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
      exact hHb.2.trans (by dsimp only [D]; nlinarith [sq_nonneg (D - 1)])
  have hGH := jet_comp_bound H G hH hG z c D hc hD
    (jet_bound G (H z) c (hcb _)) hHd
  -- Pull the uniform killing bounds back along the lower projection.
  let k := fun y : TodaState n => Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
    Real.exp ((y i.succ + v i.succ r.toNNReal) - (y i.castSucc + v i.castSucc r.toNNReal))))
  have hk : ∀ y, ‖k y‖ ≤ 40 ∧ ‖fderiv ℝ k y‖ ≤ 40 ∧
      ‖fderiv ℝ (fderiv ℝ k) y‖ ≤ 40 := by
    intro y
    have hb := row_lift_killing_factor_le_one n t y v
    refine ⟨?_, ((toda_killing_derivative_bound n t v y).2).trans (by norm_num),
      (toda_killing_hessian_bound n t v y).2⟩
    have h : ‖k y‖ ≤ 1 := by
      simpa only [k, Real.norm_eq_abs, abs_of_pos hb.2.1] using hb.2.2
    exact h.trans (by norm_num)
  have hs : ∀ i : ℕ, 1 ≤ i → i ≤ 2 →
      ‖iteratedFDeriv ℝ i (Prod.snd : E → TodaState n) z‖ ≤ (1 : ℝ) ^ i := by
    intro i hi hi'
    interval_cases i
    · simpa only [norm_iteratedFDeriv_one, fderiv_snd, one_pow] using
        ContinuousLinearMap.norm_snd_le ℝ (TodaState (n + 1)) (TodaState n)
    · rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
      rw [show fderiv ℝ (Prod.snd : E → TodaState n) =
        (fun _ => ContinuousLinearMap.snd ℝ (TodaState (n + 1)) (TodaState n)) from
          funext fun _ => fderiv_snd]
      simp only [fderiv_const_apply, norm_zero, one_pow, zero_le_one]
  have hJ := jet_comp_bound (Prod.snd : E → TodaState n) k contDiff_snd
    ((contDiff_toda_killing_factor n t v 2).2) z 40 1 (by norm_num) le_rfl
    (jet_bound k z.2 40 (hk _)) hs
  norm_num only [one_pow, mul_one] at hJ
  -- Two product rules combine the normalization, killing and terminal factors.
  have hqJ := jet_mul_bound q (J v) hq hK z a 80 ha (by norm_num)
    (jet_bound q z a (hab z hz)) hJ
  have hfinal := jet_mul_bound (fun z => q z * J v z) (G ∘ H)
    (hq.mul hK) (hG.comp hH) z (4 * a * 80) (2 * c * D ^ 2)
    (by positivity) (by positivity) hqJ hGH
  refine ⟨(row_lift_killing_factor_le_one n t z.2 v).1, ?_, ?_, ?_⟩
  · simpa only [norm_iteratedFDeriv_zero, q, G, Function.comp_def] using hfinal 0 (by omega)
  · simpa only [norm_iteratedFDeriv_one, q, G, Function.comp_def] using hfinal 1 (by omega)
  · simpa only [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one, q, G, Function.comp_def] using
      hfinal 2 (by omega)


/-- The normalized integrand from `exists_finite_start_toda_row_lift_transition`
has locally uniform value, first and second differential bounds. The interval
integrability of its killing potential is retained; O'Connell, Section 8. -/
theorem toda_normalized_integrand_bounds (n : ℕ) (t : ℝ≥0)
    (ψ : TodaState n → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hv : ∀ y, whittaker_value n y (ψ y))
    (F : TodaState (n + 1) × TodaState n → ℝ)
    (hF : ContDiff ℝ 2 F) (hFc : HasCompactSupport F) :
    let E := TodaState (n + 1) × TodaState n
    let J := fun (v : InputPaths n) (z : E) => Real.exp (-(∫ r : ℝ in 0..(t : ℝ),
      ∑ i : Fin n, Real.exp ((z.2 i.succ + v i.succ r.toNNReal) -
        (z.2 i.castSucc + v i.castSucc r.toNNReal))))
    ∀ x : E, ∃ b : ℝ, 0 ≤ b ∧ ∀ (p : C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
      (w : C(Iic t, ℝ)) (v : InputPaths n),
      let H := fun z : E => (Classical.choose (exists_toda_row_lift_path n) t z.1
        (p + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.2)) w ⟨t, le_rfl⟩,
        fun i => z.2 i + p ⟨t, le_rfl⟩ i)
      let f := fun z : E => (ψ z.2)⁻¹ * J v z * (ψ (H z).2 * F (H z))
      ContDiff ℝ 2 f ∧ ∀ z ∈ Metric.closedBall x 1,
        IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
          Real.exp ((z.2 i.succ + v i.succ r.toNNReal) -
            (z.2 i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ) ∧
        ‖f z‖ ≤ b ∧ ‖fderiv ℝ f z‖ ≤ b ∧ ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ b := by
  intro E J x
  obtain ⟨b, hb, h⟩ := toda_normalized_integrand_uniform_time_bounds n ψ hψ hv F hF hFc x
  exact ⟨b, hb, h t⟩

private def todaC2Prefix (n : ℕ) (t : ℝ≥0) (v : InputPaths n) :
    C(Iic t, EuclideanSpace ℝ (Fin (n + 1))) :=
  ⟨fun u => WithLp.toLp 2 (fun i => v i u.1),
    (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
      (continuous_pi fun i => (v i).continuous.comp continuous_subtype_val)⟩

private theorem continuous_todaC2Prefix (n : ℕ) (t : ℝ≥0) :
    Continuous (todaC2Prefix n t) := by
  -- Restrict the original continuous drivers to their literal compact prefix.
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
  apply continuous_pi
  intro i
  exact continuous_eval.comp (((continuous_apply i).comp continuous_fst).prodMk
    continuous_snd.subtype_val)

private theorem normalized_integrand_regular (n : ℕ) (t : ℝ≥0)
    (ψ : TodaState n → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hv : ∀ y, whittaker_value n y (ψ y))
    (F : TodaState (n + 1) × TodaState n → ℝ) (hF : ContDiff ℝ 2 F) :
    let E := TodaState (n + 1) × TodaState n
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let H := fun (z : E) (a : Ω) =>
      (Classical.choose (exists_toda_row_lift_path n) t z.1
        (todaC2Prefix n t a.1 + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.2))
        (scalarArc 0 t a.2) ⟨t, le_rfl⟩, fun i => z.2 i + a.1 i t)
    let f := fun (z : E) (a : Ω) => (ψ z.2)⁻¹ *
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((z.2 i.succ + a.1 i.succ r.toNNReal) -
          (z.2 i.castSucc + a.1 i.castSucc r.toNNReal)))) * (ψ (H z a).2 * F (H z a))
    (∀ (z : E) (a : Ω), IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((z.2 i.succ + a.1 i.succ r.toNNReal) -
        (z.2 i.castSucc + a.1 i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    (∀ a, ContDiff ℝ 2 (fun z => f z a)) ∧
      Continuous (fun a : E × Ω => f a.1 a.2) ∧
      Continuous (fun a : E × Ω => fderiv ℝ (fun z => f z a.2) a.1) ∧
      Continuous (fun a : E × Ω => fderiv ℝ (fderiv ℝ (fun z => f z a.2)) a.1) := by
  intro E Ω H f
  let D := (Fin n → ℝ) ×
    (C(Iic t, EuclideanSpace ℝ (Fin (n + 1))) × C(Iic t, ℝ))
  let d := fun a : Ω => ((fun i : Fin n => ∫ r : ℝ in 0..(t : ℝ),
    Real.exp (a.1 i.succ r.toNNReal - a.1 i.castSucc r.toNNReal)),
    (todaC2Prefix n t a.1, scalarArc 0 t a.2))
  -- The time weights and compact drivers vary continuously under the original law.
  have hd : Continuous d := by
    apply Continuous.prodMk
    · apply continuous_pi
      intro i
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' _ 0 (t : ℝ)
      exact ((continuous_eval.comp
        (((continuous_apply i.succ).comp continuous_fst.fst).prodMk
          (continuous_real_toNNReal.comp continuous_snd))).sub
        (continuous_eval.comp
          (((continuous_apply i.castSucc).comp continuous_fst.fst).prodMk
            (continuous_real_toNNReal.comp continuous_snd)))).rexp
    · apply ((continuous_todaC2Prefix n t).comp continuous_fst).prodMk
      have hw : Continuous (scalarArc 0 t) := by
        apply ContinuousMap.continuous_of_continuous_uncurry
        exact (continuous_eval.comp (continuous_fst.prodMk
          (continuous_const.add continuous_snd.subtype_val))).sub
            ((continuous_eval_const 0).comp continuous_fst)
      exact hw.comp continuous_snd
  let M := fun a : E × D => (ψ a.1.2)⁻¹ *
    Real.exp (-(∑ i : Fin n, a.2.1 i * Real.exp (a.1.2 i.succ - a.1.2 i.castSucc))) *
    (ψ (fun i => a.1.2 i + a.2.2.1 ⟨t, le_rfl⟩ i) *
      F (Classical.choose (exists_toda_row_lift_path n) t a.1.1
        (a.2.2.1 + ContinuousMap.const (Iic t) (WithLp.toLp 2 a.1.2))
        a.2.2.2 ⟨t, le_rfl⟩, fun i => a.1.2 i + a.2.2.1 ⟨t, le_rfl⟩ i))
  -- The finite-sum potential is smooth in its weights, starts and compact drivers.
  have hq := (toda_whittaker_reciprocal_local_bounds n ψ hψ hv).1
  have hG : ContDiff ℝ 2 (fun z : E => ψ z.2 * F z) :=
    ((hψ.of_le (by simp)).comp contDiff_snd).mul hF
  have hK : ContDiff ℝ 2 (fun a : E × D =>
      Real.exp (-(∑ i : Fin n, a.2.1 i * Real.exp (a.1.2 i.succ - a.1.2 i.castSucc)))) := by
    apply ContDiff.exp
    apply ContDiff.neg
    apply ContDiff.sum
    intro i _
    exact ((contDiff_apply ℝ ℝ i).comp contDiff_snd.fst).mul
      ((((contDiff_apply ℝ ℝ i.succ).comp contDiff_fst.snd).sub
        ((contDiff_apply ℝ ℝ i.castSucc).comp contDiff_fst.snd)).exp)
  have hM : ContDiff ℝ 2 M := ((hq.comp contDiff_fst).mul hK).mul
    (hG.comp ((contDiff_chosen_toda_joint_endpoint_with_drivers n t 2).comp
      (contDiff_fst.prodMk contDiff_snd.snd)))
  -- Pull out the initial exponential in each edge integral, as in the source.
  have heq : f = fun z a => M (z, d a) := by
    funext z a
    have hp := (row_lift_killing_potential_affine n t 0 z.2 a.1 1).2.2
    simp only [zero_add, one_smul, Pi.zero_apply, one_mul] at hp
    dsimp only [f]
    rw [hp]
    rfl
  -- Partial differentiation of the joint smooth function gives continuous spatial jets.
  have h1 : ContDiff ℝ 1 (fun a : E × D => fderiv ℝ (fun z => M (z, a.2)) a.1) :=
    (hM.comp (contDiff_snd.prodMk contDiff_fst.snd)).fderiv contDiff_fst (by norm_num)
  have h2 : ContDiff ℝ 0 (fun a : E × D =>
      fderiv ℝ (fderiv ℝ (fun z => M (z, a.2))) a.1) :=
    (h1.comp (contDiff_snd.prodMk contDiff_fst.snd)).fderiv contDiff_fst (by norm_num)
  refine ⟨fun z a => (row_lift_killing_factor_le_one n t z.2 a.1).1, ?_⟩
  rw [heq]
  exact ⟨fun a => hM.comp (contDiff_id.prodMk contDiff_const),
    hM.continuous.comp (continuous_fst.prodMk (hd.comp continuous_snd)),
    h1.continuous.comp (continuous_fst.prodMk (hd.comp continuous_snd)),
    h2.continuous.comp (continuous_fst.prodMk (hd.comp continuous_snd))⟩

private theorem normalized_expectation_c2 (n : ℕ) (t : ℝ≥0)
    (ψ : TodaState n → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hv : ∀ y, whittaker_value n y (ψ y))
    (F : TodaState (n + 1) × TodaState n → ℝ)
    (hF : ContDiff ℝ 2 F) (hFc : HasCompactSupport F)
    (μ : Measure (InputPaths n × C(ℝ≥0, ℝ))) [IsFiniteMeasure μ] :
    let E := TodaState (n + 1) × TodaState n
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let H := fun (z : E) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      (Classical.choose (exists_toda_row_lift_path n) t z.1
        (todaC2Prefix n t a.1 + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.2))
        (scalarArc 0 t a.2) ⟨t, le_rfl⟩, fun i => z.2 i + a.1 i t)
    let f := fun (z : E) (a : InputPaths n × C(ℝ≥0, ℝ)) => (ψ z.2)⁻¹ *
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((z.2 i.succ + a.1 i.succ r.toNNReal) -
          (z.2 i.castSucc + a.1 i.castSucc r.toNNReal)))) * (ψ (H z a).2 * F (H z a))
    (∀ (z : E) (a : Ω), IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((z.2 i.succ + a.1 i.succ r.toNNReal) -
        (z.2 i.castSucc + a.1 i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    (∀ x, Integrable (f x) μ ∧
      Integrable (fun a => fderiv ℝ (fun z => f z a) x) μ ∧
      Integrable (fun a => fderiv ℝ (fderiv ℝ (fun z => f z a)) x) μ) ∧
    ContDiff ℝ 2 (fun x => ∫ a, f x a ∂μ) ∧
    (∀ x, fderiv ℝ (fun z => ∫ a, f z a ∂μ) x =
      ∫ a, fderiv ℝ (fun z => f z a) x ∂μ) ∧
    (∀ x, fderiv ℝ (fderiv ℝ (fun z => ∫ a, f z a ∂μ)) x =
      ∫ a, fderiv ℝ (fderiv ℝ (fun z => f z a)) x ∂μ) := by
  intro E Ω H f
  -- Joint regularity gives measurability of the value and both spatial derivatives.
  obtain ⟨htime, hc, hc0, hc1, hc2⟩ := normalized_integrand_regular n t ψ hψ hv F hF
  have hbound := toda_normalized_integrand_bounds n t ψ hψ hv F hF hFc
  have hi (x : E) : Integrable (f x) μ := by
    obtain ⟨b, _, hb⟩ := hbound x
    apply (integrable_const b).mono'
      ((hc0.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    exact ae_of_all _ fun a =>
      ((hb (todaC2Prefix n t a.1) (scalarArc 0 t a.2) a.1).2 x
        (Metric.mem_closedBall_self zero_le_one)).2.1
  have hdom : ∀ x : E, ∃ g, Integrable g μ ∧ ∀ y ∈ Metric.ball x 1, ∀ a,
      ‖fderiv ℝ (fun z => f z a) y‖ ≤ g a ∧
      ‖fderiv ℝ (fderiv ℝ (fun z => f z a)) y‖ ≤ g a := by
    intro x
    obtain ⟨b, _, hb⟩ := hbound x
    refine ⟨fun _ => b, integrable_const b, fun y hy a => ?_⟩
    exact ((hb (todaC2Prefix n t a.1) (scalarArc 0 t a.2) a.1).2 y
      (Metric.ball_subset_closedBall hy)).2.2
  -- Constant envelopes are integrable under the actual finite product driver law.
  obtain ⟨hint, hcd, hd, hd'⟩ := FeynmanKacRegularityAux.contDiff_two_integral_of_dominated
    μ f hc hi
    (fun x => (hc1.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x => (hc2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable) hdom
  exact ⟨htime, fun x => ⟨hi x, hint x⟩, hcd, hd, hd'⟩

private theorem measurable_toda_c2_density (n : ℕ) (ψ : TodaState n → ℝ)
    (hψ : Continuous ψ) (t : ℝ≥0) (y : TodaState n) :
    (∀ v : InputPaths n, IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    Measurable (fun v : InputPaths n => Real.exp (-(∫ r : ℝ in 0..(t : ℝ),
      ∑ i : Fin n, Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal)))) *
          ψ (fun i => y i + v i t) / ψ y) := by
  -- Retain time integrability, then restrict joint density continuity to the horizon.
  refine ⟨fun v => (row_lift_killing_factor_le_one n t y v).1, ?_⟩
  exact ((row_lift_density_continuous n ψ hψ y).2.comp
    (continuous_const.prodMk (continuous_id.prodMk
      (continuous_const : Continuous (fun _ : InputPaths n => (0 : C(ℝ≥0, ℝ))))))).measurable

/-- A spatial regularity helper for the O'Connell Section 8 transition:
`exists_finite_start_toda_row_lift_transition` and
`FeynmanKacRegularityAux.contDiff_two_integral_of_dominated` yield C² regularity
and both differential exchanges by dominated differentiation, including at zero duration. -/
theorem exists_finite_start_toda_row_lift_transition_c2 (n : ℕ) :
    let E := TodaState (n + 1) × TodaState n
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let S := fun (t : ℝ≥0) (y : TodaState n) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
              C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let H := fun (t : ℝ≥0) (z : E) (a : Ω) =>
      (Classical.choose (exists_toda_row_lift_path n) t z.1 (S t z.2 a.1)
        (scalarArc 0 t a.2) ⟨t, le_rfl⟩, fun i => z.2 i + a.1 i t)
    ∃ ψ : TodaState n → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ y, whittaker_value n y (ψ y)) ∧
      ∀ W : ProbabilityMeasure C(ℝ≥0, ℝ),
        IsBrownianReal (fun u w => w u) W.toMeasure →
        let μ := (brownianInputLaw n W).prod W.toMeasure
        let R := fun (t : ℝ≥0) (y : TodaState n) (v : InputPaths n) =>
          Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
            Real.exp ((y i.succ + v i.succ r.toNNReal) -
              (y i.castSucc + v i.castSucc r.toNNReal)))) *
                ψ (fun i => y i + v i t) / ψ y
        ∃ P : ℝ≥0 → Kernel E E,
          (∀ t, IsMarkovKernel (P t)) ∧ P 0 = Kernel.id ∧
          (∀ s q, P (s + q) = Kernel.comp (P q) (P s)) ∧
          (∀ t z, P t z = (((brownianInputLaw n W).withDensity
            (fun v => ENNReal.ofReal (R t z.2 v))).prod W.toMeasure).map (H t z)) ∧
          ∀ (t : ℝ≥0) (F : E → ℝ), ContDiff ℝ 2 F → HasCompactSupport F →
            let f := fun (z : E) (a : Ω) => (ψ z.2)⁻¹ *
              Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
                Real.exp ((z.2 i.succ + a.1 i.succ r.toNNReal) -
                  (z.2 i.castSucc + a.1 i.castSucc r.toNNReal)))) *
                    (ψ (H t z a).2 * F (H t z a))
            (∀ (z : E) (a : Ω), IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
              Real.exp ((z.2 i.succ + a.1 i.succ r.toNNReal) -
                (z.2 i.castSucc + a.1 i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
            (∀ z, Integrable F (P t z) ∧ Integrable (f z) μ ∧
              Integrable (fun a => fderiv ℝ (fun y => f y a) z) μ ∧
              Integrable (fun a => fderiv ℝ (fderiv ℝ (fun y => f y a)) z) μ) ∧
            (∀ z, (∫ u, F u ∂P t z) = ∫ a, f z a ∂μ) ∧
            ContDiff ℝ 2 (fun z => ∫ u, F u ∂P t z) ∧
            (∀ z, fderiv ℝ (fun y => ∫ u, F u ∂P t y) z =
              ∫ a, fderiv ℝ (fun y => f y a) z ∂μ) ∧
            (∀ z, fderiv ℝ (fderiv ℝ (fun y => ∫ u, F u ∂P t y)) z =
              ∫ a, fderiv ℝ (fderiv ℝ (fun y => f y a)) z ∂μ) := by
  intro E Ω S H
  -- Retain the common Whittaker witness and the exact original transition kernel.
  obtain ⟨ψ, hψ, hv, htrans⟩ := exists_finite_start_toda_row_lift_transition n
  refine ⟨ψ, hψ, hv, ?_⟩
  intro W hW μ R
  obtain ⟨hcert, K, -, -, L, -, -, -, P, hP, hzero, hsem, -, hterm, -⟩ := htrans W hW
  clear htrans
  have : ∀ t, IsMarkovKernel (P t) := hP
  have hmap (t : ℝ≥0) (z : E) : P t z =
      (((brownianInputLaw n W).withDensity (fun v => ENNReal.ofReal (R t z.2 v))).prod
        W.toMeasure).map (H t z) := by
    convert (hterm t z).1.symm using 1
    congr 1
    funext a
    apply Prod.ext
    · rfl
    funext i
    change z.2 i + a.1 i t = z.2 i + a.1 i (0 + t)
    rw [zero_add]
  clear hterm K L
  refine ⟨P, hP, hzero, hsem, hmap, ?_⟩
  intro t F hF hFc f
  -- Identify the literal translated prefix with the compact-driver affine map.
  have hS (y : TodaState n) (v : InputPaths n) : S t y v =
      todaC2Prefix n t v + ContinuousMap.const (Iic t) (WithLp.toLp 2 y) := by
    apply ContinuousMap.ext
    intro u
    ext i
    change y i + v i (0 + u.1) = v i u.1 + y i
    rw [zero_add, add_comm]
  have hH (z : E) (a : Ω) : H t z a =
      (Classical.choose (exists_toda_row_lift_path n) t z.1
        (todaC2Prefix n t a.1 + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.2))
        (scalarArc 0 t a.2) ⟨t, le_rfl⟩, fun i => z.2 i + a.1 i t) := by
    dsimp only [H]
    rw [hS]
  have hf : f = fun (z : E) (a : Ω) => (ψ z.2)⁻¹ *
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((z.2 i.succ + a.1 i.succ r.toNNReal) -
          (z.2 i.castSucc + a.1 i.castSucc r.toNNReal)))) *
        (ψ (fun i => z.2 i + a.1 i t) * F
          (Classical.choose (exists_toda_row_lift_path n) t z.1
            (todaC2Prefix n t a.1 + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.2))
            (scalarArc 0 t a.2) ⟨t, le_rfl⟩, fun i => z.2 i + a.1 i t)) := by
    funext z a
    dsimp only [f]
    rw [hH]
  have hreg :
      (∀ x, Integrable (f x) μ ∧
        Integrable (fun a => fderiv ℝ (fun z => f z a) x) μ ∧
        Integrable (fun a => fderiv ℝ (fderiv ℝ (fun z => f z a)) x) μ) ∧
      ContDiff ℝ 2 (fun x => ∫ a, f x a ∂μ) ∧
      (∀ x, fderiv ℝ (fun z => ∫ a, f z a ∂μ) x =
        ∫ a, fderiv ℝ (fun z => f z a) x ∂μ) ∧
      (∀ x, fderiv ℝ (fderiv ℝ (fun z => ∫ a, f z a ∂μ)) x =
        ∫ a, fderiv ℝ (fderiv ℝ (fun z => f z a)) x ∂μ) := by
    simpa only [hf] using (normalized_expectation_c2 n t ψ hψ hv F hF hFc μ).2
  obtain ⟨hint, hcd, hd, hd'⟩ := hreg
  -- Measurability of the actual endpoint permits the exact pushforward integral.
  have hHT (z : E) : Measurable (H t z) := by
    have he : (H t z) = fun a : Ω =>
        (Classical.choose (exists_toda_row_lift_path n) t z.1
          (todaC2Prefix n t a.1 + ContinuousMap.const (Iic t) (WithLp.toLp 2 z.2))
          (scalarArc 0 t a.2) ⟨t, le_rfl⟩,
          fun i => z.2 i + todaC2Prefix n t a.1 ⟨t, le_rfl⟩ i) := funext (hH z)
    rw [he]
    exact (contDiff_chosen_toda_joint_endpoint_with_drivers n t 0).continuous.measurable.comp
      (measurable_const.prodMk
        (((continuous_todaC2Prefix n t).measurable.comp measurable_fst).prodMk
          ((measurable_scalarArc 0 t).comp measurable_snd)))
  -- Undo the endpoint pushforward and density under the original Brownian product law.
  have hI (z : E) : (∫ u, F u ∂P t z) = ∫ a, f z a ∂μ := by
    have hRv : Measurable (fun v : InputPaths n => R t z.2 v) :=
      (measurable_toda_c2_density n ψ hψ.continuous t z.2).2
    have hR : Measurable (fun a : Ω => R t z.2 a.1) := hRv.comp measurable_fst
    rw [hmap, integral_map (hHT z).aemeasurable hF.continuous.aestronglyMeasurable,
      prod_withDensity_left hRv.ennreal_ofReal,
      integral_withDensity_eq_integral_toReal_smul hR.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    apply ae_of_all
    intro a
    have hp : 0 ≤ R t z.2 a.1 := ((hcert z.2 t).2.1 a.1).le
    change (ENNReal.ofReal (R t z.2 a.1)).toReal • F (H t z a) = f z a
    rw [ENNReal.toReal_ofReal hp, smul_eq_mul]
    change (Real.exp _ * ψ (fun i => z.2 i + a.1 i t) / ψ z.2) * F (H t z a) = _
    change _ = (ψ z.2)⁻¹ * Real.exp _ * (ψ (H t z a).2 * F (H t z a))
    have hl : (H t z a).2 = fun i => z.2 i + a.1 i t := rfl
    rw [hl]
    ring
  -- Transfer C² and both exchange formulas to the same Markov transition.
  have hfun : (fun z => ∫ u, F u ∂P t z) = fun z => ∫ a, f z a ∂μ := funext hI
  refine ⟨fun z a => (row_lift_killing_factor_le_one n t z.2 a.1).1,
    fun z => ⟨?_, hint z⟩, hI, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hFc.exists_bound_of_continuous hF.continuous
    exact (integrable_const b).mono' hF.continuous.aestronglyMeasurable
      (ae_of_all _ hb)
  · rw [hfun]
    exact hcd
  · rw [hfun]
    exact hd
  · rw [hfun]
    exact hd'

end PathLaws.Polymer.OCY
