module

public import PathLaws.Polymer.OCY.TodaRowLiftCompactAffine
public import PathLaws.Polymer.OCY.TodaRowLiftAffineBrownian
public import PathLaws.Polymer.OCY.TodaRowLiftAffineKilling

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal ContDiff Topology

namespace PathLaws.Polymer.OCY

/-- Exact transport of the actual normalized affine expectation to the free
product law, with all integral certificates. This separates the compact test
and the literal killing correction for step 1 of
`runs/KM-TODA-SEMIGROUP-435/plan.md`, using
`toda_row_lift_diffusion_generator` and
`toda_row_lift_affine_killing_integrable`. The independent final scalar and
shared lower paths are preserved. -/
theorem toda_row_lift_affine_density_transport (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (t : ℝ≥0) (z : TodaState (n + 1) × TodaState n) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let E := U × V
    let R := fun (s : ℝ≥0) (y : V) (v : InputPaths n) =>
      Real.exp (-(∫ r : ℝ in 0..(s : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)))) *
        ψ (fun i => y i + v i s) / ψ y
    let Q := fun s y => (brownianInputLaw n W).withDensity
      (fun v => ENNReal.ofReal (R s y v))
    let M := fun (s : ℝ≥0) (p : E) => (Q s p.2).prod W.toMeasure
    let H := fun (s : ℝ≥0) (p : E) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      (p.1 + (Fin.snoc (fun i => a.1 i s) (a.2 s) : U),
        ((fun i => p.2 i + a.1 i s) : V))
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let k := fun a : InputPaths n × C(ℝ≥0, ℝ) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((z.2 i.succ + a.1 i.succ r.toNNReal) -
          (z.2 i.castSucc + a.1 i.castSucc r.toNNReal))))
    let g := fun p : E => ψ p.2 * f p
    Integrable (fun a => g (H t z a)) μ ∧
    Integrable (fun a => (k a - 1) * g (H t z a)) μ ∧
    Integrable (fun a => f (H t z a)) (M t z) ∧
    (∫ a, f (H t z a) ∂M t z) =
      ((∫ a, g (H t z a) ∂μ) +
        ∫ a, (k a - 1) * g (H t z a) ∂μ) / ψ z.2 := by
  intro U V E R Q M H μ k g
  have hs := (whittaker_values_ground_state n ψ hψ).1
  have hH : Continuous (H t z) := by
    apply Continuous.prodMk
    · apply Continuous.add continuous_const
      apply continuous_pi
      intro j
      cases j using Fin.lastCases with
      | last =>
          simp only [Fin.snoc_last]
          exact
            (continuous_eval_const t).comp
              (continuous_snd : Continuous (fun a : InputPaths n × C(ℝ≥0, ℝ) => a.2))
      | cast i =>
          simp only [Fin.snoc_castSucc]
          exact
            (continuous_eval_const t).comp ((continuous_apply i).comp
              (continuous_fst : Continuous (fun a : InputPaths n × C(ℝ≥0, ℝ) => a.1)))
    · apply continuous_pi
      intro i
      exact continuous_const.add ((continuous_eval_const t).comp
        ((continuous_apply i).comp continuous_fst))
  -- The weighted compact test is bounded on the entire joint state space.
  have hg : Continuous g := (hs.continuous.comp continuous_snd).mul hf.continuous
  obtain ⟨B, hB⟩ := (hfc.mul_left : HasCompactSupport g).exists_bound_of_continuous hg
  have hi : Integrable (fun a => g (H t z a)) μ :=
    (integrable_const B).mono' (hg.comp hH).aestronglyMeasurable
      (ae_of_all _ fun a => hB (H t z a))
  have hc : Integrable (fun a => (k a - 1) * g (H t z a)) μ :=
    toda_row_lift_affine_killing_integrable n ψ hψ W f hf hfc t z
  -- Measurability of the literal potential integral permits density transport.
  have hJ : Continuous (fun v : InputPaths n =>
      ∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((z.2 i.succ + v i.succ r.toNNReal) -
          (z.2 i.castSucc + v i.castSucc r.toNNReal))) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' _ 0 (t : ℝ)
    apply continuous_finsetSum
    intro i _
    exact ((continuous_const.add (continuous_eval.comp
      (((continuous_apply i.succ).comp continuous_fst).prodMk
        (continuous_real_toNNReal.comp continuous_snd)))).sub
      (continuous_const.add (continuous_eval.comp
        (((continuous_apply i.castSucc).comp continuous_fst).prodMk
          (continuous_real_toNNReal.comp continuous_snd))))).rexp
  have hlow : Continuous (fun v : InputPaths n => (fun i => z.2 i + v i t : V)) := by
    apply continuous_pi
    intro i
    exact continuous_const.add ((continuous_eval_const t).comp (continuous_apply i))
  have hRm : Measurable (R t z.2) :=
    ((hJ.neg.rexp.mul (hs.continuous.comp hlow)).div_const _).measurable
  have hRp (v : InputPaths n) : 0 ≤ R t z.2 v :=
    (div_pos (mul_pos (Real.exp_pos _) (hψ _).2.1) (hψ _).2.1).le
  have hM : M t z = μ.withDensity (fun a => ENNReal.ofReal (R t z.2 a.1)) :=
    prod_withDensity_left hRm.ennreal_ofReal
  -- Absorb the lower Whittaker numerator before splitting off killing.
  have hm : Measurable (fun a : InputPaths n × C(ℝ≥0, ℝ) =>
      ENNReal.ofReal (R t z.2 a.1)) := by
    simpa only [Function.comp_def] using (hRm.comp measurable_fst).ennreal_ofReal
  have he : (fun a : InputPaths n × C(ℝ≥0, ℝ) =>
      (ENNReal.ofReal (R t z.2 a.1)).toReal • f (H t z a)) =
      (fun a => (g (H t z a) + (k a - 1) * g (H t z a)) / ψ z.2) := by
    funext a
    rw [ENNReal.toReal_ofReal (hRp a.1), smul_eq_mul]
    dsimp only [R, H, g, k]
    ring
  have hactual : Integrable (fun a => f (H t z a)) (M t z) := by
    rw [hM, integrable_withDensity_iff_integrable_smul' hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), he]
    exact (hi.add hc).div_const _
  refine ⟨hi, hc, hactual, ?_⟩
  rw [hM, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), he, integral_div, integral_add hi hc]

/-- The literal affine killing contribution remains uniform on compact sets
after division by the starting Whittaker value. This normalization step in
`runs/KM-TODA-SEMIGROUP-435/plan.md`, step 1, for
`toda_row_lift_diffusion_generator` uses
`toda_row_lift_compact_affine_killing_tendsto` and
`toda_row_lift_compact_whittaker_lower_bound`. The time radius precedes both
the start and the time variable, including for the empty compact set. -/
theorem toda_row_lift_compact_affine_normalized_killing (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (S : Set (TodaState (n + 1) × TodaState n)) (hS : IsCompact S) :
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let H := fun (t : ℝ≥0) (z : TodaState (n + 1) × TodaState n)
        (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      (z.1 + (Fin.snoc (fun i => a.1 i t) (a.2 t) : TodaState (n + 1)),
        (fun i => z.2 i + a.1 i t : TodaState n))
    let V := fun y : TodaState n => ∑ i : Fin n, Real.exp (y i.succ - y i.castSucc)
    let k := fun (t : ℝ≥0) (z : TodaState (n + 1) × TodaState n)
        (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ),
        V (fun i => z.2 i + a.1 i r.toNNReal)))
    let g := fun p : TodaState (n + 1) × TodaState n => ψ p.2 * f p
    (∀ z ∈ S, ∀ t : ℝ≥0,
      Integrable (fun a => (k t z a - 1) * g (H t z a)) μ ∧
      Integrable (fun a => ((k t z a - 1) * g (H t z a)) / ψ z.2) μ) ∧
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → t < η →
      ∀ z ∈ S,
        |((∫ a, (k t.toNNReal z a - 1) * g (H t.toNNReal z a) ∂μ) / t) / ψ z.2 -
          (-V z.2 * f z)| ≤ ε := by
  intro μ H V k g
  constructor
  · intro z _ t
    -- Division by the positive starting value preserves the integral certificate.
    have hi := toda_row_lift_affine_killing_integrable n ψ hψ W f hf hfc t z
    exact ⟨hi, hi.div_const _⟩
  · intro ε hε
    -- Choose one positive denominator bound before choosing a start.
    obtain ⟨c, hc, hcS⟩ := toda_row_lift_compact_whittaker_lower_bound n ψ hψ S hS
    obtain ⟨η, hη, hηb⟩ := toda_row_lift_compact_affine_killing_tendsto
      n ψ hψ W hW f hf hfc S hS (ε * c) (mul_pos hε hc)
    refine ⟨η, hη, ?_⟩
    intro t ht htη z hz
    have hb := hηb t ht htη z hz
    have hp : 0 < ψ z.2 := (hψ z.2).2.1
    have he : (-V z.2 * g z) / ψ z.2 = -V z.2 * f z := by
      dsimp only [g]
      field_simp
    -- Normalize the uniform numerator error, using the same time radius.
    rw [← he, ← sub_div, abs_div, abs_of_pos hp]
    apply (div_le_iff₀ hp).2
    exact hb.trans (mul_le_mul_of_nonneg_left (hcS z hz) hε.le)

private theorem affine_increment_continuous (n : ℕ) (t : ℝ≥0) :
    Continuous (fun a : InputPaths n × C(ℝ≥0, ℝ) =>
      ((Fin.snoc (fun i => a.1 i t) (a.2 t) : TodaState (n + 1)),
        (fun i => a.1 i t : TodaState n))) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro j
    cases j using Fin.lastCases with
    | last =>
        simp only [Fin.snoc_last]
        exact (continuous_eval_const t).comp
          (continuous_snd : Continuous (fun a : InputPaths n × C(ℝ≥0, ℝ) => a.2))
    | cast i =>
        simp only [Fin.snoc_castSucc]
        exact (continuous_eval_const t).comp ((continuous_apply i).comp
          (continuous_fst : Continuous (fun a : InputPaths n × C(ℝ≥0, ℝ) => a.1)))
  · apply continuous_pi
    intro i
    exact (continuous_eval_const t).comp ((continuous_apply i).comp continuous_fst)

private theorem affine_scaled_integral (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (g : TodaState (n + 1) × TodaState n → ℝ) (hg : Continuous g)
    (hgc : HasCompactSupport g)
    (t : ℝ≥0) (z : TodaState (n + 1) × TodaState n) :
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let Z := fun (r : ℝ≥0) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      ((Fin.snoc (fun i => a.1 i r) (a.2 r) : TodaState (n + 1)),
        (fun i => a.1 i r : TodaState n))
    Integrable (fun a => g (z + Z t a)) μ ∧
    Integrable (fun a => g (z + Real.sqrt (t : ℝ) • Z 1 a)) μ ∧
    (∫ a, g (z + Z t a) ∂μ) = ∫ a, g (z + Real.sqrt (t : ℝ) • Z 1 a) ∂μ := by
  intro μ Z
  let E := TodaState (n + 1) × TodaState n
  have hZ := affine_increment_continuous n
  have hc : Continuous (fun x : E => g (z + x)) := hg.comp
    (continuous_const.add continuous_id)
  have hsm : Measurable (fun v : E => Real.sqrt (t : ℝ) • v) := by fun_prop
  -- Transport the full shared and independent increment law at once.
  have h₁ := integral_map (μ := μ) (hZ t).measurable.aemeasurable hc.aestronglyMeasurable
  have h₂ := toda_row_lift_affine_brownian_scaling n W hW t
  have h₃ := integral_map (μ := μ.map (Z 1)) hsm.aemeasurable hc.aestronglyMeasurable
  have hsc : Continuous (fun v : E => g (z + Real.sqrt (t : ℝ) • v)) := by fun_prop
  have h₄ := integral_map (μ := μ) (hZ 1).measurable.aemeasurable hsc.aestronglyMeasurable
  -- Compact support bounds both transported tests under the probability law.
  obtain ⟨B, hB⟩ := hgc.exists_bound_of_continuous hg
  have hactual : Continuous (fun a => g (z + Z t a)) := by fun_prop
  have hscaled : Continuous (fun a => g (z + Real.sqrt (t : ℝ) • Z 1 a)) := by fun_prop
  refine ⟨(integrable_const B).mono' hactual.aestronglyMeasurable (ae_of_all _ fun a => hB _),
    (integrable_const B).mono' hscaled.aestronglyMeasurable (ae_of_all _ fun a => hB _), ?_⟩
  exact h₁.symm.trans ((congrArg (fun ν : Measure E => ∫ x, g (z + x) ∂ν) h₂).trans
    (h₃.trans h₄))

private theorem affine_brownian_polynomial_integral (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (g : TodaState (n + 1) × TodaState n → ℝ)
    (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
    (z : TodaState (n + 1) × TodaState n) (s : ℝ) :
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let Z := fun a : InputPaths n × C(ℝ≥0, ℝ) =>
      ((Fin.snoc (fun i => a.1 i 1) (a.2 1) : TodaState (n + 1)),
        (fun i => a.1 i 1 : TodaState n))
    let D := fderiv ℝ (fderiv ℝ g) z
    Integrable (fun a => g (z + s • Z a)) μ ∧
    Integrable (fun a => g (z + s • Z a) - g z - s * fderiv ℝ g z (Z a) -
      s ^ 2 * (1 / 2 : ℝ) * D (Z a) (Z a)) μ ∧
    (∫ a, g (z + s • Z a) - g z - s * fderiv ℝ g z (Z a) -
      s ^ 2 * (1 / 2 : ℝ) * D (Z a) (Z a) ∂μ) =
      (∫ a, g (z + s • Z a) ∂μ) - g z - s ^ 2 * (1 / 2 : ℝ) *
        ((∑ i : Fin (n + 1), D
          ((Pi.single i.castSucc 1 : TodaState (n + 1)), (Pi.single i 1 : TodaState n))
          ((Pi.single i.castSucc 1 : TodaState (n + 1)), (Pi.single i 1 : TodaState n))) +
          D ((Pi.single (Fin.last (n + 1)) 1 : TodaState (n + 1)), 0)
            ((Pi.single (Fin.last (n + 1)) 1 : TodaState (n + 1)), 0)) := by
  intro μ Z D
  have hl := toda_row_lift_affine_brownian_centered n W hW (fderiv ℝ g z)
  have hq := toda_row_lift_affine_brownian_quadratic_moment n W hW D
  obtain ⟨B, hB⟩ := hgc.exists_bound_of_continuous hg.continuous
  have hZ : Continuous Z := affine_increment_continuous n 1
  have hc : Continuous (fun a => g (z + s • Z a)) := by fun_prop
  have hi : Integrable (fun a => g (z + s • Z a)) μ :=
    (integrable_const B).mono' hc.aestronglyMeasurable (ae_of_all _ fun a => hB _)
  have hli : Integrable (fun a => fderiv ℝ g z (Z a)) μ := hl.1
  have hqi : Integrable (fun a => D (Z a) (Z a)) μ := hq.1
  have hl0 : (∫ a, fderiv ℝ g z (Z a) ∂μ) = 0 := hl.2
  -- Centering removes the linear term; the shared covariance fixes the quadratic term.
  have hi₁ : Integrable (fun a => g (z + s • Z a) - g z) μ := hi.sub (integrable_const _)
  have hi₂ : Integrable (fun a => g (z + s • Z a) - g z - s * fderiv ℝ g z (Z a)) μ :=
    hi₁.sub (hli.const_mul s)
  refine ⟨hi, hi₂.sub (hqi.const_mul (s ^ 2 * (1 / 2 : ℝ))), ?_⟩
  have hsplit := integral_sub hi₂ (hqi.const_mul (s ^ 2 * (1 / 2 : ℝ)))
  have hsplit₂ := integral_sub hi₁ (hli.const_mul s)
  have hsplit₁ := integral_sub hi (integrable_const (g z))
  rw [hsplit, hsplit₂, hsplit₁, integral_const, probReal_univ, one_smul,
    integral_const_mul, hl0, mul_zero, sub_zero, integral_const_mul]
  rw [show (∫ a, D (Z a) (Z a) ∂μ) = _ from hq.2]
  simp only [Prod.mk_add_mk, add_zero, zero_add]

/-- Compact-uniform normalized free affine expansion, using
`toda_row_lift_compact_brownian_taylor`,
`toda_row_lift_affine_brownian_scaling`,
`toda_row_lift_affine_brownian_centered`, and
`toda_row_lift_affine_brownian_quadratic_moment`. This is the free part of
step 1 of `runs/KM-TODA-SEMIGROUP-435/plan.md` for
`toda_row_lift_diffusion_generator`. -/
theorem toda_row_lift_compact_affine_free_expansion (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (S : Set (TodaState (n + 1) × TodaState n)) (hS : IsCompact S) :
    let E := TodaState (n + 1) × TodaState n
    let μ := (brownianInputLaw n W).prod W.toMeasure
    let Z := fun (t : ℝ≥0) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      ((Fin.snoc (fun i => a.1 i t) (a.2 t) : TodaState (n + 1)),
        (fun i => a.1 i t : TodaState n))
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : TodaState (n + 1)), (0 : TodaState n))
    let Y := fun i : Fin (n + 1) => ((0 : TodaState (n + 1)), (Pi.single i 1 : TodaState n))
    let g := fun p : E => ψ p.2 * f p
    let A := fun z : E => (1 / 2 : ℝ) *
      ((∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ g p (X i.castSucc + Y i)) z
        (X i.castSucc + Y i)) +
        fderiv ℝ (fun p => fderiv ℝ g p (X (Fin.last (n + 1)))) z (X (Fin.last (n + 1))))
    (∀ (t : ℝ≥0) (z : E), Integrable (fun a => g (z + Z t a)) μ) ∧
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → t < η →
      ∀ z ∈ S, |(((∫ a, g (z + Z t.toNNReal a) ∂μ) - g z) / t - A z) / ψ z.2| ≤ ε := by
  intro E μ Z X Y g A
  constructor
  · intro t z
    -- The weighted endpoint is integrable under the free product law.
    exact (toda_row_lift_affine_density_transport n ψ hψ W f hf hfc t z).1
  · intro ε hε
    have hg : ContDiff ℝ ∞ g :=
      ((whittaker_values_ground_state n ψ hψ).1.comp contDiff_snd).mul hf
    have hg' : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
    have hdir (z x : E) : fderiv ℝ (fun p => fderiv ℝ g p x) z x =
        fderiv ℝ (fderiv ℝ g) z x x := by
      rw [fderiv_clm_apply (hg'.differentiable (by simp) z) (differentiableAt_const x)]
      simp only [add_apply, ContinuousLinearMap.comp_apply, fderiv_const_apply,
        zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply]
    have hZ := affine_increment_continuous n
    obtain ⟨δ, hδ, hb⟩ := toda_row_lift_compact_brownian_taylor
      n ψ hψ f hf hfc W hW S hS ε hε
    refine ⟨δ ^ 2, sq_pos_of_pos hδ, ?_⟩
    intro t ht htδ z hz
    let s := Real.sqrt t
    have hs : s ^ 2 = t := Real.sq_sqrt ht.le
    have hsδ : |s| < δ := by
      rw [abs_of_nonneg (Real.sqrt_nonneg t)]
      exact (Real.sqrt_lt' hδ).2 htδ
    have htt : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht.le
    -- Transfer the entire affine increment law, with common lower coordinates.
    have hscale : (∫ a, g (z + Z t.toNNReal a) ∂μ) =
        ∫ a, g (z + s • Z 1 a) ∂μ := by
      simpa only [htt] using (affine_scaled_integral n W hW g hg.continuous hfc.mul_left t.toNNReal z).2.2
    let D := fderiv ℝ (fderiv ℝ g) z
    let F := fun x : E => g (z + s • x) - g z - s * fderiv ℝ g z x -
      s ^ 2 * (1 / 2 : ℝ) * D x x
    have hF : Continuous F := by
      dsimp only [F]
      fun_prop
    -- Integrate a single compact-uniform Taylor remainder, then cancel the mean.
    have he := (hb s hsδ z hz).2
    change |(∫ x, g (z + s • x) - g z - s * fderiv ℝ g z x -
      s ^ 2 * (1 / 2 : ℝ) * fderiv ℝ (fun p => fderiv ℝ g p x) z x ∂μ.map (Z 1)) / ψ z.2| ≤
      ε * s ^ 2 at he
    simp_rw [hdir] at he
    change |(∫ x, F x ∂μ.map (Z 1)) / ψ z.2| ≤ ε * s ^ 2 at he
    rw [integral_map (hZ 1).measurable.aemeasurable hF.aestronglyMeasurable] at he
    have herr : (∫ a, F (Z 1 a) ∂μ) =
        (∫ a, g (z + s • Z 1 a) ∂μ) - g z - t * A z := by
      have h := (affine_brownian_polynomial_integral n W hW g hg hfc.mul_left z s).2.2
      change (∫ a, F (Z 1 a) ∂μ) = _ at h
      rw [h]
      dsimp only [A]
      simp_rw [hdir]
      rw [hs]
      simp only [X, Y, Prod.mk_add_mk, add_zero, zero_add]
      ring
    rw [herr, hs, ← hscale] at he
    have hp := (hψ z.2).2.1
    have hrewrite : (((∫ a, g (z + Z t.toNNReal a) ∂μ) - g z) / t - A z) / ψ z.2 =
        (((∫ a, g (z + Z t.toNNReal a) ∂μ) - g z - t * A z) / ψ z.2) / t := by
      field_simp [ht.ne', hp.ne']
    rw [hrewrite, abs_div, abs_of_pos ht]
    exact (div_le_iff₀ ht).2 he

/-- The actual normalized affine diffusion generator converges uniformly on
each compact set of starts. This is step 1 of
`runs/KM-TODA-SEMIGROUP-435/plan.md`, upgrading
`toda_row_lift_diffusion_generator` using the accepted compact Taylor,
Brownian covariance, killing, and ground-state conjugation interfaces. The
single time radius is independent of the start, including for empty compact
sets and rank zero. -/
theorem toda_row_lift_compact_affine_diffusion_generator (n : ℕ)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let E := U × V
    let R := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)))) *
        ψ (fun i => y i + v i t) / ψ y
    let Q := fun t y => (brownianInputLaw n W).withDensity
      (fun v => ENNReal.ofReal (R t y v))
    let M := fun (t : ℝ≥0) (z : E) => (Q t z.2).prod W.toMeasure
    let H := fun (t : ℝ≥0) (z : E) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      (z.1 + (Fin.snoc (fun i => a.1 i t) (a.2 t) : U),
        ((fun i => z.2 i + a.1 i t) : V))
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    ∀ (f : E → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ (S : Set E), IsCompact S →
      (∀ z ∈ S, ∀ t : ℝ≥0, Integrable (fun a => f (H t z a)) (M t z)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ t : ℝ, 0 < t → t < η →
        ∀ z ∈ S, |((∫ a, f (H t.toNNReal z a) ∂M t.toNNReal z) - f z) / t -
          ((1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
            fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
            ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
            (∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
            ∑ i : Fin (n + 1), γ z.2 i *
              (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc)))| ≤ ε := by
  intro U V E R Q M H X Y γ f hf hfc S hS
  let μ := (brownianInputLaw n W).prod W.toMeasure
  let g := fun p : E => ψ p.2 * f p
  let V₀ := fun y : V => ∑ i : Fin n, Real.exp (y i.succ - y i.castSucc)
  let k := fun (t : ℝ≥0) (z : E) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
    Real.exp (-(∫ r : ℝ in 0..(t : ℝ), V₀ (fun i => z.2 i + a.1 i r.toNNReal)))
  let A := fun z : E => (1 / 2 : ℝ) *
    ((∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ g p (X i.castSucc + Y i)) z
      (X i.castSucc + Y i)) +
      fderiv ℝ (fun p => fderiv ℝ g p (X (Fin.last (n + 1)))) z (X (Fin.last (n + 1))))
  constructor
  · -- Probability normalization gives integrability at every elapsed time.
    exact toda_row_lift_compact_affine_integrable n ψ hψ W hW f hf hfc S hS
  · intro ε hε
    -- Choose both error tolerances and both time radii before the start.
    obtain ⟨_, hfreeall⟩ := toda_row_lift_compact_affine_free_expansion n ψ hψ W hW f hf hfc S hS
    obtain ⟨η₁, hη₁, hfree⟩ := hfreeall (ε / 2) (half_pos hε)
    obtain ⟨_, hkilling⟩ := toda_row_lift_compact_affine_normalized_killing
      n ψ hψ W hW f hf hfc S hS
    obtain ⟨η₂, hη₂, hkill⟩ := hkilling (ε / 2) (half_pos hε)
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, ?_⟩
    intro t ht htη z hz
    have h₁ := hfree t ht (htη.trans_le (min_le_left _ _)) z hz
    have h₂ := hkill t ht (htη.trans_le (min_le_right _ _)) z hz
    have hendpoint (a : InputPaths n × C(ℝ≥0, ℝ)) :
        z + ((Fin.snoc (fun i => a.1 i t.toNNReal) (a.2 t.toNNReal) : U),
          (fun i => a.1 i t.toNNReal : V)) = H t.toNNReal z a := rfl
    simp only [hendpoint] at h₁
    change |(((∫ a, g (H t.toNNReal z a) ∂μ) - g z) / t - A z) / ψ z.2| ≤ ε / 2 at h₁
    change |((∫ a, (k t.toNNReal z a - 1) * g (H t.toNNReal z a) ∂μ) / t) /
      ψ z.2 - (-V₀ z.2 * f z)| ≤ ε / 2 at h₂
    -- Transport the literal normalized measure and cancel the ground-state potential.
    have hd := (toda_row_lift_affine_density_transport n ψ hψ W f hf hfc t.toNNReal z).2.2.2
    change (∫ a, f (H t.toNNReal z a) ∂M t.toNNReal z) =
      ((∫ a, g (H t.toNNReal z a) ∂μ) +
        ∫ a, (k t.toNNReal z a - 1) * g (H t.toNNReal z a) ∂μ) / ψ z.2 at hd
    have hc := toda_row_lift_affine_ground_state_conjugation n ψ hψ f hf z
    change (A z - V₀ z.2 * g z) / ψ z.2 = _ at hc
    rw [← hc, hd]
    have he :
        (((∫ a, g (H t.toNNReal z a) ∂μ) +
          ∫ a, (k t.toNNReal z a - 1) * g (H t.toNNReal z a) ∂μ) / ψ z.2 - f z) / t -
          (A z - V₀ z.2 * g z) / ψ z.2 =
        (((∫ a, g (H t.toNNReal z a) ∂μ) - g z) / t - A z) / ψ z.2 +
        ((∫ a, (k t.toNNReal z a - 1) * g (H t.toNNReal z a) ∂μ) / t) / ψ z.2 -
          (-V₀ z.2 * f z) := by
      have hp : ψ z.2 ≠ 0 := (hψ z.2).2.1.ne'
      dsimp only [g]
      field_simp [ht.ne', hp]
      ring
    rw [he, add_sub_assoc]
    exact (abs_add_le _ _).trans (by linarith only [h₁, h₂])

end PathLaws.Polymer.OCY
