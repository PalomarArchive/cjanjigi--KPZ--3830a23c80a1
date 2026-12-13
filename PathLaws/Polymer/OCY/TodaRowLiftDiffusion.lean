module

public import PathLaws.Polymer.OCY.TodaRowLiftScalarDiffusion

@[expose] public section

/-! # The diffusion part of the joint Toda row generator

O'Connell, Section 8: the common lower increments and the independent final
scalar give the joint diffusion and the two lower Whittaker drift terms.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology NNReal ENNReal

namespace PathLaws.Polymer.OCY

/-- O'Connell, Section 8: under the literal lower Doob density and the
independent scalar Brownian law, the affine joint endpoint has the diffusion
and Whittaker drift terms of the joint row generator. -/
theorem toda_row_lift_diffusion_generator (n : ℕ) (ψ : TodaState n → ℝ)
    (hψ : ∀ y, whittaker_value n y (ψ y))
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
    let γ := fun (y : V) (i : Fin (n + 1)) =>
      fderiv ℝ ψ y (Pi.single i 1) / ψ y
    ∀ (z : E) (f : E → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
      (∀ t, Integrable (fun a => f (H t z a)) (M t z)) ∧
      Tendsto (fun t : ℝ =>
        ((∫ a, f (H t.toNNReal z a) ∂M t.toNNReal z) - f z) / t)
        (𝓝[>] (0 : ℝ))
        (𝓝 ((1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
          fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
          ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
          (∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
          ∑ i : Fin (n + 1), γ z.2 i *
            (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc)))) := by
  classical
  intro U V E R Q M H X Y γ z f hf hfc
  obtain ⟨hprob, hshared⟩ := toda_row_lift_shared_noise_generator n ψ hψ W hW
  let P := brownianInputLaw n W
  let b := fun (t : ℝ≥0) (v : InputPaths n) =>
    (z.1 + (Fin.snoc (fun i => v i t) 0 : U), ((fun i => z.2 i + v i t) : V))
  let e : E := X (Fin.last (n + 1))
  let V₀ := fun y : V => ∑ i : Fin n, Real.exp (y i.succ - y i.castSucc)
  let J := fun (t : ℝ≥0) (v : InputPaths n) =>
    ∫ r : ℝ in 0..(t : ℝ), V₀ (fun i => z.2 i + v i r.toNNReal)
  let k := fun (t : ℝ≥0) (v : InputPaths n) => Real.exp (-J t v)
  let g := fun p : E => ψ p.2 * f p
  have hs := (whittaker_values_ground_state n ψ hψ).1
  have hp (y : V) : 0 < ψ y := (hψ y).2.1
  have hb : Continuous (Function.uncurry b) := by
    have heval : Continuous (fun q : ℝ≥0 × InputPaths n => fun i => q.2 i q.1) := by
      apply continuous_pi
      intro i
      exact continuous_eval.comp
        (((continuous_apply i).comp continuous_snd).prodMk continuous_fst)
    have he (t : ℝ≥0) (v : InputPaths n) :
        b t v = z + rowSharedLinear n (fun i => v i t) := by
      rw [rowSharedLinear_apply]
      rfl
    simpa only [Function.uncurry_def, he, Pi.add_def, Function.comp_def] using
      continuous_const.add ((rowSharedLinear n).continuous.comp heval)
  have hV₀ : Continuous V₀ := by dsimp only [V₀]; fun_prop
  have hJ : Continuous (Function.uncurry J) := by
    have hc : Continuous (fun p : (ℝ≥0 × InputPaths n) × ℝ =>
        V₀ (fun i => z.2 i + p.1.2 i p.2.toNNReal)) := by
      have heval : Continuous (fun p : (ℝ≥0 × InputPaths n) × ℝ =>
          fun i => z.2 i + p.1.2 i p.2.toNNReal) := by
        apply continuous_pi
        intro i
        exact continuous_const.add (continuous_eval.comp
          (((continuous_apply i).comp continuous_fst.snd).prodMk
            (continuous_real_toNNReal.comp continuous_snd)))
      simpa only [Function.comp_def] using hV₀.comp heval
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := 0) hc (NNReal.continuous_coe.comp continuous_fst)
  have hk : Continuous (Function.uncurry k) := hJ.neg.rexp
  have hk01 (t v) : 0 ≤ k t v ∧ k t v ≤ 1 := by
    refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ?_)⟩
    exact intervalIntegral.integral_nonneg t.2 fun _ _ =>
      Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
  have hk0 (v : InputPaths n) : k 0 v = 1 := by
    simp only [k, J, NNReal.coe_zero, intervalIntegral.integral_same,
      neg_zero, Real.exp_zero]
  -- All common Brownian coordinates start at zero under the fixed input law.
  have hb0 : ∀ᵐ v ∂P, b 0 v = z := by
    have hz (i : Fin (n + 1)) : ∀ᵐ v ∂P, v i 0 = 0 :=
      (measurePreserving_eval (fun _ : Fin (n + 1) => W.toMeasure) i).quasiMeasurePreserving.ae
        hW.eval_zero_ae_eq_zero
    have hall : ∀ᵐ v ∂P, ∀ i : Fin (n + 1), v i 0 = 0 := ae_all_iff.mpr hz
    filter_upwards [hall] with v hv
    have heval : (fun i => v i 0) = (0 : V) := funext hv
    have he : b 0 v = z + rowSharedLinear n (fun i => v i 0) := by
      rw [rowSharedLinear_apply]
      rfl
    rw [he, heval, map_zero, add_zero]
  have hshift (t : ℝ≥0) (a : InputPaths n × C(ℝ≥0, ℝ)) :
      b t a.1 + a.2 t • e = H t z a := by
    apply Prod.ext
    · funext j
      change (z.1 j + (Fin.snoc (fun i => a.1 i t) 0 : U) j) +
        a.2 t * (Pi.single (Fin.last (n + 1)) 1 : U) j =
        z.1 j + (Fin.snoc (fun i => a.1 i t) (a.2 t) : U) j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simp only [Fin.snoc_last, Pi.single_eq_same, mul_one, add_zero]
      · simp only [Fin.snoc_castSucc,
          Pi.single_eq_of_ne (Fin.castSucc_ne_last i), mul_zero, add_zero]
    · change (fun i => z.2 i + a.1 i t) + a.2 t • (0 : V) = _
      rw [smul_zero, add_zero]
  have hshift_snd (p : E) (s : ℝ) : (p + s • e).2 = p.2 := by
    change p.2 + s • (0 : V) = p.2
    rw [smul_zero, add_zero]
  -- Multiplication by the lower factor makes a smooth compact test on the joint space.
  have hP : ContDiff ℝ ∞ (fun p : E => ψ p.2) := hs.comp contDiff_snd
  have hg : ContDiff ℝ ∞ g := hP.mul hf
  have hgc : HasCompactSupport g := hfc.mul_left
  have hPdir (p : E) : fderiv ℝ (fun q : E => ψ q.2) p e = 0 := by
    rw [show (fun q : E => ψ q.2) = ψ ∘ Prod.snd from rfl,
      fderiv_comp p (hs.differentiable (by simp) p.2) differentiableAt_snd, fderiv_snd]
    change fderiv ℝ ψ p.2 (0 : V) = 0
    exact map_zero _
  have hge (p : E) : fderiv ℝ g p e = ψ p.2 * fderiv ℝ f p e := by
    rw [fderiv_fun_mul (hP.differentiable (by simp) p) (hf.differentiable (by simp) p)]
    simp only [add_apply, smul_apply, smul_eq_mul, hPdir, mul_zero, add_zero]
  have hsecond : fderiv ℝ (fun p => fderiv ℝ g p e) z e =
      ψ z.2 * fderiv ℝ (fun p => fderiv ℝ f p e) z e := by
    simp_rw [hge]
    rw [fderiv_fun_mul (hP.differentiable (by simp) z)
      (((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).differentiable (by simp) z)]
    simp only [add_apply, smul_apply, smul_eq_mul, hPdir, mul_zero, add_zero]
  obtain ⟨_, hscalar⟩ := row_scalar_brownian_difference_limit
    P g hg hgc e z b k hb hk hk01 hk0 hb0 W hW
  obtain ⟨hbaseI, hbase⟩ := hshared z f hf hfc
  have hRm (t : ℝ≥0) : Measurable (R t z.2) := by
    change Measurable (fun v => k t v * ψ (b t v).2 / ψ z.2)
    exact (((hk.comp (continuous_const.prodMk continuous_id)).mul
      (hs.continuous.comp ((hb.comp (continuous_const.prodMk continuous_id)).snd))).div_const _).measurable
  have hRpos (t : ℝ≥0) (v : InputPaths n) : 0 ≤ R t z.2 v :=
    (div_pos (mul_pos (Real.exp_pos _) (hp _)) (hp _)).le
  have hM (t : ℝ≥0) : M t z = (P.prod W.toMeasure).withDensity
      (fun a => ENNReal.ofReal (R t z.2 a.1)) :=
    prod_withDensity_left (hRm t).ennreal_ofReal
  have hcontH (t : ℝ≥0) : Continuous (H t z) := by
    have he : H t z = fun a => b t a.1 + a.2 t • e := funext fun a => (hshift t a).symm
    rw [he]
    have hb' : Continuous (fun a : InputPaths n × C(ℝ≥0, ℝ) => b t a.1) := by
      simpa only [Function.comp_def, Function.uncurry_def] using
        hb.comp (show Continuous (fun a : InputPaths n × C(ℝ≥0, ℝ) => (t, a.1)) from
          continuous_const.prodMk continuous_fst)
    have hs' : Continuous (fun a : InputPaths n × C(ℝ≥0, ℝ) => a.2 t • e) := by fun_prop
    simpa only [Pi.add_def] using hb'.add hs'
  -- Probability mass from the density certificates supplies test integrability.
  have hfullI (t : ℝ≥0) : Integrable (fun a => f (H t z a)) (M t z) := by
    let := hprob t z.2
    obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf.continuous
    exact (integrable_const C).mono' (hf.continuous.comp (hcontH t)).aestronglyMeasurable
      (ae_of_all _ fun a => hC _)
  have hbaseMI (t : ℝ≥0) : Integrable (fun a : InputPaths n × C(ℝ≥0, ℝ) =>
      f (b t a.1)) (M t z) := (hbaseI t).comp_fst W.toMeasure
  have hbaseM (t : ℝ≥0) : (∫ a, f (b t a.1) ∂M t z) = ∫ v, f (b t v) ∂Q t z.2 := by
    let := hprob t z.2
    rw [integral_prod _ (hbaseMI t)]
    simp only [integral_const, probReal_univ, one_smul]
  -- Change the product density only after absorbing its numerator into g.
  have hdelta (t : ℝ≥0) :
      (∫ a, f (H t z a) ∂M t z) - (∫ v, f (b t v) ∂Q t z.2) =
      (∫ a : InputPaths n × C(ℝ≥0, ℝ),
        k t a.1 * (g (b t a.1 + a.2 t • e) - g (b t a.1)) ∂P.prod W.toMeasure) / ψ z.2 := by
    rw [← hbaseM, ← integral_sub (hfullI t) (hbaseMI t), hM]
    have hm : Measurable (fun a : InputPaths n × C(ℝ≥0, ℝ) =>
        ENNReal.ofReal (R t z.2 a.1)) := by
      simpa only [Function.comp_def] using ((hRm t).comp measurable_fst).ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hm
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
    apply integral_congr_ae
    apply ae_of_all
    intro a
    dsimp only
    rw [ENNReal.toReal_ofReal (hRpos t a.1), smul_eq_mul]
    change (k t a.1 * ψ (b t a.1).2 / ψ z.2) *
      (f (H t z a) - f (b t a.1)) = _
    dsimp only [g]
    rw [hshift_snd, hshift]
    ring
  have hscalar' := hscalar.div_const (ψ z.2)
  have hv : ((1 / 2 : ℝ) * fderiv ℝ (fun p => fderiv ℝ g p e) z e) / ψ z.2 =
      (1 / 2 : ℝ) * fderiv ℝ (fun p => fderiv ℝ f p e) z e := by
    rw [hsecond]
    field_simp [ne_of_gt (hp z.2)]
  rw [hv] at hscalar'
  have htotal := hbase.add hscalar'
  refine ⟨hfullI, ?_⟩
  have hvalue : (1 / 2 : ℝ) * ((∑ i : Fin (n + 1),
      fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (X i.castSucc)) +
      ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
      (∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
      (∑ i : Fin (n + 1), γ z.2 i *
        (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc))) +
      (1 / 2 : ℝ) * fderiv ℝ (fun p => fderiv ℝ f p e) z e =
      (1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
        fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
        ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
      (∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
      ∑ i : Fin (n + 1), γ z.2 i *
        (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc)) := by
    rw [Fin.sum_univ_castSucc (f := fun j : Fin (n + 2) =>
      fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j))]
    dsimp only [e]
    ring
  rw [hvalue] at htotal
  apply htotal.congr'
  apply Eventually.of_forall
  intro t
  have hd := hdelta t.toNNReal
  change ((∫ v, f (b t.toNNReal v) ∂Q t.toNNReal z.2) - f z) / t +
    ((∫ a, k t.toNNReal a.1 *
      (g (b t.toNNReal a.1 + a.2 t.toNNReal • e) - g (b t.toNNReal a.1))
      ∂P.prod W.toMeasure) / t) / ψ z.2 = _
  rw [div_right_comm, ← hd]
  ring

end PathLaws.Polymer.OCY
