module

public import GreensCDRP.Frozen.Polymer.IsP2PPolymer
import GreensCDRP.Convergence.PartitionKernel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! Coordinate tests for the expectation formula in `thm:polyreg(iii–iv)`. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set

/-- A bounded Borel test at a fixed time is integrable under a path probability,
as used in `thm:polyreg(iii–iv)`. -/
theorem integrable_bounded_eval {s t : ℝ} (Q : PathLaw s t)
    (r : ↥(Icc s t)) (f : ℝ → ℝ)
    (hf : Measurable f ∧ ∃ C : ℝ, ∀ a, |f a| ≤ C) :
    Integrable (fun X => f (X r)) Q.toMeasure := by
  obtain ⟨C, hC⟩ := hf.2
  -- Evaluation is measurable and the test has a constant integrable bound.
  exact (integrable_const C).mono'
    (hf.1.comp (continuous_eval_const r).measurable).aestronglyMeasurable
    (Filter.Eventually.of_forall fun X => by simpa only [Real.norm_eq_abs] using hC (X r))

/-- The three-time grid gives the single interior marginal in `eq:p2pdef`,
used in the proof of `thm:polyreg(iii–iv)`. -/
theorem p2p_single_interior_marginal (z : NormalizedGreenFunction)
    (β s y r t x : ℝ) (hsr : s < r) (hrt : r < t) (Q : PathLaw s t)
    (hQ : IsP2PPolymer z β s y t x (hsr.trans hrt) Q) :
    let τ : Fin 3 → ↥(Icc s t) :=
      ![⟨s, le_rfl, (hsr.trans hrt).le⟩,
        ⟨r, hsr.le, hrt.le⟩, ⟨t, (hsr.trans hrt).le, le_rfl⟩]
    ∃ (hτ : StrictMono τ), ∃ hden hstep,
      Q.toMeasure.map (fun X => fun _ : Fin 1 => X ⟨r, hsr.le, hrt.le⟩) =
        p2pFiniteDimLaw z β y x (fun i => (τ i).1)
          ((Subtype.strictMono_coe _).comp hτ) hden hstep := by
  dsimp only
  -- Use the defining marginal characterization with exactly one interior time.
  let τ : Fin 3 → ↥(Icc s t) :=
    ![⟨s, le_rfl, (hsr.trans hrt).le⟩,
      ⟨r, hsr.le, hrt.le⟩, ⟨t, (hsr.trans hrt).le, le_rfl⟩]
  have hτ : StrictMono τ := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · change s < r
      exact hsr
    · change r < t
      exact hrt
  obtain ⟨hden, hstep, hm⟩ := hQ 1 τ hτ rfl rfl
  refine ⟨hτ, hden, hstep, ?_⟩
  convert hm using 1
  congr 1
  funext X i
  fin_cases i
  rfl

private theorem green_pos (z : NormalizedGreenFunction) (β s y t x : ℝ) (h : s < t)
    (hp : 0 < normalizedGreen z β s y t x h.le) :
    0 < greenFunction z β s y t x h := by
  -- Both factors of a positive-duration Green function are positive.
  unfold greenFunction heat
  rw [indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr h)), mul_one]
  exact mul_pos (mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr h))))
    (Real.exp_pos _)) hp

private theorem continuous_green_left (z : NormalizedGreenFunction)
    (β s y t : ℝ) (h : s < t) :
    Continuous (fun a : ℝ => greenFunction z β s y t a h) := by
  -- Fix the initial coordinate in the continuous spatial Green kernel.
  exact (continuous_heat_mul_rnField_space z s t β h).comp
    (show Continuous (fun a : ℝ => (a, y)) from continuous_id.prodMk continuous_const)

private theorem continuous_green_right (z : NormalizedGreenFunction)
    (β s t x : ℝ) (h : s < t) :
    Continuous (fun a : ℝ => greenFunction z β s a t x h) := by
  -- Fix the terminal coordinate in the continuous spatial Green kernel.
  exact (continuous_heat_mul_rnField_space z s t β h).comp
    (show Continuous (fun a : ℝ => (x, a)) from continuous_const.prodMk continuous_id)

private theorem integral_eval_at_times (z : NormalizedGreenFunction)
    (β s y r t x : ℝ) (hsr : s < r) (hrt : r < t)
    (f : ℝ → ℝ) (hf : Measurable f ∧ ∃ C : ℝ, ∀ a, |f a| ≤ C)
    (hp : ∀ (s y t x : ℝ) (h : s < t), 0 < normalizedGreen z β s y t x h.le)
    (Q : PathLaw s t) (hQ : IsP2PPolymer z β s y t x (hsr.trans hrt) Q) :
    Integrable (fun X => f (X ⟨r, hsr.le, hrt.le⟩)) Q.toMeasure ∧
    Integrable (fun a => f a * greenFunction z β s y r a hsr *
      greenFunction z β r a t x hrt) volume ∧
    (∫ X, f (X ⟨r, hsr.le, hrt.le⟩) ∂Q.toMeasure) =
      (∫ a, f a * greenFunction z β s y r a hsr *
        greenFunction z β r a t x hrt) / greenFunction z β s y t x (hsr.trans hrt) := by
  classical
  let A := fun a => greenFunction z β s y r a hsr
  let B := fun a => greenFunction z β r a t x hrt
  let c := greenFunction z β s y t x (hsr.trans hrt)
  let d := fun a => A a * B a / c
  let F := fun X : Path s t => fun _ : Fin 1 => X ⟨r, hsr.le, hrt.le⟩
  have hc : 0 < c := green_pos z β s y t x (hsr.trans hrt) (hp s y t x (hsr.trans hrt))
  have hdpos (a : ℝ) : 0 ≤ d a :=
    (div_pos (mul_pos (green_pos z β s y r a hsr (hp s y r a hsr))
      (green_pos z β r a t x hrt (hp r a t x hrt))) hc).le
  have hdreal (a : ℝ) : (ENNReal.ofReal (d a)).toReal = d a :=
    ENNReal.toReal_ofReal (hdpos a)
  have hA : Continuous A := continuous_green_left z β s y r hsr
  have hB : Continuous B := continuous_green_right z β r t x hrt
  have hd : Measurable d := ((hA.mul hB).div_const c).measurable
  have heval : Continuous (fun X : Path s t => X ⟨r, hsr.le, hrt.le⟩) :=
    continuous_eval_const (⟨r, hsr.le, hrt.le⟩ : ↥(Icc s t))
  have hF : Measurable F := measurable_pi_iff.mpr fun _ => heval.measurable
  -- The defining three-time marginal is the positive Green density.
  obtain ⟨hτ, hden, hstep, hm⟩ :=
    p2p_single_interior_marginal z β s y r t x hsr hrt Q hQ
  have hlast (w : Fin 1 → ℝ) :
      Fin.snoc (α := fun _ : Fin 2 => ℝ) w x (1 : Fin 2) = x :=
    Fin.snoc_last (α := fun _ : Fin 2 => ℝ) (n := 1) x w
  have hm' : Q.toMeasure.map F =
      (volume : Measure (Fin 1 → ℝ)).withDensity (fun w => ENNReal.ofReal (d (w 0))) := by
    simpa [F, p2pFiniteDimLaw, Fin.prod_univ_two, hlast, d, A, B, c,
      greenFunction, normalizedGreen] using hm
  have htest := integrable_bounded_eval Q ⟨r, hsr.le, hrt.le⟩ f hf
  have hfm : Measurable (fun w : Fin 1 → ℝ => f (w 0)) :=
    hf.1.comp (measurable_pi_apply 0)
  have hdm : Measurable (fun w : Fin 1 → ℝ => ENNReal.ofReal (d (w 0))) :=
    (hd.comp (measurable_pi_apply 0)).ennreal_ofReal
  have hfinite : ∀ᵐ w : Fin 1 → ℝ ∂volume, ENNReal.ofReal (d (w 0)) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hi : Integrable (fun w : Fin 1 → ℝ => f (w 0))
      ((volume : Measure (Fin 1 → ℝ)).withDensity (fun w => ENNReal.ofReal (d (w 0)))) := by
    rw [← hm']
    exact (integrable_map_measure hfm.aestronglyMeasurable hF.aemeasurable).mpr htest
  -- Remove ofReal using positivity; boundedness transfers integrability through the density.
  have hiw : Integrable (fun w : Fin 1 → ℝ => d (w 0) * f (w 0)) volume := by
    simpa only [hdreal, smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' hdm hfinite).mp hi
  have hnum (a : ℝ) : f a * A a * B a = c * (d a * f a) := by
    dsimp only [d]
    field_simp [hc.ne']
  have hniw : Integrable (fun w : Fin 1 → ℝ => f (w 0) * A (w 0) * B (w 0)) volume := by
    simp_rw [hnum]
    exact hiw.const_mul c
  -- Evaluation on the unique coordinate preserves Lebesgue measure.
  have hv := volume_preserving_funUnique (Fin 1) ℝ
  have hnmeas : Measurable (fun a => f a * A a * B a) :=
    (hf.1.mul hA.measurable).mul hB.measurable
  have hni : Integrable (fun a => f a * A a * B a) volume :=
    (hv.integrable_comp hnmeas.aestronglyMeasurable).mp hniw
  refine ⟨htest, hni, ?_⟩
  have hei : (∫ X, f (X ⟨r, hsr.le, hrt.le⟩) ∂Q.toMeasure) =
      ∫ w : Fin 1 → ℝ, d (w 0) * f (w 0) := by
    rw [← integral_map hF.aemeasurable hfm.aestronglyMeasurable, hm',
      integral_withDensity_eq_integral_toReal_smul hdm hfinite]
    simp only [hdreal, smul_eq_mul]
  have hscale : (∫ a, f a * A a * B a) =
      c * ∫ w : Fin 1 → ℝ, d (w 0) * f (w 0) := by
    rw [← hv.integral_comp' (fun a => f a * A a * B a)]
    change (∫ w : Fin 1 → ℝ, f (w 0) * A (w 0) * B (w 0)) = _
    simp_rw [hnum]
    exact integral_const_mul c _
  change _ = (∫ a, f a * A a * B a) / c
  rw [hei, hscale, mul_div_cancel_left₀ _ hc.ne']

/-- The one-coordinate expectation equals its Green numerator divided by the
positive full-gap Green function (`thm:polyreg(iii–iv)`). -/
theorem integral_eval_eq_div_green_provider
    (z : NormalizedGreenFunction) (r : ℝ) (f : ℝ → ℝ)
    (hf : Measurable f ∧ ∃ C : ℝ, ∀ a, |f a| ≤ C)
    (hp : ∀ (β s y t x : ℝ) (h : s < t),
      0 < normalizedGreen z β s y t x h.le)
    (p : {p : ℝ × ℝ × ℝ × ℝ × ℝ // p.2.1 < r ∧ r < p.2.2.2.1})
    (Q : PathLaw p.1.2.1 p.1.2.2.2.1)
    (hQ : IsP2PPolymer z p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2
      (p.2.1.trans p.2.2) Q) :
    Integrable (fun X => f (X ⟨r, p.2.1.le, p.2.2.le⟩)) Q.toMeasure ∧
    Integrable (fun a => f a * greenFunction z p.1.1 p.1.2.1 p.1.2.2.1 r a p.2.1 *
      greenFunction z p.1.1 r a p.1.2.2.2.1 p.1.2.2.2.2 p.2.2) volume ∧
    (∫ X, f (X ⟨r, p.2.1.le, p.2.2.le⟩) ∂Q.toMeasure) =
      (∫ a, f a * greenFunction z p.1.1 p.1.2.1 p.1.2.2.1 r a p.2.1 *
        greenFunction z p.1.1 r a p.1.2.2.2.1 p.1.2.2.2.2 p.2.2) /
        greenFunction z p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2
          (p.2.1.trans p.2.2) := by
  exact integral_eval_at_times z p.1.1 p.1.2.1 p.1.2.2.1 r p.1.2.2.2.1 p.1.2.2.2.2
    p.2.1 p.2.2 f hf (hp p.1.1) Q hQ

end GreensCDRP
