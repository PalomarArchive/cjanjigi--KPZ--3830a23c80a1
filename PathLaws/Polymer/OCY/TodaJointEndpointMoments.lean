module

public import PathLaws.Polymer.OCY.TodaRowLiftPathGrowth
public import PathLaws.Polymer.OCY.TodaRowLiftJointDynkin
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.Polymer.OCY

/-- The independent driver maximum envelope has a finite exponential moment,
by `brownian_exp_abs_max_moment_provider` and finite product integration. -/
theorem toda_driver_max_exp_integrable (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (T : ℝ≥0) (c : ℝ) :
    Integrable (fun p : InputPaths n × C(ℝ≥0, ℝ) =>
      (∏ i, Real.exp (c * pathAbsMax T (p.1 i))) *
        Real.exp (c * pathAbsMax T p.2))
      ((brownianInputLaw n W).prod W.toMeasure) := by
  -- Each coordinate has the Brownian maximal exponential moment.
  have hi : Integrable (fun w : C(ℝ≥0, ℝ) => Real.exp (c * pathAbsMax T w)) W.toMeasure :=
    (brownian_exp_abs_max_moment_provider W.toMeasure id hW T c).1
  -- Independence turns the coordinate product into an integrable envelope.
  have hp : Integrable (fun v : InputPaths n =>
      ∏ i, Real.exp (c * pathAbsMax T (v i))) (brownianInputLaw n W) := by
    exact Integrable.fintype_prod (fun _ => hi)
  exact hp.mul_prod hi


/-- The translated endpoint pair is bounded by its initial rows and driver
maxima, by `chosen_toda_row_lift_translated_growth`. -/
theorem toda_joint_endpoint_growth (n : ℕ) (T t : ℝ≥0) (ht : t ≤ T)
    (x : TodaState (n + 1)) (y : TodaState n)
    (v : InputPaths n) (w : C(ℝ≥0, ℝ)) :
    let p : C(Set.Iic t, EuclideanSpace ℝ (Fin (n + 1))) :=
      ⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩
    ‖Classical.choose (exists_toda_row_lift_path n) t x p
        (RowLiftAux.scalarArc 0 t w) ⟨t, le_rfl⟩‖ +
      ‖(fun i => p ⟨t, le_rfl⟩ i : TodaState n)‖ ≤
      (6 * (n + 1) + 4 : ℝ) *
        (‖x‖ + ‖y‖ + ((∑ i, pathAbsMax T (v i)) + pathAbsMax T w) +
          Real.log (1 + (T : ℝ))) := by
  intro p
  -- Full-horizon maxima dominate their prefix counterparts.
  have hm (z : C(ℝ≥0, ℝ)) : pathAbsMax t z ≤ pathAbsMax T z := by
    apply (pathAbsMax_le_iff_provider t z _).2
    intro s hs
    exact (pathAbsMax_le_iff_provider T z _).1 le_rfl s (hs.trans ht)
  have hv0 (i : Fin (n + 1)) : 0 ≤ pathAbsMax T (v i) := norm_nonneg _
  have hw0 : 0 ≤ pathAbsMax T w := norm_nonneg _
  have hs0 : 0 ≤ ∑ i, pathAbsMax T (v i) := Finset.sum_nonneg fun i _ => hv0 i
  have hsum : (∑ i, pathAbsMax t (v i)) ≤ ∑ i, pathAbsMax T (v i) :=
    Finset.sum_le_sum fun i _ => hm (v i)
  have hlog : Real.log (1 + (t : ℝ)) ≤ Real.log (1 + (T : ℝ)) :=
    Real.log_le_log (by positivity) (add_le_add_right (NNReal.coe_le_coe.mpr ht) 1)
  have hlog0 : 0 ≤ Real.log (1 + (T : ℝ)) := Real.log_nonneg (by linarith [T.2])
  let R : ℝ := ‖x‖ + ‖y‖ + ((∑ i, pathAbsMax T (v i)) + pathAbsMax T w) +
    Real.log (1 + (T : ℝ))
  have hR : 0 ≤ R := by
    dsimp only [R]
    exact add_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (add_nonneg hs0 hw0)) hlog0
  -- Apply the coordinate growth estimate and the supremum norm bound.
  have hu : ‖Classical.choose (exists_toda_row_lift_path n) t x p
      (RowLiftAux.scalarArc 0 t w) ⟨t, le_rfl⟩‖ ≤ (6 * (n + 1) + 3 : ℝ) * R := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * (n + 1) + 3) hR)).2
    intro j
    rw [Real.norm_eq_abs]
    have h := chosen_toda_row_lift_translated_growth n t x y v w ⟨t, le_rfl⟩ j
    dsimp only at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity : (0 : ℝ) ≤ 6 * (n + 1) + 3)
    dsimp only [R]
    linarith [hm w]
  -- The lower endpoint is the literal translated driver evaluation.
  have hl : ‖(fun i => p ⟨t, le_rfl⟩ i : TodaState n)‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg hR).2
    intro i
    rw [Real.norm_eq_abs]
    have hy : |y i| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i
    have hv : |v i t| ≤ pathAbsMax T (v i) :=
      (pathAbsMax_le_iff_provider T (v i) _).1 le_rfl t ht
    have hi : pathAbsMax T (v i) ≤ ∑ j, pathAbsMax T (v j) :=
      Finset.single_le_sum (fun j _ => hv0 j) (Finset.mem_univ i)
    change |y i + v i (0 + t)| ≤ R
    simp only [zero_add]
    have h := abs_add_le (y i) (v i t)
    dsimp only [R]
    linarith [norm_nonneg x]
  nlinarith


/-- O'Connell, Proposition 8.1, and `toda_joint_endpoint_growth`: the actual
translated joint endpoints have uniform exponential moments under the free drivers. -/
theorem toda_joint_endpoint_exp_moment (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (T : ℝ≥0) (a : ℝ) (ha : 0 ≤ a) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (x : TodaState (n + 1)) (y : TodaState n) (t : ℝ≥0), t ≤ T →
        let S := fun (v : InputPaths n) =>
          (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
            (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
              (continuous_pi fun i => continuous_const.add
                ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
            C(Set.Iic t, EuclideanSpace ℝ (Fin (n + 1))))
        let f := fun p : InputPaths n × C(ℝ≥0, ℝ) =>
          Real.exp (a * (‖Classical.choose (exists_toda_row_lift_path n) t x (S p.1)
            (RowLiftAux.scalarArc 0 t p.2) ⟨t, le_rfl⟩‖ +
              ‖(fun i => S p.1 ⟨t, le_rfl⟩ i : TodaState n)‖))
        Integrable f ((brownianInputLaw n W).prod W.toMeasure) ∧
          (∫ p, f p ∂((brownianInputLaw n W).prod W.toMeasure)) ≤
            A * Real.exp (B * (‖x‖ + ‖y‖)) := by
  let c : ℝ := a * (6 * (n + 1) + 4)
  let μ := (brownianInputLaw n W).prod W.toMeasure
  let g := fun p : InputPaths n × C(ℝ≥0, ℝ) =>
    (∏ i, Real.exp (c * pathAbsMax T (p.1 i))) * Real.exp (c * pathAbsMax T p.2)
  have hc : 0 ≤ c := mul_nonneg ha (by positivity)
  have hg : Integrable g μ := toda_driver_max_exp_integrable n W hW T c
  have hg0 : 0 ≤ ∫ p, g p ∂μ := integral_nonneg (fun p => by
    dsimp only [g]; positivity)
  refine ⟨Real.exp (c * Real.log (1 + (T : ℝ))) * ∫ p, g p ∂μ, c,
    mul_nonneg (Real.exp_nonneg _) hg0, hc, ?_⟩
  intro x y t ht S f
  -- The accepted endpoint map supplies measurability for the exponential.
  have hm : Measurable f := by
    have h := (toda_row_lift_endpoint_joint_measurable n).comp
      (show Measurable (fun p : InputPaths n × C(ℝ≥0, ℝ) => (t, ((x, y), p))) by fun_prop)
    exact ((h.fst.norm.add h.snd.norm).const_mul a).exp
  let d : ℝ := Real.exp (c * (‖x‖ + ‖y‖ + Real.log (1 + (T : ℝ))))
  -- The endpoint growth estimate separates the initial state and the maxima.
  have hbound (p : InputPaths n × C(ℝ≥0, ℝ)) : f p ≤ d * g p := by
    have h := toda_joint_endpoint_growth n T t ht x y p.1 p.2
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h ha)
    have hid : d * g p = Real.exp (c * (‖x‖ + ‖y‖ +
        ((∑ i, pathAbsMax T (p.1 i)) + pathAbsMax T p.2) +
          Real.log (1 + (T : ℝ)))) := by
      dsimp only [d, g]
      rw [← Real.exp_sum]
      rw [← Real.exp_add (∑ i, c * pathAbsMax T (p.1 i)) (c * pathAbsMax T p.2)]
      rw [← Real.exp_add]
      congr 1
      rw [← Finset.mul_sum]
      ring
    rw [hid]
    convert he using 1; dsimp only [c]; congr 1; ring
  have hdi : Integrable (fun p => d * g p) μ := hg.const_mul d
  have hf : Integrable f μ := hdi.mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hbound p)
  refine ⟨hf, ?_⟩
  calc
    (∫ p, f p ∂μ) ≤ ∫ p, d * g p ∂μ :=
      integral_mono_ae hf hdi (Filter.Eventually.of_forall hbound)
    _ = d * ∫ p, g p ∂μ := integral_const_mul _ _
    _ = (Real.exp (c * Real.log (1 + (T : ℝ))) * ∫ p, g p ∂μ) *
        Real.exp (c * (‖x‖ + ‖y‖)) := by
      dsimp only [d]
      rw [show c * (‖x‖ + ‖y‖ + Real.log (1 + (T : ℝ))) =
        c * (‖x‖ + ‖y‖) + c * Real.log (1 + (T : ℝ)) by ring, Real.exp_add]
      ring

end PathLaws.Polymer.OCY
