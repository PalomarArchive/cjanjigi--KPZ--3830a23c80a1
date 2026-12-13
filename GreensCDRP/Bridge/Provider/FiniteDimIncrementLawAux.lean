module

public import GreensCDRP.Frozen.Polymer.P2PFiniteDimLaw
public import GreensCDRP.Polymer.HeatGridConvolution
public import GaussianAnalysis.Probability.BridgeDensity
public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Group.LIntegral

/-! Small-grid density calculations for the CDRP bridge in `lem:BBest`, including L18. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

private theorem bb_heat_pos {d : ℝ} (hd : 0 < d) (r : ℝ) : 0 < heat d r := by
  rw [heat_eq_centered_gaussianPDFReal hd]
  exact gaussianPDFReal_pos _ _ _ (by exact ne_of_gt (show 0 < (⟨d, hd.le⟩ : ℝ≥0) from hd))

private theorem bb_heat_continuous {d : ℝ} (hd : 0 < d) : Continuous (heat d) := by
  have heq : heat d = gaussianPDFReal 0 (⟨d, hd.le⟩ : ℝ≥0) := by
    funext r
    exact heat_eq_centered_gaussianPDFReal hd r
  rw [heq]
  unfold gaussianPDFReal
  fun_prop

/-- The two heat factors in `lem:BBest` give the Gaussian increment density
after division by the endpoint heat density. -/
theorem bridge_heat_quotient (d e u r : ℝ) (hd : 0 < d) (he : 0 < e) :
    heat d r * heat e (u - r) / heat (d + e) u =
      gaussianPDFReal (d / (d + e) * u) (d * e / (d + e)).toNNReal r := by
  have hproduct := GaussianAnalysis.gaussianPDFReal_bridge_product d e u r hd he
  have heat_eq (a : ℝ) (ha : 0 < a) (v : ℝ) :
      heat a v = gaussianPDFReal 0 a.toNNReal v := by
    have hnn : (⟨a, ha.le⟩ : ℝ≥0) = a.toNNReal := by ext; simp [ha.le]
    exact (heat_eq_centered_gaussianPDFReal ha v).trans
      (congrArg (fun w : ℝ≥0 => gaussianPDFReal 0 w v) hnn)
  rw [← heat_eq d hd, ← heat_eq e he, ← heat_eq (d + e) (add_pos hd he)] at hproduct
  rw [hproduct, mul_div_cancel_left₀ _ (ne_of_gt (bb_heat_pos (add_pos hd he) u))]

/-- The normalized heat product in `lem:BBest` is the corresponding Gaussian measure. -/
theorem bridge_heat_quotient_measure (d e u : ℝ) (hd : 0 < d) (he : 0 < e) :
    (volume : Measure ℝ).withDensity
        (fun r => ENNReal.ofReal (heat d r * heat e (u - r) / heat (d + e) u)) =
      gaussianReal (d / (d + e) * u) (d * e / (d + e)).toNNReal := by
  have hv : (d * e / (d + e)).toNNReal ≠ 0 := by
    exact ne_of_gt (Real.toNNReal_pos.mpr (div_pos (mul_pos hd he) (add_pos hd he)))
  rw [gaussianReal_of_var_ne_zero _ hv]
  congr 1
  funext r
  rw [bridge_heat_quotient d e u r hd he, gaussianPDF_def]

/-- Transporting a bridge density by a measure-preserving coordinate change,
as in the level-to-increment substitution in `lem:BBest`. -/
theorem bridge_map_withDensity {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) (f : A → B) (hf : MeasurePreserving f μ ν)
    (D : A → ℝ≥0∞) (E : B → ℝ≥0∞) (hE : Measurable E)
    (hD : ∀ a, D a = E (f a)) :
    (μ.withDensity D).map f = ν.withDensity E := by
  have hDm : Measurable D := by
    have heq : D = E ∘ f := funext hD
    rw [heq]
    exact hE.comp hf.measurable
  apply Measure.ext_of_lintegral
  intro φ hφ
  rw [lintegral_map hφ hf.measurable,
    lintegral_withDensity_eq_lintegral_mul μ (g := fun a => φ (f a)) hDm
      (hφ.comp hf.measurable),
    lintegral_withDensity_eq_lintegral_mul ν hE hφ]
  simp_rw [Pi.mul_apply, hD]
  exact hf.lintegral_comp (hE.mul hφ)

private theorem bb_heat_lintegral (a c X y : ℝ) (ha : 0 < a) (hc : 0 < c) :
    (∫⁻ u : ℝ, ENNReal.ofReal (heat c (X - u) * heat a (u - y))) =
      ENNReal.ofReal (heat (c + a) (X - y)) := by
  have hconv := integral_heat_mul_heat c a hc ha X y
  rw [← hconv.2]
  exact (ofReal_integral_eq_lintegral_ofReal hconv.1
    (Filter.Eventually.of_forall fun u =>
      mul_nonneg (bb_heat_pos hc _).le (bb_heat_pos ha _).le)).symm

/-- In the two-interior-point calculation of `lem:BBest`, changing the second
level to the increment and convolving the outside heat factors gives its law. -/
theorem bridge_heat_pair_increment (a d c y x : ℝ)
    (ha : 0 < a) (hd : 0 < d) (hc : 0 < c) :
    ((volume : Measure (ℝ × ℝ)).withDensity (fun q =>
      ENNReal.ofReal (heat a (q.1 - y) * heat d (q.2 - q.1) * heat c (x - q.2) /
        heat (a + d + c) (x - y)))).map (fun q => q.2 - q.1) =
      gaussianReal (d / (a + d + c) * (x - y))
        (d * (a + c) / (a + d + c)).toNNReal := by
  have htotal : a + d + c = d + (c + a) := by ring
  have haC := bb_heat_continuous ha
  have hdC := bb_heat_continuous hd
  have hcC := bb_heat_continuous hc
  have hD : Measurable (fun q : ℝ × ℝ =>
      ENNReal.ofReal (heat a (q.1 - y) * heat d (q.2 - q.1) * heat c (x - q.2) /
        heat (a + d + c) (x - y))) := by
    exact (((haC.comp (continuous_fst.sub continuous_const)).mul
      (hdC.comp (continuous_snd.sub continuous_fst))).mul
      (hcC.comp (continuous_const.sub continuous_snd))).div_const _ |>.measurable.ennreal_ofReal
  -- Identify the normalized two-factor density after integrating the level.
  rw [show a + c = c + a by ring]
  conv_rhs => rw [htotal]
  rw [← bridge_heat_quotient_measure d (c + a) (x - y) hd (add_pos hc ha)]
  apply Measure.ext_of_lintegral
  intro φ hφ
  have hsub : Measurable (fun q : ℝ × ℝ => q.2 - q.1) := by fun_prop
  rw [lintegral_map hφ hsub,
    lintegral_withDensity_eq_lintegral_mul _ (g := fun q : ℝ × ℝ => φ (q.2 - q.1)) hD
      (hφ.comp hsub)]
  have hE : Measurable (fun r : ℝ => ENNReal.ofReal
      (heat d r * heat (c + a) (x - y - r) / heat (d + (c + a)) (x - y))) := by
    simp_rw [bridge_heat_quotient d (c + a) (x - y) _ hd (add_pos hc ha)]
    fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ hE hφ]
  -- The shear (u,r) ↦ (u,r+u) has unit determinant and preserves volume.
  have hshear := (measurePreserving_prod_add_right (volume : Measure ℝ) volume).lintegral_comp
    (f := fun q : ℝ × ℝ => ENNReal.ofReal
      (heat a (q.1 - y) * heat d (q.2 - q.1) * heat c (x - q.2) /
        heat (a + d + c) (x - y)) * φ (q.2 - q.1)) (hD.mul (hφ.comp hsub))
  change (∫⁻ q : ℝ × ℝ, ENNReal.ofReal
      (heat a (q.1 - y) * heat d (q.2 - q.1) * heat c (x - q.2) /
        heat (a + d + c) (x - y)) * φ (q.2 - q.1)) = _
  rw [Measure.volume_eq_prod, ← hshear]
  simp only [Pi.mul_apply, add_sub_cancel_right]
  rw [lintegral_prod_symm _ (by fun_prop)]
  apply lintegral_congr
  intro r
  -- The remaining integral is exactly the convolution of the outside legs.
  have hfactor (u : ℝ) :
      heat a (u - y) * heat d r * heat c (x - (r + u)) /
          heat (a + d + c) (x - y) =
        (heat d r / heat (a + d + c) (x - y)) *
          (heat c ((x - r) - u) * heat a (u - y)) := by
    rw [show x - (r + u) = (x - r) - u by ring]
    ring
  simp_rw [hfactor, ENNReal.ofReal_mul
    (div_nonneg (bb_heat_pos hd _).le (bb_heat_pos (add_pos (add_pos ha hd) hc) _).le)]
  rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
    bb_heat_lintegral a c (x - r) y ha hc]
  rw [← ENNReal.ofReal_mul
    (div_nonneg (bb_heat_pos hd _).le (bb_heat_pos (add_pos (add_pos ha hd) hc) _).le)]
  congr 2
  rw [← htotal]
  rw [show x - r - y = x - y - r by ring]
  ring

/-- With the left endpoint pinned, the one-coordinate CDRP bridge increment
has the Gaussian law in `lem:BBest` and L18. -/
theorem bridge_one_left_increment (τ : Fin 3 → ℝ) (hτ : StrictMono τ) (y x : ℝ) :
    (p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)).map
        (fun w => w 0 - y) =
      gaussianReal ((τ 1 - τ 0) / (τ 2 - τ 0) * (x - y))
        ((τ 1 - τ 0) * (τ 2 - τ 1) / (τ 2 - τ 0)).toNNReal := by
  have ha : 0 < τ 1 - τ 0 := sub_pos.mpr (hτ (by decide))
  have hb : 0 < τ 2 - τ 1 := sub_pos.mpr (hτ (by decide))
  have hab : τ 1 - τ 0 + (τ 2 - τ 1) = τ 2 - τ 0 := by ring
  have hquot := bridge_heat_quotient_measure (τ 1 - τ 0) (τ 2 - τ 1) (x - y) ha hb
  rw [hab] at hquot
  rw [← hquot]
  -- Substitute the initial pinned level and translate the Lebesgue coordinate.
  unfold p2pFiniteDimLaw
  apply bridge_map_withDensity _ _ _
    ((measurePreserving_sub_right (volume : Measure ℝ) y).comp
      (volume_preserving_funUnique (Fin 1) ℝ))
  · have hq : Measurable (fun r : ℝ => ENNReal.ofReal
        (heat (τ 1 - τ 0) r * heat (τ 2 - τ 1) (x - y - r) /
          heat (τ 2 - τ 0) (x - y))) := by
      rw [← hab]
      simp_rw [bridge_heat_quotient _ _ _ _ ha hb]
      fun_prop
    exact hq
  · intro w
    simp only [ContinuousMap.one_apply, mul_one]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.prod_univ_zero, mul_one]
    simp only [Function.comp_apply, MeasurableEquiv.funUnique_apply, Fin.default_eq_zero]
    change ENNReal.ofReal (heat (τ 1 - τ 0) (w 0 - y) *
      heat (τ 2 - τ 1) (x - w 0) / heat (τ 2 - τ 0) (x - y)) = _
    rw [show x - y - (w 0 - y) = x - w 0 by ring]

/-- With the right endpoint pinned, substitution into the one-coordinate CDRP
bridge density gives the increment law of `lem:BBest` and L18. -/
theorem bridge_one_right_increment (τ : Fin 3 → ℝ) (hτ : StrictMono τ) (y x : ℝ) :
    (p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)).map
        (fun w => x - w 0) =
      gaussianReal ((τ 2 - τ 1) / (τ 2 - τ 0) * (x - y))
        ((τ 2 - τ 1) * (τ 1 - τ 0) / (τ 2 - τ 0)).toNNReal := by
  have ha : 0 < τ 1 - τ 0 := sub_pos.mpr (hτ (by decide))
  have hb : 0 < τ 2 - τ 1 := sub_pos.mpr (hτ (by decide))
  have hab : τ 2 - τ 1 + (τ 1 - τ 0) = τ 2 - τ 0 := by ring
  have hquot := bridge_heat_quotient_measure (τ 2 - τ 1) (τ 1 - τ 0) (x - y) hb ha
  rw [hab] at hquot
  rw [← hquot]
  -- Substitute the terminal pinned level; reflection and translation preserve volume.
  unfold p2pFiniteDimLaw
  apply bridge_map_withDensity _ _ _
    ((volume : Measure ℝ).measurePreserving_sub_left x |>.comp
      (volume_preserving_funUnique (Fin 1) ℝ))
  · have hq : Measurable (fun r : ℝ => ENNReal.ofReal
        (heat (τ 2 - τ 1) r * heat (τ 1 - τ 0) (x - y - r) /
          heat (τ 2 - τ 0) (x - y))) := by
      rw [← hab]
      simp_rw [bridge_heat_quotient _ _ _ _ hb ha]
      fun_prop
    exact hq
  · intro w
    simp only [ContinuousMap.one_apply, mul_one]
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [Fin.prod_univ_zero, mul_one]
    simp only [Function.comp_apply, MeasurableEquiv.funUnique_apply, Fin.default_eq_zero]
    change ENNReal.ofReal (heat (τ 1 - τ 0) (w 0 - y) *
      heat (τ 2 - τ 1) (x - w 0) / heat (τ 2 - τ 0) (x - y)) = _
    rw [show x - y - (x - w 0) = w 0 - y by ring]
    congr 2
    ring

/-- The two interior levels of a CDRP heat-grid bridge give the Gaussian
increment law in `lem:BBest`. -/
theorem bridge_two_increment (τ : Fin 4 → ℝ) (hτ : StrictMono τ) (y x : ℝ) :
    (p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)).map
        (fun w => w 1 - w 0) =
      gaussianReal ((τ 2 - τ 1) / (τ 3 - τ 0) * (x - y))
        ((τ 2 - τ 1) * (τ 1 - τ 0 + (τ 3 - τ 2)) / (τ 3 - τ 0)).toNNReal := by
  have ha : 0 < τ 1 - τ 0 := sub_pos.mpr (hτ (by decide))
  have hd : 0 < τ 2 - τ 1 := sub_pos.mpr (hτ (by decide))
  have hc : 0 < τ 3 - τ 2 := sub_pos.mpr (hτ (by decide))
  have htotal : τ 1 - τ 0 + (τ 2 - τ 1) + (τ 3 - τ 2) = τ 3 - τ 0 := by ring
  have hpair := bridge_heat_pair_increment
    (τ 1 - τ 0) (τ 2 - τ 1) (τ 3 - τ 2) y x ha hd hc
  rw [htotal] at hpair
  rw [← hpair]
  -- Replace the two-coordinate function carrier by the ordinary product carrier.
  have hlevels : (p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp)).map
      (fun w => (w 0, w 1)) =
      (volume : Measure (ℝ × ℝ)).withDensity (fun q => ENNReal.ofReal
        (heat (τ 1 - τ 0) (q.1 - y) * heat (τ 2 - τ 1) (q.2 - q.1) *
          heat (τ 3 - τ 2) (x - q.2) / heat (τ 3 - τ 0) (x - y))) := by
    unfold p2pFiniteDimLaw
    apply bridge_map_withDensity _ _ _ (volume_preserving_finTwoArrow ℝ)
    · exact (((bb_heat_continuous ha).comp (continuous_fst.sub continuous_const)).mul
        ((bb_heat_continuous hd).comp (continuous_snd.sub continuous_fst)) |>.mul
        ((bb_heat_continuous hc).comp (continuous_const.sub continuous_snd))).div_const _
        |>.measurable.ennreal_ofReal
    · intro w
      have hs1 : (Fin.snoc w x : Fin 3 → ℝ) 1 = w 1 := by
        rw [show (1 : Fin 3) = (1 : Fin 2).castSucc by decide, Fin.snoc_castSucc]
      have hs2 : (Fin.snoc w x : Fin 3 → ℝ) 2 = x := by
        rw [show (2 : Fin 3) = Fin.last 2 by decide, Fin.snoc_last]
      simp [Fin.prod_univ_succ, mul_assoc, hs1, hs2, MeasurableEquiv.finTwoArrow_apply]
  rw [← hlevels]
  exact (Measure.map_map (g := fun q : ℝ × ℝ => q.2 - q.1)
    (f := fun w : Fin 2 → ℝ => (w 0, w 1))
    (show Measurable (fun q : ℝ × ℝ => q.2 - q.1) by fun_prop) (by fun_prop)).symm

end GreensCDRP

end
