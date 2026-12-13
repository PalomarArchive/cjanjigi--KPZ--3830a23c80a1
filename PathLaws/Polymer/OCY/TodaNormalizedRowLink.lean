module

public import PathLaws.Polymer.OCY.TodaJointIntertwining
public import PathLaws.Polymer.OCY.TodaGeneratorAlgebra
public import Mathlib.Probability.Kernel.WithDensity
public import Mathlib.Probability.Kernel.Composition.Prod

@[expose] public section

/-! # The normalized Toda row link

O'Connell, Section 8, the row link and the intertwining following `i3`.
The joint generator uses the unit Brownian normalization of the source SDE.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology ENNReal

namespace PathLaws.Polymer.OCY

private theorem smooth_direction {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E) :
    ContDiff ℝ ∞ (fun p => fderiv ℝ f p v) :=
  (hf.fderiv_right (by simp only [ENat.coe_top_add_one, le_refl])).clm_apply contDiff_const

private theorem second_mul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P f : E → ℝ) (hP : ContDiff ℝ ∞ P) (hf : ContDiff ℝ ∞ f) (p u v : E) :
    fderiv ℝ (fun z => fderiv ℝ (fun w => P w * f w) z u) p v =
      P p * fderiv ℝ (fun z => fderiv ℝ f z u) p v +
      fderiv ℝ P p v * fderiv ℝ f p u +
      fderiv ℝ P p u * fderiv ℝ f p v +
      f p * fderiv ℝ (fun z => fderiv ℝ P z u) p v := by
  have hd (z) : fderiv ℝ (fun w => P w * f w) z u =
      P z * fderiv ℝ f z u + f z * fderiv ℝ P z u := by
    rw [fderiv_fun_mul (hP.differentiable (by simp) z) (hf.differentiable (by simp) z)]
    rfl
  simp_rw [hd]
  rw [fderiv_fun_add (f := fun z => P z * fderiv ℝ f z u)
    (g := fun z => f z * fderiv ℝ P z u)
    ((hP.differentiable (by simp) p).mul ((smooth_direction hf u).differentiable (by simp) p))
    ((hf.differentiable (by simp) p).mul ((smooth_direction hP u).differentiable (by simp) p)),
    fderiv_fun_mul (hP.differentiable (by simp) p)
      ((smooth_direction hf u).differentiable (by simp) p),
    fderiv_fun_mul (hf.differentiable (by simp) p)
      ((smooth_direction hP u).differentiable (by simp) p)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem snd_direction {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ψ : F → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (p v : E × F) :
    fderiv ℝ (fun z : E × F => ψ z.2) p v = fderiv ℝ ψ p.2 v.2 := by
  rw [show (fun z : E × F => ψ z.2) = ψ ∘ Prod.snd from rfl,
    fderiv_comp p (hψ.differentiable (by simp) p.2) differentiableAt_snd, fderiv_snd]
  rfl

private theorem link_test (n : ℕ) (ρ : TodaState n → ℝ) (hρ : Continuous ρ)
    (hρ0 : ∀ y, 0 ≤ ρ y) (x : TodaState (n + 1))
    (h : TodaState (n + 1) × TodaState n → ℝ) (hh : Continuous h)
    (hi : Integrable (fun y => ρ y * h (x, y))) :
    let μ := ((volume : Measure (TodaState n)).withDensity (fun y => ENNReal.ofReal (ρ y))).map
      (fun y => (x, y))
    Integrable h μ ∧
      (∫ p, h p ∂μ) = ∫ y, ρ y * h (x, y) := by
  intro μ
  have hm : Measurable (fun y : TodaState n => (x, y)) := measurable_const.prodMk measurable_id
  have hr := hρ.measurable.ennreal_ofReal
  have ht : ∀ᵐ y ∂(volume : Measure (TodaState n)), ENNReal.ofReal (ρ y) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  constructor
  · rw [integrable_map_measure hh.aestronglyMeasurable hm.aemeasurable,
      integrable_withDensity_iff_integrable_smul' hr ht]
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (hρ0 _), smul_eq_mul] using hi
  · rw [integral_map hm.aemeasurable hh.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hr ht]
    simp only [ENNReal.toReal_ofReal (hρ0 _), smul_eq_mul]

/-- O'Connell, Section 8, the row link and the intertwining following `i3`:
actual zero-drift Whittaker values normalize a Markov kernel supported on its
upper-row fiber, and the link intertwines the unit-noise generators on smooth
compact tests. -/
theorem exists_whittaker_row_link_generator_intertwining (n : ℕ)
    (ψU : TodaState (n + 1) → ℝ) (ψL : TodaState n → ℝ)
    (hψU : ∀ x, whittaker_value (n + 1) x (ψU x))
    (hψL : ∀ y, whittaker_value n y (ψL y)) :
    let E := TodaState (n + 1) × TodaState n
    let X := fun j : Fin (n + 2) => (Pi.single j 1, (0 : TodaState n))
    let Y := fun i : Fin (n + 1) => ((0 : TodaState (n + 1)), Pi.single i 1)
    let a := fun (p : E) (i : Fin (n + 1)) => Real.exp (p.2 i - p.1 i.castSucc)
    let b := fun (p : E) (i : Fin (n + 1)) => Real.exp (p.1 i.succ - p.2 i)
    let q := fun p => Real.exp (-∑ i, (a p i + b p i))
    let d : E → TodaState (n + 1) := fun p =>
      (Fin.snoc (b p) 0 : TodaState (n + 1)) - Fin.cons 0 (b p)
    let γ := fun (y : TodaState n) (i : Fin (n + 1)) =>
      fderiv ℝ ψL y (Pi.single i 1) / ψL y
    let density := fun x y => q (x, y) * ψL y / ψU x
    let G := fun (f : E → ℝ) (p : E) =>
      (1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
        fderiv ℝ (fun z => fderiv ℝ f z (X j)) p (X j)) +
        ∑ i : Fin (n + 1), fderiv ℝ (fun z => fderiv ℝ f z (Y i)) p (Y i)) +
      (∑ i : Fin (n + 1), fderiv ℝ (fun z => fderiv ℝ f z (X i.castSucc)) p (Y i)) +
      (∑ j : Fin (n + 2), d p j * fderiv ℝ f p (X j)) +
      ∑ i : Fin (n + 1), γ p.2 i * (fderiv ℝ f p (Y i) + fderiv ℝ f p (X i.castSucc))
    (∀ x, Integrable (density x) ∧ (∫ y, density x y) = 1) ∧
    ∃ Λ : Kernel (TodaState (n + 1)) E, IsMarkovKernel Λ ∧
      (∀ x, Λ x = ((volume : Measure (TodaState n)).withDensity
        (fun y => ENNReal.ofReal (density x y))).map (fun y => (x, y))) ∧
      (∀ x, (Λ x).map Prod.fst = Measure.dirac x) ∧
      ∀ (f : E → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        let F := fun x => ∫ p, f p ∂Λ x
        ContDiff ℝ ∞ F ∧ ∀ x,
          Integrable f (Λ x) ∧ Integrable (G f) (Λ x) ∧
          Integrable (fun y => density x y * f (x, y)) ∧
          Integrable (fun y => density x y * G f (x, y)) ∧
          F x = (∫ y, density x y * f (x, y)) ∧
          (∫ p, G f p ∂Λ x) = (∫ y, density x y * G f (x, y)) ∧
          toda_generator_value (n + 1) ψU F x (∫ p, G f p ∂Λ x) := by
  classical
  intro E X Y a b q d γ density G
  obtain ⟨hU, hpU, _⟩ := whittaker_values_ground_state (n + 1) ψU hψU
  obtain ⟨hL, hpL, hzL⟩ := whittaker_values_ground_state n ψL hψL
  have hq : ContDiff ℝ ∞ q := by dsimp only [q, a, b, E]; fun_prop
  have hρ : Continuous (Function.uncurry density) :=
    (hq.continuous.mul (hL.continuous.comp continuous_snd)).div
      (hU.continuous.comp continuous_fst) (fun p => ne_of_gt (hpU p.1))
  have hρ0 (x) (y) : 0 ≤ density x y :=
    le_of_lt (div_pos (mul_pos (Real.exp_pos _) (hpL y)) (hpU x))
  -- The recursive Whittaker integral gives mass one, with its integrability certificate.
  have hmass (x) : Integrable (density x) ∧ (∫ y, density x y) = 1 := by
    obtain ⟨hi, he⟩ := whittaker_value_succ_integral n x ψL hψL (ψU x) (hψU x)
    refine ⟨hi.div_const _, ?_⟩
    rw [integral_div, ← he, div_self (ne_of_gt (hpU x))]
  let κ : Kernel (TodaState (n + 1)) (TodaState n) :=
    Kernel.withDensity (Kernel.const _ volume) (fun x y => ENNReal.ofReal (density x y))
  have hκ (x) : κ x = (volume : Measure (TodaState n)).withDensity
      (fun y => ENNReal.ofReal (density x y)) :=
    Kernel.withDensity_apply _ hρ.measurable.ennreal_ofReal x
  have : IsMarkovKernel κ := ⟨fun x => ⟨by
    rw [hκ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hmass x).1 (ae_of_all _ (hρ0 x)),
      (hmass x).2, ENNReal.ofReal_one]⟩⟩
  let Λ : Kernel (TodaState (n + 1)) E := Kernel.id ×ₖ κ
  have hΛ (x) : Λ x = ((volume : Measure (TodaState n)).withDensity
      (fun y => ENNReal.ofReal (density x y))).map (fun y => (x, y)) := by
    rw [Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod, hκ]
  refine ⟨hmass, Λ, inferInstance, hΛ, ?_, ?_⟩
  · intro x
    rw [hΛ, Measure.map_map (by fun_prop) (by fun_prop)]
    rw [← hκ]
    change (κ x).map (fun _ => x) = _
    simp
  intro f hf hfc F
  let P : E → ℝ := fun p => ψL p.2
  let g : E → ℝ := fun p => P p * f p
  have hP : ContDiff ℝ ∞ P := hL.comp contDiff_snd
  have hg : ContDiff ℝ ∞ g := hP.mul hf
  have hgc : HasCompactSupport g := hfc.mul_left
  let V := fun (m : ℕ) (z : TodaState m) => ∑ i : Fin m, Real.exp (z i.succ - z i.castSucc)
  let A := fun p =>
    (∑ j : Fin (n + 2), fderiv ℝ (fun z => fderiv ℝ g z (X j)) p (X j)) +
    (∑ i : Fin (n + 1), fderiv ℝ (fun z => fderiv ℝ g z (Y i)) p (Y i)) -
    2 * V n p.2 * g p +
    2 * (∑ i : Fin (n + 1), fderiv ℝ (fun z => fderiv ℝ g z (X i.castSucc)) p (Y i)) +
    2 * (∑ j : Fin (n + 2), d p j * fderiv ℝ g p (X j))
  let N := fun x => ∫ y, q (x, y) * g (x, y)
  obtain ⟨hNi, hAi, hN, hi3⟩ := toda_joint_link_operator_intertwining_zero_drift n g hg hgc
  change ContDiff ℝ ∞ N at hN
  change ∀ x, Integrable (fun y => q (x, y) * A (x, y)) at hAi
  change ∀ x, (∑ j : Fin (n + 2), fderiv ℝ
    (fun z => fderiv ℝ N z (Pi.single j 1)) x (Pi.single j 1)) -
    2 * V (n + 1) x * N x = ∫ y, q (x, y) * A (x, y) at hi3
  -- The lower Whittaker factor has no upper derivative.
  have hPX (p : E) (j : Fin (n + 2)) : fderiv ℝ P p (X j) = 0 := by
    rw [snd_direction ψL hL]; exact map_zero _
  have hPY (p : E) (i : Fin (n + 1)) : fderiv ℝ P p (Y i) =
      fderiv ℝ ψL p.2 (Pi.single i 1) := snd_direction ψL hL p (Y i)
  have hPXX (p : E) (j : Fin (n + 2)) :
      fderiv ℝ (fun z => fderiv ℝ P z (X j)) p (X j) = 0 := by
    simp_rw [hPX]
    rw [fderiv_const_apply]
    rfl
  have hPXY (p : E) (i : Fin (n + 1)) :
      fderiv ℝ (fun z => fderiv ℝ P z (X i.castSucc)) p (Y i) = 0 := by
    simp_rw [hPX]
    rw [fderiv_const_apply]
    rfl
  have hPYY (p : E) (i : Fin (n + 1)) :
      fderiv ℝ (fun z => fderiv ℝ P z (Y i)) p (Y i) =
      fderiv ℝ (fun z => fderiv ℝ ψL z (Pi.single i 1)) p.2 (Pi.single i 1) := by
    have h := PathLaws.hessian_affine_pullback ψL hL
      (ContinuousLinearMap.snd ℝ (TodaState (n + 1)) (TodaState n)) 0 p (Y i)
    simpa only [ContinuousLinearMap.coe_snd', add_zero] using h
  have hgD (p v : E) : fderiv ℝ (fun z => P z * f z) p v =
      P p * fderiv ℝ f p v + f p * fderiv ℝ P p v := by
    rw [fderiv_fun_mul (hP.differentiable (by simp) p) (hf.differentiable (by simp) p)]
    rfl
  -- Two product rules retain the source order: upper first, lower second in the mixed term.
  have hA (p : E) : A p = 2 * ψL p.2 * G f p := by
    have hs := sub_eq_zero.mp (hzL p.2)
    change (∑ i : Fin (n + 1), _) = 2 * V n p.2 * ψL p.2 at hs
    have hc : ψL p.2 * (∑ i : Fin (n + 1), γ p.2 i *
        (fderiv ℝ f p (Y i) + fderiv ℝ f p (X i.castSucc))) =
        ∑ i : Fin (n + 1), fderiv ℝ ψL p.2 (Pi.single i 1) *
          (fderiv ℝ f p (Y i) + fderiv ℝ f p (X i.castSucc)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [γ]
      field_simp [ne_of_gt (hpL p.2)]
    have hscale : 2 * ψL p.2 * G f p =
        ψL p.2 * ((∑ j : Fin (n + 2), fderiv ℝ
          (fun z => fderiv ℝ f z (X j)) p (X j)) +
          ∑ i : Fin (n + 1), fderiv ℝ (fun z => fderiv ℝ f z (Y i)) p (Y i)) +
        2 * ψL p.2 * (∑ i : Fin (n + 1), fderiv ℝ
          (fun z => fderiv ℝ f z (X i.castSucc)) p (Y i)) +
        2 * ψL p.2 * (∑ j : Fin (n + 2), d p j * fderiv ℝ f p (X j)) +
        2 * (∑ i : Fin (n + 1), fderiv ℝ ψL p.2 (Pi.single i 1) *
          (fderiv ℝ f p (Y i) + fderiv ℝ f p (X i.castSucc))) := by
      dsimp only [G]
      rw [mul_add, mul_add, mul_add]
      rw [mul_assoc 2 (ψL p.2) (∑ i : Fin (n + 1), γ p.2 i *
        (fderiv ℝ f p (Y i) + fderiv ℝ f p (X i.castSucc))), hc]
      ring
    rw [hscale]
    dsimp only [A, g]
    simp_rw [second_mul P f hP hf, hPXX, hPXY, hPYY, hPX, hPY, hgD]
    simp only [hPX, zero_mul, mul_zero, add_zero, Finset.sum_add_distrib,
      ← Finset.mul_sum, P]
    rw [hs]
    simp only [mul_add, Finset.sum_add_distrib, mul_assoc]
    simp only [Finset.mul_sum]
    ring_nf
    simp only [Finset.sum_mul]
    ring
  have hG : Continuous (G f) := by
    have hγ (i : Fin (n + 1)) : Continuous (fun p : E => γ p.2 i) :=
      (((smooth_direction hL (Pi.single i 1)).continuous).div hL.continuous
        (fun y => ne_of_gt (hpL y))).comp continuous_snd
    have hd (j : Fin (n + 2)) : Continuous (fun p : E => d p j) := by
      dsimp only [d, b, Pi.sub_apply, E]; fun_prop
    dsimp only [G]
    have hdiag : Continuous (fun p : E => (1 / 2 : ℝ) *
        ((∑ j : Fin (n + 2), fderiv ℝ (fun z => fderiv ℝ f z (X j)) p (X j)) +
          ∑ i : Fin (n + 1), fderiv ℝ (fun z => fderiv ℝ f z (Y i)) p (Y i))) :=
      continuous_const.mul
        ((continuous_finsetSum _ fun j _ =>
          (smooth_direction (smooth_direction hf (X j)) (X j)).continuous).add
        (continuous_finsetSum _ fun i _ =>
          (smooth_direction (smooth_direction hf (Y i)) (Y i)).continuous))
    have hmix := continuous_finsetSum Finset.univ fun (i : Fin (n + 1)) _ =>
      (smooth_direction (smooth_direction hf (X i.castSucc)) (Y i)).continuous
    have hdrift := continuous_finsetSum Finset.univ fun (j : Fin (n + 2)) _ =>
      (hd j).mul (smooth_direction hf (X j)).continuous
    have hwhittaker := continuous_finsetSum Finset.univ fun (i : Fin (n + 1)) _ =>
      (hγ i).mul ((smooth_direction hf (Y i)).continuous.add
        (smooth_direction hf (X i.castSucc)).continuous)
    exact ((hdiag.add hmix).add hdrift).add hwhittaker
  -- Normalize the two integrability certificates from i3 by positive constants.
  have hfi (x) : Integrable (fun y => density x y * f (x, y)) := by
    have hi := (hNi x).div_const (ψU x)
    convert hi using 1
    funext y
    dsimp only [density, g, P]
    ring
  have hGi (x) : Integrable (fun y => density x y * G f (x, y)) := by
    have hi := (hAi x).div_const (2 * ψU x)
    apply hi.congr
    apply ae_of_all
    intro y
    dsimp only
    rw [hA]
    dsimp only [density]
    field_simp [ne_of_gt (hpU x)]
  have htest (h : E → ℝ) (hh : Continuous h) (x)
      (hi : Integrable (fun y => density x y * h (x, y))) :
      Integrable h (Λ x) ∧ (∫ p, h p ∂Λ x) = ∫ y, density x y * h (x, y) := by
    rw [hΛ]
    exact link_test n _ (hρ.comp (continuous_const.prodMk continuous_id)) (hρ0 x) x h hh hi
  have hF (x) : F x = N x / ψU x := by
    change (∫ p, f p ∂Λ x) = (∫ y, q (x, y) * g (x, y)) / ψU x
    rw [(htest f hf.continuous x (hfi x)).2, ← integral_div]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    dsimp only [density, g, P]
    ring
  have hFs : ContDiff ℝ ∞ F := by
    have he : F = fun x => N x / ψU x := funext hF
    rw [he]
    exact hN.div hU (fun x => ne_of_gt (hpU x))
  refine ⟨hFs, fun x => ⟨(htest f hf.continuous x (hfi x)).1,
    (htest (G f) hG x (hGi x)).1, hfi x, hGi x,
    (htest f hf.continuous x (hfi x)).2, (htest (G f) hG x (hGi x)).2, ?_⟩⟩
  -- i3 is unhalved; conjugation by the upper ground state supplies the factor one-half.
  have hNF : (fun x => ψU x * F x) = N := by
    funext z
    rw [hF z, mul_div_cancel₀ _ (ne_of_gt (hpU z))]
  have he : (∫ y, q (x, y) * A (x, y)) =
      2 * ψU x * (∫ p, G f p ∂Λ x) := by
    rw [(htest (G f) hG x (hGi x)).2, ← integral_const_mul]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    dsimp only
    rw [hA]
    dsimp only [density]
    field_simp [ne_of_gt (hpU x)]
  have hc := toda_ground_state_conjugation (n + 1) ψU F hψU (hFs.of_le (by norm_num)) x
  dsimp only at hc
  rw [hNF, hF x, mul_div_cancel₀ _ (ne_of_gt (hpU x))] at hc
  have hvalue : ((1 / 2 : ℝ) * (∑ j : Fin (n + 2), fderiv ℝ
      (fun z => fderiv ℝ N z (Pi.single j 1)) x (Pi.single j 1)) -
      V (n + 1) x * N x) / ψU x = ∫ p, G f p ∂Λ x := by
    have hh := hi3 x
    rw [he] at hh
    apply (div_eq_iff (ne_of_gt (hpU x))).mpr
    linarith only [hh]
  rw [hvalue] at hc
  exact hc

end PathLaws.Polymer.OCY
