module

public import GreensCDRP.Polymer.CoordinateExpectation
public import GreensCDRP.Polymer.MixtureIntegralBounded
public import GreensCDRP.Polymer.EndpointSupport
public import GreensCDRP.Polymer.Provider.M2MBoundaryContinuityAux
import GreensCDRP.Chaos.Positivity.Positive
import GreensCDRP.Continuity.Provider.RnPolynomialBounds
import GreensCDRP.InitialConditions.JointPointwiseContinuity
import Mathlib.Tactic

/-! Boundary coordinate expectations for the CDRP (`thm:polyreg(iv)`). -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- Compactly supported continuous CDRP coordinate tests vary continuously through
every valid boundary case (`thm:polyreg(iv)`, PO-8). -/
theorem continuous_m2mPolymer_integral_eval_boundary_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r : ℝ) (μ ζ : ↥icm) (f : ℝ → ℝ),
      Continuous f → HasCompactSupport f →
      (∀ (t : ℝ) (hrt : r ≤ t),
        let D := {p : ℝ × ℝ × ℝ // p.2.1 ≤ r ∧ p.2.1 < t}
        ∀ (forward : (p : D) → ProbabilityMeasure C(↥(Icc p.1.2.1 t), ℝ)),
          (∀ p : D, ∃ Q, IsM2MPolymer (Z ω) p.1.1 p.1.2.1 t p.2.2
            (Measure.dirac p.1.2.2) ζ.1 Q (forward p)) →
          let test (p : D) (X : C(↥(Icc p.1.2.1 t), ℝ)) : ℝ :=
            f (X ⟨r, p.2.1, hrt⟩)
          (∀ p : D, Integrable (test p) (forward p).toMeasure) ∧
          Continuous (fun p : D => ∫ X, test p X ∂(forward p).toMeasure)) ∧
      (∀ (s : ℝ) (hsr : s ≤ r),
        let D := {p : ℝ × ℝ × ℝ // r ≤ p.2.1 ∧ s < p.2.1}
        ∀ (backward : (p : D) → ProbabilityMeasure C(↥(Icc s p.1.2.1), ℝ)),
          (∀ p : D, ∃ Q, IsM2MPolymer (Z ω) p.1.1 s p.1.2.1 p.2.2
            μ.1 (Measure.dirac p.1.2.2) Q (backward p)) →
          let test (p : D) (X : C(↥(Icc s p.1.2.1), ℝ)) : ℝ :=
            f (X ⟨r, hsr, p.2.1⟩)
          (∀ p : D, Integrable (test p) (backward p).toMeasure) ∧
          Continuous (fun p : D => ∫ X, test p X ∂(backward p).toMeasure)) := by
  -- Fix a single event including the superposition continuity from prop:IC.
  filter_upwards [isRnField_ae_positive Ω P W hW Z hZ,
    Provider.normalizedGreenField_quartic_bounds_ae Ω P W hW Z hZ,
    isRnField_ae_normalizedGreen_diagonal Ω P W Z hZ,
    isP2PPolymer_pins_ae Ω P W hW Z hZ,
    isRnField_superposition_joint_continuous_ae Ω P W hW Z hZ]
      with ω hpos hgrowth hdiag hpins hSC
  intro r μ ζ f hf hfc
  have hSuper := hSC μ.1 ζ.1 μ.2 ζ.2
    (fun p => if h : p.1.1 < p.1.2.1 then
      (superposition (Z ω) p.2 p.1.1 p.1.2.1 p.1.2.2 h μ.1).toReal else 0)
    (fun p => if h : p.1.1 < p.1.2.1 then
      (terminalSuperposition (Z ω) p.2 p.1.1 p.1.2.1 p.1.2.2 h ζ.1).toReal else 0)
    (fun _ h => dite_eq_left h) (fun _ h => dite_eq_left h)
  obtain ⟨M, hM⟩ := hfc.exists_bound_of_continuous hf
  have hMf (a : ℝ) : |f a| ≤ M := by simpa only [Real.norm_eq_abs] using hM a
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hMf 0)
  have hgr : ∀ (T B : ℝ), 1 < T → 1 < B → ∃ C : ℝ, 0 < C ∧
      ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Icc (-T) T → t ∈ Icc (-T) T →
        β ∈ Icc (-B) B → |normalizedGreen (Z ω) β s y t x h| ≤
          C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) := by
    intro T B hT hB
    obtain ⟨C, hC, hb⟩ := hgrowth T B (zero_lt_one.trans hT) (zero_lt_one.trans hB)
    refine ⟨C, hC, fun s y t x β h hs ht hβ => ?_⟩
    rw [normalizedGreen, abs_of_pos (hpos s y t x β h)]
    exact (hb s y t x β h hs ht hβ).2
  have hGpos (β s y t x : ℝ) (h : s < t) :
      0 < greenFunction (Z ω) β s y t x h := by
    have hh : 0 < heat (t - s) (x - y) := by
      rw [heat, indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr h)), mul_one]
      positivity
    exact mul_pos hh (hpos s y t x β h.le)
  -- Every coordinate test is bounded and integrable under every path probability.
  have htest {s t : ℝ} (Q : PathLaw s t) (u : ↥(Icc s t)) :
      Integrable (fun X => f (X u)) Q.toMeasure ∧
        |∫ X, f (X u) ∂Q.toMeasure| ≤ M := by
    have hm := hf.measurable.comp (ContinuousMap.measurable_eval u)
    refine ⟨(integrable_const M).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun X => hMf (X u)), ?_⟩
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := Q.toMeasure) (f := fun X => f (X u)) (C := M)
        (ae_of_all _ fun X => by simpa only [Real.norm_eq_abs] using hMf (X u))
  let Closed := {p : ℝ × ℝ × ℝ × ℝ × ℝ //
    p.2.1 ≤ r ∧ r ≤ p.2.2.2.1 ∧ p.2.1 < p.2.2.2.1}
  let J : Closed → ℝ := fun p =>
    if hs : p.1.2.1 = r then
      f p.1.2.2.1 * greenFunction (Z ω) p.1.1 p.1.2.1 p.1.2.2.1
        p.1.2.2.2.1 p.1.2.2.2.2 p.2.2.2
    else if ht : r = p.1.2.2.2.1 then
      f p.1.2.2.2.2 * greenFunction (Z ω) p.1.1 p.1.2.1 p.1.2.2.1
        p.1.2.2.2.1 p.1.2.2.2.2 p.2.2.2
    else ∫ a, f a *
      greenFunction (Z ω) p.1.1 p.1.2.1 p.1.2.2.1 r a (lt_of_le_of_ne p.2.1 hs) *
      greenFunction (Z ω) p.1.1 r a p.1.2.2.2.1 p.1.2.2.2.2
        (lt_of_le_of_ne p.2.2.1 ht)
  have hJ : Continuous J :=
    (continuous_green_test_on_closed_evaluation_domain (Z ω) r f hgr ⟨hf, hfc⟩ hdiag).2
  -- Multiply the interior formula by its Green denominator; on either face use pins.
  have hpoint (p : Closed) (Q : PathLaw p.1.2.1 p.1.2.2.2.1)
      (hQ : IsP2PPolymer (Z ω) p.1.1 p.1.2.1 p.1.2.2.1
        p.1.2.2.2.1 p.1.2.2.2.2 p.2.2.2 Q) :
      greenFunction (Z ω) p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1
        p.1.2.2.2.2 p.2.2.2 *
        (∫ X, f (X ⟨r, p.2.1, p.2.2.1⟩) ∂Q.toMeasure) = J p := by
    have hpin := hpins p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1
      p.1.2.2.2.2 p.2.2.2 Q hQ
    by_cases hs : p.1.2.1 = r
    · have he : (⟨r, p.2.1, p.2.2.1⟩ : ↥(Icc p.1.2.1 p.1.2.2.2.1)) =
          ⟨p.1.2.1, le_rfl, p.2.2.2.le⟩ := Subtype.ext hs.symm
      have hae : ∀ᵐ X ∂Q.toMeasure,
          X ⟨p.1.2.1, le_rfl, p.2.2.2.le⟩ = p.1.2.2.1 :=
        (mem_ae_iff_prob_eq_one
          (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet).mpr hpin.1
      have hi : (∫ X, f (X ⟨r, p.2.1, p.2.2.1⟩) ∂Q.toMeasure) = f p.1.2.2.1 :=
        integral_eq_const (hae.mono fun X hX => by rw [he, hX])
      rw [hi]
      dsimp only [J]
      rw [dite_eq_left hs]
      exact mul_comm _ _
    · by_cases ht : r = p.1.2.2.2.1
      · have he : (⟨r, p.2.1, p.2.2.1⟩ : ↥(Icc p.1.2.1 p.1.2.2.2.1)) =
            ⟨p.1.2.2.2.1, p.2.2.2.le, le_rfl⟩ := Subtype.ext ht
        have hae : ∀ᵐ X ∂Q.toMeasure,
            X ⟨p.1.2.2.2.1, p.2.2.2.le, le_rfl⟩ = p.1.2.2.2.2 :=
          (mem_ae_iff_prob_eq_one
            (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet).mpr hpin.2
        have hi : (∫ X, f (X ⟨r, p.2.1, p.2.2.1⟩) ∂Q.toMeasure) = f p.1.2.2.2.2 :=
          integral_eq_const (hae.mono fun X hX => by rw [he, hX])
        rw [hi]
        dsimp only [J]
        rw [dite_eq_right hs, dite_eq_left ht]
        exact mul_comm _ _
      · let p' : {p : ℝ × ℝ × ℝ × ℝ × ℝ // p.2.1 < r ∧ r < p.2.2.2.1} :=
          ⟨p.1, lt_of_le_of_ne p.2.1 hs, lt_of_le_of_ne p.2.2.1 ht⟩
        have hi := (integral_eval_eq_div_green_provider (Z ω) r f
          ⟨hf.measurable, M, hMf⟩ (fun β s y t x h => hpos s y t x β h.le) p' Q hQ).2.2
        rw [hi]
        dsimp only [J]
        rw [dite_eq_right hs, dite_eq_right ht]
        exact mul_div_cancel₀ _ (hGpos _ _ _ _ _ _).ne'
  have hJbound (p : Closed) (Q : PathLaw p.1.2.1 p.1.2.2.2.1)
      (hQ : IsP2PPolymer (Z ω) p.1.1 p.1.2.1 p.1.2.2.1
        p.1.2.2.2.1 p.1.2.2.2.2 p.2.2.2 Q) :
      |J p| ≤ M * |greenFunction (Z ω) p.1.1 p.1.2.1 p.1.2.2.1
        p.1.2.2.2.1 p.1.2.2.2.2 p.2.2.2| := by
    rw [← hpoint p Q hQ, abs_mul]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left
      (htest Q ⟨r, p.2.1, p.2.2.1⟩).2 (abs_nonneg _)
  constructor
  · intro t hrt
    dsimp only
    let D := {p : ℝ × ℝ × ℝ // p.2.1 ≤ r ∧ p.2.1 < t}
    intro forward hforward
    let q (p : D) (a : ℝ) : Closed := ⟨(p.1.1, p.1.2.1, p.1.2.2, t, a), p.2.1, hrt, p.2.2⟩
    let N (p : D) (a : ℝ) := J (q p a)
    let G (p : D) (a : ℝ) := greenFunction (Z ω) p.1.1 p.1.2.1 p.1.2.2 t a p.2.2
    have hNcont : Continuous (fun p : D × ℝ => N p.1 p.2) :=
      hJ.comp (show Continuous (fun p : D × ℝ => q p.1 p.2) from by
        dsimp only [q, D, Closed]
        exact Continuous.subtype_mk (by fun_prop) _)
    have hGc : Continuous (fun p : D × ℝ => G p.1 p.2) :=
      (continuous_greenFunction_strict_parameters (Z ω)).comp
        (show Continuous (fun p : D × ℝ =>
          (⟨(p.1.1.1, p.1.1.2.1, p.1.1.2.2, t, p.2), p.1.2.2⟩ :
            {v : ℝ × ℝ × ℝ × ℝ × ℝ // v.2.1 < v.2.2.2.1})) from by
          dsimp only [D]
          exact Continuous.subtype_mk (by fun_prop) _)
    have hNb (p : D) (a : ℝ) : |N p a| ≤ M * |G p a| := by
      obtain ⟨Q, hQ⟩ := hforward p
      exact hJbound (q p a) (Q p.1.2.2 a) (hQ.2.1 _ _)
    -- Integrate the closed numerator against the terminal data.
    have hNi := continuous_icm_integral_of_boundary_green_bound (Z ω) ζ hgr
      (fun p : D => p.1.1) (fun p => p.1.2.1) (fun _ => t) (fun p => p.1.2.2)
      (by fun_prop) (by fun_prop) continuous_const (by fun_prop) (fun p => p.2.2)
      N (fun p => (hNcont.comp (continuous_const.prodMk continuous_id)).measurable)
      (fun a => hNcont.comp (continuous_id.prodMk continuous_const)) M hM0
      (fun p a => (hNb p a).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (abs_nonneg _)) hM0))
    -- Identify the nonnegative Green integral with the prop:IC real readout.
    have hGi : Continuous (fun p : D => ∫ a, G p a ∂ζ.1) := by
      have hc := hSuper.2.comp_continuous
        (show Continuous (fun p : D => ((p.1.2.1, t, p.1.2.2), p.1.1)) from by
          dsimp only [D]
          fun_prop)
        (fun p => ⟨p.2.2, mem_univ _⟩)
      apply hc.congr
      intro p
      dsimp only [Function.comp_def]
      rw [dite_eq_left p.2.2]
      rw [integral_eq_lintegral_of_nonneg_ae (f := G p)
        (ae_of_all _ fun a => (hGpos p.1.1 p.1.2.1 p.1.2.2 t a p.2.2).le)
        (hGc.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable]
      rfl
    -- The mixture formula and its constant test give the positive normalization.
    have hread (p : D) : (∫ a, G p a ∂ζ.1) ≠ 0 ∧
        (∫ X, f (X ⟨r, p.2.1, hrt⟩) ∂(forward p).toMeasure) =
          (∫ a, N p a ∂ζ.1) / (∫ a, G p a ∂ζ.1) := by
      obtain ⟨Q, hQ⟩ := hforward p
      have hi := (integral_isM2MPolymer_of_bounded (Z ω) p.1.1 p.1.2.1 t p.2.2
        (Measure.dirac p.1.2.2) ζ.1 Q (forward p) hQ
        (fun X => f (X ⟨r, p.2.1, hrt⟩))
        ⟨hf.measurable.comp (ContinuousMap.measurable_eval _), M, fun X => hMf _⟩).2.2.2.2
      have h1 := (integral_isM2MPolymer_of_bounded (Z ω) p.1.1 p.1.2.1 t p.2.2
        (Measure.dirac p.1.2.2) ζ.1 Q (forward p) hQ (fun _ => 1)
        ⟨measurable_const, 1, fun _ => by norm_num⟩).2.2.2.2
      simp only [integral_dirac] at hi
      have he (a : ℝ) : greenFunction (Z ω) p.1.1 p.1.2.1 p.1.2.2 t a p.2.2 *
          (∫ X, f (X ⟨r, p.2.1, hrt⟩) ∂(Q p.1.2.2 a).toMeasure) = N p a :=
        hpoint (q p a) _ (hQ.2.1 _ _)
      simp_rw [he] at hi
      simp only [integral_const, probReal_univ, one_smul, mul_one, integral_dirac] at h1
      change (1 : ℝ) = _ * (∫ a, G p a ∂ζ.1) at h1
      have hdpos : 0 < (∫ a, G p a ∂ζ.1) :=
        (mul_pos_iff_of_pos_left (inv_pos.mpr
          (ENNReal.toReal_pos hQ.2.2.1.ne' hQ.2.2.2.1.ne))).mp
          (by rw [← h1]; exact zero_lt_one)
      have hd := hdpos.ne'
      have hinv : (measureToMeasurePartitionFunction (Z ω) p.1.1 p.1.2.1 t p.2.2
          (Measure.dirac p.1.2.2) ζ.1).toReal⁻¹ = (∫ a, G p a ∂ζ.1)⁻¹ := by
        apply mul_right_cancel₀ hd
        rw [inv_mul_cancel₀ hd]
        exact h1.symm
      refine ⟨hd, ?_⟩
      rw [hi, hinv, div_eq_mul_inv, mul_comm]
    refine ⟨fun p => (htest (forward p) ⟨r, p.2.1, hrt⟩).1, ?_⟩
    exact (hNi.2.div hGi (fun p => (hread p).1)).congr (fun p => (hread p).2.symm)
  · intro s hsr
    dsimp only
    let D := {p : ℝ × ℝ × ℝ // r ≤ p.2.1 ∧ s < p.2.1}
    intro backward hbackward
    let q (p : D) (a : ℝ) : Closed := ⟨(p.1.1, s, a, p.1.2.1, p.1.2.2), hsr, p.2.1, p.2.2⟩
    let N (p : D) (a : ℝ) := J (q p a)
    let G (p : D) (a : ℝ) := greenFunction (Z ω) p.1.1 s a p.1.2.1 p.1.2.2 p.2.2
    have hNcont : Continuous (fun p : D × ℝ => N p.1 p.2) :=
      hJ.comp (show Continuous (fun p : D × ℝ => q p.1 p.2) from by
        dsimp only [q, D, Closed]
        exact Continuous.subtype_mk (by fun_prop) _)
    have hGc : Continuous (fun p : D × ℝ => G p.1 p.2) :=
      (continuous_greenFunction_strict_parameters (Z ω)).comp
        (show Continuous (fun p : D × ℝ =>
          (⟨(p.1.1.1, s, p.2, p.1.1.2.1, p.1.1.2.2), p.1.2.2⟩ :
            {v : ℝ × ℝ × ℝ × ℝ × ℝ // v.2.1 < v.2.2.2.1})) from by
          dsimp only [D]
          exact Continuous.subtype_mk (by fun_prop) _)
    have hNb (p : D) (a : ℝ) : |N p a| ≤ M * |G p a| := by
      obtain ⟨Q, hQ⟩ := hbackward p
      exact hJbound (q p a) (Q a p.1.2.2) (hQ.2.1 _ _)
    -- Integrate the closed numerator against the initial data.
    have hNi := continuous_icm_integral_of_boundary_green_bound (Z ω) μ hgr
      (fun p : D => p.1.1) (fun _ => s) (fun p => p.1.2.1) (fun p => p.1.2.2)
      (by fun_prop) continuous_const (by fun_prop) (by fun_prop) (fun p => p.2.2)
      N (fun p => (hNcont.comp (continuous_const.prodMk continuous_id)).measurable)
      (fun a => hNcont.comp (continuous_id.prodMk continuous_const)) M hM0
      (fun p a => (hNb p a).trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (abs_nonneg _)) hM0))
    -- Identify the nonnegative Green integral with the prop:IC real readout.
    have hGi : Continuous (fun p : D => ∫ a, G p a ∂μ.1) := by
      have hc := hSuper.1.comp_continuous
        (show Continuous (fun p : D => ((s, p.1.2.1, p.1.2.2), p.1.1)) from by
          dsimp only [D]
          fun_prop)
        (fun p => ⟨p.2.2, mem_univ _⟩)
      apply hc.congr
      intro p
      dsimp only [Function.comp_def]
      rw [dite_eq_left p.2.2]
      rw [integral_eq_lintegral_of_nonneg_ae (f := G p)
        (ae_of_all _ fun a => (hGpos p.1.1 s a p.1.2.1 p.1.2.2 p.2.2).le)
        (hGc.comp (continuous_const.prodMk continuous_id)).measurable.aestronglyMeasurable]
      rfl
    have hread (p : D) : (∫ a, G p a ∂μ.1) ≠ 0 ∧
        (∫ X, f (X ⟨r, hsr, p.2.1⟩) ∂(backward p).toMeasure) =
          (∫ a, N p a ∂μ.1) / (∫ a, G p a ∂μ.1) := by
      obtain ⟨Q, hQ⟩ := hbackward p
      have hi := (integral_isM2MPolymer_of_bounded (Z ω) p.1.1 s p.1.2.1 p.2.2
        μ.1 (Measure.dirac p.1.2.2) Q (backward p) hQ
        (fun X => f (X ⟨r, hsr, p.2.1⟩))
        ⟨hf.measurable.comp (ContinuousMap.measurable_eval _), M, fun X => hMf _⟩).2.2.2.2
      have h1 := (integral_isM2MPolymer_of_bounded (Z ω) p.1.1 s p.1.2.1 p.2.2
        μ.1 (Measure.dirac p.1.2.2) Q (backward p) hQ (fun _ => 1)
        ⟨measurable_const, 1, fun _ => by norm_num⟩).2.2.2.2
      simp only [integral_dirac] at hi
      have he (a : ℝ) : greenFunction (Z ω) p.1.1 s a p.1.2.1 p.1.2.2 p.2.2 *
          (∫ X, f (X ⟨r, hsr, p.2.1⟩) ∂(Q a p.1.2.2).toMeasure) = N p a :=
        hpoint (q p a) _ (hQ.2.1 _ _)
      simp_rw [he] at hi
      simp only [integral_const, probReal_univ, one_smul, mul_one, integral_dirac] at h1
      change (1 : ℝ) = _ * (∫ a, G p a ∂μ.1) at h1
      have hdpos : 0 < (∫ a, G p a ∂μ.1) :=
        (mul_pos_iff_of_pos_left (inv_pos.mpr
          (ENNReal.toReal_pos hQ.2.2.1.ne' hQ.2.2.2.1.ne))).mp
          (by rw [← h1]; exact zero_lt_one)
      have hd := hdpos.ne'
      have hinv : (measureToMeasurePartitionFunction (Z ω) p.1.1 s p.1.2.1 p.2.2
          μ.1 (Measure.dirac p.1.2.2)).toReal⁻¹ = (∫ a, G p a ∂μ.1)⁻¹ := by
        apply mul_right_cancel₀ hd
        rw [inv_mul_cancel₀ hd]
        exact h1.symm
      refine ⟨hd, ?_⟩
      rw [hi, hinv, div_eq_mul_inv, mul_comm]
    refine ⟨fun p => (htest (backward p) ⟨r, hsr, p.2.1⟩).1, ?_⟩
    exact (hNi.2.div hGi (fun p => (hread p).1)).congr (fun p => (hread p).2.symm)

end GreensCDRP

end
