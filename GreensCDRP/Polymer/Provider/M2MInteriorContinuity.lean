module

public import GreensCDRP.Polymer.CoordinateExpectation
public import GreensCDRP.Polymer.MixtureIntegralBounded
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Polymer.Provider.M2MInteriorContinuityAux
import GreensCDRP.Continuity.Provider.RnPolynomialBounds
import GreensCDRP.Chaos.Positivity.Positive
import Mathlib.Tactic

/-! Interior coordinate regularity for measure-to-measure polymers. -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- Bounded Borel CDRP coordinate expectations are integrable and jointly continuous
when `s < r < t` (`thm:polyreg(iii)`). -/
theorem continuous_m2mPolymer_integral_eval_interior_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r : ℝ) (μ ζ : ↥icm) (f : ℝ → ℝ),
      Measurable f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
      let D := {p : ℝ × ℝ × ℝ × ℝ // p.2.1 < r ∧ r < p.2.2.1}
      ∀ (forward backward : (p : D) → ProbabilityMeasure C(↥(Icc p.1.2.1 p.1.2.2.1), ℝ)),
        (∀ p : D, ∃ Q, IsM2MPolymer (Z ω) p.1.1 p.1.2.1 p.1.2.2.1
          (p.2.1.trans p.2.2) (Measure.dirac p.1.2.2.2) ζ.1 Q (forward p)) →
        (∀ p : D, ∃ Q, IsM2MPolymer (Z ω) p.1.1 p.1.2.1 p.1.2.2.1
          (p.2.1.trans p.2.2) μ.1 (Measure.dirac p.1.2.2.2) Q (backward p)) →
        let test (p : D) (X : C(↥(Icc p.1.2.1 p.1.2.2.1), ℝ)) : ℝ :=
          f (X ⟨r, p.2.1.le, p.2.2.le⟩)
        (∀ p : D, Integrable (test p) (forward p).toMeasure ∧
          Integrable (test p) (backward p).toMeasure) ∧
        Continuous (fun p : D => ∫ X, test p X ∂(forward p).toMeasure) ∧
        Continuous (fun p : D => ∫ X, test p X ∂(backward p).toMeasure) := by
  classical
  filter_upwards [Provider.normalizedGreenField_quartic_bounds_ae Ω P W hW Z hZ,
    isRnField_ae_positive Ω P W hW Z hZ] with ω hgrowth hpositive
  have hpos : ∀ β, ∀ (s y t x : ℝ) (h : s < t),
      0 < normalizedGreen (Z ω) β s y t x h.le :=
    fun β s y t x h => hpositive s y t x β h.le
  have hgr : ∀ (T B : ℝ), 1 < T → 1 < B → ∃ C : ℝ, 0 < C ∧
      ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Icc (-T) T → t ∈ Icc (-T) T →
        β ∈ Icc (-B) B → |normalizedGreen (Z ω) β s y t x h| ≤
          C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) := by
    intro T B hT hB
    obtain ⟨C, hC, hc⟩ := hgrowth T B (zero_lt_one.trans hT) (zero_lt_one.trans hB)
    refine ⟨C, hC, fun s y t x β h hs ht hb => ?_⟩
    rw [normalizedGreen, abs_of_pos (hpositive s y t x β h)]
    exact (hc s y t x β h hs ht hb).2
  have hGpos (β s y t x : ℝ) (h : s < t) :
      0 < greenFunction (Z ω) β s y t x h := by
    have hgap : 0 < t - s := sub_pos.mpr h
    apply mul_pos _ (hpos β s y t x h)
    rw [heat, indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr h)), mul_one]
    positivity
  intro r μ ζ f hfm hfb
  dsimp only
  intro forward backward hforward hbackward
  obtain ⟨M, hM⟩ := hfb
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hM 0)
  let D := {p : ℝ × ℝ × ℝ × ℝ // p.2.1 < r ∧ r < p.2.2.1}
  let test (p : D) (X : Path p.1.2.1 p.1.2.2.1) := f (X ⟨r, p.2.1.le, p.2.2.le⟩)
  have htest (p : D) : Measurable (test p) ∧ ∃ C : ℝ, ∀ X, |test p X| ≤ C :=
    ⟨hfm.comp (ContinuousMap.measurable_eval _), M, fun X => hM _⟩
  -- Treat the two endpoint orientations with the same numerator and envelope.
  have horient (o : Bool) (ν : ↥icm)
      (laws : (p : D) → PathLaw p.1.2.1 p.1.2.2.1)
      (hlaws : ∀ p : D, ∃ Q, IsM2MPolymer (Z ω) p.1.1 p.1.2.1 p.1.2.2.1
        (p.2.1.trans p.2.2)
        (if o then Measure.dirac p.1.2.2.2 else ν.1)
        (if o then ν.1 else Measure.dirac p.1.2.2.2) Q (laws p)) :
      (∀ p, Integrable (test p) (laws p).toMeasure) ∧
        Continuous (fun p => ∫ X, test p X ∂(laws p).toMeasure) := by
    let Q (p : D) := Classical.choose (hlaws p)
    have hQ (p : D) := Classical.choose_spec (hlaws p)
    let q (p : D) (a : ℝ) :
        {q : ℝ × ℝ × ℝ × ℝ × ℝ // q.2.1 < r ∧ r < q.2.2.2.1} :=
      ⟨(p.1.1, p.1.2.1, if o then p.1.2.2.2 else a,
        p.1.2.2.1, if o then a else p.1.2.2.2), p.2⟩
    let N (p : D) (a : ℝ) := ∫ b, f b *
      greenFunction (Z ω) (q p a).1.1 (q p a).1.2.1 (q p a).1.2.2.1 r b (q p a).2.1 *
      greenFunction (Z ω) (q p a).1.1 r b (q p a).1.2.2.2.1 (q p a).1.2.2.2.2 (q p a).2.2
    let K (p : D) (a : ℝ) := greenFunction (Z ω) p.1.1 p.1.2.1
      (if o then p.1.2.2.2 else a) p.1.2.2.1 (if o then a else p.1.2.2.2)
      (p.2.1.trans p.2.2)
    have hKpos (p : D) (a : ℝ) : 0 < K p a := hGpos _ _ _ _ _ _
    have hformula (p : D) (a : ℝ) :
        (∫ X, test p X ∂(Q p (if o then p.1.2.2.2 else a)
          (if o then a else p.1.2.2.2)).toMeasure) = N p a / K p a :=
      (integral_eval_eq_div_green_provider (Z ω) r f ⟨hfm, M, hM⟩ hpos (q p a) _
        ((hQ p).2.1 _ _)).2.2
    have hqc : Continuous (fun pa : D × ℝ => q pa.1 pa.2) := by
      dsimp only [q, D]
      cases o
      · exact Continuous.subtype_mk (by simp only [Bool.false_eq_true, ↓reduceIte]; fun_prop) _
      · exact Continuous.subtype_mk (by simp only [↓reduceIte]; fun_prop) _
    have hNc : Continuous (fun pa : D × ℝ => N pa.1 pa.2) :=
      (continuous_integral_green_at_interior (Z ω) r f hgr ⟨hfm, M, hM⟩).2.comp hqc
    have hKc : Continuous (fun pa : D × ℝ => K pa.1 pa.2) :=
      (continuous_greenFunction_strict_parameters (Z ω)).comp
        (show Continuous (fun pa : D × ℝ =>
          (⟨(q pa.1 pa.2).1, pa.1.2.1.trans pa.1.2.2⟩ :
            {p : ℝ × ℝ × ℝ × ℝ × ℝ // p.2.1 < p.2.2.2.1})) from
          Continuous.subtype_mk (continuous_subtype_val.comp hqc) _)
    -- The one-time expectation is bounded by the same bound as the test.
    have hNbound (p : D) (a : ℝ) : |N p a| ≤ M * |K p a| := by
      have he : |N p a / K p a| ≤ M := by
        rw [← hformula p a]
        simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
          (norm_integral_le_of_norm_le_const (f := test p) (C := M) (μ := (Q p
            (if o then p.1.2.2.2 else a) (if o then a else p.1.2.2.2)).toMeasure)
            (ae_of_all _ (fun X => by
              simpa only [Real.norm_eq_abs] using hM (X ⟨r, p.2.1.le, p.2.2.le⟩))))
      rw [abs_div, div_le_iff₀ (abs_pos.mpr (hKpos p a).ne')] at he
      exact he
    have hNI := continuous_icm_integral_of_green_bound (Z ω) hgr ν
      (fun p : D => p.1.2.1) (fun p => p.1.2.2.1) (fun p => p.1.1) (fun p => p.1.2.2.2)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun p => p.2.1.trans p.2.2) o N M hM0
      (fun p => (hNc.comp (continuous_const.prodMk continuous_id)).measurable)
      (fun a => hNc.comp (continuous_id.prodMk continuous_const)) (by
        intro p a
        cases o <;> exact hNbound p a)
    have hKI := continuous_icm_integral_of_green_bound (Z ω) hgr ν
      (fun p : D => p.1.2.1) (fun p => p.1.2.2.1) (fun p => p.1.1) (fun p => p.1.2.2.2)
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun p => p.2.1.trans p.2.2) o K 1 zero_le_one
      (fun p => (hKc.comp (continuous_const.prodMk continuous_id)).measurable)
      (fun a => hKc.comp (continuous_id.prodMk continuous_const)) (by
        intro p a
        cases o <;> exact le_of_eq (one_mul _).symm)
    -- The denominator is the same continuous, strictly positive partition integral.
    have hpart (p : D) : measureToMeasurePartitionFunction (Z ω) p.1.1 p.1.2.1 p.1.2.2.1
        (p.2.1.trans p.2.2) (if o then Measure.dirac p.1.2.2.2 else ν.1)
        (if o then ν.1 else Measure.dirac p.1.2.2.2) =
          ∫⁻ a, ENNReal.ofReal (K p a) ∂ν.1 := by
      cases o
      · simp only [Bool.false_eq_true, ↓reduceIte, measureToMeasurePartitionFunction,
          superposition, lintegral_dirac, K, greenFunction, normalizedGreen]
      · simp only [↓reduceIte, measureToMeasurePartitionFunction,
          superposition, lintegral_dirac, K, greenFunction, normalizedGreen]
    have hpartreal (p : D) :
        (measureToMeasurePartitionFunction (Z ω) p.1.1 p.1.2.1 p.1.2.2.1 (p.2.1.trans p.2.2)
          (if o then Measure.dirac p.1.2.2.2 else ν.1)
          (if o then ν.1 else Measure.dirac p.1.2.2.2)).toReal = ∫ a, K p a ∂ν.1 := by
      rw [hpart]
      exact (integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ (fun a => (hKpos p a).le)) (hKI.1 p).1).symm
    have hdenpos (p : D) : 0 < ∫ a, K p a ∂ν.1 := by
      rw [← hpartreal p]
      exact ENNReal.toReal_pos (ne_of_gt (hQ p).2.2.1) (hQ p).2.2.2.1.ne
    have hmix (p : D) := integral_isM2MPolymer_of_bounded (Z ω) p.1.1
      p.1.2.1 p.1.2.2.1 (p.2.1.trans p.2.2) _ _ (Q p) (laws p) (hQ p) (test p) (htest p)
    have hexpect (p : D) : (∫ X, test p X ∂(laws p).toMeasure) =
        (∫ a, K p a ∂ν.1)⁻¹ * ∫ a, N p a ∂ν.1 := by
      rw [(hmix p).2.2.2.2, hpartreal]
      congr 1
      have he (a : ℝ) : K p a * (∫ X, test p X ∂(Q p
          (if o then p.1.2.2.2 else a) (if o then a else p.1.2.2.2)).toMeasure) = N p a := by
        rw [hformula]
        exact mul_div_cancel₀ _ (hKpos p a).ne'
      cases o
      · simp only [Bool.false_eq_true, ↓reduceIte, integral_dirac]
        exact integral_congr_ae (ae_of_all _ he)
      · simp only [↓reduceIte, integral_dirac]
        exact integral_congr_ae (ae_of_all _ he)
    refine ⟨fun p => (hmix p).2.1, ?_⟩
    have hc := (hKI.2.inv₀ (fun p => (hdenpos p).ne')).mul hNI.2
    exact hc.congr (fun p => (hexpect p).symm)
  obtain ⟨hfint, hfc⟩ := horient true ζ forward hforward
  obtain ⟨hbint, hbc⟩ := horient false μ backward hbackward
  exact ⟨fun p => ⟨hfint p, hbint p⟩, hfc, hbc⟩

end GreensCDRP

end
