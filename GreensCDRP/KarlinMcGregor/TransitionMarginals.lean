module

public import GreensCDRP.KarlinMcGregor.TransitionMarginalsAux
public import GreensCDRP.Polymer.Provider.M2MFiniteDimMarginal
import GreensCDRP.Chaos.Positivity.Positive

/-! Normalized one-time CDRP densities in `prop:KMG`, from `eq:m2mpoly`. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

universe u

/-- The forward CDRP kernel in `prop:KMG` is the normalized probability density
at the interior time, obtained from `eq:m2mpoly` with an initial Dirac mass. -/
theorem kmg_forward_marginal
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (β s r t y : ℝ) (hsr : s < r) (hrt : r < t) (ζ : ↥icm)
      (hd : HasFinitePositiveForwardBoundaryValues (Z ω) β s r t hsr hrt ζ) (Q : PathLaw s t),
      (∃ R, IsM2MPolymer (Z ω) β s t (hsr.trans hrt)
        (Measure.dirac y) ζ.1 R Q) →
      let k := kmgForwardKernel (Z ω) β s r t hsr hrt ζ hd y
      Measurable k ∧ (∀ w, 0 ≤ k w) ∧ Integrable k volume ∧
        (∫ w, k w) = 1 ∧
        Q.toMeasure.map (fun X => X ⟨r, hsr.le, hrt.le⟩) =
          volume.withDensity (ENNReal.ofReal ∘ k) := by
  filter_upwards [m2mPolymer_finiteDimLaw_ae_provider Ω P W hW Z hZ,
    isRnField_ae_positive Ω P W hW Z hZ] with ω hgrid hp
  intro β s r t y hsr hrt ζ hd Q hQ
  let k := kmgForwardKernel (Z ω) β s r t hsr hrt ζ hd y
  have : SigmaFinite ζ.1 := sigmaFinite_of_mem_icm_union_zero (Or.inl ζ.2)
  have hPair := hQ.choose_spec.1
  have hgreen (a w : ℝ) : 0 ≤ greenFunction (Z ω) β s a r w hsr :=
    (segment_green_pos (Z ω) β s a r w hsr (hp s a r w β hsr.le)).le
  -- Both factors of the guarded real kernel are measurable and nonnegative.
  have hterminal : Measurable (fun w => terminalSuperposition (Z ω) β r t w hrt ζ.1) :=
    (measurable_segment_green (Z ω) β r t hrt Prod.fst Prod.snd
      measurable_fst measurable_snd).ennreal_ofReal.lintegral_prod_right'
  have hk : Measurable k :=
    (hterminal.ennreal_toReal.mul (measurable_segment_green (Z ω) β s r hsr
      (fun _ => y) id measurable_const measurable_id)).div_const _
  have hkn (w : ℝ) : 0 ≤ k w :=
    div_nonneg (mul_nonneg ENNReal.toReal_nonneg (hgreen y w)) ENNReal.toReal_nonneg
  have hpart : measureToMeasurePartitionFunction (Z ω) β s t (hsr.trans hrt) (Measure.dirac y) ζ.1 =
      terminalSuperposition (Z ω) β s t y (hsr.trans hrt) ζ.1 := by
    simp only [measureToMeasurePartitionFunction, superposition, lintegral_dirac, terminalSuperposition]
  have hden : 0 < (terminalSuperposition (Z ω) β s t y (hsr.trans hrt) ζ.1).toReal :=
    ENNReal.toReal_pos (hd.2 y).1.ne' (hd.2 y).2.ne
  -- Project the three-time grid and evaluate its initial Dirac coordinate.
  have hm : Q.toMeasure.map (fun X => X ⟨r, hsr.le, hrt.le⟩) =
      volume.withDensity (ENNReal.ofReal ∘ k) := by
    apply Measure.ext_of_lintegral
    intro H hH
    simp only [Function.comp_def]
    rw [lintegral_map hH (ContinuousMap.measurable_eval _),
      lintegral_withDensity_eq_lintegral_mul _ hk.ennreal_ofReal hH,
      m2m_single_interior_lintegral (Z ω) β s r t hsr hrt (Measure.dirac y) ζ.1
        hPair Q hgreen (hgrid β s t (hsr.trans hrt) _ _ hPair Q hQ) H hH]
    apply lintegral_congr
    intro w
    congr 1
    simp only [superposition, lintegral_dirac, hpart,
      k, kmgForwardKernel]
    rw [ENNReal.ofReal_div_of_pos hden, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hd.1 w).2.ne, ENNReal.ofReal_toReal (hd.2 y).2.ne,
      mul_comm]
    rfl
  -- The density inherits finite real integral and unit mass from the path probability.
  obtain ⟨hi, hmass⟩ := integrable_integral_eq_one_of_map_density Q
    ⟨r, hsr.le, hrt.le⟩ k hk hkn hm
  exact ⟨hk, hkn, hi, hmass, hm⟩

/-- The backward CDRP kernel in `prop:KMG` is the normalized probability density
at the interior time, obtained from `eq:m2mpoly` with a terminal Dirac mass. -/
theorem kmg_backward_marginal
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (β s r t x : ℝ) (hsr : s < r) (hrt : r < t) (μ : ↥icm)
      (hd : HasFinitePositiveBackwardBoundaryValues (Z ω) β s r t hsr hrt μ) (Q : PathLaw s t),
      (∃ R, IsM2MPolymer (Z ω) β s t (hsr.trans hrt)
        μ.1 (Measure.dirac x) R Q) →
      let k := kmgBackwardKernel (Z ω) β s r t hsr hrt μ hd x
      Measurable k ∧ (∀ w, 0 ≤ k w) ∧ Integrable k volume ∧
        (∫ w, k w) = 1 ∧
        Q.toMeasure.map (fun X => X ⟨r, hsr.le, hrt.le⟩) =
          volume.withDensity (ENNReal.ofReal ∘ k) := by
  filter_upwards [m2mPolymer_finiteDimLaw_ae_provider Ω P W hW Z hZ,
    isRnField_ae_positive Ω P W hW Z hZ] with ω hgrid hp
  intro β s r t x hsr hrt μ hd Q hQ
  let k := kmgBackwardKernel (Z ω) β s r t hsr hrt μ hd x
  have : SigmaFinite μ.1 := sigmaFinite_of_mem_icm_union_zero (Or.inl μ.2)
  have hPair := hQ.choose_spec.1
  have hgreen (a w : ℝ) : 0 ≤ greenFunction (Z ω) β s a r w hsr :=
    (segment_green_pos (Z ω) β s a r w hsr (hp s a r w β hsr.le)).le
  -- The initial superposition and the terminal Green factor are measurable.
  have hinitial : Measurable (fun w => superposition (Z ω) β s r w hsr μ.1) :=
    (measurable_segment_green (Z ω) β s r hsr Prod.snd Prod.fst
      measurable_snd measurable_fst).ennreal_ofReal.lintegral_prod_right'
  have hk : Measurable k :=
    ((measurable_segment_green (Z ω) β r t hrt id (fun _ => x)
      measurable_id measurable_const).mul hinitial.ennreal_toReal).div_const _
  have hkn (w : ℝ) : 0 ≤ k w :=
    div_nonneg (mul_nonneg
      (segment_green_pos (Z ω) β r w t x hrt (hp r w t x β hrt.le)).le
      ENNReal.toReal_nonneg) ENNReal.toReal_nonneg
  have hpart : measureToMeasurePartitionFunction (Z ω) β s t (hsr.trans hrt) μ.1 (Measure.dirac x) =
      superposition (Z ω) β s t x (hsr.trans hrt) μ.1 := by
    simp only [measureToMeasurePartitionFunction, lintegral_dirac]
  have hden : 0 < (superposition (Z ω) β s t x (hsr.trans hrt) μ.1).toReal :=
    ENNReal.toReal_pos (hd.2 x).1.ne' (hd.2 x).2.ne
  -- Project the same three-time grid and evaluate the terminal Dirac coordinate.
  have hm : Q.toMeasure.map (fun X => X ⟨r, hsr.le, hrt.le⟩) =
      volume.withDensity (ENNReal.ofReal ∘ k) := by
    apply Measure.ext_of_lintegral
    intro H hH
    simp only [Function.comp_def]
    rw [lintegral_map hH (ContinuousMap.measurable_eval _),
      lintegral_withDensity_eq_lintegral_mul _ hk.ennreal_ofReal hH,
      m2m_single_interior_lintegral (Z ω) β s r t hsr hrt μ.1 (Measure.dirac x)
        hPair Q hgreen (hgrid β s t (hsr.trans hrt) _ _ hPair Q hQ) H hH]
    apply lintegral_congr
    intro w
    congr 1
    simp only [terminalSuperposition, lintegral_dirac,
      hpart, k, kmgBackwardKernel]
    rw [ENNReal.ofReal_div_of_pos hden, ENNReal.ofReal_mul
      (segment_green_pos (Z ω) β r w t x hrt (hp r w t x β hrt.le)).le,
      ENNReal.ofReal_toReal (hd.1 w).2.ne, ENNReal.ofReal_toReal (hd.2 x).2.ne,
      mul_comm]
    rfl
  -- Normalization also supplies the explicitly required real integrability.
  obtain ⟨hi, hmass⟩ := integrable_integral_eq_one_of_map_density Q
    ⟨r, hsr.le, hrt.le⟩ k hk hkn hm
  exact ⟨hk, hkn, hi, hmass, hm⟩

end GreensCDRP
