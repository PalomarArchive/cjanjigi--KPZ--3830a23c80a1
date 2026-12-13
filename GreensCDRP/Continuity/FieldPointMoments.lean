module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
import GreensCDRP.WalshChaos.ChaosSumMoment
import GreensCDRP.Chaos.Positivity.NegativeMoment

/-! # CDRP point moments for the normalized field -/

@[expose] public section

namespace GreensCDRP
open MeasureTheory Set
open scoped ENNReal
universe u

/-- D3, using `lem:mombd`: positive and reciprocal point moments are uniform on
bounded time and temperature windows, independently of the spatial endpoints. -/
theorem rnField_point_moments_le (Ω : Type u) [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ T B q : ℝ, 1 ≤ T → 1 ≤ B → 0 < q →
      ∃ C : ℝ≥0∞, C < ∞ ∧
        ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Icc (-T) T →
          t ∈ Icc (-T) T → β ∈ Icc (-B) B →
          let f := fun ω => normalizedGreen (Z ω) β s y t x h
          (∫⁻ ω, ENNReal.ofReal (abs (f ω) ^ q) ∂P) ≤ C ∧
          (∫⁻ ω, ENNReal.ofReal ((f ω)⁻¹ ^ q) ∂P) ≤ C := by
  intro T B q hT hB hq
  -- Choose both chaos bounds before the endpoints.
  obtain ⟨A, hA, hpos⟩ := exists_chaos_sum_abs_moment_bound (Ω := Ω) q hq
  obtain ⟨D, _, hneg⟩ := normalized_chaos_uniform_negative_moment.{u}
    q B (2 * T) hq (by linarith) (by linarith)
  let C : ℝ≥0∞ := 1 + ENNReal.ofReal (A * Real.exp (A * B ^ 4 * (2 * T))) +
    ENNReal.ofReal D
  have hCp : ENNReal.ofReal (A * Real.exp (A * B ^ 4 * (2 * T))) ≤ C := by
    exact (le_add_of_nonneg_left zero_le).trans (le_add_of_nonneg_right zero_le)
  have hCn : ENNReal.ofReal D ≤ C := le_add_of_nonneg_left zero_le
  have hC1 : (1 : ℝ≥0∞) ≤ C := by
    exact (le_add_of_nonneg_right zero_le).trans
      (le_add_of_nonneg_right zero_le)
  refine ⟨C, by simp [C], ?_⟩
  intro s y t x β h hs ht hβ
  dsimp only
  obtain ⟨_, I, hI, hpt⟩ := hZ
  rcases h.lt_or_eq with hst | hst
  · -- Transfer the strict-duration chaos estimates through the modification equality.
    obtain ⟨V, hV, heq⟩ := (hpt s y t x β h).1 hst
    have hdur : t - s ≤ 2 * T := by linarith [hs.1, ht.2]
    have hn := hneg Ω P W hW I hI s y t x β V h hdur
      (abs_le.mpr hβ) hV
    have hp := hpos P W hW I hI s y t x β V h hV
    have hβ4 : β ^ 4 ≤ B ^ 4 := by
      calc β ^ 4 = |β| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
           _ ≤ B ^ 4 := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hβ) 4
    have hexp : A * Real.exp (A * β ^ 4 * (t - s)) ≤
        A * Real.exp (A * B ^ 4 * (2 * T)) := by
      apply mul_le_mul_of_nonneg_left _ hA.le
      apply Real.exp_le_exp.mpr
      exact mul_le_mul (mul_le_mul_of_nonneg_left hβ4 hA.le) hdur
        (sub_nonneg.mpr h) (by positivity)
    constructor
    · calc
        _ = ∫⁻ ω, ENNReal.ofReal |1 + V ω| ^ q ∂P := by
          apply lintegral_congr_ae
          filter_upwards [heq] with ω hω
          simp only [normalizedGreen, hω,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
        _ ≤ _ := hp
        _ ≤ _ := (ENNReal.ofReal_le_ofReal hexp).trans hCp
    · calc
        _ = ∫⁻ ω, ENNReal.ofReal (1 + V ω) ^ (-q) ∂P := by
          apply lintegral_congr_ae
          filter_upwards [heq, hn.1] with ω hω hωpos
          simp only [normalizedGreen, hω, ← Real.rpow_neg_eq_inv_rpow]
          exact (ENNReal.ofReal_rpow_of_pos hωpos).symm
        _ ≤ _ := hn.2.1
        _ ≤ _ := hCn
  · -- At zero duration the modification has value one almost surely.
    have heq := (hpt s y t x β h).2.1 hst
    have hp : (∫⁻ ω, ENNReal.ofReal
        (abs (normalizedGreen (Z ω) β s y t x h) ^ q) ∂P) = 1 := by
      calc
        _ = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := by
          apply lintegral_congr_ae
          filter_upwards [heq] with ω hω
          simp only [normalizedGreen, hω, abs_one, Real.one_rpow, ENNReal.ofReal_one]
        _ = 1 := by simp
    have hn : (∫⁻ ω, ENNReal.ofReal
        ((normalizedGreen (Z ω) β s y t x h)⁻¹ ^ q) ∂P) = 1 := by
      calc
        _ = ∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P := by
          apply lintegral_congr_ae
          filter_upwards [heq] with ω hω
          simp only [normalizedGreen, hω, inv_one, Real.one_rpow, ENNReal.ofReal_one]
        _ = 1 := by simp
    exact ⟨hp.le.trans hC1, hn.le.trans hC1⟩

end GreensCDRP
end
