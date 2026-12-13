module

public import GreensCDRP.Frozen.Assumptions.EndpointInverseTemperatureHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TimeSpaceBox
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Continuity.Provider.RnHolder
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! # Closed-box modulus control for D3 -/

public section
namespace GreensCDRP
open MeasureTheory Filter
open scoped ENNReal Topology
universe u

/-- The closed-box Hölder seminorm is measurable, as used in D3 and `cor:growth`. -/
theorem measurable_rnField_closed_box_holder
    {Ω : Type u} [MeasurableSpace Ω] (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ))
    (hZ : Measurable Z) (T K B α γ η : ℝ) :
    Measurable (fun ω =>
      endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceBox T K ×ˢ Set.Icc (-B) B)
        (fun q => Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2))) := by
  have hm : Measurable (fun z : C(↥timeOrderedQuadruples × ℝ, ℝ) =>
      endpointInverseTemperatureHolderSeminorm α γ η (timeSpaceBox T K ×ˢ Set.Icc (-B) B)
        (fun q => z (⟨q.1.1, q.2.1.1⟩, q.1.2))) := by
    apply LowerSemicontinuous.measurable
    delta endpointInverseTemperatureHolderSeminorm
    apply lowerSemicontinuous_iSup
    intro q
    apply lowerSemicontinuous_iSup
    intro r
    apply lowerSemicontinuous_iSup
    intro hqr
    exact (ENNReal.continuous_ofReal.comp
      (((continuous_eval_const _).sub (continuous_eval_const _)).abs.div_const _)).lowerSemicontinuous
  exact hm.comp hZ

/-- D3: the closed-box modulus is eventually bounded by the square of the dyadic radius. -/
theorem rnField_eventually_holder_box_le_provider
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : IsNormalizedGreenField P W Z) :
    ∀ T B : ℕ, 2 ≤ T → 2 ≤ B → ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      endpointInverseTemperatureHolderSeminorm (1/30) (1/30) (1/30)
        (timeSpaceBox T ((2 : ℝ)^n) ×ˢ Set.Icc (-(B : ℝ)) B)
        (fun q => Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2)) ≤
          ENNReal.ofReal (((2 : ℝ)^n) ^ (2 : ℕ)) := by
  intro T B hT hB
  -- Apply the closed-box moment estimate at order 140.
  obtain ⟨C, hC, hmom⟩ := Provider.normalizedGreenField_holder_moment_le
    (140 : ℝ) (1/30) (1/30) (1/30) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  let A := C * Real.exp (C * (B : ℝ) ^ (140 : ℝ) * (T : ℝ) ^ ((140 : ℝ) / 4))
  let Y := fun n ω => endpointInverseTemperatureHolderSeminorm (1/30) (1/30) (1/30)
    (timeSpaceBox T ((2 : ℝ)^n) ×ˢ Set.Icc (-(B : ℝ)) B)
    (fun q => Z ω (⟨q.1.1, q.2.1.1⟩, q.1.2))
  have hY : ∀ n, Measurable (Y n) := fun n =>
    measurable_rnField_closed_box_holder Z hZ.1 _ _ _ _ _ _
  have hmoment : ∀ n, ∫⁻ ω, Y n ω ^ (140 : ℝ) ∂P ≤
      ENNReal.ofReal (A * ((2 : ℝ)^n) ^ (140 : ℝ)) := by
    intro n
    exact hmom Ω P W hW Z hZ T ((2 : ℝ)^n) B
      (by exact_mod_cast (show 1 ≤ T by omega)) (one_le_pow₀ (by norm_num))
      (by exact_mod_cast (show 1 ≤ B by omega))
  -- Markov's inequality gives a summable geometric tail.
  have htail : ∀ n, P {ω | ENNReal.ofReal (((2 : ℝ)^n)^2) ≤ Y n ω} ≤
      ENNReal.ofReal (A * (((2 : ℝ)^140)⁻¹)^n) := by
    intro n
    have hk : 0 < (2 : ℝ)^n := by positivity
    have hc : 0 < (((2 : ℝ)^n)^2) ^ (140 : ℝ) := by positivity
    calc
      P {ω | ENNReal.ofReal (((2 : ℝ)^n)^2) ≤ Y n ω}
        ≤ P {ω | ENNReal.ofReal ((((2 : ℝ)^n)^2) ^ (140 : ℝ)) ≤ Y n ω ^ (140 : ℝ)} := by
          apply measure_mono
          intro ω hω
          rw [← ENNReal.ofReal_rpow_of_pos (sq_pos_of_pos hk)]
          exact ENNReal.rpow_le_rpow hω (by norm_num)
      _ ≤ (∫⁻ ω, Y n ω ^ (140 : ℝ) ∂P) /
          ENNReal.ofReal ((((2 : ℝ)^n)^2) ^ (140 : ℝ)) :=
        meas_ge_le_lintegral_div
          (ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (hY n).aemeasurable)
          (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (A * ((2 : ℝ)^n) ^ (140 : ℝ)) /
          ENNReal.ofReal ((((2 : ℝ)^n)^2) ^ (140 : ℝ)) := by
        gcongr
        exact hmoment n
      _ = ENNReal.ofReal (A * (((2 : ℝ)^140)⁻¹)^n) := by
        rw [← ENNReal.ofReal_div_of_pos hc]
        congr 1
        simp only [Real.rpow_ofNat, inv_pow, ← pow_mul]
        rw [show n * 2 * 140 = n * 140 + n * 140 by omega,
          show 140 * n = n * 140 by omega, pow_add]
        field_simp
  -- Borel–Cantelli excludes these exceedances eventually.
  have hsum : Summable (fun n : ℕ => A * (((2 : ℝ)^140)⁻¹)^n) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left A
  have hfin : (∑' n, P {ω | ENNReal.ofReal (((2 : ℝ)^n)^2) ≤ Y n ω}) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum htail)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by dsimp [A]; positivity) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with n hn
  exact le_of_lt (lt_of_not_ge hn)

end GreensCDRP
end
