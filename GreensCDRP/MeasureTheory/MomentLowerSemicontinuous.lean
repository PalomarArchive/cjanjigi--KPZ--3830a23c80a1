module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Run 071 item mom_M4b: lower semicontinuity of the shifted moment

Shifted moments of every real order are lower semicontinuous and measurable on L².

Origin: Run 071 (drafting), audited in Run 074 (intake audit IMb), with the unused hypothesis 0 < p dropped (audit IMb, F1)
-/

open MeasureTheory
open scoped ENNReal

public section

namespace GreensCDRP

/-- Shifted moments of every real order are lower semicontinuous on L2, including infinite moments. -/
theorem lowerSemicontinuous_lintegral_abs_const_add_rpow_L2 {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (c p : ℝ) :
    LowerSemicontinuous (fun v : Lp ℝ 2 P =>
      ∫⁻ ω, ENNReal.ofReal |c + v ω| ^ p ∂P) ∧
    @Measurable (Lp ℝ 2 P) ENNReal (borel (Lp ℝ 2 P)) inferInstance
      (fun v => ∫⁻ ω, ENNReal.ofReal |c + v ω| ^ p ∂P) := by
  have hφ : Continuous (fun x : ℝ => ENNReal.ofReal |c + x| ^ p) :=
    ENNReal.continuous_rpow_const.comp
      (ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id).abs)
  have hlsc : LowerSemicontinuous (fun v : Lp ℝ 2 P =>
      ∫⁻ ω, ENNReal.ofReal |c + v ω| ^ p ∂P) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro a
    refine IsSeqClosed.isClosed ?_
    intro v w hv hlim
    obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
    have hmeas : ∀ i, AEMeasurable (fun ω => ENNReal.ofReal |c + v (ns i) ω| ^ p) P :=
      fun i => hφ.measurable.comp_aemeasurable
        (Lp.aestronglyMeasurable (v (ns i))).aemeasurable
    have hlim' : (fun ω => ENNReal.ofReal |c + w ω| ^ p) =ᵐ[P]
        fun ω => Filter.liminf (fun i => ENNReal.ofReal |c + v (ns i) ω| ^ p)
          Filter.atTop := by
      filter_upwards [hae] with ω hω
      exact (((hφ.tendsto (w ω)).comp hω).liminf_eq).symm
    show ∫⁻ ω, ENNReal.ofReal |c + w ω| ^ p ∂P ≤ a
    rw [lintegral_congr_ae hlim']
    exact (lintegral_liminf_le' hmeas).trans
      (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun i => hv (ns i)))
  have hO : @OpensMeasurableSpace (Lp ℝ 2 P) _ (borel (Lp ℝ 2 P)) :=
    @OpensMeasurableSpace.mk (Lp ℝ 2 P) _ (borel (Lp ℝ 2 P)) le_rfl
  exact ⟨hlsc, hlsc.measurable⟩


end GreensCDRP

end
