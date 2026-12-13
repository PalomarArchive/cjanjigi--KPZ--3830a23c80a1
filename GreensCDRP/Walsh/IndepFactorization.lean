module

public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Independence.Basic
import GreensCDRP.Noise.SigmaBasic
import Mathlib.Probability.Independence.Integration

/-! Run 044, hint probe for F3b: a proof of the interface statement from the W1 interface
(staged with `sorry` bodies), in module form with the seven options. -/

public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory

theorem lintegral_enorm_mul_sq_eq_of_indep {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : ∀ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)), Measurable (W f)) (s : ℝ) (hm : m ≤ mΩ)
    (hind : Indep m (noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s)) P) (ξ : Ω → ℝ)
    (hξ : Measurable[m] ξ) (H : Ω × (ℝ × ℝ) → ℝ)
    (hH : Measurable[MeasurableSpace.prod (noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s))
      inferInstance] H) :
    ∫⁻ q, ‖ξ q.1 * H q‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ))) =
      (∫⁻ ω, ‖ξ ω‖ₑ ^ 2 ∂P) * ∫⁻ q, ‖H q‖ₑ ^ 2 ∂(P.prod (volume : Measure (ℝ × ℝ))) := by
  have hn : noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s) ≤ mΩ :=
    noiseSigma_le P W hW _ _ _
  have hHm : Measurable H :=
    hH.mono (sup_le_sup (MeasurableSpace.comap_mono hn) le_rfl) le_rfl
  have hξm : Measurable ξ := hξ.mono hm le_rfl
  have hH2 : Measurable fun q : Ω × (ℝ × ℝ) => ‖H q‖ₑ ^ 2 := hHm.enorm.pow_const 2
  have hξH2 : Measurable fun q : Ω × (ℝ × ℝ) => ‖ξ q.1 * H q‖ₑ ^ 2 :=
    ((hξm.comp measurable_fst).mul hHm).enorm.pow_const 2
  rw [lintegral_prod_symm' _ hξH2, lintegral_prod_symm' _ hH2,
    ← lintegral_const_mul _ hH2.lintegral_prod_left']
  refine lintegral_congr fun q => ?_
  have hg : Measurable fun x : ℝ => ‖x‖ₑ ^ 2 := measurable_enorm.pow_const 2
  have hsec : Measurable[noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s)]
      fun ω => ‖H (ω, q)‖ₑ ^ 2 :=
    hg.comp (hH.comp (@measurable_prodMk_right Ω (ℝ × ℝ)
      (noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s)) _ q))
  have hξ2 : Measurable[m] fun ω => ‖ξ ω‖ₑ ^ 2 := hg.comp hξ
  simp_rw [enorm_mul, mul_pow]
  exact lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hm hn hind
    hξ2 hsec

end GreensCDRP

end
