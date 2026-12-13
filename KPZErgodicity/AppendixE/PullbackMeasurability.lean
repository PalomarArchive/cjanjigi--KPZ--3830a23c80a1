module

public import KPZErgodicity.Frozen.AppendixE.CocyclePushforward
public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBasePastField

/-! Pullback laws and their finite-slab measurability in `def-mu`. -/

@[expose] public section

namespace KPZErgodicity.AppendixE

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

variable {Ω X : Type*} [mΩ : MeasurableSpace Ω]
variable [MetricSpace X] [MeasurableSpace X]
variable {𝔓 : Measure Ω} {B : WhiteNoiseBase 𝔓}

/-- The inverse-shift pushforward of the initial law in `def-mu`. -/
noncomputable def Cocycle.pullbackLaw (D : Cocycle (X := X) B) (P : ProbabilityMeasure X)
    (t : ℝ≥0) (ω : Ω) : ProbabilityMeasure X :=
  D.pushforward t (B.theta (-(t : ℝ)) ω) P

/-- The inverse-shift cocycle reads precisely the finite past slab in `def-mu`. -/
theorem pullback_phi_measurable (D : Cocycle (X := X) B) (t : ℝ≥0) :
    Measurable[(B.slab (-(t : ℝ)) 0).prod inferInstance]
      (fun z : Ω × X => D.phi t (B.theta (-(t : ℝ)) z.1) z.2) := by
  have hs : Measurable[B.slab (-(t : ℝ)) 0, B.slab 0 (t : ℝ)]
      (B.theta (-(t : ℝ))) := by
    apply measurable_iff_comap_le.mpr
    rw [B.slab_shift]
    simp only [zero_add, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero]
    exact le_rfl
  exact (D.phi_measurable t).comp ((hs.comp measurable_fst).prodMk measurable_snd)

/-- Evaluation of the pullback law is measurable on its finite slab (`def-mu`). -/
theorem pullback_eval_measurable (D : Cocycle (X := X) B)
    (P : ProbabilityMeasure X) (t : ℝ≥0) (A : Set X) (hA : MeasurableSet A) :
    Measurable[B.slab (-(t : ℝ)) 0]
      (fun ω => (D.pushforward t (B.theta (-(t : ℝ)) ω) P : Measure X) A) := by
  have hf := pullback_phi_measurable D t
  have hi : Measurable[B.slab (-(t : ℝ)) 0]
      (fun ω => ∫⁻ x, A.indicator (fun _ => (1 : ℝ≥0∞))
        (D.phi t (B.theta (-(t : ℝ)) ω) x) ∂(P : Measure X)) := by
    have hI : Measurable[(B.slab (-(t : ℝ)) 0).prod inferInstance]
        (fun z : Ω × X => A.indicator (fun _ => (1 : ℝ≥0∞))
          (D.phi t (B.theta (-(t : ℝ)) z.1) z.2)) :=
      (measurable_one.indicator hA).comp hf
    exact @Measurable.lintegral_prod_right' Ω X (B.slab (-(t : ℝ)) 0)
      inferInstance (P : Measure X) inferInstance _ hI
  have heq (ω : Ω) :
      (D.pushforward t (B.theta (-(t : ℝ)) ω) P : Measure X) A =
        ∫⁻ x, A.indicator (fun _ => (1 : ℝ≥0∞))
          (D.phi t (B.theta (-(t : ℝ)) ω) x) ∂(P : Measure X) := by
    have hsection : Measurable (D.phi t (B.theta (-(t : ℝ)) ω)) :=
      hf.comp measurable_prodMk_left
    rw [Cocycle.pushforward, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply hsection hA]
    simpa only [← indicator_comp_right, Function.comp_def, Pi.one_def] using
      (lintegral_indicator_one (μ := (P : Measure X)) (hsection hA)).symm
  simpa only [← heq] using hi

/-- The probability-valued pullback law is measurable on its finite past slab (`def-mu`). -/
theorem measurable_pullbackLaw (D : Cocycle (X := X) B) (P : ProbabilityMeasure X)
    (t : ℝ≥0) : Measurable[B.slab (-(t : ℝ)) 0] (D.pullbackLaw P t) := by
  apply Measurable.subtype_mk
  exact Measure.measurable_of_measurable_coe _ (pullback_eval_measurable D P t)

end KPZErgodicity.AppendixE
