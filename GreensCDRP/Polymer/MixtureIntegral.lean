module

public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Convergence.PartitionKernel
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-! # Nonnegative tests for the endpoint mixture -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set PathLaws
open scoped ENNReal

/-- The setwise endpoint mixture in `eq:m2mdef` also integrates every nonnegative
measurable path test by the same endpoint mixture. -/
theorem lintegral_isM2MPolymer_provider (z : NormalizedGreenFunction) (β s t : ℝ)
    (h : s < t) (μ ζ : Measure ℝ) (Q : ℝ → ℝ → PathLaw s t) (M : PathLaw s t)
    (hM : IsM2MPolymer z β s t h μ ζ Q M)
    (f : Path s t → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ X, f X ∂(M : Measure (Path s t))) =
      (measureToMeasurePartitionFunction z β s t h μ ζ)⁻¹ *
        ∫⁻ y, ∫⁻ x, ENNReal.ofReal (greenFunction z β s y t x h) *
          (∫⁻ X, f X ∂(Q y x : Measure (Path s t))) ∂ζ ∂μ := by
  let : SigmaFinite ζ := sigmaFinite_of_mem_icm_union_zero (Or.inl hM.1.2.1)
  let K : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (greenFunction z β s p.1 t p.2 h)
  let κ : ℝ × ℝ → Measure (Path s t) := fun p => K p • (Q p.1 p.2 : Measure _)
  -- The setwise measurability and continuous weight give a measurable weighted kernel.
  have hK : Measurable K :=
    ((continuous_heat_mul_rnField_space z s t β h).comp continuous_swap).measurable.ennreal_ofReal
  have hκ : Measurable κ := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    exact hK.mul (hM.2.2.2.2 A hA).1
  -- Identify the characterized law with the normalized bind of this kernel.
  have hmeasure : (M : Measure (Path s t)) =
      (measureToMeasurePartitionFunction z β s t h μ ζ)⁻¹ • (μ.prod ζ).bind κ := by
    ext A hA
    rw [Measure.smul_apply, smul_eq_mul, Measure.bind_apply hA hκ.aemeasurable]
    simp only [κ, Measure.smul_apply, smul_eq_mul]
    rw [lintegral_prod (fun p : ℝ × ℝ => K p * (Q p.1 p.2 : Measure _) A)
      (hK.mul (hM.2.2.2.2 A hA).1).aemeasurable]
    exact (hM.2.2.2.2 A hA).2
  -- Apply the bind integration formula and Tonelli, keeping the endpoint order.
  rw [hmeasure, lintegral_smul_measure, smul_eq_mul,
    Measure.lintegral_bind hκ.aemeasurable hf.aemeasurable]
  simp_rw [κ, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_prod (fun p : ℝ × ℝ =>
    K p * (∫⁻ X, f X ∂(Q p.1 p.2 : Measure _))) (hK.mul
    ((Measure.measurable_lintegral hf).comp
      (Measure.measurable_measure.mpr (fun A hA => (hM.2.2.2.2 A hA).1)))).aemeasurable]

end GreensCDRP

end
