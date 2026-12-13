module

public import GreensCDRP.MeasureTheory.FormalTVRestriction
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integration against formal total variation

The weighted variation bound used in `prop:m2mbasic(v)` follows from the finite
signed-measure bound on compact intervals and exhaustion of the real line.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set Filter Topology
open scoped ENNReal

private theorem ofReal_abs_integral_sub_le_totalVariation
    (μ ζ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ζ]
    (f : ℝ → ℝ) (hf : ∀ u, 0 ≤ f u) (hμ : Integrable f μ)
    (hζ : Integrable f ζ) :
    ENNReal.ofReal (abs ((∫ u, f u ∂μ) - ∫ u, f u ∂ζ)) ≤
      ∫⁻ u, ENNReal.ofReal (f u) ∂(μ.toSignedMeasure - ζ.toSignedMeasure).totalVariation := by
  have hμ' : μ.toSignedMeasure.Integrable f := by
    simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hμ
  have hζ' : ζ.toSignedMeasure.Integrable f := by
    simpa only [VectorMeasure.Integrable, Measure.variation_toSignedMeasure] using hζ
  -- Apply the signed integral norm bound, then identify the two positive integrals.
  have hbound := VectorMeasure.enorm_integral_le_lintegral_enorm_transpose
    (B := (ContinuousLinearMap.lsmul ℝ ℝ (E := ℝ)).flip)
    (μ := μ.toSignedMeasure - ζ.toSignedMeasure) (f := f)
  rw [VectorMeasure.integral_sub_vectorMeasure hμ' hζ',
    VectorMeasure.integral_toSignedMeasure, VectorMeasure.integral_toSignedMeasure,
    VectorMeasure.variation_transpose_lsmul_flip,
    ← SignedMeasure.totalVariation_eq_variation] at hbound
  simpa only [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hf _)] using hbound

/-- Nonnegative integrable weights satisfy the formal variation bound used in
`prop:m2mbasic(v)`, by the compact exhaustion of Appendix `app:top`. -/
theorem ofReal_abs_integral_sub_le_formalTV_provider
    (μ ζ : Measure ℝ) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ζ]
    (f : ℝ → ℝ) (_hf : Measurable f) (hf₀ : ∀ u, 0 ≤ f u)
    (hμ : Integrable f μ) (hζ : Integrable f ζ) :
    ENNReal.ofReal (abs ((∫ u, f u ∂μ) - ∫ u, f u ∂ζ)) ≤
      ∫⁻ u, ENNReal.ofReal (f u) ∂(formalTV μ ζ) := by
  let E : ℕ → Set ℝ := fun n => Icc (-(n : ℝ)) n
  have hmono : Monotone E := fun _ _ h =>
    Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr h)) (Nat.cast_le.mpr h)
  have hcover : (⋃ n, E n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt (abs x)
    exact mem_iUnion.mpr ⟨n, ⟨(neg_le_neg hn.le).trans (neg_abs_le x),
      (le_abs_self x).trans hn.le⟩⟩
  -- On each compact interval use the finite signed-measure estimate.
  have hcompact (n : ℕ) :
      ENNReal.ofReal (abs ((∫ u in E n, f u ∂μ) - ∫ u in E n, f u ∂ζ)) ≤
        ∫⁻ u in E n, ENNReal.ofReal (f u) ∂(formalTV μ ζ) := by
    let : IsFiniteMeasure (μ.restrict (E n)) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    let : IsFiniteMeasure (ζ.restrict (E n)) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    rw [formalTV_restrict_Icc μ ζ n]
    exact ofReal_abs_integral_sub_le_totalVariation _ _ f hf₀
      hμ.restrict hζ.restrict
  -- Integrability gives convergence of the two compactly restricted integrals.
  have hlim (ν : Measure ℝ) (hν : Integrable f ν) :
      Tendsto (fun n => ∫ u in E n, f u ∂ν) atTop (𝓝 (∫ u, f u ∂ν)) := by
    have hi := tendsto_setIntegral_of_monotone (μ := ν) (f := f) (s := E)
      (fun _ => measurableSet_Icc) hmono hν.integrableOn
    simpa only [hcover, Measure.restrict_univ] using hi
  -- Monotone convergence identifies the limiting nonnegative variation integrals.
  have hright : Tendsto (fun n => ∫⁻ u in E n, ENNReal.ofReal (f u) ∂formalTV μ ζ)
      atTop (𝓝 (∫⁻ u, ENNReal.ofReal (f u) ∂formalTV μ ζ)) := by
    have hs := tendsto_atTop_iSup (fun m n h =>
      lintegral_mono_set (μ := formalTV μ ζ)
        (f := fun u => ENNReal.ofReal (f u)) (hmono h))
    rw [← setLIntegral_iUnion_of_directed _ hmono.directed_le, hcover,
      Measure.restrict_univ] at hs
    exact hs
  exact le_of_tendsto_of_tendsto
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (((hlim μ hμ).sub (hlim ζ hζ)).abs)) hright (Eventually.of_forall hcompact)

end GreensCDRP

end
