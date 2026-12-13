module

public import HermiteSobolev.Measure.Scheffe
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec

/-! # Scheffé convergence in signed variation

For probability densities against a common reference measure, almost everywhere
convergence implies convergence of the full signed variation mass. We identify
signed densities and their variation, then apply Scheffé convergence in integral.
This supplies the density step of `prop:mixing` in `sec:WNsetting`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

namespace HermiteSobolev

private theorem signed_density_eq
    {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    {P : ProbabilityMeasure Ω} {f : Ω → ℝ}
    (hf : Integrable f ρ) (hn : 0 ≤ᵐ[ρ] f)
    (hP : (P : Measure Ω) = ρ.withDensity (fun x => ENNReal.ofReal (f x))) :
    (P : Measure Ω).toSignedMeasure = ρ.withDensityᵥ f := by
  ext A hA
  rw [Measure.toSignedMeasure_apply_measurable hA, measureReal_def, hP,
    withDensity_apply _ hA, withDensityᵥ_apply hf hA,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (ae_restrict_of_ae hn),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (ae_restrict_of_ae hn))]

/-- Almost everywhere convergence of probability densities gives full signed
variation convergence, as used in `prop:mixing` of `sec:WNsetting`. -/
theorem _root_.MeasureTheory.tendsto_totalVariation_of_density
    {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) (P : ℕ → ProbabilityMeasure Ω) (Q : ProbabilityMeasure Ω)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ n, Integrable (f n) ρ) (hg : Integrable g ρ)
    (hfn : ∀ n, 0 ≤ᵐ[ρ] f n) (hgn : 0 ≤ᵐ[ρ] g)
    (hP : ∀ n, (P n : Measure Ω) =
      ρ.withDensity (fun x => ENNReal.ofReal (f n x)))
    (hQ : (Q : Measure Ω) =
      ρ.withDensity (fun x => ENNReal.ofReal (g x)))
    (hlim : ∀ᵐ x ∂ρ, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n =>
      (((P n : Measure Ω).toSignedMeasure -
        (Q : Measure Ω).toSignedMeasure).totalVariation Set.univ))
      atTop (𝓝 0) := by
  -- Evaluating the signed density on the whole space gives mass one.
  have hmass_one (W : ProbabilityMeasure Ω) {p : Ω → ℝ}
      (hp : Integrable p ρ) (hn : 0 ≤ᵐ[ρ] p)
      (hd : (W : Measure Ω) = ρ.withDensity (fun x => ENNReal.ofReal (p x))) :
      (∫ x, p x ∂ρ) = 1 := by
    have h := congrArg (fun v : SignedMeasure Ω => v Set.univ)
      (signed_density_eq hp hn hd)
    rw [Measure.toSignedMeasure_apply_measurable MeasurableSet.univ,
      measureReal_def, measure_univ, ENNReal.toReal_one,
      withDensityᵥ_apply hp MeasurableSet.univ, Measure.restrict_univ] at h
    exact h.symm
  have hmass : Tendsto (fun n => ∫ x, f n x ∂ρ) atTop (𝓝 (∫ x, g x ∂ρ)) := by
    simpa only [hmass_one Q hg hgn hQ,
      fun n => hmass_one (P n) (hf n) (hfn n) (hP n)] using
      (tendsto_const_nhds (x := (1 : ℝ)))
  -- Scheffé gives convergence of integrated absolute differences.
  have hscheffe := MeasureTheory.tendsto_integral_abs_sub ρ f g hf hg hfn hgn hlim hmass
  -- The variation of a signed density is the measure with its norm density.
  have hvariation (n : ℕ) :
      (((P n : Measure Ω).toSignedMeasure -
        (Q : Measure Ω).toSignedMeasure).totalVariation Set.univ) =
      ENNReal.ofReal (∫ x, |f n x - g x| ∂ρ) := by
    rw [signed_density_eq (hf n) (hfn n) (hP n), signed_density_eq hg hgn hQ,
      ← withDensityᵥ_sub' (hf n) hg, SignedMeasure.totalVariation_eq_variation,
      Measure.variation_withDensityᵥ (f := fun x => f n x - g x) ((hf n).sub hg),
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simpa only [Real.norm_eq_abs] using
      (ofReal_integral_norm_eq_lintegral_enorm (f := fun x => f n x - g x)
        ((hf n).sub hg)).symm
  -- Continuity of ofReal transfers the real integral limit to variation mass.
  simp_rw [hvariation]
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hscheffe.2

end HermiteSobolev
