module

public import GreensCDRP.Polymer.Provider.M2MTotalVariationVagueConvergence

public import GreensCDRP.Convergence.ICMPolynomialGaussianBound
import Mathlib.Tactic

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- `thm:polyreg(ii)`. ICM convergence and vague convergence of the boundary variation imply both path-law variation limits. -/
theorem m2mPolymer_totalVariation_tendsto_of_icm_tendsto_of_formalTV_tendstoVaguely_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P,
      letI : TopologicalSpace ↥icm := TopologicalSpace.induced
        (fun μ : ↥icm => (⟨μ.1, Or.inl μ.2⟩ : ↥(icm ∪ {0}))) icmTopology
      ∀ (μn : ℕ → ↥icm) (μ : ↥icm), Tendsto μn atTop (𝓝 μ) →
      letI : IsFiniteMeasureOnCompacts μ.1 := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl μ.2)
      TendstoVaguely (fun n =>
        letI : IsFiniteMeasureOnCompacts (μn n).1 :=
          isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl (μn n).2)
        formalTV (μn n).1 μ.1) 0 →
      ∀ (s t β : ℝ) (h : s < t),
      ∀ (x y : ℝ) (backward_n forward_n : ℕ → PathLaw s t)
        (backward forward : PathLaw s t),
        (∀ n : ℕ, ∃ Q, IsM2MPolymer (Z ω) β s t h (μn n).1 (Measure.dirac x) Q (backward_n n)) →
        (∃ Q, IsM2MPolymer (Z ω) β s t h μ.1 (Measure.dirac x) Q backward) →
        (∀ n : ℕ, ∃ Q, IsM2MPolymer (Z ω) β s t h (Measure.dirac y) (μn n).1 Q (forward_n n)) →
        (∃ Q, IsM2MPolymer (Z ω) β s t h (Measure.dirac y) μ.1 Q forward) →
        Tendsto (fun n =>
          let difference := (backward_n n).toMeasure.toSignedMeasure - backward.toMeasure.toSignedMeasure
          difference.totalVariation univ) atTop (𝓝 0) ∧
        Tendsto (fun n =>
          let difference := (forward_n n).toMeasure.toSignedMeasure - forward.toMeasure.toSignedMeasure
          difference.totalVariation univ) atTop (𝓝 0) := by
  -- Use the common good event from strict TV convergence.
  filter_upwards [m2mPolymer_totalVariation_tendsto_of_formalTV_tendstoVaguely_ae_provider
    Ω P W hW Z hZ] with ω hTV
  let : TopologicalSpace ↥icm := TopologicalSpace.induced
    (fun μ : ↥icm => (⟨μ.1, Or.inl μ.2⟩ : ↥(icm ∪ {0}))) icmTopology
  intro μn μ hμ
  let : IsFiniteMeasureOnCompacts μ.1 :=
    isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl μ.2)
  intro hvariation s t β h
  -- Choose one positive exponent strictly below the time-gap threshold.
  have hthreshold : 0 < 1 / (2 * (t - s)) := by positivity
  obtain ⟨a, ha, halt⟩ := exists_between hthreshold
  have hmom := iSup_lintegral_polynomial_gauss_lt_top_of_tendsto_icm
    μn μ hμ 4 a (by norm_num) ha
  -- Put the same sequence in both boundary slots of the strict TV result.
  exact hTV s t β h μn μn μ μ ⟨a, halt, hmom, hmom⟩ hvariation hvariation

end GreensCDRP
end
