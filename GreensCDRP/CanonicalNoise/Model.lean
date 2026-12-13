module

public import GreensCDRP.CanonicalNoise.Identification
public import HermiteSobolev.Space.ProbabilitySpaceModel
public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.MildSolutions.Provider.NoiseFiltrationCompatible
public import GreensCDRP.Setting.Provider.RnFieldRegular

/-!
# The completed canonical CDRP model

The Hermite–Sobolev model supplies completed white noise and probability-space
hypotheses. Its natural filtrations and a regular normalized Green field then
supply the CDRP setting (S7, `lem:cov`, `prop:cov`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory HermiteSobolev

namespace GreensCDRP

/-- The completed canonical model carries the CDRP white noise, its compatible
filtrations at every starting time, and a normalized Green field
(CDRP S7, lem:cov, prop:cov; sec:prob-space, sec:WNsetting). -/
theorem exists_completed_cdrp_model_aux :
    ∃ (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
      (μ : CanonicalMeasure ι) (W : L2 → HDual → ℝ)
      (G : Symmetry → HDual ≃L[ℝ] HDual),
      HermiteSobolev.IsWhiteNoise μ.val W ∧
      (∀ (f : H) (φ : HDual), W (ι.val f) φ = evaluation f φ) ∧
      (∀ q, (G q).toContinuousLinearMap = dualSymmetry R q) ∧
      (∀ g ∈ symmetryGroup (fun q => (G q).toHomeomorph),
        MeasurePreserving g μ.val μ.val) ∧
      (letI : MeasurableSpace HDual := completedSigma μ.val
       let P := completedMeasure μ.val
       HermiteSobolev.noiseSigma P W = completedSigma μ.val ∧
       SatisfiesProbabilitySpaceHypotheses P W U (fun q => (G q).toHomeomorph) ∧
       IsProbabilityMeasure P ∧ P.IsComplete ∧ IsWhiteNoise P W ∧
       (∀ s : ℝ, IsNoiseCompatible P W s (noiseFiltration P W s)) ∧
       ∃ Z : NormalizedGreenField HDual, IsNormalizedGreenField P W Z) := by
  -- Choose the common canonical witnesses once, retaining their Borel properties.
  obtain ⟨ι, U, R, μ, W, G, hW, hrecall, hG, hpres, hmodel⟩ :=
    HermiteSobolev.exists_probability_space_model_provider
  refine ⟨ι, U, R, μ, W, G, hW, hrecall, hG, hpres, ?_⟩
  let : MeasurableSpace HDual := completedSigma μ.val
  let P := completedMeasure μ.val
  -- Extract probability, completeness and white noise on the completed space.
  obtain ⟨hsigma, hhyp⟩ := hmodel
  have hP : IsProbabilityMeasure P := hhyp.2.2.2.1
  have hcomplete : P.IsComplete := hhyp.2.2.1
  have hw : IsWhiteNoise P W :=
    (hermiteSobolev_isWhiteNoise_iff_aux P W).mp hhyp.2.2.2.2.1
  let : IsProbabilityMeasure P := hP
  -- Apply the accepted natural-filtration compatibility and Green-field existence.
  have hfiltration : ∀ s : ℝ, IsNoiseCompatible P W s (noiseFiltration P W s) :=
    Provider.isNoiseCompatible_noiseFiltration HDual P W hw
  obtain ⟨Z, hZ, _⟩ := Provider.exists_regular_normalizedGreenField HDual P W hw
  exact ⟨hsigma, hhyp, hP, hcomplete, hw, hfiltration, Z, hZ⟩

end GreensCDRP

end
