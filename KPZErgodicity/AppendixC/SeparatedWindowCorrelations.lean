module

public import KPZErgodicity.AppendixC.WindowCorrelationIdentities
public import KPZErgodicity.AppendixC.ConditionalJointLaw
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import GreensCDRP.Noise.SigmaBasic

/-! Conditional-law identities for strictly separated and touching windows in `pr:bfP3(b)`. -/

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For strictly separated windows, the correlation equals the earlier observation
times the transition average of the fresh observation (`pr:bfP3(b)`). -/
theorem separated_window_identity_strict
    (M : SHEModel Ω) (P : Measure State) [IsProbabilityMeasure P]
    (Q : Measure Gamma) (hQ : IsExtension M P Q)
    (S T τ : ℝ) (hST : S ≤ T) (hTτ : T < S + τ)
    (a b : GammaS S → ℝ)
    (ha : IsBoundedBorelTest a) (hb : IsBoundedBorelTest b)
    (haHist : Measurable[history M S T] (fun z => a (jointS M S z))) :
    let ψ := fun g : State =>
      ∫ ω, b (jointS M S (ω, g)) ∂sampleProbability M
    let response := fun z : Sample M × State =>
      a (jointS M S z) *
        ∫ g, ψ g
          ∂sheKernel M T ⟨S + τ, hTτ.le⟩
            (sols M S ⟨T, hST⟩ z.1 z.2)
    (∀ g, Integrable
      (fun ω => b (jointS M S (ω, g))) (sampleProbability M)) ∧
    (∀ z : Sample M × State,
      Integrable ψ
        (sheKernel M T ⟨S + τ, hTτ.le⟩
          (sols M S ⟨T, hST⟩ z.1 z.2))) ∧
    Integrable response ((sampleProbability M).prod P) ∧
    Integrable
      (fun p => a (restrictS S p) *
        b (restrictS S (theta τ p))) Q ∧
    (∫ p, a (restrictS S p) *
      b (restrictS S (theta τ p)) ∂Q) =
      ∫ z, response z ∂(sampleProbability M).prod P := by
  let := (sample_probability_provider M).2.1
  have hτ : 0 ≤ τ := by linarith only [hST, hTτ]
  let μ := (sampleProbability M).prod P
  let A := fun z : Sample M × State => a (jointS M S z)
  let test := fun z : Sample M × State => b (thetaS S τ hτ (jointS M S z))
  let R := fun z : Sample M × State =>
    ∫ ω', ∫ g, b (jointS M S (shiftSample M τ ω', g))
      ∂sheKernel M T ⟨S + τ, hTτ.le⟩ (sols M S ⟨T, hST⟩ z.1 z.2)
      ∂shiftedProbability M τ
  -- The restriction law is applied after shifting the entire pair.
  obtain ⟨hQint, hprodint, hpull⟩ :=
    window_correlation_pullback M P Q hQ S τ hτ a b ha hb
  obtain ⟨hsections, hkernel, hresponse⟩ :=
    window_response_integrable M P S T (S + τ) hST hTτ.le a b ha hb
  -- Apply the joint conditional law to the future bounded test.
  obtain ⟨htest, _, _, hcond⟩ :=
    conditional_joint_law M P S T τ hST hTτ b hb
  have hhistory : history M S T ≤ (inferInstance : MeasurableSpace (Sample M × State)) := by
    apply (history_le_sample_earlyField M S T).trans
    apply (MeasurableSpace.comap_mono ?_).trans
      (show Measurable (fun z : Sample M × State => (z.1.1, z.2)) from
        (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd).comap_le
    exact sup_le ((MeasurableSpace.comap_mono
      (GreensCDRP.noiseSigma_le M.probability M.noise M.whiteNoise.1 _ _ _)).trans
      measurable_fst.comap_le) measurable_snd.comap_le
  -- Pull the earlier, history-measurable factor outside conditional expectation.
  have hmul : μ[A * test | history M S T] =ᵐ[μ]
      A * μ[test | history M S T] :=
    condExp_mul_of_stronglyMeasurable_left haHist.stronglyMeasurable hprodint htest
  have hcalc : (∫ z, A z * test z ∂μ) = ∫ z, A z * R z ∂μ := by
    change (∫ z, (A * test) z ∂μ) = _
    rw [← integral_condExp hhistory (f := A * test)]
    apply integral_congr_ae
    filter_upwards [hmul, hcond] with z hz hc
    exact hz.trans (congrArg (fun r : ℝ => A z * r) hc)
  -- Fixed-shift preservation and Fubini turn the response into the kernel mean.
  have hR (z : Sample M × State) : R z =
      ∫ g, (∫ ω, b (jointS M S (ω, g)) ∂sampleProbability M)
        ∂sheKernel M T ⟨S + τ, hTτ.le⟩ (sols M S ⟨T, hST⟩ z.1 z.2) := by
    let := sheKernel_probability M T ⟨S + τ, hTτ.le⟩
      (sols M S ⟨T, hST⟩ z.1 z.2)
    exact (window_average_swap M S τ b hb _).2.2.2.2
  refine ⟨hsections, fun z => hkernel _, hresponse, hQint, hpull.trans ?_⟩
  exact hcalc.trans (integral_congr_ae (Eventually.of_forall
    (fun z => congrArg (fun r : ℝ => A z * r) (hR z))))

/-- Separated-window correlations are given by the transition average of a fresh
observation, including the touching endpoint (`pr:bfP3(b)`). -/
theorem separated_window_identity
    (M : SHEModel Ω) (P : Measure State) [IsProbabilityMeasure P]
    (Q : Measure Gamma) (hQ : IsExtension M P Q)
    (S T τ : ℝ) (hST : S ≤ T) (hTτ : T ≤ S + τ)
    (a b : GammaS S → ℝ)
    (ha : IsBoundedBorelTest a) (hb : IsBoundedBorelTest b)
    (haHist :
      Measurable[history M S T] (fun z => a (jointS M S z))) :
    let ψ := fun g : State =>
      ∫ ω, b (jointS M S (ω, g)) ∂sampleProbability M
    let response := fun z : Sample M × State =>
      a (jointS M S z) *
        ∫ g, ψ g
          ∂sheKernel M T ⟨S + τ, hTτ⟩
            (sols M S ⟨T, hST⟩ z.1 z.2)
    (∀ g, Integrable
      (fun ω => b (jointS M S (ω, g))) (sampleProbability M)) ∧
    (∀ z : Sample M × State,
      Integrable ψ
        (sheKernel M T ⟨S + τ, hTτ⟩
          (sols M S ⟨T, hST⟩ z.1 z.2))) ∧
    Integrable response ((sampleProbability M).prod P) ∧
    Integrable
      (fun p => a (restrictS S p) *
        b (restrictS S (theta τ p))) Q ∧
    (∫ p, a (restrictS S p) *
      b (restrictS S (theta τ p)) ∂Q) =
      ∫ z, response z ∂(sampleProbability M).prod P := by
  by_cases hstrict : T < S + τ
  · exact separated_window_identity_strict
      M P Q hQ S T τ hST hstrict a b ha hb haHist
  · have hEq : T = S + τ := le_antisymm hTτ (le_of_not_gt hstrict)
    subst T
    have hτ : 0 ≤ τ := by linarith only [hST]
    dsimp only
    obtain ⟨hsections, hkernel, hresponse⟩ :=
      window_response_integrable M P S (S + τ) (S + τ) hST le_rfl a b ha hb
    obtain ⟨_, hQint, _, heq⟩ :=
      window_endpoint_identity M P Q hQ S τ hτ a b ha hb haHist
    refine ⟨hsections, fun z => hkernel _, hresponse, hQint, heq.trans ?_⟩
    apply integral_congr_ae
    filter_upwards [] with z
    rw [sheKernel_initial,
      integral_dirac' _ _ (window_average_bounded M S b hb).2.1.stronglyMeasurable]

end KPZErgodicity.AppendixCExtension
