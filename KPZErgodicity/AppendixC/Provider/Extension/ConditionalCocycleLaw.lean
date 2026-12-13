module

public import KPZErgodicity.AppendixC.ConditionalJointLaw

/-! The cocycle-coordinate specialization of the joint conditional law in `b419`. -/

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

/-- `b419`: bounded Borel cocycle tests have all the section and response
integrability required by the conditional law. -/
theorem conditional_cocycle_law_integrability
    {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω)
    (P : Measure State) [IsProbabilityMeasure P]
    (S T τ : ℝ) (hST : S ≤ T) (hTτ : T < S + τ)
    (Φ : C(RS S, ℝ) → ℝ) (hΦ : IsBoundedBorelTest Φ) :
    let hτ : 0 ≤ τ := by linarith
    let μ := (sampleProbability M).prod P
    let test := fun z => Φ (thetaS S τ hτ (jointS M S z)).2
    let fresh := fun g : State => fun ω' => Φ (bS M S (shiftSample M τ ω') g)
    let response := fun z : Sample M × State =>
      ∫ ω', ∫ g, fresh g ω' ∂sheKernel M T ⟨S + τ, hTτ.le⟩
        (sols M S ⟨T, hST⟩ z.1 z.2) ∂shiftedProbability M τ
    Integrable test μ ∧ (∀ᵐ z ∂μ,
      (∀ᵐ ω' ∂shiftedProbability M τ, Integrable (fun g => fresh g ω')
        (sheKernel M T ⟨S + τ, hTτ.le⟩ (sols M S ⟨T, hST⟩ z.1 z.2))) ∧
      Integrable (fun ω' => ∫ g, fresh g ω' ∂sheKernel M T ⟨S + τ, hTτ.le⟩
        (sols M S ⟨T, hST⟩ z.1 z.2)) (shiftedProbability M τ)) ∧
    Integrable response μ := by
  -- Apply the joint law to the cocycle-coordinate test, retaining every integral guard.
  have htest : IsBoundedBorelTest (fun p : GammaS S => Φ p.2) :=
    ⟨hΦ.1.comp measurable_snd, hΦ.2.choose, fun p => hΦ.2.choose_spec p.2⟩
  obtain ⟨hi, hs, hr⟩ :=
    conditional_joint_law_integrable M P S T τ hST hTτ (fun p => Φ p.2) htest
  exact ⟨hi, ae_of_all _ (fun z => ⟨ae_of_all _ (hs z).1, (hs z).2⟩), hr⟩

/-- `b419`: the cocycle conditional law under independent initialization,
on the derived full-measure physical-path domain, with all integral guards. -/
theorem conditional_cocycle_law_provider {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (P : Measure State) [IsProbabilityMeasure P]
    (S T τ : ℝ) (hST : S ≤ T) (hTτ : T < S + τ)
    (Φ : C(RS S, ℝ) → ℝ) (hΦ : IsBoundedBorelTest Φ) :
    let hτ : 0 ≤ τ := by linarith
    let μ := (sampleProbability M).prod P
    let test := fun z => Φ (thetaS S τ hτ (jointS M S z)).2
    let fresh := fun g : State => fun ω' => Φ (bS M S (shiftSample M τ ω') g)
    let response := fun z : Sample M × State =>
      ∫ ω', ∫ g, fresh g ω' ∂sheKernel M T ⟨S + τ, hTτ.le⟩
        (sols M S ⟨T, hST⟩ z.1 z.2) ∂shiftedProbability M τ
    Integrable test μ ∧ (∀ᵐ z ∂μ,
      (∀ᵐ ω' ∂shiftedProbability M τ, Integrable (fun g => fresh g ω')
        (sheKernel M T ⟨S + τ, hTτ.le⟩ (sols M S ⟨T, hST⟩ z.1 z.2))) ∧
      Integrable (fun ω' => ∫ g, fresh g ω' ∂sheKernel M T ⟨S + τ, hTτ.le⟩
        (sols M S ⟨T, hST⟩ z.1 z.2)) (shiftedProbability M τ)) ∧
    Integrable response μ ∧ μ[test | history M S T] =ᵐ[μ] response := by
  -- Apply the joint law to the cocycle-coordinate test, retaining every integral guard.
  have htest : IsBoundedBorelTest (fun p : GammaS S => Φ p.2) :=
    ⟨hΦ.1.comp measurable_snd, hΦ.2.choose, fun p => hΦ.2.choose_spec p.2⟩
  exact conditional_joint_law M P S T τ hST hTτ (fun p => Φ p.2) htest

end KPZErgodicity.AppendixCExtension
