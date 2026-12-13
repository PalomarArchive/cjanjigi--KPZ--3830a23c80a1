-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.Extension.ThetaS
public import KPZErgodicity.Frozen.AppendixC.Extension.ShiftedProbability
public import KPZErgodicity.Frozen.AppendixC.Extension.ShiftSample
public import KPZErgodicity.Frozen.AppendixC.Extension.JointS
public import KPZErgodicity.Frozen.AppendixC.Extension.SheKernel
public import KPZErgodicity.Frozen.AppendixC.Extension.IsBoundedBorelTest
public import KPZErgodicity.Frozen.AppendixC.Extension.History

import KPZErgodicity.AppendixC.Provider.Extension.ConditionalCocycleLaw

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `b419`: the cocycle conditional law under independent initialization,
on the derived full-measure physical-path domain, with all integral guards. -/
theorem conditional_cocycle_law {Ω : Type*} [MeasurableSpace Ω] (M : SHEModel Ω) (P : Measure State) [IsProbabilityMeasure P]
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
    Integrable response μ ∧ μ[test | history M S T] =ᵐ[μ] response :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixCExtension.conditional_cocycle_law_provider M P S T τ hST hTτ Φ hΦ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixCExtension

end
-- FROZEN_ANCHOR_SUFFIX_END
