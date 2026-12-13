-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZErgodicity.Frozen.AppendixC.Extension.IsShiftInvariant
public import KPZErgodicity.Frozen.AppendixC.Extension.IsShiftErgodic

import KPZErgodicity.AppendixC.Provider.Extension.DaPratoZabczykErgodicityCriterion

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `dz-erg100`: the cited Da Prato–Zabczyk criterion; θ_{-t}B is written as θ_t⁻¹(B). -/
theorem da_prato_zabczyk_ergodicity_criterion (Q : Measure Gamma) [IsProbabilityMeasure Q]
    (hQ : is_shift_invariant Q) :
    is_shift_ergodic Q ↔ ∀ A B : Set Gamma, MeasurableSet A → MeasurableSet B →
      (∀ R : ℝ, 0 < R → IntegrableOn
        (fun t : ℝ => (Q (A ∩ theta t ⁻¹' B)).toReal) (Set.Icc 0 R)) ∧
      Tendsto (fun R : ℝ => R⁻¹ * ∫ t in Set.Icc 0 R, (Q (A ∩ theta t ⁻¹' B)).toReal) atTop
        (𝓝 ((Q A).toReal * (Q B).toReal)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.AppendixCExtension.da_prato_zabczyk_ergodicity_criterion_provider Q hQ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity.AppendixCExtension

end
-- FROZEN_ANCHOR_SUFFIX_END
