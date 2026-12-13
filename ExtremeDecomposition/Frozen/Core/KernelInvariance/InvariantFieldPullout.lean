-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import ExtremeDecomposition.Frozen.Core.Sufficiency.IsBoundedMeasurable
public import ExtremeDecomposition.Frozen.Core.Sufficiency.MarkovKernel
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.KernelActsOnFunction
public import ExtremeDecomposition.Frozen.Core.KernelInvariance.IsQInvariant
import ExtremeDecomposition.Provider.Core.KernelInvariance.InvariantFieldPullout

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

theorem invariantField_pullout {Ω : Type*} [m : MeasurableSpace Ω]
    (Q : @MarkovKernel Ω m) (m₀ : MeasurableSpace Ω) (hm₀ : m₀ ≤ m)
    (hinv : ∀ A : Set Ω, MeasurableSet[m₀] A → @IsQInvariant Ω m Q A)
    (f g : Ω → ℝ) (hf : IsBoundedMeasurable m f) (hg : IsBoundedMeasurable m₀ g) :
    ∃ Qf Qgf : Ω → ℝ, @KernelActsOnFunction Ω m Q f Qf ∧
      @KernelActsOnFunction Ω m Q (fun ω => g ω * f ω) Qgf ∧
      ∀ ω : Ω, Qgf ω = g ω * Qf ω :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact ExtremeDecomposition.invariantField_pullout_provider (m := m) Q m₀ hm₀ hinv f g hf hg
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ExtremeDecomposition

end
-- FROZEN_ANCHOR_SUFFIX_END
