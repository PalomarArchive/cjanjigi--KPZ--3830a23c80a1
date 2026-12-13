module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
import GreensCDRP.GaussianAdapters.RnFieldPointwise
import Mathlib.Topology.Bases

/-!
# Run 080 intake: adp_R2

Calibration: a complete proof of the interface, with no message at the same module path (complete once its predecessors' calibrations land). Module `GreensCDRP.GaussianAdapters.RnFieldIndistinguishability`.

Origin: Run 077 (drafting), audited in Run 080 (group ADP-U)
-/

public section
namespace GreensCDRP.GaussianAdapters

open MeasureTheory TopologicalSpace

theorem isRnField_indistinguishable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (Z₁ Z₂ : Ω → C(↥GreensCDRP.timeOrderedQuadruples × ℝ, ℝ))
    (hZ₁ : GreensCDRP.IsNormalizedGreenField P W Z₁) (hZ₂ : GreensCDRP.IsNormalizedGreenField P W Z₂) :
    ∀ᵐ ω ∂P, Z₁ ω = Z₂ ω := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense
    (↥GreensCDRP.timeOrderedQuadruples × ℝ)
  have hD : ∀ᵐ ω ∂P, ∀ p ∈ D, Z₁ ω p = Z₂ ω p :=
    (ae_ball_iff hDc).2 fun p _ => isRnField_eval_ae_eq P W Z₁ Z₂ hZ₁ hZ₂ p
  filter_upwards [hD] with ω hω
  exact DFunLike.ext' ((Z₁ ω).continuous.ext_on hDd (Z₂ ω).continuous hω)

end GreensCDRP.GaussianAdapters
end
