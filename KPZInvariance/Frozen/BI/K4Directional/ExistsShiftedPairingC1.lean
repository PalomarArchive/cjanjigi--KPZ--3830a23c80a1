-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.DirectionalSections

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem exists_shifted_pairing_c1 (ν : StandardWienerLaw) (T : ℝ≥0)
    (L c : C(Icc (0 : ℝ) (T : ℝ), ℝ) → ℝ)
    (hL : Measurable L) (hpos : ∀ X, 0 < L X) (hc : Measurable c)
    (M : ℝ) (hM : ∀ X, |c X| ≤ M) (f : SpatialTestFunction) (x₁ : ℝ)
    (hgood : () ∈ residualPolymerGoodSet ν T (fun X (_ : Unit) => L X) c f x₁) :
    let V := residualPositiveStarts ν T (fun X (_ : Unit) => L X) c 0 ()
    Integrable (fun x => |deriv f.1 x|) ∧
    ∃ Y : ℝ → ℝ, ContDiff ℝ 1 Y ∧ ∀ a : ℝ,
      residualPositiveStarts ν T (fun X (_ : Unit) => L X) c a () = V ∧
      IntegrableOn (fun x => deriv f.1 x * Real.log
        (shiftedPathPartition (referencePathLaw ν T x) L c a).toReal) V ∧
      Y a = -(∫ x in V, deriv f.1 x * Real.log
        (shiftedPathPartition (referencePathLaw ν T x) L c a).toReal) ∧
      (∀ x ∈ V, Integrable (fun X => c X * shiftedPathWeight L c a X /
        (shiftedPathPartition (referencePathLaw ν T x) L c a).toReal)
          (referencePathLaw ν T x)) ∧
      IntegrableOn (fun x => deriv f.1 x *
        (∫ X, c X * shiftedPathWeight L c a X /
          (shiftedPathPartition (referencePathLaw ν T x) L c a).toReal
            ∂referencePathLaw ν T x)) V ∧
      HasDerivAt Y (-(∫ x in V, deriv f.1 x *
        (∫ X, c X * shiftedPathWeight L c a X /
          (shiftedPathPartition (referencePathLaw ν T x) L c a).toReal
            ∂referencePathLaw ν T x))) a ∧
      |deriv Y a| ≤ M * ∫ x, |deriv f.1 x| :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_shifted_pairing_c1_provider ν T L c hL hpos hc M hM f x₁ hgood
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
