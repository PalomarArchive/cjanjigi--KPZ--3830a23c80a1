module

public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Gaussian.IsWhiteNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Setting.GreenFunction
public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import KPZInvariance.CanonicalNoise.Setting

/-!
Reserved provider for `KPZInvariance.exists_completed_invariance_model` in
`KPZInvariance/Frozen/CanonicalNoise/ExistsCompletedInvarianceModel.lean` (sec:prob-space, sec:WNsetting).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory HermiteSobolev

namespace KPZInvariance

/-- The standing invariance setting is inhabited (`sec:prob-space`, `sec:WNsetting`). -/
theorem exists_completed_invariance_model_provider :
    ∃ (ι : Inclusion) (μ : CanonicalMeasure ι) (W : L2 → HDual → ℝ)
      (Q : Measure (ℕ → C(ℝ, ℝ))),
      HermiteSobolev.IsWhiteNoise μ.val W ∧ IsProbabilityMeasure Q ∧
      iIndepFun (fun n (b : ℕ → C(ℝ, ℝ)) => b n) Q ∧
      (∀ n : ℕ, PathLaws.IsTwoSidedBrownianReal
        (fun b : ℕ → C(ℝ, ℝ) => b n) Q) ∧
      (let P₀ := μ.val.prod Q
       letI : MeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) :=
         inferInstanceAs (MeasurableSpace
           (NullMeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) P₀))
       let P : Measure (HDual × (ℕ → C(ℝ, ℝ))) := P₀.completion
       IsProbabilityMeasure P ∧ P.IsComplete ∧
       ∃ S : Setting P,
         S.W = (fun f ω => W f ω.1) ∧ S.B = (fun ω => ω.2 0) ∧
         ∃ Z : GreensCDRP.NormalizedGreenField (HDual × (ℕ → C(ℝ, ℝ))),
           GreensCDRP.IsNormalizedGreenField P S.W Z) :=
  exists_completed_invariance_model_aux

end KPZInvariance

end
