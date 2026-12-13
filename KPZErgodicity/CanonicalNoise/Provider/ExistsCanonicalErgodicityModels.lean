module

public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.SatisfiesProbabilitySpaceHypotheses
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBaseNoiseField
public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBaseIsMixingOn
public import KPZErgodicity.CanonicalNoise.Model

/-!
Reserved provider for `KPZErgodicity.exists_canonical_ergodicity_models` in
`KPZErgodicity/Frozen/CanonicalNoise/ExistsCanonicalErgodicityModels.lean` (sec:prob-space, S7, S9, sec:WNsetting, app:RDS).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory HermiteSobolev Filter
open scoped Topology NNReal ENNReal

namespace KPZErgodicity

/-- The canonical completed space carries the actual Appendix C and E bases;
the full noise field generates its ambient sigma algebra, and positive time
shifts are ergodic (sec:prob-space, S7, S9, app:RDS). -/
theorem exists_canonical_ergodicity_models_provider
    (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (μ : CanonicalMeasure ι) (W : L2 → HDual → ℝ)
    (G : Symmetry → HDual ≃L[ℝ] HDual)
    (hW : HermiteSobolev.IsWhiteNoise μ.val W)
    (hrecall : ∀ (f : H) (φ : HDual), W (ι.val f) φ = evaluation f φ)
    (hG : ∀ q, (G q).toContinuousLinearMap = dualSymmetry R q) :
    letI : MeasurableSpace HDual := completedSigma μ.val
    let P := completedMeasure μ.val
    IsProbabilityMeasure P ∧ P.IsComplete ∧
    SatisfiesProbabilitySpaceHypotheses P W U (fun q => (G q).toHomeomorph) ∧
    ∃ (M : AppendixCExtension.SHEModel HDual) (B : AppendixE.WhiteNoiseBase P),
      M.topology = (inferInstance : TopologicalSpace HDual) ∧
      M.probability = P ∧ M.noise = W ∧
      (∀ (u : ℝ) (ω : HDual), M.noiseShift u ω = G (.shift u 0) ω) ∧
      (∀ (u : ℝ) (ω : HDual), B.theta u ω = G (.shift u 0) ω) ∧
      (∀ (a b : EReal) (hab : a < b),
        B.slab a b = GreensCDRP.noiseSigma P W a b hab) ∧
      (∀ a b : EReal, ¬ a < b → B.slab a b = GreensCDRP.nullSigmaAlgebra P) ∧
      B.noiseField = HermiteSobolev.noiseSigma P W ∧
      B.is_mixing_on ⟨B.noiseField, B.slab_le ⊥ ⊤⟩ ∧
      B.noiseField = completedSigma μ.val ∧
      (∀ t : ℝ≥0, 0 < t → Ergodic (B.theta (t : ℝ)) P) :=
  exists_canonical_ergodicity_models_aux ι U R μ W G hW hrecall hG

end KPZErgodicity

end
