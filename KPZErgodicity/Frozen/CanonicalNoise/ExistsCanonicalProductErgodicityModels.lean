-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.SatisfiesProbabilitySpaceHypotheses
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBaseNoiseField
public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBaseIsMixingOn
import KPZErgodicity.CanonicalNoise.Provider.ExistsCanonicalProductErgodicityModels

@[expose] public section

open MeasureTheory ProbabilityTheory HermiteSobolev Filter
open scoped Topology NNReal ENNReal

namespace KPZErgodicity

theorem exists_canonical_product_ergodicity_models
    (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (μ : CanonicalMeasure ι) (W : L2 → HDual → ℝ)
    (G : Symmetry → HDual ≃L[ℝ] HDual)
    (hW : HermiteSobolev.IsWhiteNoise μ.val W)
    (hrecall : ∀ (f : H) (φ : HDual), W (ι.val f) φ = evaluation f φ)
    (hG : ∀ q, (G q).toContinuousLinearMap = dualSymmetry R q)
    {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] [PolishSpace Ξ] (Q : Measure Ξ) [IsProbabilityMeasure Q] :
    let P₀ := μ.val.prod Q
    letI : MeasurableSpace (HDual × Ξ) :=
      inferInstanceAs (MeasurableSpace (NullMeasurableSpace (HDual × Ξ) P₀))
    let P : Measure (HDual × Ξ) := P₀.completion
    let Wp : GreensCDRP.SpaceTimeNoise (HDual × Ξ) := fun f ω => W f ω.1
    IsProbabilityMeasure P ∧ P.IsComplete ∧
    SatisfiesProbabilitySpaceHypotheses (Ω := HDual × Ξ) P Wp U
      (fun q => (G q).toHomeomorph.prodCongr (Homeomorph.refl Ξ)) ∧
    ∃ (M : AppendixCExtension.SHEModel (HDual × Ξ)) (B : AppendixE.WhiteNoiseBase P),
      M.topology = (inferInstance : TopologicalSpace (HDual × Ξ)) ∧
      M.probability = P ∧ M.noise = Wp ∧
      (∀ (u : ℝ) (ω : HDual × Ξ), M.noiseShift u ω = (G (.shift u 0) ω.1, ω.2)) ∧
      (∀ (u : ℝ) (ω : HDual × Ξ), B.theta u ω = (G (.shift u 0) ω.1, ω.2)) ∧
      (∀ (a b : EReal) (hab : a < b),
        B.slab a b = GreensCDRP.noiseSigma P Wp a b hab) ∧
      (∀ a b : EReal, ¬ a < b → B.slab a b = GreensCDRP.nullSigmaAlgebra P) ∧
      B.noiseField = HermiteSobolev.noiseSigma P Wp ∧
      B.is_mixing_on ⟨B.noiseField, B.slab_le ⊥ ⊤⟩ :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZErgodicity.exists_canonical_product_ergodicity_models_provider ι U R μ W G hW hrecall hG Q
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZErgodicity

end
-- FROZEN_ANCHOR_SUFFIX_END
