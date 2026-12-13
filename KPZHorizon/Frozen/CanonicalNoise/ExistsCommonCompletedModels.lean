-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.SatisfiesProbabilitySpaceHypotheses
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBaseNoiseField
public import KPZErgodicity.Frozen.AppendixE.WhiteNoiseBaseIsMixingOn
public import KPZErgodicity.Frozen.AppendixB.GeneratorsPreserve
public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZHorizon.Frozen.FiniteLaw.IsNu
public import KPZHorizon.Frozen.QueueChain.IsStandardDriverLaw
public import Mathlib.Probability.HasLaw
import KPZHorizon.CanonicalNoise.Provider.ExistsCommonCompletedModels

@[expose] public section

open MeasureTheory ProbabilityTheory HermiteSobolev PathLaws PathLaws.Queues
open scoped NNReal

namespace KPZHorizon

theorem exists_common_completed_models :
    ∃ (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
      (μ : CanonicalMeasure ι) (W : L2 → HDual → ℝ)
      (G : Symmetry → HDual ≃L[ℝ] HDual) (Q : Measure (ℕ → C(ℝ, ℝ))),
      HermiteSobolev.IsWhiteNoise μ.val W ∧
      (∀ (f : H) (φ : HDual), W (ι.val f) φ = evaluation f φ) ∧
      (∀ q, (G q).toContinuousLinearMap = dualSymmetry R q) ∧
      IsProbabilityMeasure Q ∧
      iIndepFun (fun n (b : ℕ → C(ℝ, ℝ)) => b n) Q ∧
      (∀ n : ℕ, IsTwoSidedBrownianReal (fun b : ℕ → C(ℝ, ℝ) => b n) Q) ∧
      (∀ (d : ℕ) (v : Fin d → Plane),
        ∃ T : KPZErgodicity.AppendixB.LatticeAction d (HDual × (ℕ → C(ℝ, ℝ))),
          (∀ (k : KPZErgodicity.AppendixB.Lattice d) (ω : HDual × (ℕ → C(ℝ, ℝ))),
            T.shift k ω =
              (G (.shift (∑ i : Fin d, (k i : ℝ) * (v i).1)
                (∑ i : Fin d, (k i : ℝ) * (v i).2)) ω.1, ω.2)) ∧
          KPZErgodicity.AppendixB.generators_preserve (μ.val.prod Q) T) ∧
      (letI : MeasurableSpace HDual := completedSigma μ.val
       let P := completedMeasure μ.val
       ∃ (M : KPZErgodicity.AppendixCExtension.SHEModel HDual)
         (B : KPZErgodicity.AppendixE.WhiteNoiseBase P),
         M.topology = (inferInstance : TopologicalSpace HDual) ∧
         M.probability = P ∧ M.noise = W ∧
         (∀ (u : ℝ) (ω : HDual), M.noiseShift u ω = G (.shift u 0) ω) ∧
         (∀ (u : ℝ) (ω : HDual), B.theta u ω = G (.shift u 0) ω) ∧
         (∀ (a b : EReal) (hab : a < b),
           B.slab a b = GreensCDRP.noiseSigma P W a b hab) ∧
         (∀ a b : EReal, ¬ a < b → B.slab a b = GreensCDRP.nullSigmaAlgebra P) ∧
         B.noiseField = completedSigma μ.val ∧
         B.is_mixing_on ⟨B.noiseField, B.slab_le ⊥ ⊤⟩ ∧
         (∀ t : ℝ≥0, 0 < t → Ergodic (B.theta (t : ℝ)) P)) ∧
      (let P₀ := μ.val.prod Q
       letI : MeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) :=
         inferInstanceAs (MeasurableSpace
           (NullMeasurableSpace (HDual × (ℕ → C(ℝ, ℝ))) P₀))
       let P : Measure (HDual × (ℕ → C(ℝ, ℝ))) := P₀.completion
       let Wp : GreensCDRP.SpaceTimeNoise (HDual × (ℕ → C(ℝ, ℝ))) := fun f ω => W f ω.1
       IsProbabilityMeasure P ∧ P.IsComplete ∧
       SatisfiesProbabilitySpaceHypotheses (Ω := HDual × (ℕ → C(ℝ, ℝ))) P Wp U
         (fun q => (G q).toHomeomorph.prodCongr (Homeomorph.refl (ℕ → C(ℝ, ℝ)))) ∧
       GreensCDRP.IsWhiteNoise P Wp ∧
       (∀ s : ℝ, GreensCDRP.IsNoiseCompatible P Wp s (GreensCDRP.noiseFiltration P Wp s)) ∧
       ∃ (Z : GreensCDRP.NormalizedGreenField (HDual × (ℕ → C(ℝ, ℝ))))
         (M : KPZErgodicity.AppendixCExtension.SHEModel (HDual × (ℕ → C(ℝ, ℝ))))
         (B : KPZErgodicity.AppendixE.WhiteNoiseBase P) (S : KPZInvariance.Setting P),
         GreensCDRP.IsNormalizedGreenField P Wp Z ∧
         M.topology = (inferInstance : TopologicalSpace (HDual × (ℕ → C(ℝ, ℝ)))) ∧
         M.probability = P ∧ M.noise = Wp ∧ M.green = Z ∧
         (∀ (u : ℝ) (ω : HDual × (ℕ → C(ℝ, ℝ))),
           M.noiseShift u ω = (G (.shift u 0) ω.1, ω.2)) ∧
         (∀ (u : ℝ) (ω : HDual × (ℕ → C(ℝ, ℝ))),
           B.theta u ω = (G (.shift u 0) ω.1, ω.2)) ∧
         (∀ (a b : EReal) (hab : a < b),
           B.slab a b = GreensCDRP.noiseSigma P Wp a b hab) ∧
         (∀ a b : EReal, ¬ a < b → B.slab a b = GreensCDRP.nullSigmaAlgebra P) ∧
         B.noiseField = HermiteSobolev.noiseSigma P Wp ∧
         B.is_mixing_on ⟨B.noiseField, B.slab_le ⊥ ⊤⟩ ∧
         S.W = Wp ∧ S.B = (fun ω => ω.2 0) ∧
         ∀ (n : ℕ) (lam : OrderedDrifts n) (a : ℝ),
           ∃ (B : HDual × (ℕ → C(ℝ, ℝ)) → PinnedPath)
             (Y : HDual × (ℕ → C(ℝ, ℝ)) → Fin n → PinnedPath)
             (D : HDual × (ℕ → C(ℝ, ℝ)) → ZeroSlopeDriver),
             Measurable B ∧ Measurable Y ∧ Measurable D ∧
             is_two_sided_brownian_with_drift (fun ω => (B ω).1) P 1 a ∧
             is_nu lam (Measure.map Y P) ∧ HasLaw Y (Measure.map Y P) P ∧
             IndepFun B Y P ∧ IsTwoSidedBrownianReal (fun ω => (D ω).1.1) P ∧
             IndepFun D Y P ∧ is_standard_driver_law (Measure.map D P) ∧
             (∀ i : Fin n,
               is_two_sided_brownian_with_drift (fun ω => (Y ω i).1) P 1 (lam.1 i) ∧
               IndepFun B (fun ω => Y ω i) P) ∧
             IndepFun (fun ω => (B ω, Y ω, D ω))
               (fun ω : HDual × (ℕ → C(ℝ, ℝ)) => ω.1) P) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.exists_common_completed_models_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
