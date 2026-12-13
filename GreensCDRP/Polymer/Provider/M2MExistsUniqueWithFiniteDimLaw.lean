module

public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.ICMM
public import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
public import GreensCDRP.Frozen.Assumptions.PathHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.TendstoVaguely
public import GreensCDRP.Frozen.Assumptions.FormalTV
public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Polymer.PathLaw
public import GreensCDRP.Topology.ICM.Basic
public import PathLaws.Frozen.Assumptions.PathCentering
public import PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import GaussianAnalysis.Probability.GaussianAbsoluteMoments
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Data.Fin.Tuple.Basic
public import GreensCDRP.Frozen.Polymer.IsP2PPolymer
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import GreensCDRP.Frozen.Polymer.M2MFiniteDimLaw
import GreensCDRP.Polymer.Provider.M2MExistsUnique
import GreensCDRP.Polymer.Provider.M2MFiniteDimMarginal

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- In `prop:m2mbasic(i)`, one endpoint mixture has the characterization,
uniqueness and every endpoint-inclusive finite-dimensional marginal. -/
theorem existsUnique_m2mPolymer_with_finiteDimLaw_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (β s t : ℝ) (h : s < t) (μ ζ : Measure ℝ)
      (hPair : (μ, ζ) ∈ icmm 4) (Q : ℝ → ℝ → PathLaw s t),
      (∀ y x : ℝ, IsP2PPolymer (Z ω) β s y t x h (Q y x)) → ∃ M : PathLaw s t,
        IsM2MPolymer (Z ω) β s t h μ ζ Q M ∧ (∀ M' : PathLaw s t,
          IsM2MPolymer (Z ω) β s t h μ ζ Q M' → M' = M) ∧
        ∀ (k : ℕ) (τ : Fin (k + 2) → ↥(Icc s t)) (hτ : StrictMono τ)
          (hs : (τ 0).1 = s) (ht : (τ (Fin.last (k + 1))).1 = t), ∃ hdenPos hdenFinite hpartitionField hstep,
            M.toMeasure.map (fun X i => X (τ i)) =
              m2mFiniteDimLaw (Z ω) β s t h μ ζ hPair τ hτ hs ht
                hdenPos hdenFinite hpartitionField hstep := by
  -- Intersect the environment events before choosing any parameters.
  have hExists := existsUnique_m2mPolymer_ae_provider Ω P W hW Z hZ
  have hMarginal := m2mPolymer_finiteDimLaw_ae_provider Ω P W hW Z hZ
  filter_upwards [hExists, hMarginal] with ω hExistsω hMarginalω
  intro β s t h μ ζ hPair Q hQ
  -- Keep the unique characterized mixture as the common witness.
  obtain ⟨M, hM, hUnique⟩ := hExistsω β s t h μ ζ hPair Q hQ
  refine ⟨M, hM, hUnique, ?_⟩
  -- Apply every endpoint-inclusive marginal to this same mixture.
  exact hMarginalω β s t h μ ζ hPair M ⟨Q, hM⟩

end GreensCDRP
