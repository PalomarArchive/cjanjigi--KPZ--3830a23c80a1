-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZHorizon.Frozen.FiniteLaw.IsMu
public import KPZHorizon.Frozen.FiniteLaw.OrderedDrifts
public import KPZHorizon.Frozen.FiniteLawContinuity.ValidParameterIndices
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Cadlag
public import Mathlib.Topology.Order.LiminfLimsup
public import PathLaws.Frozen.KH.Queues.PinnedPath
public import PathLaws.Frozen.KH.Queues.PinnedPathCoeFun
public import PathLaws.Frozen.KH.Queues.PositiveTemperature
public import PathLaws.Frozen.KH.WholeLineProducts.BundleProfiles
import KPZHorizon.FiniteLawContinuityLimit

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues
universe u

namespace KPZHorizon

theorem mu_weak_continuity {k : ℕ} (β : PositiveTemperature) (lam : OrderedDrifts k)
    (βN : ℕ → ℝ) (lamN : ℕ → Fin k → ℝ)
    (hβ : Tendsto βN atTop (𝓝 β.1))
    (hlam : ∀ i : Fin k, Tendsto (fun N => lamN N i) atTop (𝓝 (lam.1 i)))
    (μN : ValidParameterIndices βN lamN → ProbabilityMeasure (Fin k → PinnedPath))
    (μ : ProbabilityMeasure (Fin k → PinnedPath))
    (hμN : ∀ N : ValidParameterIndices βN lamN,
      is_mu ⟨βN N.1, N.2.1⟩ ⟨lamN N.1, N.2.2⟩ (μN N))
    (hμ : is_mu β lam μ) :
    (∀ᶠ N in atTop, 0 < βN N ∧ StrictMono (lamN N)) ∧
      Tendsto (fun N => (μN N).map
        (fun Y => PathLaws.WholeLine.bundleProfiles (fun i => (Y i).1)))
        (Filter.comap (Subtype.val : ValidParameterIndices βN lamN → ℕ) atTop)
        (𝓝 (μ.map (fun Y => PathLaws.WholeLine.bundleProfiles (fun i => (Y i).1)))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.mu_weak_continuity_provider β lam βN lamN hβ hlam μN μ hμN hμ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
