-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import KPZHorizon.Frozen.OCY.Chaos.SdChaosTerm
public import PathLaws.Frozen.KH.PoissonSimplex.Q
import KPZHorizon.Provider.OCY.Chaos.SdChaosTermVarianceBound

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

theorem sdChaosTerm_variance_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ),
      ∀ (k : ℕ), 1 ≤ k →
      ∀ I : SdMultipleIntegral P W k,
      ∀ (mn : LevelInterval), mn.1.1 < mn.1.2 →
      ∀ (xy : OrderedEndpoints), xy.1.1 < xy.1.2 →
      ∃ hK : MemLp (sdChaosKernel k mn xy) 2
          (Measure.pi (fun _ : Fin k => sdNoiseMeasure)),
        Integrable (fun ω => (sdChaosTerm P k I mn xy hK : Ω → ℝ) ω ^ 2) P ∧
        (∫ ω, (sdChaosTerm P k I mn xy hK : Ω → ℝ) ω ^ 2 ∂P) ≤
          C ^ k * (xy.1.2 - xy.1.1) ^ k *
              PathLaws.Poisson.q (mn.1.2 - mn.1.1) (xy.1.2 - xy.1.1) ^ 2 /
            ((mn.1.2 - mn.1.1 : ℝ) ^ ((k : ℝ) / 2) *
              Real.Gamma (((k : ℝ) + 1) / 2)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZHorizon.sdChaosTerm_variance_bound_provider
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZHorizon

end
-- FROZEN_ANCHOR_SUFFIX_END
