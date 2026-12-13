module

public import KPZHorizon.OCY.ChaosCompositionSum

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

/-- H `IgammaL2bd`, KH-E39: the chaos variance bound. -/
theorem sdChaosTerm_variance_bound_provider :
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
  ChaosBound.term_variance_bound_impl

end KPZHorizon

end
