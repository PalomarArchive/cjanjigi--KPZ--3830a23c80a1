module

public import KPZHorizon.Frozen.OCY.Chaos.SdMultipleIntegral
public import KPZHorizon.Frozen.OCY.Chaos.SdChaosKernel

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

noncomputable def sdChaosTerm {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (k : ℕ) {W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ}
    (I : SdMultipleIntegral P W k)
    (mn : LevelInterval) (xy : OrderedEndpoints)
    (hK : MemLp (sdChaosKernel k mn xy) 2
      (Measure.pi (fun _ : Fin k => sdNoiseMeasure))) : Lp ℝ 2 P :=
  I.1 (hK.toLp (sdChaosKernel k mn xy))

end KPZHorizon

end
