module

public import KPZHorizon.Frozen.OCY.Mild.YSd
public import KPZHorizon.Frozen.OCY.Chaos.SdChaosTerm

@[expose] public section

open MeasureTheory
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

noncomputable def sdChaosRemainder {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℤ → Ω → C(ℝ, ℝ)) (γ : InverseTemperature)
    (mn : LevelInterval) (xy : OrderedEndpoints)
    {W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ} (I : (l : ℕ) → SdMultipleIntegral P W l)
    (hK : ∀ l, MemLp (sdChaosKernel l mn xy) 2
      (Measure.pi (fun _ : Fin l => sdNoiseMeasure))) (k : ℕ) (ω : Ω) : ℝ :=
  ySd (fun r => B r ω) γ mn xy -
    ∑ l ∈ Finset.range k,
      γ.1 ^ l * (sdChaosTerm P l (I l) mn xy (hK l) : Ω → ℝ) ω

end KPZHorizon

end
