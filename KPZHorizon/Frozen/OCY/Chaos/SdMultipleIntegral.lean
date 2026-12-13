module

public import GaussianAnalysis.WhiteNoise.Defs
public import GaussianAnalysis.MultipleIntegral.Defs
public import KPZHorizon.Frozen.OCY.Chaos.SdNoiseMeasure

@[expose] public section

open MeasureTheory
open GaussianAnalysis

namespace KPZHorizon

abbrev SdMultipleIntegral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ) (k : ℕ) :=
  {I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => sdNoiseMeasure)) →L[ℝ] Lp ℝ 2 P //
    IsWhiteNoise sdNoiseMeasure P W ∧
      IsOffDiagonalMultipleWienerIntegral sdNoiseMeasure P W k I}

end KPZHorizon

end
