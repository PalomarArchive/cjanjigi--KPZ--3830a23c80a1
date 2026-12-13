module
public import KPZHorizon.Frozen.OCY.Chaos.SdRowInterval

@[expose] public section

open MeasureTheory

namespace KPZHorizon

noncomputable def signedSdRowInterval (r : ℤ) (u : ℝ) : Lp ℝ 2 sdNoiseMeasure :=
  sdRowInterval r 0 u - sdRowInterval r u 0

end KPZHorizon

end
