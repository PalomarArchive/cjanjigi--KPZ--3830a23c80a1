module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.Rescale
public import GaussianAnalysis.Frozen.BI.A2SpatialConvolution.RealL2Translation
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section

open MeasureTheory

namespace GaussianAnalysis.RealMollifier

def convolveL2 (φ : RealMollifier) (ε : {a : ℝ // 0 < a})
    (f : Lp ℝ 2 (volume : Measure ℝ)) : Lp ℝ 2 (volume : Measure ℝ) :=
  ∫ v : ℝ, φ.rescale ε v • realL2Translation v f

end GaussianAnalysis.RealMollifier

end
