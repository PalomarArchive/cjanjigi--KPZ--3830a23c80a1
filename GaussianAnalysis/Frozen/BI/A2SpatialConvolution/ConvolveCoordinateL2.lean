module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.Rescale
public import GaussianAnalysis.Frozen.BI.A2SpatialConvolution.ProductL2Translation
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

noncomputable section

open MeasureTheory

namespace GaussianAnalysis.RealMollifier

def convolveCoordinateL2 {S : Type*} [MeasurableSpace S] (μ : Measure S) [SigmaFinite μ] (φ : RealMollifier) (n : ℕ) (ε : {a : ℝ // 0 < a}) (i : Fin n)
    (f : Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ)))) :
    Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ))) :=
  ∫ v : ℝ, φ.rescale ε v • productL2Translation μ n (Pi.single i v) f

end GaussianAnalysis.RealMollifier

end
