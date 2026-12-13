module

public import GaussianAnalysis.Frozen.BI.A2SpatialConvolution.ConvolveCoordinateL2
public import Mathlib.Data.List.FinRange

@[expose] public section

noncomputable section

open MeasureTheory

namespace GaussianAnalysis.RealMollifier

def convolveSpatialL2 {S : Type*} [MeasurableSpace S] (μ : Measure S) [SigmaFinite μ] (φ : RealMollifier) (n : ℕ) (ε : {a : ℝ // 0 < a})
    (f : Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ)))) :
    Lp ℝ 2 (μ.prod (volume : Measure (Fin n → ℝ))) :=
  (List.finRange n).foldl (fun g i => φ.convolveCoordinateL2 μ n ε i g) f

end GaussianAnalysis.RealMollifier

end
