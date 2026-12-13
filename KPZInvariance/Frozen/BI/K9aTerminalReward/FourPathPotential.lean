module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.Covariance
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open MeasureTheory
open scoped ContDiff NNReal

namespace KPZInvariance

noncomputable def fourPathPotential (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (y : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j),
    φ.covariance ε (y i - y j)

end KPZInvariance
