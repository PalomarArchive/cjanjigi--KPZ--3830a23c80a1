module

public import PathLaws.Frozen.KH.SemiDiscreteKernel.LevelInterval
public import PathLaws.Frozen.KH.SemiDiscreteKernel.OrderedEndpoints
public import KPZHorizon.Frozen.OCY.PoissonProduct.LevelSimplex
public import GaussianAnalysis.Frozen.KH.MultipleIntegralOrderedNorm.OrderedDomain

@[expose] public section

open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

def sdChaosDomain (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints) :
    Set (Fin k → ℤ × ℝ) :=
  {z | (fun i => (z i).1) ∈ levelSimplex k mn.1.1 mn.1.2 ∧
    z ∈ GaussianAnalysis.MultipleIntegral.orderedDomain Prod.snd k ∧
    (∀ i, xy.1.1 < (z i).2 ∧ (z i).2 < xy.1.2)}

end KPZHorizon

end
