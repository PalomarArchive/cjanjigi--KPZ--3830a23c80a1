module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import PathLaws.Frozen.KH.PoissonSimplex.OrderedSimplex
public import PathLaws.Frozen.KH.PoissonSimplex.Gap
public import KPZHorizon.Frozen.OCY.PoissonProduct.LevelSimplex
public import KPZHorizon.Frozen.OCY.PoissonProduct.LevelGap

@[expose] public section


namespace KPZHorizon

noncomputable def poissonG (k : ℕ) (m n : ℤ) (x y : ℝ)
    (nv : levelSimplex k m n) (yv : PathLaws.Simplex.orderedSimplex k x y) : ℝ :=
  Real.exp (-2 * (y - x)) * (2 : ℝ) ^ (2 * (n - m).toNat) /
      Real.pi ^ (((k + 1 : ℕ) : ℝ) / 2) *
    ∏ i : Fin (k + 1),
      PathLaws.Simplex.gap k x y yv i ^ (2 * levelGap k m n nv i) /
        (((2 * levelGap k m n nv i).factorial : ℝ) *
          Real.sqrt (max (levelGap k m n nv i) 1 : ℕ))

end KPZHorizon

end
