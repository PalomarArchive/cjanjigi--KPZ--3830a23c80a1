module

public import GreensCDRP.Frozen.Assumptions.HeatKernel

@[expose] public section

namespace GreensCDRP

noncomputable def rhoK (k : ℕ) (s y t x : ℝ) (p : Fin k → ℝ × ℝ) : ℝ :=
  let q : Fin (k + 2) → ℝ × ℝ := Fin.cons (s, y) (Fin.snoc p (t, x))
  ∏ i : Fin (k + 1),
    heat ((q i.succ).1 - (q (Fin.castSucc i)).1) ((q i.succ).2 - (q (Fin.castSucc i)).2)

end GreensCDRP

end
