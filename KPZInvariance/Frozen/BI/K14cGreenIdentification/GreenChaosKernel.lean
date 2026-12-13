module

public import GreensCDRP.WalshChaos.RhoKNorm
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace KPZInvariance

noncomputable def greenChaosKernel (n : ℕ) (s : ℝ)
    (T : {a : ℝ // 0 < a}) (x y : ℝ) :
    Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) :=
  GreensCDRP.heat (s + T - s) (x - y) •
    (GreensCDRP.memLp_and_lintegral_normalized_rhoK_sq n s y (s + T) x
      (lt_add_of_pos_right s T.property)).1.toLp
        (fun q => GreensCDRP.rhoK n s y (s + T) x q /
          GreensCDRP.heat (s + T - s) (x - y))

end KPZInvariance

end
