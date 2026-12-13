module

public import GaussianAnalysis.Frozen.BI.A1Mollifier.Covariance
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

open Set

namespace KPZInvariance

noncomputable def covarianceDerivativeSupNorm (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) : ℝ :=
  sSup (Set.range (fun z => |deriv (φ.covariance ε) z|))

end KPZInvariance

end
