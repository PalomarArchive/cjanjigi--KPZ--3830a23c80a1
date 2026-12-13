module

public import KPZInvariance.Frozen.BI.K14bKernelBounds.InitialChaosKernel
public import GaussianAnalysis.Frozen.BI.A1Mollifier.Rescale
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

namespace KPZInvariance

noncomputable def mollifiedInitialChaosKernel (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (n : ℕ) (s : ℝ) (T : {a : ℝ // 0 < a})
    (x : ℝ) (b : ℝ → ℝ) (r z : Fin n → ℝ)
    (hb : ∀ u : Fin n → ℝ, Integrable (fun y =>
      GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, u i)) * b y)
      (volume : Measure ℝ))
    (_hc : Integrable (fun u : Fin n → ℝ =>
      initialChaosKernel n s T x b r u (hb u) * ∏ i, φ.rescale ε (u i - z i))) : ℝ :=
  ∫ u : Fin n → ℝ,
    initialChaosKernel n s T x b r u (hb u) * ∏ i, φ.rescale ε (u i - z i)

end KPZInvariance

end
