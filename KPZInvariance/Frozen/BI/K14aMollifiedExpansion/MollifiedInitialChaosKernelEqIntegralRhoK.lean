-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Chaos.MollifiedExpansionAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

universe u v

namespace KPZInvariance

theorem mollifiedInitialChaosKernel_eq_integral_rhoK
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (n : ℕ) (s : ℝ) (T : {a : ℝ // 0 < a}) (x : ℝ)
    (b : ℝ → ℝ) (r z : Fin n → ℝ)
    (hb : ∀ u : Fin n → ℝ, Integrable (fun y =>
      GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, u i)) * b y))
    (hc : Integrable (fun u : Fin n → ℝ =>
      initialChaosKernel n s T x b r u (hb u) * ∏ i, φ.rescale ε (u i - z i))) :
    (∀ u : Fin n → ℝ, Integrable (fun y =>
      GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, u i)) * b y)) ∧
    Integrable (fun u : Fin n → ℝ =>
      (∫ y, GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, u i)) * b y) *
        ∏ i, φ.rescale ε (u i - z i)) ∧
    mollifiedInitialChaosKernel φ ε n s T x b r z hb hc =
      ∫ u : Fin n → ℝ,
        (∫ y, GreensCDRP.rhoK n s y (s + T) x (fun i => (r i, u i)) * b y) *
          ∏ i, φ.rescale ε (u i - z i) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.mollifiedInitialChaosKernel_eq_integral_rhoK_provider φ ε n s T x b r z hb hc
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
