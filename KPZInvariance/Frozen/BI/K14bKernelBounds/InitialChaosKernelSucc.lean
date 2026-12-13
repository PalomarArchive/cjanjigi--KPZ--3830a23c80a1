-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Chaos.KernelBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology BigOperators

universe u v

namespace KPZInvariance

theorem initialChaosKernel_succ (n : ℕ) (s : ℝ) (T : {a : ℝ // 0 < a})
    (x : ℝ) (b : ℝ → ℝ) (r z : Fin (n + 1) → ℝ)
    (hr : r ∈ chronologicalTimeRegion (n + 1) s (s + T))
    (hb : Integrable (fun y =>
      GreensCDRP.rhoK (n + 1) s y (s + T) x (fun i => (r i, z i)) * b y)
      (volume : Measure ℝ)) :
    ∃ hheat : Integrable (fun y => GreensCDRP.heat (r 0 - s) (z 0 - y) * b y)
      (volume : Measure ℝ),
    initialChaosKernel (n + 1) s T x b r z hb =
      initialHeatAverage ⟨r 0 - s, sub_pos.mpr (hr.2 0).1⟩ b (z 0) hheat *
        ∏ i : Fin (n + 1),
          GreensCDRP.heat
            (Fin.snoc (α := fun _ => ℝ) r (s + T) i.succ - r i)
            (Fin.snoc (α := fun _ => ℝ) z x i.succ - z i) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.initialChaosKernel_succ_provider n s T x b r z hr hb
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
