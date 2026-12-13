-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.RhoK
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Exp
import GreensCDRP.Chaos.Provider.MomentBound

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

theorem chaos_moment_bound :
    ∀ p : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ),
        IsWhiteNoise P W →
        ∀ I : (k : ℕ) →
          (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
        (∀ k, IsMultipleWienerIntegral P W k (I k)) →
        ∀ V : ℝ → ℝ → Lp ℝ 2 P,
        (∀ β r : ℝ, 0 ≤ r → HasChaosSeriesSum P I β
          (fun k q => rhoK k 0 0 r 0 q / heat r 0) (V β r)) →
        ∀ (T β : ℝ), 0 ≤ T →
        let w : ℝ → ℝ≥0∞ := fun z =>
          if p = 0 then 1 else if p < 0 ∧ z ≤ 0 then ∞ else ENNReal.ofReal |z| ^ p
        let D : ℝ → ℝ → ℝ≥0∞ := fun H b =>
          ⨆ (r : ℝ) (_hr : r ∈ Set.Icc 0 H), ∫⁻ ω, w (1 + V b r ω) ∂P
        D T β < ∞ ∧ D T β = D (T * β ^ 4) 1 ∧
          (0 < p → D T β ≤ ENNReal.ofReal (C * Real.exp (C * β ^ 4 * T))) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact GreensCDRP.Provider.chaos_moment_bound
-- FROZEN_ANCHOR_PROOF_END

-- FROZEN_ANCHOR_SUFFIX_BEGIN
end GreensCDRP

end
-- FROZEN_ANCHOR_SUFFIX_END

