-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.Error

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

theorem fourPath_gibbs_occupation_moments (T : ℝ≥0) (hT : 0 < T)
    (φ : GaussianAnalysis.RealMollifier) (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, ε.1 ≤ 1 →
      ∃ D : PathLaws.SmoothFeynmanKacData (Fin 4),
        (∀ y, D.potential y = fourPathPotential φ ε y) ∧
        (∀ y, D.terminalLog y = fourPathTerminalLog φ ε y) ∧
        ∀ (ν : StandardWienerLaw) (x : EuclideanSpace ℝ (Fin 4)),
          let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)
          ∃ hH : 0 < PathLaws.feynmanKac μ D T x ∧ PathLaws.feynmanKac μ D T x ≠ ∞,
            let Q := PathLaws.feynmanKacTilt μ D T ⟨x, hH⟩
            let pair := fun (j : Fin 2) w =>
              (fourReferencePaths T x w (fourPathPair j 0), fourReferencePaths T x w (fourPathPair j 1))
            IsProbabilityMeasure Q ∧ ∀ j : Fin 2,
              (∀ w, preMeetingOccupation φ ε 1 (pair j w) ≠ ∞ ∧
                preMeetingOccupation φ ε 2 (pair j w) ≠ ∞) ∧
              MemLp (fun w => (preMeetingOccupation φ ε 1 (pair j w)).toReal) (ENNReal.ofReal p) Q ∧
              MemLp (fun w => (preMeetingOccupation φ ε 2 (pair j w)).toReal) (ENNReal.ofReal p) Q ∧
              eLpNorm (fun w => (preMeetingOccupation φ ε 1 (pair j w)).toReal)
                (ENNReal.ofReal p) Q ≤ ENNReal.ofReal (C * Real.exp (C * ∑ i, |x i|) * ε.1) ∧
              eLpNorm (fun w => (preMeetingOccupation φ ε 2 (pair j w)).toReal)
                (ENNReal.ofReal p) Q ≤ ENNReal.ofReal (C * Real.exp (C * ∑ i, |x i|)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.fourPath_gibbs_occupation_moments_provider T hT φ p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
