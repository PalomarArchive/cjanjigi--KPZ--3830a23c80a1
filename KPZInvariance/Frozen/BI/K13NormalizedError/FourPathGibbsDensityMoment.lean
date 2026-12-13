-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.ErrorAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

theorem fourPath_gibbs_density_moment (T : ℝ≥0) (hT : 0 < T)
    (φ : GaussianAnalysis.RealMollifier) (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, ε.1 ≤ 1 →
      ∃ D : PathLaws.SmoothFeynmanKacData (Fin 4),
        (∀ y, D.potential y = fourPathPotential φ ε y) ∧
        (∀ y, D.terminalLog y = fourPathTerminalLog φ ε y) ∧
        ∀ (ν : StandardWienerLaw) (x : EuclideanSpace ℝ (Fin 4)),
          let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)
          let H := PathLaws.feynmanKac μ D T x
          Integrable (PathLaws.feynmanKacWeight D T x) μ ∧
          ∃ hH : 0 < H ∧ H ≠ ∞,
            let ρ := fourPathGibbsDensity μ D T ⟨x, hH⟩
            let Q := PathLaws.feynmanKacTilt μ D T ⟨x, hH⟩
            1 ≤ H.toReal ∧ IsProbabilityMeasure Q ∧
            Integrable ρ μ ∧ (∫ w, ρ w ∂μ) = 1 ∧
            MemLp ρ (ENNReal.ofReal p) μ ∧
            eLpNorm ρ (ENNReal.ofReal p) μ ≤
              ENNReal.ofReal (C * Real.exp (2 * ∑ i, |x i|)) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.fourPath_gibbs_density_moment_provider T hT φ p hp
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
