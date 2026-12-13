-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Cancellation.Error

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

theorem fourPath_preMeeting_product_bounds (T : ℝ≥0) (hT : 0 < T)
    (φ : GaussianAnalysis.RealMollifier) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : {a : ℝ // 0 < a}, ε.1 ≤ 1 →
      ∃ D : PathLaws.SmoothFeynmanKacData (Fin 4),
        (∀ y, D.potential y = fourPathPotential φ ε y) ∧
        (∀ y, D.terminalLog y = fourPathTerminalLog φ ε y) ∧
        ∀ ν : StandardWienerLaw,
          let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)
          ∃ hProfile : ∀ q : Iic T, ∀ y : EuclideanSpace ℝ (Fin 4),
            0 < PathLaws.feynmanKac μ D q.1 y ∧ PathLaws.feynmanKac μ D q.1 y ≠ ∞,
          ∀ x : EuclideanSpace ℝ (Fin 4),
            let Q := PathLaws.feynmanKacTilt μ D T ⟨x, hProfile ⟨T, le_rfl⟩ x⟩
            ∃ U : (Fin 4 → C(ℝ≥0, ℝ)) → C(Iic T, EuclideanSpace ℝ (Fin 4)),
              (∀ w, ∀ v : Iic T, U w v = fourPathLogDrift μ D
                ⟨T - v.1, hProfile ⟨T - v.1, by
                  change T - v.1 ≤ T
                  exact tsub_le_self⟩⟩ (x + PathLaws.brownianVectorEval v.1 w)) ∧
              let pair := fun (j : Fin 2) w =>
                (fourReferencePaths T x w (fourPathPair j 0), fourReferencePaths T x w (fourPathPair j 1))
              let σ := fun j w => supportEntryStop φ ε (pair j w)
              let τ := fun j w => firstMeetingStop (pair j w)
              let r : {f : ℝ → ℝ // ContDiff ℝ 2 f} :=
                ⟨φ.covariancePrimitive ε, (φ.covariancePrimitive_properties_provider ε).2.1.of_le (by simp)⟩
              let A := fun j w => PathLaws.stoppedDriftFunctional r (fourPathDifference x w j)
                (fourPathDriftDifference (U w) j) (σ j w)
                ⟨τ j w, supportEntryStop_le_firstMeetingStop φ ε (pair j w)⟩
              ∃ M : Fin 2 → (Fin 4 → C(ℝ≥0, ℝ)) → ℝ,
                IsProbabilityMeasure Q ∧
                (∀ᵐ w ∂Q, ∀ j, preMeetingJ φ ε (pair j w) = A j w + M j w) ∧
                (∀ j, MemLp (A j) 2 Q ∧ MemLp (M j) 2 Q ∧
                  Integrable (fun w => (A j w) ^ 2) Q ∧
                  Integrable (fun w => (M j w) ^ 2) Q ∧
                  Integrable (fun w => (preMeetingOccupation φ ε 2 (pair j w)).toReal) Q ∧
                  (∫ w, (M j w) ^ 2 ∂Q) =
                    2 * ∫ w, (preMeetingOccupation φ ε 2 (pair j w)).toReal ∂Q ∧
                  (∫ w, (A j w) ^ 2 ∂Q) ≤ C * Real.exp (C * ∑ i, |x i|) * ε.1 ^ 2 ∧
                  (∫ w, (M j w) ^ 2 ∂Q) ≤ C * Real.exp (C * ∑ i, |x i|)) ∧
                Integrable (fun w => M 0 w * M 1 w) Q ∧ (∫ w, M 0 w * M 1 w ∂Q) = 0 ∧
                Integrable (fun w => A 0 w * A 1 w) Q ∧
                |∫ w, A 0 w * A 1 w ∂Q| ≤ C * Real.exp (C * ∑ i, |x i|) * ε.1 ^ 2 ∧
                Integrable (fun w => A 0 w * M 1 w) Q ∧
                |∫ w, A 0 w * M 1 w ∂Q| ≤ C * Real.exp (C * ∑ i, |x i|) * ε.1 ∧
                Integrable (fun w => M 0 w * A 1 w) Q ∧
                |∫ w, M 0 w * A 1 w ∂Q| ≤ C * Real.exp (C * ∑ i, |x i|) * ε.1 :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.fourPath_preMeeting_product_bounds_provider T hT φ
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
