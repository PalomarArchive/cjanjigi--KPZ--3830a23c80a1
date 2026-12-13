module

public import PathLaws.Brownian.Existence.ContinuousPathLaw

/-! # Compatibility provider for the frozen GreensCDRP interface -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set Filter Topology
open scoped ENNReal
universe u

/-- Consistent finite laws on a closed real time set with window-local increment
moments determine one continuous path law, as used in `prop:polyexist`. -/
theorem existsUnique_continuousPathLaw_of_increment_moment_bound_provider :
    ∀ (I : Set ℝ), IsClosed I →
    ∀ (S : Type u) [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S]
      [MeasurableSpace S] [BorelSpace S],
    ∀ (P : ∀ F : Finset ↥I, Measure (F → S)) [∀ F, IsProbabilityMeasure (P F)],
      IsProjectiveMeasureFamily (α := fun _ : ↥I => S) P →
      (∀ R : ℝ, 0 < R → ∃ A ν q : ℝ, 0 ≤ A ∧ 0 < ν ∧ 1 < q ∧
        ∀ u v : ↥I, |(u : ℝ)| ≤ R → |(v : ℝ)| ≤ R →
          (∫⁻ z, ENNReal.ofReal (dist (z ⟨u, by simp⟩) (z ⟨v, by simp⟩) ^ ν)
            ∂(P ({u, v} : Finset ↥I))) ≤ ENNReal.ofReal (A * dist u v ^ q)) →
      ∃! Q : ProbabilityMeasure C(↥I, S),
        ∀ F : Finset ↥I, (Q : Measure C(↥I, S)).map (fun f (u : F) => f u) = P F := by
  exact PathLaws.existsUnique_continuousPathLaw

end GreensCDRP

end
