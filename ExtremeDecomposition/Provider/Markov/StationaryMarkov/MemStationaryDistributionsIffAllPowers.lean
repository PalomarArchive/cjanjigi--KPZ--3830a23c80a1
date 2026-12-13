module

public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.MarkovKernelPower
public import ExtremeDecomposition.Frozen.Markov.StationaryMarkov.StationaryDistributions

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace ExtremeDecomposition

/-- A distribution is stationary exactly when every discrete transition power preserves it
(Dynkin §12.2, with DY-E30). -/
theorem mem_stationaryDistributions_iff_all_powers_provider {E : Type*} [MeasurableSpace E]
    (p : MarkovKernel E) (ν : ProbabilityMeasure E) :
    ν ∈ stationaryDistributions p ↔ ∀ n : ℕ, IsInvariantMeasure (markovKernelPower p n) ν := by
  -- Interpret the eventwise invariance equations as equality of measures after binding.
  have hinvariant (Q : MarkovKernel E) :
      IsInvariantMeasure Q ν ↔ (ν : Measure E).bind Q.val = (ν : Measure E) := by
    constructor
    · intro h
      apply Measure.ext
      intro A hA
      rw [Measure.bind_apply hA Q.val.measurable.aemeasurable]
      exact (h A hA).2.symm
    · intro h A hA
      refine ⟨Q.val.measurable_coe hA, ?_⟩
      rw [← Measure.bind_apply hA Q.val.measurable.aemeasurable, h]
  constructor
  · intro hν
    have hbind : (ν : Measure E).bind p.val = (ν : Measure E) :=
      (hinvariant p).mp hν
    -- Associativity of binding propagates the one-step identity to all powers.
    have hpowers (n : ℕ) : (ν : Measure E).bind (p.val ^ n) = (ν : Measure E) := by
      induction n with
      | zero =>
          change (ν : Measure E).bind Measure.dirac = (ν : Measure E)
          exact Measure.bind_dirac
      | succ n ih =>
          rw [pow_succ]
          change (ν : Measure E).bind (fun x => (p.val x).bind (p.val ^ n)) = _
          rw [← Measure.bind_bind p.val.measurable.aemeasurable
            (p.val ^ n).measurable.aemeasurable, hbind, ih]
    intro n
    exact (hinvariant (markovKernelPower p n)).mpr (hpowers n)
  · intro h
    -- The first power is the original transition kernel.
    have hone := h 1
    simpa only [stationaryDistributions, Set.mem_ofPred_eq, markovKernelPower, pow_one] using hone

end ExtremeDecomposition

end
