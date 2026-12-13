module

public import PathLaws.Brownian.DriftedLaws
public import PathLaws.Frozen.KH.Queues.IsReciprocalExponentialFunctional

@[expose] public section

/-!
# Burke and Gamma input definitions

Source: H, Appendix A, `thm:ocy` (first clause) and `lem:int_Gamma`.
Queue and drifted Brownian definitions are imported from their merged modules.
The reciprocal-exponential graph has positive, unique values. The probabilistic
Burke and Gamma laws in `InputsLaw` use the full-Burke consequences in PathLaws.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws PathLaws.Queues

namespace PathLaws.Queues

/-- Strict positivity follows from the guarded integral in H `lem:int_Gamma`. -/
theorem is_reciprocal_exponential_functional_pos
    {β : PositiveTemperature} {lam : ℝ} {W : C(ℝ, ℝ)} {z : ℝ}
    (hz : is_reciprocal_exponential_functional β lam W z) : 0 < z := by
  rw [hz.2.2.2]
  exact inv_pos.mpr hz.2.2.1

/-- The literal reciprocal graph in H `lem:int_Gamma` is single-valued. -/
theorem is_reciprocal_exponential_functional_unique
    {β : PositiveTemperature} {lam : ℝ} {W : C(ℝ, ℝ)} {z z' : ℝ}
    (hz : is_reciprocal_exponential_functional β lam W z)
    (hz' : is_reciprocal_exponential_functional β lam W z') : z = z' := by
  exact hz.2.2.2.trans hz'.2.2.2.symm

end PathLaws.Queues
