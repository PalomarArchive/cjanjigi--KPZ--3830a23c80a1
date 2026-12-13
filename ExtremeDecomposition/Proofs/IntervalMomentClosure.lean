module

public import ExtremeDecomposition.Frozen.Limits.SupportSystem.UnitIntervalMonomials
public import ExtremeDecomposition.Proofs.IntervalMomentClosureAux
public import Mathlib.Topology.ContinuousMap.Weierstrass

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace ExtremeDecomposition

/-- The monomials on the unit interval satisfy Dynkin §4.2.B. Polynomial
approximation gives continuous tests; closed-set cutoffs and bounded
monotone-class closure then give every bounded Borel test. -/
theorem unitIntervalMonomials_hasSupportClosureProperty :
    HasSupportClosureProperty (inferInstance : MeasurableSpace unitInterval)
      unitIntervalMonomials := by
  intro H hW hadd hscale hlim
  -- Linear closure of the monomials contains every polynomial test.
  have hpoly (p : Polynomial ℝ) : (fun x : unitInterval => p.eval (x : ℝ)) ∈ H := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simpa only [Polynomial.eval_add] using hadd _ hp _ hq
    | monomial n c =>
      have hn : (fun x : unitInterval => (x : ℝ) ^ n) ∈ H := hW ⟨n, rfl⟩
      simpa only [Polynomial.eval_monomial] using hscale c _ hn
  -- Weierstrass approximation is uniformly bounded and converges pointwise.
  have hcontinuous (f : C(unitInterval, ℝ)) : (f : unitInterval → ℝ) ∈ H := by
    have happrox (n : ℕ) : ∃ p : Polynomial ℝ,
        ‖p.toContinuousMapOn (Set.Icc 0 1) - f‖ < 1 / ((n : ℝ) + 1) :=
      exists_polynomial_near_continuousMap 0 1 f _ (by positivity)
    choose p hp using happrox
    have herror (n : ℕ) (x : unitInterval) :
        |(p n).eval (x : ℝ) - f x| ≤ 1 / ((n : ℝ) + 1) := by
      exact ((p n).toContinuousMapOn _ - f).norm_coe_le_norm x |>.trans (hp n).le
    refine hlim (fun n x => (p n).eval (x : ℝ)) f (fun n => hpoly _) ⟨?_, ‖f‖ + 1, ?_⟩
    · intro x
      exact tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun n => abs_nonneg _) (fun n => herror n x)
          tendsto_one_div_add_atTop_nhds_zero_nat)
    · intro n x
      have hε : 1 / ((n : ℝ) + 1) ≤ 1 := by
        exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (Nat.cast_nonneg n))
      calc
        |(p n).eval (x : ℝ)| ≤ |(p n).eval (x : ℝ) - f x| + |f x| :=
          by simpa only [sub_add_cancel] using abs_add_le ((p n).eval (x : ℝ) - f x) (f x)
        _ ≤ 1 + ‖f‖ := add_le_add ((herror n x).trans hε) (f.norm_coe_le_norm x)
        _ = ‖f‖ + 1 := add_comm _ _
  exact boundedMeasurable_mem_of_continuous_unitInterval_mem H hadd hscale hlim hcontinuous

end ExtremeDecomposition

end
