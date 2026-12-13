module

public import PathLaws.Frozen.KH.MonotoneIncrementCounts.HasStationaryIncrements
public import PathLaws.Frozen.KH.MonotoneIncrementCounts.IncrementExceedanceEvent
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Mesh increment counts for continuous monotone processes, following H, `lem:jumpscond`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators

universe u

namespace PathLaws.Monotone
namespace IncrementCounts

private noncomputable def meshCount {Ω : Type u} (X : ℝ → Ω → ℝ)
    (n : ℕ+) (ε : ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (n : ℕ),
    (incrementExceedanceEvent X ((i : ℝ) / (n : ℕ))
      (((i : ℝ) + 1) / (n : ℕ)) ε).indicator (fun _ => (1 : ℝ)) ω

private lemma measurable_event {Ω : Type u} [MeasurableSpace Ω]
    {X : ℝ → Ω → ℝ} (hX : ∀ t, Measurable (X t)) (s t ε : ℝ) :
    MeasurableSet (incrementExceedanceEvent X s t ε) :=
  measurableSet_lt measurable_const ((hX t).sub (hX s))

private lemma integrable_meshCount {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (n : ℕ+) (ε : ℝ) :
    Integrable (meshCount X n ε) P := by
  unfold meshCount
  exact integrable_finsetSum _ fun i _ =>
    (integrable_const (1 : ℝ)).indicator (measurable_event hX _ _ _)

private lemma integral_meshCount {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {X : ℝ → Ω → ℝ}
    (hX : ∀ t, Measurable (X t)) (hstat : has_stationary_increments X P)
    (n : ℕ+) (ε : ℝ) :
    Integrable (meshCount X n ε) P ∧ (∫ ω, meshCount X n ε ω ∂P) =
      ((n : ℕ) : ℝ) * P.real (incrementExceedanceEvent X 0 (((n : ℕ) : ℝ)⁻¹) ε) := by
  refine ⟨integrable_meshCount P hX n ε, ?_⟩
  -- Stationarity gives the same exceedance probability in every mesh interval.
  have hprob (i : ℕ) :
      P.real (incrementExceedanceEvent X ((i : ℝ) / (n : ℕ))
        (((i : ℝ) + 1) / (n : ℕ)) ε) =
        P.real (incrementExceedanceEvent X 0 (((n : ℕ) : ℝ)⁻¹) ε) := by
    have hid := (hstat ((i : ℝ) / (n : ℕ))).comp
      (measurable_pi_apply (((n : ℕ) : ℝ)⁻¹))
    have heq := hid.measure_mem_eq (measurableSet_Ioi : MeasurableSet (Set.Ioi ε))
    have htime : (((n : ℕ) : ℝ)⁻¹) + (i : ℝ) / (n : ℕ) =
        ((i : ℝ) + 1) / (n : ℕ) := by ring
    simpa only [Measure.real, Function.comp_apply, Set.preimage, Set.mem_Ioi,
      htime, incrementExceedanceEvent] using congrArg ENNReal.toReal heq
  -- Integrating the finite count gives n times that common probability.
  unfold meshCount
  rw [integral_finsetSum _ (fun i _ =>
    (integrable_const (1 : ℝ)).indicator (measurable_event hX _ _ _))]
  simp only [integral_indicator_const _ (measurable_event hX _ _ _), smul_eq_mul,
    mul_one, hprob, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private lemma meshCount_nonneg {Ω : Type u} (X : ℝ → Ω → ℝ)
    (n : ℕ+) (ε : ℝ) (ω : Ω) : 0 ≤ meshCount X n ε ω := by
  exact Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) ω

private lemma meshCount_le {Ω : Type u} (X : ℝ → Ω → ℝ)
    (n : ℕ+) (ε : ℝ) (hε : 0 < ε) (ω : Ω)
    (hmono : Monotone (fun t => X t ω)) :
    meshCount X n ε ω ≤ (X 1 ω - X 0 ω) / ε := by
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  -- Each counted interval contributes at least ε to the total increment.
  have hsum : ε * meshCount X n ε ω ≤
      ∑ i ∈ Finset.range (n : ℕ),
        (X (((i : ℝ) + 1) / (n : ℕ)) ω - X ((i : ℝ) / (n : ℕ)) ω) := by
    rw [meshCount, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases hi : ω ∈ incrementExceedanceEvent X ((i : ℝ) / (n : ℕ))
        (((i : ℝ) + 1) / (n : ℕ)) ε
    · rw [Set.indicator_of_mem hi, mul_one]
      exact le_of_lt hi
    · rw [Set.indicator_of_notMem hi, mul_zero]
      exact sub_nonneg.mpr (hmono (div_le_div_of_nonneg_right (by linarith) hn.le))
  -- The unweighted mesh increments telescope to X(1) - X(0).
  have htel : (∑ i ∈ Finset.range (n : ℕ),
      (X (((i : ℝ) + 1) / (n : ℕ)) ω - X ((i : ℝ) / (n : ℕ)) ω)) =
      X 1 ω - X 0 ω := by
    simpa only [Nat.cast_add, Nat.cast_one, div_self hn.ne', Nat.cast_zero, zero_div]
      using Finset.sum_range_sub (fun i : ℕ => X ((i : ℝ) / (n : ℕ)) ω) (n : ℕ)
  exact (le_div_iff₀ hε).2 (by simpa only [mul_comm, htel] using hsum)

private lemma meshCount_eventually_zero {Ω : Type u} (X : ℝ → Ω → ℝ)
    (ε : ℝ) (hε : 0 < ε) (ω : Ω) (hcont : Continuous (fun t => X t ω)) :
    ∀ᶠ n : ℕ+ in atTop, meshCount X n ε ω = 0 := by
  -- Uniform continuity on [0,1] eventually excludes every mesh exceedance.
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont.continuousOn) ε hε
  have hinv : Tendsto (fun n : ℕ+ => (((n : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      tendsto_PNat_val_atTop_atTop)
  filter_upwards [hinv.eventually (gt_mem_nhds hδ)] with n hnδ
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have hmem (i : ℕ) (hi : i ≤ (n : ℕ)) : (i : ℝ) / (n : ℕ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg i) hn.le,
      (div_le_one hn).2 (by exact_mod_cast hi)⟩
  refine Finset.sum_eq_zero fun i hi => ?_
  have hi' : i < (n : ℕ) := Finset.mem_range.1 hi
  have hdist : dist (((i : ℝ) + 1) / (n : ℕ)) ((i : ℝ) / (n : ℕ)) < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr
      (div_le_div_of_nonneg_right (by linarith) hn.le))]
    convert hnδ using 1
    ring
  have hinc := hmod (((i : ℝ) + 1) / (n : ℕ))
    (by simpa only [Nat.cast_add, Nat.cast_one] using hmem (i + 1) hi')
    ((i : ℝ) / (n : ℕ)) (hmem i hi'.le) hdist
  apply Set.indicator_of_notMem
  show ¬ ε < X (((i : ℝ) + 1) / (n : ℕ)) ω - X ((i : ℝ) / (n : ℕ)) ω
  exact not_lt.mpr (le_of_lt ((le_abs_self _).trans_lt (by
    simpa only [Real.dist_eq] using hinc)))

end IncrementCounts

/-- H, `lem:jumpscond` and `eqn:cont_in_prob`: continuity makes the expected number
of mesh increments larger than a fixed positive threshold tend to zero. -/
theorem scaled_increment_probability_tendsto_zero_of_continuous
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ → Ω → ℝ) (hX : ∀ t : ℝ, Measurable (X t))
    (hstat : has_stationary_increments X P)
    (hmono : ∀ᵐ ω ∂P, Monotone (fun t : ℝ => X t ω))
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ => X t ω))
    (hint : Integrable (fun ω => X 1 ω - X 0 ω) P)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ+ => ((n : ℕ) : ℝ) *
      P.real (incrementExceedanceEvent X 0 (((n : ℕ) : ℝ)⁻¹) ε))
      atTop (𝓝 0) := by
  -- Stationarity identifies the expected count with the scaled probability.
  have hmean (n : ℕ+) := IncrementCounts.integral_meshCount P hX hstat n ε
  -- Uniform continuity makes the count eventually zero on almost every path.
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ+ => IncrementCounts.meshCount X n ε ω)
      atTop (𝓝 (0 : ℝ)) := by
    filter_upwards [hcont] with ω hω
    apply tendsto_const_nhds.congr'
    filter_upwards [IncrementCounts.meshCount_eventually_zero X ε hε ω hω] with n hn
    exact hn.symm
  -- The total increment divided by ε is an integrable majorant for the counts.
  have hbound (n : ℕ+) : ∀ᵐ ω ∂P,
      ‖IncrementCounts.meshCount X n ε ω‖ ≤ (X 1 ω - X 0 ω) / ε := by
    filter_upwards [hmono] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (IncrementCounts.meshCount_nonneg X n ε ω)]
    exact IncrementCounts.meshCount_le X n ε hε ω hω
  -- Dominated convergence now gives the expectation limit.
  have hDCT := tendsto_integral_filter_of_dominated_convergence
    (F := fun n : ℕ+ => IncrementCounts.meshCount X n ε) (f := fun _ => (0 : ℝ))
    (fun ω => (X 1 ω - X 0 ω) / ε)
    (Eventually.of_forall fun n => (hmean n).1.1)
    (Eventually.of_forall hbound) (hint.div_const ε) hlim
  simpa only [integral_zero, fun n => (hmean n).2] using hDCT

end PathLaws.Monotone

end
