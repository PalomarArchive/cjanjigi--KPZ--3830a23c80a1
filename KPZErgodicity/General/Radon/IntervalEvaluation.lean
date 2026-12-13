module

public import KPZErgodicity.General.Radon.VagueMetric

/-!
Borel interval evaluation for the vague topology, used in `lm:density`.
-/

@[expose] public section

namespace KPZErgodicity.Measure

open MeasureTheory Filter Topology Set
open scoped CompactlySupported

noncomputable section
local instance : TopologicalSpace PositiveRadonMeasure := vagueTopology
local instance : MeasurableSpace PositiveRadonMeasure := @borel PositiveRadonMeasure vagueTopology
local instance : BorelSpace PositiveRadonMeasure := ⟨rfl⟩

private noncomputable def intervalCutoff (a b : ℝ) (n : ℕ) : C_c(ℝ, ℝ) := by
  let δ : ℝ := 1 / ((n : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  let f := thickenedIndicator hδ (Icc a b)
  refine ⟨⟨fun x => (f x : ℝ), NNReal.continuous_coe.comp f.continuous⟩, ?_⟩
  apply (isCompact_Icc.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport _)
  change closure (Function.support (fun x => (f x : ℝ))) ⊆ _
  refine closure_minimal ?_ Metric.isClosed_cthickening
  intro x hx
  apply Metric.thickening_subset_cthickening δ (Icc a b)
  by_contra h
  exact hx (by simp only [f, thickenedIndicator_zero hδ _ h, NNReal.coe_zero])

/-- Compact interval masses are Borel for the vague topology, as used in `lm:density`. -/
theorem measurable_interval_mass (a b : ℝ) :
    Measurable (fun ν : PositiveRadonMeasure => ν.1.real (Icc a b)) := by
  -- Every distance cutoff is a continuous compact-test coordinate.
  have hm (n : ℕ) : Measurable (fun ν : PositiveRadonMeasure =>
      (testIntegral ν (intervalCutoff a b n)).1) :=
    (continuous_iInf_dom (i := intervalCutoff a b n) continuous_induced_dom).measurable
  apply measurable_of_tendsto_metrizable hm
  apply tendsto_pi_nhds.mpr
  intro ν
  let : IsFiniteMeasureOnCompacts ν.1 := ν.2
  -- The cutoffs decrease pointwise to the closed-interval indicator.
  have hp : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have ht := thickenedIndicator_tendsto_indicator_closure hp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)) (Icc a b)
  have hi : Integrable ((Icc a b).indicator (fun _ : ℝ => (1 : ℝ))) ν.1 :=
    (integrableOn_const (isCompact_Icc.measure_lt_top).ne).integrable_indicator measurableSet_Icc
  -- Finite compact mass permits the decreasing form of monotone convergence.
  have hlim := integral_tendsto_of_tendsto_of_antitone
    (fun n => (intervalCutoff a b n).continuous.integrable_of_hasCompactSupport
      (intervalCutoff a b n).hasCompactSupport (μ := ν.1)) hi
    (Eventually.of_forall fun x n m hnm => show
      (intervalCutoff a b m) x ≤ (intervalCutoff a b n) x from
      NNReal.coe_le_coe.mpr (thickenedIndicator_mono (hp m) (hp n)
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1))
        (Icc a b) x))
    (Eventually.of_forall fun x => by
      have h := (NNReal.continuous_coe.tendsto _).comp (tendsto_pi_nhds.mp ht x)
      have he : (↑((Icc a b).indicator (fun _ : ℝ => (1 : NNReal)) x) : ℝ) =
          (Icc a b).indicator (fun _ : ℝ => (1 : ℝ)) x := by
        by_cases hx : x ∈ Icc a b <;> simp [hx]
      rw [isClosed_Icc.closure_eq] at h
      rw [he] at h
      exact h)
  simpa only [testIntegral, AppendixD.testIntegral, integral_indicator measurableSet_Icc, integral_const,
    smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ, CompactlySupportedContinuousMap.coe_toContinuousMap] using hlim

end
end KPZErgodicity.Measure
