module

public import KPZErgodicity.Frozen.AppendixD.VagueTopology
public import KPZErgodicity.General.Radon.IntervalEvaluation
public import Mathlib

@[expose] public section

/-! # Evaluation of positive Radon measures

For the measure space in `sec:quotient` and `Sst`, the vague Borel sigma field
makes evaluation on every Borel subset of the real line measurable.
-/

namespace KPZErgodicity.AppendixD

open MeasureTheory Filter Topology
open scoped ENNReal NNReal CompactlySupported

private theorem measurable_positiveRadon_Icc (l u : ℝ) :
    @Measurable PositiveRadonMeasure ℝ≥0∞
      (@borel PositiveRadonMeasure vagueTopology) inferInstance
      (fun μ => μ.1 (Set.Icc l u)) := by
  let : TopologicalSpace PositiveRadonMeasure := vagueTopology
  let : MeasurableSpace PositiveRadonMeasure := borel PositiveRadonMeasure
  let : BorelSpace PositiveRadonMeasure := ⟨rfl⟩
  -- Compact mass is finite, so the accepted real interval readout determines it.
  have hmass (μ : PositiveRadonMeasure) :
      ENNReal.ofReal (μ.1.real (Set.Icc l u)) = μ.1 (Set.Icc l u) := by
    let : IsFiniteMeasureOnCompacts μ.1 := μ.2
    exact ofReal_measureReal isCompact_Icc.measure_ne_top
  simpa only [hmass] using
    (KPZErgodicity.Measure.measurable_interval_mass l u).ennreal_ofReal

/-- `sec:quotient`, `Sst`: forgetting the Radon certificate is measurable from
the exact vague Borel sigma field to the evaluation sigma field on measures. -/
theorem measurable_positiveRadon_to_measure :
    @Measurable PositiveRadonMeasure (Measure ℝ)
      (@borel PositiveRadonMeasure vagueTopology) inferInstance Subtype.val := by
  let : TopologicalSpace PositiveRadonMeasure := vagueTopology
  let : MeasurableSpace PositiveRadonMeasure := borel PositiveRadonMeasure
  let : BorelSpace PositiveRadonMeasure := ⟨rfl⟩
  -- Restriction to each compact interval is finite. The pi-system theorem uses
  -- subtraction from this finite mass for complements and tsums for disjoint unions.
  have hrestricted (n : ℕ) :
      Measurable (fun μ : PositiveRadonMeasure =>
        μ.1.restrict (Set.Icc (-(n : ℝ)) (n : ℝ))) := by
    let (μ : PositiveRadonMeasure) :
        IsFiniteMeasure (μ.1.restrict (Set.Icc (-(n : ℝ)) (n : ℝ))) := by
      let : IsFiniteMeasureOnCompacts μ.1 := μ.2
      exact isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
    apply Measurable.measure_of_isPiSystem
      (borel_eq_generateFrom_Icc ℝ) (isPiSystem_Icc id id)
    · rintro s ⟨l, u, _, rfl⟩
      simp_rw [Measure.restrict_apply measurableSet_Icc, Set.Icc_inter_Icc]
      exact measurable_positiveRadon_Icc (max l (-(n : ℝ))) (min u (n : ℝ))
    · simp only [Measure.restrict_apply_univ]
      exact measurable_positiveRadon_Icc (-(n : ℝ)) (n : ℝ)
  apply Measure.measurable_of_measurable_coe
  intro s hs
  -- Increasing compact intervals exhaust every Borel set, without any global
  -- finiteness assumption on the original measure.
  have hm : Monotone (fun n : ℕ => s ∩ Set.Icc (-(n : ℝ)) (n : ℝ)) := by
    intro n m hnm
    apply Set.inter_subset_inter_right
    exact Set.Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hnm)) (Nat.cast_le.mpr hnm)
  have hcover : (⋃ n : ℕ, s ∩ Set.Icc (-(n : ℝ)) (n : ℝ)) = s := by
    apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun n => Set.inter_subset_left
    · intro x hx
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact Set.mem_iUnion.mpr ⟨n, hx, abs_le.mp hn⟩
  have heq (μ : PositiveRadonMeasure) :
      μ.1 s = ⨆ n : ℕ, (μ.1.restrict (Set.Icc (-(n : ℝ)) (n : ℝ))) s := by
    simp_rw [Measure.restrict_apply hs]
    rw [← hm.measure_iUnion, hcover]
  simp_rw [heq]
  exact Measurable.iSup fun n => (Measure.measurable_coe hs).comp (hrestricted n)

end KPZErgodicity.AppendixD

end
