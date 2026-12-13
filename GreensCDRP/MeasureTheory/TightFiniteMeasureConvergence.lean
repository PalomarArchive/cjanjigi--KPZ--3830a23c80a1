module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Tightness and compactly supported tests

For a uniformly tight sequence of finite measures with bounded total mass, convergence against
compactly supported tests determines its weak limit. This is the Prokhorov step in the proof of
`prop:conv`(i), lines 1493–1504 of arXiv:2208.11255v3, with D5 and L23.
-/

public section

open MeasureTheory Filter Topology Set
open scoped CompactlySupported ENNReal NNReal

namespace GreensCDRP

theorem tendsto_finiteMeasure_of_tight_of_compactlySupported {E : Type*}
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [LocallyCompactSpace E]
    [SigmaCompactSpace E] {νn : ℕ → FiniteMeasure E} {ν : Measure E}
    [IsLocallyFiniteMeasure ν] (C : ℝ≥0) (hC : ∀ n, (νn n).mass ≤ C)
    (htight : ∀ ε : ℝ≥0, 0 < ε → ∃ K : Set E, IsCompact K ∧ ∀ n, νn n Kᶜ ≤ ε)
    (hv : ∀ f : C_c(E, ℝ), Tendsto (fun n => ∫ x, f x ∂(νn n : Measure E)) atTop
      (𝓝 (∫ x, f x ∂ν))) :
    ∃ (m : FiniteMeasure E), (m : Measure E) = ν ∧ Tendsto νn atTop (𝓝 m) := by
  let u : ℕ → ℝ≥0 := fun n => 1 / ((n : ℝ≥0) + 1)
  have hu : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have upos (n : ℕ) : 0 < u n := by dsimp [u]; positivity
  choose K hK hνK using fun n => htight (u n) (upos n)
  let S : Set (FiniteMeasure E) := {m | m.mass ≤ C ∧ ∀ n, m (K n)ᶜ ≤ u n}
  have hS : IsCompact S :=
    isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le C hu hK (Or.inl inferInstance)
  have hmem : ∀ᶠ n in atTop, νn n ∈ S := Eventually.of_forall fun n =>
    ⟨hC n, fun i => hνK i n⟩
  have eq_of_cluster (m : FiniteMeasure E) (hm : MapClusterPt m atTop νn) : (m : Measure E) = ν := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    let T : FiniteMeasure E → ℝ := fun m => ∫ x, f x ∂(m : Measure E)
    have hT : Continuous T :=
      FiniteMeasure.continuous_integral_boundedContinuousFunction f.toBoundedContinuousFunction
    have hc : ClusterPt (T m) (Filter.map (T ∘ νn) atTop) :=
      hm.continuousAt_comp hT.continuousAt
    have hle : Filter.map (T ∘ νn) atTop ≤ 𝓝 (∫ x, f x ∂ν) := hv f
    have hne := (hc.mono hle).neBot
    by_contra hneq
    exact hne.ne (disjoint_iff.mp (disjoint_nhds_nhds.mpr hneq))
  obtain ⟨m, _, hm⟩ := hS.exists_mapClusterPt (le_principal_iff.mpr (mem_map.mpr hmem))
  refine ⟨m, eq_of_cluster m hm, hS.tendsto_nhds_of_unique_mapClusterPt hmem ?_⟩
  intro m' _ hm'
  exact Subtype.ext ((eq_of_cluster m' hm').trans (eq_of_cluster m hm).symm)

end GreensCDRP
end
