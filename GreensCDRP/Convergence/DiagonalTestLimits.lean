module

public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import GreensCDRP.Frozen.Assumptions.InitialMeasureEvolution
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TerminalMeasureEvolution
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Convergence.EvolutionIntegrals
import GreensCDRP.Convergence.SuperpositionReadouts
import GreensCDRP.Topology.Provider.ICMTestFamilyExists
import GreensCDRP.Topology.Provider.ICMTopologyMetric
import GreensCDRP.InitialConditions.ICMInitialLimit
import GreensCDRP.Topology.ICM.Basic
import GreensCDRP.Topology.ICM.Distance
import GreensCDRP.Topology.InitialDataNeighborhoods
import Mathlib.Tactic

/-!
# Test convergence at the time diagonal

Each positive-gap term uses the initial-measure estimate of `prop:IC`(vii), with D7,
from arXiv:2208.11255v3, line 1554. Equal-time terms are the input measure itself,
even when their common time differs from the limiting time.
-/

public section

namespace GreensCDRP

open Filter MeasureTheory Set Topology
open scoped ENNReal

universe u

private theorem tendsto_icmDist_left_of_tendsto_icm {μn : ℕ → ↥icm} {μ : ↥icm}
    (hμ : Tendsto μn atTop (@nhds ↥icm (TopologicalSpace.induced
      (fun m : ↥icm => (⟨m.1, Or.inl m.2⟩ : ↥(icm ∪ {0}))) icmTopology) μ))
    (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ}) :
    Tendsto (fun n => icmDistanceFamily φ ⟨μ.1, Or.inl μ.2⟩ ⟨(μn n).1, Or.inl (μn n).2⟩)
      atTop (𝓝 0) := by
  let i : ↥icm → ↥(icm ∪ {0}) := fun m => ⟨m.1, Or.inl m.2⟩
  have hi : Tendsto (fun n => i (μn n)) atTop (@nhds _ icmTopology (i μ)) := by
    let _ : TopologicalSpace ↥(icm ∪ {0}) := icmTopology
    change Tendsto μn atTop (@nhds _ (TopologicalSpace.induced i icmTopology) μ) at hμ
    rw [nhds_induced i μ, tendsto_comap_iff] at hμ
    exact hμ
  obtain ⟨M, hD, hM⟩ := (GreensCDRP.Provider.icm_distance_family_metrizes φ).2.2
  let _ : MetricSpace ↥(icm ∪ {0}) := M
  have hMi : Tendsto (fun n => i (μn n)) atTop (𝓝 (i μ)) := by
    change Tendsto (fun n => i (μn n)) atTop (@nhds _ M.toUniformSpace.toTopologicalSpace (i μ))
    rw [hM]
    exact hi
  have hDlim := tendsto_iff_dist_tendsto_zero.mp hMi
  simpa only [hD, icmDistanceFamily_comm φ (i (μn _)) (i μ)] using hDlim

theorem measureEvolution_gaussian_test_tendsto_diagonal_ae :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
      ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
        let tM : TopologicalSpace ↥icm := TopologicalSpace.induced
          (fun μ : ↥icm => (⟨μ.1, Or.inl μ.2⟩ : ↥(icm ∪ {0}))) icmTopology
        ∀ᵐ ω ∂P, ∀ (τ β : ℝ) (sn tn βn : ℕ → ℝ) (hn : ∀ n, sn n ≤ tn n),
          Tendsto sn atTop (𝓝 τ) → Tendsto tn atTop (𝓝 τ) → Tendsto βn atTop (𝓝 β) →
          ∀ (μn : ℕ → ↥icm) (μ : ↥icm), Tendsto μn atTop (@nhds _ tM μ) →
          ∀ f : ℝ → ℝ, Continuous f →
            (∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ x, 0 ≤ f x ∧ f x ≤ A * Real.exp (-(a * x ^ 2))) →
            Tendsto (fun n => ∫ x, f x ∂initialMeasureEvolution (Z ω) (βn n) (μn n).1
              ⟨(sn n, tn n), hn n⟩) atTop (𝓝 (∫ x, f x ∂μ.1)) ∧
            Tendsto (fun n => ∫ x, f x ∂terminalMeasureEvolution (Z ω) (βn n) (μn n).1
              ⟨(sn n, tn n), hn n⟩) atTop (𝓝 (∫ x, f x ∂μ.1)) := by
  intro Ω _ P _ W hW Z hZ
  dsimp only
  filter_upwards [isRnField_measurePartition_icm_initial_limit Ω P W hW Z hZ,
    isRnField_superposition_readout_ae Ω P W hW Z hZ] with ω hInit hRead
  intro τ β sn tn βn hn hs ht hβ μn μ hμ f hf htest
  obtain ⟨ψ, hψ⟩ := GreensCDRP.Provider.exists_icm_test_family
  let φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ} := ⟨ψ, hψ⟩
  have hdlim := tendsto_icmDist_left_of_tendsto_icm hμ φ
  let T := |τ| + 1
  let B := |β| + 1
  have hT : 0 < T := by dsimp [T]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hτ : τ ∈ Ioo (-T) T := by
    dsimp [T]
    constructor <;> linarith [neg_le_abs τ, le_abs_self τ]
  have hβ' : β ∈ Ioo (-B) B := by
    dsimp [B]
    constructor <;> linarith [neg_le_abs β, le_abs_self β]
  obtain ⟨A, a, hA, ha, hfbd⟩ := htest
  have habs : ∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ x, |f x| ≤ A * Real.exp (-(a * x ^ 2)) :=
    ⟨A, a, hA, ha, fun x => (abs_of_nonneg (hfbd x).1).symm ▸ (hfbd x).2⟩
  have hGap : Tendsto (fun n => tn n - sn n) atTop (𝓝 0) := by
    simpa only [sub_self] using ht.sub hs
  have hlim (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop,
        |(∫ x, f x ∂initialMeasureEvolution (Z ω) (βn n) (μn n).1 ⟨(sn n, tn n), hn n⟩) -
          ∫ x, f x ∂μ.1| < ε ∧
        |(∫ x, f x ∂terminalMeasureEvolution (Z ω) (βn n) (μn n).1 ⟨(sn n, tn n), hn n⟩) -
          ∫ x, f x ∂μ.1| < ε := by
    obtain ⟨d₁, hd₁, hClose⟩ := (hInit T B hT hB μ f hf ⟨A, a, hA, ha, hfbd⟩).2.2 φ ε hε
    obtain ⟨d₂, hd₂, hStill⟩ := (icm_gaussian_test_integral_near φ μ f hf habs).2 ε hε
    filter_upwards [hdlim.eventually_lt_const (lt_min hd₁ hd₂), hGap.eventually_lt_const hd₁,
      hs.eventually (Ioo_mem_nhds hτ.1 hτ.2), ht.eventually (Ioo_mem_nhds hτ.1 hτ.2),
      hβ.eventually (Ioo_mem_nhds hβ'.1 hβ'.2)] with n hd hg hsn htn hbn
    by_cases hstrict : sn n < tn n
    · have : SFinite (μn n).1 := sFinite_of_mem_icm_union_zero (Or.inl (μn n).2)
      have hRead' := (hRead (μn n) (sn n) (tn n) (βn n) hstrict).1
      have heq := integrals_measureEvolution_eq_measurePartition (Z ω) (βn n) (sn n) (tn n)
        hstrict (μn n).1 f hf.measurable (fun x => (hfbd x).1)
        (fun x => ⟨(hRead' x).1.2, (hRead' x).2.2⟩)
      rw [heq.1, heq.2]
      exact hClose (μn n) (sn n) (tn n) (βn n) hstrict
        (hd.trans_le (min_le_left _ _)) (Ioo_subset_Icc_self hsn) (Ioo_subset_Icc_self htn)
        hg (Ioo_subset_Icc_self hbn)
    · have hh := hStill (μn n) (hd.trans_le (min_le_right _ _))
      simpa only [initialMeasureEvolution, terminalMeasureEvolution, dite_eq_right hstrict]
        using And.intro hh hh
  constructor
  · exact Metric.tendsto_nhds.mpr fun ε hε => (hlim ε hε).mono fun n hn' => by
      simpa only [Real.dist_eq] using hn'.1
  · exact Metric.tendsto_nhds.mpr fun ε hε => (hlim ε hε).mono fun n hn' => by
      simpa only [Real.dist_eq] using hn'.2

end GreensCDRP
end
