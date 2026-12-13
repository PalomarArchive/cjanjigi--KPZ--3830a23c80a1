module

public import GreensCDRP.Topology.ICM.Nonzero

public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import GreensCDRP.Frozen.Assumptions.InitialMeasureEvolution
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.TerminalMeasureEvolution
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Convergence.EvolutionIntegrals
import GreensCDRP.Convergence.GaussianTestIntegrals
import GreensCDRP.Convergence.ICMGaussianBound
import GreensCDRP.Convergence.InitialDataContinuity
import GreensCDRP.Convergence.PartitionConvergence
import GreensCDRP.Convergence.SuperpositionReadouts
import GreensCDRP.Topology.ICM.Basic
import Mathlib.Tactic

/-!
# Test convergence at a strict time gap

The Gaussian-dominated nonnegative tests of arXiv:2208.11255v3, lines 1543–1553, are
represented as density measures for the partition-convergence argument. The weighted
Gaussian comparison uses L24. A zero test is evaluated directly.
-/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

universe u

private theorem constant_tendstoVaguely {ν : Measure ℝ} (hν : ν ∈ icm) :
    TendstoVaguely (fun _ : ℕ => ν) ν := by
  have hcomp := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl hν)
  have hloc : IsLocallyFiniteMeasure ν := inferInstance
  refine ⟨hloc, fun _ => hloc, fun f hc hs => ?_⟩
  have hi := integrable_of_mem_icm_union_zero (Or.inl hν) hc hs
  exact ⟨fun _ => hi, hi, tendsto_const_nhds⟩

private theorem icmm_four_integral_swap (b x y : ℝ) :
    ENNReal.ofReal (Real.exp (-(b * (y - x) ^ 2)) *
      (1 + |y| ^ ((4 : ℝ≥0) : ℝ) + |x| ^ ((4 : ℝ≥0) : ℝ))) =
      ENNReal.ofReal ((1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) *
        Real.exp (-(b * (x - y) ^ 2))) := by
  rw [show (y - x) ^ 2 = (x - y) ^ 2 by ring]
  norm_num
  congr 1
  ring

/-- `prop:conv`: Gaussian test integrals converge on a strict time gap. -/
theorem measureEvolution_gaussian_test_tendsto_strict_ae :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
      ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
        let tM : TopologicalSpace ↥icm := icmNonzeroTopology
        ∀ᵐ ω ∂P, ∀ (s t β : ℝ) (h : s < t) (sn tn βn : ℕ → ℝ) (hn : ∀ n, sn n < tn n),
          Tendsto sn atTop (𝓝 s) → Tendsto tn atTop (𝓝 t) → Tendsto βn atTop (𝓝 β) →
          ∀ (μn : ℕ → ↥icm) (μ : ↥icm), Tendsto μn atTop (@nhds _ tM μ) →
          ∀ f : ℝ → ℝ, Continuous f →
            (∃ A a : ℝ, 0 < A ∧ 0 < a ∧ ∀ x, 0 ≤ f x ∧ f x ≤ A * Real.exp (-(a * x ^ 2))) →
            Tendsto (fun n => ∫ x, f x ∂initialMeasureEvolution (Z ω) (βn n) (μn n).1
              ⟨(sn n, tn n), (hn n).le⟩) atTop
              (𝓝 (∫ x, f x ∂initialMeasureEvolution (Z ω) β μ.1 ⟨(s, t), h.le⟩)) ∧
            Tendsto (fun n => ∫ x, f x ∂terminalMeasureEvolution (Z ω) (βn n) (μn n).1
              ⟨(sn n, tn n), (hn n).le⟩) atTop
              (𝓝 (∫ x, f x ∂terminalMeasureEvolution (Z ω) β μ.1 ⟨(s, t), h.le⟩)) := by
  intro Ω _ P _ W hW Z hZ
  dsimp only
  filter_upwards [Convergence.measureToMeasurePartitionFunction_tendsto_of_tendstoVaguely Ω P W hW Z hZ,
    isRnField_superposition_readout_ae Ω P W hW Z hZ] with ω hConv hRead
  intro s t β h sn tn βn hn hs ht hβ μn μ hμ f hf htest
  by_cases hz : f = 0
  · subst f
    simp only [Pi.zero_apply, integral_zero, tendsto_const_nhds, and_self]
  obtain ⟨A, a, hA, ha, hfbd⟩ := htest
  let ν := volume.withDensity (fun y => ENNReal.ofReal (f y))
  have hν : ν ∈ icm := withDensity_mem_icm_of_gaussian_test hf hz hA ha hfbd
  have hvn := tendstoVaguely_of_tendsto_icm hμ
  have hvν := constant_tendstoVaguely hν
  have : ∀ n, SFinite (μn n).1 := fun n => sFinite_of_mem_icm_union_zero (Or.inl (μn n).2)
  have : SFinite μ.1 := sFinite_of_mem_icm_union_zero (Or.inl μ.2)
  let G (b x y : ℝ) := ENNReal.ofReal ((1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) *
    Real.exp (-(b * (x - y) ^ 2)))
  have hW (b : ℝ) (hb : 0 < b) :
      (⨆ n, ∫⁻ x, ∫⁻ y, G b x y ∂ν ∂(μn n).1) < ∞ ∧
      (⨆ n, ∫⁻ x, ∫⁻ y, G b x y ∂(μn n).1 ∂ν) < ∞ := by
    obtain ⟨D, hD, c, hc, hbd⟩ := exists_gaussian_test_pair_lintegral_le hf.measurable hA ha hb hfbd
    let Q := ⨆ n, ∫⁻ x, ENNReal.ofReal (Real.exp (-(c * x ^ 2))) ∂(μn n).1
    have hQ : Q < ∞ := iSup_lintegral_gauss_lt_top_of_tendsto_icm hμ c hc
    have hle (n : ℕ) : (∫⁻ x, ENNReal.ofReal (Real.exp (-(c * x ^ 2))) ∂(μn n).1) ≤ Q :=
      le_iSup (fun i => ∫⁻ x, ENNReal.ofReal (Real.exp (-(c * x ^ 2))) ∂(μn i).1) n
    have hprod : D * Q < ∞ := ENNReal.mul_lt_top hD hQ
    constructor
    · refine (iSup_le (fun n => ?_)).trans_lt hprod
      exact (hbd (μn n).1).1.trans (mul_le_mul_right (hle n) D)
    · refine (iSup_le (fun n => ?_)).trans_lt hprod
      exact (hbd (μn n).1).2.trans (mul_le_mul_right (hle n) D)
  have hP₁ (n : ℕ) : ((μn n).1, ν) ∈ icmm 4 := by
    refine ⟨(μn n).2, hν, fun b hb => ?_⟩
    simp_rw [icmm_four_integral_swap]
    exact (le_iSup (fun i => ∫⁻ x, ∫⁻ y, G b x y ∂(μn i).1 ∂ν) n).trans_lt (hW b hb).2
  have hP₂ (n : ℕ) : (ν, (μn n).1) ∈ icmm 4 := by
    refine ⟨hν, (μn n).2, fun b hb => ?_⟩
    simp_rw [icmm_four_integral_swap]
    exact (le_iSup (fun i => ∫⁻ x, ∫⁻ y, G b x y ∂ν ∂(μn i).1) n).trans_lt (hW b hb).1
  let b := 1 / (4 * (t - s))
  have hb : 0 < b := by dsimp [b]; positivity
  have hb' : b < 1 / (2 * (t - s)) := by
    dsimp [b]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  obtain ⟨_, _, hF⟩ := hConv s t β h sn tn βn hn (fun n => (μn n).1) (fun _ => ν) μ.1 ν
    hβ hs ht hP₁ ⟨b, hb', (hW b hb).2⟩ hvν hvn
  obtain ⟨_, _, hB⟩ := hConv s t β h sn tn βn hn (fun _ => ν) (fun n => (μn n).1) ν μ.1
    hβ hs ht hP₂ ⟨b, hb', (hW b hb).1⟩ hvn hvν
  have heq (n : ℕ) :=
    integrals_measureEvolution_eq_measurePartition (Z ω) (βn n) (sn n) (tn n) (hn n)
      (μn n).1 f hf.measurable (fun x => (hfbd x).1)
      (fun x => ⟨((hRead (μn n) (sn n) (tn n) (βn n) (hn n)).1 x).1.2,
        ((hRead (μn n) (sn n) (tn n) (βn n) (hn n)).1 x).2.2⟩)
  have heq₀ := integrals_measureEvolution_eq_measurePartition (Z ω) β s t h μ.1 f
    hf.measurable (fun x => (hfbd x).1)
    (fun x => ⟨((hRead μ s t β h).1 x).1.2, ((hRead μ s t β h).1 x).2.2⟩)
  constructor
  · simpa only [(heq _).1, heq₀.1] using hF
  · simpa only [(heq _).2, heq₀.2] using hB

end GreensCDRP
end
