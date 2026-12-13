module

public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.TerminalSuperposition
public import GreensCDRP.Frozen.Assumptions.TendstoVaguely
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Analysis.WeightedSeries
import GreensCDRP.Convergence.DiracTestConvergence
import GreensCDRP.Convergence.EvolutionIntegrals
import GreensCDRP.Convergence.PartitionConvergence
import GreensCDRP.Setting.Provider.ICMMDirac
import GreensCDRP.Topology.ICM.Basic
import Mathlib.Tactic

/-!
# Positive-gap pointwise convergence under moving positions

This is the Dirac-measure application of `prop:conv`(i) in the proof of `thm:jcont`(ii),
arXiv:2208.11255v3, lines 1556–1560. Vague convergence and the Gaussian-integral bound are
the two measure-topology coordinates that the application consumes.
-/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory Topology
open scoped ENNReal

universe u

/-- `prop:conv`: both superpositions converge for Dirac initial data under the Gaussian bound. -/
theorem tendsto_superpositions_of_tendstoVaguely_and_gaussian_bound_ae :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ (s t β x : ℝ) (h : s < t) (sn tn βn xn : ℕ → ℝ) (hn : ∀ n, sn n < tn n),
        Tendsto sn atTop (𝓝 s) → Tendsto tn atTop (𝓝 t) →
        Tendsto βn atTop (𝓝 β) → Tendsto xn atTop (𝓝 x) →
        ∀ (μn : ℕ → ↥icm) (μ : ↥icm),
          TendstoVaguely (fun n => (μn n).1) μ.1 →
          (∀ b : ℝ, 0 < b →
            (⨆ n : ℕ, ∫⁻ y, ENNReal.ofReal (Real.exp (-(b * y ^ 2))) ∂(μn n).1) < ∞) →
          Tendsto (fun n => (superposition (Z ω) (βn n) (sn n) (tn n) (xn n)
            (hn n) (μn n).1).toReal) atTop (𝓝 (superposition (Z ω) β s t x h μ.1).toReal) ∧
          Tendsto (fun n => (terminalSuperposition (Z ω) (βn n) (sn n) (tn n) (xn n)
            (hn n) (μn n).1).toReal) atTop (𝓝 (terminalSuperposition (Z ω) β s t x h μ.1).toReal) := by
  intro Ω _ P _ W hW Z hZ
  filter_upwards [Convergence.measureToMeasurePartitionFunction_tendsto_of_tendstoVaguely Ω P W hW Z hZ] with ω hConv
  intro s t β x h sn tn βn xn hn hs ht hβ hx μn μ hv hgauss
  have hL := tendstoVaguely_dirac hx
  obtain ⟨M, hM⟩ := exists_forall_le_of_cauchySeq hx.abs.cauchySeq
  have hM0 : 0 ≤ M := (abs_nonneg (xn 0)).trans (hM 0)
  let b := 1 / (4 * (t - s))
  have hb : 0 < b := by dsimp [b]; positivity
  have hb' : b < 1 / (2 * (t - s)) := by
    dsimp [b]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  obtain ⟨C, hC, hbind⟩ := exists_dirac_test_weight_le hb hM0
  let E (y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-(b / 4 * y ^ 2)))
  let G (x y : ℝ) : ℝ≥0∞ := ENNReal.ofReal
    ((1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) * Real.exp (-(b * (x - y) ^ 2)))
  let D := ⨆ n, ∫⁻ y, E y ∂(μn n).1
  have hD : D < ∞ := hgauss (b / 4) (by positivity)
  have hGP (n : ℕ) (y : ℝ) : G (xn n) y ≤ ENNReal.ofReal C * E y := by
    rw [show E y = ENNReal.ofReal (Real.exp (-(b / 4 * y ^ 2))) from rfl,
      ← ENNReal.ofReal_mul hC.le]
    exact ENNReal.ofReal_le_ofReal (hbind _ (hM n) y)
  have hSymm (x y : ℝ) : G x y = G y x := by
    dsimp [G]
    rw [show (y - x) ^ 2 = (x - y) ^ 2 by ring]
    congr 1
    ring
  have hW (n : ℕ) : (∫⁻ y, G (xn n) y ∂(μn n).1) ≤ ENNReal.ofReal C * D := by
    refine (lintegral_mono (hGP n)).trans ?_
    rw [lintegral_const_mul _ (by dsimp [E]; fun_prop)]
    exact mul_le_mul_right (le_iSup (fun j => ∫⁻ y, E y ∂(μn j).1) n) _
  have hL₁ : (⨆ n : ℕ, ∫⁻ x, ∫⁻ y, G x y ∂(μn n).1 ∂Measure.dirac (xn n)) < ∞ := by
    refine lt_of_le_of_lt (b := ENNReal.ofReal C * D) ?_
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD)
    apply iSup_le
    intro n
    rw [lintegral_dirac]
    exact hW n
  have hL₂ : (⨆ n : ℕ, ∫⁻ x, ∫⁻ y, G x y ∂Measure.dirac (xn n) ∂(μn n).1) < ∞ := by
    refine lt_of_le_of_lt (b := ENNReal.ofReal C * D) ?_
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hD)
    apply iSup_le
    intro n
    simp_rw [lintegral_dirac]
    refine (lintegral_congr fun y => hSymm y (xn n)).le.trans (hW n)
  have hpair n := GreensCDRP.Provider.dirac_endpoints_mem_icmm (xn n) (xn n) (μn n).1 (μn n).1 (μn n).2 (μn n).2 4
  obtain ⟨_, _, hforw⟩ := hConv s t β h sn tn βn hn (fun n => (μn n).1)
    (fun n => Measure.dirac (xn n)) μ.1 (Measure.dirac x) hβ hs ht
    (fun n => (hpair n).1) ⟨b, hb', hL₁⟩ hL hv
  obtain ⟨_, _, hback⟩ := hConv s t β h sn tn βn hn
    (fun n => Measure.dirac (xn n)) (fun n => (μn n).1) (Measure.dirac x) μ.1 hβ hs ht
    (fun n => (hpair n).2) ⟨b, hb', hL₂⟩ hv hL
  have : SFinite μ.1 := sFinite_of_mem_icm_union_zero (Or.inl μ.2)
  have : ∀ n : ℕ, SFinite (μn n).1 :=
    fun n => sFinite_of_mem_icm_union_zero (Or.inl (μn n).2)
  exact ⟨by simpa only [measurePartition_dirac_terminal] using hforw,
    by simpa only [measurePartition_dirac_initial] using hback⟩

end GreensCDRP
end
