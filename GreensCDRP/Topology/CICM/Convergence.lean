module

public import GreensCDRP.Frozen.Assumptions.CICMDistance
public import GreensCDRP.Frozen.Assumptions.CICMTopology
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib
import GreensCDRP.Analysis.WeightedSeries
import GreensCDRP.MeasureTheory.GaussianWeight
import GreensCDRP.MeasureTheory.GaussianTail
import GreensCDRP.Topology.CICM.Basic
import GreensCDRP.Topology.CICM.Distance
import GreensCDRP.Topology.CICM.Analysis

/-!
# Convergence in `cicm` from the distance

Helper item Q17 of the Run 028 ICM/CICM blueprint (revision 2, module K). Locally uniform
convergence gives convergence of every positive-parameter Gaussian integral (two-sided tail,
slip L1, through the density measures). Convergence in the CICM distance gives compact-open
convergence of `f` and `1 / f` and convergence of every Gaussian integral.
-/

public section

namespace GreensCDRP

open MeasureTheory Filter Topology

/-- K1: locally uniform convergence and a bound on a slower Gaussian give convergence of the
Gaussian integrals at every faster parameter `a > b`. -/
theorem cicm_tendsto_integral_exp {f : ℕ → ↥cicm} {f₀ : ↥cicm}
    (hu : ∀ m : ℕ, TendstoUniformlyOn (fun n => (f n).1) f₀.1 atTop
      (Set.Icc (-(m + 1 : ℝ)) (m + 1)))
    {a b : ℝ} (hb : 0 < b) (hba : b < a)
    (hbound : ∃ A, ∀ n, ∫ y, Real.exp (-(b * y ^ 2)) * (f n).1 y ≤ A) :
    Tendsto (fun n => ∫ y, Real.exp (-(a * y ^ 2)) * (f n).1 y) atTop
      (𝓝 (∫ y, Real.exp (-(a * y ^ 2)) * f₀.1 y)) := by
  let μ : ℕ → Measure ℝ := fun n => volume.withDensity fun y => ENNReal.ofReal ((f n).1 y)
  let ν : Measure ℝ := volume.withDensity fun y => ENNReal.ofReal (f₀.1 y)
  have hμ (n : ℕ) (g : ℝ → ℝ) :
      ∫ y, g y ∂μ n = ∫ y, g y * (f n).1 y :=
    integral_withDensity_ofReal (f n).2.1 (fun x => ((f n).2.2.1 x).le) g
  have hν (g : ℝ → ℝ) : ∫ y, g y ∂ν = ∫ y, g y * f₀.1 y :=
    integral_withDensity_ofReal f₀.2.1 (fun x => (f₀.2.2.1 x).le) g
  have hvague : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun n => ∫ x, ψ x ∂μ n) atTop (𝓝 (∫ x, ψ x ∂ν)) := by
    intro ψ hψc hψs
    simp_rw [hμ, hν]
    exact tendsto_integral_mul_of_tendstoUniformlyOn (fun n => (f n).2.1)
      f₀.2.1 hu hψc hψs
  have hint (n : ℕ) : Integrable (fun y => Real.exp (-(b * y ^ 2))) (μ n) :=
    (integrable_withDensity_ofReal_iff (f n).2.1
      (fun x => ((f n).2.2.1 x).le)).2 (integrable_cicm (f n) hb)
  have hintν : Integrable (fun y => Real.exp (-(b * y ^ 2))) ν :=
    (integrable_withDensity_ofReal_iff f₀.2.1
      (fun x => (f₀.2.2.1 x).le)).2 (integrable_cicm f₀ hb)
  have hboundμ : ∃ A, ∀ n, ∫ y, Real.exp (-(b * y ^ 2)) ∂μ n ≤ A := by
    simp_rw [hμ]
    exact hbound
  have ht := tendsto_integral_exp_of_vague hba hvague hint hintν hboundμ
  simp_rw [hμ, hν] at ht
  exact ht

/-- K2: convergence in the CICM distance gives the convergence of every generating map of
`cicmTopology`. -/
theorem cicm_tendsto_of_dist {f : ℕ → ↥cicm} {f₀ : ↥cicm}
    (hd : Tendsto (fun n => cicmDistance (f n) f₀) atTop (𝓝 0)) :
    Tendsto (fun n => (⟨(f n).1, (f n).2.1⟩ : C(ℝ, ℝ))) atTop (𝓝 ⟨f₀.1, f₀.2.1⟩) ∧
    Tendsto (fun n => (⟨fun x : ℝ => ((f n).1 x)⁻¹,
        (f n).2.1.inv₀ (fun x : ℝ => ne_of_gt ((f n).2.2.1 x))⟩ : C(ℝ, ℝ))) atTop
      (𝓝 ⟨fun x : ℝ => (f₀.1 x)⁻¹, f₀.2.1.inv₀ (fun x : ℝ => ne_of_gt (f₀.2.2.1 x))⟩) ∧
    ∀ a : ℝ, 0 < a → Tendsto (fun n => ∫ x : ℝ, Real.exp (-(a * x ^ 2)) * (f n).1 x) atTop
      (𝓝 (∫ x : ℝ, Real.exp (-(a * x ^ 2)) * f₀.1 x)) := by
  have hρ (m : ℕ) : Tendsto (fun n =>
      sSup ((fun x : ℝ => |(f n).1 x - f₀.1 x| +
        |1 / (f n).1 x - 1 / f₀.1 x|) '' Set.Icc (-(m + 1 : ℝ)) (m + 1)))
      atTop (𝓝 0) :=
    tendsto_zero_of_mul_min_one_le (two_zpow_neg_succ_pos m)
      (fun n => cicmSup_nonneg (f n) f₀ m) hd
      (fun n => cicm_sup_term_le (f n) f₀ m)
  have hu (m : ℕ) : TendstoUniformlyOn (fun n => (f n).1) f₀.1 atTop
      (Set.Icc (-(m + 1 : ℝ)) (m + 1)) := by
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [(hρ m).eventually (gt_mem_nhds hε)] with n hn
    intro x hx
    have hh := abs_sub_add_abs_one_div_sub_le_cicmSup (f n) f₀ m hx
    rw [Real.dist_eq, abs_sub_comm]
    linarith only [hh, hn, abs_nonneg (1 / (f n).1 x - 1 / f₀.1 x)]
  have hv (m : ℕ) : TendstoUniformlyOn (fun n x => ((f n).1 x)⁻¹)
      (fun x => (f₀.1 x)⁻¹) atTop (Set.Icc (-(m + 1 : ℝ)) (m + 1)) := by
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [(hρ m).eventually (gt_mem_nhds hε)] with n hn
    intro x hx
    have hh := abs_sub_add_abs_one_div_sub_le_cicmSup (f n) f₀ m hx
    simp only [one_div] at hh hn
    rw [Real.dist_eq, abs_sub_comm]
    linarith only [hh, hn, abs_nonneg ((f n).1 x - f₀.1 x)]
  refine ⟨?_, ?_, ?_⟩
  · apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
    intro K hK
    obtain ⟨m, hm⟩ := exists_nat_subset_Icc_succ hK
    exact (hu m).mono hm
  · apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
    intro K hK
    obtain ⟨m, hm⟩ := exists_nat_subset_Icc_succ hK
    exact (hv m).mono hm
  · intro a ha
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt ha
    have hG : Tendsto (fun n =>
        |(∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) * (f n).1 y) -
          (∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) * f₀.1 y)|)
        atTop (𝓝 0) :=
      tendsto_zero_of_mul_min_one_le (two_zpow_neg_succ_pos m)
        (fun n => abs_nonneg _) hd (fun n => cicm_gauss_term_le (f n) f₀ m)
    have hGI : Tendsto (fun n =>
        ∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) * (f n).1 y) atTop
        (𝓝 (∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) * f₀.1 y)) := by
      apply tendsto_iff_dist_tendsto_zero.2
      simpa only [Real.dist_eq] using hG
    exact cicm_tendsto_integral_exp hu (by positivity) hm
      (exists_forall_le_of_cauchySeq hGI.cauchySeq)

end GreensCDRP

end
