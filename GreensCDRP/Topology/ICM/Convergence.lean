module

public import GreensCDRP.Frozen.Assumptions.ICMDistanceFamily
import Mathlib
import GreensCDRP.Analysis.WeightedSeries
import GreensCDRP.MeasureTheory.GaussianTail
import GreensCDRP.Topology.ICM.Basic
import GreensCDRP.Topology.ICM.TestFamily
import GreensCDRP.Topology.ICM.Distance

/-!
# Convergence in `icm ∪ {0}` from coordinate convergence

Helper item Q10 of the Run 028 ICM/CICM blueprint (revision 2, module G, first part). If the
family and `1 / (m + 1)` Gaussian coordinates converge, every compactly supported test (D10, with
`k ≥ 1`) and every positive-parameter Gaussian (two-sided tail, slip L1) converges.
-/

public section

namespace GreensCDRP

open MeasureTheory Filter Topology

/-- G1: coordinate convergence gives convergence of all tests and all Gaussians. -/
theorem icm_tendsto_of_coord (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ})
    {ζ : ℕ → ↥(icm ∪ {0})} {ζ₀ : ↥(icm ∪ {0})}
    (hC : ∀ j, Tendsto (fun n => ∫ x, φ.1 j x ∂(ζ n).1) atTop (𝓝 (∫ x, φ.1 j x ∂ζ₀.1)))
    (hG : ∀ m : ℕ, Tendsto (fun n => ∫ y, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂(ζ n).1)
      atTop (𝓝 (∫ y, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂ζ₀.1))) :
    (∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
        Tendsto (fun n => ∫ x, ψ x ∂(ζ n).1) atTop (𝓝 (∫ x, ψ x ∂ζ₀.1))) ∧
      ∀ a : ℝ, 0 < a → Tendsto (fun n => ∫ y, Real.exp (-(a * y ^ 2)) ∂(ζ n).1) atTop
        (𝓝 (∫ y, Real.exp (-(a * y ^ 2)) ∂ζ₀.1)) := by
  obtain ⟨A, hA⟩ := exists_forall_le_of_cauchySeq (hG 0).cauchySeq
  have hmass : ∀ k : ℕ, ∃ C : ℝ, ∀ n,
      (ζ n).1.real (Set.Icc (-(k : ℝ)) k) ≤ C :=
    icm_mass_bound (b := 1 / ((0 : ℕ) + 1 : ℝ)) (by positivity) hA
  have hvague : ∀ ψ : ℝ → ℝ, Continuous ψ → HasCompactSupport ψ →
      Tendsto (fun n => ∫ x, ψ x ∂(ζ n).1) atTop (𝓝 (∫ x, ψ x ∂ζ₀.1)) :=
    fun _ hψc hψs => φ.2.tendsto_integral
      (fun n => isFiniteMeasureOnCompacts_of_mem_icm_union_zero (ζ n).2)
      (isFiniteMeasureOnCompacts_of_mem_icm_union_zero ζ₀.2) hmass hC hψc hψs
  refine ⟨hvague, fun a ha => ?_⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ha
  have hb : 0 < 1 / (m + 1 : ℝ) := by positivity
  exact tendsto_integral_exp_of_vague hm hvague
    (fun n => integrable_exp_of_mem_icm_union_zero (ζ n).2 hb)
    (integrable_exp_of_mem_icm_union_zero ζ₀.2 hb)
    (exists_forall_le_of_cauchySeq (hG m).cauchySeq)

end GreensCDRP

end
