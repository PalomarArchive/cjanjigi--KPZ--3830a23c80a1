module

public import GreensCDRP.Frozen.Assumptions.ICMDistanceFamily
import Mathlib
import GreensCDRP.Analysis.WeightedSeries
import GreensCDRP.MeasureTheory.GaussianTail
import GreensCDRP.MeasureTheory.VagueLimit
import GreensCDRP.Topology.ICM.Basic
import GreensCDRP.Topology.ICM.TestFamily
import GreensCDRP.Topology.ICM.Distance

/-!
# Limits of coordinate-Cauchy sequences in `icm ∪ {0}`

Helper item Q11 of the Run 028 ICM/CICM blueprint (revision 2, module G, second part). Cauchy
coordinates give a limit in `icm ∪ {0}`: local mass bounds, Cauchy test integrals (D10), the
Riesz–Markov–Kakutani vague limit, its Gaussian bounds (Fatou), membership (slip L4, the limit may
be `0`), and convergence of the Gaussian coordinates (two-sided tail, slip L1).
-/

public section

namespace GreensCDRP

open MeasureTheory Filter Topology

/-- G2: Cauchy coordinates converge to the coordinates of some point of `icm ∪ {0}`. -/
theorem exists_icm_limit_of_cauchySeq (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ})
    {ζ : ℕ → ↥(icm ∪ {0})}
    (hC : ∀ j, CauchySeq fun n => ∫ x, φ.1 j x ∂(ζ n).1)
    (hG : ∀ m : ℕ, CauchySeq fun n => ∫ y, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂(ζ n).1) :
    ∃ ζ₀ : ↥(icm ∪ {0}),
      (∀ j, Tendsto (fun n => ∫ x, φ.1 j x ∂(ζ n).1) atTop (𝓝 (∫ x, φ.1 j x ∂ζ₀.1))) ∧
      ∀ m : ℕ, Tendsto (fun n => ∫ y, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂(ζ n).1) atTop
        (𝓝 (∫ y, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂ζ₀.1)) := by
  have hμ : ∀ n, IsFiniteMeasureOnCompacts (ζ n).1 :=
    fun n => isFiniteMeasureOnCompacts_of_mem_icm_union_zero (ζ n).2
  have hpos : ∀ m : ℕ, 0 < 1 / (m + 1 : ℝ) := fun m => by positivity
  obtain ⟨A, hA⟩ := exists_forall_le_of_cauchySeq (hG 0)
  have hmass : ∀ k : ℕ, ∃ C : ℝ, ∀ n, (ζ n).1.real (Set.Icc (-(k : ℝ)) k) ≤ C :=
    fun k => icm_mass_bound (hpos 0) hA k
  obtain ⟨ν, hν, hvague⟩ := exists_vague_limit_of_cauchySeq hμ
    (fun _ hc hs => φ.2.cauchySeq_integral hμ hmass hC hc hs)
  have hmem : ν ∈ icm ∪ {0} := by
    apply mem_icm_union_zero_of_lintegral
    intro m
    obtain ⟨B, hB⟩ := exists_forall_le_of_cauchySeq (hG m)
    exact (lintegral_exp_le_of_vague hν hvague
      (fun n => integrable_exp_of_mem_icm_union_zero (ζ n).2 (hpos m)) hB).trans_lt
      ENNReal.ofReal_lt_top
  refine ⟨⟨ν, hmem⟩, fun j => hvague _ (φ.2.1 j).1 (φ.2.1 j).2.2, fun m => ?_⟩
  apply tendsto_integral_exp_of_vague (b := 1 / (((m + 1 : ℕ) : ℝ) + 1))
  · apply one_div_lt_one_div_of_lt (by positivity)
    push_cast
    linarith
  · exact hvague
  · exact fun n => integrable_exp_of_mem_icm_union_zero (ζ n).2 (hpos (m + 1))
  · exact integrable_exp_of_mem_icm_union_zero hmem (hpos (m + 1))
  · exact exists_forall_le_of_cauchySeq (hG (m + 1))

end GreensCDRP

end
