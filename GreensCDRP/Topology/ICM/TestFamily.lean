module

public import GreensCDRP.Frozen.Assumptions.ICMTestFamily
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib
import GreensCDRP.Analysis.WeightedSeries
import GreensCDRP.MeasureTheory.GaussianWeight

/-!
# Approximation by an admissible test family (ruling D10)

Helper item Q07 of the Run 028 ICM/CICM blueprint (revision 2, module E). This is the only place
where D10's density clause is used. A signed compactly supported test is approximated by a
difference of two family members (E1, with `k ≥ 1`). With uniform local mass bounds, convergence,
Cauchy property and equality of the family integrals extend to all compact tests (E2–E4), and
equality on the family determines measures that are finite on compacts (E5).
-/

public section

namespace GreensCDRP

open MeasureTheory Filter Topology

/-- E1 (D10, `k ≥ 1`): a signed test supported in `[-k, k]` is `ε`-close to `φ i - φ j`,
with the error supported in `[-k, k]`. -/
theorem IsICMTestFamily.exists_sub_approx {φ : ℕ → ℝ → ℝ} (hφ : IsICMTestFamily φ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) {k : ℕ} (hk : 1 ≤ k)
    (hsupp : tsupport ψ ⊆ Set.Icc (-(k : ℝ)) k) {ε : ℝ} (hε : 0 < ε) :
    ∃ i j : ℕ, ∀ x, |ψ x - (φ i x - φ j x)| ≤ ε * (Set.Icc (-(k : ℝ)) k).indicator 1 x := by
  have hp : tsupport (fun x => max (ψ x) 0) ⊆ Set.Icc (-(k : ℝ)) k :=
    (tsupport_comp_subset (g := fun t : ℝ => max t 0) (by simp) ψ).trans hsupp
  have hm : tsupport (fun x => max (-ψ x) 0) ⊆ Set.Icc (-(k : ℝ)) k :=
    (tsupport_comp_subset (g := fun t : ℝ => max (-t) 0) (by simp) ψ).trans hsupp
  obtain ⟨i, hi, hiε⟩ := hφ.2 k hk (fun x => max (ψ x) 0) (hψ.max continuous_const)
    (fun _ => le_max_right _ _) hp (ε / 2) (by linarith)
  obtain ⟨j, hj, hjε⟩ := hφ.2 k hk (fun x => max (-ψ x) 0) (hψ.neg.max continuous_const)
    (fun _ => le_max_right _ _) hm (ε / 2) (by linarith)
  refine ⟨i, j, fun x => ?_⟩
  by_cases hx : x ∈ Set.Icc (-(k : ℝ)) k
  · rw [Set.indicator_of_mem hx, Pi.one_apply, mul_one]
    have h1 := hiε x
    have h2 := hjε x
    have h3 : max (ψ x) 0 - max (-ψ x) 0 = ψ x := max_zero_sub_eq_self (ψ x)
    rw [abs_lt] at h1 h2
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · rw [Set.indicator_of_notMem hx, mul_zero]
    have h1 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)
    have h2 : φ i x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hi h)
    have h3 : φ j x = 0 := image_eq_zero_of_notMem_tsupport fun h => hx (hj h)
    rw [h1, h2, h3]
    simp

/-- E2 (D10): convergence of the family integrals extends to every compact test. -/
theorem IsICMTestFamily.tendsto_integral {φ : ℕ → ℝ → ℝ} (hφ : IsICMTestFamily φ)
    {μ : ℕ → Measure ℝ} {ν : Measure ℝ}
    (hμ : ∀ n, IsFiniteMeasureOnCompacts (μ n)) (hν : IsFiniteMeasureOnCompacts ν)
    (hmass : ∀ k : ℕ, ∃ C : ℝ, ∀ n, (μ n).real (Set.Icc (-(k : ℝ)) k) ≤ C)
    (hconv : ∀ j, Tendsto (fun n => ∫ x, φ j x ∂μ n) atTop (𝓝 (∫ x, φ j x ∂ν)))
    {ψ : ℝ → ℝ} (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) :
    Tendsto (fun n => ∫ x, ψ x ∂μ n) atTop (𝓝 (∫ x, ψ x ∂ν)) := by
  obtain ⟨k, hk, hsupp⟩ := exists_nat_tsupport_subset_Icc hψs
  obtain ⟨C₀, hC₀⟩ := hmass k
  have hφi : ∀ (ρ : Measure ℝ), IsFiniteMeasureOnCompacts ρ → ∀ j, Integrable (φ j) ρ :=
    fun _ _ j => (hφ.1 j).1.integrable_of_hasCompactSupport (hφ.1 j).2.2
  have hψi : ∀ (ρ : Measure ℝ), IsFiniteMeasureOnCompacts ρ → Integrable ψ ρ :=
    fun _ _ => hψc.integrable_of_hasCompactSupport hψs
  refine tendsto_of_forall_approx fun ε hε => ?_
  have hC : 0 ≤ max C₀ 0 := le_max_right _ _
  have hV : 0 ≤ ν.real (Set.Icc (-(k : ℝ)) k) := measureReal_nonneg
  have hpos : 0 < max C₀ 0 + ν.real (Set.Icc (-(k : ℝ)) k) + 1 := by linarith
  have hδ : 0 < ε / (max C₀ 0 + ν.real (Set.Icc (-(k : ℝ)) k) + 1) := div_pos hε hpos
  obtain ⟨i, j, hij⟩ := hφ.exists_sub_approx hψc hk hsupp hδ
  have hfin : ∀ (ρ : Measure ℝ), IsFiniteMeasureOnCompacts ρ →
      ρ (Set.Icc (-(k : ℝ)) k) ≠ ⊤ := fun _ _ => isCompact_Icc.measure_lt_top.ne
  have hδC : ∀ c, 0 ≤ c → c ≤ max C₀ 0 + ν.real (Set.Icc (-(k : ℝ)) k) + 1 →
      ε / (max C₀ 0 + ν.real (Set.Icc (-(k : ℝ)) k) + 1) * c ≤ ε := by
    intro c _ hc
    calc ε / (max C₀ 0 + ν.real (Set.Icc (-(k : ℝ)) k) + 1) * c
        ≤ ε / (max C₀ 0 + ν.real (Set.Icc (-(k : ℝ)) k) + 1) *
            (max C₀ 0 + ν.real (Set.Icc (-(k : ℝ)) k) + 1) :=
          mul_le_mul_of_nonneg_left hc hδ.le
      _ = ε := div_mul_cancel₀ ε hpos.ne'
  refine ⟨fun n => ∫ x, φ i x ∂μ n - ∫ x, φ j x ∂μ n, ∫ x, φ i x ∂ν - ∫ x, φ j x ∂ν,
    (hconv i).sub (hconv j), fun n => ?_, ?_⟩
  · beta_reduce
    rw [← integral_sub (hφi _ (hμ n) i) (hφi _ (hμ n) j)]
    refine (abs_integral_sub_le_of_le_indicator (hψi _ (hμ n))
      ((hφi _ (hμ n) i).sub (hφi _ (hμ n) j)) measurableSet_Icc (hfin _ (hμ n)) hij).trans ?_
    have hn : (μ n).real (Set.Icc (-(k : ℝ)) k) ≤ max C₀ 0 := (hC₀ n).trans (le_max_left _ _)
    exact hδC _ measureReal_nonneg (by linarith)
  · rw [← integral_sub (hφi _ hν i) (hφi _ hν j)]
    refine (abs_integral_sub_le_of_le_indicator (hψi _ hν)
      ((hφi _ hν i).sub (hφi _ hν j)) measurableSet_Icc (hfin _ hν) hij).trans ?_
    exact hδC _ hV (by linarith)

/-- E3 (D10): the Cauchy property of the family integrals extends to every compact test. -/
theorem IsICMTestFamily.cauchySeq_integral {φ : ℕ → ℝ → ℝ} (hφ : IsICMTestFamily φ)
    {μ : ℕ → Measure ℝ} (hμ : ∀ n, IsFiniteMeasureOnCompacts (μ n))
    (hmass : ∀ k : ℕ, ∃ C : ℝ, ∀ n, (μ n).real (Set.Icc (-(k : ℝ)) k) ≤ C)
    (hcauchy : ∀ j, CauchySeq fun n => ∫ x, φ j x ∂μ n)
    {ψ : ℝ → ℝ} (hψc : Continuous ψ) (hψs : HasCompactSupport ψ) :
    CauchySeq fun n => ∫ x, ψ x ∂μ n := by
  obtain ⟨k, hk, hsupp⟩ := exists_nat_tsupport_subset_Icc hψs
  obtain ⟨C₀, hC₀⟩ := hmass k
  have hφi : ∀ (ρ : Measure ℝ), IsFiniteMeasureOnCompacts ρ → ∀ j, Integrable (φ j) ρ :=
    fun _ _ j => (hφ.1 j).1.integrable_of_hasCompactSupport (hφ.1 j).2.2
  have hψi : ∀ (ρ : Measure ℝ), IsFiniteMeasureOnCompacts ρ → Integrable ψ ρ :=
    fun _ _ => hψc.integrable_of_hasCompactSupport hψs
  refine cauchySeq_of_forall_approx fun ε hε => ?_
  have hC : 0 ≤ max C₀ 0 := le_max_right _ _
  have hpos : 0 < max C₀ 0 + 1 := by linarith
  have hδ : 0 < ε / (max C₀ 0 + 1) := div_pos hε hpos
  obtain ⟨i, j, hij⟩ := hφ.exists_sub_approx hψc hk hsupp hδ
  have hfin : ∀ (ρ : Measure ℝ), IsFiniteMeasureOnCompacts ρ →
      ρ (Set.Icc (-(k : ℝ)) k) ≠ ⊤ := fun _ _ => isCompact_Icc.measure_lt_top.ne
  have hδC : ∀ c, c ≤ max C₀ 0 + 1 → ε / (max C₀ 0 + 1) * c ≤ ε := by
    intro c hc
    calc ε / (max C₀ 0 + 1) * c
        ≤ ε / (max C₀ 0 + 1) * (max C₀ 0 + 1) :=
          mul_le_mul_of_nonneg_left hc hδ.le
      _ = ε := div_mul_cancel₀ ε hpos.ne'
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (hcauchy i)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (hcauchy j)
  have hv : Tendsto (fun n => ∫ x, φ i x ∂μ n - ∫ x, φ j x ∂μ n)
      atTop (𝓝 (a - b)) := ha.sub hb
  refine ⟨fun n => ∫ x, φ i x ∂μ n - ∫ x, φ j x ∂μ n,
    hv.cauchySeq, fun n => ?_⟩
  beta_reduce
  rw [← integral_sub (hφi _ (hμ n) i) (hφi _ (hμ n) j)]
  refine (abs_integral_sub_le_of_le_indicator (hψi _ (hμ n))
    ((hφi _ (hμ n) i).sub (hφi _ (hμ n) j)) measurableSet_Icc (hfin _ (hμ n)) hij).trans ?_
  have hn : (μ n).real (Set.Icc (-(k : ℝ)) k) ≤ max C₀ 0 :=
    (hC₀ n).trans (le_max_left _ _)
  exact hδC _ (by linarith)

/-- E4 (D10): equality of the family integrals extends to every compact test. -/
theorem IsICMTestFamily.integral_eq {φ : ℕ → ℝ → ℝ} (hφ : IsICMTestFamily φ) {μ ν : Measure ℝ}
    (hμ : IsFiniteMeasureOnCompacts μ) (hν : IsFiniteMeasureOnCompacts ν)
    (h : ∀ j, ∫ x, φ j x ∂μ = ∫ x, φ j x ∂ν) {ψ : ℝ → ℝ} (hψc : Continuous ψ)
    (hψs : HasCompactSupport ψ) : ∫ x, ψ x ∂μ = ∫ x, ψ x ∂ν := by
  have ht := hφ.tendsto_integral (μ := fun _ => μ) (ν := ν) (fun _ => hμ) hν
    (fun k => ⟨μ.real (Set.Icc (-(k : ℝ)) k), fun _ => le_rfl⟩)
    (fun j => by rw [← h j]; exact tendsto_const_nhds) hψc hψs
  exact tendsto_nhds_unique tendsto_const_nhds ht

/-- E5 (D10): measures finite on compacts with equal family integrals are equal. -/
theorem IsICMTestFamily.measure_eq {φ : ℕ → ℝ → ℝ} (hφ : IsICMTestFamily φ) {μ ν : Measure ℝ}
    (hμ : IsFiniteMeasureOnCompacts μ) (hν : IsFiniteMeasureOnCompacts ν)
    (h : ∀ j, ∫ x, φ j x ∂μ = ∫ x, φ j x ∂ν) : μ = ν := by
  have := hμ
  have := hν
  exact Measure.ext_of_integral_eq_on_compactlySupported fun f =>
    hφ.integral_eq hμ hν h f.continuous f.hasCompactSupport

end GreensCDRP

end
