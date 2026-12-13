module

public import Mathlib

/-! Stationary integrable boundary terms in the lattice input for Appendix B, `lm:Bus54`. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ErgodicTheory

private theorem summable_thresholds {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → ℝ) (hg : Integrable g μ) (hpos : ∀ ω, 0 ≤ g ω) :
    (∑' n : ℕ, μ {ω | (n + 1 : ℝ) < g ω}) < ∞ := by
  let s := fun n : ℕ => {ω | (n + 1 : ℝ) < g ω}
  have hs : ∀ n, NullMeasurableSet (s n) μ := fun n =>
    nullMeasurableSet_lt aemeasurable_const hg.aemeasurable
  have hcount (ω : Ω) :
      (∑' n : ℕ, (s n).indicator (fun _ => (1 : ℝ≥0∞)) ω) ≤
        ENNReal.ofReal (g ω + 1) := by
    have hz : ∀ n ∉ Finset.range ⌈g ω⌉₊,
        (s n).indicator (fun _ => (1 : ℝ≥0∞)) ω = 0 := by
      intro n hn
      apply Set.indicator_of_notMem
      change ¬ (n + 1 : ℝ) < g ω
      have hn' : ⌈g ω⌉₊ ≤ n := by simpa using hn
      have hb := Nat.le_of_ceil_le hn'
      linarith
    rw [tsum_eq_sum hz]
    calc
      _ ≤ ∑ _n ∈ Finset.range ⌈g ω⌉₊, (1 : ℝ≥0∞) := by
        apply Finset.sum_le_sum
        intro n _
        by_cases h : ω ∈ s n <;> simp only [Set.indicator_apply, h, ite_true, ite_false, le_refl, zero_le]
      _ = ENNReal.ofReal (⌈g ω⌉₊ : ℝ) := by simp
      _ ≤ ENNReal.ofReal (g ω + 1) :=
        ENNReal.ofReal_le_ofReal (Nat.ceil_lt_add_one (hpos ω)).le
  calc
    _ = ∫⁻ ω, ∑' n : ℕ, (s n).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by
      rw [lintegral_tsum]
      · congr 1
        funext n
        simp only [lintegral_indicator_const₀ (hs n), one_mul]
        rfl
      · intro n
        exact aemeasurable_const.indicator₀ (hs n)
    _ ≤ ∫⁻ ω, ENNReal.ofReal (g ω + 1) ∂μ := lintegral_mono hcount
    _ < ∞ := lt_of_le_of_lt (lintegral_mono (fun ω => Real.ofReal_le_enorm (g ω + 1)))
      (hg.add (integrable_const 1)).hasFiniteIntegral

/-- Integrable stationary boundary values grow sublinearly, as used in the
boundary-term step of the proof of `lm:Bus54`. -/
theorem stationary_boundary_sublinear
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : ℕ → Ω → Ω) (hT : ∀ n, MeasurePreserving (T n) μ μ)
    (f : Ω → ℝ) (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto
      (fun n => |f (T n ω)| / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  -- Count integer thresholds under the integral for each positive tolerance.
  have hε (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
        |f (T n ω)| / ((n + 1 : ℕ) : ℝ) ≤ ε := by
    have hs := summable_thresholds μ (fun ω => |f ω| / ε)
      (hf.abs.div_const ε) (fun ω => div_nonneg (abs_nonneg _) hε.le)
    have ht : (∑' n : ℕ, μ {ω | ε <
        |f (T n ω)| / ((n + 1 : ℕ) : ℝ)}) < ∞ := by
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n => ?_) hs
      have heq : {ω | ε < |f (T n ω)| / ((n + 1 : ℕ) : ℝ)} =
          T n ⁻¹' {ω | (n + 1 : ℝ) < |f ω| / ε} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_preimage, lt_div_iff₀ hε,
          lt_div_iff₀ (show (0 : ℝ) < ((n + 1 : ℕ) : ℝ) by positivity)]
        push_cast
        rw [mul_comm]
      rw [heq]
      exact (hT n).measure_preimage_le _
    -- First Borel–Cantelli leaves only finitely many exceedances.
    filter_upwards [ae_eventually_notMem ht.ne] with ω hω
    filter_upwards [hω] with n hn
    exact le_of_not_gt hn
  -- A countable sequence of tolerances gives convergence on one full event.
  have hall := ae_all_iff.mpr (fun k : ℕ => hε ((k + 1 : ℝ)⁻¹) (by positivity))
  filter_upwards [hall] with ω hω
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall (fun n =>
      ha.trans_le (div_nonneg (abs_nonneg _) (by positivity)))
  · intro b hb
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hb
    filter_upwards [hω k] with n hn
    exact hn.trans_lt (by simpa only [one_div] using hk)

end ErgodicTheory
