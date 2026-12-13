module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support
import Mathlib

/-!
# Gaussian weights and cutoffs on the real line

Helper item Q03 of the Run 028 ICM/CICM blueprint (revision 2, module C). Finiteness on compacts
from a finite Gaussian integral, integrability from a finite lower integral, windows containing
compact supports, a local mass bound, the explicit cutoff `max 0 (min 1 (K + 1 - |y|))`, the
two-sided Gaussian tail bound (slip L1), and an integral bound by an indicator.
-/

public section

namespace GreensCDRP

open MeasureTheory Filter Topology
open scoped ENNReal

/-- C1: a finite Gaussian lower integral makes a measure finite on compact sets. -/
theorem isFiniteMeasureOnCompacts_of_lintegral_exp_lt_top {μ : Measure ℝ} {a : ℝ}
    (h : ∫⁻ x, ENNReal.ofReal (Real.exp (-(a * x ^ 2))) ∂μ < ∞) :
    IsFiniteMeasureOnCompacts μ := by
  constructor
  intro K hK
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hK.isBounded
  let c := ENNReal.ofReal (Real.exp (-(|a| * R ^ 2)))
  have hc : c ≠ 0 := by simp [c, Real.exp_pos]
  have hf : AEMeasurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-(a * x ^ 2)))) μ := by fun_prop
  apply lt_of_le_of_lt (measure_mono (show K ⊆ {x | c ≤ ENNReal.ofReal (Real.exp (-(a * x ^ 2)))} from ?_))
    ((meas_ge_le_lintegral_div hf hc ENNReal.ofReal_ne_top).trans_lt (ENNReal.div_lt_top h.ne hc))
  intro x hx
  have hxR : |x| ≤ R := by simpa [Real.dist_eq] using hR hx
  have hx2 : x ^ 2 ≤ R ^ 2 := by nlinarith [abs_nonneg x, sq_abs x]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.2
  have ha := le_abs_self a
  have hmul := mul_le_mul_of_nonneg_right ha (sq_nonneg x)
  have hmul2 := mul_le_mul_of_nonneg_left hx2 (abs_nonneg a)
  linarith

/-- C2: a continuous nonnegative function with finite lower integral is integrable. -/
theorem integrable_of_lintegral_ofReal_lt_top {μ : Measure ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (h0 : ∀ x, 0 ≤ g x) (h : ∫⁻ x, ENNReal.ofReal (g x) ∂μ < ∞) : Integrable g μ := by
  exact ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).2 h⟩

/-- C3: a compact support lies in a window `[-k, k]` with `k ≥ 1`. -/
theorem exists_nat_tsupport_subset_Icc {ψ : ℝ → ℝ} (h : HasCompactSupport ψ) :
    ∃ k : ℕ, 1 ≤ k ∧ tsupport ψ ⊆ Set.Icc (-(k : ℝ)) k := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 h.isCompact.isBounded
  obtain ⟨k, hk⟩ := exists_nat_ge (max R 1)
  refine ⟨k, ?_, ?_⟩
  · exact_mod_cast (le_max_right R 1).trans hk
  · intro x hx
    have hxR : |x| ≤ R := by simpa [Real.dist_eq] using hR hx
    exact abs_le.1 (hxR.trans ((le_max_left R 1).trans hk))

/-- C4: a compact set lies in a window `[-(m + 1), m + 1]`. -/
theorem exists_nat_subset_Icc_succ {K : Set ℝ} (hK : IsCompact K) :
    ∃ m : ℕ, K ⊆ Set.Icc (-(m + 1 : ℝ)) (m + 1) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hK.isBounded
  obtain ⟨m, hm⟩ := exists_nat_ge R
  refine ⟨m, ?_⟩
  intro x hx
  have hxR : |x| ≤ R := by simpa [Real.dist_eq] using hR hx
  apply abs_le.1
  linarith

/-- C5: the local mass bound `μ [-k, k] ≤ exp (b k²) ∫ exp (-b y²) dμ`. -/
theorem measureReal_Icc_le_exp_mul_integral {μ : Measure ℝ} [IsFiniteMeasureOnCompacts μ]
    {b : ℝ} (hb : 0 ≤ b) (hint : Integrable (fun y => Real.exp (-(b * y ^ 2))) μ) (k : ℕ) :
    μ.real (Set.Icc (-(k : ℝ)) k) ≤
      Real.exp (b * (k : ℝ) ^ 2) * ∫ y, Real.exp (-(b * y ^ 2)) ∂μ := by
  have hi : Integrable ((Set.Icc (-(k : ℝ)) k).indicator (fun _ : ℝ => (1 : ℝ))) μ :=
    (integrableOn_const (isCompact_Icc.measure_lt_top.ne)).integrable_indicator measurableSet_Icc
  rw [← integral_indicator_one measurableSet_Icc, ← integral_const_mul]
  apply integral_mono hi (hint.const_mul _)
  intro y
  by_cases hy : y ∈ Set.Icc (-(k : ℝ)) k
  · rw [Set.indicator_of_mem hy]
    have hy2 : y ^ 2 ≤ (k : ℝ) ^ 2 := by
      have habs := abs_le.2 hy
      nlinarith [sq_abs y, abs_nonneg y, Nat.cast_nonneg (α := ℝ) k]
    change 1 ≤ Real.exp (b * (k : ℝ) ^ 2) * Real.exp (-(b * y ^ 2))
    rw [← Real.exp_add, ← Real.exp_zero]
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg hb (sub_nonneg.2 hy2)]
  · rw [Set.indicator_of_notMem hy]
    positivity

/-- C6: the cutoff is continuous. -/
theorem continuous_cutoff (K : ℝ) : Continuous fun y : ℝ => max 0 (min 1 (K + 1 - |y|)) :=
  by
  fun_prop

/-- C7: the cutoff is nonnegative. -/
theorem cutoff_nonneg (K y : ℝ) : 0 ≤ max 0 (min 1 (K + 1 - |y|)) := by
  exact le_max_left _ _

/-- C8: the cutoff is at most one. -/
theorem cutoff_le_one (K y : ℝ) : max 0 (min 1 (K + 1 - |y|)) ≤ 1 := by
  exact max_le zero_le_one (min_le_left _ _)

/-- C9: the cutoff equals one on `[-K, K]`. -/
theorem cutoff_eq_one {K y : ℝ} (h : |y| ≤ K) : max 0 (min 1 (K + 1 - |y|)) = 1 := by
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- C10: the cutoff has compact support. -/
theorem hasCompactSupport_cutoff (K : ℝ) :
    HasCompactSupport fun y : ℝ => max 0 (min 1 (K + 1 - |y|)) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(K + 1)) (b := K + 1))
  intro y hy
  have hn : max 0 (min 1 (K + 1 - |y|)) ≠ 0 := hy
  have hp : 0 < K + 1 - |y| := by
    by_contra hnpos
    have hh : min 1 (K + 1 - |y|) ≤ 0 := (min_le_right _ _).trans (le_of_not_gt hnpos)
    exact hn (max_eq_left hh)
  exact abs_le.1 (by linarith)

/-- C11: at each point, the cutoffs with `K = 0, 1, 2, …` tend to one. -/
theorem tendsto_cutoff (y : ℝ) :
    Tendsto (fun K : ℕ => max 0 (min 1 ((K : ℝ) + 1 - |y|))) atTop (𝓝 1) := by
  obtain ⟨n, hn⟩ := exists_nat_ge |y|
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with m hm
  symm
  apply cutoff_eq_one
  exact hn.trans (by exact_mod_cast hm)

/-- C12: the two-sided Gaussian tail bound (slip L1): off the cutoff,
`exp (-a y²) ≤ exp (-(a - b) K²) exp (-b y²)`. -/
theorem exp_mul_one_sub_cutoff_le {a b K y : ℝ} (hba : b ≤ a) (hK : 0 ≤ K) :
    Real.exp (-(a * y ^ 2)) * (1 - max 0 (min 1 (K + 1 - |y|))) ≤
      Real.exp (-((a - b) * K ^ 2)) * Real.exp (-(b * y ^ 2)) := by
  rcases le_or_gt |y| K with hy | hy
  · have h1 : max 0 (min 1 (K + 1 - |y|)) = 1 := by
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
    rw [h1, sub_self, mul_zero]
    positivity
  · have h1 : 1 - max 0 (min 1 (K + 1 - |y|)) ≤ 1 := by
      have : 0 ≤ max 0 (min 1 (K + 1 - |y|)) := le_max_left _ _
      linarith
    have hK2 : K ^ 2 ≤ y ^ 2 := by
      rw [← sq_abs y]
      exact pow_le_pow_left₀ hK hy.le 2
    have h3 := mul_le_mul_of_nonneg_left hK2 (sub_nonneg.2 hba)
    have hexp : Real.exp (-(a * y ^ 2)) ≤
        Real.exp (-((a - b) * K ^ 2)) * Real.exp (-(b * y ^ 2)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc Real.exp (-(a * y ^ 2)) * (1 - max 0 (min 1 (K + 1 - |y|)))
        ≤ Real.exp (-(a * y ^ 2)) * 1 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (-(a * y ^ 2)) := mul_one _
      _ ≤ _ := hexp

/-- C13: two integrals differ by at most `ε μ(s)` when the integrands differ by at most `ε 1_s`. -/
theorem abs_integral_sub_le_of_le_indicator {μ : Measure ℝ} {f g : ℝ → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) {ε : ℝ} {s : Set ℝ} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (h : ∀ x, |f x - g x| ≤ ε * s.indicator 1 x) :
    |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ ε * μ.real s := by
  have hi : Integrable (s.indicator (1 : ℝ → ℝ)) μ :=
    (integrableOn_const hμs).integrable_indicator hs
  rw [← integral_sub hf hg]
  have hn := norm_integral_le_of_norm_le (f := fun x => f x - g x) (hi.const_mul ε) (ae_of_all μ (fun x => by simpa [Real.norm_eq_abs] using h x))
  simpa [Real.norm_eq_abs, integral_const_mul, integral_indicator_one hs] using hn

end GreensCDRP

end
