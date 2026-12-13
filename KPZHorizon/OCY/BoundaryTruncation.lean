module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Data.PNat.Interval
import Mathlib.Tactic

/-! Truncation estimates for H `lem:L1conv_bd`, with the separate independence
premises retained as in KH-E51. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace KPZHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- H `lem:L1conv_bd`, KH-E51: positive-part tails are integrable, bounded
by the first moment, and their means vanish along natural truncation levels. -/
theorem boundary_tail_mean_tendsto [IsFiniteMeasure P] {F : Ω → ℝ}
    (hF : Integrable F P) (hF0 : ∀ᵐ ω ∂P, 0 ≤ F ω) :
    (∀ M : ℕ, Integrable (fun ω => max (F ω - M) 0) P) ∧
      (∀ M : ℕ, 0 ≤ (∫ ω, max (F ω - M) 0 ∂P) ∧
        (∫ ω, max (F ω - M) 0 ∂P) ≤ ∫ ω, F ω ∂P) ∧
      Tendsto (fun M : ℕ => ∫ ω, max (F ω - M) 0 ∂P) atTop (𝓝 0) := by
  have hb (M : ℕ) : ∀ᵐ ω ∂P, max (F ω - M) 0 ≤ F ω := by
    filter_upwards [hF0] with ω hω
    exact max_le (sub_le_self _ (Nat.cast_nonneg M)) hω
  have hi (M : ℕ) : Integrable (fun ω => max (F ω - M) 0) P := by
    apply hF.mono' ((hF.aestronglyMeasurable.sub aestronglyMeasurable_const).sup
      aestronglyMeasurable_const)
    filter_upwards [hb M] with ω hω
    change ‖max (F ω - M) 0‖ ≤ F ω
    rwa [Real.norm_eq_abs, abs_of_nonneg (le_max_right (F ω - M) 0)]
  refine ⟨hi, fun M => ⟨integral_nonneg (fun _ => le_max_right _ _),
    integral_mono_ae (hi M) hF (hb M)⟩, ?_⟩
  -- Dominated convergence under the probability measure removes the tail.
  have ht := tendsto_integral_of_dominated_convergence (μ := P) (f := fun _ => (0 : ℝ))
    F (fun M => (hi M).aestronglyMeasurable) hF (fun M => by
      filter_upwards [hb M] with ω hω
      simpa only [Real.norm_eq_abs, abs_of_nonneg (le_max_right (F ω - M) 0)] using hω)
    (Eventually.of_forall fun ω => ?_)
  · simpa only [integral_zero] using ht
  · apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (F ω))]
      with M hM
    exact (max_eq_right (sub_nonpos.mpr hM)).symm

/-- H `lem:L1conv_bd`, KH-E51: separate independence makes the product
with the absolute kernel difference integrable; independence of the pair is unnecessary. -/
theorem boundary_difference_integrable {F A B : Ω → ℝ}
    (hF : Integrable F P) (hA : Integrable A P) (hB : Integrable B P)
    (hF0 : ∀ᵐ ω ∂P, 0 ≤ F ω) (hFA : IndepFun F A P) (hFB : IndepFun F B P) :
    Integrable (fun ω => F ω * |A ω - B ω|) P := by
  have hi := ((hFA.integrable_mul hF hA).sub (hFB.integrable_mul hF hB)).abs
  apply hi.congr
  filter_upwards [hF0] with ω hω
  simp only [Pi.sub_apply, Pi.mul_apply, ← mul_sub, abs_mul, abs_of_nonneg hω]

/-- H `lem:L1conv_bd`, KH-E51: truncate the datum before estimating the
coupled difference, factoring each tail product with its own independence premise. -/
theorem boundary_truncation_estimate [IsFiniteMeasure P] {F A B : Ω → ℝ}
    (hF : Integrable F P) (hA : Integrable A P) (hB : Integrable B P)
    (hF0 : ∀ᵐ ω ∂P, 0 ≤ F ω)
    (hA0 : ∀ᵐ ω ∂P, 0 ≤ A ω) (hB0 : ∀ᵐ ω ∂P, 0 ≤ B ω)
    (hFA : IndepFun F A P) (hFB : IndepFun F B P) (M : ℝ) (hM : 0 ≤ M) :
    (∫ ω, F ω * |A ω - B ω| ∂P) ≤
      M * (∫ ω, |A ω - B ω| ∂P) +
        (∫ ω, max (F ω - M) 0 ∂P) * ((∫ ω, A ω ∂P) + ∫ ω, B ω ∂P) := by
  let T : Ω → ℝ := fun ω => max (F ω - M) 0
  have hT : Integrable T P := by
    apply hF.mono' ((hF.aestronglyMeasurable.sub aestronglyMeasurable_const).sup
      aestronglyMeasurable_const)
    filter_upwards [hF0] with ω hω
    change ‖max (F ω - M) 0‖ ≤ F ω
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right (F ω - M) 0)]
    exact max_le (sub_le_self _ hM) hω
  have hTA : IndepFun T A P :=
    hFA.comp ((measurable_id.sub measurable_const).max measurable_const) measurable_id
  have hTB : IndepFun T B P :=
    hFB.comp ((measurable_id.sub measurable_const).max measurable_const) measurable_id
  have hI := boundary_difference_integrable hF hA hB hF0 hFA hFB
  have hG : Integrable (fun ω => |A ω - B ω|) P := (hA.sub hB).abs
  have hTAi : Integrable (fun ω => T ω * A ω) P := hTA.integrable_mul hT hA
  have hTBi : Integrable (fun ω => T ω * B ω) P := hTB.integrable_mul hT hB
  -- Pointwise truncation uses only positivity and the triangle inequality.
  have hb : ∀ᵐ ω ∂P, F ω * |A ω - B ω| ≤
      M * |A ω - B ω| + T ω * A ω + T ω * B ω := by
    filter_upwards [hA0, hB0] with ω hωA hωB
    have htail : F ω ≤ M + T ω := by
      dsimp [T]
      linarith only [le_max_left (F ω - M) 0]
    have hdiff : |A ω - B ω| ≤ A ω + B ω := by
      exact (abs_sub (A ω) (B ω)).trans_eq
        (by rw [abs_of_nonneg hωA, abs_of_nonneg hωB])
    have hT0 : 0 ≤ T ω := le_max_right _ _
    nlinarith only [mul_le_mul_of_nonneg_right htail (abs_nonneg (A ω - B ω)),
      mul_le_mul_of_nonneg_left hdiff hT0]
  have hi := integral_mono_ae hI (((hG.const_mul M).add hTAi).add hTBi) hb
  rw [integral_add' ((hG.const_mul M).add hTAi) hTBi,
    integral_add' (hG.const_mul M) hTAi, integral_const_mul,
    hTA.integral_fun_mul_eq_mul_integral hT.aestronglyMeasurable hA.aestronglyMeasurable,
    hTB.integral_fun_mul_eq_mul_integral hT.aestronglyMeasurable hB.aestronglyMeasurable] at hi
  dsimp only [T] at hi
  linarith only [hi]

/-- H `lem:L1conv_bd`, KH-E51: kernel errors converge after spatial
integration when their nonnegative means converge with an integrable weight. -/
theorem boundary_kernel_difference_tendsto
    {w p : ℝ → ℝ} {pN G : ℕ+ → ℝ → ℝ}
    (hw : ∀ x, 1 ≤ w x) (hp0 : ∀ x, 0 ≤ p x) (hpN0 : ∀ N x, 0 ≤ pN N x)
    (hp : AEStronglyMeasurable p volume)
    (hG : ∀ N, AEStronglyMeasurable (G N) volume)
    (hG0 : ∀ N x, 0 ≤ G N x) (hGb : ∀ N x, G N x ≤ pN N x + p x)
    (hGt : ∀ x, Tendsto (fun N => G N x) atTop (𝓝 0))
    (hwp : Integrable (fun x => w x * p x))
    (hwpN : ∀ᶠ N in atTop, Integrable (fun x => w x * pN N x))
    (hd : Tendsto (fun N => ∫ x, w x * |pN N x - p x|) atTop (𝓝 0)) :
    (∀ᶠ N in atTop, Integrable (G N)) ∧
      Tendsto (fun N => ∫ x, G N x) atTop (𝓝 0) := by
  have hpi : Integrable p := by
    apply hwp.mono' hp
    exact Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hp0 x)]
      exact le_mul_of_one_le_left (hp0 x) (hw x)
  have hmin (N : ℕ+) : Integrable (fun x => min (G N x) (2 * p x)) := by
    apply (hpi.const_mul 2).mono' ((hG N).inf (hp.const_mul 2))
    exact Eventually.of_forall fun x => by
      change ‖min (G N x) (2 * p x)‖ ≤ 2 * p x
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hG0 N x) (mul_nonneg (by norm_num) (hp0 x)))]
      exact min_le_right _ _
  -- Clip at the fixed integrable bound 2p before applying dominated convergence.
  have hclip : Tendsto (fun N => ∫ x, min (G N x) (2 * p x)) atTop (𝓝 0) := by
    have ht := tendsto_integral_filter_of_dominated_convergence
      (μ := volume) (f := fun _ => (0 : ℝ)) (fun x => 2 * p x)
      (Eventually.of_forall fun N => (hmin N).aestronglyMeasurable)
      (Eventually.of_forall fun N => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hG0 N x) (mul_nonneg (by norm_num) (hp0 x)))]
        exact min_le_right _ _) (hpi.const_mul 2)
      (Eventually.of_forall fun x => by
        simpa only [min_eq_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hp0 x))] using
          (hGt x).min (tendsto_const_nhds (x := 2 * p x)))
    simpa only [integral_zero] using ht
  have hi : ∀ᶠ N in atTop, Integrable (G N) ∧
      Integrable (fun x => w x * |pN N x - p x|) := by
    filter_upwards [hwpN] with N hN
    constructor
    · apply (hN.add hwp).mono' (hG N)
      exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hG0 N x)]
        exact (hGb N x).trans (add_le_add
          (le_mul_of_one_le_left (hpN0 N x) (hw x))
          (le_mul_of_one_le_left (hp0 x) (hw x)))
    · apply (hN.sub hwp).abs.congr
      exact Eventually.of_forall fun x => by
        simp only [Pi.sub_apply, ← mul_sub, abs_mul,
          abs_of_nonneg (le_trans zero_le_one (hw x))]
  refine ⟨hi.mono fun _ h => h.1, ?_⟩
  apply squeeze_zero' (Eventually.of_forall fun N => integral_nonneg (hG0 N))
    (g := fun N => (∫ x, min (G N x) (2 * p x)) + ∫ x, w x * |pN N x - p x|)
  · filter_upwards [hi] with N hN
    rw [← integral_add (hmin N) hN.2]
    apply integral_mono_ae hN.1 ((hmin N).add hN.2)
    exact Eventually.of_forall fun x => by
      change G N x ≤ min (G N x) (2 * p x) + w x * |pN N x - p x|
      have hdiff : G N x ≤ 2 * p x + |pN N x - p x| := by
        linarith only [hGb N x, le_abs_self (pN N x - p x)]
      have hweight := le_mul_of_one_le_left (abs_nonneg (pN N x - p x)) (hw x)
      by_cases h : G N x ≤ 2 * p x
      · rw [min_eq_left h]
        linarith only [hweight, abs_nonneg (pN N x - p x)]
      · rw [min_eq_right (le_of_not_ge h)]
        exact hdiff.trans (add_le_add le_rfl hweight)
  · simpa only [add_zero] using hclip.add hd

/-- H `lem:L1conv_bd`, KH-E51: a pointwise vanishing tail bounded by the
data weight also vanishes when integrated against the limiting mean kernel. -/
theorem boundary_weighted_tail_tendsto {w p : ℝ → ℝ} {m : ℕ → ℝ → ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hm0 : ∀ M x, 0 ≤ m M x)
    (hmb : ∀ M x, m M x ≤ w x)
    (hm : ∀ M, AEStronglyMeasurable (fun x => m M x * p x) volume)
    (hwp : Integrable (fun x => w x * p x))
    (hmt : ∀ x, Tendsto (fun M => m M x) atTop (𝓝 0)) :
    (∀ M, Integrable (fun x => m M x * p x)) ∧
      Tendsto (fun M => ∫ x, m M x * p x) atTop (𝓝 0) := by
  have hb (M : ℕ) : ∀ᵐ x ∂volume, ‖m M x * p x‖ ≤ w x * p x :=
    Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hm0 M x) (hp0 x))]
      exact mul_le_mul_of_nonneg_right (hmb M x) (hp0 x)
  refine ⟨fun M => hwp.mono' (hm M) (hb M), ?_⟩
  have ht := tendsto_integral_of_dominated_convergence
    (μ := volume) (f := fun _ => (0 : ℝ)) (fun x => w x * p x)
    hm hwp hb (Eventually.of_forall fun x => by
      simpa only [zero_mul] using (hmt x).mul_const (p x))
  simpa only [integral_zero] using ht

end KPZHorizon

end
