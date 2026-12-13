module

public import GreensCDRP.GaussianAdapters.HeatKernel
public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import GreensCDRP.Analysis.HeatSquareOneStep
import GreensCDRP.Analysis.BetaIntegral
import GreensCDRP.Analysis.HeatMeasurable
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Embedding

/-!
# V3: the Volterra bound for the kernel `β² ρ²`

Interface of helper item V3 (Run 035 plan, revision 2.1, §4.4, `[RC-R1]`, `[RF-RN4]`). For every
`β` there is one monotone finite `K`, chosen before `s`, `y`, `c` and `f`, such that every
measurable `f ≥ 0` on `(s, ∞) × ℝ` with

`f(t, x) ≤ c ρ(t - s, x - y)² + β² ∫_s^t ∫ ρ(t - r, x - z)² f(r, z) dz dr`

and a finite right-hand integral at every point satisfies `f(t, x) ≤ c ρ(t - s, x - y)² K(t - s)`.
Here `c ∈ [0, ∞]`; `c = 0` gives `f = 0`. Deterministic; all in `ℝ≥0∞`.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

private noncomputable def betaFactor (γ : ℝ) : ℝ :=
  ∫ v in Set.Ioo (0 : ℝ) 1, (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ (γ - 1 / 2)

private lemma betaFactor_nonneg (γ : ℝ) : 0 ≤ betaFactor γ := by
  apply setIntegral_nonneg measurableSet_Ioo
  intro v hv
  exact mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hv.2).le _)
    (Real.rpow_nonneg hv.1.le _)

private noncomputable def volterraCoeff (β : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => volterraCoeff β n * (β ^ 2 * betaFactor ((n : ℝ) / 2) /
      (2 * Real.sqrt Real.pi))

private lemma volterraCoeff_nonneg (β : ℝ) (n : ℕ) : 0 ≤ volterraCoeff β n := by
  induction n with
  | zero => exact zero_le_one
  | succ n hn =>
    exact mul_nonneg hn (div_nonneg (mul_nonneg (sq_nonneg β) (betaFactor_nonneg _))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))

/-- `a^{n/2} ≤ b^{n/2}` for `0 ≤ a ≤ b`, with the exponent stated explicitly. -/
private lemma rpow_half_le (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    a ^ ((n : ℝ) / 2) ≤ b ^ ((n : ℝ) / 2) :=
  Real.rpow_le_rpow ha hab (by positivity)

private noncomputable def volterraK (β u : ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (volterraCoeff β n * (max u 0) ^ ((n : ℝ) / 2))

private lemma volterraK_monotone (β : ℝ) : Monotone (volterraK β) := by
  intro u v huv
  apply ENNReal.tsum_le_tsum
  intro n
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ (volterraCoeff_nonneg β n)
  exact rpow_half_le n (le_max_right u 0) (max_le_max huv le_rfl)

private lemma one_le_volterraK (β u : ℝ) : 1 ≤ volterraK β u := by
  have h := ENNReal.le_tsum (f := fun n : ℕ => ENNReal.ofReal
    (volterraCoeff β n * (max u 0) ^ ((n : ℝ) / 2))) 0
  simpa only [volterraK, volterraCoeff, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one,
    ENNReal.ofReal_one] using h

private lemma volterraCoeff_summable (β u : ℝ) (hu : 0 < u) :
    Summable (fun n : ℕ => volterraCoeff β n * u ^ ((n : ℝ) / 2)) := by
  obtain ⟨C, hC⟩ := exists_integral_one_sub_rpow_mul_rpow_le
  have hbase : Filter.Tendsto (fun n : ℕ => 1 + (n : ℝ) / 2)
      Filter.atTop Filter.atTop := by
    exact Filter.tendsto_atTop_add_const_left _ _
      (Filter.Tendsto.atTop_div_const (by norm_num) tendsto_natCast_atTop_atTop)
  have hratio : Filter.Tendsto
      (fun n : ℕ => β ^ 2 * C / (2 * Real.sqrt Real.pi) * u ^ (1 / 2 : ℝ) *
        (1 + (n : ℝ) / 2) ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hbase |>.const_mul
        (β ^ 2 * C / (2 * Real.sqrt Real.pi) * u ^ (1 / 2 : ℝ))
  apply summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num)
  filter_upwards [hratio.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
  have hterm : 0 ≤ volterraCoeff β n * u ^ ((n : ℝ) / 2) :=
    mul_nonneg (volterraCoeff_nonneg β n) (Real.rpow_nonneg hu.le _)
  have hnext : 0 ≤ volterraCoeff β (n + 1) * u ^ (((n + 1 : ℕ) : ℝ) / 2) :=
    mul_nonneg (volterraCoeff_nonneg β (n + 1)) (Real.rpow_nonneg hu.le _)
  rw [Real.norm_eq_abs, abs_of_nonneg hnext, Real.norm_eq_abs, abs_of_nonneg hterm]
  have hb := (hC ((n : ℝ) / 2) (div_nonneg (Nat.cast_nonneg n) (by norm_num))).2
  change betaFactor ((n : ℝ) / 2) ≤ _ at hb
  have hstep : volterraCoeff β (n + 1) * u ^ (((n + 1 : ℕ) : ℝ) / 2) ≤
      (β ^ 2 * C / (2 * Real.sqrt Real.pi) * u ^ (1 / 2 : ℝ) *
        (1 + (n : ℝ) / 2) ^ (-(1 / 2 : ℝ))) *
          (volterraCoeff β n * u ^ ((n : ℝ) / 2)) := by
    rw [volterraCoeff, show (((n + 1 : ℕ) : ℝ) / 2) = (n : ℝ) / 2 + 1 / 2 by push_cast; ring,
      Real.rpow_add hu]
    calc
      _ ≤ volterraCoeff β n *
          (β ^ 2 * (C * (1 + (n : ℝ) / 2) ^ (-(1 / 2 : ℝ))) /
            (2 * Real.sqrt Real.pi)) * (u ^ ((n : ℝ) / 2) * u ^ (1 / 2 : ℝ)) := by
        gcongr
        exact volterraCoeff_nonneg β n
      _ = _ := by ring
  exact hstep.trans (mul_le_mul_of_nonneg_right hn hterm)

private lemma volterraK_lt_top (β u : ℝ) : volterraK β u < ⊤ := by
  have hv : 0 < max u 0 + 1 := by positivity
  have hs := volterraCoeff_summable β (max u 0 + 1) hv
  have hsmall : Summable (fun n : ℕ =>
      volterraCoeff β n * (max u 0) ^ ((n : ℝ) / 2)) := by
    apply Summable.of_nonneg_of_le
      (fun n => mul_nonneg (volterraCoeff_nonneg β n)
        (Real.rpow_nonneg (le_max_right u 0) _)) _ hs
    intro n
    apply mul_le_mul_of_nonneg_left _ (volterraCoeff_nonneg β n)
    exact rpow_half_le n (le_max_right u 0) (by linarith)
  rw [volterraK, ← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (volterraCoeff_nonneg β n)
      (Real.rpow_nonneg (le_max_right u 0) _)) hsmall]
  exact ENNReal.ofReal_lt_top

/-- `ofReal (ρ(g, h)²)` with measurable real maps `g`, `h`, through HK's `measurable_heat`. -/
private lemma heatSq_measurable_comp {α : Type*} [MeasurableSpace α]
    {g h : α → ℝ} (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun a => ENNReal.ofReal (heat (g a) (h a) ^ 2)) :=
  ((measurable_heat.comp (f := fun a => (g a, h a)) (hg.prodMk hh)).pow_const 2).ennreal_ofReal

private noncomputable def volterraOp (β s : ℝ) (g : ℝ → ℝ → ℝ≥0∞)
    (t x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (β ^ 2) * ∫⁻ r in Set.Ioo s t, ∫⁻ z,
    ENNReal.ofReal (heat (t - r) (x - z) ^ 2) * g r z

private lemma volterraOp_mono (β s : ℝ) (g h : ℝ → ℝ → ℝ≥0∞)
    (hgh : ∀ r, s < r → ∀ z, g r z ≤ h r z) (t x : ℝ) :
    volterraOp β s g t x ≤ volterraOp β s h t x := by
  apply mul_le_mul_right
  apply setLIntegral_mono' measurableSet_Ioo
  intro r hr
  apply lintegral_mono
  intro z
  exact mul_le_mul_right (hgh r hr.1 z) _

private lemma volterraOp_source (β s y t x d : ℝ) (hd : 0 ≤ d) (n : ℕ) :
    volterraOp β s
      (fun r z => ENNReal.ofReal (d * (heat (r - s) (z - y) ^ 2 *
        (r - s) ^ ((n : ℝ) / 2)))) t x =
      ENNReal.ofReal (β ^ 2 * d * (heat (t - s) (x - y) ^ 2 *
        (t - s) ^ ((n : ℝ) / 2 + 1 / 2) / (2 * Real.sqrt Real.pi) *
          betaFactor ((n : ℝ) / 2))) := by
  have hn : -(1 / 2 : ℝ) < (n : ℝ) / 2 := by
    have := Nat.cast_nonneg (α := ℝ) n
    linarith
  have hinner : ∀ r : ℝ,
      (∫⁻ z, ENNReal.ofReal (heat (t - r) (x - z) ^ 2) *
        ENNReal.ofReal (d * (heat (r - s) (z - y) ^ 2 * (r - s) ^ ((n : ℝ) / 2)))) =
      ENNReal.ofReal d * ∫⁻ z, ENNReal.ofReal
        (heat (t - r) (x - z) ^ 2 * heat (r - s) (z - y) ^ 2 *
          (r - s) ^ ((n : ℝ) / 2)) := by
    intro r
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro z
    rw [ENNReal.ofReal_mul hd, ← mul_assoc, mul_comm _ (ENNReal.ofReal d), mul_assoc,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 2
    ring
  unfold volterraOp
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    (lintegral_heat_sq_mul_heat_sq_rpow s y t x ((n : ℝ) / 2) hn).2,
    ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hd)]
  rfl

private lemma volterraOp_add (β s : ℝ) (g h : ℝ → ℝ → ℝ≥0∞)
    (hg : Measurable (fun p : ℝ × ℝ => g p.1 p.2)) (t x : ℝ) :
    volterraOp β s (fun r z => g r z + h r z) t x =
      volterraOp β s g t x + volterraOp β s h t x := by
  have hm : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (heat (t - p.1) (x - p.2) ^ 2) * g p.1 p.2) :=
    (heatSq_measurable_comp (measurable_const.sub measurable_fst)
      (measurable_const.sub measurable_snd)).mul hg
  have hsection (r : ℝ) : Measurable (fun z : ℝ =>
      ENNReal.ofReal (heat (t - r) (x - z) ^ 2) * g r z) :=
    hm.comp (f := fun z => (r, z)) (measurable_const.prodMk measurable_id)
  unfold volterraOp
  simp_rw [mul_add]
  have hin (r : ℝ) := lintegral_add_left (μ := volume) (hsection r)
    (fun z => ENNReal.ofReal (heat (t - r) (x - z) ^ 2) * h r z)
  simp_rw [hin]
  rw [lintegral_add_left hm.lintegral_prod_right', mul_add]

private lemma volterraOp_const (β s : ℝ) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (g : ℝ → ℝ → ℝ≥0∞) (t x : ℝ) :
    volterraOp β s (fun r z => c * g r z) t x = c * volterraOp β s g t x := by
  unfold volterraOp
  simp_rw [show ∀ r z, ENNReal.ofReal (heat (t - r) (x - z) ^ 2) * (c * g r z) =
    c * (ENNReal.ofReal (heat (t - r) (x - z) ^ 2) * g r z) by intros; ac_rfl]
  simp_rw [lintegral_const_mul' c _ hc]
  ac_rfl

private noncomputable def kernel (β : ℝ) (n : ℕ) (u w : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (volterraCoeff β n * (heat u w ^ 2 * u ^ ((n : ℝ) / 2)))

private lemma kernel_measurable (β : ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ => kernel β n p.1 p.2) := by
  exact (((measurable_heat.pow_const 2).mul
    (measurable_fst.pow_const ((n : ℝ) / 2))).const_mul (volterraCoeff β n)).ennreal_ofReal

/-- `kernel β n` composed with two measurable real maps, with the inner pair given explicitly. -/
private lemma kernel_measurable_comp {α : Type*} [MeasurableSpace α] (β : ℝ) (n : ℕ)
    {g h : α → ℝ} (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun a => kernel β n (g a) (h a)) :=
  (kernel_measurable β n).comp (f := fun a => (g a, h a)) (hg.prodMk hh)

private lemma kernel_zero (β : ℝ) (n : ℕ) (u w : ℝ) (hu : u ≤ 0) :
    kernel β n u w = 0 := by
  have hh : heat u w = 0 := by
    unfold heat
    rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from not_lt.mpr hu)]
    ring
  simp [kernel, hh]

private lemma kernel_source (β s y t x : ℝ) (n : ℕ) :
    volterraOp β s (fun r z => kernel β n (r - s) (z - y)) t x =
      kernel β (n + 1) (t - s) (x - y) := by
  unfold kernel
  rw [volterraOp_source β s y t x (volterraCoeff β n) (volterraCoeff_nonneg β n) n]
  congr 1
  rw [volterraCoeff, Nat.cast_add, Nat.cast_one,
    show ((n : ℝ) + 1) / 2 = (n : ℝ) / 2 + 1 / 2 by ring]
  ring

private lemma interval_extend (s u t : ℝ) (hut : u ≤ t)
    (F : ℝ → ℝ≥0∞) (hzero : ∀ r, u ≤ r → F r = 0) :
    (∫⁻ r in Set.Ioo s u, F r) = ∫⁻ r in Set.Ioo s t, F r := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro r
  by_cases hsr : s < r
  · by_cases hru : r < u
    · simp only [Set.indicator, Set.mem_Ioo, hsr, hru, hru.trans_le hut, and_self, ite_true]
    · simp only [Set.indicator, hzero r (le_of_not_gt hru), ite_self]
  · simp only [Set.indicator, Set.mem_Ioo, hsr, false_and, ite_false]

private lemma interval_remove_left (s r t : ℝ) (hsr : s ≤ r)
    (F : ℝ → ℝ≥0∞) (hzero : ∀ u, u ≤ r → F u = 0) :
    (∫⁻ u in Set.Ioo s t, F u) = ∫⁻ u in Set.Ioo r t, F u := by
  rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
  apply lintegral_congr
  intro u
  by_cases hru : r < u
  · simp only [Set.indicator, Set.mem_Ioo, hru, hsr.trans_lt hru, true_and]
  · simp only [Set.indicator, hzero u (le_of_not_gt hru), ite_self]

private noncomputable def kernelOp (β s : ℝ) (n : ℕ)
    (f : ℝ → ℝ → ℝ≥0∞) (t x : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioo s t, ∫⁻ z, kernel β n (t - r) (x - z) * f r z

private noncomputable abbrev pairMeasure (s t : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Set.Ioo s t)).prod volume

private noncomputable def fourKernel (β : ℝ) (n : ℕ)
    (f : ℝ → ℝ → ℝ≥0∞) (t x : ℝ) (p q : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (heat (t - p.1) (x - p.2) ^ 2) *
    (kernel β n (p.1 - q.1) (p.2 - q.2) * f q.1 q.2)

private lemma fourKernel_measurable (β : ℝ) (n : ℕ)
    (f : ℝ → ℝ → ℝ≥0∞) (hf : Measurable (fun p : ℝ × ℝ => f p.1 p.2))
    (t x : ℝ) : Measurable (Function.uncurry (fourKernel β n f t x)) := by
  exact (heatSq_measurable_comp (measurable_const.sub measurable_fst.fst)
    (measurable_const.sub measurable_fst.snd)).mul
    ((kernel_measurable_comp β n (measurable_fst.fst.sub measurable_snd.fst)
      (measurable_fst.snd.sub measurable_snd.snd)).mul
      (hf.comp (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2) measurable_snd))

private lemma kernelOp_front (β s : ℝ) (n : ℕ)
    (f : ℝ → ℝ → ℝ≥0∞) (hf : Measurable (fun p : ℝ × ℝ => f p.1 p.2))
    (t x : ℝ) :
    volterraOp β s (kernelOp β s n f) t x = ENNReal.ofReal (β ^ 2) *
      ∫⁻ p, ∫⁻ q, fourKernel β n f t x p q ∂pairMeasure s t ∂pairMeasure s t := by
  let μ := pairMeasure s t
  let F := fourKernel β n f t x
  have hm : Measurable (Function.uncurry F) := fourKernel_measurable β n f hf t x
  have hsection (p : ℝ × ℝ) : Measurable (fun q : ℝ × ℝ =>
      kernel β n (p.1 - q.1) (p.2 - q.2) * f q.1 q.2) :=
    (kernel_measurable_comp β n (measurable_const.sub measurable_fst)
      (measurable_const.sub measurable_snd)).mul hf
  have hinner (p : ℝ × ℝ) :
      (∫⁻ q, F p q ∂μ) = ENNReal.ofReal (heat (t - p.1) (x - p.2) ^ 2) *
        ∫⁻ r in Set.Ioo s t, ∫⁻ z, kernel β n (p.1 - r) (p.2 - z) * f r z := by
    change (∫⁻ q, ENNReal.ofReal (heat (t - p.1) (x - p.2) ^ 2) *
      (kernel β n (p.1 - q.1) (p.2 - q.2) * f q.1 q.2) ∂μ) = _
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    exact lintegral_prod _ (hsection p).aemeasurable
  have hpmeas : Measurable (fun p : ℝ × ℝ => ∫⁻ q, F p q ∂μ) :=
    hm.lintegral_prod_right'
  have hpair : (∫⁻ p, ∫⁻ q, F p q ∂μ ∂μ) =
      ∫⁻ u in Set.Ioo s t, ∫⁻ v, ∫⁻ q, F (u, v) q ∂μ :=
    lintegral_prod _ hpmeas.aemeasurable
  change volterraOp β s (kernelOp β s n f) t x =
    ENNReal.ofReal (β ^ 2) * ∫⁻ p, ∫⁻ q, F p q ∂μ ∂μ
  unfold volterraOp
  congr 1
  rw [hpair]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro u hu
  apply lintegral_congr
  intro v
  rw [hinner]
  congr 1
  change (∫⁻ r in Set.Ioo s u, ∫⁻ z, kernel β n (u - r) (v - z) * f r z) =
    ∫⁻ r in Set.Ioo s t, ∫⁻ z, kernel β n (u - r) (v - z) * f r z
  exact interval_extend s u t hu.2.le
    (fun r => ∫⁻ z, kernel β n (u - r) (v - z) * f r z) (fun r hr => by
    simp_rw [kernel_zero β n (u - r) _ (sub_nonpos.mpr hr), zero_mul]
    simp)

private lemma kernelFour_inner (β s t : ℝ) (n : ℕ)
    (f : ℝ → ℝ → ℝ≥0∞) (x r z : ℝ) (hsr : s ≤ r) :
    ENNReal.ofReal (β ^ 2) *
      (∫⁻ p, fourKernel β n f t x p (r, z) ∂pairMeasure s t) =
        kernel β (n + 1) (t - r) (x - z) * f r z := by
  let μ := pairMeasure s t
  have hk : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (heat (t - p.1) (x - p.2) ^ 2) *
        kernel β n (p.1 - r) (p.2 - z)) :=
    (heatSq_measurable_comp (measurable_const.sub measurable_fst)
      (measurable_const.sub measurable_snd)).mul
      (kernel_measurable_comp β n (measurable_fst.sub measurable_const)
        (measurable_snd.sub measurable_const))
  have hfactor : (∫⁻ p, fourKernel β n f t x p (r, z) ∂μ) =
      (∫⁻ p, ENNReal.ofReal (heat (t - p.1) (x - p.2) ^ 2) *
        kernel β n (p.1 - r) (p.2 - z) ∂μ) * f r z := by
    dsimp only [fourKernel]
    simp_rw [← mul_assoc]
    exact lintegral_mul_const _ hk
  have hkpair : (∫⁻ p, ENNReal.ofReal (heat (t - p.1) (x - p.2) ^ 2) *
      kernel β n (p.1 - r) (p.2 - z) ∂μ) =
      ∫⁻ u in Set.Ioo s t, ∫⁻ v, ENNReal.ofReal (heat (t - u) (x - v) ^ 2) *
        kernel β n (u - r) (v - z) :=
    lintegral_prod _ hk.aemeasurable
  change ENNReal.ofReal (β ^ 2) *
    (∫⁻ p, fourKernel β n f t x p (r, z) ∂μ) = _
  rw [hfactor, ← mul_assoc, hkpair]
  have htrim := interval_remove_left s r t hsr
    (fun u => ∫⁻ v, ENNReal.ofReal (heat (t - u) (x - v) ^ 2) *
      kernel β n (u - r) (v - z)) (fun u hu => by
        simp_rw [kernel_zero β n (u - r) _ (sub_nonpos.mpr hu), mul_zero]
        simp)
  rw [htrim]
  change volterraOp β r (fun u v => kernel β n (u - r) (v - z)) t x * f r z =
    kernel β (n + 1) (t - r) (x - z) * f r z
  exact congrArg (fun a => a * f r z) (kernel_source β r z t x n)

private lemma kernelOp_back (β s : ℝ) (n : ℕ)
    (f : ℝ → ℝ → ℝ≥0∞) (hf : Measurable (fun p : ℝ × ℝ => f p.1 p.2))
    (t x : ℝ) :
    ENNReal.ofReal (β ^ 2) *
      (∫⁻ q, ∫⁻ p, fourKernel β n f t x p q ∂pairMeasure s t ∂pairMeasure s t) =
        kernelOp β s (n + 1) f t x := by
  let μ := pairMeasure s t
  let F := fourKernel β n f t x
  have hm : Measurable (Function.uncurry F) := fourKernel_measurable β n f hf t x
  have hlastm : Measurable (fun q : ℝ × ℝ =>
      ENNReal.ofReal (β ^ 2) * ∫⁻ p, F p q ∂μ) :=
    hm.lintegral_prod_left'.const_mul _
  have hlastpair : (∫⁻ q, ENNReal.ofReal (β ^ 2) * ∫⁻ p, F p q ∂μ ∂μ) =
      ∫⁻ r in Set.Ioo s t, ∫⁻ z, ENNReal.ofReal (β ^ 2) * ∫⁻ p, F p (r, z) ∂μ :=
    lintegral_prod _ hlastm.aemeasurable
  change ENNReal.ofReal (β ^ 2) * (∫⁻ q, ∫⁻ p, F p q ∂μ ∂μ) = _
  rw [← lintegral_const_mul' (μ := μ) (ENNReal.ofReal (β ^ 2))
    (fun q => ∫⁻ p, F p q ∂μ) ENNReal.ofReal_ne_top, hlastpair]
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro r hr
  apply lintegral_congr
  intro z
  exact kernelFour_inner β s t n f x r z hr.1.le

private lemma volterraOp_kernelOp (β s : ℝ) (n : ℕ)
    (f : ℝ → ℝ → ℝ≥0∞) (hf : Measurable (fun p : ℝ × ℝ => f p.1 p.2))
    (t x : ℝ) :
    volterraOp β s (kernelOp β s n f) t x = kernelOp β s (n + 1) f t x := by
  have hswap :
      (∫⁻ p, ∫⁻ q, fourKernel β n f t x p q ∂pairMeasure s t ∂pairMeasure s t) =
        ∫⁻ q, ∫⁻ p, fourKernel β n f t x p q ∂pairMeasure s t ∂pairMeasure s t :=
    lintegral_lintegral_swap (μ := pairMeasure s t) (ν := pairMeasure s t)
      (fourKernel_measurable β n f hf t x).aemeasurable
  exact (kernelOp_front β s n f hf t x).trans
    ((congrArg (fun a => ENNReal.ofReal (β ^ 2) * a) hswap).trans
      (kernelOp_back β s n f hf t x))

private noncomputable def sourceTerm (β s y : ℝ) (c : ℝ≥0∞) (n : ℕ)
    (t x : ℝ) : ℝ≥0∞ := c * kernel β n (t - s) (x - y)

private lemma sourceTerm_measurable (β s y : ℝ) (c : ℝ≥0∞) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ => sourceTerm β s y c n p.1 p.2) :=
  (kernel_measurable_comp β n (measurable_fst.sub measurable_const)
    (measurable_snd.sub measurable_const)).const_mul c

private lemma sourceTerm_zero (β s y t x : ℝ) (c : ℝ≥0∞) :
    sourceTerm β s y c 0 t x = c * ENNReal.ofReal (heat (t - s) (x - y) ^ 2) := by
  simp [sourceTerm, kernel, volterraCoeff]

private lemma volterraOp_sourceTerm (β s y : ℝ) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (n : ℕ) (t x : ℝ) :
    volterraOp β s (sourceTerm β s y c n) t x = sourceTerm β s y c (n + 1) t x := by
  unfold sourceTerm
  rw [volterraOp_const β s c hc, kernel_source]

private lemma volterraOp_sourceSum (β s y : ℝ) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (n : ℕ) (t x : ℝ) :
    volterraOp β s (fun r z => ∑ k ∈ Finset.range n, sourceTerm β s y c k r z) t x =
      ∑ k ∈ Finset.range n, sourceTerm β s y c (k + 1) t x := by
  induction n with
  | zero => simp [volterraOp]
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [volterraOp_add β s _ _
      (Finset.measurable_sum _ (fun k _ => sourceTerm_measurable β s y c k)),
      ih, volterraOp_sourceTerm β s y c hc]

private lemma kernelOp_zero (β s : ℝ) (f : ℝ → ℝ → ℝ≥0∞) (t x : ℝ) :
    ENNReal.ofReal (β ^ 2) * kernelOp β s 0 f t x = volterraOp β s f t x := by
  simp [kernelOp, kernel, volterraCoeff, volterraOp]

private lemma volterra_iteration (β s y : ℝ) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (f : ℝ → ℝ → ℝ≥0∞) (hf : Measurable (fun p : ℝ × ℝ => f p.1 p.2))
    (hle : ∀ t, s < t → ∀ x, f t x ≤ sourceTerm β s y c 0 t x + volterraOp β s f t x)
    (n : ℕ) : ∀ t, s < t → ∀ x,
      f t x ≤ (∑ k ∈ Finset.range (n + 1), sourceTerm β s y c k t x) +
        ENNReal.ofReal (β ^ 2) * kernelOp β s n f t x := by
  induction n with
  | zero =>
    intro t ht x
    simpa only [Nat.zero_add, Finset.sum_range_one, kernelOp_zero] using hle t ht x
  | succ n ih =>
    intro t ht x
    calc
      f t x ≤ sourceTerm β s y c 0 t x + volterraOp β s f t x := hle t ht x
      _ ≤ sourceTerm β s y c 0 t x + volterraOp β s
          (fun r z => (∑ k ∈ Finset.range (n + 1), sourceTerm β s y c k r z) +
            ENNReal.ofReal (β ^ 2) * kernelOp β s n f r z) t x :=
        add_le_add le_rfl (volterraOp_mono β s _ _ ih t x)
      _ = (∑ k ∈ Finset.range (n + 1 + 1), sourceTerm β s y c k t x) +
          ENNReal.ofReal (β ^ 2) * kernelOp β s (n + 1) f t x := by
        rw [volterraOp_add β s _ _
          (Finset.measurable_sum _ (fun k _ => sourceTerm_measurable β s y c k)),
          volterraOp_sourceSum β s y c hc,
          volterraOp_const β s _ ENNReal.ofReal_ne_top,
          volterraOp_kernelOp β s n f hf, ← add_assoc]
        congr 1
        exact (add_comm _ _).trans
          (Finset.sum_range_succ' (fun k => sourceTerm β s y c k t x) (n + 1)).symm

private lemma sourceSum_le (β s y : ℝ) (c : ℝ≥0∞) (n : ℕ)
    (t x : ℝ) (hst : s < t) :
    (∑ k ∈ Finset.range n, sourceTerm β s y c k t x) ≤
      c * ENNReal.ofReal (heat (t - s) (x - y) ^ 2) * volterraK β (t - s) := by
  have hu : 0 ≤ t - s := (sub_pos.mpr hst).le
  have hterm (k : ℕ) : sourceTerm β s y c k t x =
      (c * ENNReal.ofReal (heat (t - s) (x - y) ^ 2)) *
        ENNReal.ofReal (volterraCoeff β k * max (t - s) 0 ^ ((k : ℝ) / 2)) := by
    unfold sourceTerm kernel
    rw [max_eq_left hu, mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 2
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  exact mul_le_mul_right (ENNReal.sum_le_tsum _) _

private lemma remainder_le (β s : ℝ) (f : ℝ → ℝ → ℝ≥0∞) (n : ℕ)
    (t x : ℝ) (hst : s < t) :
    ENNReal.ofReal (β ^ 2) * kernelOp β s n f t x ≤
      ENNReal.ofReal (β ^ 2 * (volterraCoeff β n * (t - s) ^ ((n : ℝ) / 2))) *
        ∫⁻ r in Set.Ioo s t, ∫⁻ z,
          ENNReal.ofReal (heat (t - r) (x - z) ^ 2) * f r z := by
  unfold kernelOp
  rw [ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  apply mul_le_mul_right
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro r hr
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  rw [← mul_assoc]
  apply mul_le_mul_left
  unfold kernel
  rw [← ENNReal.ofReal_mul (mul_nonneg (volterraCoeff_nonneg β n)
    (Real.rpow_nonneg (sub_pos.mpr hst).le _))]
  apply ENNReal.ofReal_le_ofReal
  have hp : (t - r) ^ ((n : ℝ) / 2) ≤ (t - s) ^ ((n : ℝ) / 2) :=
    rpow_half_le n (sub_pos.mpr hr.2).le (by linarith [hr.1])
  calc
    volterraCoeff β n * (heat (t - r) (x - z) ^ 2 * (t - r) ^ ((n : ℝ) / 2)) ≤
        volterraCoeff β n * (heat (t - r) (x - z) ^ 2 * (t - s) ^ ((n : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
        (volterraCoeff_nonneg β n)
    _ = _ := by ring

private lemma volterra_bound_global (β s y : ℝ) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (f : ℝ → ℝ → ℝ≥0∞) (hf : Measurable (fun p : ℝ × ℝ => f p.1 p.2))
    (hle : ∀ t, s < t → ∀ x, f t x ≤ sourceTerm β s y c 0 t x + volterraOp β s f t x)
    (hfin : ∀ t, s < t → ∀ x,
      (∫⁻ r in Set.Ioo s t, ∫⁻ z, ENNReal.ofReal (heat (t - r) (x - z) ^ 2) * f r z) < ⊤)
    (t x : ℝ) (hst : s < t) :
    f t x ≤ c * ENNReal.ofReal (heat (t - s) (x - y) ^ 2) * volterraK β (t - s) := by
  let I := ∫⁻ r in Set.Ioo s t, ∫⁻ z,
    ENNReal.ofReal (heat (t - r) (x - z) ^ 2) * f r z
  let A := c * ENNReal.ofReal (heat (t - s) (x - y) ^ 2) * volterraK β (t - s)
  have hdecay := (volterraCoeff_summable β (t - s) (sub_pos.mpr hst)).tendsto_atTop_zero
  have hpref : Filter.Tendsto
      (fun n : ℕ => ENNReal.ofReal (β ^ 2 * (volterraCoeff β n *
        (t - s) ^ ((n : ℝ) / 2)))) Filter.atTop (nhds 0) := by
    simpa only [mul_zero, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal (hdecay.const_mul (β ^ 2))
  have hrem := ENNReal.Tendsto.mul_const hpref (Or.inr (hfin t hst x).ne)
  have htotal : Filter.Tendsto
      (fun n : ℕ => A + ENNReal.ofReal (β ^ 2 * (volterraCoeff β n *
        (t - s) ^ ((n : ℝ) / 2))) * I) Filter.atTop (nhds A) := by
    simpa only [zero_mul, add_zero] using Filter.Tendsto.const_add A hrem
  apply ge_of_tendsto htotal
  exact Filter.Eventually.of_forall (fun n =>
    (volterra_iteration β s y c hc f hf hle n t hst x).trans
      (add_le_add (sourceSum_le β s y c (n + 1) t x hst) (remainder_le β s f n t x hst)))

/-- V3. Volterra bound with source `c ρ(· - s, · - y)²`; `K` depends on `β` only (`eq:Greens`). -/
theorem exists_volterra_bound (β : ℝ) :
    ∃ K : ℝ → ℝ≥0∞, Monotone K ∧ (∀ u : ℝ, K u < ⊤) ∧
      ∀ (s y : ℝ) (c : ℝ≥0∞) (f : ℝ → ℝ → ℝ≥0∞),
        Measurable (fun q : Set.Ioi s × ℝ => f q.1 q.2) →
        (∀ t : ℝ, s < t → ∀ x : ℝ,
          f t x ≤ c * ENNReal.ofReal (heat (t - s) (x - y) ^ 2) +
            ENNReal.ofReal (β ^ 2) * ∫⁻ r in Set.Ioo s t, ∫⁻ z,
              ENNReal.ofReal (heat (t - r) (x - z) ^ 2) * f r z) →
        (∀ t : ℝ, s < t → ∀ x : ℝ,
          (∫⁻ r in Set.Ioo s t, ∫⁻ z, ENNReal.ofReal (heat (t - r) (x - z) ^ 2) * f r z) < ⊤) →
        ∀ t : ℝ, s < t → ∀ x : ℝ,
          f t x ≤ c * ENNReal.ofReal (heat (t - s) (x - y) ^ 2) * K (t - s) := by
  refine ⟨volterraK β, volterraK_monotone β, volterraK_lt_top β, ?_⟩
  intro s y c f hf hle hfin t hst x
  by_cases hc : c = ⊤
  · rw [hc, ENNReal.top_mul (ENNReal.ofReal_ne_zero_iff.mpr
      (pow_pos (HeatKernel.heat_pos (sub_pos.mpr hst) (x - y)) 2)),
      ENNReal.top_mul (ne_of_gt ((zero_lt_one.trans_le (one_le_volterraK β (t - s)))))]
    exact le_top
  · obtain ⟨g, hgm, hgf⟩ :=
      ((MeasurableEmbedding.subtype_coe measurableSet_Ioi).prodMap
        (MeasurableEmbedding.id (α := ℝ))).exists_measurable_extend hf (fun _ => ⟨0⟩)
    have heq (r : ℝ) (hr : s < r) (z : ℝ) : g (r, z) = f r z :=
      congrFun hgf ((⟨r, hr⟩ : Set.Ioi s), z)
    have hI (v w : ℝ) :
        (∫⁻ r in Set.Ioo s v, ∫⁻ z,
          ENNReal.ofReal (heat (v - r) (w - z) ^ 2) * g (r, z)) =
        ∫⁻ r in Set.Ioo s v, ∫⁻ z,
          ENNReal.ofReal (heat (v - r) (w - z) ^ 2) * f r z := by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro r hr
      apply lintegral_congr
      intro z
      rw [heq r hr.1 z]
    rw [← heq t hst x]
    apply volterra_bound_global β s y c hc (fun r z => g (r, z)) hgm ?_ ?_ t x hst
    · intro v hv w
      rw [heq v hv w, sourceTerm_zero]
      unfold volterraOp
      rw [hI]
      exact hle v hv w
    · intro v hv w
      rw [hI]
      exact hfin v hv w

end GreensCDRP

end
