module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import GaussianAnalysis.Exponential.Wick
public import KPZInvariance.Mollified.PathKernels
public import PathLaws.Brownian.MaximalTail

/-! Gaussian and frozen-path moment estimates for [BI-5.2]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

/-- The Brownian endpoint has every nonnegative linear exponential moment,
used to integrate the Gaussian path estimates in [BI-5.2]. -/
theorem referencePathLaw_endpoint_exp_integrable (ν : StandardWienerLaw)
    (T : ℝ≥0) (x c : ℝ) (hc : 0 ≤ c) :
    Integrable (fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      Real.exp (c * |X ⟨T, T.2, le_rfl⟩|)) (referencePathLaw ν T x) := by
  have me : Measurable (fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      X ⟨T, T.2, le_rfl⟩) := ContinuousMap.measurable_eval _
  have hm : Measurable (fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      Real.exp (c * |X ⟨T, T.2, le_rfl⟩|)) :=
    (me.norm.const_mul c).exp
  apply (integrable_map_measure hm.aestronglyMeasurable
    (PathLaws.measurable_segment T x).aemeasurable).2
  -- The endpoint is bounded by the starting point plus the Brownian maximum.
  have hi := (PathLaws.brownian_exp_abs_max_moment_provider ν.1.toMeasure id ν.2 T c).1
  apply (hi.const_mul (Real.exp (c * |x|))).mono'
    (hm.comp (PathLaws.measurable_segment T x)).aestronglyMeasurable
  filter_upwards with w
  change ‖Real.exp (c * |(PathLaws.brownianSegment T x w) ⟨T, T.2, le_rfl⟩|)‖ ≤
    Real.exp (c * |x|) * Real.exp (c * PathLaws.pathAbsMax T w)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hmax := (PathLaws.pathAbsMax_le_iff_provider T w (PathLaws.pathAbsMax T w)).mp
    le_rfl T le_rfl
  have he : (PathLaws.brownianSegment T x w) ⟨T, T.2, le_rfl⟩ = x + w T := rfl
  rw [he, ← mul_add]
  exact mul_le_mul_of_nonneg_left ((abs_add_le x (w T)).trans (add_le_add_right hmax _)) hc

/-- An explicit Brownian endpoint exponential bound, uniform over the
reference Wiener realization; [BI-5.2]. -/
theorem referencePathLaw_endpoint_exp_bound (ν : StandardWienerLaw)
    (T : ℝ≥0) (x c : ℝ) (hc : 0 ≤ c) :
    Integrable (fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      Real.exp (c * |X ⟨T, T.2, le_rfl⟩|)) (referencePathLaw ν T x) ∧
    (∫ X : C(Icc (0 : ℝ) (T : ℝ), ℝ),
      Real.exp (c * |X ⟨T, T.2, le_rfl⟩|) ∂referencePathLaw ν T x) ≤
      4 * Real.exp (c * |x| + c ^ 2 * (T : ℝ) / 2)  := by
  refine ⟨referencePathLaw_endpoint_exp_integrable ν T x c hc, ?_⟩
  have hm : Measurable (fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      Real.exp (c * |X ⟨T, T.2, le_rfl⟩|)) :=
    (((ContinuousMap.measurable_eval _).norm).const_mul c).exp
  rw [referencePathLaw, integral_map (PathLaws.measurable_segment T x).aemeasurable
    hm.aestronglyMeasurable]
  have hi := PathLaws.brownian_exp_abs_max_moment_provider ν.1.toMeasure id ν.2 T c
  have hj := (integrable_map_measure hm.aestronglyMeasurable
    (PathLaws.measurable_segment T x).aemeasurable).mp
      (referencePathLaw_endpoint_exp_integrable ν T x c hc)
  calc
    _ ≤ ∫ w, Real.exp (c * |x|) * Real.exp (c * PathLaws.pathAbsMax T w)
        ∂ν.1.toMeasure := by
      apply integral_mono_ae hj (hi.1.const_mul _)
      filter_upwards with w
      rw [← Real.exp_add, ← mul_add]
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_left _ hc
      exact (abs_add_le x (w T)).trans (add_le_add_right
        ((PathLaws.pathAbsMax_le_iff_provider T w _).mp le_rfl T le_rfl) _)
    _ = Real.exp (c * |x|) * (∫ w, Real.exp (c * PathLaws.pathAbsMax T w)
        ∂ν.1.toMeasure) := integral_const_mul _ _
    _ ≤ Real.exp (c * |x|) * (4 * Real.exp (c ^ 2 * (T : ℝ) / 2)) :=
      mul_le_mul_of_nonneg_left hi.2 (Real.exp_pos _).le
    _ = _ := by rw [Real.exp_add]; ring

/-- Positive numbers have logarithms bounded by the number and its inverse;
the elementary height estimate in [BI-5.2]. -/
theorem abs_log_le_self_add_inv {z : ℝ} (hz : 0 < z) :
    |Real.log z| ≤ z + z⁻¹ := by
  have hlog := Real.log_le_sub_one_of_pos hz
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
  rw [Real.log_inv] at hinv
  exact abs_le.mpr ⟨by linarith only [hinv, hz], by linarith only [hlog, inv_pos.mpr hz]⟩

/-- The absolute logarithm has every nonnegative power controlled by the
corresponding positive and inverse powers; the height-moment step of [BI-5.2]. -/
theorem abs_log_rpow_le_rpow_add_rpow_neg {z p : ℝ} (hz : 0 < z) (hp : 0 ≤ p) :
    |Real.log z| ^ p ≤ z ^ p + z ^ (-p) := by
  by_cases hlog : 0 ≤ Real.log z
  · rw [abs_of_nonneg hlog]
    have hle : Real.log z ≤ z := (Real.log_le_sub_one_of_pos hz).trans (sub_le_self _ zero_le_one)
    exact (Real.rpow_le_rpow hlog hle hp).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hz.le _))
  · rw [abs_of_neg (lt_of_not_ge hlog)]
    have hle : -Real.log z ≤ z⁻¹ := by
      have hi := Real.log_le_sub_one_of_pos (inv_pos.mpr hz)
      rw [Real.log_inv] at hi
      exact hi.trans (sub_le_self _ zero_le_one)
    have hpow := Real.rpow_le_rpow (neg_nonneg.mpr (le_of_not_ge hlog)) hle hp
    rw [Real.inv_rpow hz.le, ← Real.rpow_neg hz.le] at hpow
    exact hpow.trans (le_add_of_nonneg_left (Real.rpow_nonneg hz.le _))

/-- Integrable positive weights and their inverses have integrable logarithms;
the pathwise logarithm domination used in [BI-5.2]. -/
theorem integrable_log_of_integrable_inv {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {f : A → ℝ} (hf : Integrable f μ)
    (hinv : Integrable (fun a => (f a)⁻¹) μ) (hpos : ∀ᵐ a ∂μ, 0 < f a) :
    Integrable (fun a => Real.log (f a)) μ := by
  apply (hf.add hinv).mono' hf.aestronglyMeasurable.aemeasurable.log.aestronglyMeasurable
  filter_upwards [hpos] with a ha
  exact abs_log_le_self_add_inv ha

/-- Jensen's inequality for a negative power of a positive probability
average; [BI-5.2]. Applying exponential Jensen first to the logarithm and
then to its scalar multiple avoids extending the inverse power at zero. -/
theorem integral_rpow_nonpos_le {A : Type*} [MeasurableSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ] {f : A → ℝ}
    (hf : Integrable f μ) (hlog : Integrable (fun a => Real.log (f a)) μ)
    (hpos : ∀ᵐ a ∂μ, 0 < f a) {p : ℝ} (hp : p ≤ 0)
    (hpow : Integrable (fun a => f a ^ p) μ) :
    (∫ a, f a ∂μ) ^ p ≤ ∫ a, f a ^ p ∂μ := by
  have heq : (fun a => Real.exp (Real.log (f a))) =ᵐ[μ] f :=
    hpos.mono fun a ha => Real.exp_log ha
  -- The first Jensen inequality bounds the geometric average by the arithmetic one.
  have hfirst : Real.exp (∫ a, Real.log (f a) ∂μ) ≤ ∫ a, f a ∂μ := by
    have h := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
      isClosed_univ (Filter.Eventually.of_forall fun _ => mem_univ _)
      hlog (hf.congr heq.symm)
    exact h.trans_eq (integral_congr_ae heq)
  have heqpow : (fun a => Real.exp (p * Real.log (f a))) =ᵐ[μ]
      fun a => f a ^ p := by
    filter_upwards [hpos] with a ha
    rw [Real.rpow_def_of_pos ha, mul_comm]
  -- The second Jensen inequality controls the negative power of the geometric average.
  have hsecond : Real.exp (p * ∫ a, Real.log (f a) ∂μ) ≤
      ∫ a, f a ^ p ∂μ := by
    have h := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
      isClosed_univ (Filter.Eventually.of_forall fun _ => mem_univ _)
      (hlog.const_mul p) (hpow.congr heqpow.symm)
    rw [integral_const_mul] at h
    exact h.trans_eq (integral_congr_ae heqpow)
  have hanti := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hfirst hp
  rw [← Real.exp_mul, mul_comm] at hanti
  exact hanti.trans hsecond

/-- The squared norm of a literal frozen-path test is time length times
the squared spatial norm, independently of the path; [BI-5.2]. -/
theorem frozenPathTest_norm_sq (s : ℝ) (T : ℝ≥0) (f : ℝ → ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    Integrable (fun z => f z ^ 2) ∧
    ‖frozenPathTest s T f hf hc X‖ ^ 2 = (T : ℝ) * ∫ z, f z ^ 2  := by
  refine ⟨(hf.memLp_of_hasCompactSupport hc (p := 2)).integrable_sq, ?_⟩
  have hm := frozenPathFunction_memLp_provider s T f hf hc X
  have hi := hm.integrable_sq
  have heq : ‖frozenPathTest s T f hf hc X‖ ^ 2 =
      ∫ q, frozenPathFunction s T f X q ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with q hq
    change (frozenPathTest s T f hf hc X q) * (frozenPathTest s T f hf hc X q) = _
    rw [frozenPathTest, hq, pow_two]
  have hsection (r : ℝ) : (∫ z, frozenPathFunction s T f X (r, z) ^ 2) =
      (Ioo s (s + T)).indicator (fun _ => ∫ z, f z ^ 2) r := by
    by_cases hr : r ∈ Ioo s (s + T)
    · rw [indicator_of_mem hr]
      calc
        _ = ∫ z, f (X.IccExtend T.2 (s + T - r) - z) ^ 2 := by
          apply integral_congr_ae
          filter_upwards with z
          rw [frozenPathFunction, indicator_of_mem (show
            (r, z) ∈ Ioo s (s + T) ×ˢ (univ : Set ℝ) from ⟨hr, mem_univ _⟩)]
        _ = _ := integral_sub_left_eq_self (fun z => f z ^ 2) volume _
    · rw [indicator_of_notMem hr]
      have hz (z : ℝ) : frozenPathFunction s T f X (r, z) = 0 :=
        indicator_of_notMem (fun h => hr h.1) _
      simp only [hz, zero_pow (by norm_num : (2 : ℕ) ≠ 0), integral_zero]
  rw [Measure.volume_eq_prod] at hi
  rw [heq, Measure.volume_eq_prod, integral_prod _ hi]
  simp_rw [hsection]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (le_add_of_nonneg_right (NNReal.coe_nonneg T))]
  simp only [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul]

/-- A polynomial of a real coordinate is dominated by its two exponential
moments, as used in the Gaussian moment bounds of [BI-5.2]. -/
theorem abs_rpow_le_exp_add_exp_neg (z q : ℝ) (hq : 0 ≤ q) :
    |z| ^ q ≤ Real.exp (q * z) + Real.exp (-q * z) := by
  have hbase : |z| ≤ Real.exp |z| := by
    have h := Real.add_one_le_exp |z|
    linarith only [h]
  have hpow := Real.rpow_le_rpow (abs_nonneg z) hbase hq
  rw [← Real.exp_mul] at hpow
  by_cases hz : 0 ≤ z
  · rw [abs_of_nonneg hz, mul_comm z q] at hpow
    rw [abs_of_nonneg hz]
    exact hpow.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · rw [abs_of_neg (lt_of_not_ge hz)] at hpow
    rw [abs_of_neg (lt_of_not_ge hz)]
    have heq : -z * q = -q * z := by ring
    rw [heq] at hpow
    exact hpow.trans (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- A polynomial Gaussian insertion against an exponential has a finite
moment controlled only by the two Hilbert norms; [BI-5.2]. -/
theorem isonormal_polynomial_exp_moment
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : GaussianAnalysis.IsIsonormalProcess P W)
    (g h : H) (q r : ℝ) (hq : 0 ≤ q) :
    Integrable (fun ω => |W g ω| ^ q * Real.exp (r * W h ω)) P ∧
    (∫ ω, |W g ω| ^ q * Real.exp (r * W h ω) ∂P) ≤
      2 * Real.exp (q ^ 2 * ‖g‖ ^ 2 + r ^ 2 * ‖h‖ ^ 2) := by
  have hexp (k : H) (c : ℝ) :
      Integrable (fun ω => Real.exp (c * W k ω)) P ∧
      (∫ ω, Real.exp (c * W k ω) ∂P) = Real.exp (c ^ 2 * ‖k‖ ^ 2 / 2) := by
    simpa only [Fin.sum_univ_one, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] using
      GaussianAnalysis.integral_exp_sum_isonormal_provider P W hW 1 (fun _ => c) (fun _ => k)
  -- Bound the doubled polynomial moment using the scalar Gaussian formula.
  have hpbound (ω : Ω) := abs_rpow_le_exp_add_exp_neg (W g ω) (2 * q) (by positivity)
  have hpoly : Integrable (fun ω => |W g ω| ^ (2 * q)) P := by
    apply ((hexp g (2 * q)).1.add (hexp g (-2 * q)).1).mono'
      ((hW.1 g).norm.pow_const (2 * q)).aestronglyMeasurable
    filter_upwards with ω
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Pi.add_apply, neg_mul] using hpbound ω
  have hpoly_bound : (∫ ω, |W g ω| ^ (2 * q) ∂P) ≤
      2 * Real.exp (2 * q ^ 2 * ‖g‖ ^ 2) := by
    calc
      _ ≤ ∫ ω, Real.exp ((2 * q) * W g ω) + Real.exp ((-2 * q) * W g ω) ∂P :=
        integral_mono_ae hpoly ((hexp g (2 * q)).1.add (hexp g (-2 * q)).1)
          (Filter.Eventually.of_forall fun ω => by simpa only [neg_mul] using hpbound ω)
      _ = _ := by
        rw [integral_add (hexp g (2 * q)).1 (hexp g (-2 * q)).1,
          (hexp g (2 * q)).2, (hexp g (-2 * q)).2]
        have h₁ : (2 * q) ^ 2 * ‖g‖ ^ 2 / 2 = 2 * q ^ 2 * ‖g‖ ^ 2 := by ring
        have h₂ : (-2 * q) ^ 2 * ‖g‖ ^ 2 / 2 = 2 * q ^ 2 * ‖g‖ ^ 2 := by ring
        rw [h₁, h₂]
        exact (two_mul _).symm
  let F := fun ω => |W g ω| ^ q
  let G := fun ω => Real.exp (r * W h ω)
  have hF : MemLp F 2 P := by
    apply (memLp_two_iff_integrable_sq ((hW.1 g).norm.pow_const q).aestronglyMeasurable).mpr
    have he : (fun ω => (‖W g ω‖ ^ q) ^ 2) = (fun ω => |W g ω| ^ (2 * q)) := by
      funext ω
      rw [Real.norm_eq_abs, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _), mul_comm q 2]
    rw [he]
    exact hpoly
  have hG : MemLp G 2 P := by
    apply (memLp_two_iff_integrable_sq (((hW.1 h).const_mul r).exp).aestronglyMeasurable).mpr
    simpa only [G, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_assoc] using
      (hexp h (2 * r)).1
  -- Gaussian Hölder separates the insertion and exponential factors.
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (abs_nonneg (W g ω)) q)
    (Filter.Eventually.of_forall fun ω => (Real.exp_pos (r * W h ω)).le)
    (by simpa only [ENNReal.ofReal_ofNat] using hF)
    (by simpa only [ENNReal.ofReal_ofNat] using hG)
  have hF_bound : Real.sqrt (∫ ω, F ω ^ (2 : ℝ) ∂P) ≤
      2 * Real.exp (q ^ 2 * ‖g‖ ^ 2) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    have he : (2 * Real.exp (q ^ 2 * ‖g‖ ^ 2)) ^ 2 =
        4 * Real.exp (2 * q ^ 2 * ‖g‖ ^ 2) := by
      rw [mul_pow, ← Real.exp_nat_mul]
      norm_num only [Nat.cast_ofNat, show (2 : ℝ) ^ 2 = 4 from by norm_num]
      congr 2
      ring
    rw [he]
    have hh : (∫ ω, F ω ^ (2 : ℝ) ∂P) = ∫ ω, |W g ω| ^ (2 * q) ∂P := by
      congr 1
      funext ω
      dsimp only [F]
      rw [← Real.rpow_mul (abs_nonneg _)]
      congr 1
      ring
    rw [hh]
    exact hpoly_bound.trans (by nlinarith only [Real.exp_pos (2 * q ^ 2 * ‖g‖ ^ 2)])
  have hG_bound : Real.sqrt (∫ ω, G ω ^ (2 : ℝ) ∂P) ≤
      Real.exp (r ^ 2 * ‖h‖ ^ 2) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨(Real.exp_pos _).le, ?_⟩
    have he : (fun ω => G ω ^ (2 : ℝ)) = fun ω => Real.exp ((2 * r) * W h ω) := by
      funext ω
      dsimp only [G]
      rw [← Real.exp_mul]
      congr 1
      ring
    rw [he, (hexp h (2 * r)).2, ← Real.exp_nat_mul]
    apply le_of_eq
    congr 1
    ring
  refine ⟨hF.integrable_mul hG, ?_⟩
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hCS
  calc
    _ ≤ Real.sqrt (∫ ω, F ω ^ (2 : ℝ) ∂P) * Real.sqrt (∫ ω, G ω ^ (2 : ℝ) ∂P) := hCS
    _ ≤ (2 * Real.exp (q ^ 2 * ‖g‖ ^ 2)) * Real.exp (r ^ 2 * ‖h‖ ^ 2) :=
      mul_le_mul hF_bound hG_bound (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by rw [mul_assoc, ← Real.exp_add]

/-- Independent Gaussian forcing and initial data retain polynomial
insertion moments after the nonnegative Wick subtraction; [BI-5.2]. -/
theorem independent_isonormal_insertion_moment
    {H J Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup J] [InnerProductSpace ℝ J] [MeasurableSpace Ω]
    (P : Measure Ω) (U : H → Ω → ℝ) (V : J → Ω → ℝ)
    (hU : GaussianAnalysis.IsIsonormalProcess P U)
    (hV : GaussianAnalysis.IsIsonormalProcess P V)
    (hindep : IndepFun (fun ω h => U h ω) (fun ω j => V j ω) P)
    (g h : H) (j : J) (d q : ℝ) (hd : 0 ≤ d) (hq : 0 ≤ q) :
    Integrable (fun ω => (Real.exp (U h ω + V j ω - d) * |U g ω|) ^ q) P ∧
    (∫ ω, (Real.exp (U h ω + V j ω - d) * |U g ω|) ^ q ∂P) ≤
      2 * Real.exp (q ^ 2 * ‖g‖ ^ 2 + q ^ 2 * ‖h‖ ^ 2 + q ^ 2 * ‖j‖ ^ 2 / 2) := by
  have hu := isonormal_polynomial_exp_moment P U hU g h q q hq
  have hv := GaussianAnalysis.integral_exp_sum_isonormal_provider P V hV 1
    (fun _ => q) (fun _ => j)
  simp only [Fin.sum_univ_one, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hv
  have mU : Measurable (fun f : H → ℝ => |f g| ^ q * Real.exp (q * f h)) := by
    fun_prop
  have mV : Measurable (fun f : J → ℝ => Real.exp (q * f j)) := by fun_prop
  have hi : IndepFun (fun ω => |U g ω| ^ q * Real.exp (q * U h ω))
      (fun ω => Real.exp (q * V j ω)) P := hindep.comp mU mV
  have hp := hi.integrable_mul hu.1 hv.1
  have heq : (fun ω => (Real.exp (U h ω + V j ω - d) * |U g ω|) ^ q) =
      fun ω => Real.exp (-q * d) *
        ((|U g ω| ^ q * Real.exp (q * U h ω)) * Real.exp (q * V j ω)) := by
    funext ω
    rw [Real.mul_rpow (Real.exp_pos _).le (abs_nonneg _), ← Real.exp_mul]
    have he : Real.exp ((U h ω + V j ω - d) * q) =
        Real.exp (-q * d) * Real.exp (q * U h ω) * Real.exp (q * V j ω) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [he]
    ring
  rw [heq]
  refine ⟨hp.const_mul _, ?_⟩
  rw [integral_const_mul]
  have hnn : 0 ≤ ∫ ω, (|U g ω| ^ q * Real.exp (q * U h ω)) *
      Real.exp (q * V j ω) ∂P := integral_nonneg fun _ => by positivity
  calc
    _ ≤ ∫ ω, (|U g ω| ^ q * Real.exp (q * U h ω)) * Real.exp (q * V j ω) ∂P :=
      mul_le_of_le_one_left hnn (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hq) hd))
    _ = (∫ ω, |U g ω| ^ q * Real.exp (q * U h ω) ∂P) *
        (∫ ω, Real.exp (q * V j ω) ∂P) :=
      hi.integral_fun_mul_eq_mul_integral hu.1.aestronglyMeasurable hv.1.aestronglyMeasurable
    _ ≤ (2 * Real.exp (q ^ 2 * ‖g‖ ^ 2 + q ^ 2 * ‖h‖ ^ 2)) *
        Real.exp (q ^ 2 * ‖j‖ ^ 2 / 2) := by
      rw [hv.2]
      exact mul_le_mul_of_nonneg_right hu.2 (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add]

/-- A frozen-path absolute forcing insertion has every nonnegative moment
against the unnormalized path weight, with a path-independent kernel bound;
[BI-5.2]. -/
theorem pathWeight_forcing_moment {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (q : ℝ) (hq : 0 ≤ q) :
    Integrable (fun z => deriv (φ.rescale ε) z ^ 2) ∧
    Integrable (fun ω => (pathWeight S b φ ε s T X ω *
      |GaussianAnalysis.basisSeriesRepresentative b S.W
        (pathKernelDerivative φ ε s T X) ω|) ^ q) P ∧
    (∫ ω, (pathWeight S b φ ε s T X ω *
      |GaussianAnalysis.basisSeriesRepresentative b S.W
        (pathKernelDerivative φ ε s T X) ω|) ^ q ∂P) ≤
      2 * Real.exp (q ^ 2 * (T : ℝ) * (∫ z, deriv (φ.rescale ε) z ^ 2) +
        q ^ 2 * (T : ℝ) * φ.covariance ε 0 + q ^ 2 * |X ⟨T, T.2, le_rfl⟩| / 2)  := by
  refine ⟨(norm_sq_reflectedTranslate _
    ((φ.rescale_properties_provider ε).1.continuous_deriv (by simp))
    (rescale_hasCompactSupport_provider φ ε).deriv 0).1, ?_⟩
  obtain ⟨ζ, hζ, _⟩ := exists_brownian_interval_realization_provider P S
  let k := pathKernel φ ε s T X
  let g := pathKernelDerivative φ ε s T X
  let y := X ⟨T, T.2, le_rfl⟩
  let j := φ.intervalTest ε y
  have hh := (mollified_initial_realization_provider P S ζ hζ.2.1 φ ε y).1
  have hp := path_pairing_eq_ae_provider P S b φ ε s T X
  have hm := independent_isonormal_insertion_moment P S.W (fun h => (ζ h : Ω → ℝ))
    S.white_noise hζ.2.2.1 hζ.2.2.2.2.symm g k j (‖k‖ ^ 2 / 2) q
    (by positivity) hq
  -- The basis version agrees with each fixed Gaussian coordinate.
  have heq : (fun ω => (pathWeight S b φ ε s T X ω *
      |GaussianAnalysis.basisSeriesRepresentative b S.W g ω|) ^ q) =ᵐ[P]
      fun ω => (Real.exp (S.W k ω + (ζ j : Ω → ℝ) ω - ‖k‖ ^ 2 / 2) * |S.W g ω|) ^ q := by
    filter_upwards [hp.1, hp.2.1, hh] with ω hk hg hj
    have hw : pathWeight S b φ ε s T X ω =
        Real.exp (S.W k ω + (ζ j : Ω → ℝ) ω - ‖k‖ ^ 2 / 2) := by
      rw [pathWeight, pathWickWeight, GaussianAnalysis.wickExp, hk, hj, ← Real.exp_add]
      congr 1
      ring
    rw [hw, hg]
  refine ⟨hm.1.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq]
  -- The forcing and differentiated forcing have deterministic frozen-path norms.
  have hk : ‖k‖ ^ 2 = (T : ℝ) * φ.covariance ε 0 :=
    (pathKernel_contractions_provider φ ε s T X X).2.2.2.2.1
  have hg : ‖g‖ ^ 2 = (T : ℝ) * ∫ z, deriv (φ.rescale ε) z ^ 2 :=
    (frozenPathTest_norm_sq s T (deriv (φ.rescale ε))
      ((φ.rescale_properties_provider ε).1.continuous_deriv (by simp))
      (rescale_hasCompactSupport_provider φ ε).deriv X).2
  have hj := (φ.intervalTest_properties_provider ε).2.2.1 y
  apply hm.2.trans
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply Real.exp_le_exp.mpr
  rw [hg, hk]
  dsimp only [j, y] at hj ⊢
  nlinarith only [hj, sq_nonneg q]

/-- A frozen-path absolute initial-slope insertion has every nonnegative
moment against the unnormalized weight; [BI-5.2]. -/
theorem pathWeight_slope_moment {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (q : ℝ) (hq : 0 ≤ q) :
    Integrable (fun ω => (pathWeight S b φ ε s T X ω *
      |mollifiedSlope φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩)|) ^ q) P ∧
    (∫ ω, (pathWeight S b φ ε s T X ω *
      |mollifiedSlope φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩)|) ^ q ∂P) ≤
      2 * Real.exp (q ^ 2 * φ.covariance ε 0 + q ^ 2 * |X ⟨T, T.2, le_rfl⟩| +
        q ^ 2 * (T : ℝ) * φ.covariance ε 0 / 2) := by
  obtain ⟨ζ, hζ, _⟩ := exists_brownian_interval_realization_provider P S
  let k := pathKernel φ ε s T X
  let y := X ⟨T, T.2, le_rfl⟩
  let j := φ.intervalTest ε y
  let g := φ.slopeTest ε y
  have hh := mollified_initial_realization_provider P S ζ hζ.2.1 φ ε y
  have hp := (path_pairing_eq_ae_provider P S b φ ε s T X).1
  have hm := independent_isonormal_insertion_moment P (fun h => (ζ h : Ω → ℝ)) S.W
    hζ.2.2.1 S.white_noise hζ.2.2.2.2 g j k (‖k‖ ^ 2 / 2) q (by positivity) hq
  -- Realize the pinned height and its pathwise slope by their matched spatial tests.
  have heq : (fun ω => (pathWeight S b φ ε s T X ω *
      |mollifiedSlope φ ε (S.B ω) y|) ^ q) =ᵐ[P]
      fun ω => (Real.exp ((ζ j : Ω → ℝ) ω + S.W k ω - ‖k‖ ^ 2 / 2) *
        |(ζ g : Ω → ℝ) ω|) ^ q := by
    filter_upwards [hp, hh.1, hh.2] with ω hk hj hg
    have hw : pathWeight S b φ ε s T X ω =
        Real.exp ((ζ j : Ω → ℝ) ω + S.W k ω - ‖k‖ ^ 2 / 2) := by
      rw [pathWeight, pathWickWeight, GaussianAnalysis.wickExp, hk, hj, ← Real.exp_add]
      congr 1
      ring
    rw [hw, hg]
  refine ⟨hm.1.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq]
  -- Translation preserves the slope variance; interval contraction bounds the height variance.
  have hk : ‖k‖ ^ 2 = (T : ℝ) * φ.covariance ε 0 :=
    (pathKernel_contractions_provider φ ε s T X X).2.2.2.2.1
  have hg : ‖g‖ ^ 2 = φ.covariance ε 0 :=
    (φ.intervalTest_properties_provider ε).2.2.2 y
  have hj := (φ.intervalTest_properties_provider ε).2.2.1 y
  apply hm.2.trans
  apply mul_le_mul_of_nonneg_left _ zero_le_two
  apply Real.exp_le_exp.mpr
  rw [hg, hk]
  dsimp only [j, y] at hj ⊢
  nlinarith only [hj, sq_nonneg q]

end KPZInvariance
