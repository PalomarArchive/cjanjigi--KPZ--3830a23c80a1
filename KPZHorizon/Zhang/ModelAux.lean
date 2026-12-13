module

public import PathLaws.Polymer.StationaryOneLevel.Basic
public import GaussianAnalysis.Exponential.Mixture
public import GaussianAnalysis.Isonormal.JointRepresentative
public import PathLaws.Brownian.MaximalTail
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# Auxiliary integral calculations for Zhang's one-level model

Scalar convolution and first-jump calculations for Z, `eq:mollification`
and `eq:reference`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal ContDiff

namespace KPZHorizon.Zhang

/-- Past the support of an even probability density, its oriented primitive
equals half the sign; Z, `eq:mollification`. -/
theorem primitive_eq_half_sign_of_support {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (he : Function.Even f) (hn : ∀ x, 0 ≤ f x) (hi : Integrable f)
    (hm : (∫ x, f x) = 1) {R : ℝ} (hR : 0 ≤ R)
    (hs : tsupport f ⊆ Icc (-R) R) (r : ℝ) (hr : R < |r|) :
    (∫ z in 0..r, f z) = (1 / 2) * SignType.sign r := by
  -- Reflection puts half the mass on the positive half-line.
  have habs : (fun x => f |x|) = f := by
    funext x
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, he]
  have hhalf : (∫ x in Ioi 0, f x) = 1 / 2 := by
    have hh := integral_comp_abs (f := f)
    rw [habs, hm] at hh
    linarith only [hh]
  -- Beyond the support, truncating the positive half-line loses no mass.
  have hp (u : ℝ) (hu : R < u) : (∫ z in 0..u, f z) = 1 / 2 := by
    rw [intervalIntegral.integral_of_le (hR.trans hu.le), ← hhalf,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro z
    by_cases hz : 0 < z
    · by_cases hzu : z ≤ u
      · simp only [mem_Ioc, hz, hzu, and_self, mem_Ioi, indicator_of_mem]
      · have hzero : f z = 0 := by
          apply image_eq_zero_of_notMem_tsupport
          intro hmem
          exact (not_le.mpr (hu.trans (lt_of_not_ge hzu))) (hs hmem).2
        simp only [mem_Ioc, hz, hzu, and_false, not_false_eq_true,
          indicator_of_notMem, mem_Ioi, indicator_of_mem, hzero]
    · simp only [mem_Ioc, hz, false_and, not_false_eq_true,
        indicator_of_notMem, mem_Ioi]
  by_cases hrpos : 0 < r
  · rw [sign_pos hrpos, SignType.coe_one, mul_one]
    exact hp r (by simpa only [abs_of_pos hrpos] using hr)
  · have hrneg : r < 0 := by
      have hne : r ≠ 0 := by
        intro hz
        rw [hz, abs_zero] at hr
        exact (not_lt_of_ge hR) hr
      exact lt_of_le_of_ne (le_of_not_gt hrpos) hne
    have hodd := (even_probability_primitive hf he hn hi hm).2.2.1 r
    change (∫ z in 0..-r, f z) = -(∫ z in 0..r, f z) at hodd
    have hval := hp (-r) (by simpa only [abs_of_neg hrneg] using hr)
    rw [hval] at hodd
    rw [sign_neg hrneg, SignType.coe_neg_one]
    linarith only [hodd]

/-- The Gaussian mollifier satisfies the pathwise kernel assumptions;
Z, `eq:mollification`, R, `Beps_path`. -/
theorem realMollifier_is_mollifier (φ : RealMollifier) : is_mollifier φ.toFun :=
  ⟨φ.smooth, φ.even, isCompact_Icc.of_isClosed_subset isClosed_closure φ.support_subset,
    φ.nonneg, φ.integrable, φ.integral_eq_one⟩

/-- Each environment is continuous on its actual domain;
Z, `eq:mollification`, R, `Beps_path`. -/
theorem continuous_environment {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : ℝ≥0) (i : Fin 2) : Continuous (environment M ε i) := by
  by_cases hε : ε.val = 0
  · simpa only [environment, hε, ↓reduceDIte] using M.property.1 i
  · let e : PositiveReal := ⟨ε.val, lt_of_le_of_ne ε.property (Ne.symm hε)⟩
    have hc := (continuous_mollification_provider φ.toFun (realMollifier_is_mollifier φ) e).2.1
    have h := (continuous_apply i).comp
      (hc.comp ((continuous_const (y := fun j => originalPath M j)).prodMk continuous_id))
    change Continuous (fun t => ∫ r, smoothingIntegrand φ.toFun e M.val i t r) at h
    simp only [environment, hε, ↓reduceDIte]
    exact h

/-- The one-level envelope is R `B_poly`'s general envelope at terminal
level one and exponent three quarters, for the identical original paths. -/
theorem polynomialEnvelope_eq_polynomialBrownianEnvelope
    {β : PositiveReal} {φ : ℝ → ℝ} (M : Model β φ) :
    polynomialEnvelope M = polynomialBrownianEnvelope
      ⟨3 / 4, by norm_num, by norm_num⟩ (fun i => originalPath M i) := rfl

/-- A polynomial path envelope controls mollifications on each bounded
interval of scales; R, `D_grow`, `Beps_path`. -/
theorem environment_bounded_scale_bound {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (s : ℝ≥0) :
    ∃ A : ℝ, 0 < A ∧ ∀ (ε : ℝ≥0) (i : Fin 2) (t : ℝ), ε.val ≤ s.val →
      |environment M.val ε i t| ≤ A * (1 + |t| ^ (3 / 4 : ℝ)) := by
  let E := envelope M
  let R := φ.radius * s.val
  let D := 2 + 2 * R ^ (3 / 4 : ℝ)
  have hE : 0 ≤ E := ENNReal.toReal_nonneg
  have hR : 0 ≤ R ^ (3 / 4 : ℝ) := Real.rpow_nonneg (mul_nonneg φ.radius_pos.le s.property) _
  have hD : 1 ≤ D := by dsimp only [D]; linarith only [hR]
  have hb := (polynomialBrownianEnvelope_bound_provider
    ⟨3 / 4, by norm_num, by norm_num⟩ (fun i => originalPath M.val i) M.property.ne).2
  let A := D * E + 1
  have hDE : 0 ≤ D * E := mul_nonneg (zero_le_one.trans hD) hE
  have hA : 0 < A := by dsimp only [A]; positivity
  refine ⟨A, hA, fun ε i t hε => ?_⟩
  have hpoly : 0 ≤ 1 + |t| ^ (3 / 4 : ℝ) := by positivity
  have hEA : E ≤ A := by
    have h := mul_le_mul_of_nonneg_right hD hE
    dsimp only [A]
    linarith only [h]
  by_cases hz : ε.val = 0
  · simp only [environment, hz, ↓reduceDIte]
    exact (hb i t).trans (mul_le_mul_of_nonneg_right hEA hpoly)
  · let e : PositiveReal := ⟨ε.val, lt_of_le_of_ne ε.property (Ne.symm hz)⟩
    obtain ⟨_, _, hn, hs, hi, hm⟩ := φ.rescale_properties_provider e
    -- R `Beps_grow`: average the common increment bound over the scaled kernel.
    have hint := (mollified_increment_polynomial_bound (originalPath M.val i)
      (φ.rescale e) id continuous_id hi hn hm E R hE
      (mul_nonneg φ.radius_pos.le s.property) (hb i) (fun r hr =>
        (abs_le.mpr (hs (subset_tsupport _ hr))).trans
          (mul_le_mul_of_nonneg_left hε φ.radius_pos.le)) t).2
    simp only [environment, hz, ↓reduceDIte, mollifiedEnvironment, smoothingIntegrand]
    change |∫ r, φ.rescale e r * (M.val.val i (t - r) - M.val.val i (-r))| ≤ _
    exact hint.trans (mul_le_mul_of_nonneg_right
      (show D * E ≤ A from le_add_of_nonneg_right zero_le_one) hpoly)

/-- A sublinear exponential is integrable against the first-jump reference
law; R, `D_grow`, `int_uc`. -/
theorem integrable_reference_exp_sublinear (β : PositiveReal) (A : ℝ) (hA : 0 ≤ A) :
    Integrable (fun t => Real.exp (A * (1 + |t| ^ (3 / 4 : ℝ)))) (reference β 0) := by
  let d : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (β.val * Real.exp (-β.val * t))
  have hd : Measurable d := by fun_prop
  have ht : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), d t < (⊤ : ℝ≥0∞) :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  apply (integrable_withDensity_iff hd ht).mpr
  let C := β.val * Real.exp (A + A ^ 4 / (β.val / 2) ^ 3)
  -- Young's inequality leaves half of the reference's exponential decay.
  have hdom : IntegrableOn (fun t => C * Real.exp ((-β.val / 2) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith only [β.property] : -β.val / 2 < 0) 0).const_mul C
  apply hdom.mono' ?_
  swap
  · simp only [d, ENNReal.toReal_ofReal (mul_nonneg β.property.le (Real.exp_nonneg _))]
    have hp : (0 : ℝ) ≤ 3 / 4 := by norm_num
    fun_prop
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht0
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg),
    ENNReal.toReal_ofReal (mul_nonneg β.property.le (Real.exp_nonneg _))]
  have hy := mul_rpow_three_quarters_le A (β.val / 2) t hA (half_pos β.property) ht0.le
  rw [abs_of_pos ht0]
  calc
    _ = β.val * Real.exp (A * (1 + t ^ (3 / 4 : ℝ)) - β.val * t) := by
      rw [Real.exp_sub, show -β.val * t = -(β.val * t) by ring, Real.exp_neg]
      simp only [div_eq_mul_inv]
      ring
    _ ≤ β.val * Real.exp (A + A ^ 4 / (β.val / 2) ^ 3 + (-β.val / 2) * t) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hy])) β.property.le
    _ = _ := by rw [Real.exp_add]; ring

/-- The one-jump Hamiltonians have a common sublinear envelope on compact
sets of starts; R, `D_grow`. -/
theorem hamiltonian_bounded_scale_bound {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (K : Set ℝ) (hK : IsCompact K) (s : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ≥0) (x t : ℝ), ε.val ≤ s.val → x ∈ K →
      |hamiltonian (environment M.val ε) x 0 t| ≤ C * (1 + |t| ^ (3 / 4 : ℝ)) := by
  obtain ⟨A, hA, hb⟩ := environment_bounded_scale_bound M s
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  let C := 3 * A * (1 + R ^ (3 / 4 : ℝ))
  have hRp : 0 ≤ R ^ (3 / 4 : ℝ) := Real.rpow_nonneg hR.le _
  have hC : 0 < C := mul_pos (mul_pos (by norm_num) hA) (by positivity)
  refine ⟨C, hC, fun ε x t hε hx => ?_⟩
  have hxR : |x| ≤ R := by
    simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hKR hx
  have hxpow := Real.rpow_le_rpow (abs_nonneg x) hxR (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have hxtpow : |x + t| ^ (3 / 4 : ℝ) ≤ R ^ (3 / 4 : ℝ) + |t| ^ (3 / 4 : ℝ) :=
    (Real.rpow_le_rpow (abs_nonneg _) ((abs_add_le x t).trans (add_le_add hxR le_rfl))
      (by norm_num)).trans
        (Real.rpow_add_le_add_rpow hR.le (abs_nonneg t) (by norm_num) (by norm_num))
  have hpoly : 2 * (1 + |x + t| ^ (3 / 4 : ℝ)) + (1 + |x| ^ (3 / 4 : ℝ)) ≤
      3 * (1 + R ^ (3 / 4 : ℝ)) * (1 + |t| ^ (3 / 4 : ℝ)) := by
    nlinarith only [hxpow, hxtpow, Real.rpow_nonneg (abs_nonneg t) (3 / 4 : ℝ),
      mul_nonneg hRp (Real.rpow_nonneg (abs_nonneg t) (3 / 4 : ℝ))]
  -- Sum the three path terms in the printed Hamiltonian.
  have h0 := hb ε 0 (x + t) hε
  have h1 := hb ε 1 (x + t) hε
  have h2 := hb ε 0 x hε
  have hsum := (abs_add_le (environment M.val ε 1 (x + t))
    (environment M.val ε 0 (x + t) - environment M.val ε 0 x)).trans
      (add_le_add le_rfl (abs_sub _ _))
  have hmajor := mul_le_mul_of_nonneg_left hpoly hA.le
  simp only [hamiltonian, ↓reduceIte]
  dsimp only [C]
  nlinarith only [h0, h1, h2, hsum, hmajor]

/-- Rescaling the path convolution puts its kernel on a fixed compact support;
R, `Beps_path`. The paths are pinned at zero. -/
theorem environment_eq_fixed_kernel {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (hzero : ∀ i, M.val i 0 = 0) (ε : ℝ≥0) (i : Fin 2) (t : ℝ) :
    Integrable (fun r => φ.toFun r * (M.val i (t - ε.val * r) - M.val i (-(ε.val * r)))) ∧
    environment M ε i t = ∫ r, φ.toFun r *
      (M.val i (t - ε.val * r) - M.val i (-(ε.val * r))) := by
  have hs : HasCompactSupport φ.toFun :=
    isCompact_Icc.of_isClosed_subset isClosed_closure φ.support_subset
  refine ⟨?_, ?_⟩
  · exact (φ.smooth.continuous.mul
      (((M.property.1 i).comp (continuous_const.sub (continuous_const.mul continuous_id))).sub
        ((M.property.1 i).comp (continuous_const.mul continuous_id).neg))).integrable_of_hasCompactSupport
          hs.mul_right
  by_cases hε : ε.val = 0
  · simp only [environment, hε, ↓reduceDIte, zero_mul, sub_zero, neg_zero, hzero,
      integral_mul_const, φ.integral_eq_one, one_mul]
  · let e : PositiveReal := ⟨ε.val, lt_of_le_of_ne ε.property (Ne.symm hε)⟩
    let f : ℝ → ℝ := fun r => φ.toFun r *
      (M.val i (t - ε.val * r) - M.val i (-(ε.val * r)))
    have heq : (fun r => smoothingIntegrand φ.toFun e M.val i t r) =
        fun r => ε.val⁻¹ * f (r / ε.val) := by
      funext r
      simp only [smoothingIntegrand, f, e, mul_div_cancel₀ _ hε, mul_assoc]
    simp only [environment, hε, ↓reduceDIte, mollifiedEnvironment]
    change (∫ r, smoothingIntegrand φ.toFun e M.val i t r) = _
    rw [heq, integral_const_mul, Measure.integral_comp_div, abs_of_pos e.property,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hε, one_mul]

/-- Pathwise mollification is jointly continuous down to scale zero for pinned
continuous inputs; R, `Beps_path`, `D_Hloc`. -/
theorem jointly_continuous_environment {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (hzero : ∀ i, M.val i 0 = 0) (i : Fin 2) :
    Continuous (fun z : ℝ≥0 × ℝ => environment M z.1 i z.2) := by
  have hs : HasCompactSupport φ.toFun :=
    isCompact_Icc.of_isClosed_subset isClosed_closure φ.support_subset
  -- A fixed compact support permits continuity under the pathwise integral.
  have hc : Continuous (fun z : ℝ × ℝ => ∫ r, φ.toFun r *
      (M.val i (z.2 - z.1 * r) - M.val i (-(z.1 * r)))) := by
    apply continuousOn_univ.mp
    apply continuousOn_integral_of_compact_support hs
    · apply Continuous.continuousOn
      exact (φ.smooth.continuous.comp continuous_snd).mul
        (((M.property.1 i).comp (continuous_fst.snd.sub (continuous_fst.fst.mul continuous_snd))).sub
          ((M.property.1 i).comp (continuous_fst.fst.mul continuous_snd).neg))
    · intro z r _ hr
      rw [image_eq_zero_of_notMem_tsupport hr, zero_mul]
  have heq : (fun z : ℝ≥0 × ℝ => environment M z.1 i z.2) =
      fun z => ∫ r, φ.toFun r * (M.val i (z.2 - z.1.val * r) - M.val i (-(z.1.val * r))) :=
    funext fun z => (environment_eq_fixed_kernel M hzero z.1 i z.2).2
  rw [heq]
  exact hc.comp ((NNReal.continuous_coe.comp continuous_fst).prodMk continuous_snd)

/-- Each jump-coordinate Hamiltonian is continuous;
Z, `eq:H`, R, `int_uc`. -/
theorem continuous_hamiltonian_jump {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : ℝ≥0) (x : ℝ) :
    Continuous (hamiltonian (environment M ε) x 0) := by
  change Continuous (fun t => environment M ε 1 (x + t) +
    (environment M ε 0 (x + t) - environment M ε 0 x))
  exact ((continuous_environment M ε 1).comp (continuous_const.add continuous_id)).add
    (((continuous_environment M ε 0).comp (continuous_const.add continuous_id)).sub continuous_const)

/-- Polynomial inputs have every quenched positive weight moment, at each
fixed scale; R, `D_grow`, `int_uc`. -/
theorem integrable_hamiltonian_weight {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (ε : ℝ≥0) (x q : ℝ) (hq : 0 < q) :
    Integrable (fun t => Real.exp (q * β.val * hamiltonian (environment M.val ε) x 0 t))
      (reference β 0) := by
  obtain ⟨C, hC, hb⟩ := hamiltonian_bounded_scale_bound M {x} isCompact_singleton ε
  have hg := integrable_reference_exp_sublinear β (q * β.val * C)
    (mul_nonneg (mul_nonneg hq.le β.property.le) hC.le)
  refine hg.mono'
    (Real.continuous_exp.comp ((continuous_hamiltonian_jump M.val ε x).const_mul _)).aestronglyMeasurable ?_
  apply Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have h := (le_abs_self _).trans (hb ε x t le_rfl (mem_singleton x))
  exact (mul_le_mul_of_nonneg_left h (mul_nonneg hq.le β.property.le)).trans_eq (by ring)

/-- Weight differences are continuous in scale and start after integration,
on the Brownian polynomial path domain; R, `int_uc`, `D_Hloc`. -/
theorem continuousAt_weight_difference_integral {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (hzero : ∀ i, M.val.val i 0 = 0)
    (q : ℝ) (hq : 0 < q) (a : ℝ) :
    (∀ z : ℝ≥0 × ℝ, Integrable (fun t =>
      |Real.exp (q * β.val * hamiltonian (environment M.val z.1) z.2 0 t) -
        Real.exp (q * β.val * hamiltonian (environment M.val 0) z.2 0 t)|) (reference β 0)) ∧
    ContinuousAt (fun z : ℝ≥0 × ℝ => ∫ t,
      |Real.exp (q * β.val * hamiltonian (environment M.val z.1) z.2 0 t) -
        Real.exp (q * β.val * hamiltonian (environment M.val 0) z.2 0 t)|
      ∂reference β 0) (0, a) := by
  refine ⟨fun z => ((integrable_hamiltonian_weight M z.1 z.2 q hq).sub
    (integrable_hamiltonian_weight M 0 z.2 q hq)).abs, ?_⟩
  obtain ⟨C, hC, hb⟩ := hamiltonian_bounded_scale_bound M (Icc (a - 1) (a + 1)) isCompact_Icc 1
  let g : ℝ → ℝ := fun t => Real.exp (q * β.val * C * (1 + |t| ^ (3 / 4 : ℝ)))
  have hg : Integrable g (reference β 0) := integrable_reference_exp_sublinear β _
    (mul_nonneg (mul_nonneg hq.le β.property.le) hC.le)
  have hmajor (ε : ℝ≥0) (x t : ℝ) (hε : ε.val ≤ 1) (hx : x ∈ Icc (a - 1) (a + 1)) :
      Real.exp (q * β.val * hamiltonian (environment M.val ε) x 0 t) ≤ g t := by
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb ε x t hε hx))
      (mul_nonneg hq.le β.property.le)).trans_eq (by ring)
  -- Local uniform polynomial domination controls both terms of the difference.
  apply continuousAt_of_dominated (bound := fun t => 2 * g t)
  · exact Eventually.of_forall fun z =>
      ((((Real.continuous_exp.comp ((continuous_hamiltonian_jump M.val z.1 z.2).const_mul _)).sub
        (Real.continuous_exp.comp ((continuous_hamiltonian_jump M.val 0 z.2).const_mul _))).abs).aestronglyMeasurable)
  · have he : ∀ᶠ z : ℝ≥0 × ℝ in 𝓝 (0, a), z.1 < 1 ∧ z.2 ∈ Ioo (a - 1) (a + 1) :=
      ((continuous_fst.tendsto (0, a)).eventually (gt_mem_nhds (by norm_num))).and
        ((continuous_snd.tendsto (0, a)).eventually (Ioo_mem_nhds (by linarith) (by linarith)))
    filter_upwards [he] with z hz
    apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (by
      rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
      have h0 := hmajor z.1 z.2 t hz.1.le ⟨hz.2.1.le, hz.2.2.le⟩
      have h1 := hmajor 0 z.2 t (by norm_num) ⟨hz.2.1.le, hz.2.2.le⟩
      linarith only [h0, h1])
  · exact hg.const_mul 2
  · apply Eventually.of_forall
    intro t
    have hc (γ : ℝ) : Continuous (fun z : ℝ≥0 × ℝ =>
        hamiltonian (environment M.val z.1) z.2 0 γ) := by
      change Continuous (fun z : ℝ≥0 × ℝ => environment M.val z.1 1 (z.2 + γ) +
        (environment M.val z.1 0 (z.2 + γ) - environment M.val z.1 0 z.2))
      exact ((jointly_continuous_environment M.val hzero 1).comp
        (continuous_fst.prodMk (continuous_snd.add_const γ))).add
          (((jointly_continuous_environment M.val hzero 0).comp
            (continuous_fst.prodMk (continuous_snd.add_const γ))).sub
              (jointly_continuous_environment M.val hzero 0))
    have hbase : Continuous (fun z : ℝ≥0 × ℝ =>
        hamiltonian (environment M.val 0) z.2 0 t) :=
      (hc t).comp (continuous_const.prodMk continuous_snd)
    exact ((Real.continuous_exp.comp ((hc t).const_mul _)).sub
      (Real.continuous_exp.comp (hbase.const_mul _))).abs.continuousAt

/-- Quenched weight integrals are jointly continuous in scale and start;
R, `int_uc`, `conv_Z`. -/
theorem continuous_weight_integral {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (hzero : ∀ i, M.val.val i 0 = 0)
    (q : ℝ) (hq : 0 < q) :
    (∀ z : ℝ≥0 × ℝ, Integrable (fun t =>
      Real.exp (q * β.val * hamiltonian (environment M.val z.1) z.2 0 t)) (reference β 0)) ∧
    Continuous (fun z : ℝ≥0 × ℝ => ∫ t,
      Real.exp (q * β.val * hamiltonian (environment M.val z.1) z.2 0 t) ∂reference β 0) := by
  refine ⟨fun z => integrable_hamiltonian_weight M z.1 z.2 q hq, ?_⟩
  apply continuous_iff_continuousAt.mpr
  rintro ⟨e, a⟩
  obtain ⟨C, hC, hb⟩ := hamiltonian_bounded_scale_bound M
    (Icc (a - 1) (a + 1)) isCompact_Icc (e + 1)
  let g : ℝ → ℝ := fun t => Real.exp (q * β.val * C * (1 + |t| ^ (3 / 4 : ℝ)))
  have hg : Integrable g (reference β 0) := integrable_reference_exp_sublinear β _
    (mul_nonneg (mul_nonneg hq.le β.property.le) hC.le)
  -- The common tail dominator works in a neighborhood of each parameter pair.
  apply continuousAt_of_dominated (bound := g)
  · exact Eventually.of_forall fun z =>
      (Real.continuous_exp.comp ((continuous_hamiltonian_jump M.val z.1 z.2).const_mul _)).aestronglyMeasurable
  · have he : ∀ᶠ z : ℝ≥0 × ℝ in 𝓝 (e, a), z.1 < e + 1 ∧ z.2 ∈ Ioo (a - 1) (a + 1) :=
      ((continuous_fst.tendsto (e, a)).eventually (gt_mem_nhds (lt_add_one e))).and
        ((continuous_snd.tendsto (e, a)).eventually (Ioo_mem_nhds (by linarith) (by linarith)))
    filter_upwards [he] with z hz
    apply Eventually.of_forall
    intro t
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hb z.1 z.2 t hz.1.le ⟨hz.2.1.le, hz.2.2.le⟩))
      (mul_nonneg hq.le β.property.le)).trans_eq (by ring)
  · exact hg
  · apply Eventually.of_forall
    intro t
    have hc : Continuous (fun z : ℝ≥0 × ℝ =>
        hamiltonian (environment M.val z.1) z.2 0 t) := by
      change Continuous (fun z : ℝ≥0 × ℝ => environment M.val z.1 1 (z.2 + t) +
        (environment M.val z.1 0 (z.2 + t) - environment M.val z.1 0 z.2))
      exact ((jointly_continuous_environment M.val hzero 1).comp
        (continuous_fst.prodMk (continuous_snd.add_const t))).add
          (((jointly_continuous_environment M.val hzero 0).comp
            (continuous_fst.prodMk (continuous_snd.add_const t))).sub
              (jointly_continuous_environment M.val hzero 0))
    exact (Real.continuous_exp.comp (hc.const_mul _)).continuousAt

/-- Partition functions on polynomial pinned inputs are jointly continuous,
including the terminal point mass; R, `conv_Z`, Z, `eq:top`. -/
theorem jointly_continuous_Z {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (hzero : ∀ i, M.val.val i 0 = 0) (k : Fin 2) :
    Continuous (fun z : ℝ≥0 × ℝ => Z M.val z.1 z.2 k) := by
  fin_cases k
  · change Continuous (fun z : ℝ≥0 × ℝ => Z M.val z.1 z.2 0)
    have heq : (fun z : ℝ≥0 × ℝ => Z M.val z.1 z.2 0) =
        fun z => β.val⁻¹ * ∫ t,
          Real.exp (β.val * hamiltonian (environment M.val z.1) z.2 0 t) ∂reference β 0 := by
      funext z
      simp [Z, partition, normalization, PathLaws.StationaryOneLevel.weight, fullCutoff, zeroTilt]
    rw [heq]
    simpa only [one_mul] using (continuous_weight_integral M hzero 1 zero_lt_one).2.const_mul β.val⁻¹
  · change Continuous (fun z : ℝ≥0 × ℝ => Z M.val z.1 z.2 1)
    have heq : (fun z : ℝ≥0 × ℝ => Z M.val z.1 z.2 1) =
        fun z => Real.exp (β.val * environment M.val z.1 1 z.2) :=
      funext fun z => (terminal_level_provider M.val z.1 z.2).1
    rw [heq]
    exact Real.continuous_exp.comp ((jointly_continuous_environment M.val hzero 1).const_mul _)

/-- The normalized-density estimate used in local total variation convergence;
R, `Q_uc`. Both normalizing integrals are positive. -/
theorem normalized_density_l1_bound {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (u v : X → ℝ) (hu : Integrable u μ) (hv : Integrable v μ)
    (hvpos : ∀ x, 0 ≤ v x) (c d : ℝ) (hc : 0 < c) (hd : 0 < d)
    (hcu : (∫ x, u x ∂μ) = c) (hdv : (∫ x, v x ∂μ) = d) :
    Integrable (fun x => |u x - v x|) μ ∧
    Integrable (fun x => |u x / c - v x / d|) μ ∧
    (∫ x, |u x / c - v x / d| ∂μ) ≤ (2 / c) * ∫ x, |u x - v x| ∂μ := by
  have hdiff : Integrable (fun x => |u x - v x|) μ := (hu.sub hv).abs
  have hnorm : Integrable (fun x => |u x / c - v x / d|) μ :=
    ((hu.div_const c).sub (hv.div_const d)).abs
  -- Split into the weight difference and the normalization difference.
  have halg (x : X) : u x / c - v x / d =
      (u x - v x) / c + (1 / c - 1 / d) * v x := by ring
  have hpoint (x : X) : |u x / c - v x / d| ≤
      |u x - v x| / c + |1 / c - 1 / d| * v x := by
    rw [halg]
    exact (abs_add_le _ _).trans_eq (by
      rw [abs_div, abs_of_pos hc, abs_mul, abs_of_nonneg (hvpos x)])
  have hint := integral_mono_ae hnorm
    ((hdiff.div_const c).add (hv.const_mul |1 / c - 1 / d|)) (Eventually.of_forall hpoint)
  simp only [Pi.add_apply] at hint
  rw [integral_add (hdiff.div_const c) (hv.const_mul _), integral_div, integral_const_mul, hdv] at hint
  have hconstant : |1 / c - 1 / d| * d = |c - d| / c := by
    rw [show 1 / c - 1 / d = (d - c) / (c * d) by field_simp,
      abs_div, abs_mul, abs_of_pos hc, abs_of_pos hd, abs_sub_comm]
    field_simp
  rw [hconstant] at hint
  -- The normalizers differ by at most the unnormalized L¹ distance.
  have hnormalizers : |c - d| ≤ ∫ x, |u x - v x| ∂μ := by
    rw [← hcu, ← hdv, ← integral_sub hu hv]
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := μ) (fun x => u x - v x)
  refine ⟨hdiff, hnorm, hint.trans ?_⟩
  have h := div_le_div_of_nonneg_right hnormalizers hc.le
  calc
    _ ≤ (∫ x, |u x - v x| ∂μ) / c + (∫ x, |u x - v x| ∂μ) / c := add_le_add le_rfl h
    _ = _ := by ring

/-- At terminal level the normalized density is one at the only reference
atom; Z, `eq:top`. -/
theorem terminal_density_at_zero {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : ℝ≥0) (x : ℝ) :
    density M ε x 1 fullCutoff (zeroTilt β) 0 = 1 := by
  change normalization β 1 * weight β (environment M ε) x 1 fullCutoff (zeroTilt β) 0 /
    Z M ε x 1 = 1
  rw [(terminal_level_provider M ε x).1]
  simp [normalization, PathLaws.StationaryOneLevel.weight, zeroTilt, hamiltonian,
    fullCutoff, (Real.exp_pos _).ne']

/-- The local total variation estimate in terms of the unnormalized weight
difference; R, `Q_uc`, with Z's printed factor `β⁻¹`. -/
theorem density_l1_estimate {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : ℝ≥0) (x : ℝ) :
    Integrable (fun t => |Real.exp (β.val * hamiltonian (environment M ε) x 0 t) -
      Real.exp (β.val * hamiltonian (environment M 0) x 0 t)|) (reference β 0) ∧
    Integrable (fun t => |density M ε x 0 fullCutoff (zeroTilt β) t -
      density M 0 x 0 fullCutoff (zeroTilt β) t|) (reference β 0) ∧
    (∫ t, |density M ε x 0 fullCutoff (zeroTilt β) t -
      density M 0 x 0 fullCutoff (zeroTilt β) t| ∂reference β 0) ≤
      (2 * β.val⁻¹ / Z M ε x 0) * ∫ t,
        |Real.exp (β.val * hamiltonian (environment M ε) x 0 t) -
          Real.exp (β.val * hamiltonian (environment M 0) x 0 t)| ∂reference β 0 := by
  let w : ℝ≥0 → ℝ → ℝ := fun e t => Real.exp (β.val * hamiltonian (environment M e) x 0 t)
  have hweight (e : ℝ≥0) : weight β (environment M e) x 0 fullCutoff (zeroTilt β) = w e := by
    funext t
    simp [PathLaws.StationaryOneLevel.weight, zeroTilt, fullCutoff, w]
  have hi (e : ℝ≥0) : Integrable (w e) (reference β 0) := by
    rw [← hweight]
    exact (partition_pos_provider M e x 0 fullCutoff (zeroTilt β)).1
  have hz (e : ℝ≥0) : (∫ t, β.val⁻¹ * w e t ∂reference β 0) = Z M e x 0 := by
    rw [integral_const_mul]
    simp only [Z, partition, hweight, normalization, Fin.val_zero, Nat.sub_zero, pow_one]
  have hp (e : ℝ≥0) : 0 < Z M e x 0 :=
    (partition_pos_provider M e x 0 fullCutoff (zeroTilt β)).2
  have hd (e : ℝ≥0) (t : ℝ) : density M e x 0 fullCutoff (zeroTilt β) t =
      β.val⁻¹ * w e t / Z M e x 0 := by
    simp only [density, hweight, normalization, Fin.val_zero, Nat.sub_zero, pow_one, Z]
  -- Apply the normalized-density inequality before estimating the weights.
  have hb := normalized_density_l1_bound (reference β 0)
    (fun t => β.val⁻¹ * w ε t) (fun t => β.val⁻¹ * w 0 t)
    ((hi ε).const_mul _) ((hi 0).const_mul _)
    (fun t => mul_nonneg (inv_nonneg.mpr β.property.le) (Real.exp_nonneg _))
    (Z M ε x 0) (Z M 0 x 0) (hp ε) (hp 0) (hz ε) (hz 0)
  have habs (t : ℝ) : |β.val⁻¹ * w ε t - β.val⁻¹ * w 0 t| =
      β.val⁻¹ * |w ε t - w 0 t| := by
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr β.property)]
  refine ⟨((hi ε).sub (hi 0)).abs, ?_, ?_⟩
  · simpa only [hd] using hb.2.1
  · simp_rw [habs] at hb
    rw [integral_const_mul] at hb
    simp_rw [hd]
    exact hb.2.2.trans_eq (by ring)

end KPZHorizon.Zhang
