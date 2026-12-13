module

public import KPZHorizon.Zhang.Model
public import PathLaws.Polymer.StationaryOneLevel.LocalizationSmooth
public import PathLaws.Polymer.StationaryOneLevel.ModelDomain
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-!
# Spatial differentiation of Zhang's one-level free energy

The uncut cases of pinned ZH-E6 (5a), (8), (9), and (27) give the
spatial derivative and its continuity, as in R, `pf_uxeps1`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

/-- The uncut form of the localized derivative, on the polynomial path
domain; R, `pf_uxeps1`, pinned ZH-E6 (27). -/
theorem uncut_free_energy_hasDerivAt {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (ε : PositiveReal) (x : ℝ) :
    Integrable (velocity M.val ε x) (Q M.val ⟨ε.val, ε.property.le⟩ x 0) ∧
    HasDerivAt (fun u => F M.val ⟨ε.val, ε.property.le⟩ u 0)
      (∫ t, velocity M.val ε x t ∂Q M.val ⟨ε.val, ε.property.le⟩ x 0) x := by
  let A : ℝ≥0 := ⟨|x| + 1, by positivity⟩
  have hx : x ∈ Ioo (-(A : ℝ)) A := by
    change -(|x| + 1) < x ∧ x < |x| + 1
    constructor <;> linarith only [neg_abs_le x, le_abs_self x]
  let a : Icc (-(A : ℝ)) A := ⟨x, ⟨hx.1.le, hx.2.le⟩⟩
  let χ := uncutSmoothCutoff (realMollifier_is_mollifier φ) M ε A
  -- The uncut endpoint measure is the existing Gibbs measure.
  obtain ⟨hi, f, hd, he⟩ := smooth_spatial_derivative_provider
    (realMollifier_is_mollifier φ) M ε A χ a
  have hQ := smoothQ_uncut (realMollifier_is_mollifier φ) M ε A a
  have hr : smoothRemainder χ a = 0 := by
    simp only [smoothRemainder, χ, uncutSmoothCutoff, deriv_const, zero_mul, integral_zero, mul_zero]
  rw [hr, add_zero, hQ] at hd
  refine ⟨hQ ▸ hi, hd.congr_of_eventuallyEq ?_⟩
  -- The guarded germ is the actual free energy on a neighborhood of x.
  filter_upwards [he, isOpen_Ioo.mem_nhds hx] with u hu huA
  rw [hu.2.2]
  change β.val⁻¹ * Real.log (Z M.val ⟨ε.val, ε.property.le⟩ u 0) = _
  rw [← smoothZ_uncut (realMollifier_is_mollifier φ) M ε A
    ⟨u, ⟨huA.1.le, huA.2.le⟩⟩]
  rfl

/-- The quenched noise insertion is continuous in the starting point;
R, `pf_uxeps1`, domination by pinned ZH-E6 (5a). -/
theorem continuous_uncut_derivative {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (ε : PositiveReal) :
    Continuous (fun x => ∫ t, velocity M.val ε x t ∂Q M.val ⟨ε.val, ε.property.le⟩ x 0) := by
  let W (u t : ℝ) := smoothWeight M.val ε (fun _ => 1) u (zeroTilt β) t
  let N (u : ℝ) := ∫ t in Ioi 0, W u t * velocity M.val ε u t
  have hratio (u : ℝ) :
      (∫ t, velocity M.val ε u t ∂Q M.val ⟨ε.val, ε.property.le⟩ u 0) =
        N u / Z M.val ⟨ε.val, ε.property.le⟩ u 0 := by
    let A : ℝ≥0 := ⟨|u|, abs_nonneg u⟩
    let a : Icc (-(A : ℝ)) A := ⟨u, abs_le.mp (le_refl |u|)⟩
    let χ := uncutSmoothCutoff (realMollifier_is_mollifier φ) M ε A
    have hQ := smoothQ_uncut (realMollifier_is_mollifier φ) M ε A a
    have hi := (uncut_free_energy_hasDerivAt M ε u).1
    rw [← hQ] at hi ⊢
    rw [(integral_smoothQ χ a _ hi).2,
      smoothZ_uncut (realMollifier_is_mollifier φ) M ε A a]
    rfl
  have hZ : Continuous (fun u => Z M.val ⟨ε.val, ε.property.le⟩ u 0) := by
    have hF : Continuous (fun u => F M.val ⟨ε.val, ε.property.le⟩ u 0) :=
      (show Differentiable ℝ (fun u => F M.val ⟨ε.val, ε.property.le⟩ u 0) from
        fun u => (uncut_free_energy_hasDerivAt M ε u).2.differentiableAt).continuous
    have he (u : ℝ) : Z M.val ⟨ε.val, ε.property.le⟩ u 0 =
        Real.exp (β.val * F M.val ⟨ε.val, ε.property.le⟩ u 0) := by
      change Z M.val ⟨ε.val, ε.property.le⟩ u 0 =
        Real.exp (β.val * (β.val⁻¹ * Real.log (Z M.val ⟨ε.val, ε.property.le⟩ u 0)))
      rw [← mul_assoc, mul_inv_cancel₀ β.property.ne', one_mul]
      exact (Real.exp_log (show 0 < Z M.val ⟨ε.val, ε.property.le⟩ u 0 from
        (partition_pos_provider M.val ⟨ε.val, ε.property.le⟩ u 0 fullCutoff (zeroTilt β)).2)).symm
    exact (Real.continuous_exp.comp (continuous_const.mul hF)).congr (fun u => (he u).symm)
  have hN : Continuous N := by
    apply continuous_iff_continuousAt.mpr
    intro x
    obtain ⟨C, _, hb⟩ := weighted_spatial_tail_provider (realMollifier_is_mollifier φ) ε
      (Icc (x - 1) (x + 1)) isCompact_Icc (zeroTilt β)
    let K := C * (1 + envelope M) * Real.exp (C * envelope M + C * envelope M ^ 4)
    let b (t : ℝ) := K * ((1 + t ^ (3 / 4 : ℝ)) * Real.exp (-β.val * t / 2))
    have hbi : IntegrableOn b (Ioi 0) := by
      have hi (q : ℝ) (hq : -1 < q) := integrableOn_rpow_mul_exp_neg_mul_rpow
        (p := 1) (b := β.val / 2) hq zero_lt_one (half_pos β.property)
      change Integrable b (volume.restrict (Ioi 0))
      convert ((hi 0 (by norm_num)).add (hi (3 / 4) (by norm_num))).const_mul K using 1
      funext t
      simp only [Real.rpow_one, Real.rpow_zero, one_mul, b, Pi.add_apply]
      rw [show -(β.val / 2) * t = -β.val * t / 2 by ring]
      ring
    have hW (u : ℝ) : Continuous (W u) :=
      continuous_smoothWeight (realMollifier_is_mollifier φ) M.val ε _ continuous_const u (zeroTilt β)
    apply continuousAt_of_dominated
      (Eventually.of_forall fun u => ((hW u).mul
        (continuous_velocity (realMollifier_is_mollifier φ) M.val ε u)).aestronglyMeasurable)
      ?_ hbi ?_
    · have hx : x ∈ Ioo (x - 1) (x + 1) := by constructor <;> linarith
      filter_upwards [isOpen_Ioo.mem_nhds hx] with u hu
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have htail : W u t * (1 + |velocity M.val ε u t|) ≤ b t := by
        simpa only [W, velocity, b, K, smoothWeight, one_mul, zeroTilt, zero_mul,
          zero_add, sub_zero, mul_assoc] using hb M u ⟨hu.1.le, hu.2.le⟩ t ht.le
      have hpos : 0 ≤ W u t := mul_nonneg zero_le_one (Real.exp_nonneg _)
      simp only [Pi.mul_apply]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos]
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hpos).trans htail
    · apply Eventually.of_forall
      intro t
      have hc (i : Fin 2) := continuous_environment_noise (realMollifier_is_mollifier φ) M.val ε i
      have hH : Continuous (fun u => hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) u 0 t) :=
        ((hc 1).1.comp (continuous_id.add_const t)).add
          (((hc 0).1.comp (continuous_id.add_const t)).sub (hc 0).1)
      have hv : Continuous (fun u => velocity M.val ε u t) :=
        (((hc 0).2.comp (continuous_id.add_const t)).sub (hc 0).2).add
          ((hc 1).2.comp (continuous_id.add_const t))
      have hec : Continuous (fun u => Real.exp (β.val *
          (hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) u 0 t - t))) :=
        Real.continuous_exp.comp ((hH.sub continuous_const).const_mul β.val)
      have hmul : Continuous (fun u => Real.exp (β.val *
          (hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) u 0 t - t)) * velocity M.val ε u t) :=
        hec.mul hv
      simpa only [W, smoothWeight, one_mul, zeroTilt, zero_mul, zero_add, Pi.mul_apply,
        Pi.sub_apply, Function.comp_def]
        using hmul.continuousAt (x := x)
  have hpos (u : ℝ) := (partition_pos_provider M.val ⟨ε.val, ε.property.le⟩ u 0 fullCutoff (zeroTilt β)).2
  exact (hN.div hZ (fun u => (hpos u).ne')).congr (fun u => (hratio u).symm)

/-- Fixed-scale spatial differentiation is the integrable quenched noise
insertion; Z, `eq:mollified-spatial-derivative`, R, `pf_uxeps1`. -/
theorem mollified_spatial_derivative_provider {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    (ε : PositiveReal) :
    ∀ᵐ M ∂P, ContDiff ℝ 1 (fun x => F M ⟨ε.val, ε.property.le⟩ x 0) ∧
      ∀ x : ℝ,
        Integrable (fun γ => noise M ε 1 (x + γ) +
          noise M ε 0 (x + γ) - noise M ε 0 x)
          (Q M ⟨ε.val, ε.property.le⟩ x 0) ∧
        HasDerivAt (fun u => F M ⟨ε.val, ε.property.le⟩ u 0)
          (∫ γ, noise M ε 1 (x + γ) + noise M ε 0 (x + γ) - noise M ε 0 x
            ∂Q M ⟨ε.val, ε.property.le⟩ x 0) x := by
  have _ := hind
  -- The common polynomial event supports pathwise dominated differentiation.
  filter_upwards [(polynomial_envelope_tail_provider P hB).1] with M hM
  let Mp : PolynomialModel β φ.toFun := ⟨M, hM⟩
  have hd := uncut_free_energy_hasDerivAt Mp ε
  have he (x t : ℝ) : velocity M ε x t =
      noise M ε 1 (x + t) + noise M ε 0 (x + t) - noise M ε 0 x := by
    dsimp only [velocity]
    ring
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun x => (hd x).2.differentiableAt, ?_⟩, ?_⟩
  · exact (continuous_uncut_derivative Mp ε).congr (fun x => (hd x).2.deriv.symm)
  · intro x
    have hfun : velocity M ε x = fun t =>
        noise M ε 1 (x + t) + noise M ε 0 (x + t) - noise M ε 0 x := funext (he x)
    simpa only [Mp, hfun] using hd x

/-- Measurable difference quotients give a measurable derivative whenever
it exists almost surely; the expectation interchange in pinned ZH-E6 (27). -/
theorem aestronglyMeasurable_deriv_of_sections {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Ω → ℝ → ℝ) (x : ℝ)
    (hf : ∀ u, AEStronglyMeasurable (fun s => f s u) P)
    (hd : ∀ᵐ s ∂P, DifferentiableAt ℝ (f s) x) :
    AEStronglyMeasurable (fun s => deriv (f s) x) P := by
  let d (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have ht : Tendsto d atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => by change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  apply aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n s => (d n)⁻¹ * (f s (x + d n) - f s x))
    (fun n => ((hf (x + d n)).sub (hf x)).const_mul ((d n)⁻¹))
  filter_upwards [hd] with s hs
  simpa only [smul_eq_mul, Function.comp_def] using hs.hasDerivAt.tendsto_slope_zero_right.comp ht

/-- Every finite polynomial in the Brownian envelope has all finite moments;
R, `B_poly`, pinned ZH-E6 (3). -/
theorem polynomial_envelope_pow_memLp {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (n : ℕ) (p : ℝ) (hp : 0 < p) :
    MemLp (fun M => (polynomialEnvelope M).toReal ^ n) (ENNReal.ofReal p) P := by
  have hm : Measurable (fun M : Model β φ.toFun => (polynomialEnvelope M).toReal ^ n) :=
    measurable_polynomialEnvelope.ennreal_toReal.pow_const n
  apply (integrable_norm_rpow_iff hm.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hp) ENNReal.ofReal_ne_top).mp
  have hi := (polynomial_brownian_envelope_moments_provider
    ⟨3 / 4, by norm_num, by norm_num⟩ P (fun i M => originalPath M i) hB).2
      ((n : ℝ) * p) (mul_nonneg n.cast_nonneg hp.le)
  simp only [polynomialEnvelope_eq_polynomialBrownianEnvelope]
  convert hi using 1
  funext M
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ENNReal.toReal_nonneg n),
    ENNReal.toReal_ofReal hp.le, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]

/-- Fixed-scale derivatives have compact-uniform finite moments;
R, `moll_Dmom`, from the uncut form of pinned ZH-E6 (9). -/
theorem spatial_derivative_moments_provider {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    (ε : PositiveReal) (K : Set ℝ) (hK : IsCompact K)
    (p : ℝ) (hp : 1 ≤ p) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ x ∈ K,
      MemLp (fun M => deriv (fun u => F M ⟨ε.val, ε.property.le⟩ u 0) x)
        (ENNReal.ofReal p) P ∧
      eLpNorm (fun M => deriv (fun u => F M ⟨ε.val, ε.property.le⟩ u 0) x)
        (ENNReal.ofReal p) P ≤ C := by
  have _ := hind
  obtain ⟨A, hA, hKA⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : ℝ)
  let R : ℝ≥0 := ⟨A, hA.le⟩
  obtain ⟨C, _, hb⟩ := smooth_velocity_bound_provider (β := β)
    (realMollifier_is_mollifier φ) ε R
  let g (M : Model β φ.toFun) := C * ((polynomialEnvelope M).toReal + (polynomialEnvelope M).toReal ^ 5)
  have h1 := polynomial_envelope_pow_memLp P hB 1 p (zero_lt_one.trans_le hp)
  have h5 := polynomial_envelope_pow_memLp P hB 5 p (zero_lt_one.trans_le hp)
  simp only [pow_one] at h1
  have hg : MemLp g (ENNReal.ofReal p) P := (h1.add h5).const_mul C
  refine ⟨eLpNorm g (ENNReal.ofReal p) P, hg, fun x hx => ?_⟩
  have hxA : x ∈ Icc (-(R : ℝ)) R := by
    have hxR : |x| ≤ A := by
      simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hKA hx
    exact abs_le.mp hxR
  have hm : AEStronglyMeasurable (fun M => deriv (fun u => F M ⟨ε.val, ε.property.le⟩ u 0) x) P :=
    aestronglyMeasurable_deriv_of_sections P _ x
      (fun u => ((measurable_F ⟨ε.val, ε.property.le⟩ 0).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      ((polynomial_envelope_tail_provider P hB).1.mono fun M hM =>
        (uncut_free_energy_hasDerivAt ⟨M, hM⟩ ε x).2.differentiableAt)
  have hbound : ∀ᵐ M ∂P, ‖deriv (fun u => F M ⟨ε.val, ε.property.le⟩ u 0) x‖ ≤ g M := by
    filter_upwards [(polynomial_envelope_tail_provider P hB).1] with M hM
    let Mp : PolynomialModel β φ.toFun := ⟨M, hM⟩
    let a : Icc (-(R : ℝ)) R := ⟨x, hxA⟩
    have hv := (hb Mp (uncutSmoothCutoff (realMollifier_is_mollifier φ) Mp ε R) a).2
    rw [smoothQ_uncut] at hv
    rw [(uncut_free_energy_hasDerivAt Mp ε x).2.deriv, Real.norm_eq_abs]
    exact (abs_integral_le_integral_abs).trans (by
      change (∫ t, |velocity M ε x t| ∂Q M ⟨ε.val, ε.property.le⟩ x 0) ≤ g M
      exact le_trans (le_add_of_nonneg_right (abs_nonneg (noise M ε 0 x))) hv)
  exact ⟨hg.mono' hm hbound, eLpNorm_mono_ae_real hm hbound⟩

/-- The uncut logarithmic and terminal bounds give polynomial domination
at each fixed scale; pinned ZH-E6 (7)–(8), including the terminal level. -/
theorem free_energy_polynomial_bound {β : PositiveReal} {φ : RealMollifier}
    (ε : PositiveReal) (A : ℝ≥0) : ∃ C : ℝ, 0 < C ∧
      ∀ (M : PolynomialModel β φ.toFun) (x : Icc (-(A : ℝ)) A) (k : Fin 2),
        |F M.val ⟨ε.val, ε.property.le⟩ x k| ≤ C * (1 + envelope M ^ 4) := by
  obtain ⟨C, hC, hb⟩ := smooth_log_endpoint_bounds_provider (β := β)
    (realMollifier_is_mollifier φ) ε A
  obtain ⟨D, hD, hg⟩ := hamiltonian_velocity_growth (β := β)
    (realMollifier_is_mollifier φ) ε A
  refine ⟨C + D, add_pos hC hD, fun M x k => ?_⟩
  have hE : 0 ≤ envelope M := ENNReal.toReal_nonneg
  have hE4 : envelope M ≤ envelope M ^ 4 := le_self_pow₀ (one_le_envelope M) (by decide)
  fin_cases k
  · have h := (hb M (uncutSmoothCutoff (realMollifier_is_mollifier φ) M ε A) x).2
    have hf : smoothF (uncutSmoothCutoff (realMollifier_is_mollifier φ) M ε A) x =
        F M.val ⟨ε.val, ε.property.le⟩ x 0 := by
      dsimp only [smoothF, F]
      rw [smoothZ_uncut]
    rw [hf] at h
    have hF := le_trans (le_add_of_nonneg_left
      (add_nonneg (abs_nonneg _) (abs_nonneg _)))
      (le_trans (le_add_of_nonneg_right (show 0 ≤ smoothEndpoint
        (uncutSmoothCutoff (realMollifier_is_mollifier φ) M ε A) x from by
          apply integral_nonneg_of_ae
          exact (ae_smoothQ_pos _ _).mono fun _ ht => ht.le)) h)
    exact hF.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD.le) (by positivity))
  · change |F M.val (⟨ε.val, ε.property.le⟩ : ℝ≥0) x 1| ≤ (C + D) * (1 + envelope M ^ 4)
    rw [(terminal_level_provider M.val ⟨ε.val, ε.property.le⟩ x).2.1]
    have h := hg M x 0 le_rfl
    simp only [Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0), add_zero, mul_one] at h
    have hfield : |environment M.val ⟨ε.val, ε.property.le⟩ 1 x| ≤ D * envelope M := by
      nlinarith only [h, abs_nonneg (hamiltonian (environment M.val ⟨ε.val, ε.property.le⟩) x 0 0),
        abs_nonneg (velocity M.val ε x 0), abs_nonneg (noise M.val ε 0 x)]
    exact hfield.trans ((mul_le_mul_of_nonneg_left
      (hE4.trans (le_add_of_nonneg_left zero_le_one)) hD.le).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (by positivity)))

/-- The fixed-scale free energies have every finite moment without positive
partition-function moment assumptions; pinned ZH-E6 (3), (8). -/
theorem free_energy_memLp {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (ε : PositiveReal) (x : ℝ) (k : Fin 2) (p : ℝ) (hp : 0 < p) :
    MemLp (fun M => F M ⟨ε.val, ε.property.le⟩ x k) (ENNReal.ofReal p) P := by
  let A : ℝ≥0 := ⟨|x|, abs_nonneg x⟩
  obtain ⟨C, _, hb⟩ := free_energy_polynomial_bound (β := β) (φ := φ) ε A
  have hm : AEStronglyMeasurable (fun M => F M ⟨ε.val, ε.property.le⟩ x k) P :=
    ((measurable_F ⟨ε.val, ε.property.le⟩ k).comp
      (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  apply ((memLp_const (1 : ℝ)).add (polynomial_envelope_pow_memLp P hB 4 p hp)).const_mul C |>.mono' hm
  filter_upwards [(polynomial_envelope_tail_provider P hB).1] with M hM
  exact (show ‖F M ⟨ε.val, ε.property.le⟩ x k‖ = |F M ⟨ε.val, ε.property.le⟩ x k| from Real.norm_eq_abs _).trans_le
    (hb ⟨M, hM⟩ ⟨x, abs_le.mp (le_refl |x|)⟩ k)

/-- On a bounded range of scales the path convolution is bounded by one
deterministic multiple of the Brownian envelope; R, `D_grow`, `LPcvg_eps`. -/
theorem uniform_environment_envelope_bound {β : PositiveReal} {φ : RealMollifier}
    (s : ℝ≥0) : ∃ C : ℝ, 0 < C ∧ ∀ (M : PolynomialModel β φ.toFun),
      (∀ i, M.val.val i 0 = 0) → ∀ (ε : ℝ≥0) (i : Fin 2) (t : ℝ), ε ≤ s →
        |environment M.val ε i t| ≤ C * envelope M * (1 + |t| ^ (3 / 4 : ℝ)) := by
  let R := φ.radius * s.val
  let C := 2 + 2 * R ^ (3 / 4 : ℝ)
  have hR : 0 ≤ R := mul_nonneg φ.radius_pos.le s.property
  refine ⟨C, by dsimp only [C]; positivity, fun M hz ε i t hε => ?_⟩
  have hb := (polynomialBrownianEnvelope_bound_provider
    ⟨3 / 4, by norm_num, by norm_num⟩ (fun j => originalPath M.val j) M.property.ne).2
  -- The fixed-kernel formula uses the same bound and the same envelope witness.
  rw [(environment_eq_fixed_kernel M.val hz ε i t).2]
  apply (mollified_increment_polynomial_bound (originalPath M.val i) φ.toFun
    (fun r => ε.val * r) (by fun_prop) φ.integrable φ.nonneg φ.integral_eq_one
    (envelope M) R ENNReal.toReal_nonneg hR (hb i) ?_ t).2
  intro r hr
  have hradius : |r| ≤ φ.radius := abs_le.mpr (φ.support_subset (subset_tsupport _ hr))
  rw [abs_mul, abs_of_nonneg ε.property]
  exact (mul_le_mul_of_nonneg_left hradius ε.property).trans
    (by simpa only [R, mul_comm φ.radius] using
      mul_le_mul_of_nonneg_right (show ε.val ≤ s.val from hε) φ.radius_pos.le)

/-- The short-interval lower bound and Young's tail bound control the
logarithm directly; R, `LPcvg_eps`, pinned ZH-E6 (6)–(7). -/
theorem free_energy_bound_of_hamiltonian_growth {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : ℝ≥0) (x m : ℝ) (hm : 0 ≤ m)
    (hb : ∀ t : ℝ, 0 ≤ t → |hamiltonian (environment M ε) x 0 t| ≤ m * (1 + t ^ (3 / 4 : ℝ))) :
    |F M ε x 0| ≤ β.val⁻¹ *
      (β.val * (2 * m + 1) + β.val * m + (β.val * m) ^ 4 / (β.val / 2) ^ 3 + |Real.log (β.val / 2)|) := by
  let w (t : ℝ) := Real.exp (β.val * (hamiltonian (environment M ε) x 0 t - t))
  have hw : IntegrableOn w (Ioi 0) ∧ Z M ε x 0 = ∫ t in Ioi 0, w t := by
    simpa only [w, hamiltonian, ↓reduceIte, sub_eq_add_neg, add_assoc] using first_jump_formula_provider M ε x
  have hlow : Real.exp (-β.val * (2 * m + 1)) ≤ Z M ε x 0 := by
    rw [hw.2]
    calc
      _ = ∫ t in Ioo (0 : ℝ) 1, Real.exp (-β.val * (2 * m + 1)) := by simp
      _ ≤ ∫ t in Ioo (0 : ℝ) 1, w t := by
        apply integral_mono_ae (integrable_const _) (hw.1.mono_set Ioo_subset_Ioi_self)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        apply Real.exp_le_exp.mpr
        have hp := Real.rpow_le_one ht.1.le ht.2.le (by norm_num : (0 : ℝ) ≤ 3 / 4)
        have hH := (neg_abs_le _).trans' (neg_le_neg (hb t ht.1.le))
        have hmul := mul_le_mul_of_nonneg_left (add_le_add_left hp 1) hm
        have hh : -(2 * m) ≤ hamiltonian (environment M ε) x 0 t := by linarith only [hH, hmul]
        have hprod := mul_le_mul_of_nonneg_left (sub_le_sub hh ht.2.le) β.property.le
        linarith only [hprod]
      _ ≤ _ := setIntegral_mono_set hw.1 (Eventually.of_forall fun t => Real.exp_nonneg _)
        (Eventually.of_forall Ioo_subset_Ioi_self)
  let δ := β.val / 2
  let a := β.val * m
  let d := a + a ^ 4 / δ ^ 3
  have hδ : 0 < δ := half_pos β.property
  have hupper : Z M ε x 0 ≤ Real.exp d / δ := by
    have hi := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ) 0).const_mul (Real.exp d)
    have h := integral_mono_ae hw.1 hi ?_
    · rw [← hw.2, integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hδ) 0] at h
      simpa only [mul_zero, Real.exp_zero, neg_div_neg_eq, mul_one_div] using h
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hH := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb t ht.le)) β.property.le
    have hy := mul_rpow_three_quarters_le a δ t (mul_nonneg β.property.le hm) hδ ht.le
    dsimp only [w, d, a, δ] at hy ⊢
    nlinarith only [hH, hy]
  have hz := (partition_pos_provider M ε x 0 fullCutoff (zeroTilt β)).2
  have hl : -β.val * (2 * m + 1) ≤ Real.log (Z M ε x 0) := (Real.le_log_iff_exp_le hz).mpr hlow
  have hu : Real.log (Z M ε x 0) ≤ d - Real.log δ := by
    have h := Real.log_le_log hz hupper
    rwa [Real.log_div (Real.exp_pos d).ne' hδ.ne', Real.log_exp] at h
  have hd : 0 ≤ d := add_nonneg (mul_nonneg β.property.le hm)
    (div_nonneg (pow_nonneg (mul_nonneg β.property.le hm) 4) (pow_nonneg hδ.le 3))
  have hlower : 0 ≤ β.val * (2 * m + 1) :=
    mul_nonneg β.property.le (by linarith only [hm])
  have habs : |Real.log (Z M ε x 0)| ≤ β.val * (2 * m + 1) + d + |Real.log δ| := by
    exact abs_le.mpr ⟨by linarith only [hl, hd, abs_nonneg (Real.log δ)],
      by linarith only [hu, neg_abs_le (Real.log δ), hlower]⟩
  change |β.val⁻¹ * Real.log (Z M ε x 0)| ≤ _
  rw [abs_mul, abs_of_pos (inv_pos.mpr β.property)]
  exact (mul_le_mul_of_nonneg_left habs (inv_pos.mpr β.property).le).trans_eq (by
    dsimp only [d, a, δ]
    ring)

/-- The log-partition functions have one polynomial majorant for all scales
between zero and one; R, `LPcvg_eps`, pinned ZH-E6 (6)–(8). -/
theorem free_energy_uniform_majorant {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (x p : ℝ) (hp : 0 < p) : ∃ g : Model β φ.toFun → ℝ,
      MemLp g (ENNReal.ofReal p) P ∧ ∀ᵐ M ∂P, ∀ ε : ℝ≥0, ε ≤ 1 →
        ∀ k : Fin 2, |F M ε x k| ≤ g M := by
  obtain ⟨C, hC, hb⟩ := uniform_environment_envelope_bound (β := β) (φ := φ) 1
  let D := 3 * C * (1 + |x| ^ (3 / 4 : ℝ))
  let δ := β.val / 2
  have hD : 0 < D := by dsimp only [D]; positivity
  have hδ : 0 < δ := half_pos β.property
  have hβ : 0 < β.val := β.property
  let g₀ (M : Model β φ.toFun) := β.val⁻¹ *
    (β.val * (2 * (D * (polynomialEnvelope M).toReal) + 1) +
      β.val * (D * (polynomialEnvelope M).toReal) +
      (β.val * (D * (polynomialEnvelope M).toReal)) ^ 4 / δ ^ 3 + |Real.log δ|)
  let g₁ (M : Model β φ.toFun) := C * (polynomialEnvelope M).toReal * (1 + |x| ^ (3 / 4 : ℝ))
  have hE := polynomial_envelope_pow_memLp P hB 1 p hp
  simp only [pow_one] at hE
  have hE4 := polynomial_envelope_pow_memLp P hB 4 p hp
  have hg₀ : MemLp g₀ (ENNReal.ofReal p) P := by
    have ht := ((((hE.const_mul (2 * D)).add (memLp_const (1 : ℝ))).const_mul β.val).add
      (hE.const_mul (β.val * D))).add
        ((hE4.const_mul ((β.val * D) ^ 4 / δ ^ 3)).add (memLp_const |Real.log δ|))
    apply (ht.const_mul β.val⁻¹).ae_eq
    exact Eventually.of_forall fun M => by
      simp only [Pi.add_apply, g₀]
      ring
  have hg₁ : MemLp g₁ (ENNReal.ofReal p) P :=
    (hE.const_mul C).mul_const (1 + |x| ^ (3 / 4 : ℝ))
  refine ⟨fun M => g₀ M + g₁ M, hg₀.add hg₁, ?_⟩
  have hzero : ∀ᵐ M ∂P, ∀ i, M.val i 0 = 0 :=
    ae_all_iff.mpr fun i => (hB i).aemeasurable_and_zero_provider.2
  filter_upwards [(polynomial_envelope_tail_provider P hB).1, hzero] with M hM hz
  intro ε hε k
  let Mp : PolynomialModel β φ.toFun := ⟨M, hM⟩
  have hE0 : 0 ≤ envelope Mp := ENNReal.toReal_nonneg
  have hg0 : 0 ≤ g₀ M := by dsimp only [g₀]; positivity
  have hg1 : 0 ≤ g₁ M := by dsimp only [g₁]; positivity
  have hH (t : ℝ) (ht : 0 ≤ t) :
      |hamiltonian (environment M ε) x 0 t| ≤ D * envelope Mp * (1 + t ^ (3 / 4 : ℝ)) := by
    have h0 := hb Mp hz ε 0 (x + t) hε
    have h1 := hb Mp hz ε 1 (x + t) hε
    have h2 := hb Mp hz ε 0 x hε
    have hs := (abs_add_le (environment M ε 1 (x + t))
      (environment M ε 0 (x + t) - environment M ε 0 x)).trans
        (add_le_add le_rfl (abs_sub _ _))
    have hpow := translated_three_quarters_le x t ht
    have hpoly : 2 * (1 + |x + t| ^ (3 / 4 : ℝ)) + (1 + |x| ^ (3 / 4 : ℝ)) ≤
        3 * (1 + |x| ^ (3 / 4 : ℝ)) * (1 + t ^ (3 / 4 : ℝ)) := by
      nlinarith only [hpow, Real.rpow_nonneg ht (3 / 4 : ℝ),
        mul_nonneg (Real.rpow_nonneg (abs_nonneg x) (3 / 4 : ℝ)) (Real.rpow_nonneg ht (3 / 4 : ℝ))]
    have hm := mul_le_mul_of_nonneg_left hpoly (mul_nonneg hC.le hE0)
    change |environment M ε 1 (x + t) + (environment M ε 0 (x + t) - environment M ε 0 x)| ≤ _
    dsimp only [D]
    nlinarith only [hs, h0, h1, h2, hm]
  fin_cases k
  · exact (free_energy_bound_of_hamiltonian_growth M ε x (D * envelope Mp)
      (mul_nonneg hD.le hE0) hH).trans (le_add_of_nonneg_right hg1)
  · have hf := (terminal_level_provider M ε x).2.1
    change |F M ε x 1| ≤ _
    rw [hf]
    exact (hb Mp hz ε 1 x hε).trans (le_add_of_nonneg_left hg0)

/-- The literal four-point and terminal pairing is bounded by three;
Z, `eq:covariance-kernel`, pinned ZH-E6 (20). -/
theorem pairingIntegrand_abs_le_three (φ : RealMollifier) (ε : PositiveReal)
    (k : Fin 2) (x y : ℝ) (p : ℝ × ℝ) :
    |pairingIntegrand (psi φ ε) k x y p| ≤ 3 := by
  have hb := (psi_properties_provider φ ε).2.2.2.2.2.1
  have hf : |fourPoint (psi φ ε) x y p.1 p.2| ≤ 2 := by
    have h₁ := abs_sub (psi φ ε (y + p.1 - x - p.2)) (psi φ ε (y - x - p.2))
    have h₂ := abs_sub (psi φ ε (y + p.1 - x - p.2) - psi φ ε (y - x - p.2))
      (psi φ ε (y + p.1 - x))
    have h₃ := abs_add_le
      (psi φ ε (y + p.1 - x - p.2) - psi φ ε (y - x - p.2) - psi φ ε (y + p.1 - x))
      (psi φ ε (y - x))
    change |(_ - _ - _) + _| ≤ _
    linarith only [h₁, h₂, h₃, hb (y + p.1 - x - p.2), hb (y - x - p.2),
      hb (y + p.1 - x), hb (y - x)]
  have hif : |if k = 0 then fourPoint (psi φ ε) x y p.1 p.2 else 0| ≤ 2 := by
    split_ifs
    · exact hf
    · norm_num
  have h₁ := abs_add_le
    (if k = 0 then fourPoint (psi φ ε) x y p.1 p.2 else 0) (psi φ ε (y + p.1 - x - p.2))
  have h₂ := abs_add_le
    ((if k = 0 then fourPoint (psi φ ε) x y p.1 p.2 else 0) + psi φ ε (y + p.1 - x - p.2))
    (psi φ ε (x + p.2))
  exact le_trans h₂ (by linarith only [h₁, hif, hb (y + p.1 - x - p.2), hb (x + p.2)])

/-- The smoothed replica pairing is continuous in both endpoints;
Z, `eq:covariance-kernel`, pinned ZH-E6 (24). -/
theorem continuous_pairingIntegrand (φ : RealMollifier) (ε : PositiveReal)
    (k : Fin 2) (x y : ℝ) : Continuous (pairingIntegrand (psi φ ε) k x y) := by
  have hc : Continuous (psi φ ε) := by
    rw [psi_eq_covariancePrimitive_provider]
    exact (φ.covariancePrimitive_properties_provider ε).2.1.continuous
  have h₁ : Continuous (fun p : ℝ × ℝ => psi φ ε (y + p.1 - x - p.2)) :=
    hc.comp (((continuous_const.add continuous_fst).sub continuous_const).sub continuous_snd)
  have h₂ : Continuous (fun p : ℝ × ℝ => psi φ ε (y - x - p.2)) := hc.comp (continuous_const.sub continuous_snd)
  have h₃ : Continuous (fun p : ℝ × ℝ => psi φ ε (y + p.1 - x)) :=
    hc.comp ((continuous_const.add continuous_fst).sub continuous_const)
  have h₄ : Continuous (fun p : ℝ × ℝ => psi φ ε (x + p.2)) := hc.comp (continuous_const.add continuous_snd)
  change Continuous (fun p : ℝ × ℝ => (if k = 0 then
    psi φ ε (y + p.1 - x - p.2) - psi φ ε (y - x - p.2) - psi φ ε (y + p.1 - x) +
      psi φ ε (y - x) else 0) + psi φ ε (y + p.1 - x - p.2) + psi φ ε (x + p.2))
  by_cases hk : k = 0
  · simpa only [ite_eq_left hk, Pi.sub_apply, Pi.add_apply] using!
      (((h₁.sub h₂).sub h₃).add (continuous_const (y := psi φ ε (y - x))) |>.add h₁).add h₄
  · simpa only [ite_eq_right hk, zero_add, Pi.add_apply] using! h₁.add h₄

/-- The bounded pairing is absolutely integrable for every actual model,
including terminal replicas; Z, `eq:covariance-kernel`, pinned ZH-E6 (1). -/
theorem replica_pairing_integrable {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : PositiveReal) (k : Fin 2) (x y : ℝ) :
    Integrable (pairingIntegrand (psi φ ε) k x y)
      (replicaMeasure M ⟨ε.val, ε.property.le⟩ k x y) := by
  have : IsProbabilityMeasure (Q M ⟨ε.val, ε.property.le⟩ y k) :=
    (truncatedQ_probability_provider M _ y k fullCutoff (zeroTilt β)).2
  have : IsProbabilityMeasure (Q M ⟨ε.val, ε.property.le⟩ x 0) :=
    (truncatedQ_probability_provider M _ x 0 fullCutoff (zeroTilt β)).2
  have : IsProbabilityMeasure (replicaMeasure M ⟨ε.val, ε.property.le⟩ k x y) := by
    unfold replicaMeasure
    infer_instance
  apply Integrable.mono' (integrable_const (3 : ℝ))
    (continuous_pairingIntegrand φ ε k x y).aestronglyMeasurable
  exact Eventually.of_forall fun p => by
    simpa only [Real.norm_eq_abs] using pairingIntegrand_abs_le_three φ ε k x y p

/-- The normalized quenched kernel retains the deterministic bound three;
Z, `eq:covariance-kernel`, pinned ZH-E6 (20), (38). -/
theorem pairingKernel_abs_le_three {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : PositiveReal) (k : Fin 2) (x y : ℝ)
    (hi : Integrable (pairingIntegrand (psi φ ε) k x y)
      (replicaMeasure M ⟨ε.val, ε.property.le⟩ k x y)) :
    |pairingKernel M ⟨ε.val, ε.property.le⟩ k x y ⟨psi φ ε, hi⟩| ≤ 3 := by
  have : IsProbabilityMeasure (Q M ⟨ε.val, ε.property.le⟩ y k) :=
    (truncatedQ_probability_provider M _ y k fullCutoff (zeroTilt β)).2
  have : IsProbabilityMeasure (Q M ⟨ε.val, ε.property.le⟩ x 0) :=
    (truncatedQ_probability_provider M _ x 0 fullCutoff (zeroTilt β)).2
  have : IsProbabilityMeasure (replicaMeasure M ⟨ε.val, ε.property.le⟩ k x y) := by
    unfold replicaMeasure
    infer_instance
  simpa only [pairingKernel, Real.norm_eq_abs, probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := replicaMeasure M ⟨ε.val, ε.property.le⟩ k x y)
      (f := pairingIntegrand (psi φ ε) k x y) (C := (3 : ℝ))
      (Eventually.of_forall fun p => by
        simpa only [Real.norm_eq_abs] using pairingIntegrand_abs_le_three φ ε k x y p)

/-- The normalized density is the exponential of the energy minus the
physical free energy, retaining the reference factor `β`; pinned ZH-E6 (14), (16). -/
theorem smoothDensity_eq_exponential {β : PositiveReal} {φ : ℝ → ℝ}
    {M : Model β φ} {ε : PositiveReal} {A : ℝ≥0}
    (cut : SmoothCutoff M ε A) (a : Icc (-(A : ℝ)) A) (t : ℝ) :
    smoothDensity cut a t = cut.val (a + t) / β.val *
      Real.exp (β.val * (hamiltonian (environment M ⟨ε.val, ε.property.le⟩) a 0 t - smoothF cut a)) := by
  have hzpos : 0 < smoothZ cut a (zeroTilt β) := (cut.property.2 a (zeroTilt β)).2.2.2.2
  have hβF : β.val * smoothF cut a = Real.log (smoothZ cut a (zeroTilt β)) := by
    change β.val * (β.val⁻¹ * _) = _
    rw [← mul_assoc, mul_inv_cancel₀ β.property.ne', one_mul]
  rw [mul_sub, hβF, Real.exp_sub, Real.exp_log hzpos]
  change cut.val (a + t) * Real.exp _ / (β.val * _) = _
  ring

end KPZHorizon.Zhang
