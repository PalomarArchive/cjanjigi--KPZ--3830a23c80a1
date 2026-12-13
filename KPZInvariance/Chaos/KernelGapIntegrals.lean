module
public import KPZInvariance.Frozen.BI.K14bKernelBounds.ChronologicalTimeRegion
public import KPZInvariance.Frozen.BI.K14bKernelBounds.InitialHeatAverage
public import KPZInvariance.Frozen.BI.K14bKernelBounds.MollifiedInitialProfile
public import KPZInvariance.Frozen.BI.K14bKernelBounds.RandomInitialKernelL2
public import KPZInvariance.Frozen.BI.K14bKernelBounds.InitialChaosKernel
public import KPZInvariance.Frozen.BI.K14bKernelBounds.InitialChaosMajorant
public import KPZInvariance.Mollified.PathKernels
public import GreensCDRP.Analysis.BetaIntegral
public import GreensCDRP.Analysis.HeatMeasurable
public import GreensCDRP.WalshChaos.RhoKMeasurable
public import GreensCDRP.WalshChaos.RhoKSnoc
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Function.L2Space
/-! # Squared heat transitions and chronological gap integrals; [BI-6.1]. -/
@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology Convolution
namespace KPZInvariance
/-- Positivity of the integrated initial-data Gamma factor; [BI-6.1]. -/
theorem initialChaosMajorant_pos (T : {a : ℝ // 0 < a}) (n : ℕ) : 0 < initialChaosMajorant T n := by
  unfold initialChaosMajorant
  exact div_pos (pow_pos (div_pos (Real.sqrt_pos.mpr T.2) (by norm_num)) _)
    (Real.Gamma_pos_of_pos (by positivity))
/-- Advancing two orders uses one Gamma recurrence; [BI-6.1]. -/
theorem initialChaosMajorant_add_two (T : {a : ℝ // 0 < a}) (n : ℕ) : initialChaosMajorant T (n + 2) =
    initialChaosMajorant T n * (T / 4 / (1 + (n : ℝ) / 2)) := by
  have hg : Real.Gamma (1 + ((n + 2 : ℕ) : ℝ) / 2) =
      (1 + (n : ℝ) / 2) * Real.Gamma (1 + (n : ℝ) / 2) := by
    have heq : 1 + ((n + 2 : ℕ) : ℝ) / 2 = (1 + (n : ℝ) / 2) + 1 := by
      push_cast
      ring
    rw [heq, Real.Gamma_add_one (by positivity : (1 + (n : ℝ) / 2) ≠ 0)]
  unfold initialChaosMajorant
  rw [hg, pow_add]
  simp only [div_pow, Real.sq_sqrt T.2.le]
  field_simp
  ring
/-- Splitting the first transition of a chronological kernel; [BI-6.1]. -/
theorem rhoK_cons (n : ℕ) (s y t x r z : ℝ) (p : Fin n → ℝ × ℝ) : GreensCDRP.rhoK (n + 1) s y t x (Fin.cons (r, z) p) = GreensCDRP.heat (r -
    s) (z - y) * GreensCDRP.rhoK n r z t x p := by
  unfold GreensCDRP.rhoK
  rw [← Fin.cons_snoc_eq_snoc_cons, Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero, ← Fin.succ_castSucc]
/-- The heat semigroup on an exponential, with its integrability; [BI-6.1]. -/
theorem heat_integral_exp (q x c : ℝ) (hq : 0 < q) : Integrable (fun y => GreensCDRP.heat q (x - y) * Real.exp (c * y)) ∧ (∫ y,
    GreensCDRP.heat q (x - y) * Real.exp (c * y)) = Real.exp (c * x + c ^ 2 * q / 2) := by
  let v : ℝ≥0 := ⟨q, hq.le⟩
  have hv : v ≠ 0 := ne_of_gt (show 0 < v from hq)
  have hd (y : ℝ) : GreensCDRP.heat q (x - y) = gaussianPDFReal x v y := by
    rw [← GreensCDRP.heat_sub_comm q x y, GreensCDRP.heat_eq_centered_gaussianPDFReal hq,
      gaussianPDFReal_sub, zero_add]
    rfl
  have hm := congrFun (mgf_fun_id_gaussianReal (μ := x) (v := v)) c
  change (∫ y, Real.exp (c * y) ∂gaussianReal x v) = _ at hm
  rw [integral_gaussianReal_eq_integral_smul hv] at hm
  have he : (∫ y, GreensCDRP.heat q (x - y) * Real.exp (c * y)) =
      Real.exp (c * x + c ^ 2 * q / 2) := by
    change (∫ y, gaussianPDFReal x v y * Real.exp (c * y)) =
      Real.exp (x * c + q * c ^ 2 / 2) at hm
    simp_rw [hd]
    exact hm.trans (congrArg Real.exp (by ring))
  refine ⟨?_, he⟩
  by_contra hni
  have hz := integral_undef hni
  rw [he] at hz
  exact (Real.exp_ne_zero _) hz
/-- Chronological kernels are jointly measurable in endpoints and noise coordinates; [BI-6.1]. -/
theorem measurable_rhoK_comp {A : Type*} [MeasurableSpace A] (n : ℕ) {s y t x : A → ℝ} {p : A → Fin n → ℝ × ℝ} (hs : Measurable s) (hy :
    Measurable y) (ht : Measurable t) (hx : Measurable x) (hp : Measurable p) : Measurable (fun a => GreensCDRP.rhoK n (s a) (y a) (t a) (x
    a) (p a)) := by
  let q := fun a => Fin.cons (α := fun _ => ℝ × ℝ) (s a, y a)
    (Fin.snoc (α := fun _ => ℝ × ℝ) (p a) (t a, x a))
  have hq (i : Fin (n + 2)) : Measurable (fun a => q a i) := by
    induction i using Fin.cases with
    | zero => exact hs.prodMk hy
    | succ i =>
      induction i using Fin.lastCases with
      | last => simpa only [q, Fin.cons_succ, Fin.snoc_last] using ht.prodMk hx
      | cast i =>
        simp only [q, Fin.cons_succ, Fin.snoc_castSucc]
        exact (measurable_pi_iff.mp hp) i
  unfold GreensCDRP.rhoK
  apply Finset.measurable_prod
  intro i _
  exact GreensCDRP.measurable_heat.comp
    (((hq i.succ).fst.sub (hq i.castSucc).fst).prodMk
      ((hq i.succ).snd.sub (hq i.castSucc).snd))
/-- Exponential initial data are integrable against every chronological kernel; [BI-6.1]. -/
theorem rhoK_exp_integrable (n : ℕ) (s t x c : ℝ) (p : Fin n → ℝ × ℝ) : Integrable (fun y => GreensCDRP.rhoK n s y t x p * Real.exp (c * y))
    := by
  cases n with
  | zero =>
    have hzero (y : ℝ) : GreensCDRP.rhoK 0 s y t x p = GreensCDRP.heat (t - s) (x - y) := by
      simp [GreensCDRP.rhoK, Fin.snoc]
    simp_rw [hzero]
    by_cases hq : 0 < t - s
    · exact (heat_integral_exp (t - s) x c hq).1
    · simp only [GreensCDRP.HeatKernel.heat_eq_zero_of_nonpos (le_of_not_gt hq), zero_mul]
      exact integrable_zero _ _ _
  | succ n =>
    have heq (y : ℝ) : GreensCDRP.rhoK (n + 1) s y t x p =
        GreensCDRP.heat ((p 0).1 - s) ((p 0).2 - y) *
          GreensCDRP.rhoK n (p 0).1 (p 0).2 t x (Fin.tail p) := by
      simpa only [Prod.mk.eta, Fin.cons_self_tail] using
        rhoK_cons n s y t x (p 0).1 (p 0).2 (Fin.tail p)
    simp_rw [heq, mul_right_comm _ _ (Real.exp _)]
    by_cases hq : 0 < (p 0).1 - s
    · exact (heat_integral_exp ((p 0).1 - s) (p 0).2 c hq).1.mul_const _
    · simp only [GreensCDRP.HeatKernel.heat_eq_zero_of_nonpos (le_of_not_gt hq), zero_mul]
      exact integrable_zero _ _ _
/-- A squared heat kernel is a half-time heat density with its mass factor; [BI-6.1]. -/
theorem heat_sq_half (q d : ℝ) (hq : 0 < q) : GreensCDRP.heat q d ^ 2 = (2 * Real.sqrt (Real.pi * q))⁻¹ * GreensCDRP.heat (q / 2) d := by
  rw [GreensCDRP.HeatKernel.heat_eq_of_pos hq,
    GreensCDRP.HeatKernel.heat_eq_of_pos (half_pos hq), mul_pow,
    ← Real.exp_nat_mul, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * Real.pi * q)]
  rw [show 2 * Real.pi * (q / 2) = Real.pi * q by ring]
  have hex : (2 : ℝ) * (-(d ^ 2) / (2 * q)) = -(d ^ 2) / (2 * (q / 2)) := by
    field_simp
  norm_num only [Nat.cast_ofNat]
  rw [hex]
  have hs : Real.sqrt (Real.pi * q) ^ 2 = Real.pi * q := Real.sq_sqrt (by positivity)
  have hne : Real.sqrt (Real.pi * q) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hc : (2 * Real.pi * q)⁻¹ = (2 * Real.sqrt (Real.pi * q))⁻¹ *
      (Real.sqrt (Real.pi * q))⁻¹ := by
    field_simp
    nlinarith only [hs]
  rw [hc]
  ring
/-- Exponential moments of the squared heat kernel, with integrability; [BI-6.1]. -/
theorem heat_sq_integral_exp (q x c : ℝ) (hq : 0 < q) : Integrable (fun y => GreensCDRP.heat q (x - y) ^ 2 * Real.exp (c * y)) ∧ (∫ y,
    GreensCDRP.heat q (x - y) ^ 2 * Real.exp (c * y)) = (2 * Real.sqrt (Real.pi * q))⁻¹ * Real.exp (c * x + c ^ 2 * q / 4) := by
  have hm := heat_integral_exp (q / 2) x c (half_pos hq)
  have heq : (fun y => GreensCDRP.heat q (x - y) ^ 2 * Real.exp (c * y)) =
      fun y => (2 * Real.sqrt (Real.pi * q))⁻¹ *
        (GreensCDRP.heat (q / 2) (x - y) * Real.exp (c * y)) := by
    funext y
    rw [heat_sq_half q _ hq, mul_assoc]
  rw [heq]
  refine ⟨hm.1.const_mul _, ?_⟩
  rw [integral_const_mul, hm.2]
  congr 2
  ring
/-- The first heat transition integrates exponential initial data explicitly; its endpoint integral is guarded, [BI-6.1]. -/
theorem rhoK_cons_integral_exp (n : ℕ) (s t x r z c : ℝ) (p : Fin n → ℝ × ℝ) : Integrable (fun y => GreensCDRP.rhoK (n + 1) s y t x
    (Fin.cons (r, z) p) * Real.exp (c * y)) ∧ (∫ y, GreensCDRP.rhoK (n + 1) s y t x (Fin.cons (r, z) p) * Real.exp (c * y)) = if s < r then
    Real.exp (c * z + c ^ 2 * (r - s) / 2) * GreensCDRP.rhoK n r z t x p else 0 := by
  refine ⟨rhoK_exp_integrable _ _ _ _ _ _, ?_⟩
  simp_rw [rhoK_cons, mul_right_comm _ _ (Real.exp _)]
  rw [integral_mul_const]
  by_cases hsr : s < r
  · rw [ite_eq_left hsr, (heat_integral_exp (r - s) z c (sub_pos.mpr hsr)).2]
  · rw [ite_eq_right hsr]
    simp only [GreensCDRP.HeatKernel.heat_eq_zero_of_nonpos
      (sub_nonpos.mpr (le_of_not_gt hsr)), zero_mul, integral_zero]
/-- The remaining-time power is integrable with its explicit mass; [BI-6.1]. -/
theorem integral_remaining_time_rpow (s t a : ℝ) (hst : s < t) (ha : -1 < a) : IntegrableOn (fun r => (t - r) ^ a) (Ioo s t) ∧ (∫ r in Ioo s
    t, (t - r) ^ a) = (t - s) ^ (a + 1) / (a + 1) := by
  have hi : IntervalIntegrable (fun r : ℝ => r ^ a) volume (t - t) (t - s) :=
    intervalIntegral.intervalIntegrable_rpow' ha
  have hic := hi.comp_sub_left t
  have hic' : IntervalIntegrable (fun r : ℝ => (t - r) ^ a) volume s t := by
    simpa only [sub_sub_cancel, sub_self, sub_zero] using hic.symm
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mp hic', ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst.le, intervalIntegral.integral_comp_sub_left (fun r : ℝ => r ^ a) t,
    integral_rpow (Or.inl ha)]
  rw [sub_self, Real.zero_rpow (by linarith : a + 1 ≠ 0), sub_zero]
/-- Integrating the remaining-time power gives the integrated-initial Gamma factor, rather than the point-to-point Gamma factor; [BI-6.1]. -/
theorem integrated_initial_gamma_factor (n : ℕ) (s : ℝ) (T : {a : ℝ // 0 < a}) : IntegrableOn (fun r : ℝ => (s + T - r) ^ ((n : ℝ) / 2 - 1 /
    2)) (Ioo s (s + T)) ∧ (1 / ((2 : ℝ) ^ (n + 1) * Real.Gamma (((n : ℝ) + 1) / 2))) * (∫ r in Ioo s (s + T), (s + T - r) ^ ((n : ℝ) / 2 - 1
    / 2)) = (Real.sqrt T / 2) ^ (n + 1) / Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) / 2) := by
  have ha : -1 < (n : ℝ) / 2 - 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm := integral_remaining_time_rpow s (s + T) ((n : ℝ) / 2 - 1 / 2)
    (lt_add_of_pos_right s T.2) ha
  refine ⟨hm.1, ?_⟩
  rw [hm.2, add_sub_cancel_left]
  have hpow : (T : ℝ) ^ ((n : ℝ) / 2 - 1 / 2 + 1) = Real.sqrt T ^ (n + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul T.2.le]
    congr 1
    push_cast
    ring
  have hg : Real.Gamma (1 + ((n + 1 : ℕ) : ℝ) / 2) =
      (((n : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) + 1) / 2) := by
    rw [Nat.cast_add, Nat.cast_one, add_comm 1,
      Real.Gamma_add_one (by positivity : (((n : ℝ) + 1) / 2) ≠ 0)]
  rw [hpow, hg, div_pow, show (n : ℝ) / 2 - 1 / 2 + 1 = ((n : ℝ) + 1) / 2 by ring]
  field_simp
/-- Splitting off the first time-space pair preserves chronological volume; [BI-6.1]. -/
theorem measurePreserving_cons (n : ℕ) : MeasurePreserving (fun q : (ℝ × ℝ) × (Fin n → ℝ × ℝ) => Fin.cons (α := fun _ => ℝ × ℝ) q.1 q.2)
      (volume.prod volume) volume := by
  have h := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n + 1) => (volume : Measure (ℝ × ℝ))) 0).symm
  convert h using 1
  funext q
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
  rfl
/-- A chronological tail vanishes when its terminal time precedes its initial time; [BI-6.1]. -/
theorem rhoK_zero_of_end_le_start (n : ℕ) (s y t x : ℝ) (p : Fin n → ℝ × ℝ) (hts : t ≤ s) : GreensCDRP.rhoK n s y t x p = 0 := by
  apply le_antisymm _ (GreensCDRP.rhoK_nonneg _ _ _ _ _ _)
  apply le_of_not_gt
  intro hpos
  exact (not_lt_of_ge hts) ((GreensCDRP.rhoK_pos_iff _ _ _ _ _ _).mp hpos).1
/-- The squared-heat spatial factor reduces to the remaining-time power; the two exponential time factors combine to the full duration, [BI-6.1]. -/
theorem rhoK_tail_prefactor (n : ℕ) (s t x c r : ℝ) (hr : r ∈ Ioo s t) : Real.exp (c ^ 2 * (r - s)) * ((Real.sqrt Real.pi / ((2 : ℝ) ^ n *
    Real.Gamma (((n : ℝ) + 1) / 2))) * (t - r) ^ ((n : ℝ) / 2) * ((2 * Real.sqrt (Real.pi * (t - r)))⁻¹ * Real.exp (2 * c * x + c ^ 2 * (t -
    r)))) = (Real.exp (2 * c * x + c ^ 2 * (t - s)) / ((2 : ℝ) ^ (n + 1) * Real.Gamma (((n : ℝ) + 1) / 2))) * (t - r) ^ ((n : ℝ) / 2 - 1 /
    2) := by
  have ha : 0 < t - r := sub_pos.mpr hr.2
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [Real.rpow_sub ha, ← Real.sqrt_eq_rpow, Real.sqrt_mul Real.pi_pos.le, pow_succ]
  have he : Real.exp (c ^ 2 * (r - s)) * Real.exp (2 * c * x + c ^ 2 * (t - r)) =
      Real.exp (2 * c * x + c ^ 2 * (t - s)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    _ = (Real.exp (c ^ 2 * (r - s)) * Real.exp (2 * c * x + c ^ 2 * (t - r))) *
        ((t - r) ^ ((n : ℝ) / 2) /
          ((2 : ℝ) ^ n * 2 * Real.Gamma (((n : ℝ) + 1) / 2) * Real.sqrt (t - r))) := by
      field_simp
    _ = _ := by rw [he]; ring_nf

private theorem integral_gap_beta (n : ℕ) (s t : ℝ) (hst : s < t) :
    IntegrableOn (fun r : ℝ => (r - s) ^ (-(1 / 2 : ℝ)) *
      (t - r) ^ ((n : ℝ) / 2 - 1 / 2)) (Ioo s t) ∧
    (∫ r in Ioo s t, (r - s) ^ (-(1 / 2 : ℝ)) *
      (t - r) ^ ((n : ℝ) / 2 - 1 / 2)) =
      (Real.Gamma (((n : ℝ) + 1) / 2) * Real.sqrt Real.pi /
        Real.Gamma (((n : ℝ) + 2) / 2)) * (t - s) ^ ((n : ℝ) / 2) := by
  have hγ : -(1 / 2 : ℝ) < (n : ℝ) / 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb := GreensCDRP.integrableOn_and_integral_sub_rpow_mul_rpow
    (t - s) ((n : ℝ) / 2) (sub_pos.mpr hst) hγ
  let f := fun u : ℝ => (t - s - u) ^ (-(1 / 2 : ℝ)) *
    u ^ ((n : ℝ) / 2 - 1 / 2)
  have hi : IntervalIntegrable f volume 0 (t - s) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr hst).le).mpr hb.2.1
  have hshift : IntegrableOn (fun r => f (t - r)) (Ioo s t) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hst.le).mp
    simpa only [sub_sub_cancel, sub_zero] using hi.comp_sub_left t |>.symm
  have heq (r : ℝ) : f (t - r) = (r - s) ^ (-(1 / 2 : ℝ)) *
      (t - r) ^ ((n : ℝ) / 2 - 1 / 2) := by dsimp [f]; congr 2; ring
  simp_rw [heq] at hshift
  refine ⟨hshift, ?_⟩
  simp_rw [← heq]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst.le,
    intervalIntegral.integral_comp_sub_left, sub_self,
    intervalIntegral.integral_of_le (sub_pos.mpr hst).le, integral_Ioc_eq_integral_Ioo]
  rw [hb.2.2, (GreensCDRP.integrableOn_and_integral_one_sub_rpow_mul_rpow
    ((n : ℝ) / 2) hγ).2, Real.Gamma_one_half_eq]
  rw [show (n : ℝ) / 2 + 1 / 2 = ((n : ℝ) + 1) / 2 by ring,
    show (n : ℝ) / 2 + 1 = ((n : ℝ) + 2) / 2 by ring]

private theorem lintegral_rhoK_tail_gap (n : ℕ) (s t x c : ℝ) (hst : s < t) :
    (∫⁻ z : ℝ, ∫⁻ p : Fin n → ℝ × ℝ,
      ENNReal.ofReal (GreensCDRP.rhoK n s z t x p ^ 2 * Real.exp (2 * c * z))) =
    ENNReal.ofReal (Real.exp (2 * c * x + c ^ 2 * (t - s)) /
      ((2 : ℝ) ^ (n + 1) * Real.Gamma (((n : ℝ) + 1) / 2)) *
        (t - s) ^ ((n : ℝ) / 2 - 1 / 2)) := by
  induction n generalizing s with
  | zero =>
    -- A squared heat transition is its half-time Gaussian density.
    have hk (z : ℝ) (p : Fin 0 → ℝ × ℝ) :
        GreensCDRP.rhoK 0 s z t x p = GreensCDRP.heat (t - s) (x - z) := by
      simp [GreensCDRP.rhoK, Fin.snoc]
    simp_rw [hk]
    rw [Measure.volume_pi_eq_dirac]
    simp only [lintegral_dirac]
    have hm := heat_sq_integral_exp (t - s) x (2 * c) (sub_pos.mpr hst)
    rw [← ofReal_integral_eq_lintegral_ofReal hm.1
      (ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)), hm.2]
    congr 1
    norm_num only [Nat.cast_zero, zero_div, zero_add, pow_one, zero_sub,
      Real.Gamma_one_half_eq]
    rw [Real.rpow_neg (sub_pos.mpr hst).le, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul Real.pi_pos.le]
    rw [show 2 * c * x + (2 * c) ^ 2 * (t - s) / 4 =
      2 * c * x + c ^ 2 * (t - s) by ring]
    ring
  | succ n ih =>
    let F := fun q : ℝ × ((ℝ × ℝ) × (Fin n → ℝ × ℝ)) =>
      ENNReal.ofReal (GreensCDRP.rhoK (n + 1) s q.1 t x
        (Fin.cons q.2.1 q.2.2) ^ 2 * Real.exp (2 * c * q.1))
    have hF : Measurable F :=
      (((measurable_rhoK_comp (n + 1) measurable_const measurable_fst measurable_const
        measurable_const ((measurePreserving_cons n).measurable.comp measurable_snd)).pow_const 2).mul
        ((measurable_const.mul measurable_fst).exp)).ennreal_ofReal
    have hsplit (z : ℝ) := (measurePreserving_cons n).lintegral_comp
      (((GreensCDRP.measurable_rhoK (n + 1) s z t x).pow_const 2).mul_const
        (Real.exp (2 * c * z))).ennreal_ofReal
    rw [show (∫⁻ z : ℝ, ∫⁻ p : Fin (n + 1) → ℝ × ℝ,
        ENNReal.ofReal (GreensCDRP.rhoK (n + 1) s z t x p ^ 2 * Real.exp (2 * c * z))) =
        ∫⁻ z, ∫⁻ q : (ℝ × ℝ) × (Fin n → ℝ × ℝ), F (z, q) from
      lintegral_congr fun z => (hsplit z).symm]
    -- Tonelli places the spatial heat average before the remaining gap integral.
    have hFs : Measurable (fun q : (((ℝ × ℝ) × (Fin n → ℝ × ℝ)) × ℝ) =>
        F (q.2, q.1)) := hF.comp measurable_swap
    have hM : Measurable (fun q : (ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
        ∫⁻ z, F (z, q)) := hFs.lintegral_prod_right
    rw [lintegral_lintegral_swap hF.aemeasurable]
    rw [show (volume : Measure ((ℝ × ℝ) × (Fin n → ℝ × ℝ))) =
      volume.prod volume from rfl, lintegral_prod _ hM.aemeasurable]
    change (∫⁻ rz : ℝ × ℝ, ∫⁻ p, ∫⁻ z, F (z, (rz, p))) = _
    have hstep (u v : ℝ) (p : Fin n → ℝ × ℝ) :
        (∫⁻ z, F (z, ((u, v), p))) =
        if s < u then ENNReal.ofReal ((2 * Real.sqrt (Real.pi * (u - s)))⁻¹ *
          Real.exp (c ^ 2 * (u - s))) *
          ENNReal.ofReal (GreensCDRP.rhoK n u v t x p ^ 2 * Real.exp (2 * c * v)) else 0 := by
      dsimp only [F]
      simp_rw [rhoK_cons, mul_pow, mul_right_comm _ _ (Real.exp _),
        ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))]
      rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      by_cases hu : s < u
      · rw [ite_eq_left hu]
        have hm := heat_sq_integral_exp (u - s) v (2 * c) (sub_pos.mpr hu)
        rw [← ofReal_integral_eq_lintegral_ofReal hm.1
          (ae_of_all _ fun z => mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)), hm.2,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [show 2 * c * v + (2 * c) ^ 2 * (u - s) / 4 =
          c ^ 2 * (u - s) + 2 * c * v by ring, Real.exp_add]
        ring
      · simp only [ite_eq_right hu, GreensCDRP.HeatKernel.heat_eq_zero_of_nonpos
          (sub_nonpos.mpr (le_of_not_gt hu)), zero_pow (by decide : 2 ≠ 0),
          zero_mul, ENNReal.ofReal_zero, lintegral_zero]
    have houter : Measurable (fun rz : ℝ × ℝ => ∫⁻ p, ∫⁻ z, F (z, (rz, p))) :=
      hM.lintegral_prod_right
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      lintegral_prod _ houter.aemeasurable]
    have hsupp : Function.support (fun u : ℝ => ∫⁻ v, ∫⁻ p, ∫⁻ z, F (z, ((u, v), p))) ⊆ Ioo s t := by
      intro u hu
      by_contra hnot
      apply hu
      have hz (v : ℝ) (p : Fin n → ℝ × ℝ) : (∫⁻ z, F (z, ((u, v), p))) = 0 := by
        rw [hstep]
        by_cases hsu : s < u
        · rw [ite_eq_left hsu, rhoK_zero_of_end_le_start n u v t x p
            (le_of_not_gt fun hut => hnot ⟨hsu, hut⟩)]
          simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, ENNReal.ofReal_zero, mul_zero]
        · exact ite_eq_right hsu
      simp_rw [hz, lintegral_zero]
    rw [← setLIntegral_eq_of_support_subset hsupp]
    let C := Real.exp (2 * c * x + c ^ 2 * (t - s)) /
      ((2 : ℝ) ^ (n + 2) * Real.sqrt Real.pi * Real.Gamma (((n : ℝ) + 1) / 2))
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hinner (u : ℝ) (hu : u ∈ Ioo s t) :
        (∫⁻ v, ∫⁻ p, ∫⁻ z, F (z, ((u, v), p))) =
        ENNReal.ofReal C * ENNReal.ofReal ((u - s) ^ (-(1 / 2 : ℝ)) *
          (t - u) ^ ((n : ℝ) / 2 - 1 / 2)) := by
      simp_rw [hstep, ite_eq_left hu.1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [ih u hu.2, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hC]
      congr 1
      rw [Real.sqrt_mul Real.pi_pos.le, Real.rpow_neg (sub_pos.mpr hu.1).le,
        ← Real.sqrt_eq_rpow]
      have he : Real.exp (c ^ 2 * (u - s)) * Real.exp (2 * c * x + c ^ 2 * (t - u)) =
          Real.exp (2 * c * x + c ^ 2 * (t - s)) := by rw [← Real.exp_add]; congr 1; ring
      dsimp [C]
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
      calc
        _ = (Real.exp (c ^ 2 * (u - s)) * Real.exp (2 * c * x + c ^ 2 * (t - u))) *
          ((t - u) ^ ((n : ℝ) / 2 - 1 / 2) /
            (2 * Real.sqrt Real.pi * Real.sqrt (u - s) *
              (2 ^ (n + 1) * Real.Gamma (((n : ℝ) + 1) / 2)))) := by ring_nf
        _ = _ := by rw [he]; ring_nf
    rw [setLIntegral_congr_fun measurableSet_Ioo hinner,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hb := integral_gap_beta n s t hst
    rw [← ofReal_integral_eq_lintegral_ofReal hb.1
      ((ae_restrict_mem measurableSet_Ioo).mono fun u hu =>
        mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hu.1).le _)
          (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)), hb.2,
      ← ENNReal.ofReal_mul hC]
    congr 1
    dsimp [C]
    have hg : Real.Gamma (((n : ℝ) + 1) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [show ((n + 1 : ℕ) : ℝ) / 2 - 1 / 2 = (n : ℝ) / 2 by push_cast; ring,
      show (((n + 1 : ℕ) : ℝ) + 1) / 2 = ((n : ℝ) + 2) / 2 by push_cast; ring]
    field_simp

/-- Integrating the initial spatial point of a squared tail kernel against an exponential leaves a one-dimensional remaining-time power; [BI-6.1]. -/
theorem lintegral_rhoK_tail_exp (n : ℕ) (r t x c : ℝ) (hrt : r < t) : (∫⁻ z : ℝ, ∫⁻ p : Fin n → ℝ × ℝ, ENNReal.ofReal (GreensCDRP.rhoK n r z
    t x p ^ 2 * Real.exp (2 * c * z))) = ENNReal.ofReal ((Real.sqrt Real.pi / ((2 : ℝ) ^ n * Real.Gamma (((n : ℝ) + 1) / 2)) * (t - r) ^ ((n
    : ℝ) / 2)) * ((2 * Real.sqrt (Real.pi * (t - r)))⁻¹ * Real.exp (2 * c * x + c ^ 2 * (t - r)))) := by
  rw [lintegral_rhoK_tail_gap n r t x c hrt]
  congr 1
  rw [Real.rpow_sub (sub_pos.mpr hrt), ← Real.sqrt_eq_rpow,
    Real.sqrt_mul Real.pi_pos.le, pow_succ]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
  ring

end KPZInvariance
