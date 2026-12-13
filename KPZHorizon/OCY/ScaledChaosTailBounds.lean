module

public import KPZHorizon.OCY.ScaledChaosTransport
public import KPZHorizon.OCY.PoissonHeat
public import KPZHorizon.Frozen.OCY.ScalingLimit.GreenChaosTerm
public import GreensCDRP.Analysis.MomentKernelNorm
public import GreensCDRP.Analysis.RhoKCoefficientSeries
public import GreensCDRP.WalshChaos.ChaosIsometry
public import GreensCDRP.WalshChaos.RhoKSnoc

/-! Sharp bounds for the two individual chaos terms in H, pN2_integral and
Zbsumsmall, with KH-E28 and KH-E48. -/

@[expose] public section

open MeasureTheory Filter
open PathLaws.Polymer.SemiDiscrete
open scoped Topology ENNReal

namespace KPZHorizon.ScaledChaos

/-- H, pN2_integral: both endpoint floors contribute only bounded errors. -/
theorem level_gap_div_tendsto (s t : ℝ) :
    Tendsto (fun N : ℕ+ =>
      ((⌊t * (N : ℝ)⌋ - ⌊s * (N : ℝ)⌋ : ℤ) : ℝ) / (N : ℝ))
      atTop (𝓝 (t - s)) := by
  have hN : Tendsto (fun N : ℕ+ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have herr (N : ℕ+) :
      |((⌊t * (N : ℝ)⌋ - ⌊s * (N : ℝ)⌋ : ℤ) : ℝ) - (t - s) * (N : ℝ)| ≤ 2 := by
    rw [Int.cast_sub]
    have ht := Int.floor_le (t * (N : ℝ))
    have ht' := Int.lt_floor_add_one (t * (N : ℝ))
    have hs := Int.floor_le (s * (N : ℝ))
    have hs' := Int.lt_floor_add_one (s * (N : ℝ))
    exact abs_le.mpr ⟨by linarith only [ht', hs], by linarith only [hs', ht]⟩
  have he : Tendsto (fun N : ℕ+ =>
      (((⌊t * (N : ℝ)⌋ - ⌊s * (N : ℝ)⌋ : ℤ) : ℝ) -
        (t - s) * (N : ℝ)) / (N : ℝ)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    refine squeeze_zero (g := fun N : ℕ+ => 2 / (N : ℝ))
      (fun _ => abs_nonneg _) (fun N => ?_) ?_
    · dsimp only [Function.comp_apply]
      rw [abs_div, abs_of_pos (show (0 : ℝ) < N by positivity)]
      exact div_le_div_of_nonneg_right (herr N) (by positivity)
    · simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
        (tendsto_inv_atTop_zero.comp hN).const_mul 2
  convert he.add_const (t - s) using 1
  · ext N
    field_simp
    ring
  · simp only [zero_add]

/-- H, pN2_integral: the Brownian-coordinate gap divided by N has limit t-s. -/
theorem brownian_gap_div_tendsto (s x t y : ℝ) :
    Tendsto (fun N : ℕ+ =>
      (ocyBrownianCoordinate N t y - ocyBrownianCoordinate N s x) / (N : ℝ))
      atTop (𝓝 (t - s)) := by
  have hN : Tendsto (fun N : ℕ+ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hi := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)
  have h := (hi.const_mul (y - x)).add_const (t - s)
  simp only [mul_zero, zero_add] at h
  apply h.congr'
  exact Eventually.of_forall fun N => by
    dsimp only [Function.comp_apply]
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
    unfold ocyBrownianCoordinate
    field_simp [(Real.sqrt_pos.mpr (show (0 : ℝ) < N by positivity)).ne']
    nlinarith only [hs, congrArg (fun z : ℝ => (y - x) * z) hs]

/-- H, pN2_integral and KH-E48: one eventual cutoff bounds the gap ratio
and pN, independently of the positive chaos order. -/
theorem eventual_gap_bounds (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    ∃ R M : ℝ, 0 < R ∧ 0 < M ∧ ∀ᶠ N : ℕ+ in atTop,
      0 < ⌊p.1.2.2.1 * (N : ℝ)⌋ - ⌊p.1.1 * (N : ℝ)⌋ ∧
      ocyBrownianCoordinate N p.1.1 p.1.2.1 <
        ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2 ∧
      (ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2 -
          ocyBrownianCoordinate N p.1.1 p.1.2.1) /
        (Real.sqrt (N : ℝ) * Real.sqrt
          (((⌊p.1.2.2.1 * (N : ℝ)⌋ - ⌊p.1.1 * (N : ℝ)⌋ : ℤ) : ℝ))) ≤ R ∧
      |pN N p.1.2.2.1 p.1.2.2.2 p.1.1 p.1.2.1| ≤ M := by
  let a := p.1.2.2.1 - p.1.1
  have ha : 0 < a := sub_pos.mpr p.2
  let d (N : ℕ+) : ℤ := ⌊p.1.2.2.1 * (N : ℝ)⌋ - ⌊p.1.1 * (N : ℝ)⌋
  let L (N : ℕ+) := ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2 -
    ocyBrownianCoordinate N p.1.1 p.1.2.1
  have hd := level_gap_div_tendsto p.1.1 p.1.2.2.1
  have hL := brownian_gap_div_tendsto p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
  have hr : Tendsto (fun N => (L N / (N : ℝ)) / Real.sqrt ((d N : ℝ) / (N : ℝ)))
      atTop (𝓝 (a / Real.sqrt a)) :=
    hL.div hd.sqrt (Real.sqrt_pos.mpr ha).ne'
  let R := |a / Real.sqrt a| + 1
  let M := |GreensCDRP.heat a (p.1.2.2.2 - p.1.2.1)| + 1
  refine ⟨R, M, by dsimp [R]; positivity, by dsimp [M]; positivity, ?_⟩
  have hp := PoissonHeat.pN_tendsto_heat_impl
    p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2
  filter_upwards [hd.eventually_const_lt ha, hL.eventually_const_lt ha,
    hr.eventually_lt_const (lt_of_le_of_lt (le_abs_self _) (lt_add_one _)),
    hp.abs.eventually_lt_const (lt_add_one _)] with N hdN hLN hrN hpN
  have hNp : 0 < (N : ℝ) := by positivity
  have hdp : 0 < (d N : ℝ) := (div_pos_iff_of_pos_right hNp).mp hdN
  have hLp : 0 < L N := (div_pos_iff_of_pos_right hNp).mp hLN
  refine ⟨by exact_mod_cast hdp, sub_pos.mp hLp, ?_, hpN.le⟩
  change L N / (Real.sqrt (N : ℝ) * Real.sqrt (d N : ℝ)) ≤ R
  have he : (L N / (N : ℝ)) / Real.sqrt ((d N : ℝ) / (N : ℝ)) =
      L N / (Real.sqrt (N : ℝ) * Real.sqrt (d N : ℝ)) := by
    rw [Real.sqrt_div hdp.le]
    have hs := Real.sq_sqrt hNp.le
    field_simp
    nlinarith only [hs, congrArg (fun z : ℝ => L N * z) hs]
  exact he ▸ hrN.le

/-- The squared Jacobian prefactor in H, pN2_integral, is N / sqrt(N)^k. -/
theorem normalization_sq (N : ℕ+) (k : ℕ) :
    (Real.sqrt (N : ℝ) ^ (k + 1) / (((N : ℝ) ^ (3 / 4 : ℝ)) ^ k)) ^ 2 =
      (N : ℝ) / Real.sqrt (N : ℝ) ^ k := by
  have hN : 0 < (N : ℝ) := by positivity
  have he : ((N : ℝ) ^ (3 / 4 : ℝ)) ^ 2 = (N : ℝ) * Real.sqrt (N : ℝ) := by
    calc
      _ = (N : ℝ) ^ ((3 / 4 : ℝ) * 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
        norm_num
      _ = (N : ℝ) ^ (1 + (1 / 2 : ℝ)) := by norm_num
      _ = _ := by rw [Real.rpow_add hN, Real.rpow_one, Real.sqrt_eq_rpow]
  rw [div_pow, pow_right_comm, Real.sq_sqrt hN.le, pow_right_comm, he,
    mul_pow, pow_succ]
  field_simp

/-- H, pN2_integral: the SD estimate with the exact normalization leaves
pN squared and the kth power of the gap ratio. -/
theorem normalized_variance_bound (N : ℕ+) (k : ℕ) (C L : ℝ) (d : ℤ)
    (hd : 0 < d) :
    (Real.sqrt (N : ℝ) ^ (k + 1) / (((N : ℝ) ^ (3 / 4 : ℝ)) ^ k)) ^ 2 *
      (C ^ k * L ^ k * PathLaws.Poisson.q d L ^ 2 /
        ((d : ℝ) ^ ((k : ℝ) / 2) * Real.Gamma (((k : ℝ) + 1) / 2))) =
      (Real.sqrt (N : ℝ) * PathLaws.Poisson.q d L) ^ 2 *
        (C * (L / (Real.sqrt (N : ℝ) * Real.sqrt (d : ℝ)))) ^ k /
          Real.Gamma (((k : ℝ) + 1) / 2) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have he : (d : ℝ) ^ ((k : ℝ) / 2) = Real.sqrt (d : ℝ) ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hdR.le]
    congr 1
    ring
  rw [normalization_sq, he, mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)]
  simp only [mul_pow, div_pow]
  ring

/-- H, N_term_tail: the sharp transported variance applies to the given I,
using STRIPS on the same W, with no row-path or convergence premise. -/
theorem term_sq_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ k, GreensCDRP.IsMultipleWienerIntegral P W k (I k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ↥GreensCDRP.strictTimeOrderedQuadruples) (N : ℕ+),
      0 < ⌊p.1.2.2.1 * (N : ℝ)⌋ - ⌊p.1.1 * (N : ℝ)⌋ →
      ocyBrownianCoordinate N p.1.1 p.1.2.1 <
        ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2 →
      ∀ k : ℕ, 1 ≤ k → ∀ hK : MemLp (scaledChaosKernel k N p) 2 volume,
        ‖scaledChaosTerm P k (I k) N p hK‖ ^ 2 ≤
          pN N p.1.2.2.1 p.1.2.2.2 p.1.1 p.1.2.1 ^ 2 *
            (C * ((ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2 -
              ocyBrownianCoordinate N p.1.1 p.1.2.1) /
              (Real.sqrt (N : ℝ) * Real.sqrt
                (((⌊p.1.2.2.1 * (N : ℝ)⌋ - ⌊p.1.1 * (N : ℝ)⌋ : ℤ) : ℝ))))) ^ k /
            Real.Gamma (((k : ℝ) + 1) / 2) := by
  obtain ⟨C, hC, hbound⟩ := ChaosBound.kernel_variance_bound_impl
  refine ⟨C, hC, fun p N hd hxy k hk hK => ?_⟩
  -- The transport is chosen for N and W before the endpoints are used.
  obtain ⟨S, U, _, hU, hV, hJ⟩ := StripChaos.exists_scaled_strip_transport P W hW N
  let J : SdMultipleIntegral P (fun f => W (S f)) k :=
    ⟨(I k).comp (U k).toContinuousLinearMap, hV, hJ k (I k) (hI k)⟩
  obtain ⟨hKsd, _, _⟩ := ChaosBound.kernel_memLp k
    (levelInterval N p) (orderedEndpoints N p hxy.le)
  have ht := (term_sq_integral_eq P k N p hxy.le (U k) (hU k) J (I k)
    rfl hKsd hK).2.2
  have hsd := (hbound k hk (levelInterval N p) (by exact sub_pos.mp hd)
    (orderedEndpoints N p hxy.le) hxy).2
  have hn : (∫ ω, (scaledChaosTerm P k (I k) N p hK : Ω → ℝ) ω ^ 2 ∂P) =
      ‖scaledChaosTerm P k (I k) N p hK‖ ^ 2 := by
    simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, ← sq] using
      (real_inner_self_eq_norm_sq (scaledChaosTerm P k (I k) N p hK))
  rw [← hn, ht]
  refine (mul_le_mul_of_nonneg_left hsd (sq_nonneg _)).trans_eq ?_
  simp only [orderedEndpoints, levelInterval, ← Int.cast_sub]
  rw [normalized_variance_bound N k C _ _ hd]
  have hL : ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2 -
      ocyBrownianCoordinate N p.1.1 p.1.2.1 =
      (p.1.2.2.1 - p.1.1) * (N : ℝ) +
        Real.sqrt (N : ℝ) * (p.1.2.2.2 - p.1.2.1) := by
    unfold ocyBrownianCoordinate
    ring
  rw [hL, pN]

/-- H, N_term_tail: taking square roots converts the Gamma variance bound
to the existing summable Green coefficient majorant. -/
theorem norm_le_gamma_majorant {E : Type*} [SeminormedAddCommGroup E]
    (X : E) (k : ℕ) (M B : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hX : ‖X‖ ^ 2 ≤ M ^ 2 * B ^ k / Real.Gamma (((k : ℝ) + 1) / 2)) :
    ‖X‖ ≤ M * Real.sqrt (Real.sqrt Real.pi /
      ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) * Real.sqrt (2 * B) ^ k := by
  let G := Real.Gamma (((k : ℝ) + 1) / 2)
  have hG : 0 < G := Real.Gamma_pos_of_pos (by positivity)
  have hπ : 1 ≤ Real.sqrt Real.pi :=
    (Real.le_sqrt (by norm_num) Real.pi_pos.le).mpr (by linarith only [Real.two_le_pi])
  have he : (M * Real.sqrt (Real.sqrt Real.pi / ((2 : ℝ) ^ k * G)) *
      Real.sqrt (2 * B) ^ k) ^ 2 = M ^ 2 * B ^ k / G * Real.sqrt Real.pi := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), pow_right_comm,
      Real.sq_sqrt (by positivity), mul_pow]
    field_simp
  have hb : 0 ≤ M ^ 2 * B ^ k / G := by positivity
  have hsq := hX.trans (le_mul_of_one_le_right hb hπ)
  rw [← he] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- H, N_term_tail and KH-E48: the prelimit terms have a single summable
norm majorant eventually in N and uniformly over all positive orders. -/
theorem eventual_term_norm_bound {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ k, GreensCDRP.IsMultipleWienerIntegral P W k (I k))
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    ∃ M B : ℝ, 0 < M ∧ 0 < B ∧ ∀ᶠ N : ℕ+ in atTop,
      0 < ⌊p.1.2.2.1 * (N : ℝ)⌋ - ⌊p.1.1 * (N : ℝ)⌋ ∧
      ocyBrownianCoordinate N p.1.1 p.1.2.1 <
        ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2 ∧
      ∀ k : ℕ, 1 ≤ k → ∀ hK : MemLp (scaledChaosKernel k N p) 2 volume,
        ‖scaledChaosTerm P k (I k) N p hK‖ ≤ M *
          Real.sqrt (Real.sqrt Real.pi /
            ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) * B ^ k := by
  obtain ⟨C, hC, hterm⟩ := term_sq_le P W hW I hI
  obtain ⟨R, M, hR, hM, hev⟩ := eventual_gap_bounds p
  refine ⟨M, Real.sqrt (2 * (C * R)), hM, by positivity, ?_⟩
  filter_upwards [hev] with N hN
  refine ⟨hN.1, hN.2.1, fun k hk hK => ?_⟩
  apply norm_le_gamma_majorant _ k M (C * R) hM.le (mul_pos hC hR).le
  have hp : pN N p.1.2.2.1 p.1.2.2.2 p.1.1 p.1.2.1 ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hN.2.2.2 2
  refine (hterm p N hN.1 hN.2.1 k hk hK).trans ?_
  have hratio : 0 ≤ (ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2 -
      ocyBrownianCoordinate N p.1.1 p.1.2.1) /
      (Real.sqrt (N : ℝ) * Real.sqrt
        (((⌊p.1.2.2.1 * (N : ℝ)⌋ - ⌊p.1.1 * (N : ℝ)⌋ : ℤ) : ℝ))) :=
    div_nonneg (sub_pos.mpr hN.2.1).le (by positivity)
  apply div_le_div_of_nonneg_right _ (Real.Gamma_pos_of_pos (by positivity)).le
  exact mul_le_mul hp (pow_le_pow_left₀ (mul_nonneg hC.le hratio)
    (mul_le_mul_of_nonneg_left hN.2.2.1 hC.le) k)
    (pow_nonneg (mul_nonneg hC.le hratio) k) (sq_nonneg M)

/-- H, Zbsumsmall: the Green kernel belongs to L² at every order. -/
theorem green_kernel_memLp (k : ℕ) (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    MemLp (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) 2 volume := by
  have hρ := GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr p.2) (p.1.2.2.2 - p.1.2.1)
  have hm := (GreensCDRP.memLp_eLpNorm_normalized_rhoK
    k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2).1
  convert hm.const_mul (GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1)) using 1
  ext z
  exact (mul_div_cancel₀ _ hρ.ne').symm

/-- H, Zbsumsmall: the time-ordered isometry gives the sharp Green term
norm, independently of N and without a factorial loss. -/
theorem green_term_norm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ k, GreensCDRP.IsMultipleWienerIntegral P W k (I k))
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) (k : ℕ)
    (hR : MemLp (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) 2 volume) :
    ‖greenChaosTerm P k (I k) p hR‖ =
      GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1) *
        Real.sqrt (Real.sqrt Real.pi /
          ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2))) *
        ((p.1.2.2.1 - p.1.1) ^ (1 / 4 : ℝ)) ^ k := by
  let ρ := GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1)
  have hρ : 0 < ρ := GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr p.2) _
  let f := GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2
  have hm := (GreensCDRP.memLp_eLpNorm_normalized_rhoK
    k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2).1
  have hsupp : ∀ᵐ z ∂volume, ¬ StrictMono (fun i => (z i).1) →
      (hR.toLp f : (Fin k → ℝ × ℝ) → ℝ) z = 0 := by
    filter_upwards [hR.coeFn_toLp] with z hz hnot
    rw [hz]
    apply le_antisymm _ (GreensCDRP.rhoK_nonneg _ _ _ _ _ _)
    exact le_of_not_gt fun hp => hnot ((GreensCDRP.rhoK_pos_iff _ _ _ _ _ _).mp hp).2.1
  have hiso := GreensCDRP.inner_multipleWienerIntegral_of_strictMono
    P W hW I hI k (hR.toLp f) (hR.toLp f) hsupp hsupp
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hiso
  have he : hR.toLp f = ρ • hm.toLp (fun z => f z / ρ) := by
    apply Lp.ext
    filter_upwards [hR.coeFn_toLp, Lp.coeFn_smul ρ (hm.toLp (fun z => f z / ρ)),
      hm.coeFn_toLp] with z hz hs hn
    rw [hz, hs]
    change f z = ρ * (hm.toLp (fun z => f z / ρ) : (Fin k → ℝ × ℝ) → ℝ) z
    rw [hn]
    change f z = ρ * (f z / ρ)
    field_simp
  unfold greenChaosTerm
  rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hiso, he, norm_smul,
    Real.norm_of_nonneg hρ.le,
    GreensCDRP.norm_toLp_normalized_rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 hm]
  have hp : (p.1.2.2.1 - p.1.1) ^ ((k : ℝ) / 4) =
      ((p.1.2.2.1 - p.1.1) ^ (1 / 4 : ℝ)) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (sub_pos.mpr p.2).le]
    congr 1
    ring
  rw [hp, mul_assoc]

end KPZHorizon.ScaledChaos

end
