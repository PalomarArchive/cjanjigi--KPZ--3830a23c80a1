module

public import KPZHorizon.OCY.ScaledChaosSupport
public import KPZHorizon.OCY.ChaosCompositionSum
public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledChaosTerm

/-! Deterministic kernel transport in H, WNtrans, prelimit_chaos and
pN2_integral, with KH-E45–46 and KH-E48. -/

@[expose] public section

open MeasureTheory Filter Set
open PathLaws.Polymer.SemiDiscrete
open scoped ENNReal Topology

namespace KPZHorizon.ScaledChaos

/-- Each of the k+1 factors in H, prelimit_chaos, is sqrt(N) times the
corresponding SD Poisson factor, with the corrected endpoints of KH-E45. -/
theorem poisson_factor_eq (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hxy : ocyBrownianCoordinate N p.1.1 p.1.2.1 ≤
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2)
    (z : Fin k → ℝ × ℝ) (i : Fin (k + 1)) :
    let q := PathLaws.Simplex.withEndpoints k (p.1.1, p.1.2.1)
      (p.1.2.2.1, p.1.2.2.2) z
    pN N (q i.succ).1 (q i.succ).2 (q i.castSucc).1 (q i.castSucc).2 =
      Real.sqrt (N : ℝ) * PathLaws.Poisson.q
        (PathLaws.Simplex.withEndpoints k (levelInterval N p).1.1 (levelInterval N p).1.2
            (fun j => ⌊(ocyNoiseShearInv N (z j)).1⌋) i.succ -
          PathLaws.Simplex.withEndpoints k (levelInterval N p).1.1 (levelInterval N p).1.2
            (fun j => ⌊(ocyNoiseShearInv N (z j)).1⌋) i.castSucc)
        (PathLaws.Simplex.withEndpoints k (orderedEndpoints N p hxy).1.1
            (orderedEndpoints N p hxy).1.2 (fun j => (ocyNoiseShearInv N (z j)).2) i.succ -
          PathLaws.Simplex.withEndpoints k (orderedEndpoints N p hxy).1.1
            (orderedEndpoints N p hxy).1.2
            (fun j => (ocyNoiseShearInv N (z j)).2) i.castSucc) := by
  dsimp only
  rw [pN, withEndpoints_level, withEndpoints_level,
    withEndpoints_brownian, withEndpoints_brownian]
  congr 2
  unfold ocyBrownianCoordinate
  ring

/-- The deterministic change of kernel in H, WNtrans and prelimit_chaos:
the k+1 Poisson factors contribute sqrt(N)^(k+1). -/
theorem kernel_ae_eq_pullback (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hxy : ocyBrownianCoordinate N p.1.1 p.1.2.1 ≤
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2) :
    scaledChaosKernel k N p =ᵐ[volume] fun z =>
      Real.sqrt (N : ℝ) ^ (k + 1) *
        sdChaosKernel k (levelInterval N p) (orderedEndpoints N p hxy)
          (fun i => (⌊(ocyNoiseShearInv N (z i)).1⌋, (ocyNoiseShearInv N (z i)).2)) := by
  classical
  filter_upwards [domain_ae_iff k N p hxy] with z hz
  by_cases hd : z ∈ scaledChaosDomain k N p
  · rw [scaledChaosKernel, Set.indicator_of_mem hd, sdChaosKernel,
      Set.indicator_of_mem (hz.mp hd)]
    simp_rw [poisson_factor_eq k N p hxy z]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [scaledChaosKernel, Set.indicator_of_notMem hd, sdChaosKernel,
      Set.indicator_of_notMem (mt hz.mpr hd), mul_zero]

/-- The scaled kernels belong to L² at every scale in H, prelimit_chaos,
including order zero and the zero branch in KH-E45. -/
theorem kernel_memLp (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    MemLp (scaledChaosKernel k N p) 2 volume := by
  by_cases hxy : ocyBrownianCoordinate N p.1.1 p.1.2.1 ≤
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2
  · obtain ⟨hKsd, _, _⟩ := ChaosBound.kernel_memLp k
      (levelInterval N p) (orderedEndpoints N p hxy)
    let c := ENNReal.ofReal ((Real.sqrt (N : ℝ) ^ 3)⁻¹) ^ k
    have hc : c ≠ ∞ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hmap : MeasurePreserving
        (fun z : Fin k → ℝ × ℝ => fun i =>
          (⌊(ocyNoiseShearInv N (z i)).1⌋, (ocyNoiseShearInv N (z i)).2))
        volume (c • Measure.pi (fun _ : Fin k => sdNoiseMeasure)) :=
      ⟨(shear_strip_quasiMeasurePreserving N k).measurable, shear_strip_map_measure N k⟩
    -- Pull back the accepted SD L² kernel using the inverse Jacobian.
    exact (memLp_congr_ae (kernel_ae_eq_pullback k N p hxy)).mpr
      (((hKsd.smul_measure hc).comp_measurePreserving hmap).const_mul
        (Real.sqrt (N : ℝ) ^ (k + 1)))
  · rw [kernel_eq_zero_of_reversed k N p (lt_of_not_ge hxy)]
    exact MemLp.zero

/-- The squared scaled kernel is integrable at every scale in H,
pN2_integral, including the boundary conventions of KH-E48. -/
theorem kernel_sq_integrable (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
    Integrable (fun z => scaledChaosKernel k N p z ^ 2) volume :=
  (kernel_memLp k N p).integrable_sq

/-- The L² kernel in H, prelimit_chaos, is the transported SD kernel times
sqrt(N)^(k+1)/(N^(3/4))^k. This applies to the very map chosen by STRIPS. -/
theorem kernel_toLp_eq_smul_transport (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hxy : ocyBrownianCoordinate N p.1.1 p.1.2.1 ≤
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2)
    (U : Lp ℝ 2 (Measure.pi fun _ : Fin k => sdNoiseMeasure) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)))
    (hU : ∀ f, (U f : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
      fun z => ((N : ℝ) ^ (3 / 4 : ℝ)) ^ k *
        (f : (Fin k → ℤ × ℝ) → ℝ)
          (fun i => (⌊(ocyNoiseShearInv N (z i)).1⌋, (ocyNoiseShearInv N (z i)).2)))
    (hKsd : MemLp (sdChaosKernel k (levelInterval N p) (orderedEndpoints N p hxy)) 2
      (Measure.pi fun _ : Fin k => sdNoiseMeasure))
    (hK : MemLp (scaledChaosKernel k N p) 2 volume) :
    hK.toLp (scaledChaosKernel k N p) =
      (Real.sqrt (N : ℝ) ^ (k + 1) / (((N : ℝ) ^ (3 / 4 : ℝ)) ^ k)) •
        U (hKsd.toLp (sdChaosKernel k (levelInterval N p) (orderedEndpoints N p hxy))) := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast N.2
  have ha : ((N : ℝ) ^ (3 / 4 : ℝ)) ^ k ≠ 0 :=
    pow_ne_zero _ (Real.rpow_pos_of_pos hN _).ne'
  -- Absolute continuity transports the toLp representative equality.
  have hrep := (shear_strip_quasiMeasurePreserving N k).ae_eq_comp hKsd.coeFn_toLp
  apply Lp.ext
  filter_upwards [hK.coeFn_toLp, kernel_ae_eq_pullback k N p hxy,
    Lp.coeFn_smul (Real.sqrt (N : ℝ) ^ (k + 1) / (((N : ℝ) ^ (3 / 4 : ℝ)) ^ k))
      (U (hKsd.toLp _)), hU (hKsd.toLp _), hrep] with z hKz hz hs hUz hr
  simp only [Pi.smul_apply, smul_eq_mul] at hs
  rw [hKz, hz, hs, hUz]
  change (hKsd.toLp _ : (Fin k → ℤ × ℝ) → ℝ)
      (fun i => (⌊(ocyNoiseShearInv N (z i)).1⌋, (ocyNoiseShearInv N (z i)).2)) = _ at hr
  rw [hr, ← mul_assoc, div_mul_cancel₀ _ ha]
  rfl

/-- The isometry in H, WNtrans, gives the norm identity needed for
prelimit tails in pN2_integral. -/
theorem kernel_norm_eq (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hxy : ocyBrownianCoordinate N p.1.1 p.1.2.1 ≤
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2)
    (U : Lp ℝ 2 (Measure.pi fun _ : Fin k => sdNoiseMeasure) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)))
    (hU : ∀ f, (U f : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
      fun z => ((N : ℝ) ^ (3 / 4 : ℝ)) ^ k *
        (f : (Fin k → ℤ × ℝ) → ℝ)
          (fun i => (⌊(ocyNoiseShearInv N (z i)).1⌋, (ocyNoiseShearInv N (z i)).2)))
    (hKsd : MemLp (sdChaosKernel k (levelInterval N p) (orderedEndpoints N p hxy)) 2
      (Measure.pi fun _ : Fin k => sdNoiseMeasure))
    (hK : MemLp (scaledChaosKernel k N p) 2 volume) :
    ‖hK.toLp (scaledChaosKernel k N p)‖ =
      (Real.sqrt (N : ℝ) ^ (k + 1) / (((N : ℝ) ^ (3 / 4 : ℝ)) ^ k)) *
        ‖hKsd.toLp (sdChaosKernel k (levelInterval N p) (orderedEndpoints N p hxy))‖ := by
  rw [kernel_toLp_eq_smul_transport k N p hxy U hU hKsd hK, norm_smul,
    U.norm_map, Real.norm_of_nonneg (by positivity)]

private theorem integral_sq_eq_norm_toLp_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (hf : MemLp f 2 μ) :
    ∫ x, f x ^ 2 ∂μ = ‖hf.toLp f‖ ^ 2 := by
  calc
    _ = ∫ x, (hf.toLp f : α → ℝ) x ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx]
    _ = ‖hf.toLp f‖ ^ 2 := by
      simpa only [L2.inner_def, RCLike.inner_apply, conj_trivial, ← sq] using
        (real_inner_self_eq_norm_sq (hf.toLp f))

/-- The exact squared-kernel mass identity in H, pN2_integral. Both
integrability conditions hold at every scale, also at order zero and coincident levels. -/
theorem kernel_sq_integral_eq (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hxy : ocyBrownianCoordinate N p.1.1 p.1.2.1 ≤
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2)
    (U : Lp ℝ 2 (Measure.pi fun _ : Fin k => sdNoiseMeasure) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)))
    (hU : ∀ f, (U f : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
      fun z => ((N : ℝ) ^ (3 / 4 : ℝ)) ^ k *
        (f : (Fin k → ℤ × ℝ) → ℝ)
          (fun i => (⌊(ocyNoiseShearInv N (z i)).1⌋, (ocyNoiseShearInv N (z i)).2))) :
    Integrable (fun z => scaledChaosKernel k N p z ^ 2) volume ∧
      Integrable (fun z =>
        sdChaosKernel k (levelInterval N p) (orderedEndpoints N p hxy) z ^ 2)
        (Measure.pi fun _ : Fin k => sdNoiseMeasure) ∧
      (∫ z, scaledChaosKernel k N p z ^ 2) =
        (Real.sqrt (N : ℝ) ^ (k + 1) / (((N : ℝ) ^ (3 / 4 : ℝ)) ^ k)) ^ 2 *
          ∫ z, sdChaosKernel k (levelInterval N p) (orderedEndpoints N p hxy) z ^ 2
            ∂Measure.pi (fun _ : Fin k => sdNoiseMeasure) := by
  obtain ⟨hKsd, _, hi⟩ := ChaosBound.kernel_memLp k
    (levelInterval N p) (orderedEndpoints N p hxy)
  refine ⟨kernel_sq_integrable k N p, hi, ?_⟩
  rw [integral_sq_eq_norm_toLp_sq (kernel_memLp k N p),
    integral_sq_eq_norm_toLp_sq hKsd,
    kernel_norm_eq k N p hxy U hU hKsd (kernel_memLp k N p), mul_pow]

/-- The zeroth scaled kernel is pN in H, N_term_tail, with KH-E48.
The reversed-endpoint branch agrees with the zero convention of q. -/
theorem kernel_zero_order (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (z : Fin 0 → ℝ × ℝ) :
    scaledChaosKernel 0 N p z = pN N p.1.2.2.1 p.1.2.2.2 p.1.1 p.1.2.1 := by
  by_cases hxy : ocyBrownianCoordinate N p.1.1 p.1.2.1 ≤
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2
  · have hd : z ∈ scaledChaosDomain 0 N p := by
      intro i
      fin_cases i
      exact ⟨(levelInterval N p).2, hxy⟩
    rw [scaledChaosKernel, Set.indicator_of_mem hd, Fin.prod_univ_one]
    simp only [PathLaws.Simplex.withEndpoints, Fin.cons_succ, Fin.snoc_zero,
      Fin.castSucc_zero, Fin.cons_zero]
  · have hneg : (p.1.2.2.1 - p.1.1) * (N : ℝ) +
        Real.sqrt (N : ℝ) * (p.1.2.2.2 - p.1.2.1) < 0 := by
      have h := sub_neg.mpr (lt_of_not_ge hxy)
      unfold ocyBrownianCoordinate at h
      convert h using 1
      ring
    rw [kernel_eq_zero_of_reversed 0 N p (lt_of_not_ge hxy), Pi.zero_apply,
      pN, PathLaws.Poisson.q, dite_eq_right (fun h => hneg.not_ge h.2), mul_zero]

/-- At coincident horizontal endpoints every positive-order scaled kernel
vanishes almost everywhere, as in H, OCYchaos and KH-E39. -/
theorem kernel_ae_eq_zero_of_coincident (k : ℕ) (hk : 1 ≤ k) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hxy : ocyBrownianCoordinate N p.1.1 p.1.2.1 =
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2) :
    scaledChaosKernel k N p =ᵐ[volume] 0 := by
  have he : orderedEndpoints N p hxy.le =
      ⟨(ocyBrownianCoordinate N p.1.1 p.1.2.1,
        ocyBrownianCoordinate N p.1.1 p.1.2.1), le_rfl⟩ :=
    Subtype.ext (Prod.ext rfl hxy.symm)
  have h := kernel_ae_eq_pullback k N p hxy.le
  rw [he, ChaosBound.kernel_boundary_mass.2.1 k hk] at h
  filter_upwards [h] with z hz
  simpa only [Pi.zero_apply, mul_zero] using hz

/-- At coincident levels the prelimit mass uses the exact SD boundary formula,
so no positive-level-gap estimate is needed in H, pN2_integral; KH-E39 and KH-E48. -/
theorem kernel_sq_integral_eq_same_level (k : ℕ) (N : ℕ+)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hxy : ocyBrownianCoordinate N p.1.1 p.1.2.1 ≤
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2)
    (hmn : ⌊p.1.1 * (N : ℝ)⌋ = ⌊p.1.2.2.1 * (N : ℝ)⌋)
    (U : Lp ℝ 2 (Measure.pi fun _ : Fin k => sdNoiseMeasure) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)))
    (hU : ∀ f, (U f : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
      fun z => ((N : ℝ) ^ (3 / 4 : ℝ)) ^ k *
        (f : (Fin k → ℤ × ℝ) → ℝ)
          (fun i => (⌊(ocyNoiseShearInv N (z i)).1⌋, (ocyNoiseShearInv N (z i)).2))) :
    let L := (orderedEndpoints N p hxy).1.2 - (orderedEndpoints N p hxy).1.1
    Integrable (fun z => scaledChaosKernel k N p z ^ 2) volume ∧
      (∫ z, scaledChaosKernel k N p z ^ 2) =
        (Real.sqrt (N : ℝ) ^ (k + 1) / (((N : ℝ) ^ (3 / 4 : ℝ)) ^ k)) ^ 2 *
          (PathLaws.Poisson.q 0 L ^ 2 * L ^ k / (k.factorial : ℝ)) := by
  have he : levelInterval N p =
      ⟨((levelInterval N p).1.1, (levelInterval N p).1.1), le_rfl⟩ :=
    Subtype.ext (Prod.ext rfl hmn.symm)
  obtain ⟨hi, _, hmass⟩ := kernel_sq_integral_eq k N p hxy U hU
  refine ⟨hi, ?_⟩
  rw [hmass, he, (ChaosBound.kernel_boundary_mass.1 k _ _).2]

/-- The coefficient normalization in H, prelimit_chaos: multiplying the
transported kernel by (N^(1/4) gamma)^k gives sqrt(N) gamma^k. -/
theorem rescaled_coefficient (N : ℕ+) (k : ℕ) (γ : ℝ) :
    ((N : ℝ) ^ (1 / 4 : ℝ) * γ) ^ k *
        (Real.sqrt (N : ℝ) ^ (k + 1) / (((N : ℝ) ^ (3 / 4 : ℝ)) ^ k)) =
      Real.sqrt (N : ℝ) * γ ^ k := by
  have hN : 0 < (N : ℝ) := by exact_mod_cast N.2
  have ha : ((N : ℝ) ^ (3 / 4 : ℝ)) ^ k ≠ 0 :=
    pow_ne_zero _ (Real.rpow_pos_of_pos hN _).ne'
  have hprod : (N : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt (N : ℝ) =
      (N : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN]
    norm_num
  rw [← mul_div_assoc, div_eq_iff ha, ← hprod, mul_pow, mul_pow, pow_succ]
  ring

/-- H, prelimit_chaos, for a Wiener map on the same row noise as STRIPS.
No new row environment or stochastic integral is chosen. -/
theorem term_eq_smul_sd {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (k : ℕ) (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hxy : ocyBrownianCoordinate N p.1.1 p.1.2.1 ≤
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2)
    (U : Lp ℝ 2 (Measure.pi fun _ : Fin k => sdNoiseMeasure) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)))
    (hU : ∀ f, (U f : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
      fun z => ((N : ℝ) ^ (3 / 4 : ℝ)) ^ k *
        (f : (Fin k → ℤ × ℝ) → ℝ)
          (fun i => (⌊(ocyNoiseShearInv N (z i)).1⌋, (ocyNoiseShearInv N (z i)).2)))
    {V : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ} (J : SdMultipleIntegral P V k)
    (I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hJ : J.1 = I.comp U.toContinuousLinearMap)
    (hKsd : MemLp (sdChaosKernel k (levelInterval N p) (orderedEndpoints N p hxy)) 2
      (Measure.pi fun _ : Fin k => sdNoiseMeasure))
    (hK : MemLp (scaledChaosKernel k N p) 2 volume) :
    scaledChaosTerm P k I N p hK =
      (Real.sqrt (N : ℝ) ^ (k + 1) / (((N : ℝ) ^ (3 / 4 : ℝ)) ^ k)) •
        sdChaosTerm P k J (levelInterval N p) (orderedEndpoints N p hxy) hKsd := by
  unfold scaledChaosTerm sdChaosTerm
  rw [kernel_toLp_eq_smul_transport k N p hxy U hU hKsd hK, map_smul, hJ]
  rfl

/-- The sharp SD variance API transports to the prelimit term on the same
noise in H, pN2_integral; KH-E28 supplies the ordered isometry. -/
theorem term_sq_integral_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (k : ℕ) (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hxy : ocyBrownianCoordinate N p.1.1 p.1.2.1 ≤
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2)
    (U : Lp ℝ 2 (Measure.pi fun _ : Fin k => sdNoiseMeasure) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)))
    (hU : ∀ f, (U f : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
      fun z => ((N : ℝ) ^ (3 / 4 : ℝ)) ^ k *
        (f : (Fin k → ℤ × ℝ) → ℝ)
          (fun i => (⌊(ocyNoiseShearInv N (z i)).1⌋, (ocyNoiseShearInv N (z i)).2)))
    {V : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ} (J : SdMultipleIntegral P V k)
    (I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hJ : J.1 = I.comp U.toContinuousLinearMap)
    (hKsd : MemLp (sdChaosKernel k (levelInterval N p) (orderedEndpoints N p hxy)) 2
      (Measure.pi fun _ : Fin k => sdNoiseMeasure))
    (hK : MemLp (scaledChaosKernel k N p) 2 volume) :
    Integrable (fun ω => (scaledChaosTerm P k I N p hK : Ω → ℝ) ω ^ 2) P ∧
      Integrable (fun z => sdChaosKernel k (levelInterval N p)
        (orderedEndpoints N p hxy) z ^ 2) (Measure.pi fun _ : Fin k => sdNoiseMeasure) ∧
      (∫ ω, (scaledChaosTerm P k I N p hK : Ω → ℝ) ω ^ 2 ∂P) =
        (Real.sqrt (N : ℝ) ^ (k + 1) / (((N : ℝ) ^ (3 / 4 : ℝ)) ^ k)) ^ 2 *
          ∫ z, sdChaosKernel k (levelInterval N p) (orderedEndpoints N p hxy) z ^ 2
            ∂Measure.pi (fun _ : Fin k => sdNoiseMeasure) := by
  let c := Real.sqrt (N : ℝ) ^ (k + 1) / (((N : ℝ) ^ (3 / 4 : ℝ)) ^ k)
  let X := sdChaosTerm P k J (levelInterval N p) (orderedEndpoints N p hxy) hKsd
  have he : scaledChaosTerm P k I N p hK = c • X :=
    term_eq_smul_sd P k N p hxy U hU J I hJ hKsd hK
  have hae : (scaledChaosTerm P k I N p hK : Ω → ℝ) =ᵐ[P] fun ω => c * X ω := by
    rw [he]
    exact Lp.coeFn_smul c X
  refine ⟨(Lp.memLp _).integrable_sq, hKsd.integrable_sq, ?_⟩
  calc
    _ = ∫ ω, c ^ 2 * X ω ^ 2 ∂P := by
      apply integral_congr_ae
      filter_upwards [hae] with ω hω
      rw [hω, mul_pow]
    _ = c ^ 2 * ∫ ω, X ω ^ 2 ∂P := integral_const_mul _ _
    _ = _ := congrArg (fun a : ℝ => c ^ 2 * a)
      (ChaosBound.term_sq_integral P V k J (levelInterval N p)
        (orderedEndpoints N p hxy) hKsd).2

/-- A row-chaos HasSum on the fixed STRIPS environment transports to H,
prelimit_chaos, with coefficients (N^(1/4) gamma)^k and sum sqrt(N) Y.
The input is the expansion on these same row-integral maps. -/
theorem hasSum_transport {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hxy : ocyBrownianCoordinate N p.1.1 p.1.2.1 ≤
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2)
    (U : (k : ℕ) → Lp ℝ 2 (Measure.pi fun _ : Fin k => sdNoiseMeasure) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)))
    (hU : ∀ k f, (U k f : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
      fun z => ((N : ℝ) ^ (3 / 4 : ℝ)) ^ k *
        (f : (Fin k → ℤ × ℝ) → ℝ)
          (fun i => (⌊(ocyNoiseShearInv N (z i)).1⌋, (ocyNoiseShearInv N (z i)).2)))
    {V : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ} (J : (k : ℕ) → SdMultipleIntegral P V k)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hJ : ∀ k, (J k).1 = (I k).comp (U k).toContinuousLinearMap)
    (hKsd : ∀ k, MemLp (sdChaosKernel k (levelInterval N p) (orderedEndpoints N p hxy)) 2
      (Measure.pi fun _ : Fin k => sdNoiseMeasure))
    (γ : ℝ) (Y : Lp ℝ 2 P)
    (hsum : HasSum (fun k => γ ^ k •
      sdChaosTerm P k (J k) (levelInterval N p) (orderedEndpoints N p hxy) (hKsd k)) Y) :
    HasSum (fun k => ((N : ℝ) ^ (1 / 4 : ℝ) * γ) ^ k •
      scaledChaosTerm P k (I k) N p (kernel_memLp k N p)) (Real.sqrt (N : ℝ) • Y) := by
  -- Scale the accepted row expansion, then identify every term on that space.
  apply (hsum.const_smul (Real.sqrt (N : ℝ))).congr_fun
  intro k
  rw [term_eq_smul_sd P k N p hxy (U k) (hU k) (J k) (I k) (hJ k)
    (hKsd k) (kernel_memLp k N p), smul_smul, smul_smul, rescaled_coefficient]

end KPZHorizon.ScaledChaos

end
