module

public import KPZHorizon.OCY.ScaledChaosTailBounds
public import KPZHorizon.Frozen.OCY.ScalingLimit.ScaledOcyKernel
public import GreensCDRP.WalshChaos.MultipleIntegralZero
public import GreensCDRP.Analysis.MomentMildTailFiniteSum

/-! # The full chaos series on a prescribed common integral family

H, prelimit_chaos and SHEchaos_rep, with KH-E45–46 and KH-E48.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory GaussianAnalysis Filter Set
open PathLaws.Polymer.SemiDiscrete
open scoped ENNReal Topology

namespace KPZHorizon.ScalingSeries

/-- The empty-product test identifies any constant zeroth kernel with its
constant random variable (H, SHEchaos_rep and KH-E48). -/
theorem integral_zero_constant {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (I : Lp ℝ 2 (volume : Measure (Fin 0 → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : GreensCDRP.IsMultipleWienerIntegral P W 0 I)
    (F : Lp ℝ 2 (volume : Measure (Fin 0 → ℝ × ℝ))) (c : ℝ)
    (hF : (F : (Fin 0 → ℝ × ℝ) → ℝ) =ᵐ[volume] fun _ => c) :
    I F = c • Lp.const 2 P (1 : ℝ) := by
  obtain ⟨one, hone, hconst⟩ :=
    GreensCDRP.exists_multipleWienerIntegral_zero_eq_smul P W I hI
  have hone' : one = Lp.const 2 P (1 : ℝ) :=
    Lp.ext (hone.trans (Lp.coeFn_const 2 P (1 : ℝ)).symm)
  exact (hconst F c hF).trans (congrArg (c • ·) hone')

/-- The zeroth prelimit chaos is exactly pN at every scale and endpoint
(H, N_term_tail, KH-E48). -/
theorem scaled_term_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (I : Lp ℝ 2 (volume : Measure (Fin 0 → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : GreensCDRP.IsMultipleWienerIntegral P W 0 I)
    (N : ℕ+) (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hK : MemLp (scaledChaosKernel 0 N p) 2 volume) :
    scaledChaosTerm P 0 I N p hK =
      pN N p.1.2.2.1 p.1.2.2.2 p.1.1 p.1.2.1 • Lp.const 2 P (1 : ℝ) := by
  apply integral_zero_constant P W I hI
  exact hK.coeFn_toLp.trans (Eventually.of_forall (ScaledChaos.kernel_zero_order N p))

/-- The zeroth Green chaos is exactly the heat kernel
(H, SHEchaos_rep and KH-E48). -/
theorem green_term_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (I : Lp ℝ 2 (volume : Measure (Fin 0 → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : GreensCDRP.IsMultipleWienerIntegral P W 0 I)
    (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hR : MemLp (GreensCDRP.rhoK 0 p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) 2 volume) :
    greenChaosTerm P 0 I p hR =
      GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1) •
        Lp.const 2 P (1 : ℝ) := by
  apply integral_zero_constant P W I hI
  exact hR.coeFn_toLp.trans (Eventually.of_forall
    (GreensCDRP.MomentMildTail.rhoK_zero_apply p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2))

private theorem sum_Icc_one_eq_sum_range {E : Type*} [AddCommMonoid E]
    (f : ℕ → E) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ m ∈ Finset.range n, f (m + 1) := by
  induction n with
  | zero => simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
      Finset.sum_empty, Finset.sum_range_zero]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]

/-- Restoring the zeroth term and the actual Green version gives the full
L² HasSum in H, SHEchaos_rep, on the specified integral family. -/
theorem green_hasSum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ k, GreensCDRP.IsMultipleWienerIntegral P W k (I k))
    (β : ℝ) (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hR : ∀ k, MemLp (GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2) 2 volume)
    (V : Lp ℝ 2 P)
    (hV : GreensCDRP.HasChaosSeriesSum P I β
      (fun k q => GreensCDRP.rhoK k p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 q) V)
    (Z : Ω → ℝ) (heq : Z =ᵐ[P] fun ω =>
      GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1) + V ω) :
    ∃ hZ : MemLp Z 2 P,
      HasSum (fun k => β ^ k • greenChaosTerm P k (I k) p (hR k)) (hZ.toLp Z) := by
  let ρ := GreensCDRP.heat (p.1.2.2.1 - p.1.1) (p.1.2.2.2 - p.1.2.1)
  let v (k : ℕ) := β ^ k • greenChaosTerm P k (I k) p (hR k)
  -- Identify all positive-order representatives with the prescribed kernels.
  obtain ⟨g, hg, hlim⟩ := hV
  have hrep (k : ℕ) (hk : 1 ≤ k) : g k = (hR k).toLp _ :=
    Lp.ext ((hg k hk).trans (hR k).coeFn_toLp.symm)
  have hlim' : Tendsto (fun n => ∑ k ∈ Finset.Icc 1 n, v k) atTop (𝓝 V) := by
    convert hlim using 1
    funext n
    apply Finset.sum_congr rfl
    intro k hk
    rw [hrep k (Finset.mem_Icc.mp hk).1]
    rfl
  -- The accepted Green coefficient bound makes the sum unconditional.
  have hnorm : Summable (fun k => ‖v k‖) := by
    have hc := (GreensCDRP.summable_sqrt_rhoK_norm_coefficient 0
      (|β| * (p.1.2.2.1 - p.1.1) ^ (1 / 4 : ℝ))).mul_left ρ
    simp only [pow_zero, one_mul] at hc
    convert hc using 1
    funext k
    dsimp only [v]
    rw [norm_smul, norm_pow, Real.norm_eq_abs,
      ScaledChaos.green_term_norm P W hW I hI p k (hR k), mul_pow]
    dsimp only [ρ]
    ring
  have hpositive : HasSum (fun k => v (k + 1)) V := by
    have hnormShift : Summable (fun k : ℕ => ‖v (k + 1)‖) :=
      (summable_nat_add_iff (f := fun k : ℕ => ‖v k‖) 1).mpr hnorm
    apply (hasSum_iff_tendsto_nat_of_summable_norm
      (f := fun k : ℕ => v (k + 1)) (a := V) hnormShift).mpr
    simpa only [sum_Icc_one_eq_sum_range] using hlim'
  -- Add the order-zero constant from the empty-product Wiener test.
  have hzero : v 0 = ρ • Lp.const 2 P (1 : ℝ) := by
    simpa only [v, pow_zero, one_smul] using green_term_zero P W (I 0) (hI 0) p (hR 0)
  have hfull : HasSum v (ρ • Lp.const 2 P (1 : ℝ) + V) := by
    simpa only [hzero] using hpositive.zero_add
  -- Recover the L² class of the given version using its accepted a.e. identity.
  have hZ : MemLp Z 2 P :=
    (memLp_congr_ae heq).mpr ((memLp_const ρ).add (Lp.memLp V))
  have hclass : hZ.toLp Z = ρ • Lp.const 2 P (1 : ℝ) + V := by
    apply Lp.ext
    filter_upwards [hZ.coeFn_toLp, heq,
      Lp.coeFn_add (ρ • Lp.const 2 P (1 : ℝ)) V,
      Lp.coeFn_smul ρ (Lp.const 2 P (1 : ℝ)), Lp.coeFn_const 2 P (1 : ℝ)]
      with ω h1 h2 h3 h4 h5
    rw [h1, h2, h3, Pi.add_apply, h4, Pi.smul_apply, h5, Function.const_apply,
      smul_eq_mul, mul_one]
  exact ⟨hZ, hclass ▸ hfull⟩

/-- The SD expansion on the given row family transports to the actual
prelimit kernel, including coincident and reversed Brownian coordinates
(H, prelimit_chaos, KH-E45–46). -/
theorem scaled_hasSum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, PathLaws.IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    {V : Lp ℝ 2 sdNoiseMeasure → Ω → ℝ}
    (hrow : ∀ (r : ℤ) (a b : ℝ), a ≤ b →
      V (sdRowInterval r a b) =ᵐ[P] fun ω => B r ω b - B r ω a)
    (J : (k : ℕ) → SdMultipleIntegral P V k)
    (I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (N : ℕ+)
    (U : (k : ℕ) → Lp ℝ 2 (Measure.pi fun _ : Fin k => sdNoiseMeasure) →ₗᵢ[ℝ]
      Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)))
    (hU : ∀ k f, (U k f : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
      fun z => ((N : ℝ) ^ (3 / 4 : ℝ)) ^ k *
        (f : (Fin k → ℤ × ℝ) → ℝ)
          (fun i => (⌊(ocyNoiseShearInv N (z i)).1⌋, (ocyNoiseShearInv N (z i)).2)))
    (hJ : ∀ k, (J k).1 = (I k).comp (U k).toContinuousLinearMap)
    (γ : InverseTemperature) (p : ↥GreensCDRP.strictTimeOrderedQuadruples)
    (hK : ∀ k, MemLp (scaledChaosKernel k N p) 2 volume) :
    ∃ hZN : MemLp (fun ω => scaledOcyKernel (fun r => B r ω) γ N p) 2 P,
      HasSum (fun k => ((N : ℝ) ^ (1 / 4 : ℝ) * γ.1) ^ k •
        scaledChaosTerm P k (I k) N p (hK k))
        (hZN.toLp (fun ω => scaledOcyKernel (fun r => B r ω) γ N p)) := by
  by_cases hxy : ocyBrownianCoordinate N p.1.1 p.1.2.1 ≤
      ocyBrownianCoordinate N p.1.2.2.1 p.1.2.2.2
  · -- The ordered branch includes equality and uses these same SD integrals.
    choose hKsd _ _ using ChaosBound.kernel_memLp
    obtain ⟨hY, hsum⟩ := StripChaos.row_chaos_hasSum P B hBmeas hB hindep hrow
      J hKsd γ (ScaledChaos.levelInterval N p) (ScaledChaos.orderedEndpoints N p hxy)
    have htrans := ScaledChaos.hasSum_transport P N p hxy U hU J I hJ
      (fun k => hKsd k (ScaledChaos.levelInterval N p)
        (ScaledChaos.orderedEndpoints N p hxy)) γ.1 (hY.toLp _) hsum
    have hZN : MemLp (fun ω => scaledOcyKernel (fun r => B r ω) γ N p) 2 P := by
      simpa only [scaledOcyKernel, dite_eq_left hxy, ScaledChaos.levelInterval,
        ScaledChaos.orderedEndpoints] using hY.const_mul (Real.sqrt (N : ℝ))
    have hclass : hZN.toLp _ = Real.sqrt (N : ℝ) • hY.toLp _ := by
      apply Lp.ext
      filter_upwards [hZN.coeFn_toLp, Lp.coeFn_smul (Real.sqrt (N : ℝ)) (hY.toLp _),
        hY.coeFn_toLp] with ω h1 h2 h3
      rw [h1, scaledOcyKernel, dite_eq_left hxy, h2, Pi.smul_apply, smul_eq_mul, h3]
      rfl
    exact ⟨hZN, hclass ▸ htrans⟩
  · -- Reversed horizontal endpoints make the kernel and every term zero.
    have hZN : MemLp (fun ω => scaledOcyKernel (fun r => B r ω) γ N p) 2 P := by
      simp only [scaledOcyKernel, dite_eq_right hxy]
      exact memLp_const 0
    have hterm (k : ℕ) : scaledChaosTerm P k (I k) N p (hK k) = 0 := by
      have harg : (hK k).toLp (scaledChaosKernel k N p) = 0 := by
        apply Lp.ext
        filter_upwards [(hK k).coeFn_toLp,
          Lp.coeFn_zero ℝ 2 (volume : Measure (Fin k → ℝ × ℝ))] with z h1 h2
        rw [h1, ScaledChaos.kernel_eq_zero_of_reversed k N p (lt_of_not_ge hxy), h2]
      exact (congrArg (I k) harg).trans (map_zero (I k))
    have hclass : hZN.toLp _ = 0 := by
      apply Lp.ext
      filter_upwards [hZN.coeFn_toLp, Lp.coeFn_zero ℝ 2 P] with ω h1 h2
      rw [h1, scaledOcyKernel, dite_eq_right hxy, h2]
      rfl
    refine ⟨hZN, ?_⟩
    simpa only [hterm, smul_zero, hclass] using
      (hasSum_zero : HasSum (fun _ : ℕ => (0 : Lp ℝ 2 P)) 0)

end KPZHorizon.ScalingSeries

end
