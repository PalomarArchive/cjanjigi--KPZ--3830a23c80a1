module

public import KPZInvariance.Mollified.Regularity
public import KPZInvariance.Limits.CoupledPartition
public import KPZInvariance.Invariance.DriftBridge.PositiveVersion
public import KPZInvariance.Frozen.BI.K15bLogPairing.IsMollifiedPartitionVersion

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

universe u v

namespace KPZInvariance

/-- Joint measurability of the logarithm of a positive profile version;
the product-measure step of [BI-6.1]. -/
theorem measurable_log_profile {Ω : Type*} [MeasurableSpace Ω]
    (V : Ω → PositiveProfile) (hV : Measurable V) :
    Measurable (fun q : ℝ × Ω => Real.log ((V q.2).1 q.1)) := by
  have he : Measurable (fun q : ℝ × Ω => (V q.2).1 q.1) :=
    continuous_eval.measurable.comp
      (((measurable_subtype_coe.comp hV).comp measurable_snd).prodMk measurable_fst)
  exact he.log

/-- A uniform expected logarithm bound on the derivative support gives
product integrability of the slope integrand; [BI-6.1]. -/
theorem integrable_deriv_mul_log_profile {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : SpatialTestFunction)
    (V : Ω → PositiveProfile) (hV : Measurable V) (C : ℝ)
    (hlog : ∀ x ∈ tsupport (deriv f.1),
      Integrable (fun ω => Real.log ((V ω).1 x)) P ∧
        (∫ ω, |Real.log ((V ω).1 x)| ∂P) ≤ C) :
    Integrable (fun q : ℝ × Ω => deriv f.1 q.1 * Real.log ((V q.2).1 q.1))
      ((volume : Measure ℝ).prod P) := by
  have md := (f.2.1.continuous_deriv (by simp)).measurable
  have mm : Measurable (fun q : ℝ × Ω => deriv f.1 q.1 * Real.log ((V q.2).1 q.1)) :=
    (md.comp measurable_fst).mul (measurable_log_profile V hV)
  have hd : Integrable (deriv f.1) :=
    (f.2.1.continuous_deriv (by simp)).integrable_of_hasCompactSupport f.2.2.deriv
  apply (integrable_prod_iff mm.aestronglyMeasurable).mpr
  constructor
  · exact ae_of_all _ fun x => by
      by_cases hx : x ∈ tsupport (deriv f.1)
      · exact (hlog x hx).1.const_mul (deriv f.1 x)
      · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul]
        exact integrable_const (0 : ℝ)
  · apply (hd.abs.mul_const C).mono'
      mm.aestronglyMeasurable.norm.integral_prod_right'
    exact ae_of_all _ fun x => by
      change ‖∫ ω, ‖deriv f.1 x * Real.log ((V ω).1 x)‖ ∂P‖ ≤ |deriv f.1 x| * C
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      by_cases hx : x ∈ tsupport (deriv f.1)
      · simp only [Real.norm_eq_abs, abs_mul, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hlog x hx).2 (abs_nonneg _)
      · simp only [image_eq_zero_of_notMem_tsupport hx, zero_mul, norm_zero,
          integral_zero, abs_zero, le_refl]





private theorem abs_log_sub_le_abs_sub_mul_inv_add_inv {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    |Real.log a - Real.log b| ≤ |a - b| * (a⁻¹ + b⁻¹) := by
  have hratio {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
      Real.log u - Real.log v ≤ (u - v) / v := by
    rw [← Real.log_div hu.ne' hv.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
    convert h using 1
    field_simp
  apply abs_le.mpr
  constructor
  · have h := hratio hb ha
    have hd : b - a ≤ |a - b| := (le_abs_self (b - a)).trans_eq (abs_sub_comm b a)
    have hm := div_le_div_of_nonneg_right hd ha.le
    have hn := mul_nonneg (abs_nonneg (a - b)) (inv_nonneg.mpr hb.le)
    rw [div_eq_mul_inv] at h
    simp only [div_eq_mul_inv] at hm
    nlinarith only [h, hm, hn]
  · have h := hratio ha hb
    have hm := div_le_div_of_nonneg_right (le_abs_self (a - b)) hb.le
    have hn := mul_nonneg (abs_nonneg (a - b)) (inv_nonneg.mpr ha.le)
    simp only [div_eq_mul_inv] at h hm
    nlinarith only [h, hm, hn]

/-- The coupled partitions have integrable logarithms, and their logarithms
converge in L¹ at each fixed start; [BI-6.1]. Positivity and finiteness are
conclusions beside the real formulas. The proof uses K15A's L² limit and
inverse second moments with the source's logarithm inequality and
Cauchy–Schwarz; none of these estimates is an extra premise. -/
theorem mollifiedPartition_log_tendsto_L1_provider
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (s : ℝ) (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (ν : StandardWienerLaw)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z) (x : ℝ) :
    (∀ ε : {a : ℝ // 0 < a}, ε.1 ≤ 1 →
      (∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x) ∧
      Integrable (fun ω => Real.log
        (mollifiedPartition S b φ ε s T ν x ω).toReal) P ∧
      Integrable (fun ω => |Real.log
        (mollifiedPartition S b φ ε s T ν x ω).toReal -
          Real.log (GreensCDRP.superposition (Z ω) 1 s (s + T) x
            (lt_add_of_pos_right s hT)
            (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal|) P) ∧
    (∀ᵐ ω ∂P,
      0 < GreensCDRP.superposition (Z ω) 1 s (s + T) x
        (lt_add_of_pos_right s hT)
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0)) ∧
      GreensCDRP.superposition (Z ω) 1 s (s + T) x
        (lt_add_of_pos_right s hT)
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0)) < ⊤) ∧
    Integrable (fun ω => Real.log
      (GreensCDRP.superposition (Z ω) 1 s (s + T) x
        (lt_add_of_pos_right s hT)
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal) P ∧
    Tendsto (fun ε : {a : ℝ // 0 < a} =>
      ∫ ω, |Real.log (mollifiedPartition S b φ ε s T ν x ω).toReal -
        Real.log (GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal| ∂P)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  classical
  let A (ε : {a : ℝ // 0 < a}) (ω : Ω) :=
    (mollifiedPartition S b φ ε s T ν x ω).toReal
  let G (ω : Ω) := (GreensCDRP.superposition (Z ω) 1 s (s + T) x
    (lt_add_of_pos_right s hT)
    (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal
  have hlim := mollifiedPartition_tendsto_greenSuperposition_L2_provider P S b φ s T hT ν Z hZ x
  obtain ⟨C, hC, hbound⟩ := coupledPartition_uniform_inverse_moments_provider φ T hT 2 (by norm_num)
  have hb := hbound Ω ι P S b s ν Z hZ x
  have hpG : ∀ᵐ ω ∂P, 0 < G ω := hlim.2.1.mono
    (fun ω h => ENNReal.toReal_pos h.1.ne' h.2.ne)
  have hpA (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1) : ∀ᵐ ω ∂P, 0 < A ε ω :=
    (hlim.1 ε hε).1.mono (fun ω h => ENNReal.toReal_pos h.1.ne' h.2.ne)
  -- Inverse second moments give L² control of the inverse factors.
  have hGi : MemLp (fun ω => (G ω)⁻¹) 2 P := by
    apply (memLp_two_iff_integrable_sq
      hlim.2.2.1.aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable).mpr
    simpa only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, inv_pow, Pi.inv_apply, G, A] using hb.2.2.1
  have hAi (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1) :
      MemLp (fun ω => (A ε ω)⁻¹) 2 P := by
    apply (memLp_two_iff_integrable_sq
      (hlim.1 ε hε).2.1.aestronglyMeasurable.aemeasurable.inv.aestronglyMeasurable).mpr
    simpa only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, inv_pow, Pi.inv_apply, G, A] using (hb.1 ε hε).2.1
  have hlogG := integrable_log_of_integrable_inv (hlim.2.2.1.integrable (by norm_num)) (hGi.integrable (by norm_num)) hpG
  have hlogA (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1) :=
    integrable_log_of_integrable_inv ((hlim.1 ε hε).2.1.integrable (by norm_num)) ((hAi ε hε).integrable (by norm_num)) (hpA ε hε)
  have hi (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1) :
      Integrable (fun ω => |Real.log (A ε ω) - Real.log (G ω)|) P :=
    ((hlogA ε hε).sub hlogG).abs
  refine ⟨fun ε hε => ⟨(hlim.1 ε hε).1, hlogA ε hε, hi ε hε⟩,
    hlim.2.1, hlogG, ?_⟩
  -- The logarithm inequality and Cauchy–Schwarz separate the L² error.
  have hestimate (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1) :
      (∫ ω, |Real.log (A ε ω) - Real.log (G ω)| ∂P) ≤
        Real.sqrt (∫ ω, (A ε ω - G ω) ^ 2 ∂P) *
          Real.sqrt (4 * (C * Real.exp (2 ^ 2 * |x| / 2))) := by
    let D := fun ω => |A ε ω - G ω|
    let H := fun ω => (A ε ω)⁻¹ + (G ω)⁻¹
    have hD : MemLp D 2 P := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply, D, A, G] using ((hlim.1 ε hε).2.1.sub hlim.2.2.1).norm
    have hH : MemLp H 2 P := (hAi ε hε).add hGi
    have hprod := hD.integrable_mul hH
    have hpoint : ∀ᵐ ω ∂P,
        |Real.log (A ε ω) - Real.log (G ω)| ≤ D ω * H ω := by
      filter_upwards [hpA ε hε, hpG] with ω ha hg
      exact abs_log_sub_le_abs_sub_mul_inv_add_inv ha hg
    have hdom := integral_mono_ae (hi ε hε) hprod hpoint
    have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all _ fun ω => abs_nonneg (A ε ω - G ω))
      (ae_of_all _ fun ω => add_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        (inv_nonneg.mpr ENNReal.toReal_nonneg))
      (by simpa only [ENNReal.ofReal_ofNat] using hD)
      (by simpa only [ENNReal.ofReal_ofNat] using hH)
    simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hCS
    have hsq : (∫ ω, H ω ^ 2 ∂P) ≤ 4 * (C * Real.exp (2 ^ 2 * |x| / 2)) := by
      have hle : ∀ᵐ ω ∂P, H ω ^ 2 ≤ 2 * ((A ε ω)⁻¹ ^ 2 + (G ω)⁻¹ ^ 2) :=
        ae_of_all _ fun ω => by dsimp only [H]; nlinarith only [sq_nonneg ((A ε ω)⁻¹ - (G ω)⁻¹)]
      have hbA := (hb.1 ε hε).2.2
      have hbG := hb.2.2.2
      simp only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, ← inv_pow] at hbA hbG
      have hm := integral_mono_ae hH.integrable_sq
        (((hAi ε hε).integrable_sq.add hGi.integrable_sq).const_mul 2) hle
      simp only [Pi.add_apply] at hm
      rw [integral_const_mul, integral_add (hAi ε hε).integrable_sq hGi.integrable_sq] at hm
      nlinarith only [hm, hbA, hbG]
    refine hdom.trans (hCS.trans ?_)
    simp only [sq_abs]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _)
  have ht : Tendsto (fun ε : {a : ℝ // 0 < a} =>
      Real.sqrt (∫ ω, (A ε ω - G ω) ^ 2 ∂P) *
        Real.sqrt (4 * (C * Real.exp (2 ^ 2 * |x| / 2))))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
    simpa only [Real.sqrt_zero, zero_mul] using hlim.2.2.2.sqrt.mul_const
      (Real.sqrt (4 * (C * Real.exp (2 ^ 2 * |x| / 2))))
  have hsmall : ∀ᶠ ε : {a : ℝ // 0 < a} in comap Subtype.val (𝓝[>] (0 : ℝ)), ε.1 ≤ 1 := by
    have ht : Tendsto (Subtype.val : {a : ℝ // 0 < a} → ℝ)
        (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono (fun _ h => h.le)
  exact squeeze_zero' (Eventually.of_forall fun ε => integral_nonneg fun ω => abs_nonneg _)
    (hsmall.mono fun ε hε => hestimate ε hε) ht


/-- On each fixed compact set the expected absolute logarithms and their
expected absolute difference have a common bound, uniform in `0 < ε ≤ 1`;
[BI-6.1]. The constant is chosen before the scale and start, and depends
only on `φ,T,K`. K15A's second moments and inverse second moments prove the
bound used for spatial dominated convergence. -/
theorem coupledPartition_log_local_bound_provider
    (φ : GaussianAnalysis.RealMollifier) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (K : Set ℝ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type u) (ι : Type v) [MeasurableSpace Ω] [Encodable ι]
        (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
        (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
        (s : ℝ) (ν : StandardWienerLaw) (Z : GreensCDRP.NormalizedGreenField Ω),
        GreensCDRP.IsNormalizedGreenField P S.W Z →
      ∀ (ε : {a : ℝ // 0 < a}), ε.1 ≤ 1 → ∀ x ∈ K,
      (∀ᵐ ω ∂P,
        ω ∈ polymerDomain S b φ ε s T ν x ∧
        0 < GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0)) ∧
        GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0)) < ⊤) ∧
      Integrable (fun ω => |Real.log
        (mollifiedPartition S b φ ε s T ν x ω).toReal|) P ∧
      Integrable (fun ω => |Real.log
        (GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal|) P ∧
      Integrable (fun ω => |Real.log
        (mollifiedPartition S b φ ε s T ν x ω).toReal -
          Real.log (GreensCDRP.superposition (Z ω) 1 s (s + T) x
            (lt_add_of_pos_right s hT)
            (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal|) P ∧
      (∫ ω, |Real.log (mollifiedPartition S b φ ε s T ν x ω).toReal| ∂P) ≤ C ∧
      (∫ ω, |Real.log (GreensCDRP.superposition (Z ω) 1 s (s + T) x
        (lt_add_of_pos_right s hT)
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal| ∂P) ≤ C ∧
      (∫ ω, |Real.log (mollifiedPartition S b φ ε s T ν x ω).toReal -
        Real.log (GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal| ∂P) ≤ C :=
  by
  obtain ⟨C₂, hC₂, hsecond⟩ := coupledPartition_uniform_second_moments_provider T hT
  obtain ⟨Ci, hCi, hinverse⟩ := coupledPartition_uniform_inverse_moments_provider φ T hT 2 (by norm_num)
  obtain ⟨M, hM⟩ := hK.bddAbove_image continuous_abs.continuousOn
  let D := 1 + (C₂ + Ci) * Real.exp (2 * M)
  refine ⟨2 * D, by dsimp only [D]; positivity, ?_⟩
  intro Ω ι _ _ P _ _ S b s ν Z hZ ε hε x hx
  have hs := hsecond Ω ι P S b φ s ν Z hZ x
  have hi := hinverse Ω ι P S b s ν Z hZ x
  have hl := mollifiedPartition_log_tendsto_L1_provider P S b φ s T hT ν Z hZ x
  have he : Real.exp (2 * |x|) ≤ Real.exp (2 * M) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM (mem_image_of_mem _ hx)) (by norm_num))
  -- Positive and inverse second moments dominate each absolute logarithm.
  have habs {F : Ω → ℝ} (hp : ∀ᵐ ω ∂P, 0 < F ω)
      (hl : Integrable (fun ω => Real.log (F ω)) P)
      (h₂ : Integrable (fun ω => F ω ^ 2) P)
      (h₂b : (∫ ω, F ω ^ 2 ∂P) ≤ C₂ * Real.exp (2 * |x|))
      (hi : Integrable (fun ω => F ω ^ (-2 : ℝ)) P)
      (hib : (∫ ω, F ω ^ (-2 : ℝ) ∂P) ≤ Ci * Real.exp (2 ^ 2 * |x| / 2)) :
      (∫ ω, |Real.log (F ω)| ∂P) ≤ D := by
    have hinv : Integrable (fun ω => (F ω)⁻¹ ^ 2) P := by
      simpa only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, ← inv_pow] using hi
    have hpoint : ∀ᵐ ω ∂P, |Real.log (F ω)| ≤ 1 + (F ω ^ 2 + (F ω)⁻¹ ^ 2) := by
      filter_upwards [hp] with ω hω
      have hlog := abs_log_le_self_add_inv hω
      nlinarith only [hlog, sq_nonneg (F ω - 1), sq_nonneg ((F ω)⁻¹ - 1)]
    have hm := integral_mono_ae hl.abs ((integrable_const 1).add (h₂.add hinv)) hpoint
    simp only [Pi.add_apply] at hm
    rw [integral_add (integrable_const 1)
      (show Integrable (fun ω => F ω ^ 2 + (F ω)⁻¹ ^ 2) P from h₂.add hinv), integral_const,
      integral_add h₂ hinv, probReal_univ, one_smul] at hm
    have hib' : (∫ ω, (F ω)⁻¹ ^ 2 ∂P) ≤ Ci * Real.exp (2 * |x|) := by
      simpa only [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, ← inv_pow,
        show (2 : ℝ) ^ 2 = 4 by norm_num, show ∀ r : ℝ, 4 * r / 2 = 2 * r by intro r; ring] using hib
    have he' := mul_le_mul_of_nonneg_left he (add_pos hC₂ hCi).le
    dsimp only [D]
    nlinarith only [hm, h₂b, hib', he']
  have ha := habs ((hl.1 ε hε).1.mono (fun ω h => ENNReal.toReal_pos h.1.ne' h.2.ne))
    (hl.1 ε hε).2.1 (hs.1 ε hε).2.2.1 (hs.1 ε hε).2.2.2
    (hi.1 ε hε).2.1 (hi.1 ε hε).2.2
  have hg := habs (hl.2.1.mono (fun ω h => ENNReal.toReal_pos h.1.ne' h.2.ne))
    hl.2.2.1 hs.2.2.2.1 hs.2.2.2.2 hi.2.2.1 hi.2.2.2
  have hd : (∫ ω, |Real.log (mollifiedPartition S b φ ε s T ν x ω).toReal -
      Real.log (GreensCDRP.superposition (Z ω) 1 s (s + T) x
        (lt_add_of_pos_right s hT)
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal| ∂P) ≤ 2 * D := by
    have hm := integral_mono_ae (hl.1 ε hε).2.2
      (((hl.1 ε hε).2.1.abs).add hl.2.2.1.abs)
      (ae_of_all _ fun ω => abs_sub _ _)
    simp only [Pi.add_apply] at hm
    rw [integral_add (hl.1 ε hε).2.1.abs hl.2.2.1.abs] at hm
    linarith only [hm, ha, hg]
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  exact ⟨by filter_upwards [(hl.1 ε hε).1, hl.2.1] with ω ha hg; exact ⟨ha, hg⟩,
    (hl.1 ε hε).2.1.abs, hl.2.2.1.abs, (hl.1 ε hε).2.2,
    ha.trans (by linarith only [hD]), hg.trans (by linarith only [hD]), hd⟩


/-- The limiting partition has a measurable positive continuous version
with the full spatial integral characterization on one probability-one
event; [BI-2.2], [BI-6.1]. This is the positive-profile form of the installed
K1 continuous superposition theorem. No logarithm or selected physical
partition is defined on an exceptional set. -/
theorem exists_positive_brownianSuperposition_version_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (s : ℝ) (T : ℝ≥0) (hT : (0 : ℝ) < T)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z) :
    ∃ U : Ω → PositiveProfile, Measurable U ∧
      ∀ᵐ ω ∂P, IsBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s (s + T)
        (lt_add_of_pos_right s hT) (U ω).1 := by
  exact exists_positive_brownian_superposition_version P S Z hZ 0 s (s + T)
    (lt_add_of_pos_right s hT)

/-- For any measurable positive continuous versions of the coupled
partitions, `Yε = -∫ f' log Zε` converges to `Yf = -∫ f' log Z` in L¹;
[BI-6.1]. The version premises only identify the source objects. K3 and
`exists_positive_brownianSuperposition_version` supply them, and continuity
makes any such versions a.e. equal as profiles. Integrability of the
pairings and of every displayed spatial and probability integrand is a
conclusion. K16A uses this with the versions from finite-scale Stein. -/
theorem slopePairing_tendsto_L1_provider
    {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (s : ℝ) (T : ℝ≥0)
    (hT : (0 : ℝ) < T) (ν : StandardWienerLaw)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (Uε : {a : ℝ // 0 < a} → Ω → PositiveProfile) (U : Ω → PositiveProfile)
    (hUε : ∀ ε : {a : ℝ // 0 < a}, ε.1 ≤ 1 →
      IsMollifiedPartitionVersion P S b φ ε s T ν (Uε ε))
    (hU : Measurable U ∧ ∀ᵐ ω ∂P,
      IsBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s (s + T)
        (lt_add_of_pos_right s hT) (U ω).1)
    (f : SpatialTestFunction) :
    (∀ ε : {a : ℝ // 0 < a}, ε.1 ≤ 1 →
      (∀ ω, Integrable (fun x => deriv f.1 x * Real.log ((Uε ε ω).1 x))) ∧
      Integrable (fun ω => slopePairing f (Uε ε ω)) P ∧
      Integrable (fun q : ℝ × Ω => deriv f.1 q.1 *
        Real.log ((Uε ε q.2).1 q.1)) ((volume : Measure ℝ).prod P) ∧
      Integrable (fun q : ℝ × Ω => |deriv f.1 q.1| *
        |Real.log ((Uε ε q.2).1 q.1) - Real.log ((U q.2).1 q.1)|)
          ((volume : Measure ℝ).prod P) ∧
      Integrable (fun ω => |slopePairing f (Uε ε ω) - slopePairing f (U ω)|) P) ∧
    (∀ ω, Integrable (fun x => deriv f.1 x * Real.log ((U ω).1 x))) ∧
    Integrable (fun q : ℝ × Ω => deriv f.1 q.1 * Real.log ((U q.2).1 q.1))
      ((volume : Measure ℝ).prod P) ∧
    Integrable (fun ω => slopePairing f (U ω)) P ∧
    Tendsto (fun ε : {a : ℝ // 0 < a} =>
      ∫ ω, |slopePairing f (Uε ε ω) - slopePairing f (U ω)| ∂P)
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 0) := by
  classical
  let K := tsupport (deriv f.1)
  obtain ⟨C, hC, hbound⟩ := coupledPartition_log_local_bound_provider φ T hT K f.2.2.deriv
  let A (ε : {a : ℝ // 0 < a}) (x : ℝ) (ω : Ω) :=
    Real.log ((Uε ε ω).1 x)
  let G (x : ℝ) (ω : Ω) := Real.log ((U ω).1 x)
  let l := comap (Subtype.val : {a : ℝ // 0 < a} → ℝ) (𝓝[>] (0 : ℝ))
  -- The supplied versions identify the physical partitions section by section.
  have heA (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1) (x : ℝ) :
      A ε x =ᵐ[P] fun ω => Real.log (mollifiedPartition S b φ ε s T ν x ω).toReal := by
    filter_upwards [(hUε ε hε).2 x] with ω hω
    exact congrArg Real.log hω.2
  have heG (x : ℝ) : G x =ᵐ[P] fun ω =>
      Real.log (GreensCDRP.superposition (Z ω) 1 s (s + T) x
        (lt_add_of_pos_right s hT)
        (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal := by
    have hr := (coupledPartition_uniform_second_moments_provider T hT)
    obtain ⟨_, _, hb⟩ := hr
    filter_upwards [hU.2, (hb Ω ι P S b φ s ν Z hZ x).2.1] with ω hu hz
    have he : (U ω).1 x =
        (GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s hT)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal :=
      (hu.2 x).trans hz.2.2.2.symm
    exact congrArg Real.log he
  have heD (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1) (x : ℝ) :
      (fun ω => |A ε x ω - G x ω|) =ᵐ[P] fun ω =>
        |Real.log (mollifiedPartition S b φ ε s T ν x ω).toReal -
          Real.log (GreensCDRP.superposition (Z ω) 1 s (s + T) x
            (lt_add_of_pos_right s hT)
            (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal| := by
    filter_upwards [heA ε hε x, heG x] with ω ha hg
    rw [ha, hg]
  have ha (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1) (x : ℝ) : Integrable (A ε x) P :=
    ((mollifiedPartition_log_tendsto_L1_provider P S b φ s T hT ν Z hZ x).1 ε hε).2.1.congr
      (heA ε hε x).symm
  have hg (x : ℝ) : Integrable (G x) P :=
    (mollifiedPartition_log_tendsto_L1_provider P S b φ s T hT ν Z hZ x).2.2.1.congr (heG x).symm
  have hbA (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1) (x : ℝ) (hx : x ∈ K) :
      (∫ ω, |A ε x ω| ∂P) ≤ C := by
    have he := integral_congr_ae ((heA ε hε x).fun_comp abs)
    simp only [Function.comp_apply] at he
    rw [he]
    exact (hbound Ω ι P S b s ν Z hZ ε hε x hx).2.2.2.2.1
  have hbG (x : ℝ) (hx : x ∈ K) : (∫ ω, |G x ω| ∂P) ≤ C := by
    have he := integral_congr_ae ((heG x).fun_comp abs)
    simp only [Function.comp_apply] at he
    rw [he]
    exact (hbound Ω ι P S b s ν Z hZ ⟨1, zero_lt_one⟩ le_rfl x hx).2.2.2.2.2.1
  -- Fubini applies to each version and to the absolute difference integrand.
  have hipA (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1) :=
    integrable_deriv_mul_log_profile P f (Uε ε) (hUε ε hε).1 C
      (fun x hx => ⟨ha ε hε x, hbA ε hε x hx⟩)
  have hipG := integrable_deriv_mul_log_profile P f U hU.1 C
    (fun x hx => ⟨hg x, hbG x hx⟩)
  let D (ε : {a : ℝ // 0 < a}) (q : ℝ × Ω) :=
    |deriv f.1 q.1| * |A ε q.1 q.2 - G q.1 q.2|
  have hipD (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1) : Integrable (D ε) (volume.prod P) := by
    have h := ((hipA ε hε).sub hipG).abs
    convert h using 1
    funext q
    simp only [D, A, G, Pi.sub_apply, ← mul_sub, abs_mul]
  have hipairA (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1) :
      Integrable (fun ω => slopePairing f (Uε ε ω)) P :=
    (hipA ε hε).integral_prod_right.neg
  have hipairG : Integrable (fun ω => slopePairing f (U ω)) P := hipG.integral_prod_right.neg
  refine ⟨fun ε hε => ⟨fun ω => slopePairing_integrable_provider f _, hipairA ε hε,
      hipA ε hε, hipD ε hε, ((hipairA ε hε).sub hipairG).abs⟩,
    fun ω => slopePairing_integrable_provider f _, hipG, hipairG, ?_⟩
  have hsmall : ∀ᶠ ε : {a : ℝ // 0 < a} in l, ε.1 ≤ 1 := by
    have ht : Tendsto (Subtype.val : {a : ℝ // 0 < a} → ℝ) l (𝓝 0) :=
      tendsto_comap.mono_right nhdsWithin_le_nhds
    exact (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono (fun _ h => h.le)
  let H (ε : {a : ℝ // 0 < a}) (x : ℝ) := ∫ ω, D ε (x, ω) ∂P
  have md (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1) : Measurable (D ε) :=
    (continuous_abs.measurable.comp ((f.2.1.continuous_deriv (by simp)).measurable.comp measurable_fst)).mul
      (continuous_abs.measurable.comp ((measurable_log_profile (Uε ε) (hUε ε hε).1).sub (measurable_log_profile U hU.1)))
  have hbD (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1) (x : ℝ) :
      ‖H ε x‖ ≤ |deriv f.1 x| * C := by
    have hn : 0 ≤ H ε x := integral_nonneg (fun ω => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    by_cases hx : x ∈ K
    · have hb := (hbound Ω ι P S b s ν Z hZ ε hε x hx).2.2.2.2.2.2
      change (∫ ω, |deriv f.1 x| * |A ε x ω - G x ω| ∂P) ≤ _
      rw [integral_const_mul, integral_congr_ae (heD ε hε x)]
      exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    · have hz := image_eq_zero_of_notMem_tsupport hx
      simp only [H, D, hz, abs_zero, zero_mul, integral_zero, le_refl]
  -- Pointwise logarithm convergence passes to the spatial integral by domination.
  have htH (x : ℝ) : Tendsto (fun ε => H ε x) l (𝓝 0) := by
    have ht := (mollifiedPartition_log_tendsto_L1_provider P S b φ s T hT ν Z hZ x).2.2.2
    have he : (fun ε => H ε x) =ᶠ[l] fun ε => |deriv f.1 x| *
        ∫ ω, |Real.log (mollifiedPartition S b φ ε s T ν x ω).toReal -
          Real.log (GreensCDRP.superposition (Z ω) 1 s (s + T) x
            (lt_add_of_pos_right s hT)
            (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0))).toReal| ∂P := by
      filter_upwards [hsmall] with ε hε
      change (∫ ω, |deriv f.1 x| * |A ε x ω - G x ω| ∂P) = _
      rw [integral_const_mul, integral_congr_ae (heD ε hε x)]
    exact (tendsto_congr' he).mpr (by simpa only [mul_zero] using ht.const_mul |deriv f.1 x|)
  have hdint : Integrable (fun x => |deriv f.1 x| * C) :=
    ((f.2.1.continuous_deriv (by simp)).integrable_of_hasCompactSupport f.2.2.deriv).abs.mul_const C
  have htspace : Tendsto (fun ε => ∫ x, H ε x) l (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (fun x => |deriv f.1 x| * C)
        (hsmall.mono fun ε hε => (md ε hε).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
        (hsmall.mono fun ε hε => ae_of_all _ fun x => hbD ε hε x)
        hdint (ae_of_all _ htH)
  have hestimate (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1) :
      (∫ ω, |slopePairing f (Uε ε ω) - slopePairing f (U ω)| ∂P) ≤ ∫ x, H ε x := by
    have hpoint (ω : Ω) : |slopePairing f (Uε ε ω) - slopePairing f (U ω)| ≤
        ∫ x, D ε (x, ω) := by
      rw [slopePairing, slopePairing]
      have he : -(∫ x, deriv f.1 x * Real.log ((Uε ε ω).1 x)) -
          -(∫ x, deriv f.1 x * Real.log ((U ω).1 x)) =
          -(∫ x, deriv f.1 x * (A ε x ω - G x ω)) := by
        simp only [A, G, mul_sub]
        rw [integral_sub (slopePairing_integrable_provider f (Uε ε ω))
          (slopePairing_integrable_provider f (U ω))]
        ring
      rw [he, abs_neg]
      simpa only [Real.norm_eq_abs, abs_mul] using
        norm_integral_le_integral_norm (fun x => deriv f.1 x * (A ε x ω - G x ω))
    have hm := integral_mono_ae (((hipairA ε hε).sub hipairG).abs)
      (hipD ε hε).integral_prod_right (ae_of_all _ hpoint)
    exact hm.trans_eq (integral_integral_swap (hipD ε hε)).symm
  exact squeeze_zero' (Eventually.of_forall fun ε => integral_nonneg fun ω => abs_nonneg _)
    (hsmall.mono fun ε hε => hestimate ε hε) htspace


end KPZInvariance

end
