module

public import KPZHorizon.Frozen.ZhangModel.OneLevelNoise

public import KPZHorizon.Zhang.ModelAux
public import KPZHorizon.Zhang.BurkeAux

@[expose] public section

/-!
# Zhang's one-level model

Providers for Z, `eq:reference`, `eq:Z`, and `eq:mollification`, using
the actual path-integral domain and the printed normalization.
-/

open MeasureTheory ProbabilityTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

/-- The primitive used by the pairing kernel is exactly the printed convolution;
Z, `eq:mollification`. -/
theorem psi_properties_provider (φ : RealMollifier) (ε : PositiveReal) :
    (∀ r : ℝ, IntervalIntegrable (φ.rescale ε) volume 0 r) ∧
    (∀ r : ℝ, Integrable (fun z => theta φ ε (r - z) * φ.rescale ε z)) ∧
    (∀ r : ℝ, psi φ ε r = ∫ z, theta φ ε (r - z) * φ.rescale ε z) ∧
    Function.Odd (theta φ ε) ∧ Function.Odd (psi φ ε) ∧
    (∀ r : ℝ, |psi φ ε r| ≤ 1 / 2) ∧ psi φ ε 0 = 0 ∧
    (∀ r : ℝ, 2 * φ.radius * ε.val < |r| →
      psi φ ε r = (1 / 2) * SignType.sign r) := by
  -- The even probability mollifier has an odd primitive.
  obtain ⟨hs, he, hn, _, hi, hm⟩ := φ.rescale_properties_provider ε
  have htheta := even_probability_primitive hs he hn hi hm
  -- The primitive convolution is the primitive of the autocorrelation.
  have hpsi := φ.covariancePrimitive_properties_provider ε
  have heq := psi_eq_covariancePrimitive_provider φ ε
  refine ⟨htheta.1, psi_integrable_provider φ ε, fun _ => rfl,
    htheta.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [heq]
    exact hpsi.2.2.1
  · rw [heq]
    exact hpsi.2.2.2.2.1
  · rw [heq]
    exact intervalIntegral.integral_same
  · intro r hr
    obtain ⟨hcs, hce, hcn, hct, hci, hcm, _⟩ := φ.covariance_properties_provider ε
    rw [heq]
    exact primitive_eq_half_sign_of_support hcs hce hcn hci hcm
      (mul_nonneg (mul_nonneg (by norm_num) φ.radius_pos.le) ε.property.le) hct r hr

/-- The one-level first-jump representation retains the factor `β⁻¹` against
the Poisson reference law; Z, `eq:reference`, `eq:Z`. -/
theorem first_jump_formula_provider {β : PositiveReal} {φ : RealMollifier} (M : Model β φ.toFun) (ε : ℝ≥0) (x : ℝ) :
    IntegrableOn (fun t => Real.exp (β.val *
      (environment M ε 1 (x + t) + environment M ε 0 (x + t) -
        environment M ε 0 x - t))) (Ioi 0) ∧
    Z M ε x 0 = ∫ t in Ioi 0, Real.exp (β.val *
      (environment M ε 1 (x + t) + environment M ε 0 (x + t) -
        environment M ε 0 x - t)) := by
  let w : ℝ → ℝ := fun t => Real.exp (β.val * hamiltonian (environment M ε) x 0 t)
  let d : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (β.val * Real.exp (-β.val * t))
  have hd : Measurable d := by fun_prop
  have hdtop : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), d t < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  -- The domain supplies integrability against the exponential first-jump law.
  have hw := (partition_pos_provider M ε x 0 fullCutoff (zeroTilt β)).1
  have hw' : Integrable w ((volume.restrict (Ioi (0 : ℝ))).withDensity d) := by
    have hweight : weight β (environment M ε) x 0 fullCutoff (zeroTilt β) = w := by
      funext t
      simp [PathLaws.StationaryOneLevel.weight, zeroTilt, fullCutoff, w]
    rw [hweight] at hw
    exact hw
  -- Multiplying by the reference density and β⁻¹ cancels the Poisson rate.
  have hcancel (t : ℝ) : β.val⁻¹ * (w t * (d t).toReal) =
      Real.exp (β.val * (environment M ε 1 (x + t) +
        environment M ε 0 (x + t) - environment M ε 0 x - t)) := by
    dsimp only [d]
    rw [ENNReal.toReal_ofReal (mul_nonneg β.property.le (Real.exp_nonneg _))]
    simp only [w, hamiltonian, ↓reduceIte]
    calc
      _ = Real.exp (β.val * (environment M ε 1 (x + t) +
          (environment M ε 0 (x + t) - environment M ε 0 x))) *
          Real.exp (-β.val * t) := by field_simp [β.property.ne']
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hwi := ((integrable_withDensity_iff hd hdtop).mp hw').const_mul β.val⁻¹
  refine ⟨by simpa only [IntegrableOn, hcancel] using hwi, ?_⟩
  have hz : Z M ε x 0 = β.val⁻¹ *
      ∫ t, w t ∂((volume.restrict (Ioi (0 : ℝ))).withDensity d) := by
    simp [Z, partition, normalization, reference, PathLaws.StationaryOneLevel.weight,
      fullCutoff, zeroTilt, w, d]
  rw [hz]
  rw [integral_withDensity_eq_integral_toReal_smul hd hdtop, ← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by simpa only [smul_eq_mul, mul_comm (d t).toReal] using hcancel t

/-- The pinned pathwise convolution is the primitive of the mollified noise,
as in the printed definition; Z, `eq:mollification`, R, `Beps_path`. -/
theorem mollification_pathwise_provider {β : PositiveReal} {φ : RealMollifier} (M : Model β φ.toFun) (ε : PositiveReal)
    (i : Fin 2) (t : ℝ) :
    IntervalIntegrable (noise M ε i) volume 0 t ∧
      environment M ⟨ε.val, ε.property.le⟩ i t = ∫ s in 0..t, noise M ε i s := by
  have hφ : is_mollifier φ.toFun :=
    ⟨φ.smooth, φ.even, isCompact_Icc.of_isClosed_subset isClosed_closure φ.support_subset, φ.nonneg,
      φ.integrable, φ.integral_eq_one⟩
  have hc := continuous_mollification_provider φ.toFun hφ ε
  -- The compact convolution gives a continuous noise and the path derivative.
  have hn : Continuous (noise M ε i) := by
    have h := (continuous_apply i).comp
      (hc.2.2.1.comp ((continuous_const (y := fun j => originalPath M j)).prodMk continuous_id))
    change Continuous (fun s => ∫ z, slopeIntegrand φ.toFun ε M.val i s z) at h
    exact h
  have hd (s : ℝ) : HasDerivAt
      (fun u => environment M ⟨ε.val, ε.property.le⟩ i u) (noise M ε i s) s := by
    simp only [environment, ε.property.ne', ↓reduceDIte, mollifiedEnvironment]
    have h := hc.2.2.2 (fun j => originalPath M j) i s
    change HasDerivAt (fun u => ∫ r, smoothingIntegrand φ.toFun ε M.val i u r)
      (noise M ε i s) s at h
    exact h
  have hz : environment M ⟨ε.val, ε.property.le⟩ i 0 = 0 := by
    simp only [environment, ε.property.ne', ↓reduceDIte, mollifiedEnvironment,
      smoothingIntegrand, zero_sub, sub_self, mul_zero, integral_zero]
  -- Integrate the derivative and use the pinning at zero.
  have hi : IntervalIntegrable (noise M ε i) volume 0 t := hn.intervalIntegrable 0 t
  refine ⟨hi, ?_⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi
  rw [hz, sub_zero] at hFTC
  exact hFTC.symm

/-- Compact-uniform tails of every positive power of the Gibbs weight;
R, `D_grow`, `int_uc`. The constants are path dependent. -/
theorem compact_uniform_tails_provider {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P) :
    ∀ᵐ M ∂P, ∀ K : Set ℝ, IsCompact K → ∀ q : ℝ, 0 < q →
      (∀ (ε : ℝ≥0) (x : ℝ), ε.val < 1 → x ∈ K →
        Integrable (fun γ => Real.exp (q * β.val *
          hamiltonian (environment M ε) x 0 γ)) (reference β 0)) ∧
      ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 < R ∧
        ∀ (ε : ℝ≥0) (x : ℝ), ε.val < 1 → x ∈ K →
          (∫ γ in Ioi R, Real.exp (q * β.val *
            hamiltonian (environment M ε) x 0 γ) ∂reference β 0) < δ := by
  have _ := hind
  -- Brownian polynomial envelopes hold on one event for all parameters.
  filter_upwards [(polynomial_envelope_tail_provider P hB).1] with M hM
  intro K hK q hq
  let Mpoly : PolynomialModel β φ.toFun := ⟨M, hM⟩
  obtain ⟨C, hC, hb⟩ := hamiltonian_bounded_scale_bound Mpoly K hK 1
  let A := q * β.val * C
  let g : ℝ → ℝ := fun t => Real.exp (A * (1 + |t| ^ (3 / 4 : ℝ)))
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg hq.le β.property.le) hC.le
  have hg : Integrable g (reference β 0) := integrable_reference_exp_sublinear β A hA
  -- The same integrable majorant works for every start and small scale.
  have hbound (ε : ℝ≥0) (x : ℝ) (hε : ε.val < 1) (hx : x ∈ K) (t : ℝ) :
      Real.exp (q * β.val * hamiltonian (environment M ε) x 0 t) ≤ g t := by
    apply Real.exp_le_exp.mpr
    have h := (le_abs_self (hamiltonian (environment M ε) x 0 t)).trans (hb ε x t hε.le hx)
    exact (mul_le_mul_of_nonneg_left h (mul_nonneg hq.le β.property.le)).trans_eq (by ring)
  have hi (ε : ℝ≥0) (x : ℝ) (hε : ε.val < 1) (hx : x ∈ K) :
      Integrable (fun t => Real.exp (q * β.val * hamiltonian (environment M ε) x 0 t))
        (reference β 0) := by
    have hc : Continuous (hamiltonian (environment M ε) x 0) := by
      change Continuous (fun t => environment M ε 1 (x + t) +
        (environment M ε 0 (x + t) - environment M ε 0 x))
      exact ((continuous_environment M ε 1).comp (continuous_const.add continuous_id)).add
        (((continuous_environment M ε 0).comp (continuous_const.add continuous_id)).sub continuous_const)
    exact hg.mono' (Real.continuous_exp.comp (hc.const_mul _)).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact hbound ε x hε hx t)
  refine ⟨hi, fun δ hδ => ?_⟩
  -- Tails of that one integrable majorant vanish.
  have ht : Tendsto (fun R : ℝ => ∫ t in Ioi R, g t ∂reference β 0) atTop (𝓝 0) :=
    tendsto_integral_Ioi_zero tendsto_id
  have he : ∀ᶠ R : ℝ in atTop, (∫ t in Ioi R, g t ∂reference β 0) < δ :=
    ht.eventually (gt_mem_nhds hδ)
  obtain ⟨R, hR, htail⟩ := (eventually_gt_atTop 0 |>.and he).exists
  refine ⟨R, hR, fun ε x hε hx => ?_⟩
  exact (integral_mono_ae (hi ε x hε hx).integrableOn hg.integrableOn
    (Eventually.of_forall (hbound ε x hε hx))).trans_lt htail

/-- The uniform weight convergence in R, `wt_L1` (`int_uc`). -/
theorem weights_converge_provider {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P) :
    ∀ᵐ M ∂P, ∀ K : Set ℝ, IsCompact K → ∀ q : ℝ, 0 < q →
      (∀ (ε : PositiveReal) (x : ℝ), x ∈ K →
        Integrable (fun γ => |Real.exp (q * β.val *
          hamiltonian (environment M ⟨ε.val, ε.property.le⟩) x 0 γ) -
          Real.exp (q * β.val * hamiltonian (environment M 0) x 0 γ)|)
          (reference β 0)) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ∀ (hε : 0 < ε) (x : ℝ), x ∈ K →
          (∫ γ, |Real.exp (q * β.val *
            hamiltonian (environment M ⟨ε, hε.le⟩) x 0 γ) -
            Real.exp (q * β.val * hamiltonian (environment M 0) x 0 γ)|
            ∂reference β 0) < δ := by
  have _ := hind
  have hzero : ∀ᵐ M ∂P, ∀ i : Fin 2, M.val i 0 = 0 :=
    ae_all_iff.mpr fun i => (hB i).aemeasurable_and_zero_provider.2
  -- One common event provides the polynomial envelope and pinning.
  filter_upwards [(polynomial_envelope_tail_provider P hB).1, hzero] with M hM hz
  intro K hK q hq
  let Mpoly : PolynomialModel β φ.toFun := ⟨M, hM⟩
  refine ⟨fun ε x _ => ?_, fun δ hδ => ?_⟩
  · exact ((integrable_hamiltonian_weight Mpoly ⟨ε.val, ε.property.le⟩ x q hq).sub
      (integrable_hamiltonian_weight Mpoly 0 x q hq)).abs
  · -- Domination and the compactly supported convolution give joint L¹ continuity.
    have he : ∀ᶠ ε : ℝ≥0 in 𝓝 0, ∀ x ∈ K,
        (∫ γ, |Real.exp (q * β.val * hamiltonian (environment M ε) x 0 γ) -
          Real.exp (q * β.val * hamiltonian (environment M 0) x 0 γ)|
          ∂reference β 0) < δ := by
      apply hK.eventually_forall_of_forall_eventually
      intro x _
      have hc := (continuousAt_weight_difference_integral Mpoly hz q hq x).2
      have ht0 : Tendsto (fun z : ℝ≥0 × ℝ => ∫ γ,
          |Real.exp (q * β.val * hamiltonian (environment M z.1) z.2 0 γ) -
            Real.exp (q * β.val * hamiltonian (environment M 0) z.2 0 γ)|
          ∂reference β 0) (𝓝 (0, x)) (𝓝 0) := by
        simpa only [sub_self, abs_zero, integral_zero] using hc.tendsto
      exact ht0.eventually (gt_mem_nhds hδ)
    -- Restrict the scale to the printed positive real convention.
    have ht : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.toNNReal_zero] using
        (continuous_real_toNNReal.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually he] with ε hε
    intro hεpos x hx
    have heq : Real.toNNReal ε = ⟨ε, hεpos.le⟩ := Real.toNNReal_of_nonneg hεpos.le
    simpa only [heq] using hε x hx

/-- Partition functions converge locally uniformly and have a positive compact
minimum, for both starting levels; R, `conv_Z`, Z, `eq:top`. -/
theorem partition_converges_provider {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P) :
    ∀ᵐ M ∂P, ∀ k : Fin 2, Continuous (fun x => Z M 0 x k) ∧
      ∀ K : Set ℝ, IsCompact K →
        (∀ δ : ℝ, 0 < δ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
          ∀ (hε : 0 < ε) (x : ℝ), x ∈ K →
            |Z M ⟨ε, hε.le⟩ x k - Z M 0 x k| < δ) ∧
        ∃ εK c : ℝ, 0 < εK ∧ 0 < c ∧
          ∀ (ε : ℝ≥0) (x : ℝ), ε.val ≤ εK → x ∈ K → c ≤ Z M ε x k := by
  have _ := hind
  have hzero : ∀ᵐ M ∂P, ∀ i : Fin 2, M.val i 0 = 0 :=
    ae_all_iff.mpr fun i => (hB i).aemeasurable_and_zero_provider.2
  filter_upwards [(polynomial_envelope_tail_provider P hB).1, hzero] with M hM hz
  intro k
  let Mpoly : PolynomialModel β φ.toFun := ⟨M, hM⟩
  -- The same truncated domination proves continuity in scale and start.
  have hc := jointly_continuous_Z Mpoly hz k
  have hc0 : Continuous (fun x => Z M 0 x k) := hc.comp (continuous_const.prodMk continuous_id)
  refine ⟨hc0, fun K hK => ?_⟩
  have hunif (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ ε : ℝ≥0 in 𝓝 0,
      ∀ x ∈ K, |Z M ε x k - Z M 0 x k| < δ := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    have hdiff := (hc.sub (hc0.comp continuous_snd)).abs.continuousAt (x := ((0 : ℝ≥0), x))
    have ht : Tendsto (fun z : ℝ≥0 × ℝ => |Z M z.1 z.2 k - Z M 0 z.2 k|)
        (𝓝 (0, x)) (𝓝 0) := by
      simpa only [Mpoly, Pi.sub_apply, Function.comp_def, Prod.fst, Prod.snd,
        sub_self, abs_zero] using hdiff.tendsto
    exact ht.eventually (gt_mem_nhds hδ)
  refine ⟨fun δ hδ => ?_, ?_⟩
  · have ht : Tendsto Real.toNNReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.toNNReal_zero] using
        (continuous_real_toNNReal.tendsto 0).mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually (hunif δ hδ)] with ε hε
    intro hεpos x hx
    have heq : Real.toNNReal ε = ⟨ε, hεpos.le⟩ := Real.toNNReal_of_nonneg hεpos.le
    simpa only [heq] using hε x hx
  · -- A positive minimum at scale zero persists by uniform convergence.
    rcases K.eq_empty_or_nonempty with hKempty | hKne
    · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun ε x _ hx => ?_⟩
      exact (hKempty ▸ hx).elim
    · obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hKne hc0.continuousOn
      have hpos : 0 < Z M 0 x₀ k := (partition_pos_provider M 0 x₀ k fullCutoff (zeroTilt β)).2
      obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp (hunif (Z M 0 x₀ k / 2) (half_pos hpos))
      refine ⟨η / 2, Z M 0 x₀ k / 2, half_pos hη, half_pos hpos, fun ε x hε hx => ?_⟩
      have hεball : ε ∈ Metric.ball 0 η := by
        change dist ε 0 < η
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero]
        exact (abs_le.mpr ⟨by linarith only [ε.property], le_rfl⟩).trans_lt
          (hε.trans_lt (half_lt_self hη))
      have hl := (abs_lt.mp (hball hεball x hx)).1
      have hm : Z M 0 x₀ k ≤ Z M 0 x k := hmin hx
      linarith only [hl, hm]

/-- Locally uniform total variation, using the paper's full `L¹` convention;
R, `Q_uc`, Z, `eq:quenched-TV-convergence`. -/
theorem endpoint_tv_converges_provider {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P) :
    ∀ᵐ M ∂P, ∀ (k : Fin 2) (K : Set ℝ), IsCompact K →
      (∀ (ε : ℝ≥0) (x : ℝ), x ∈ K →
        Integrable (fun γ => |density M ε x k fullCutoff (zeroTilt β) γ -
          density M 0 x k fullCutoff (zeroTilt β) γ|) (reference β k)) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ ε : ℝ in 𝓝[>] 0,
        ∀ (hε : 0 < ε) (x : ℝ), x ∈ K →
          (∫ γ, |density M ⟨ε, hε.le⟩ x k fullCutoff (zeroTilt β) γ -
            density M 0 x k fullCutoff (zeroTilt β) γ| ∂reference β k) < δ := by
  filter_upwards [partition_converges_provider P hB hind, weights_converge_provider P hB hind]
    with M hZ hW
  intro k K hK
  refine ⟨fun ε x _ => ?_, fun δ hδ => ?_⟩
  · exact (((truncatedQ_probability_provider M ε x k fullCutoff (zeroTilt β)).1).sub
      (truncatedQ_probability_provider M 0 x k fullCutoff (zeroTilt β)).1).abs
  · fin_cases k
    · change ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (hε : 0 < ε) (x : ℝ), x ∈ K →
        (∫ γ, |density M ⟨ε, hε.le⟩ x 0 fullCutoff (zeroTilt β) γ -
          density M 0 x 0 fullCutoff (zeroTilt β) γ| ∂reference β 0) < δ
      obtain ⟨εK, c, hεK, hc, hmin⟩ := ((hZ 0).2 K hK).2
      let b := 2 * β.val⁻¹
      have hb : 0 < b := mul_pos (by norm_num) (inv_pos.mpr β.property)
      have hsmall := (hW K hK 1 zero_lt_one).2 (δ * c / b) (div_pos (mul_pos hδ hc) hb)
      have heps : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < εK :=
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hεK)
      filter_upwards [hsmall, heps] with ε hweight hεsmall
      intro hε x hx
      have hz : c ≤ Z M ⟨ε, hε.le⟩ x 0 := hmin _ x hεsmall.le hx
      have hI := hweight hε x hx
      simp only [one_mul] at hI
      have hi := (density_l1_estimate M ⟨ε, hε.le⟩ x).2.2
      have hfactor : b / Z M ⟨ε, hε.le⟩ x 0 ≤ b / c :=
        div_le_div_of_nonneg_left hb.le hc hz
      calc
        _ ≤ (b / Z M ⟨ε, hε.le⟩ x 0) * ∫ γ,
            |Real.exp (β.val * hamiltonian (environment M ⟨ε, hε.le⟩) x 0 γ) -
              Real.exp (β.val * hamiltonian (environment M 0) x 0 γ)| ∂reference β 0 := hi
        _ ≤ (b / c) * ∫ γ,
            |Real.exp (β.val * hamiltonian (environment M ⟨ε, hε.le⟩) x 0 γ) -
              Real.exp (β.val * hamiltonian (environment M 0) x 0 γ)| ∂reference β 0 :=
          mul_le_mul_of_nonneg_right hfactor (integral_nonneg fun _ => abs_nonneg _)
        _ < (b / c) * (δ * c / b) := mul_lt_mul_of_pos_left hI (div_pos hb hc)
        _ = δ := by field_simp
    · change ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (hε : 0 < ε) (x : ℝ), x ∈ K →
        (∫ γ, |density M ⟨ε, hε.le⟩ x 1 fullCutoff (zeroTilt β) γ -
          density M 0 x 1 fullCutoff (zeroTilt β) γ| ∂reference β 1) < δ
      -- Both terminal laws are the same point mass.
      exact Eventually.of_forall fun ε hε x _ => by
        rw [reference, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), integral_dirac,
          terminal_density_at_zero M ⟨ε, hε.le⟩ x, terminal_density_at_zero M 0 x,
          sub_self, abs_zero]
        exact hδ

/-- The compact quenched `L²` density bound used at small diagonals;
R, `int_uc`, `conv_Z`, Z, `eq:small-diagonal` (ZH-E7, unchanged). -/
theorem quenched_density_sq_bound_provider {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P) :
    ∀ᵐ M ∂P, ∀ (k : Fin 2) (K : Set ℝ), IsCompact K →
      ∃ εK C : ℝ, 0 < εK ∧ ∀ (ε : ℝ≥0) (x : ℝ), ε.val ≤ εK → x ∈ K →
        Integrable (fun γ => density M ε x k fullCutoff (zeroTilt β) γ ^ 2)
          (reference β k) ∧
        (∫ γ, density M ε x k fullCutoff (zeroTilt β) γ ^ 2 ∂reference β k) ≤ C := by
  filter_upwards [partition_converges_provider P hB hind,
    (polynomial_envelope_tail_provider P hB).1] with M hZ hM
  intro k K hK
  fin_cases k
  · change ∃ εK C : ℝ, 0 < εK ∧ ∀ (ε : ℝ≥0) (x : ℝ), ε.val ≤ εK → x ∈ K →
      Integrable (fun γ => density M ε x 0 fullCutoff (zeroTilt β) γ ^ 2) (reference β 0) ∧
      (∫ γ, density M ε x 0 fullCutoff (zeroTilt β) γ ^ 2 ∂reference β 0) ≤ C
    let Mpoly : PolynomialModel β φ.toFun := ⟨M, hM⟩
    obtain ⟨εK, c, hεK, hc, hmin⟩ := ((hZ 0).2 K hK).2
    obtain ⟨A, hA, hb⟩ := hamiltonian_bounded_scale_bound Mpoly K hK 1
    let g : ℝ → ℝ := fun t => Real.exp (2 * β.val * A * (1 + |t| ^ (3 / 4 : ℝ)))
    have hg : Integrable g (reference β 0) := integrable_reference_exp_sublinear β _
      (mul_nonneg (mul_nonneg (by norm_num) β.property.le) hA.le)
    let b := (β.val⁻¹ / c) ^ 2
    have hbpos : 0 ≤ b := sq_nonneg _
    -- Square the weight and divide by the positive compact normalization bound.
    refine ⟨min εK 1, b * ∫ t, g t ∂reference β 0, lt_min hεK zero_lt_one,
      fun ε x hε hx => ?_⟩
    have hz : c ≤ Z M ε x 0 := hmin ε x (hε.trans (min_le_left _ _)) hx
    have hzpos : 0 < Z M ε x 0 := hc.trans_le hz
    have hratio : (β.val⁻¹ / Z M ε x 0) ^ 2 ≤ b :=
      (sq_le_sq₀ (div_nonneg (inv_nonneg.mpr β.property.le) hzpos.le)
        (div_nonneg (inv_nonneg.mpr β.property.le) hc.le)).2
          (div_le_div_of_nonneg_left (inv_nonneg.mpr β.property.le) hc hz)
    have hformula (t : ℝ) : density M ε x 0 fullCutoff (zeroTilt β) t ^ 2 =
        (β.val⁻¹ / Z M ε x 0) ^ 2 * Real.exp (2 * β.val * hamiltonian (environment M ε) x 0 t) := by
      have hd : density M ε x 0 fullCutoff (zeroTilt β) t =
          (β.val⁻¹ / Z M ε x 0) * Real.exp (β.val * hamiltonian (environment M ε) x 0 t) := by
        simp only [density, normalization, Fin.val_zero, Nat.sub_zero, pow_one,
          PathLaws.StationaryOneLevel.weight, zeroTilt, fullCutoff,
          zero_mul, zero_add, ENNReal.ofReal_lt_top, ↓reduceIte, mul_one, Z]
        ring
      rw [hd, mul_pow, pow_two (Real.exp _), ← Real.exp_add]
      congr 2
      ring
    have hpoint (t : ℝ) : density M ε x 0 fullCutoff (zeroTilt β) t ^ 2 ≤ b * g t := by
      rw [hformula]
      have hH := (le_abs_self _).trans (hb ε x t (hε.trans (min_le_right _ _)) hx)
      have he : Real.exp (2 * β.val * hamiltonian (environment M ε) x 0 t) ≤ g t := by
        apply Real.exp_le_exp.mpr
        exact (mul_le_mul_of_nonneg_left hH (mul_nonneg (by norm_num) β.property.le)).trans_eq (by ring)
      exact mul_le_mul hratio he (Real.exp_nonneg _) hbpos
    have hmeas : AEStronglyMeasurable
        (fun t => density M ε x 0 fullCutoff (zeroTilt β) t ^ 2) (reference β 0) := by
      simp_rw [hformula]
      exact ((Real.continuous_exp.comp ((continuous_hamiltonian_jump M ε x).const_mul _)).const_mul _).aestronglyMeasurable
    have hi : Integrable (fun t => density M ε x 0 fullCutoff (zeroTilt β) t ^ 2) (reference β 0) :=
      (hg.const_mul b).mono' hmeas (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hpoint t)
    refine ⟨hi, ?_⟩
    calc
      _ ≤ ∫ t, b * g t ∂reference β 0 := integral_mono_ae hi (hg.const_mul b) (Eventually.of_forall hpoint)
      _ = _ := integral_const_mul _ _
  · change ∃ εK C : ℝ, 0 < εK ∧ ∀ (ε : ℝ≥0) (x : ℝ), ε.val ≤ εK → x ∈ K →
      Integrable (fun γ => density M ε x 1 fullCutoff (zeroTilt β) γ ^ 2) (reference β 1) ∧
      (∫ γ, density M ε x 1 fullCutoff (zeroTilt β) γ ^ 2 ∂reference β 1) ≤ C
    -- The terminal reference is a point mass, with density one there.
    refine ⟨1, 1, zero_lt_one, fun ε x _ _ => ?_⟩
    rw [reference, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac, terminal_density_at_zero, one_pow]

/-- Spatial evaluation of each pathwise environment is jointly measurable in
the input model and the spatial point; Z, `eq:mollification`, R, `Beps_path`. -/
theorem measurable_environment {β : PositiveReal} {φ : RealMollifier}
    (ε : ℝ≥0) (i : Fin 2) :
    Measurable (fun z : Model β φ.toFun × ℝ => environment z.1 ε i z.2) := by
  by_cases hε : ε.val = 0
  · have heval : Continuous (fun z : C(ℝ, ℝ) × ℝ => z.1 z.2) :=
      continuous_fst.eval continuous_snd
    have h : Measurable (fun z : Model β φ.toFun × ℝ => originalPath z.1 i z.2) := heval.measurable.comp
      (((measurable_originalPath i).comp measurable_fst).prodMk measurable_snd)
    simpa only [environment, hε, ↓reduceDIte, originalPath, ContinuousMap.coe_mk] using h
  · let e : PositiveReal := ⟨ε.val, lt_of_le_of_ne ε.property (Ne.symm hε)⟩
    have hpaths : Measurable (fun M : Model β φ.toFun => fun j => originalPath M j) :=
      Measurable.of_eval fun j => measurable_originalPath j
    have hc := (continuous_mollification_provider φ.toFun (realMollifier_is_mollifier φ) e).2.1
    have h := ((continuous_apply i).comp hc).measurable.comp
      ((hpaths.comp measurable_fst).prodMk measurable_snd)
    simp only [environment, hε, ↓reduceDIte]
    exact h

/-- Partition functions are jointly measurable in the actual input model and
the start, including the terminal point mass; Z, `eq:Z`, `eq:top`. -/
theorem measurable_Z {β : PositiveReal} {φ : RealMollifier} (ε : ℝ≥0) (k : Fin 2) :
    Measurable (fun z : Model β φ.toFun × ℝ => Z z.1 ε z.2 k) := by
  fin_cases k
  · change Measurable (fun z : Model β φ.toFun × ℝ => Z z.1 ε z.2 0)
    -- The first-jump formula uses a fixed Lebesgue measure on the positive half-line.
    have hE (i : Fin 2) : Measurable (fun z : (Model β φ.toFun × ℝ) × ℝ =>
        environment z.1.1 ε i (z.1.2 + z.2)) :=
      (measurable_environment ε i).comp
        ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).add measurable_snd))
    have hb : Measurable (fun z : (Model β φ.toFun × ℝ) × ℝ =>
        environment z.1.1 ε 0 z.1.2) := (measurable_environment ε 0).comp measurable_fst
    have hw : StronglyMeasurable (fun z : (Model β φ.toFun × ℝ) × ℝ =>
        Real.exp (β.val * (environment z.1.1 ε 1 (z.1.2 + z.2) +
          environment z.1.1 ε 0 (z.1.2 + z.2) - environment z.1.1 ε 0 z.1.2 - z.2))) :=
      ((((hE 1).add (hE 0)).sub hb).sub measurable_snd).const_mul β.val |>.exp.stronglyMeasurable
    have hi := hw.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
    have heq : (fun z : Model β φ.toFun × ℝ => Z z.1 ε z.2 0) =
        fun z => ∫ t in Ioi 0, Real.exp (β.val * (environment z.1 ε 1 (z.2 + t) +
          environment z.1 ε 0 (z.2 + t) - environment z.1 ε 0 z.2 - t)) :=
      funext fun z => (first_jump_formula_provider z.1 ε z.2).2
    rw [heq]
    exact hi.measurable
  · change Measurable (fun z : Model β φ.toFun × ℝ => Z z.1 ε z.2 1)
    have heq : (fun z : Model β φ.toFun × ℝ => Z z.1 ε z.2 1) =
        fun z => Real.exp (β.val * environment z.1 ε 1 z.2) :=
      funext fun z => (terminal_level_provider z.1 ε z.2).1
    rw [heq]
    exact ((measurable_environment ε 1).const_mul β.val).exp

/-- Free energies are jointly measurable on their positive partition-function
domain; Z, `eq:Z`, R, `LPcvg_eps`. -/
theorem measurable_F {β : PositiveReal} {φ : RealMollifier} (ε : ℝ≥0) (k : Fin 2) :
    Measurable (fun z : Model β φ.toFun × ℝ => F z.1 ε z.2 k) :=
  ((measurable_Z ε k).log).const_mul β.val⁻¹

/-- The actual marked free-energy vector is measurable at every scale;
Z, `eq:multilevel-identity`. -/
theorem measurable_freeEnergyVector {β : PositiveReal} {φ : RealMollifier}
    {m : ℕ} (ε : ℝ≥0) (y : Fin m → ℝ) (k : Fin m → Fin 2) :
    Measurable (fun M : Model β φ.toFun => freeEnergyVector M ε y k) := by
  apply Measurable.of_eval
  intro j
  change Measurable (fun M : Model β φ.toFun => F M ε (y j) (k j))
  exact Measurable.of_uncurry_right
    (f := fun (M : Model β φ.toFun) (t : ℝ) => F M ε t (k j))
    (measurable_F ε (k j))

/-- Fixed lower meshes are measurable on the actual model domain;
Z, `prop:Gaussian-Gamma-Stein`. -/
theorem measurable_lowerVariables {β : PositiveReal} {φ : RealMollifier} {m : ℕ}
    (a : Fin (m + 1) → ℝ) :
    Measurable (fun M : Model β φ.toFun => lowerVariables M a) := by
  have hF (x : ℝ) : Measurable (fun M : Model β φ.toFun => F M 0 x 0) :=
    Measurable.of_uncurry_right
      (f := fun (M : Model β φ.toFun) (t : ℝ) => F M 0 t 0)
      (measurable_F (β := β) (φ := φ) 0 0)
  exact Measurable.of_eval fun j => (hF (a j.succ)).sub (hF (a j.castSucc))

/-- The vertical partition ratio is measurable at every scale on its
positive-integral domain; Z, `eq:vertical`. -/
theorem measurable_partitionRatio {β : PositiveReal} {φ : RealMollifier}
    (ε : ℝ≥0) (c : ℝ) :
    Measurable (fun M : Model β φ.toFun => G M ε c) := by
  have hp : Measurable (fun M : Model β φ.toFun => (M, c)) :=
    measurable_id.prodMk measurable_const
  have hs := (measurable_Z (β := β) (φ := φ) ε 1).comp hp
  have ht := (measurable_Z (β := β) (φ := φ) ε 0).comp hp
  exact hs.div ht

/-- The finite corner vector combines the upper and lower meshes with the
vertical ratio at terminal level one; Z, `eq:corner-vertices`. -/
theorem measurable_cornerVariables {β : PositiveReal} {φ : RealMollifier} {p m : ℕ}
    (c : ℝ) (s t : Fin p → ℝ≥0) (a : Fin (m + 1) → ℝ) :
    Measurable (fun M : Model β φ.toFun => cornerVariables M c s t a) :=
  ((measurable_upperVariables (β := β) (φ := φ.toFun) c s t).prodMk
    (measurable_lowerVariables (β := β) (φ := φ) a)).prodMk
    (measurable_partitionRatio (β := β) (φ := φ) 0 c)

end KPZHorizon.Zhang
