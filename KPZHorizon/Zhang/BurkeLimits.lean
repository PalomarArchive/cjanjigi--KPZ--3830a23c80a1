module

public import KPZHorizon.Zhang.BurkeAux
public import KPZHorizon.Zhang.Model
public import PathLaws.Polymer.StationaryOneLevel.Localization

@[expose] public section

/-!
# Small diagonals in Zhang's pairing-kernel limit

The reference strip bound, Cauchy--Schwarz, and bounded-test total variation
estimates used in Z `eq:small-diagonal` and `eq:sign-kernel-convergence`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

/-- The one-jump reference is dominated by its maximum Lebesgue density;
Z, `eq:reference`, `eq:small-diagonal`. -/
theorem reference_le_scaled_volume (β : PositiveReal) :
    reference β 0 ≤ ENNReal.ofReal β.val • (volume : Measure ℝ) := by
  have hd : reference β 0 ≤
      (volume.restrict (Ioi (0 : ℝ))).withDensity (fun _ => ENNReal.ofReal β.val) := by
    change (volume.restrict (Ioi (0 : ℝ))).withDensity _ ≤ _
    apply withDensity_mono
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_right β.property.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr β.property.le) ht.le))
  rw [withDensity_const] at hd
  apply hd.trans
  intro s
  exact mul_le_mul_of_nonneg_left (Measure.restrict_le_self s) bot_le

/-- A reference interval of radius `δ` has mass at most `2βδ`, uniformly in
its centre; Z, `eq:small-diagonal`. -/
theorem reference_interval_bound (β : PositiveReal) (a δ : ℝ) (hδ : 0 ≤ δ) :
    (reference β 0).real (Icc (a - δ) (a + δ)) ≤ 2 * β.val * δ := by
  have h := reference_le_scaled_volume β (Icc (a - δ) (a + δ))
  have hn : ((ENNReal.ofReal β.val • (volume : Measure ℝ))
      (Icc (a - δ) (a + δ))) ≠ ∞ := by
    simp only [Measure.smul_apply, smul_eq_mul, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hr := ENNReal.toReal_mono hn h
  simpa only [measureReal_def, Measure.smul_apply, smul_eq_mul, Real.volume_Icc,
    show a + δ - (a - δ) = 2 * δ by ring, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal β.property.le,
    ENNReal.toReal_ofReal (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hδ),
    show β.val * (2 * δ) = 2 * β.val * δ by ring] using hr

/-- Cauchy--Schwarz bounds the mass of a small set by its reference mass
and the squared density integral; Z, `eq:small-diagonal`. -/
theorem setIntegral_density_le_sqrt {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (p : X → ℝ) (hp : AEStronglyMeasurable p μ)
    (hp0 : ∀ x, 0 ≤ p x) (hp2 : Integrable (fun x => p x ^ 2) μ)
    (s : Set X) (hs : MeasurableSet s) (hfin : μ s ≠ ∞) :
    IntegrableOn p s μ ∧
      (∫ x in s, p x ∂μ) ≤ Real.sqrt (∫ x, p x ^ 2 ∂μ) * Real.sqrt (μ.real s) := by
  have hf : MemLp p 2 μ := (memLp_two_iff_integrable_sq hp).2 hp2
  have hg : MemLp (s.indicator (fun _ : X => (1 : ℝ))) 2 μ :=
    memLp_indicator_const 2 hs 1 (Or.inr hfin)
  have hi : Integrable (fun x => p x * s.indicator (fun _ : X => (1 : ℝ)) x) μ :=
    hf.integrable_mul hg
  have he : (fun x => p x * s.indicator (fun _ : X => (1 : ℝ)) x) = s.indicator p := by
    funext x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, indicator_of_mem hx, mul_one]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  have hsq : (fun x => s.indicator (fun _ : X => (1 : ℝ)) x ^ (2 : ℝ)) =
      s.indicator (fun _ : X => (1 : ℝ)) := by
    funext x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx, Real.one_rpow]
    · rw [indicator_of_notMem hx, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg
    (p := (2 : ℝ)) (q := (2 : ℝ)) (by constructor <;> norm_num)
    (Eventually.of_forall hp0)
    (Eventually.of_forall fun x => indicator_nonneg (fun _ _ => zero_le_one) x)
    (by norm_num at hf ⊢; exact hf) (by norm_num at hg ⊢; exact hg)
  rw [he, integral_indicator hs, hsq, integral_indicator_const _ hs] at hc
  simp only [Real.rpow_two, smul_eq_mul, mul_one] at hc
  refine ⟨?_, ?_⟩
  · rw [he, integrable_indicator_iff hs] at hi
    exact hi
  · simpa only [Real.sqrt_eq_rpow] using hc

/-- Each reference measure is `s`-finite, including the terminal atom;
Z, `eq:reference`. -/
theorem reference_sfinite (β : PositiveReal) (k : Fin 2) : SFinite (reference β k) := by
  unfold reference
  split <;> infer_instance

/-- The uncut endpoint density is continuous in its jump coordinate;
Z, `eq:Q`. -/
theorem continuous_endpoint_density {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : ℝ≥0) (x : ℝ) (k : Fin 2) :
    Continuous (density M ε x k fullCutoff (zeroTilt β)) := by
  have he (t : ℝ) : density M ε x k fullCutoff (zeroTilt β) t =
      normalization β k * Real.exp (β.val * hamiltonian (environment M ε) x k t) /
        Z M ε x k := by
    simp only [density, PathLaws.StationaryOneLevel.weight, fullCutoff, zeroTilt,
      zero_mul, zero_add, ENNReal.ofReal_lt_top, ↓reduceIte, mul_one]
    rfl
  change Continuous (fun t => density M ε x k fullCutoff (zeroTilt β) t)
  simp_rw [he]
  have hh : Continuous (hamiltonian (environment M ε) x k) := by
    have h0 := continuous_environment M ε 0
    have h1 := continuous_environment M ε 1
    unfold hamiltonian
    split <;> fun_prop
  exact ((Real.continuous_exp.comp
    (hh.const_mul β.val)).const_mul _).div_const _

/-- The uncut normalized density has total mass one; Z, `eq:Q`.
This is the density interface used in the product-TV estimate. -/
theorem endpoint_is_probability_density {β : PositiveReal} {φ : ℝ → ℝ}
    (M : Model β φ) (ε : ℝ≥0) (x : ℝ) (k : Fin 2) :
    is_probability_density (reference β k) (density M ε x k fullCutoff (zeroTilt β)) := by
  have hp := (partition_pos_provider M ε x k fullCutoff (zeroTilt β)).2
  refine ⟨fun γ => div_nonneg
    (mul_nonneg (inv_nonneg.mpr (pow_nonneg β.property.le _))
      (weight_nonneg β _ x k fullCutoff (zeroTilt β) γ)) hp.le,
    (truncatedQ_probability_provider M ε x k fullCutoff (zeroTilt β)).1, ?_⟩
  unfold density
  rw [integral_div, integral_const_mul]
  exact div_self hp.ne'

/-- Endpoint probabilities are the guarded reference-density integrals;
Z, `eq:Q`, `eq:small-diagonal`. -/
theorem Q_real_eq_setIntegral_density {β : PositiveReal} {φ : ℝ → ℝ}
    (M : Model β φ) (ε : ℝ≥0) (x : ℝ) (k : Fin 2) (s : Set ℝ)
    (hs : MeasurableSet s) :
    IntegrableOn (density M ε x k fullCutoff (zeroTilt β)) s (reference β k) ∧
      (Q M ε x k).real s = ∫ γ in s,
        density M ε x k fullCutoff (zeroTilt β) γ ∂reference β k := by
  have hp := endpoint_is_probability_density M ε x k
  refine ⟨hp.2.1.restrict, ?_⟩
  change (((reference β k).withDensity
    (fun γ => ENNReal.ofReal (density M ε x k fullCutoff (zeroTilt β) γ))) s).toReal = _
  rw [withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hp.2.1.restrict (Eventually.of_forall hp.1),
    ENNReal.toReal_ofReal (integral_nonneg hp.1)]

/-- The quenched interval mass is controlled by its squared density norm and
the reference strip length; Z, `eq:small-diagonal`. -/
theorem Q_interval_bound {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : ℝ≥0) (x a δ C : ℝ) (hδ : 0 ≤ δ)
    (hi : Integrable (fun γ => density M ε x 0 fullCutoff (zeroTilt β) γ ^ 2)
      (reference β 0))
    (hC : (∫ γ, density M ε x 0 fullCutoff (zeroTilt β) γ ^ 2 ∂reference β 0) ≤ C) :
    (Q M ε x 0).real (Icc (a - δ) (a + δ)) ≤
      Real.sqrt C * Real.sqrt (2 * β.val * δ) := by
  have hp := endpoint_is_probability_density M ε x 0
  have hfin : (reference β 0) (Icc (a - δ) (a + δ)) ≠ ∞ := by
    apply ne_top_of_le_ne_top _ (reference_le_scaled_volume β _)
    simp only [Measure.smul_apply, smul_eq_mul, Real.volume_Icc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  rw [(Q_real_eq_setIntegral_density M ε x 0 _ measurableSet_Icc).2]
  apply (setIntegral_density_le_sqrt (reference β 0) _
    (continuous_endpoint_density M ε x 0).aestronglyMeasurable hp.1 hi
    _ measurableSet_Icc hfin).2.trans
  exact mul_le_mul (Real.sqrt_le_sqrt hC)
    (Real.sqrt_le_sqrt (reference_interval_bound β a δ hδ))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- On one event, interval probabilities vanish uniformly in their centre,
compact starting point and sufficiently small scale; Z, `eq:small-diagonal`. -/
theorem quenched_small_intervals {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P) :
    ∀ᵐ M ∂P, ∀ K : Set ℝ, IsCompact K →
      ∃ εK : ℝ, 0 < εK ∧ ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
        ∀ (ε : ℝ≥0) (x a : ℝ), ε.val ≤ εK → x ∈ K →
          (Q M ε x 0).real (Icc (a - δ) (a + δ)) < η := by
  filter_upwards [quenched_density_sq_bound_provider P hB hind] with M hM
  intro K hK
  obtain ⟨εK, C, hεK, hC⟩ := hM 0 K hK
  refine ⟨εK, hεK, fun η hη => ?_⟩
  let d := η / (Real.sqrt C + 1)
  have hd : 0 < d := div_pos hη (by positivity)
  let δ := d ^ 2 / (2 * β.val)
  have hδ : 0 < δ := div_pos (sq_pos_of_pos hd) (mul_pos (by norm_num) β.property)
  have hsqrt : Real.sqrt (2 * β.val * δ) = d := by
    rw [show 2 * β.val * δ = d ^ 2 by dsimp only [δ]; field_simp [β.property.ne'],
      Real.sqrt_sq hd.le]
  have hsmall : Real.sqrt C * d < η := by
    have he : (Real.sqrt C + 1) * d = η := by dsimp only [d]; field_simp
    nlinarith only [he, hd]
  refine ⟨δ, hδ, fun ε x a hε hx => ?_⟩
  obtain ⟨hi, hb⟩ := hC ε x hε hx
  exact (Q_interval_bound M ε x a δ C hδ.le hi hb).trans_lt (by rwa [hsqrt])

/-- The half-sign test is measurable; Z, `eq:sign-kernel-convergence`. -/
theorem measurable_half_sign : Measurable (fun u : ℝ => (1 / 2 : ℝ) * SignType.sign u) := by
  simp_rw [half_sign_provider]
  have h1 : Measurable (fun u : ℝ => if 0 < u then (1 : ℝ) else 0) :=
    Measurable.ite measurableSet_Ioi measurable_const measurable_const
  have h0 : Measurable (fun u : ℝ => if u = 0 then (1 / 2 : ℝ) else 0) :=
    Measurable.ite (isClosed_eq continuous_id continuous_const).measurableSet
      measurable_const measurable_const
  exact (h1.sub measurable_const).add h0

/-- The half-sign test obeys the same uniform bound as the mollified
primitive; Z, `eq:sign-kernel-convergence`. -/
theorem abs_half_sign_le (u : ℝ) : |(1 / 2 : ℝ) * SignType.sign u| ≤ 1 / 2 := by
  rcases lt_trichotomy u 0 with hu | hu | hu
  · norm_num [sign_neg hu]
  · subst u; norm_num
  · norm_num [sign_pos hu]

/-- Replacing a mollified primitive by the half-sign costs only the mass of
one short interval; Z, `eq:sign-kernel-convergence`. -/
theorem primitive_integral_error (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (φ : RealMollifier) (ε : PositiveReal) (d δ η : ℝ)
    (hr : 2 * φ.radius * ε.val ≤ δ)
    (hsmall : μ.real (Icc (-d - δ) (-d + δ)) ≤ η) :
    Integrable (fun γ => psi φ ε (d + γ)) μ ∧
    Integrable (fun γ => (1 / 2 : ℝ) * SignType.sign (d + γ)) μ ∧
    |(∫ γ, psi φ ε (d + γ) ∂μ) -
      ∫ γ, (1 / 2 : ℝ) * SignType.sign (d + γ) ∂μ| ≤ η := by
  have hp := psi_properties_provider φ ε
  have hm : AEStronglyMeasurable (fun γ => (1 / 2 : ℝ) * SignType.sign (d + γ)) μ :=
    (measurable_half_sign.comp (measurable_const.add measurable_id)).aestronglyMeasurable
  have hc : Continuous (fun γ => psi φ ε (d + γ)) := by
    rw [psi_eq_covariancePrimitive_provider]
    exact (φ.covariancePrimitive_properties_provider ε).2.1.continuous.comp
      (continuous_const.add continuous_id)
  have he : ∀ γ, γ ∉ Icc (-d - δ) (-d + δ) →
      psi φ ε (d + γ) = (1 / 2 : ℝ) * SignType.sign (d + γ) := by
    intro γ hγ
    apply hp.2.2.2.2.2.2.2
    apply hr.trans_lt
    by_contra hn
    have hle : |d + γ| ≤ δ := le_of_not_gt hn
    have hab := abs_le.mp hle
    exact hγ ⟨by linarith only [hab.1], by linarith only [hab.2]⟩
  obtain ⟨hi, hj, hb⟩ := integral_difference_on_small_set μ _ _
    hc.aestronglyMeasurable hm (1 / 2)
    (Eventually.of_forall fun γ => hp.2.2.2.2.2.1 (d + γ))
    (Eventually.of_forall fun γ => abs_half_sign_le (d + γ))
    _ measurableSet_Icc (Eventually.of_forall he)
  refine ⟨hi, hj, ?_⟩
  exact hb.trans (by simpa only [measureReal_def,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul] using hsmall)

/-- A bounded endpoint test can be integrated against the literal reference
density; Z, `eq:Q`, `eq:sign-kernel-convergence`. -/
theorem integral_Q_eq_density {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : ℝ≥0) (x : ℝ) (k : Fin 2)
    (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ t, |f t| ≤ C) :
    Integrable f (Q M ε x k) ∧
    Integrable (fun t => f t * density M ε x k fullCutoff (zeroTilt β) t) (reference β k) ∧
      (∫ t, f t ∂Q M ε x k) =
        ∫ t, f t * density M ε x k fullCutoff (zeroTilt β) t ∂reference β k := by
  have hμ : IsProbabilityMeasure (Q M ε x k) :=
    (truncatedQ_probability_provider M ε x k fullCutoff (zeroTilt β)).2
  have hp := endpoint_is_probability_density M ε x k
  refine ⟨(integrable_const C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hC t),
    hp.2.1.bdd_mul hf.aestronglyMeasurable
      (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hC t), ?_⟩
  change (∫ t, f t ∂(reference β k).withDensity
    (fun t => ENNReal.ofReal (density M ε x k fullCutoff (zeroTilt β) t))) = _
  rw [integral_withDensity_eq_integral_toReal_smul
    (continuous_endpoint_density M ε x k).measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    change (ENNReal.ofReal (density M ε x k fullCutoff (zeroTilt β) t)).toReal * f t = _
    rw [ENNReal.toReal_ofReal (hp.1 t), mul_comm]

/-- A bounded test of a single replica changes by at most its bound times
the printed `L¹` total variation; Z, `eq:sign-kernel-convergence`. -/
theorem Q_integral_tv_bound {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : ℝ≥0) (x : ℝ) (k : Fin 2)
    (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ t, |f t| ≤ C) :
    Integrable f (Q M ε x k) ∧ Integrable f (Q M 0 x k) ∧
    Integrable (fun t => |density M ε x k fullCutoff (zeroTilt β) t -
      density M 0 x k fullCutoff (zeroTilt β) t|) (reference β k) ∧
    |(∫ t, f t ∂Q M ε x k) - ∫ t, f t ∂Q M 0 x k| ≤ C *
      ∫ t, |density M ε x k fullCutoff (zeroTilt β) t -
        density M 0 x k fullCutoff (zeroTilt β) t| ∂reference β k := by
  obtain ⟨hε, _, he⟩ := integral_Q_eq_density M ε x k f hf C hC
  obtain ⟨h0, _, hz⟩ := integral_Q_eq_density M 0 x k f hf C hC
  obtain ⟨_, _, hi, hb⟩ := integral_density_change_bound (reference β k)
    _ _ f (endpoint_is_probability_density M ε x k).2.1
    (endpoint_is_probability_density M 0 x k).2.1 hf.aestronglyMeasurable C
    (Eventually.of_forall hC)
  exact ⟨hε, h0, hi, by rw [he, hz]; exact hb⟩

/-- The source's one-replica sign approximation is uniform in every shift,
the compact starting point, and the shrinking scale;
Z, `eq:sign-kernel-convergence`. -/
theorem shifted_primitive_uniform {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P) :
    ∀ᵐ M ∂P, ∀ K : Set ℝ, IsCompact K → ∀ η : ℝ, 0 < η →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ (hε : 0 < ε) (x d : ℝ), x ∈ K →
        Integrable (fun γ => psi φ ⟨ε, hε⟩ (d + γ)) (Q M ⟨ε, hε.le⟩ x 0) ∧
        Integrable (fun γ => (1 / 2 : ℝ) * SignType.sign (d + γ)) (Q M 0 x 0) ∧
        |(∫ γ, psi φ ⟨ε, hε⟩ (d + γ) ∂Q M ⟨ε, hε.le⟩ x 0) -
          ∫ γ, (1 / 2 : ℝ) * SignType.sign (d + γ) ∂Q M 0 x 0| < η := by
  filter_upwards [endpoint_tv_converges_provider P hB hind,
    quenched_small_intervals P hB hind] with M hTV hsmall
  intro K hK η hη
  obtain ⟨εK, hεK, hinterval⟩ := hsmall K hK
  obtain ⟨δ, hδ, hmass⟩ := hinterval (η / 2) (half_pos hη)
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < δ / (2 * φ.radius) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (div_pos hδ (mul_pos (by norm_num) φ.radius_pos)))
  filter_upwards [(hTV 0 K hK).2 η hη, he] with ε htv heps
  intro hε x d hx
  have hμ : IsProbabilityMeasure (Q M 0 x 0) :=
    (truncatedQ_probability_provider M 0 x 0 fullCutoff (zeroTilt β)).2
  have hrad : 2 * φ.radius * ε ≤ δ := by
    have h := (lt_div_iff₀ (mul_pos (by norm_num) φ.radius_pos)).mp heps
    simpa only [mul_comm] using h.le
  have hcont : Continuous (fun γ => psi φ ⟨ε, hε⟩ (d + γ)) := by
    rw [psi_eq_covariancePrimitive_provider]
    exact (φ.covariancePrimitive_properties_provider ⟨ε, hε⟩).2.1.continuous.comp
      (continuous_const.add continuous_id)
  have hbound (γ : ℝ) : |psi φ ⟨ε, hε⟩ (d + γ)| ≤ 1 / 2 :=
    (psi_properties_provider φ ⟨ε, hε⟩).2.2.2.2.2.1 _
  obtain ⟨hi, _, _, hchange⟩ := Q_integral_tv_bound M ⟨ε, hε.le⟩ x 0 _
    hcont.measurable (1 / 2) hbound
  obtain ⟨_, hj, hsign⟩ := primitive_integral_error (Q M 0 x 0) φ ⟨ε, hε⟩ d δ (η / 2)
    hrad (hmass 0 x (-d) hεK.le hx).le
  have hdiff := htv hε x hx
  refine ⟨hi, hj, ?_⟩
  apply (abs_sub_le _ (∫ γ, psi φ ⟨ε, hε⟩ (d + γ) ∂Q M 0 x 0) _).trans_lt
  exact (add_le_add hchange hsign).trans_lt (by linarith only [hdiff])

/-- The extended compact error tends to zero when the real errors do so
uniformly; Z, `lem:covariance-kernel-limit`. -/
theorem compactError_tendsto_zero_of_uniform (K : Set ℝ)
    (f : PositiveReal → ℝ → ℝ) (g : ℝ → ℝ)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ (hε : 0 < ε) (x : ℝ), x ∈ K → |f ⟨ε, hε⟩ x - g x| < η) :
    Tendsto (fun ε => compactError K (f ε) g) mollificationLimit (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  obtain ⟨r, hr, hrη⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hη
  have hrpos : 0 < (r : ℝ) := by exact_mod_cast hr
  apply Filter.eventually_comap.mpr
  filter_upwards [h r hrpos] with ε hε
  intro e he
  subst ε
  apply (compactError_le_of_abs_sub_le K _ g r
    (fun x hx => (hε e.property x hx).le)).trans
  simpa only [ENNReal.ofReal_coe_nnreal] using hrη.le

/-- At level zero the mollified diagonal kernel is exactly its surviving
terminal anchor; Z, `eq:diagonal-kernel-limit`. -/
theorem diagonal_zero_pairing_eq {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : PositiveReal) (x : ℝ)
    (hi : Integrable (pairingIntegrand (psi φ ε) 0 x x)
      (replicaMeasure M ⟨ε.val, ε.property.le⟩ 0 x x)) :
    Integrable (fun γ => psi φ ε (x + γ)) (Q M ⟨ε.val, ε.property.le⟩ x 0) ∧
    pairingKernel M ⟨ε.val, ε.property.le⟩ 0 x x ⟨psi φ ε, hi⟩ =
      ∫ γ, psi φ ε (x + γ) ∂Q M ⟨ε.val, ε.property.le⟩ x 0 := by
  have hp := psi_properties_provider φ ε
  have hm : Measurable (psi φ ε) := by
    rw [psi_eq_covariancePrimitive_provider]
    exact (φ.covariancePrimitive_properties_provider ε).2.1.continuous.measurable
  obtain ⟨_, ha, he⟩ := diagonal_pairing_eq_anchor M ⟨ε.val, ε.property.le⟩ x
    (psi φ ε) hm hp.2.2.2.2.1 (1 / 2) hp.2.2.2.2.2.1
  exact ⟨ha, he⟩

/-- The terminal diagonal is the difference of two bounded one-replica
primitive integrals; Z, `eq:diagonal-kernel-limit`, corrected by ZH-E8. -/
theorem diagonal_terminal_pairing_eq {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : PositiveReal) (x : ℝ)
    (hi : Integrable (pairingIntegrand (psi φ ε) 1 x x)
      (replicaMeasure M ⟨ε.val, ε.property.le⟩ 1 x x)) :
    Integrable (psi φ ε) (Q M ⟨ε.val, ε.property.le⟩ x 0) ∧
    Integrable (fun γ => psi φ ε (x + γ)) (Q M ⟨ε.val, ε.property.le⟩ x 0) ∧
    pairingKernel M ⟨ε.val, ε.property.le⟩ 1 x x ⟨psi φ ε, hi⟩ =
      (∫ γ, psi φ ε (x + γ) ∂Q M ⟨ε.val, ε.property.le⟩ x 0) -
        ∫ γ, psi φ ε γ ∂Q M ⟨ε.val, ε.property.le⟩ x 0 := by
  have hμ : IsProbabilityMeasure (Q M ⟨ε.val, ε.property.le⟩ x 0) :=
    (truncatedQ_probability_provider M _ x 0 fullCutoff (zeroTilt β)).2
  have hp := psi_properties_provider φ ε
  have hc : Continuous (psi φ ε) := by
    rw [psi_eq_covariancePrimitive_provider]
    exact (φ.covariancePrimitive_properties_provider ε).2.1.continuous
  have ha : Integrable (psi φ ε) (Q M ⟨ε.val, ε.property.le⟩ x 0) :=
    (integrable_const (1 / 2 : ℝ)).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun γ => by simpa only [Real.norm_eq_abs] using hp.2.2.2.2.2.1 γ)
  have hb := (diagonal_zero_pairing_eq M ε x (pairing_integrable M ε x x 0)).1
  obtain ⟨_, _, he⟩ := terminal_pairing_provider M ε x x
  refine ⟨ha, hb, ?_⟩
  have hf (γ : ℝ) : psi φ ε (x - x - γ) + psi φ ε (x + γ) =
      -psi φ ε γ + psi φ ε (x + γ) := by
    rw [sub_self, zero_sub, hp.2.2.2.2.1 γ]
  have hn : Integrable (fun γ => -psi φ ε γ) (Q M ⟨ε.val, ε.property.le⟩ x 0) := ha.neg
  calc
    _ = ∫ γ, psi φ ε (x - x - γ) + psi φ ε (x + γ)
        ∂Q M ⟨ε.val, ε.property.le⟩ x 0 := he
    _ = ∫ γ, -psi φ ε γ + psi φ ε (x + γ) ∂Q M ⟨ε.val, ε.property.le⟩ x 0 :=
      integral_congr_ae (Eventually.of_forall hf)
    _ = -(∫ γ, psi φ ε γ ∂Q M ⟨ε.val, ε.property.le⟩ x 0) +
        ∫ γ, psi φ ε (x + γ) ∂Q M ⟨ε.val, ε.property.le⟩ x 0 := by
      rw [integral_add hn hb, integral_neg]
    _ = _ := by ring

/-- Both diagonal limit kernels are expressed by the terminal sign anchor,
with the extra terminal-level entrance term; Z, `eq:diagonal-kernel-limit`. -/
theorem diagonal_limit_eq_sign {β : PositiveReal} {φ : ℝ → ℝ}
    (M : Model β φ) (k : Fin 2) (x : ℝ) :
    Integrable (fun γ => (1 / 2 : ℝ) * SignType.sign (x + γ)) (Q M 0 x 0) ∧
    Integrable (fun γ => (1 / 2 : ℝ) * SignType.sign γ) (Q M 0 x 0) ∧
    limitKernel M k x x =
      (∫ γ, (1 / 2 : ℝ) * SignType.sign (x + γ) ∂Q M 0 x 0) -
        if k = 0 then 0 else ∫ γ, (1 / 2 : ℝ) * SignType.sign γ ∂Q M 0 x 0 := by
  have hμ : IsProbabilityMeasure (Q M 0 x 0) :=
    (truncatedQ_probability_provider M 0 x 0 fullCutoff (zeroTilt β)).2
  have hatom : NullSingletonClass (Q M 0 x 0) := (endpoint_atomless_provider M 0 x).2
  obtain ⟨ha, hea⟩ := integral_half_sign_add (Q M 0 x 0) x
  obtain ⟨hb, heb⟩ := integral_half_sign_add (Q M 0 x 0) 0
  simp only [zero_add, neg_zero] at hb heb
  refine ⟨ha, hb, ?_⟩
  rw [hea]
  by_cases hk : k = 0
  · subst k
    simp only [↓reduceIte, sub_zero]
    simp only [limitKernel, terminalProbability, entranceProbability, sub_self,
      ↓reduceIte, lt_self_iff_false, Set.ofPred_false, measure_empty,
      ENNReal.toReal_zero, sub_zero, and_self]
    rfl
  · have hk1 : k = 1 := by omega
    subst k
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
    rw [heb]
    unfold limitKernel terminalProbability entranceProbability
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, sub_self, and_false, sub_zero]
    change ((Q M 0 x 0) (Ioi (-x))).toReal - ((Q M 0 x 0) (Ioi 0)).toReal =
      (((Q M 0 x 0) (Ioi (-x))).toReal - 1 / 2) -
        (((Q M 0 x 0) (Ioi 0)).toReal - 1 / 2)
    ring

/-- At terminal level the kernel is a difference of two shifted primitive
expectations, also off the diagonal; Z, `eq:covariance-kernel`, ZH-E8. -/
theorem terminal_pairing_difference {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : PositiveReal) (x y : ℝ)
    (hi : Integrable (pairingIntegrand (psi φ ε) 1 x y)
      (replicaMeasure M ⟨ε.val, ε.property.le⟩ 1 x y)) :
    Integrable (fun γ => psi φ ε (x + γ)) (Q M ⟨ε.val, ε.property.le⟩ x 0) ∧
    Integrable (fun γ => psi φ ε (x - y + γ)) (Q M ⟨ε.val, ε.property.le⟩ x 0) ∧
    pairingKernel M ⟨ε.val, ε.property.le⟩ 1 x y ⟨psi φ ε, hi⟩ =
      (∫ γ, psi φ ε (x + γ) ∂Q M ⟨ε.val, ε.property.le⟩ x 0) -
        ∫ γ, psi φ ε (x - y + γ) ∂Q M ⟨ε.val, ε.property.le⟩ x 0 := by
  have hp := psi_properties_provider φ ε
  have hc : Continuous (psi φ ε) := by
    rw [psi_eq_covariancePrimitive_provider]
    exact (φ.covariancePrimitive_properties_provider ε).2.1.continuous
  have hμ : IsProbabilityMeasure (Q M ⟨ε.val, ε.property.le⟩ x 0) :=
    (truncatedQ_probability_provider M _ x 0 fullCutoff (zeroTilt β)).2
  have hint (d : ℝ) : Integrable (fun γ => psi φ ε (d + γ))
      (Q M ⟨ε.val, ε.property.le⟩ x 0) :=
    (integrable_const (1 / 2 : ℝ)).mono'
      (hc.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun γ => by simpa only [Real.norm_eq_abs] using hp.2.2.2.2.2.1 (d + γ))
  have hn : Integrable (fun γ => -psi φ ε (x - y + γ))
      (Q M ⟨ε.val, ε.property.le⟩ x 0) := (hint (x - y)).neg
  obtain ⟨_, _, he⟩ := terminal_pairing_provider M ε x y
  refine ⟨hint x, hint (x - y), ?_⟩
  calc
    _ = ∫ γ, psi φ ε (y - x - γ) + psi φ ε (x + γ)
        ∂Q M ⟨ε.val, ε.property.le⟩ x 0 := he
    _ = ∫ γ, -psi φ ε (x - y + γ) + psi φ ε (x + γ)
        ∂Q M ⟨ε.val, ε.property.le⟩ x 0 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun γ => by
        change psi φ ε (y - x - γ) + psi φ ε (x + γ) =
          -psi φ ε (x - y + γ) + psi φ ε (x + γ)
        rw [show y - x - γ = -(x - y + γ) by ring, hp.2.2.2.2.1]
    _ = -(∫ γ, psi φ ε (x - y + γ) ∂Q M ⟨ε.val, ε.property.le⟩ x 0) +
        ∫ γ, psi φ ε (x + γ) ∂Q M ⟨ε.val, ε.property.le⟩ x 0 := by
      rw [integral_add hn (hint x), integral_neg]
    _ = _ := by ring

/-- Expanding the rectangular increment separates the five scalar terms of
the level-zero pairing, with their integrability guards;
Z, `eq:covariance-kernel`. -/
theorem integral_pairing_zero (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (ψ : ℝ → ℝ) (x y : ℝ)
    (hA : Integrable (fun z : ℝ × ℝ => ψ (y + z.1 - x - z.2)) (ν.prod μ))
    (hB : Integrable (fun γ => ψ (y - x - γ)) μ)
    (hC : Integrable (fun η => ψ (y + η - x)) ν)
    (hD : Integrable (fun γ => ψ (x + γ)) μ) :
    ∃ _ : Integrable (pairingIntegrand ψ 0 x y) (ν.prod μ),
      (∫ z, pairingIntegrand ψ 0 x y z ∂ν.prod μ) =
        2 * (∫ z : ℝ × ℝ, ψ (y + z.1 - x - z.2) ∂ν.prod μ) -
          (∫ γ, ψ (y - x - γ) ∂μ) - (∫ η, ψ (y + η - x) ∂ν) +
            ψ (y - x) + ∫ γ, ψ (x + γ) ∂μ := by
  have h1 : Integrable (fun z : ℝ × ℝ => 2 * ψ (y + z.1 - x - z.2) -
      ψ (y - x - z.2)) (ν.prod μ) := (hA.const_mul 2).sub (hB.comp_snd ν)
  have h2 : Integrable (fun z : ℝ × ℝ =>
      (2 * ψ (y + z.1 - x - z.2) - ψ (y - x - z.2)) - ψ (y + z.1 - x))
      (ν.prod μ) := h1.sub (hC.comp_fst μ)
  have h3 : Integrable (fun z : ℝ × ℝ =>
      ((2 * ψ (y + z.1 - x - z.2) - ψ (y - x - z.2)) - ψ (y + z.1 - x)) + ψ (y - x))
      (ν.prod μ) := h2.add (integrable_const _)
  have he (z : ℝ × ℝ) : pairingIntegrand ψ 0 x y z =
      (((2 * ψ (y + z.1 - x - z.2) - ψ (y - x - z.2)) - ψ (y + z.1 - x)) + ψ (y - x)) +
        ψ (x + z.2) := by
    simp only [pairingIntegrand, fourPoint, ↓reduceIte]
    ring
  have hi : Integrable (pairingIntegrand ψ 0 x y) (ν.prod μ) :=
    (h3.add (hD.comp_snd ν)).congr (Eventually.of_forall fun z => (he z).symm)
  refine ⟨hi, ?_⟩
  have heq := integral_congr_ae (μ := ν.prod μ) (Eventually.of_forall he)
  rw [heq, integral_add h3 (hD.comp_snd ν), integral_add h2 (integrable_const _),
    integral_sub h1 (hC.comp_fst μ), integral_sub (hA.const_mul 2) (hB.comp_snd ν),
    integral_const_mul, integral_fun_snd (fun γ => ψ (y - x - γ)),
    integral_fun_fst (fun η => ψ (y + η - x)), integral_fun_snd (fun γ => ψ (x + γ)),
    integral_const]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- A bounded replica test has the literal product reference-density formula;
Z, `eq:Q`, `eq:sign-kernel-convergence`. -/
theorem integral_replica_eq_density {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : ℝ≥0) (k : Fin 2) (x y : ℝ)
    (b : ℝ × ℝ → ℝ) (hm : Measurable b) (C : ℝ) (hb : ∀ z, |b z| ≤ C) :
    Integrable b (replicaMeasure M ε k x y) ∧
    Integrable (fun z => b z * (density M ε y k fullCutoff (zeroTilt β) z.1 *
      density M ε x 0 fullCutoff (zeroTilt β) z.2)) ((reference β k).prod (reference β 0)) ∧
    (∫ z, b z ∂replicaMeasure M ε k x y) =
      ∫ z, b z * (density M ε y k fullCutoff (zeroTilt β) z.1 *
        density M ε x 0 fullCutoff (zeroTilt β) z.2) ∂(reference β k).prod (reference β 0) := by
  have hμ : IsProbabilityMeasure (Q M ε y k) :=
    (truncatedQ_probability_provider M ε y k fullCutoff (zeroTilt β)).2
  have hν : IsProbabilityMeasure (Q M ε x 0) :=
    (truncatedQ_probability_provider M ε x 0 fullCutoff (zeroTilt β)).2
  have hR : IsProbabilityMeasure (replicaMeasure M ε k x y) := by unfold replicaMeasure; infer_instance
  have hs : SFinite (reference β k) := reference_sfinite β k
  have ht : SFinite (reference β 0) := reference_sfinite β 0
  have hp := endpoint_is_probability_density M ε y k
  have hq := endpoint_is_probability_density M ε x 0
  have hpm := (continuous_endpoint_density M ε y k).measurable.ennreal_ofReal
  have hqm := (continuous_endpoint_density M ε x 0).measurable.ennreal_ofReal
  refine ⟨(integrable_const C).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb z),
    (hp.2.1.mul_prod hq.2.1).bdd_mul hm.aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb z), ?_⟩
  change (∫ z, b z ∂((reference β k).withDensity _).prod ((reference β 0).withDensity _)) = _
  have hmul : Measurable (fun z : ℝ × ℝ =>
      ENNReal.ofReal (density M ε y k fullCutoff (zeroTilt β) z.1) *
        ENNReal.ofReal (density M ε x 0 fullCutoff (zeroTilt β) z.2)) :=
    (hpm.comp measurable_fst).mul (hqm.comp measurable_snd)
  rw [prod_withDensity hpm hqm, integral_withDensity_eq_integral_toReal_smul hmul
    (Eventually.of_forall fun z => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    change (ENNReal.ofReal (density M ε y k fullCutoff (zeroTilt β) z.1) *
      ENNReal.ofReal (density M ε x 0 fullCutoff (zeroTilt β) z.2)).toReal • b z = _
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp.1 _), ENNReal.toReal_ofReal (hq.1 _), smul_eq_mul, mul_comm]

/-- Bounded measurable replica tests are integrable for every finite law;
Z, `eq:sign-kernel-convergence`. -/
theorem integrable_bounded_test {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (f : α → ℝ) (hf : Measurable f) (C : ℝ)
    (hb : ∀ z, |f z| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb z)

end KPZHorizon.Zhang
