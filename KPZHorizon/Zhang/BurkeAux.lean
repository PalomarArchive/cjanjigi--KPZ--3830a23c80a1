module

public import PathLaws.Polymer.StationaryOneLevel.Basic
public import GaussianAnalysis.Exponential.Mixture
public import GaussianAnalysis.Exponential.BoundedGradientTest
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

@[expose] public section

/-! # Bounded pairing kernels
Z `eq:covariance-kernel` and `lem:covariance-kernel-limit`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

/-- A bounded primitive gives a bounded six-term pairing integrand;
Z, `eq:covariance-kernel`. -/
theorem abs_pairingIntegrand_le (ψ : ℝ → ℝ) (C : ℝ)
    (hψ : ∀ u, |ψ u| ≤ C) (k : Fin 2) (x y : ℝ) (z : ℝ × ℝ) :
    |pairingIntegrand ψ k x y z| ≤ 6 * C := by
  have hC : 0 ≤ C := (abs_nonneg (ψ 0)).trans (hψ 0)
  have hfour : |fourPoint ψ x y z.1 z.2| ≤ 4 * C := by
    unfold fourPoint
    calc
      _ ≤ |ψ (y + z.1 - x - z.2) - ψ (y - x - z.2) - ψ (y + z.1 - x)| +
          |ψ (y - x)| := abs_add_le _ _
      _ ≤ (|ψ (y + z.1 - x - z.2) - ψ (y - x - z.2)| +
          |ψ (y + z.1 - x)|) + |ψ (y - x)| := by gcongr; exact abs_sub _ _
      _ ≤ ((C + C) + C) + C :=
        add_le_add (add_le_add ((abs_sub _ _).trans (add_le_add (hψ _) (hψ _)))
          (hψ _)) (hψ _)
      _ = 4 * C := by ring
  have hb : |if k = 0 then fourPoint ψ x y z.1 z.2 else 0| ≤ 4 * C := by
    split
    · exact hfour
    · simpa only [abs_zero] using mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hC
  unfold pairingIntegrand
  calc
    _ ≤ |(if k = 0 then fourPoint ψ x y z.1 z.2 else 0) +
        ψ (y + z.1 - x - z.2)| + |ψ (x + z.2)| := abs_add_le _ _
    _ ≤ (4 * C + C) + C :=
      add_le_add ((abs_add_le _ _).trans (add_le_add hb (hψ _))) (hψ _)
    _ = 6 * C := by ring

/-- A measurable bounded primitive is integrable against any finite replica
law; Z, `eq:covariance-kernel`. -/
theorem integrable_pairingIntegrand (ψ : ℝ → ℝ) (hψ : Measurable ψ)
    (C : ℝ) (hbound : ∀ u, |ψ u| ≤ C) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ]
    (k : Fin 2) (x y : ℝ) : Integrable (pairingIntegrand ψ k x y) μ := by
  have hc : Measurable (pairingIntegrand ψ k x y) := by
    unfold pairingIntegrand fourPoint
    split <;> fun_prop
  exact (integrable_const (6 * C)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using abs_pairingIntegrand_le ψ C hbound k x y z)

/-- The literal mollified pairing is integrable for every model, scale and
pair of starting points; Z, `eq:covariance-kernel`. -/
theorem pairing_integrable {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : PositiveReal) (x y : ℝ) (k : Fin 2) :
    Integrable (pairingIntegrand (psi φ ε) k x y)
      (replicaMeasure M ⟨ε.val, ε.property.le⟩ k x y) := by
  have hμ : IsProbabilityMeasure (Q M ⟨ε.val, ε.property.le⟩ y k) :=
    (truncatedQ_probability_provider M _ y k fullCutoff (zeroTilt β)).2
  have hν : IsProbabilityMeasure (Q M ⟨ε.val, ε.property.le⟩ x 0) :=
    (truncatedQ_probability_provider M _ x 0 fullCutoff (zeroTilt β)).2
  have hp := φ.covariancePrimitive_properties_provider ε
  rw [psi_eq_covariancePrimitive_provider]
  unfold replicaMeasure
  exact integrable_pairingIntegrand _ hp.2.1.continuous.measurable (1 / 2) hp.2.2.2.2.1 _ k x y

/-- The mollified covariance kernel on the actual model and positive-scale
domain, with its replica-integrability guard; Z, `eq:covariance-kernel`. -/
noncomputable def mollifiedCovarianceKernel {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : PositiveReal) (k : Fin 2) (x y : ℝ) : ℝ :=
  pairingKernel M ⟨ε.val, ε.property.le⟩ k x y ⟨psi φ ε, pairing_integrable M ε x y k⟩

/-- Evaluating the named kernel is independent of the integrability witness;
Z, `eq:covariance-kernel`. -/
theorem mollifiedCovarianceKernel_eq {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : PositiveReal) (k : Fin 2) (x y : ℝ)
    (hi : Integrable (pairingIntegrand (psi φ ε) k x y)
      (replicaMeasure M ⟨ε.val, ε.property.le⟩ k x y)) :
    mollifiedCovarianceKernel M ε k x y =
      pairingKernel M ⟨ε.val, ε.property.le⟩ k x y ⟨psi φ ε, hi⟩ := rfl

/-- The deterministic bound on the mollified pairing kernel is independent
of the paths and the scale; Z, `lem:covariance-kernel-limit`. -/
theorem abs_pairingKernel_le_three {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : PositiveReal) (x y : ℝ) (k : Fin 2)
    (hpair : Integrable (pairingIntegrand (psi φ ε) k x y)
      (replicaMeasure M ⟨ε.val, ε.property.le⟩ k x y)) :
    |pairingKernel M ⟨ε.val, ε.property.le⟩ k x y ⟨psi φ ε, hpair⟩| ≤ 3 := by
  have hμ : IsProbabilityMeasure (Q M ⟨ε.val, ε.property.le⟩ y k) :=
    (truncatedQ_probability_provider M _ y k fullCutoff (zeroTilt β)).2
  have hν : IsProbabilityMeasure (Q M ⟨ε.val, ε.property.le⟩ x 0) :=
    (truncatedQ_probability_provider M _ x 0 fullCutoff (zeroTilt β)).2
  have hb (z : ℝ × ℝ) : |pairingIntegrand (psi φ ε) k x y z| ≤ 3 := by
    rw [psi_eq_covariancePrimitive_provider]
    convert abs_pairingIntegrand_le _ (1 / 2)
      (φ.covariancePrimitive_properties_provider ε).2.2.2.2.1 k x y z using 1
    norm_num
  change |∫ z, pairingIntegrand (psi φ ε) k x y z ∂
    (Q M ⟨ε.val, ε.property.le⟩ y k).prod (Q M ⟨ε.val, ε.property.le⟩ x 0)| ≤ 3
  simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one,
    mul_one] using
    norm_integral_le_of_norm_le_const (μ := (Q M ⟨ε.val, ε.property.le⟩ y k).prod
      (Q M ⟨ε.val, ε.property.le⟩ x 0)) (f := pairingIntegrand (psi φ ε) k x y)
      (C := 3) (Eventually.of_forall fun z => by
      simpa only [Real.norm_eq_abs] using hb z)

/-- Swapping two identically distributed replicas annihilates an odd function
of their difference; Z, `eq:diagonal-kernel-limit`. -/
theorem integral_odd_replica_difference (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (ψ : ℝ → ℝ) (hodd : Function.Odd ψ)
    (hi : Integrable (fun z : ℝ × ℝ => ψ (z.1 - z.2)) (μ.prod μ)) :
    Integrable (fun z : ℝ × ℝ => ψ (z.1 - z.2)) (μ.prod μ) ∧
      (∫ z : ℝ × ℝ, ψ (z.1 - z.2) ∂μ.prod μ) = 0 := by
  -- Product-measure symmetry reverses the difference.
  have hs := integral_prod_swap (μ := μ) (ν := μ) (fun z : ℝ × ℝ => ψ (z.1 - z.2))
  have he : (fun z : ℝ × ℝ => ψ (z.swap.1 - z.swap.2)) =
      fun z : ℝ × ℝ => -ψ (z.1 - z.2) := by
    funext z
    change ψ (z.2 - z.1) = -ψ (z.1 - z.2)
    rw [show z.2 - z.1 = -(z.1 - z.2) by ring, hodd]
  rw [he, integral_neg] at hs
  exact ⟨hi, by linarith only [hs]⟩

/-- On the level-zero spatial diagonal only the terminal anchor survives
replica exchange; Z, `eq:diagonal-kernel-limit`. -/
theorem diagonal_pairing_eq_anchor {β : PositiveReal} {φ : ℝ → ℝ}
    (M : Model β φ) (ε : ℝ≥0) (x : ℝ) (ψ : ℝ → ℝ)
    (hc : Measurable ψ) (hodd : Function.Odd ψ) (C : ℝ) (hb : ∀ u, |ψ u| ≤ C) :
    ∃ hpair : Integrable (pairingIntegrand ψ 0 x x) (replicaMeasure M ε 0 x x),
      Integrable (fun γ => ψ (x + γ)) (Q M ε x 0) ∧
      pairingKernel M ε 0 x x ⟨ψ, hpair⟩ = ∫ γ, ψ (x + γ) ∂Q M ε x 0 := by
  have hμ : IsProbabilityMeasure (Q M ε x 0) :=
    (truncatedQ_probability_provider M ε x 0 fullCutoff (zeroTilt β)).2
  have hzero : ψ 0 = 0 := by
    have h := hodd 0
    rw [neg_zero] at h
    linarith only [h]
  -- Each summand is measurable and bounded against a probability measure.
  have hi (f : ℝ → ℝ) (hf : Continuous f) : Integrable (fun γ => ψ (f γ)) (Q M ε x 0) :=
    (integrable_const C).mono' (hc.comp hf.measurable).aestronglyMeasurable
      (Eventually.of_forall fun γ => by simpa only [Real.norm_eq_abs] using hb (f γ))
  have ha := hi (fun γ => x + γ) (continuous_const.add continuous_id)
  have hid : Integrable (fun z : ℝ × ℝ => ψ (z.1 - z.2))
      ((Q M ε x 0).prod (Q M ε x 0)) :=
    (integrable_const C).mono' (hc.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb _)
  have hleft := (hi id continuous_id).comp_fst (Q M ε x 0)
  have hright := (hi id continuous_id).comp_snd (Q M ε x 0)
  simp only [id_eq] at hleft hright
  have hpair : Integrable (pairingIntegrand ψ 0 x x) (replicaMeasure M ε 0 x x) := by
    unfold replicaMeasure
    exact integrable_pairingIntegrand ψ hc C hb _ 0 x x
  refine ⟨hpair, ha, ?_⟩
  have he (z : ℝ × ℝ) : pairingIntegrand ψ 0 x x z =
      (2 * ψ (z.1 - z.2) + ψ z.2 - ψ z.1) + ψ (x + z.2) := by
    simp only [pairingIntegrand, ↓reduceIte, fourPoint,
      add_sub_cancel_left, sub_self, hzero, zero_sub, hodd z.2]
    ring
  -- The odd difference cancels, and the two marginal terms cancel each other.
  change (∫ z, pairingIntegrand ψ 0 x x z ∂(Q M ε x 0).prod (Q M ε x 0)) = _
  simp_rw [he]
  have hsum : Integrable (fun z : ℝ × ℝ => 2 * ψ (z.1 - z.2) + ψ z.2 - ψ z.1)
      ((Q M ε x 0).prod (Q M ε x 0)) := ((hid.const_mul 2).add hright).sub hleft
  have hsum' : Integrable (fun z : ℝ × ℝ => 2 * ψ (z.1 - z.2) + ψ z.2)
      ((Q M ε x 0).prod (Q M ε x 0)) := (hid.const_mul 2).add hright
  rw [integral_add hsum
    (ha.comp_snd (Q M ε x 0)), integral_sub hsum' hleft,
    integral_add (hid.const_mul 2) hright, integral_const_mul,
    (integral_odd_replica_difference _ ψ hodd hid).2, integral_fun_fst, integral_fun_snd,
    integral_fun_snd (fun γ => ψ (x + γ))]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul,
    mul_zero, zero_add, sub_self]

/-- A compact uniform error inherits a common pointwise bound;
Z, `lem:covariance-kernel-limit`. -/
theorem compactError_le_of_abs_sub_le (K : Set ℝ) (f g : ℝ → ℝ) (C : ℝ)
    (h : ∀ x ∈ K, |f x - g x| ≤ C) :
    compactError K f g ≤ ENNReal.ofReal C := iSup_le fun x => ENNReal.ofReal_le_ofReal (h x.val x.property)

/-- Uniformly bounded nonnegative errors converging almost surely have all
positive finite moments converging to zero; the last step of Z,
`lem:covariance-kernel-limit`. -/
theorem bounded_error_moments {Ω ι : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (l : Filter ι) [l.IsCountablyGenerated]
    (e : ι → Ω → ℝ≥0∞) (C : ℝ≥0∞) (hC : C ≠ ∞)
    (he : ∀ i, AEMeasurable (e i) P) (hb : ∀ i ω, e i ω ≤ C)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun i => e i ω) l (𝓝 0)) (p : ℝ) (hp : 0 < p) :
    (∀ i, AEMeasurable (fun ω => e i ω ^ p) P ∧
      (∫⁻ ω, e i ω ^ p ∂P) < ∞) ∧
    Tendsto (fun i => ∫⁻ ω, e i ω ^ p ∂P) l (𝓝 0) := by
  have hm (i : ι) : AEMeasurable (fun ω => e i ω ^ p) P :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable (he i)
  have hbound (i : ι) (ω : Ω) : e i ω ^ p ≤ C ^ p :=
    ENNReal.rpow_le_rpow (hb i ω) hp.le
  have hfin : (∫⁻ _ : Ω, C ^ p ∂P) < ∞ := by
    simpa only [lintegral_const, measure_univ, mul_one] using
      ENNReal.rpow_lt_top_of_nonneg hp.le hC
  refine ⟨fun i => ⟨hm i, (lintegral_mono (hbound i)).trans_lt hfin⟩, ?_⟩
  -- The deterministic bound dominates the powers as well as the errors.
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun i => e i ω ^ p) l (𝓝 0) := hl.mono fun ω hω => by
    simpa only [ENNReal.zero_rpow_of_pos hp] using hω.ennrpow_const p
  simpa only [lintegral_zero] using
    tendsto_lintegral_filter_of_dominated_convergence' (fun _ : Ω => C ^ p)
      (Eventually.of_forall hm) (Eventually.of_forall fun i => Eventually.of_forall (hbound i))
      hfin.ne hlim

/-- An `L¹` change of density controls every bounded test integral;
Z, `eq:sign-kernel-convergence`. -/
theorem integral_density_change_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (f g ψ : Ω → ℝ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hψ : AEStronglyMeasurable ψ μ) (C : ℝ) (hb : ∀ᵐ ω ∂μ, |ψ ω| ≤ C) :
    Integrable (fun ω => ψ ω * f ω) μ ∧
    Integrable (fun ω => ψ ω * g ω) μ ∧
    Integrable (fun ω => |f ω - g ω|) μ ∧
    |(∫ ω, ψ ω * f ω ∂μ) - ∫ ω, ψ ω * g ω ∂μ| ≤
      C * ∫ ω, |f ω - g ω| ∂μ := by
  have hn : ∀ᵐ ω ∂μ, ‖ψ ω‖ ≤ C := by simpa only [Real.norm_eq_abs] using hb
  have hif := hf.bdd_mul hψ hn
  have hig := hg.bdd_mul hψ hn
  have hid : Integrable (fun ω => C * |f ω - g ω|) μ := (hf.sub hg).abs.const_mul C
  refine ⟨hif, hig, (hf.sub hg).abs, ?_⟩
  -- Apply the integral norm bound to the difference before taking its absolute value.
  rw [← integral_sub hif hig, ← integral_const_mul]
  rw [← Real.norm_eq_abs (∫ ω, ψ ω * f ω - ψ ω * g ω ∂μ)]
  apply norm_integral_le_of_norm_le hid
  filter_upwards [hb] with ω hω
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right hω (abs_nonneg _)

/-- The upper path is continuous for every model; Z, `eq:top-process`. -/
theorem continuous_topProcess {β : PositiveReal} {φ : ℝ → ℝ}
    (M : Model β φ) (c : ℝ) : Continuous (topProcess M c) := continuous_const.sub ((M.property.1 1).comp
    (continuous_const.sub NNReal.continuous_coe))

/-- The upper horizontal process is standard Brownian by deterministic
reanchoring and sign symmetry; Z, `cor:Burke`, `eq:top-process`. -/
theorem top_process_isBrownian {β : PositiveReal} {φ : ℝ → ℝ}
    (P : Measure (Model β φ))
    (hB : IsTwoSidedBrownianReal (fun M => originalPath M 1) P) (c : ℝ) :
    IsBrownianReal (fun s M => topProcess M c s) P := by
  -- The backward half of the reanchored path is Brownian, and so is its negative.
  have h := (hB.reanchor_provider c).1.2.1.neg
  have he : (fun s M => topProcess M c s) =
      -(fun s : ℝ≥0 => fun M : Model β φ => reanchorPath c (originalPath M 1) (-(s : ℝ))) := by
    funext s M
    change M.val 1 c - M.val 1 (c - s.val) =
      -(M.val 1 (-s.val + c) - M.val 1 c)
    rw [show -s.val + c = c - s.val by ring]
    ring
  rw [he]
  exact h

/-- The upper path is measurable as a process, so bounded Borel tests of its
finite meshes are measurable; Z, `eq:upper-path-variables`. -/
theorem measurable_topProcess {β : PositiveReal} {φ : ℝ → ℝ} (c : ℝ) :
    Measurable (fun M : Model β φ => topProcess M c) :=
  Measurable.of_eval fun s => ((ContinuousMap.measurable_eval c).comp (measurable_originalPath 1)).sub
    ((ContinuousMap.measurable_eval (c - s.val)).comp (measurable_originalPath 1))

/-- Every upper mesh vector is measurable; Z, `eq:upper-path-variables`. -/
theorem measurable_upperVariables {β : PositiveReal} {φ : ℝ → ℝ} {p : ℕ}
    (c : ℝ) (s t : Fin p → ℝ≥0) :
    Measurable (fun M : Model β φ => upperVariables M c s t) :=
  Measurable.of_eval fun r => ((measurable_pi_apply (t r)).comp (measurable_topProcess c)).sub
    ((measurable_pi_apply (s r)).comp (measurable_topProcess c))

/-- The entrance-probability kernel has a deterministic uniform bound;
Z, `lem:covariance-kernel-limit`. -/
theorem abs_limitKernel_le_three_halves {β : PositiveReal} {φ : ℝ → ℝ}
    (M : Model β φ) (k : Fin 2) (x y : ℝ) : |limitKernel M k x y| ≤ 3 / 2 := by
  have hμ : IsProbabilityMeasure (Q M 0 x 0) :=
    (truncatedQ_probability_provider M 0 x 0 fullCutoff (zeroTilt β)).2
  have ha0 : 0 ≤ terminalProbability M 0 x := ENNReal.toReal_nonneg
  have hb0 : 0 ≤ entranceProbability M 0 x y k := ENNReal.toReal_nonneg
  have ha1 : terminalProbability M 0 x ≤ 1 := measureReal_le_one
  have hb1 : entranceProbability M 0 x y k ≤ 1 := measureReal_le_one
  have hd : |terminalProbability M 0 x - entranceProbability M 0 x y k| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [ha0, hb1], by linarith only [ha1, hb0]⟩
  have hc : |if y = x ∧ k = 0 then (1 / 2 : ℝ) else 0| ≤ 1 / 2 := by
    split <;> norm_num
  exact (abs_sub _ _).trans ((add_le_add hd hc).trans_eq (by norm_num))

/-- The compact-uniform pairing error is bounded independently of the random
paths, scale, level and compact; Z, `lem:covariance-kernel-limit`. -/
theorem pairing_compactError_le {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : PositiveReal) (k : Fin 2) (y : ℝ) (K : Set ℝ)
    (hpair : ∀ x, Integrable (pairingIntegrand (psi φ ε) k x y)
      (replicaMeasure M ⟨ε.val, ε.property.le⟩ k x y)) :
    compactError K (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x y
      ⟨psi φ ε, hpair x⟩) (fun x => limitKernel M k x y) ≤ ENNReal.ofReal (9 / 2) := by
  apply compactError_le_of_abs_sub_le
  intro x _
  exact (abs_sub _ _).trans ((add_le_add (abs_pairingKernel_le_three M ε x y k (hpair x))
    (abs_limitKernel_le_three_halves M k x y)).trans_eq (by norm_num))

/-- The diagonal errors have the same deterministic bound even though both
starting points move; Z, `eq:diagonal-kernel-limit`. -/
theorem diagonal_pairing_compactError_le {β : PositiveReal} {φ : RealMollifier}
    (M : Model β φ.toFun) (ε : PositiveReal) (k : Fin 2) (K : Set ℝ)
    (hpair : ∀ x, Integrable (pairingIntegrand (psi φ ε) k x x)
      (replicaMeasure M ⟨ε.val, ε.property.le⟩ k x x)) :
    compactError K (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x x
      ⟨psi φ ε, hpair x⟩) (fun x => limitKernel M k x x) ≤ ENNReal.ofReal (9 / 2) := by
  apply compactError_le_of_abs_sub_le
  intro x _
  exact (abs_sub _ _).trans ((add_le_add (abs_pairingKernel_le_three M ε x x k (hpair x))
    (abs_limitKernel_le_three_halves M k x x)).trans_eq (by norm_num))

/-- Two bounded tests agreeing outside a small measurable set have close
expectations; the small-diagonal step of Z, `eq:sign-kernel-convergence`. -/
theorem integral_difference_on_small_set {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f g : Ω → ℝ)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (C : ℝ) (hfb : ∀ᵐ ω ∂μ, |f ω| ≤ C)
    (hgb : ∀ᵐ ω ∂μ, |g ω| ≤ C) (s : Set Ω) (hs : MeasurableSet s)
    (he : ∀ᵐ ω ∂μ, ω ∉ s → f ω = g ω) :
    Integrable f μ ∧ Integrable g μ ∧
      |(∫ ω, f ω ∂μ) - ∫ ω, g ω ∂μ| ≤ 2 * C * (μ s).toReal := by
  have hif : Integrable f μ := (integrable_const C).mono' hf (by
    simpa only [Real.norm_eq_abs] using hfb)
  have hig : Integrable g μ := (integrable_const C).mono' hg (by
    simpa only [Real.norm_eq_abs] using hgb)
  have hi : Integrable (s.indicator (fun _ : Ω => 2 * C)) μ :=
    (integrable_const (2 * C)).indicator hs
  refine ⟨hif, hig, ?_⟩
  rw [← integral_sub hif hig, ← Real.norm_eq_abs (∫ ω, f ω - g ω ∂μ)]
  have hb : ∀ᵐ ω ∂μ, ‖f ω - g ω‖ ≤ s.indicator (fun _ => 2 * C) ω := by
    filter_upwards [hfb, hgb, he] with ω hfω hgω heω
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ s
    · rw [indicator_of_mem hω]
      exact (abs_sub _ _).trans ((add_le_add hfω hgω).trans_eq (by ring))
    · rw [indicator_of_notMem hω, heω hω, sub_self, abs_zero]
  have h := norm_integral_le_of_norm_le hi hb
  rw [integral_indicator_const _ hs] at h
  simpa only [measureReal_def, smul_eq_mul, mul_comm] using h

-- ERRATUM ZH-E8: The unrestricted sign identity includes its equality term.
/-- The corrected sign-to-indicator identity in Z,
`eq:mixed-sign-identification`; equality is removed only after atomlessness. -/
theorem half_sign_provider (u : ℝ) :
    (1 / 2 : ℝ) * SignType.sign u =
      (if 0 < u then 1 else 0) - 1 / 2 + (if u = 0 then 1 / 2 else 0) := by
  -- Keep the equality case until atomlessness has been used.
  rcases lt_trichotomy u 0 with hu | hu | hu
  · simp only [sign_neg hu, SignType.coe_neg, SignType.coe_one,
      not_lt.mpr hu.le, ↓reduceIte, hu.ne, zero_sub, add_zero]
    ring
  · subst u
    norm_num
  · simp only [sign_pos hu, SignType.coe_one, hu, ↓reduceIte,
      hu.ne', add_zero]
    ring

-- ERRATUM ZH-E8: At the terminal level the upper replica is the point mass at zero.
/-- The terminal-level pairing is computed directly, with no upper-tail switch;
Z, `eq:covariance-kernel`, `eq:mixed-sign-identification`. -/
theorem terminal_pairing_provider
    {β : PositiveReal} {φ : RealMollifier} (M : Model β φ.toFun) (ε : PositiveReal) (x y : ℝ) :
    ∃ hpair : Integrable (pairingIntegrand (psi φ ε) 1 x y)
      (replicaMeasure M ⟨ε.val, ε.property.le⟩ 1 x y),
      Integrable (fun γ => psi φ ε (y - x - γ) + psi φ ε (x + γ))
        (Q M ⟨ε.val, ε.property.le⟩ x 0) ∧
      pairingKernel M ⟨ε.val, ε.property.le⟩ 1 x y ⟨psi φ ε, hpair⟩ =
        ∫ γ, psi φ ε (y - x - γ) + psi φ ε (x + γ)
          ∂Q M ⟨ε.val, ε.property.le⟩ x 0 := by
  -- Boundedness of the primitive supplies all the literal integral guards.
  have hpair := pairing_integrable M ε x y 1
  have hμ : IsProbabilityMeasure (Q M ⟨ε.val, ε.property.le⟩ x 0) :=
    (truncatedQ_probability_provider M _ x 0 fullCutoff (zeroTilt β)).2
  have hν : IsProbabilityMeasure (Q M ⟨ε.val, ε.property.le⟩ y 1) :=
    (truncatedQ_probability_provider M _ y 1 fullCutoff (zeroTilt β)).2
  have hp := φ.covariancePrimitive_properties_provider ε
  have hc : Continuous (psi φ ε) := by
    rw [psi_eq_covariancePrimitive_provider]
    exact hp.2.1.continuous
  have hb (u : ℝ) : |psi φ ε u| ≤ 1 / 2 := by
    rw [psi_eq_covariancePrimitive_provider]
    exact hp.2.2.2.2.1 u
  have hi : Integrable (fun γ => psi φ ε (y - x - γ) + psi φ ε (x + γ))
      (Q M ⟨ε.val, ε.property.le⟩ x 0) := by
    apply (integrable_const (1 : ℝ)).mono'
      (((hc.comp (continuous_const.sub continuous_id)).add
        (hc.comp (continuous_const.add continuous_id))).aestronglyMeasurable)
    exact Eventually.of_forall fun γ => by
      rw [Real.norm_eq_abs]
      change |psi φ ε (y - x - γ) + psi φ ε (x + γ)| ≤ 1
      exact (abs_add_le _ _).trans (by linarith only [hb (y - x - γ), hb (x + γ)])
  refine ⟨hpair, hi, ?_⟩
  -- At terminal level the first replica is the deterministic endpoint zero.
  have ht := (terminal_level_provider M ⟨ε.val, ε.property.le⟩ y).2.2
  unfold pairingKernel replicaMeasure
  rw [integral_prod _ hpair, ht, integral_dirac]
  simp only [pairingIntegrand, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte,
    zero_add, add_zero]

/-- Under an atomless probability measure the equality term disappears only
after integration; Z, `eq:mixed-sign-identification`, corrected by ZH-E8. -/
theorem integral_half_sign_add (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (a : ℝ) :
    Integrable (fun γ => (1 / 2 : ℝ) * SignType.sign (a + γ)) μ ∧
      (∫ γ, (1 / 2 : ℝ) * SignType.sign (a + γ) ∂μ) =
        (μ (Ioi (-a))).toReal - 1 / 2 := by
  have hi : Integrable ((Ioi (-a)).indicator (fun _ : ℝ => (1 : ℝ))) μ :=
    (integrable_const 1).indicator measurableSet_Ioi
  have he : (fun γ => (1 / 2 : ℝ) * SignType.sign (a + γ)) =ᵐ[μ]
      fun γ => (Ioi (-a)).indicator (fun _ : ℝ => (1 : ℝ)) γ - 1 / 2 := by
    -- The sole excluded point has zero mass.
    filter_upwards [μ.ae_ne (-a)] with γ hγ
    have hne : a + γ ≠ 0 := by intro h; apply hγ; linarith only [h]
    rw [half_sign_provider, ite_eq_right hne, add_zero]
    have hlt : 0 < a + γ ↔ -a < γ := by
      constructor <;> intro h <;> linarith only [h]
    simp only [indicator_apply, mem_Ioi, hlt]
  refine ⟨(hi.sub (integrable_const (1 / 2 : ℝ))).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_sub hi (integrable_const (1 / 2 : ℝ)),
    integral_indicator measurableSet_Ioi]
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_def,
    Measure.restrict_apply_univ, measure_univ, ENNReal.toReal_one, one_mul]

/-- The terminal-level limit is a difference of the same shifted sign
expectations at every pair of spatial points; Z, `eq:mixed-sign-identification`. -/
theorem terminal_limit_eq_sign {β : PositiveReal} {φ : ℝ → ℝ}
    (M : Model β φ) (x y : ℝ) :
    Integrable (fun γ => (1 / 2 : ℝ) * SignType.sign (x + γ)) (Q M 0 x 0) ∧
    Integrable (fun γ => (1 / 2 : ℝ) * SignType.sign (x - y + γ)) (Q M 0 x 0) ∧
    limitKernel M 1 x y =
      (∫ γ, (1 / 2 : ℝ) * SignType.sign (x + γ) ∂Q M 0 x 0) -
        ∫ γ, (1 / 2 : ℝ) * SignType.sign (x - y + γ) ∂Q M 0 x 0 := by
  have hμ : IsProbabilityMeasure (Q M 0 x 0) :=
    (truncatedQ_probability_provider M 0 x 0 fullCutoff (zeroTilt β)).2
  have hatom : NullSingletonClass (Q M 0 x 0) := (endpoint_atomless_provider M 0 x).2
  obtain ⟨ha, hea⟩ := integral_half_sign_add (Q M 0 x 0) x
  obtain ⟨hb, heb⟩ := integral_half_sign_add (Q M 0 x 0) (x - y)
  refine ⟨ha, hb, ?_⟩
  simp only [hea, heb, limitKernel, terminalProbability, entranceProbability,
    show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, and_false, sub_zero, neg_sub, Ioi]
  ring
/-- The corrected terminal sign kernel gives the entrance-probability
expression even at a spatial coincidence; Z, `eq:mixed-sign-identification`. -/
theorem terminal_sign_pairing {β : PositiveReal} {φ : ℝ → ℝ}
    (M : Model β φ) (x y : ℝ) :
    Integrable (fun γ => (1 / 2 : ℝ) * SignType.sign (y - x - γ) +
      (1 / 2 : ℝ) * SignType.sign (x + γ)) (Q M 0 x 0) ∧
      (∫ γ, (1 / 2 : ℝ) * SignType.sign (y - x - γ) +
        (1 / 2 : ℝ) * SignType.sign (x + γ) ∂Q M 0 x 0) = limitKernel M 1 x y := by
  obtain ⟨ha, hb, he⟩ := terminal_limit_eq_sign M x y
  have hf (γ : ℝ) : (1 / 2 : ℝ) * SignType.sign (y - x - γ) +
      (1 / 2 : ℝ) * SignType.sign (x + γ) = (1 / 2 : ℝ) * SignType.sign (x + γ) -
        (1 / 2 : ℝ) * SignType.sign (x - y + γ) := by
    rw [show y - x - γ = -(x - y + γ) by ring, Left.sign_neg, SignType.coe_neg]
    ring
  simp_rw [hf]
  exact ⟨ha.sub hb, by rw [integral_sub ha hb, ← he]⟩

/-- At level zero on the spatial diagonal, replica symmetry and atomlessness
identify the sign kernel with its half-weight limit; Z, `eq:diagonal-kernel-limit`. -/
theorem diagonal_sign_pairing {β : PositiveReal} {φ : ℝ → ℝ}
    (M : Model β φ) (x : ℝ) :
    ∃ hpair : Integrable
      (pairingIntegrand (fun u => (1 / 2 : ℝ) * SignType.sign u) 0 x x)
      (replicaMeasure M 0 0 x x),
      pairingKernel M 0 0 x x ⟨fun u => (1 / 2 : ℝ) * SignType.sign u, hpair⟩ =
        limitKernel M 0 x x := by
  have hμ : IsProbabilityMeasure (Q M 0 x 0) :=
    (truncatedQ_probability_provider M 0 x 0 fullCutoff (zeroTilt β)).2
  have hatom : NullSingletonClass (Q M 0 x 0) := (endpoint_atomless_provider M 0 x).2
  have hm : Measurable (fun u : ℝ => (1 / 2 : ℝ) * SignType.sign u) := by
    simp_rw [half_sign_provider]
    have hm1 : Measurable (fun u : ℝ => if 0 < u then (1 : ℝ) else 0) :=
      Measurable.ite measurableSet_Ioi measurable_const measurable_const
    have hm0 : Measurable (fun u : ℝ => if u = 0 then (1 / 2 : ℝ) else 0) :=
      Measurable.ite (isClosed_eq continuous_id continuous_const).measurableSet
        measurable_const measurable_const
    exact (hm1.sub measurable_const).add hm0
  have ho : Function.Odd (fun u : ℝ => (1 / 2 : ℝ) * SignType.sign u) := by
    intro u
    change (1 / 2 : ℝ) * SignType.sign (-u) = -((1 / 2 : ℝ) * SignType.sign u)
    rw [Left.sign_neg, SignType.coe_neg]
    ring
  have hb (u : ℝ) : |(1 / 2 : ℝ) * SignType.sign u| ≤ 1 / 2 := by
    rcases lt_trichotomy u 0 with hu | hu | hu
    · norm_num [sign_neg hu]
    · subst u; norm_num
    · norm_num [sign_pos hu]
  -- Swap the replicas before converting the surviving anchor to a probability.
  obtain ⟨hpair, _, he⟩ := diagonal_pairing_eq_anchor M 0 x _ hm ho (1 / 2) hb
  refine ⟨hpair, he.trans ?_⟩
  rw [(integral_half_sign_add (Q M 0 x 0) x).2]
  simp only [limitKernel, terminalProbability, entranceProbability, sub_self,
    ↓reduceIte, lt_self_iff_false, Set.ofPred_false, measure_empty, ENNReal.toReal_zero,
    sub_zero, and_self]
  rfl

/-- Exchanging the two starts reverses every non-anchor term of an odd
pairing integrand; Z, `eq:same-level-sign-identification`. -/
theorem pairingIntegrand_swap_add (ψ : ℝ → ℝ) (hodd : Function.Odd ψ)
    (x y : ℝ) (z : ℝ × ℝ) :
    pairingIntegrand ψ 0 x y z + pairingIntegrand ψ 0 y x z.swap =
      ψ (x + z.2) + ψ (y + z.1) := by
  simp only [pairingIntegrand, fourPoint, ↓reduceIte, Prod.swap]
  rw [show x + z.2 - y - z.1 = -(y + z.1 - x - z.2) by ring,
    show x - y - z.1 = -(y + z.1 - x) by ring,
    show x + z.2 - y = -(y - x - z.2) by ring,
    show x - y = -(y - x) by ring,
    hodd (y + z.1 - x - z.2), hodd (y + z.1 - x),
    hodd (y - x - z.2), hodd (y - x)]
  ring

/-- Replica exchange relates the two level-zero kernels through their
terminal anchors; Z, `eq:same-level-sign-identification`. -/
theorem pairing_zero_swap {β : PositiveReal} {φ : ℝ → ℝ}
    (M : Model β φ) (ε : ℝ≥0) (x y : ℝ) (ψ : ℝ → ℝ)
    (hm : Measurable ψ) (ho : Function.Odd ψ) (C : ℝ) (hb : ∀ t, |ψ t| ≤ C)
    (hxy : Integrable (pairingIntegrand ψ 0 x y) (replicaMeasure M ε 0 x y))
    (hyx : Integrable (pairingIntegrand ψ 0 y x) (replicaMeasure M ε 0 y x)) :
    Integrable (fun γ => ψ (x + γ)) (Q M ε x 0) ∧
    Integrable (fun η => ψ (y + η)) (Q M ε y 0) ∧
    pairingKernel M ε 0 x y ⟨ψ, hxy⟩ + pairingKernel M ε 0 y x ⟨ψ, hyx⟩ =
      (∫ γ, ψ (x + γ) ∂Q M ε x 0) + ∫ η, ψ (y + η) ∂Q M ε y 0 := by
  have hμ : IsProbabilityMeasure (Q M ε x 0) :=
    (truncatedQ_probability_provider M ε x 0 fullCutoff (zeroTilt β)).2
  have hν : IsProbabilityMeasure (Q M ε y 0) :=
    (truncatedQ_probability_provider M ε y 0 fullCutoff (zeroTilt β)).2
  have hx : Integrable (fun γ => ψ (x + γ)) (Q M ε x 0) :=
    (integrable_const C).mono' (hm.comp (measurable_const.add measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun γ => by simpa only [Real.norm_eq_abs] using hb (x + γ))
  have hy : Integrable (fun η => ψ (y + η)) (Q M ε y 0) :=
    (integrable_const C).mono' (hm.comp (measurable_const.add measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun η => by simpa only [Real.norm_eq_abs] using hb (y + η))
  refine ⟨hx, hy, ?_⟩
  change Integrable (pairingIntegrand ψ 0 x y) ((Q M ε y 0).prod (Q M ε x 0)) at hxy
  change Integrable (pairingIntegrand ψ 0 y x) ((Q M ε x 0).prod (Q M ε y 0)) at hyx
  have hswap : Integrable (fun z : ℝ × ℝ => pairingIntegrand ψ 0 y x z.swap)
      ((Q M ε y 0).prod (Q M ε x 0)) := hyx.swap
  change (∫ z, pairingIntegrand ψ 0 x y z ∂(Q M ε y 0).prod (Q M ε x 0)) +
    (∫ z, pairingIntegrand ψ 0 y x z ∂(Q M ε x 0).prod (Q M ε y 0)) = _
  rw [← integral_prod_swap (μ := Q M ε x 0) (ν := Q M ε y 0)
    (pairingIntegrand ψ 0 y x), ← integral_add hxy hswap]
  have he := integral_congr_ae (μ := (Q M ε y 0).prod (Q M ε x 0))
    (Eventually.of_forall fun z => pairingIntegrand_swap_add ψ ho x y z)
  rw [he, integral_add (hx.comp_snd (Q M ε y 0)) (hy.comp_fst (Q M ε x 0)),
    integral_fun_snd (fun γ => ψ (x + γ)), integral_fun_fst (fun η => ψ (y + η))]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]

/-- Uniform control of the inner replica and a bound for changing the outer
law control the product integral; Z, `eq:sign-kernel-convergence`. -/
theorem two_replica_integral_error (μ₀ μ₁ ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (F G : ℝ × ℝ → ℝ) (hF : Integrable F (μ₁.prod ν₁))
    (hG : Integrable G (μ₀.prod ν₀)) (hG₁ : Integrable G (μ₁.prod ν₀)) (δ τ : ℝ)
    (hinner : ∀ a, Integrable (fun b => F (a, b)) ν₁ ∧
      Integrable (fun b => G (a, b)) ν₀ ∧
      |(∫ b, F (a, b) ∂ν₁) - ∫ b, G (a, b) ∂ν₀| ≤ δ)
    (houter : |(∫ a, ∫ b, G (a, b) ∂ν₀ ∂μ₁) - ∫ a, ∫ b, G (a, b) ∂ν₀ ∂μ₀| ≤ τ) :
    |(∫ z, F z ∂μ₁.prod ν₁) - ∫ z, G z ∂μ₀.prod ν₀| ≤ δ + τ := by
  have hb : |(∫ a, ∫ b, F (a, b) ∂ν₁ ∂μ₁) - ∫ a, ∫ b, G (a, b) ∂ν₀ ∂μ₁| ≤ δ := by
    rw [← integral_sub hF.integral_prod_left hG₁.integral_prod_left]
    have h := norm_integral_le_of_norm_le_const (μ := μ₁)
      (f := fun a => (∫ b, F (a, b) ∂ν₁) - ∫ b, G (a, b) ∂ν₀)
      (C := δ) (Eventually.of_forall fun a => by
        simpa only [Real.norm_eq_abs] using (hinner a).2.2)
    simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using h
  rw [integral_prod _ hF, integral_prod _ hG]
  exact (abs_sub_le _ (∫ a, ∫ b, G (a, b) ∂ν₀ ∂μ₁) _).trans (add_le_add hb houter)

/-- The scalar error bound for the five-term pairing expansion;
Z, `eq:sign-kernel-convergence`. -/
theorem pairing_expansion_error (A B C D E a b c d e r s t u v : ℝ)
    (hA : |A - a| ≤ r) (hB : |B - b| ≤ s) (hC : |C - c| ≤ t)
    (hD : |D - d| ≤ u) (hE : |E - e| ≤ v) :
    |(2 * A - B - C + D + E) - (2 * a - b - c + d + e)| ≤ 2 * r + s + t + u + v := by
  obtain ⟨hA₁, hA₂⟩ := abs_le.mp hA
  obtain ⟨hB₁, hB₂⟩ := abs_le.mp hB
  obtain ⟨hC₁, hC₂⟩ := abs_le.mp hC
  obtain ⟨hD₁, hD₂⟩ := abs_le.mp hD
  obtain ⟨hE₁, hE₂⟩ := abs_le.mp hE
  apply abs_le.mpr
  constructor <;> linarith only [hA₁, hA₂, hB₁, hB₂, hC₁, hC₂, hD₁, hD₂, hE₁, hE₂]

/-- A bounded-gradient test preserves finite-dimensional `L²` integrability;
the linear-growth step in Z, `thm:multilevel-identity`. -/
theorem bounded_gradient_test_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m : ℕ}
    (X : Ω → Fin m → ℝ) (hX : MemLp X 2 P) (test : BoundedGradientTest m) :
    MemLp (fun ω => test.val (X ω)) 2 P := GaussianAnalysis.bounded_gradient_test_memLp_two P X hX test
end KPZHorizon.Zhang
