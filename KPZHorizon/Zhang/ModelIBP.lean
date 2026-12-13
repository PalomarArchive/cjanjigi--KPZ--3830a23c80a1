module

public import KPZHorizon.Zhang.ModelIBPLocalization
public import GaussianAnalysis.Exponential.CylindricalSobolev
public import GaussianAnalysis.Exponential.BoundedGradientTest
public import GaussianAnalysis.Isonormal.BrownianIntervals
public import Mathlib.MeasureTheory.Function.LpSeminorm.Prod

@[expose] public section

/-!
# Brownian inputs and integration by parts for Zhang's one-level model

Providers for Z, `eq:mollification`, `lem:Gaussian-IBP`, and
`lem:mollified-ibp`, and R, `B_poly`, `LPcvg_eps`, `pf_uxeps1`, `moll_Dmom`.
The localization route is the pinned ZH-E6 proof.
-/

open MeasureTheory ProbabilityTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

/-- Brownian polynomial growth gives the common actual integral domain,
including every positive mollification; Z, `eq:Z`, R, `B_poly`, `def_ZR`. -/
theorem brownian_model_domain_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β : PositiveReal) (φ : RealMollifier)
    (B : Fin 2 → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) P)
    (hind : IndepFun (B 0) (B 1) P) :
    ∀ᵐ sample ∂P, model_domain β φ.toFun (fun i t => B i sample t) := by
  have _ := hind
  -- R's polynomial envelope holds simultaneously for both Brownian lines.
  have hfinite := (polynomial_brownian_envelope_moments_provider
    ⟨3 / 4, by norm_num, by norm_num⟩ P B hB).1
  filter_upwards [hfinite] with sample hsample
  have hbound := polynomialBrownianEnvelope_bound_provider
    ⟨3 / 4, by norm_num, by norm_num⟩ (fun i => B i sample) hsample
  -- The deterministic domain theorem includes all cutoffs, tilts, and scales.
  exact model_domain_of_polynomial_provider β φ.toFun (realMollifier_is_mollifier φ)
    (fun i t => B i sample t) (fun i => (B i sample).continuous)
    _ hbound.1 hbound.2

/-- Two-sided Brownian laws depend only on the continuous-path distribution;
Z, `eq:Z`, the restriction to the actual model domain. -/
theorem twoSidedBrownian_of_identDistrib {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] (P : Measure Ω) (P' : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure P']
    (B : Ω → C(ℝ, ℝ)) (B' : Ω' → C(ℝ, ℝ))
    (hB : IsTwoSidedBrownianReal B P) (hd : IdentDistrib B B' P P') :
    IsTwoSidedBrownianReal B' P' := by
  -- Transfer the continuous-path law through the variance-one, zero-drift adapter.
  have hBdrift := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider P B).mp hB
  have hB'drift := PathLaws.brownian_drift_of_identDistrib hBdrift hd
  exact (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider P' B').mpr hB'drift

/-- Restriction to a measurable common event produces the unique model law
without assigning exceptional trajectories; Z, `eq:Z`, R, `B_poly`. -/
theorem brownian_model_law_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β : PositiveReal) (φ : RealMollifier)
    (B : Fin 2 → Ω → C(ℝ, ℝ))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) P)
    (hind : IndepFun (B 0) (B 1) P) :
    ∃! μ : Measure (Model β φ.toFun), IsProbabilityMeasure μ ∧
      μ.map Subtype.val = P.map (fun sample i t => B i sample t) ∧
      (∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) μ) ∧
      IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) μ := by
  -- Restrict samples before forming any trajectory on the model subtype.
  obtain ⟨S, hSae, hS, hdomain⟩ :=
    (brownian_model_domain_provider P β φ B hB hind).exists_measurable_mem
  let ν : Measure S := P.comap Subtype.val
  have hνmap : ν.map Subtype.val = P :=
    (map_comap_subtype_coe hS P).trans (Measure.restrict_eq_self_of_ae_mem hSae)
  have hνlaw : HasLaw (Subtype.val : S → Ω) P ν :=
    ⟨measurable_subtype_coe.aemeasurable, hνmap⟩
  have : IsProbabilityMeasure ν := hνlaw.isProbabilityMeasure
  have hpaths : AEMeasurable (fun sample i => B i sample) P :=
    AEMeasurable.of_eval fun i => (hB i).aemeasurable_and_zero_provider.1
  have heval : Measurable (fun w : Fin 2 → C(ℝ, ℝ) => fun i t => w i t) :=
    Measurable.of_eval fun i => Measurable.of_eval fun t =>
      (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
  have henv : AEMeasurable (fun sample i t => B i sample t) P :=
    heval.comp_aemeasurable hpaths
  let L : S → Model β φ.toFun := fun sample =>
    ⟨fun i t => B i sample.val t, hdomain sample.val sample.property⟩
  have henvν : AEMeasurable (fun sample : S => fun i t => B i sample.val t) ν :=
    (hνmap.symm ▸ henv).comp_aemeasurable hνlaw.aemeasurable
  have hL : AEMeasurable L ν :=
    henvν.subtype_mk (hfs := fun sample => hdomain sample.val sample.property)
  let μ := ν.map L
  have hLlaw : HasLaw L μ ν := ⟨hL, rfl⟩
  have : IsProbabilityMeasure μ := hLlaw.isProbabilityMeasure_iff.mp inferInstance
  have hμmap : μ.map Subtype.val = P.map (fun sample i t => B i sample t) := by
    rw [show μ = ν.map L from rfl,
      AEMeasurable.map_map_of_aemeasurable measurable_subtype_coe.aemeasurable hL]
    exact (HasLaw.mk henv rfl |>.comp hνlaw).map_eq
  -- The full joint path distribution is preserved by the same restriction.
  let J (sample : Ω) := (B 0 sample, B 1 sample)
  have hJ : AEMeasurable J P :=
    (hB 0).aemeasurable_and_zero_provider.1.prodMk (hB 1).aemeasurable_and_zero_provider.1
  have hJlaw : HasLaw J (P.map J) P := ⟨hJ, rfl⟩
  have hmodel : HasLaw (fun M : Model β φ.toFun => (originalPath M 0, originalPath M 1))
      (P.map J) μ :=
    HasLaw.comp_of_hasLaw_comp
      ((measurable_originalPath 0).prodMk (measurable_originalPath 1)).aemeasurable
      hLlaw HasLaw.id (hJlaw.comp hνlaw)
  have hdist := hJlaw.identDistrib hmodel
  have hμB (i : Fin 2) : IsTwoSidedBrownianReal (fun M => originalPath M i) μ := by
    fin_cases i
    · exact twoSidedBrownian_of_identDistrib P μ (B 0) _ (hB 0) (hdist.comp measurable_fst)
    · exact twoSidedBrownian_of_identDistrib P μ (B 1) _ (hB 1) (hdist.comp measurable_snd)
  refine ⟨μ, ⟨inferInstance, hμmap, hμB, indepFun_of_identDistrib_pair hind hdist⟩, ?_⟩
  -- Subtype measurable sets are ambient measurable preimages, so the law is unique.
  intro μ' hμ'
  ext T hT
  obtain ⟨U, hU, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hT
  rw [← Measure.map_apply measurable_subtype_coe hU,
    ← Measure.map_apply measurable_subtype_coe hU, hμ'.2.1, hμmap]

/-- Gaussian duality with jointly measurable representatives of its spatial
derivative; Z, `lem:Gaussian-IBP`, `eq:Gaussian-IBP`. -/
theorem gaussian_ibp_provider {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : OneLevelNoise → Ω → ℝ) (hW : IsIsonormalProcess μ W)
    (f : Ω → ℝ) (Df : Ω → OneLevelNoise)
    (hf : GaussianSobolev.has_malliavin_derivative μ W f Df) (h : OneLevelNoise) :
    ∃ D : Fin 2 → ℝ → Ω → ℝ,
      (∀ i, AEMeasurable (fun z : ℝ × Ω => D i z.1 z.2) (volume.prod μ)) ∧
      (∀ i, ∀ᵐ sample ∂μ, (Df sample i : ℝ → ℝ) =ᵐ[volume] fun y => D i y sample) ∧
      (∀ i, ∀ᵐ y ∂volume, Integrable (D i y) μ) ∧
      (∀ i, Integrable (fun y => (∫ sample, D i y sample ∂μ) * h i y)) ∧
      Integrable (fun sample => f sample * W h sample) μ ∧
      Integrable (fun sample => inner ℝ (Df sample) h) μ ∧
      (∫ sample, f sample * W h sample ∂μ) = ∫ sample, inner ℝ (Df sample) h ∂μ ∧
      (∫ sample, inner ℝ (Df sample) h ∂μ) =
        ∑ i : Fin 2, ∫ y, (∫ sample, D i y sample ∂μ) * h i y := by
  classical
  have : IsProbabilityMeasure μ := hW.2.1.isProbabilityMeasure
  -- Choose joint representatives of the two L²-valued derivative coordinates.
  have hm (i : Fin 2) : MemLp (fun sample => Df sample i) 2 μ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 2 => Lp ℝ 2 (volume : Measure ℝ)) i).comp_memLp' hf.2.1
  let g (i : Fin 2) := (hm i).aestronglyMeasurable.mk (fun sample => Df sample i)
  have hg (i : Fin 2) : StronglyMeasurable (g i) :=
    (hm i).aestronglyMeasurable.stronglyMeasurable_mk
  choose r hr hrep using fun i => exists_joint_l2_representative volume (g i) (hg i)
  let D (i : Fin 2) (y : ℝ) (sample : Ω) := r i (sample, y)
  have heq (i : Fin 2) : ∀ᵐ sample ∂μ,
      (Df sample i : ℝ → ℝ) =ᵐ[volume] fun y => D i y sample := by
    filter_upwards [(hm i).aestronglyMeasurable.ae_eq_mk] with sample hs
    exact (show (Df sample i : ℝ → ℝ) =ᵐ[volume]
      (g i sample : ℝ → ℝ) from Eventually.of_forall fun y => congrArg (fun u : Lp ℝ 2 volume => u y) hs).trans
        (hrep i sample).symm
  -- Fubini identifies the product L² norm and gives integrable noise sections.
  have hrlp (i : Fin 2) : MemLp (r i) 2 (μ.prod volume) := by
    change eLpNorm (r i) 2 (μ.prod volume) < ∞
    rw [eLpNorm_joint_l2_representative μ volume (g i) (hg i).aestronglyMeasurable
      (r i) (hr i) (Eventually.of_forall (hrep i))]
    exact (hm i).ae_eq (hm i).aestronglyMeasurable.ae_eq_mk
  have hsection (i : Fin 2) : ∀ᵐ y ∂volume, Integrable (D i y) μ := by
    have hs := ((memLp_two_iff_integrable_sq (hr i).aestronglyMeasurable).mp (hrlp i)).prod_left_ae
    filter_upwards [hs] with y hy
    exact ((memLp_two_iff_integrable_sq
      (((hr i).comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable)).mpr hy).integrable
        (by norm_num)
  -- Each weighted coordinate is absolutely integrable on space × noise.
  have hprod (i : Fin 2) :
      Integrable (fun z : Ω × ℝ => r i z * h i z.2) (μ.prod volume) :=
    (hrlp i).integrable_mul ((Lp.memLp (h i)).comp_snd μ)
  have hout (i : Fin 2) : Integrable (fun y => (∫ sample, D i y sample ∂μ) * h i y) := by
    simpa only [D, integral_mul_const] using (hprod i).integral_prod_right
  have hin (i : Fin 2) : Integrable (fun sample => inner ℝ (Df sample i) (h i)) μ := by
    exact ((hm i).inner_const (h i)).integrable (by norm_num)
  have hinner (i : Fin 2) :
      (∫ sample, inner ℝ (Df sample i) (h i) ∂μ) =
        ∫ y, (∫ sample, D i y sample ∂μ) * h i y := by
    -- Identify the spatial L² pairing before the signed Fubini interchange.
    calc
      _ = ∫ sample, (∫ y, D i y sample * h i y) ∂μ := by
        apply integral_congr_ae
        filter_upwards [heq i] with sample hs
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [hs] with y hy
        simp only [Real.inner_apply, hy]
      _ = ∫ y, ∫ sample, D i y sample * h i y ∂μ := integral_integral_swap (hprod i)
      _ = _ := by simp only [integral_mul_const]
  obtain ⟨hfw, hdf, hibp⟩ := GaussianSobolev.gaussian_ibp_provider μ W hW f Df hf h
  refine ⟨D, fun i => ((hr i).comp_measurable measurable_swap).measurable.aemeasurable,
    heq, hsection, hout, hfw, hdf, hibp, ?_⟩
  -- The direct-sum Hilbert pairing is the sum of its two spatial pairings.
  simp only [PiLp.inner_apply]
  rw [integral_finsetSum _ (fun i _ => hin i)]
  exact Finset.sum_congr rfl (fun i _ => hinner i)

/-- Bounded-gradient tests of the marked free energies have finite second
moments; pinned ZH-E6 (11), the fixed test factor in (27). -/
theorem free_energy_test_memLp_two {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    {m : ℕ} (y : Fin m → ℝ) (k : Fin m → Fin 2) (test : BoundedGradientTest m)
    (ε : PositiveReal) :
    MemLp (fun M => test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k)) 2 P := by
  have hvec : MemLp (fun M => freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) 2 P :=
    MemLp.of_eval fun j => by
      change MemLp (fun M => F M ⟨ε.val, ε.property.le⟩ (y j) (k j)) 2 P
      simpa only [ENNReal.ofReal_ofNat] using free_energy_memLp P hB ε (y j) (k j) 2 (by norm_num)
  -- Apply the common moment bound to the actual marked free-energy vector.
  exact GaussianAnalysis.bounded_gradient_test_memLp_two P _ hvec test

/-- The fixed-scale moment bounds justify differentiating the expected
product; Z, `eq:mollified-ibp`, R, `moll_Dmom`, pinned ZH-E6 (27). -/
theorem mollified_expected_derivative_provider {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {m : ℕ} (hm : 1 ≤ m)
    (y : Fin m → ℝ) (k : Fin m → Fin 2) (test : BoundedGradientTest m)
    (ε : PositiveReal) :
    (∀ x : ℝ, Integrable (fun M =>
      test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
        F M ⟨ε.val, ε.property.le⟩ x 0) P) ∧
    ∀ x : ℝ,
      Integrable (fun M => test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
        deriv (fun u => F M ⟨ε.val, ε.property.le⟩ u 0) x) P ∧
      HasDerivAt (fun u => ∫ M,
        test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
          F M ⟨ε.val, ε.property.le⟩ u 0 ∂P)
        (∫ M, test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
          deriv (fun u => F M ⟨ε.val, ε.property.le⟩ u 0) x ∂P) x := by
  have _ := hind
  have _ := hm
  let T (M : Model β φ.toFun) := test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k)
  have hT : MemLp T 2 P := free_energy_test_memLp_two P hB y k test ε
  -- Linear growth of the test and the log-partition moments give the product.
  have hi (u : ℝ) : Integrable (fun M => T M * F M ⟨ε.val, ε.property.le⟩ u 0) P := by
    have hf : MemLp (fun M => F M ⟨ε.val, ε.property.le⟩ u 0) 2 P := by
      simpa only [ENNReal.ofReal_ofNat] using free_energy_memLp P hB ε u 0 2 (by norm_num)
    exact hT.integrable_mul hf
  refine ⟨hi, fun x => ?_⟩
  let A : ℝ≥0 := ⟨|x| + 2, by positivity⟩
  obtain ⟨C, _, hb⟩ := smooth_velocity_bound_provider (β := β)
    (realMollifier_is_mollifier φ) ε A
  let g (M : Model β φ.toFun) := C * ((polynomialEnvelope M).toReal + (polynomialEnvelope M).toReal ^ 5)
  have hg : MemLp g 2 P := by
    have h1 := polynomial_envelope_pow_memLp P hB 1 2 (by norm_num)
    have h5 := polynomial_envelope_pow_memLp P hB 5 2 (by norm_num)
    simp only [pow_one, ENNReal.ofReal_ofNat] at h1 h5
    exact (h1.add h5).const_mul C
  have hG : Integrable (fun M => |T M| * g M) P := by
    apply (hT.norm.integrable_mul hg).congr
    exact Eventually.of_forall fun M => by simp only [Pi.mul_apply, Real.norm_eq_abs]
  have hfinite := (polynomial_envelope_tail_provider P hB).1
  have hdm (u : ℝ) : AEStronglyMeasurable
      (fun M => deriv (fun z => F M ⟨ε.val, ε.property.le⟩ z 0) u) P :=
    aestronglyMeasurable_deriv_of_sections P _ u
      (fun z => ((measurable_F ⟨ε.val, ε.property.le⟩ 0).comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (hfinite.mono fun M hM => (uncut_free_energy_hasDerivAt ⟨M, hM⟩ ε u).2.differentiableAt)
  -- The same polynomial envelope dominates all derivatives on a neighborhood.
  apply expected_derivative_of_domination_provider P
    (fun u M => F M ⟨ε.val, ε.property.le⟩ u 0)
    (fun u M => deriv (fun z => F M ⟨ε.val, ε.property.le⟩ z 0) u)
    T (fun M => |T M| * g M) (x - 1) (x + 1) x
    (by constructor <;> linarith) (fun u _ => hi u)
    (fun u _ => (hT.aestronglyMeasurable.mul (hdm u)).aemeasurable) ?_ hG ?_
  · filter_upwards [hfinite] with M hM
    intro u _
    exact (uncut_free_energy_hasDerivAt ⟨M, hM⟩ ε u).2.differentiableAt.hasDerivAt
  · filter_upwards [hfinite] with M hM
    intro u hu
    have huA : u ∈ Icc (-(A : ℝ)) A := by
      change -(|x| + 2) ≤ u ∧ u ≤ |x| + 2
      constructor <;> linarith only [hu.1, hu.2, neg_abs_le x, le_abs_self x]
    let Mp : PolynomialModel β φ.toFun := ⟨M, hM⟩
    let a : Icc (-(A : ℝ)) A := ⟨u, huA⟩
    have hv := (hb Mp (uncutSmoothCutoff (realMollifier_is_mollifier φ) Mp ε A) a).2
    rw [smoothQ_uncut] at hv
    have hbound : |deriv (fun z => F M ⟨ε.val, ε.property.le⟩ z 0) u| ≤ g M := by
      rw [(uncut_free_energy_hasDerivAt Mp ε u).2.deriv]
      exact abs_integral_le_integral_abs.trans
        ((le_add_of_nonneg_right (abs_nonneg (noise M ε 0 u))).trans hv)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hbound (abs_nonneg (T M))

/-- One common polynomial log-partition bound upgrades pathwise removal of
mollification to every finite `Lᵖ`; R, `LPcvg_eps`. -/
theorem free_energy_lp_converges_provider {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    (x : ℝ) (k : Fin 2) (p : ℝ) (hp : 1 ≤ p) :
    (∀ ε : ℝ≥0, ε.val < 1 → MemLp (fun M => F M ε x k - F M 0 x k)
      (ENNReal.ofReal p) P) ∧
    Tendsto (fun ε : ℝ≥0 => eLpNorm (fun M => F M ε x k - F M 0 x k)
      (ENNReal.ofReal p) P) (𝓝[>] 0) (𝓝 0) := by
  have _ := hind
  have hpp : 0 < p := zero_lt_one.trans_le hp
  have hp0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hpp
  obtain ⟨g, hg, hb⟩ := free_energy_uniform_majorant P hB x p hpp
  have hG : MemLp (fun M => 2 * g M) (ENNReal.ofReal p) P := hg.const_mul 2
  have hm (ε : ℝ≥0) : AEStronglyMeasurable (fun M => F M ε x k - F M 0 x k) P :=
    (((measurable_F ε k).comp (measurable_id.prodMk measurable_const)).sub
      ((measurable_F 0 k).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  have hbound (ε : ℝ≥0) (hε : ε ≤ 1) :
      ∀ᵐ M ∂P, ‖F M ε x k - F M 0 x k‖ ≤ 2 * g M := by
    filter_upwards [hb] with M hM
    rw [Real.norm_eq_abs]
    exact (abs_sub _ _).trans (by linarith only [hM ε hε k, hM 0 (by norm_num) k])
  refine ⟨fun ε hε => hG.mono' (hm ε) (hbound ε hε.le), ?_⟩
  -- The positive partition functions converge pathwise down to scale zero.
  have hzero : ∀ᵐ M ∂P, ∀ i, M.val i 0 = 0 :=
    ae_all_iff.mpr fun i => (hB i).aemeasurable_and_zero_provider.2
  have hpoint : ∀ᵐ M ∂P, Tendsto (fun ε : ℝ≥0 => F M ε x k - F M 0 x k)
      (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [(polynomial_envelope_tail_provider P hB).1, hzero] with M hM hz
    have hZ := (jointly_continuous_Z ⟨M, hM⟩ hz k).comp
      (continuous_id.prodMk (continuous_const (y := x)))
    have hf : Continuous (fun ε : ℝ≥0 => F M ε x k) :=
      (hZ.log (fun ε => (partition_pos_provider M ε x k fullCutoff (zeroTilt β)).2.ne')).const_mul β.val⁻¹
    simpa only [sub_self] using (hf.tendsto 0).mono_left nhdsWithin_le_nhds |>.sub_const (F M 0 x k)
  have he : ∀ᶠ ε : ℝ≥0 in 𝓝[>] 0, ε ≤ 1 :=
    ((eventually_lt_nhds (by norm_num : (0 : ℝ≥0) < 1)).mono fun _ h => h.le).filter_mono inf_le_left
  -- Signed log-partition errors are dominated before taking their Lᵖ norms.
  have ht : Tendsto (fun ε : ℝ≥0 => ∫⁻ M, ‖F M ε x k - F M 0 x k‖ₑ ^ p ∂P)
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [lintegral_zero] using tendsto_lintegral_filter_of_dominated_convergence'
      (f := fun _ => 0) (fun M => ‖2 * g M‖ₑ ^ p)
      (Eventually.of_forall fun ε => (hm ε).enorm.pow_const p)
      (he.mono fun ε hε => (hbound ε hε).mono fun M hM =>
        ENNReal.rpow_le_rpow (enorm_le_iff_norm_le.mpr (hM.trans (le_abs_self _))) hpp.le)
      (by simpa only [ENNReal.toReal_ofReal hpp.le] using
        (lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 ENNReal.ofReal_ne_top hG).ne)
      (hpoint.mono fun M hM => by
        simpa only [enorm_zero, ENNReal.zero_rpow_of_pos hpp] using hM.enorm.ennrpow_const p)
  have hroot := ht.ennrpow_const (1 / p)
  simpa only [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top (hm _),
    ENNReal.toReal_ofReal hpp.le, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hpp)] using hroot

/-- Independent Brownian interval isometries combine on the direct-sum noise
space; Z, `eq:mollification`, the isonormal construction in pinned ZH-E6 §7.2. -/
theorem exists_brownian_pair_interval_isometry {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P) :
    ∃ T : OneLevelNoise →ₗᵢ[ℝ] Lp ℝ 2 P,
      IsIsonormalProcess P (fun h => (T h : Model β φ.toFun → ℝ)) ∧
      ∀ (i : Fin 2) (t : ℝ), ∀ᵐ M ∂P,
        (T (PiLp.single 2 i (orientedIntervalTest t)) : Model β φ.toFun → ℝ) M = M.val i t := by
  -- Construct each interval isometry on the original space, retaining independence.
  obtain ⟨T₀, _, hp₀, hW₀, _, hi₀⟩ := exists_brownian_interval_isonormal_indep_provider P
    (fun M => originalPath M 0) (fun M => originalPath M 1)
    (hB 0).1 (hB 0).2.1 (hB 0).2.2 hind
  obtain ⟨T₁, _, hp₁, hW₁, hm₁⟩ :=
    (exists_brownian_interval_linearIsometry_provider P (fun M => originalPath M 1)
      (hB 1).1 (hB 1).2.1 (hB 1).2.2).exists
  have hi := (indepFun_of_measurable_completed_comap_provider P
    (fun M => originalPath M 1) (fun M f => (T₀ f : Model β φ.toFun → ℝ) M)
    (fun M f => (T₁ f : Model β φ.toFun → ℝ) M) hi₀.symm hm₁).symm
  have hind_eval (f g : Lp ℝ 2 (volume : Measure ℝ)) :
      IndepFun (T₀ f : Model β φ.toFun → ℝ) (T₁ g : Model β φ.toFun → ℝ) P :=
    hi.comp (measurable_pi_apply f) (measurable_pi_apply g)
  -- Independence and centering make the two L² images orthogonal.
  have hcross (f g : Lp ℝ 2 (volume : Measure ℝ)) : inner ℝ (T₀ f) (T₁ g) = 0 := by
    rw [L2.inner_def]
    have he : (∫ M, inner ℝ ((T₀ f : Model β φ.toFun → ℝ) M)
        ((T₁ g : Model β φ.toFun → ℝ) M) ∂P) =
        ∫ M, (T₀ f : Model β φ.toFun → ℝ) M * (T₁ g : Model β φ.toFun → ℝ) M ∂P := by
      apply integral_congr_ae
      exact Eventually.of_forall fun _ => Real.inner_apply _ _
    rw [he, (hind_eval f g).integral_fun_mul_eq_mul_integral
      (hW₀.2.2.1 f).1.aestronglyMeasurable (hW₁.2.2.1 g).1.aestronglyMeasurable,
      (hW₀.2.2.1 f).2, zero_mul]
  let L : OneLevelNoise →ₗ[ℝ] Lp ℝ 2 P :=
    { toFun := fun h => T₀ (h 0) + T₁ (h 1)
      map_add' := fun h g => by
        simp only [PiLp.add_apply, map_add]
        abel
      map_smul' := fun c h => by
        simp only [PiLp.smul_apply, map_smul, smul_add, RingHom.id_apply] }
  have hinner (h g : OneLevelNoise) : inner ℝ (L h) (L g) = inner ℝ h g := by
    change inner ℝ (T₀ (h 0) + T₁ (h 1)) (T₀ (g 0) + T₁ (g 1)) = _
    rw [inner_add_left, inner_add_right, inner_add_right, hcross,
      real_inner_comm (T₀ (g 0)) (T₁ (h 1)), hcross,
      T₀.inner_map_map, T₁.inner_map_map]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, add_zero, zero_add]
  let T := L.isometryOfInner hinner
  have happ (h : OneLevelNoise) : T h = T₀ (h 0) + T₁ (h 1) := rfl
  have hversion (h : OneLevelNoise) : (T h : Model β φ.toFun → ℝ) =ᵐ[P]
      fun M => (T₀ (h 0) : Model β φ.toFun → ℝ) M + (T₁ (h 1) : Model β φ.toFun → ℝ) M := by
    rw [happ]
    exact Lp.coeFn_add _ _
  -- Scalar Gaussian sums give every finite Gaussian law for the direct sum.
  have hgauss (h : OneLevelNoise) : HasGaussianLaw (T h : Model β φ.toFun → ℝ) P :=
    (iIndepFun.hasGaussianLaw_fun_add (hW₀.2.1.hasGaussianLaw_eval (h 0))
      (hW₁.2.1.hasGaussianLaw_eval (h 1)) (hind_eval _ _)).congr (hversion h).symm
  have hmean (h : OneLevelNoise) : Integrable (T h : Model β φ.toFun → ℝ) P ∧
      (∫ M, (T h : Model β φ.toFun → ℝ) M ∂P) = 0 := by
    have h₀ := hW₀.2.2.1 (h 0)
    have h₁ := hW₁.2.2.1 (h 1)
    refine ⟨(h₀.1.add h₁.1).congr (hversion h).symm, ?_⟩
    rw [integral_congr_ae (hversion h), integral_add h₀.1 h₁.1, h₀.2, h₁.2, add_zero]
  refine ⟨T, isIsonormalProcess_of_linearIsometry P T hmean
    (gaussian_process_of_L2_scalars P T hgauss), ?_⟩
  -- Each direct-sum interval test recovers its original Brownian line.
  intro i t
  fin_cases i
  · have he : T (PiLp.single 2 (0 : Fin 2) (orientedIntervalTest t)) = T₀ (orientedIntervalTest t) := by
      rw [happ]
      simp only [PiLp.single_apply, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, map_zero, add_zero]
    change (T (PiLp.single 2 (0 : Fin 2) (orientedIntervalTest t)) : Model β φ.toFun → ℝ) =ᵐ[P]
      fun M => M.val 0 t
    rw [he]
    exact hp₀ t
  · have he : T (PiLp.single 2 (1 : Fin 2) (orientedIntervalTest t)) = T₁ (orientedIntervalTest t) := by
      rw [happ]
      simp only [PiLp.single_apply, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte, map_zero, zero_add]
    change (T (PiLp.single 2 (1 : Fin 2) (orientedIntervalTest t)) : Model β φ.toFun → ℝ) =ᵐ[P]
      fun M => M.val 1 t
    rw [he]
    exact hp₁ t

/-- The same Brownian isometry evaluates the original paths, mollified noise,
and pinned convolutions; Z, `eq:mollification`, pinned ZH-E6 §7.2. -/
theorem exists_isonormal_environment_provider {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P) :
    ∃ W : OneLevelNoise → Model β φ.toFun → ℝ, IsIsonormalProcess P W ∧
      (∀ (i : Fin 2) (t : ℝ), ∀ᵐ M ∂P,
        W (PiLp.single 2 i (orientedIntervalTest t)) M = M.val i t) ∧
      (∀ (ε : PositiveReal) (i : Fin 2) (t : ℝ), ∀ᵐ M ∂P,
        W (PiLp.single 2 i (φ.slopeTest ε t)) M = noise M ε i t ∧
        W (PiLp.single 2 i (φ.intervalTest ε t)) M =
          environment M ⟨ε.val, ε.property.le⟩ i t) := by
  obtain ⟨T, hT, hpaths⟩ := exists_brownian_pair_interval_isometry P hB hind
  let W : OneLevelNoise → Model β φ.toFun → ℝ := fun h => (T h : Model β φ.toFun → ℝ)
  refine ⟨W, ?_⟩
  constructor
  · exact hT
  constructor
  · exact hpaths
  intro ε i t
  -- Restrict the direct-sum isometry to the chosen noise coordinate.
  let J := noiseSingleLinearIsometry i
  let Ti := T.toContinuousLinearMap.comp J.toContinuousLinearMap
  have hTi (z : ℝ) : (Ti (orientedIntervalTest z) : Model β φ.toFun → ℝ) =ᵐ[P]
      fun M => M.val i z := hpaths i z
  -- Ordinary integration by parts identifies both prescribed mollifier tests.
  exact (brownian_isometry_slope P Ti i hTi ε t).and
    (brownian_isometry_interval P Ti i hTi ε t)

end KPZHorizon.Zhang
