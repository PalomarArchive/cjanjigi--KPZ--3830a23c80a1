module

public import KPZHorizon.Zhang.ModelIBPRemoval
public import KPZHorizon.Zhang.Burke
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-!
# Removing mollification in Zhang's free-energy identity

The bounded test derivatives and the bounded replica kernels permit dominated
convergence in Z, `eq:uniform-derivative-limit`, `eq:multilevel-diagonal`.
-/

open MeasureTheory ProbabilityTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

/-- Coordinate derivatives of a bounded-gradient test are continuous and
uniformly bounded; Z, `thm:multilevel-identity`. -/
theorem testPartial_regular_bound {m : ℕ} (test : BoundedGradientTest m) :
    (∀ j, Continuous (testPartial test j)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j u, |testPartial test j u| ≤ C := by
  obtain ⟨C, hC⟩ := test.property.2
  refine ⟨fun _ => (test.property.1.continuous_fderiv (by norm_num)).clm_apply continuous_const,
    max C 0, le_max_right _ _, fun j u => ?_⟩
  have hn := (fderiv ℝ test.val u).le_opNorm (Pi.single j 1)
  simp only [Pi.norm_single, norm_one, mul_one, Real.norm_eq_abs] at hn
  exact hn.trans ((hC u).trans (le_max_left _ _))

/-- The right-hand expected derivative terms in the free-energy identity are
integrable before any integration-by-parts limit is invoked;
Z, `eq:multilevel-identity`. -/
theorem integrable_testPartial_limitKernel {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    {m : ℕ} (y : Fin m → ℝ) (k : Fin m → Fin 2) (test : BoundedGradientTest m)
    (j : Fin m) (x : ℝ) :
    Integrable (fun M => testPartial test j (freeEnergyVector M 0 y k) *
      limitKernel M (k j) x (y j)) P := by
  obtain ⟨hc, C, hC, hb⟩ := testPartial_regular_bound test
  have hm := measurable_freeEnergyVector (β := β) (φ := φ) 0 y k
  have hmeas := ((hc j).measurable.comp hm).mul
    (measurable_limitKernel (β := β) (φ := φ) (k j) x (y j))
  apply (integrable_const (μ := P) (C * (3 / 2 : ℝ))).mono' hmeas.aestronglyMeasurable
  exact Eventually.of_forall fun M => by
    rw [Real.norm_eq_abs]
    change |testPartial test j (freeEnergyVector M 0 y k) *
      limitKernel M (k j) x (y j)| ≤ C * (3 / 2 : ℝ)
    rw [abs_mul]
    exact mul_le_mul (hb j _) (abs_limitKernel_le_three_halves M (k j) x (y j))
      (abs_nonneg _) hC

namespace BurkeLayer

/-- Positive mollification scales approach zero through a nontrivial filter;
Z, `eq:mollification`. -/
theorem smoothing_filter_neBot : NeBot mollificationLimit := by
  unfold mollificationLimit
  apply (inferInstance : NeBot (𝓝[>] (0 : ℝ))).comap_of_range_mem
  simpa only [Subtype.range_coe_subtype, Ioi] using
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))

/-- Forgetting positivity sends the smoothing limit to scale zero;
Z, `eq:mollification`. -/
theorem smoothing_scale_tendsto :
    Tendsto (fun ε : PositiveReal => (⟨ε.val, ε.property.le⟩ : ℝ≥0))
      mollificationLimit (𝓝 0) := by
  have ht : Tendsto (fun ε : PositiveReal => ε.val) mollificationLimit (𝓝 (0 : ℝ)) :=
    (tendsto_comap : Tendsto Subtype.val mollificationLimit (𝓝[>] (0 : ℝ))).mono_right
      nhdsWithin_le_nhds
  have he (ε : PositiveReal) : Real.toNNReal ε.val = ⟨ε.val, ε.property.le⟩ :=
    Real.toNNReal_of_nonneg ε.property.le
  simpa only [Function.comp_def, Real.toNNReal_zero, he] using!
    (continuous_real_toNNReal.tendsto 0).comp ht

/-- The continuous positive partition functions give pointwise convergence
of every marked free energy on one event; R, `LPcvg_eps`, Z,
`eq:uniform-derivative-limit`. -/
theorem ae_free_energy_tendsto {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P) :
    ∀ᵐ M ∂P, ∀ (x : ℝ) (k : Fin 2),
      Tendsto (fun ε : PositiveReal => F M ⟨ε.val, ε.property.le⟩ x k)
        mollificationLimit (𝓝 (F M 0 x k)) := by
  have hzero : ∀ᵐ M ∂P, ∀ i, M.val i 0 = 0 :=
    ae_all_iff.mpr fun i => (hB i).aemeasurable_and_zero_provider.2
  filter_upwards [(polynomial_envelope_tail_provider P hB).1, hzero] with M hM hz
  intro x k
  -- Positivity makes logarithm continuous throughout the actual model domain.
  have hZ := (jointly_continuous_Z ⟨M, hM⟩ hz k).comp
    (continuous_id.prodMk (continuous_const (y := x)))
  have hF : Continuous (fun ε : ℝ≥0 => F M ε x k) :=
    (hZ.log (fun ε => (partition_pos_provider M ε x k fullCutoff (zeroTilt β)).2.ne')).const_mul β.val⁻¹
  exact (hF.tendsto 0).comp smoothing_scale_tendsto

/-- A singleton compact error controls the ordinary real-valued kernel
limit; Z, `lem:covariance-kernel-limit`. -/
theorem kernel_tendsto_of_singleton_error (f : PositiveReal → ℝ → ℝ) (g : ℝ → ℝ)
    (x : ℝ) (h : Tendsto (fun ε => compactError {x} (f ε) g)
      mollificationLimit (𝓝 0)) :
    Tendsto (fun ε => f ε x) mollificationLimit (𝓝 (g x)) := by
  have he : Tendsto (fun ε => ENNReal.ofReal |f ε x - g x|)
      mollificationLimit (𝓝 0) := by
    simpa only [compactError, iSup_subtype, iSup_singleton] using h
  have hr : Tendsto (fun ε => |f ε x - g x|) mollificationLimit (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp he
  exact tendsto_sub_nhds_zero_iff.mp ((tendsto_zero_iff_abs_tendsto_zero _).mpr hr)

/-- Bounded kernel convergence passes through the bounded derivative test.
This is the expectation limit in Z, `eq:uniform-derivative-limit` and
`eq:multilevel-diagonal`; the limit product is integrable as a conclusion. -/
theorem partial_kernel_expectation_limit {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    {m : ℕ} (y : Fin m → ℝ) (k : Fin m → Fin 2) (test : BoundedGradientTest m)
    (j : Fin m) (K : PositiveReal → Model β φ.toFun → ℝ)
    (L : Model β φ.toFun → ℝ) (hK : ∀ ε, Measurable (K ε))
    (hb : ∀ ε M, |K ε M| ≤ 3)
    (hlim : ∀ᵐ M ∂P, Tendsto (fun ε => K ε M) mollificationLimit (𝓝 (L M))) :
    (∀ ε : PositiveReal, Integrable (fun M =>
      testPartial test j (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) * K ε M) P) ∧
    Integrable (fun M => testPartial test j (freeEnergyVector M 0 y k) * L M) P ∧
    Tendsto (fun ε : PositiveReal => ∫ M,
      testPartial test j (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) * K ε M ∂P)
      mollificationLimit
      (𝓝 (∫ M, testPartial test j (freeEnergyVector M 0 y k) * L M ∂P)) := by
  have : NeBot mollificationLimit := smoothing_filter_neBot
  have : mollificationLimit.IsCountablyGenerated := by
    unfold mollificationLimit
    infer_instance
  obtain ⟨hc, C, hC, hbound⟩ := testPartial_regular_bound test
  let V (ε : ℝ≥0) (M : Model β φ.toFun) := testPartial test j (freeEnergyVector M ε y k)
  have hm (ε : PositiveReal) : AEStronglyMeasurable
      (fun M => V ⟨ε.val, ε.property.le⟩ M * K ε M) P :=
    (((hc j).measurable.comp (measurable_freeEnergyVector _ y k)).mul (hK ε)).aestronglyMeasurable
  -- The two factors converge on the same event.
  have ht : ∀ᵐ M ∂P, Tendsto
      (fun ε : PositiveReal => V ⟨ε.val, ε.property.le⟩ M * K ε M)
      mollificationLimit (𝓝 (V 0 M * L M)) := by
    filter_upwards [ae_free_energy_tendsto P hB, hlim] with M hM hL
    have hv : Tendsto (fun ε : PositiveReal => freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k)
        mollificationLimit (𝓝 (freeEnergyVector M 0 y k)) :=
      tendsto_pi_nhds.mpr fun r => hM (y r) (k r)
    exact ((hc j).continuousAt.tendsto.comp hv).mul hL
  -- The same deterministic bound dominates the products at every scale.
  have hdom (ε : PositiveReal) (M : Model β φ.toFun) :
      ‖V ⟨ε.val, ε.property.le⟩ M * K ε M‖ ≤ C * 3 := by
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hbound j _) (hb ε M) (abs_nonneg _) hC
  have hmeas := aestronglyMeasurable_of_tendsto_ae mollificationLimit hm ht
  have hlimit_bound : ∀ᵐ M ∂P, ‖V 0 M * L M‖ ≤ C * 3 :=
    ht.mono fun M hM => le_of_tendsto hM.norm (Eventually.of_forall fun ε => hdom ε M)
  refine ⟨fun ε => (integrable_const (C * 3)).mono' (hm ε)
    (Eventually.of_forall (hdom ε)),
    (integrable_const (C * 3)).mono' hmeas hlimit_bound, ?_⟩
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => C * 3)
    (Eventually.of_forall hm) (Eventually.of_forall fun ε => Eventually.of_forall (hdom ε))
    (integrable_const _) ht

/-- Bounded continuous derivatives of the test converge in mean;
Z, `eq:uniform-derivative-limit`. -/
theorem partial_error_tendsto {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    {m : ℕ} (y : Fin m → ℝ) (k : Fin m → Fin 2) (test : BoundedGradientTest m)
    (j : Fin m) :
    (∀ ε : PositiveReal, Integrable (fun M =>
      |testPartial test j (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) -
        testPartial test j (freeEnergyVector M 0 y k)|) P) ∧
    Tendsto (fun ε : PositiveReal => ∫ M,
      |testPartial test j (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) -
        testPartial test j (freeEnergyVector M 0 y k)| ∂P) mollificationLimit (𝓝 0) := by
  have : mollificationLimit.IsCountablyGenerated := by unfold mollificationLimit; infer_instance
  obtain ⟨hc, C, hC, hb⟩ := testPartial_regular_bound test
  have hm (ε : ℝ≥0) : Measurable (fun M : Model β φ.toFun =>
      testPartial test j (freeEnergyVector M ε y k)) :=
    (hc j).measurable.comp (measurable_freeEnergyVector ε y k)
  have ht : ∀ᵐ M ∂P, Tendsto (fun ε : PositiveReal =>
      |testPartial test j (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) -
        testPartial test j (freeEnergyVector M 0 y k)|) mollificationLimit (𝓝 0) := by
    filter_upwards [ae_free_energy_tendsto P hB] with M hM
    have hv : Tendsto (fun ε : PositiveReal => freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k)
        mollificationLimit (𝓝 (freeEnergyVector M 0 y k)) :=
      tendsto_pi_nhds.mpr (fun r => hM (y r) (k r))
    simpa only [Function.comp_def, sub_self, abs_zero] using
      (((hc j).continuousAt.tendsto.comp hv).sub_const
        (testPartial test j (freeEnergyVector M 0 y k))).abs
  -- A deterministic bound dominates every test-derivative difference.
  have hmeas (ε : PositiveReal) : AEStronglyMeasurable (fun M =>
      |testPartial test j (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) -
        testPartial test j (freeEnergyVector M 0 y k)|) P := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (((hm ⟨ε.val, ε.property.le⟩).aestronglyMeasurable).sub (hm 0).aestronglyMeasurable).norm
  have hbound (ε : PositiveReal) (M : Model β φ.toFun) :
      ‖|testPartial test j (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) -
        testPartial test j (freeEnergyVector M 0 y k)|‖ ≤ 2 * C := by
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans ((add_le_add (hb j _) (hb j _)).trans_eq (by ring))
  refine ⟨fun ε => (integrable_const (2 * C)).mono' (hmeas ε)
    (Eventually.of_forall (hbound ε)), ?_⟩
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * C)
      (Eventually.of_forall hmeas)
      (Eventually.of_forall fun ε => Eventually.of_forall (hbound ε))
      (integrable_const _) ht

/-- The bounded compact-uniform pairing error tends to zero in mean;
Z, `lem:covariance-kernel-limit`, `eq:uniform-derivative-limit`. -/
theorem kernel_error_mean_tendsto {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    (k : Fin 2) (y : ℝ) (I : Set ℝ) (hI : IsCompact I) (hIy : y ∉ I) :
    (∀ ε : PositiveReal, Integrable (fun M => (compactError I
      (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x y
        ⟨psi φ ε, pairing_integrable M ε x y k⟩)
      (fun x => limitKernel M k x y)).toReal) P) ∧
    Tendsto (fun ε : PositiveReal => ∫ M, (compactError I
      (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x y
        ⟨psi φ ε, pairing_integrable M ε x y k⟩)
      (fun x => limitKernel M k x y)).toReal ∂P) mollificationLimit (𝓝 0) := by
  have : mollificationLimit.IsCountablyGenerated := by unfold mollificationLimit; infer_instance
  let e (ε : PositiveReal) (M : Model β φ.toFun) := compactError I
    (fun x => pairingKernel M ⟨ε.val, ε.property.le⟩ k x y
      ⟨psi φ ε, pairing_integrable M ε x y k⟩) (fun x => limitKernel M k x y)
  have hm (ε : PositiveReal) : AEStronglyMeasurable (fun M => (e ε M).toReal) P :=
    (aemeasurable_off_error P hB ε k y I hIy).ennreal_toReal.aestronglyMeasurable
  have hb (ε : PositiveReal) (M : Model β φ.toFun) : ‖(e ε M).toReal‖ ≤ 9 / 2 := by
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
      (pairing_compactError_le M ε k y I (fun x => pairing_integrable M ε x y k))
  obtain ⟨_, ht, _⟩ := covariance_kernel_limit_off_provider P hB hind k y I hI hIy
  have hlim : ∀ᵐ M ∂P, Tendsto (fun ε => (e ε M).toReal) mollificationLimit (𝓝 0) := by
    filter_upwards [ht] with M hM
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hM
  refine ⟨fun ε => (integrable_const (9 / 2 : ℝ)).mono' (hm ε)
    (Eventually.of_forall (hb ε)), ?_⟩
  simpa only [integral_zero] using
    tendsto_integral_filter_of_dominated_convergence (fun _ => (9 / 2 : ℝ))
      (Eventually.of_forall hm) (Eventually.of_forall fun ε => Eventually.of_forall (hb ε))
      (integrable_const _) hlim

/-- Uniform convergence of each expected derivative summand on a compact
away from its mark, by adding and subtracting the mixed term;
Z, `eq:uniform-derivative-limit`. -/
theorem partial_kernel_uniform_limit {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {m : ℕ} (y : Fin m → ℝ) (k : Fin m → Fin 2) (test : BoundedGradientTest m)
    (j : Fin m) (I : Set ℝ) (hI : IsCompact I) (hIy : y j ∉ I) :
    (∀ (ε : PositiveReal) (x : ℝ), x ∈ I → Integrable (fun M =>
      testPartial test j (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
        pairingKernel M ⟨ε.val, ε.property.le⟩ (k j) x (y j)
          ⟨psi φ ε, pairing_integrable M ε x (y j) (k j)⟩) P) ∧
    (∀ x : ℝ, x ∈ I → Integrable (fun M =>
      testPartial test j (freeEnergyVector M 0 y k) * limitKernel M (k j) x (y j)) P) ∧
    TendstoUniformlyOn (fun (ε : PositiveReal) x => ∫ M,
      testPartial test j (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) *
        pairingKernel M ⟨ε.val, ε.property.le⟩ (k j) x (y j)
          ⟨psi φ ε, pairing_integrable M ε x (y j) (k j)⟩ ∂P)
      (fun x => ∫ M, testPartial test j (freeEnergyVector M 0 y k) *
        limitKernel M (k j) x (y j) ∂P) mollificationLimit I := by
  refine ⟨fun ε x _ => test_partial_pairing_integrable P y k test ε x j
    (fun M => pairing_integrable M ε x (y j) (k j)),
    fun x _ => integrable_testPartial_limitKernel P y k test j x, ?_⟩
  obtain ⟨hc, C, hC, hb⟩ := testPartial_regular_bound test
  let V (ε : ℝ≥0) (M : Model β φ.toFun) := testPartial test j (freeEnergyVector M ε y k)
  let E (ε : PositiveReal) (M : Model β φ.toFun) := (compactError I
    (fun x => mollifiedCovarianceKernel M ε (k j) x (y j))
    (fun x => limitKernel M (k j) x (y j))).toReal
  have hV (ε : ℝ≥0) : Integrable (V ε) P :=
    (integrable_const C).mono'
      ((hc j).measurable.comp (measurable_freeEnergyVector ε y k)).aestronglyMeasurable
      (Eventually.of_forall fun M => by simpa only [Real.norm_eq_abs] using hb j _)
  obtain ⟨hE, htE⟩ := kernel_error_mean_tendsto P hB hind (k j) (y j) I hI hIy
  have hsmall : Tendsto (fun ε : PositiveReal =>
      3 * (∫ M, |V ⟨ε.val, ε.property.le⟩ M - V 0 M| ∂P) +
        C * ∫ M, E ε M ∂P) mollificationLimit (𝓝 0) := by
    simpa only [V, E, mollifiedCovarianceKernel, mul_zero, add_zero] using
      ((partial_error_tendsto P hB y k test j).2.const_mul 3).add (htE.const_mul C)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [hsmall.eventually (gt_mem_nhds hδ)] with ε hε
  intro x hx
  let K (M : Model β φ.toFun) := mollifiedCovarianceKernel M ε (k j) x (y j)
  let L (M : Model β φ.toFun) := limitKernel M (k j) x (y j)
  have hbK (M : Model β φ.toFun) : ‖K M‖ ≤ 3 := by
    rw [Real.norm_eq_abs]
    exact abs_pairingKernel_le_three M ε x (y j) (k j) _
  have hbL (M : Model β φ.toFun) : ‖L M‖ ≤ 3 / 2 := by
    rw [Real.norm_eq_abs]
    exact abs_limitKernel_le_three_halves M (k j) x (y j)
  have hK : Integrable K P := (integrable_const (3 : ℝ)).mono'
    (measurable_mollifiedCovarianceKernel ε (k j) x (y j)).aestronglyMeasurable
    (Eventually.of_forall hbK)
  have hL : Integrable L P := (integrable_const (3 / 2 : ℝ)).mono'
    (measurable_limitKernel (k j) x (y j)).aestronglyMeasurable
    (Eventually.of_forall hbL)
  have herr := integral_pair_product_error P (V ⟨ε.val, ε.property.le⟩) (V 0) K L
    (hV _) (hV 0) hK hL C 3 (Eventually.of_forall fun M => hb j _)
    (Eventually.of_forall fun M => abs_pairingKernel_le_three M ε x (y j) (k j) _)
  have he (M : Model β φ.toFun) : |K M - L M| ≤ E ε M := by
    have hbound := pairing_compactError_le M ε (k j) (y j) I
      (fun u => pairing_integrable M ε u (y j) (k j))
    have hfin := lt_of_le_of_lt hbound ENNReal.ofReal_lt_top
    have hs : ENNReal.ofReal |K M - L M| ≤ compactError I
        (fun u => pairingKernel M ⟨ε.val, ε.property.le⟩ (k j) u (y j)
          ⟨psi φ ε, pairing_integrable M ε u (y j) (k j)⟩)
        (fun u => limitKernel M (k j) u (y j)) := le_iSup_of_le ⟨x, hx⟩ le_rfl
    simpa only [E, mollifiedCovarianceKernel, ENNReal.toReal_ofReal (abs_nonneg _)] using
      ENNReal.toReal_mono hfin.ne hs
  have hmean := integral_mono_ae herr.2.2.2.1 (hE ε) (Eventually.of_forall he)
  rw [Real.dist_eq, abs_sub_comm]
  simpa only [V, K, L, mollifiedCovarianceKernel, mul_comm] using!
    (herr.2.2.2.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmean hC))).trans_lt hε

/-- The scale-uniform log-partition moments and linear test growth pass the
expected free-energy product to its unmollified limit;
Z, proof of `thm:multilevel-identity`, R, `LPcvg_eps`. -/
theorem energy_product_tendsto {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    {m : ℕ} (y : Fin m → ℝ) (k : Fin m → Fin 2) (test : BoundedGradientTest m)
    (x : ℝ) :
    (∀ ε : PositiveReal, Integrable (fun M =>
      test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) * F M ⟨ε.val, ε.property.le⟩ x 0) P) ∧
    Integrable (fun M => test.val (freeEnergyVector M 0 y k) * F M 0 x 0) P ∧
    Tendsto (fun ε : PositiveReal => ∫ M,
      test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) * F M ⟨ε.val, ε.property.le⟩ x 0 ∂P)
      mollificationLimit (𝓝 (∫ M, test.val (freeEnergyVector M 0 y k) * F M 0 x 0 ∂P)) := by
  classical
  have : NeBot mollificationLimit := smoothing_filter_neBot
  have : mollificationLimit.IsCountablyGenerated := by unfold mollificationLimit; infer_instance
  choose g hg hgb using fun j : Fin m => free_energy_uniform_majorant P hB (y j) 2 (by norm_num)
  obtain ⟨gx, hgx, hgxb⟩ := free_energy_uniform_majorant P hB x 2 (by norm_num)
  let S (M : Model β φ.toFun) := ∑ j, |g j M|
  have hS : MemLp S 2 P := by
    apply memLp_finsetSum
    intro j _
    simpa only [Real.norm_eq_abs, ENNReal.ofReal_ofNat] using (hg j).norm
  have hx2 : MemLp gx 2 P := by simpa only [ENNReal.ofReal_ofNat] using hgx
  obtain ⟨B, hgrowth⟩ := bounded_gradient_test_linear_growth test
  let H (M : Model β φ.toFun) := |test.val 0| + (B : ℝ) * S M
  have hconst : MemLp (fun _ : Model β φ.toFun => |test.val 0|) 2 P := memLp_const _
  have hH : MemLp H 2 P := hconst.add (hS.const_mul (B : ℝ))
  have hHpos (M : Model β φ.toFun) : 0 ≤ H M :=
    add_nonneg (abs_nonneg _) (mul_nonneg B.coe_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _))
  -- The finite family of scale-uniform majorants is chosen on one event.
  have hdom : ∀ᵐ M ∂P, ∀ ε : ℝ≥0, ε ≤ 1 →
      ‖test.val (freeEnergyVector M ε y k) * F M ε x 0‖ ≤ H M * |gx M| := by
    filter_upwards [ae_all_iff.mpr hgb, hgxb] with M hM hxM
    intro ε hε
    have hv : ‖freeEnergyVector M ε y k‖ ≤ S M := by
      apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg (g j M))).mpr
      intro j
      rw [Real.norm_eq_abs]
      exact ((hM j ε hε (k j)).trans (le_abs_self _)).trans
        (Finset.single_le_sum (fun r _ => abs_nonneg (g r M)) (Finset.mem_univ j))
    have ht := (hgrowth (freeEnergyVector M ε y k)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv B.coe_nonneg))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ht ((hxM ε hε 0).trans (le_abs_self _)) (abs_nonneg _) (hHpos M)
  have hi (ε : PositiveReal) : Integrable (fun M =>
      test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) * F M ⟨ε.val, ε.property.le⟩ x 0) P := by
    have hf : MemLp (fun M => F M ⟨ε.val, ε.property.le⟩ x 0) 2 P := by
      simpa only [ENNReal.ofReal_ofNat] using free_energy_memLp P hB ε x 0 2 (by norm_num)
    exact (free_energy_test_memLp_two P hB y k test ε).integrable_mul hf
  have hm (ε : PositiveReal) := (hi ε).aestronglyMeasurable
  have hsmall : ∀ᶠ ε : PositiveReal in mollificationLimit,
      (⟨ε.val, ε.property.le⟩ : ℝ≥0) ≤ 1 :=
    smoothing_scale_tendsto.eventually ((eventually_lt_nhds (by norm_num : (0 : ℝ≥0) < 1)).mono fun _ h => h.le)
  have hlim : ∀ᵐ M ∂P, Tendsto (fun ε : PositiveReal =>
      test.val (freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k) * F M ⟨ε.val, ε.property.le⟩ x 0)
      mollificationLimit (𝓝 (test.val (freeEnergyVector M 0 y k) * F M 0 x 0)) := by
    filter_upwards [ae_free_energy_tendsto P hB] with M hM
    have hv : Tendsto (fun ε : PositiveReal => freeEnergyVector M ⟨ε.val, ε.property.le⟩ y k)
        mollificationLimit (𝓝 (freeEnergyVector M 0 y k)) := tendsto_pi_nhds.mpr fun j => hM (y j) (k j)
    exact (test.property.1.continuous.continuousAt.tendsto.comp hv).mul (hM x 0)
  have hxabs : MemLp (fun M => |gx M|) 2 P := by
    simpa only [Real.norm_eq_abs] using hx2.norm
  have hmajorant : Integrable (fun M => H M * |gx M|) P := hH.integrable_mul hxabs
  have hm0 := aestronglyMeasurable_of_tendsto_ae mollificationLimit hm hlim
  refine ⟨hi, hmajorant.mono' hm0 (hdom.mono fun M hM => hM 0 (by norm_num)), ?_⟩
  exact tendsto_integral_filter_of_dominated_convergence (fun M => H M * |gx M|)
    (Eventually.of_forall hm) (hsmall.mono fun ε hε => hdom.mono fun M hM => hM _ hε)
    hmajorant hlim

/-- At positive-level coincidences the atomless terminal comparison is
continuous as well; Z, `eq:spatial-TV-continuity` and the extension in
`thm:multilevel-identity`. -/
theorem kernel_continuousAt_on_domain {β : PositiveReal} {φ : RealMollifier}
    (M : PolynomialModel β φ.toFun) (hz : ∀ i, M.val.val i 0 = 0)
    (k : Fin 2) (y x : ℝ) (hx : k = 0 → x ≠ y) :
    ContinuousAt (fun u => limitKernel M.val k u y) x := by
  exact continuousAt_limitKernel M hz k y x hx

/-- The expected limiting derivative is continuous throughout the stated
domain, including positive-level coincidences; Z, `thm:multilevel-identity`. -/
theorem expected_kernel_continuousAt {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    {m : ℕ} (y : Fin m → ℝ) (k : Fin m → Fin 2) (test : BoundedGradientTest m)
    (x : ℝ) (hx : ∀ j, k j = 0 → x ≠ y j) :
    (∀ (u : ℝ) (j : Fin m), Integrable (fun M =>
      testPartial test j (freeEnergyVector M 0 y k) * limitKernel M (k j) u (y j)) P) ∧
    ContinuousAt (fun u => ∑ j, ∫ M, testPartial test j (freeEnergyVector M 0 y k) *
      limitKernel M (k j) u (y j) ∂P) x := by
  refine ⟨fun u j => integrable_testPartial_limitKernel P y k test j u, ?_⟩
  obtain ⟨_, C, hC, hb⟩ := testPartial_regular_bound test
  have hz : ∀ᵐ M ∂P, ∀ i, M.val i 0 = 0 :=
    ae_all_iff.mpr fun i => (hB i).aemeasurable_and_zero_provider.2
  apply tendsto_finsetSum
  intro j _
  apply continuousAt_of_dominated (bound := fun _ => C * (3 / 2 : ℝ))
  · exact Eventually.of_forall fun u => (integrable_testPartial_limitKernel P y k test j u).aestronglyMeasurable
  · exact Eventually.of_forall fun u => Eventually.of_forall fun M => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hb j _) (abs_limitKernel_le_three_halves M (k j) u (y j)) (abs_nonneg _) hC
  · exact integrable_const _
  · filter_upwards [(polynomial_envelope_tail_provider P hB).1, hz] with M hM hzero
    exact continuousAt_const.mul (kernel_continuousAt_on_domain ⟨M, hM⟩ hzero (k j) (y j) x (hx j))

end BurkeLayer

end KPZHorizon.Zhang
