module

public import KPZInvariance.Chaos.GreenIdentificationAux
public import GreensCDRP.External.Provider.MultipleWienerIntegralUnique
import GreensCDRP.MeasureTheory.ContinuousMapEvaluation

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace KPZInvariance

private theorem greenChaos_series {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (I : (n : ℕ) →
      Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ n, GreensCDRP.IsMultipleWienerIntegral P W n (I n))
    (s : ℝ) (T : {a : ℝ // 0 < a}) (x y : ℝ) :
    ∃ H : Lp ℝ 2 P,
      (H : Ω → ℝ) =ᵐ[P] (fun ω => GreensCDRP.greenFunction (Z ω) 1 s y (s + T) x
        (lt_add_of_pos_right s T.property)) ∧
      Summable (fun n => ‖I n (greenChaosKernel n s T x y)‖) ∧
      HasSum (fun n => I n (greenChaosKernel n s T x y)) H := by
  classical
  let f (n : ℕ) := I n (greenChaosKernel n s T x y)
  have hspec := greenChaosKernel_spec_provider P W hW I hI s T x
  have hnorm : Summable (fun n => ‖f n‖) := by
    simpa only [f, fun n => (hspec.1 n y).2] using
      (greenChaosNormFactor_summable_provider T x).2.2.1.mul_left
        (GreensCDRP.heat T (x - y))
  have hsum := hnorm.of_norm.hasSum
  -- Same multiple integrals: uniqueness puts the Green field on the given chaos action.
  obtain ⟨I', hI', hfield⟩ := hZ.2
  have hEq : I' = I := funext fun n =>
    GreensCDRP.Provider.isMultipleWienerIntegral_unique Ω P W hW n (I' n) (I n) (hI' n) (hI n)
  subst I'
  obtain ⟨V, ⟨g, hg, hlim⟩, hV⟩ :=
    (hfield s y (s + T) x 1 (le_of_lt (lt_add_of_pos_right s T.property))).1
      (lt_add_of_pos_right s T.property)
  let c := GreensCDRP.heat T (x - y)
  have hc : c ≠ 0 := (GreensCDRP.HeatKernel.heat_pos T.property _).ne'
  -- Positive orders agree after removing the heat normalization.
  have hk (n : ℕ) (hn : 1 ≤ n) : greenChaosKernel n s T x y = c • g n := by
    apply Lp.ext
    filter_upwards [(hspec.1 n y).1, hg n hn, Lp.coeFn_smul c (g n)] with q hq hgn hsm
    rw [hsm, Pi.smul_apply, smul_eq_mul, hgn, hq, add_sub_cancel_left]
    exact (mul_div_cancel₀ _ hc).symm
  have hp : Tendsto (fun N => ∑ n ∈ Finset.Icc 1 N, f n) atTop (𝓝 (c • V)) := by
    convert hlim.const_smul c using 1
    funext N
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    dsimp only [f]
    rw [hk n (Finset.mem_Icc.mp hn).1, map_smul, one_pow, one_smul]
  have hfinite (N : ℕ) : (∑ n ∈ Finset.range (N + 1), f n) =
      f 0 + ∑ n ∈ Finset.Icc 1 N, f n := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega)]
      abel
  have hlimfull : Tendsto (fun N => ∑ n ∈ Finset.range (N + 1), f n) atTop
      (𝓝 (f 0 + c • V)) := by
    simp_rw [hfinite]
    exact tendsto_const_nhds.add hp
  have hH : (∑' n, f n) = f 0 + c • V :=
    tendsto_nhds_unique
      (hsum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) hlimfull
  -- The order-zero heat term completes the Green series.
  refine ⟨∑' n, f n, ?_, hnorm, hsum⟩
  rw [hH]
  filter_upwards [Lp.coeFn_add (f 0) (c • V), hspec.2 y,
    Lp.coeFn_smul c V, hV] with ω hadd hzero hsm hz
  simp only [hadd, Pi.add_apply, f, hzero, hsm, Pi.smul_apply, smul_eq_mul]
  rw [GreensCDRP.greenFunction, GreensCDRP.normalizedGreen, hz, add_sub_cancel_left]
  dsimp [c]
  ring

/-- The point-to-point chaos series has jointly measurable representatives
in the initial endpoint and forcing, and sums to the same Green field;
[BI-6.1]. Positive-order section identities hold for almost every endpoint,
which suffices for Fubini. The API `GaussianAnalysis.exists_joint_l2_representative`
provides the global joint version in place of the source's local product-L²
construction and countable patching, packaged in general form.
`GaussianAnalysis.eLpNorm_joint_l2_representative` verifies its local product
`L²` membership; no samplewise linear noise is assumed.
Planned deviation BI-DEV-1 (campaigns/brownian-invariance/DEVIATIONS.md). -/
theorem exists_greenChaos_joint_expansion_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (I : (n : ℕ) →
      Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ n, GreensCDRP.IsMultipleWienerIntegral P W n (I n))
    (s : ℝ) (T : {a : ℝ // 0 < a}) (x : ℝ) :
    ∃ (A : ℕ → ℝ × Ω → ℝ) (H : ℝ → Lp ℝ 2 P),
      (∀ n, Measurable[MeasurableSpace.prod inferInstance
        (MeasurableSpace.comap (fun ω h => W h ω) inferInstance)] (A n)) ∧
      (∀ n, ∀ᵐ y : ℝ ∂volume,
        (fun ω => A n (y, ω)) =ᵐ[P] (I n (greenChaosKernel n s T x y) : Ω → ℝ)) ∧
      (∀ (n : ℕ) (m : ℤ), MemLp (A n) 2
        ((volume.restrict (Ico (m : ℝ) (m + 1))).prod P)) ∧
      (∀ (y : ℝ) (ω : Ω), A 0 (y, ω) = GreensCDRP.heat T (x - y)) ∧
      (∀ y : ℝ, (H y : Ω → ℝ) =ᵐ[P] fun ω =>
        GreensCDRP.greenFunction (Z ω) 1 s y (s + T) x
          (lt_add_of_pos_right s T.property)) ∧
      (∀ y : ℝ, Summable (fun n => ‖I n (greenChaosKernel n s T x y)‖)) ∧
      (∀ y : ℝ, HasSum (fun n => I n (greenChaosKernel n s T x y)) (H y)) ∧
      (∀ᵐ y : ℝ ∂volume, ∀ᵐ ω ∂P,
        HasSum (fun n => A n (y, ω))
          (GreensCDRP.greenFunction (Z ω) 1 s y (s + T) x
            (lt_add_of_pos_right s T.property))) := by
  classical
  -- Choose the global joint version with local product-L² bounds (BI-DEV-1).
  obtain ⟨A, hAm, hAr, hAl, hA0⟩ := exists_greenChaos_representatives P W hW I hI s T x
  choose H hHr hnorm hsum using fun y => greenChaos_series P W hW Z hZ I hI s T x y
  refine ⟨A, H, hAm, fun n => ae_of_all _ (hAr n), hAl, hA0, hHr, hnorm, hsum, ?_⟩
  apply ae_of_all
  intro y
  have hn : ∑' n, ‖I n (greenChaosKernel n s T x y)‖ₑ ≠ ∞ :=
    tsum_enorm_ne_top_iff_summable_norm.mpr (hnorm y)
  have hcoe := Lp.hasSum_coeFn_tsum hn
  rw [(hsum y).tsum_eq] at hcoe
  filter_upwards [hcoe, hHr y, ae_all_iff.mpr (fun n => hAr n y)] with ω hs hr ha
  rw [hr] at hs
  exact hs.congr_fun ha

/-- Integrating the Green chaos series against `g = exp(B)` gives the
unmollified random-initial chronological expansion in [BI-6.1]. The initial
path and forcing stay in their original independent coupling. Joint
representatives and endpoint integrability are conclusions, not premises.
The Bochner kernel integral equals the literal `K_n^g`; both limiting and
mollified coefficients use the same random-kernel chaos action.
Order zero is `P_T g(x)`. The series sum is the positive finite superposition
of [BI-2.2], with both its real-integral and lower-integral identifications. -/
theorem exists_greenSuperposition_chronological_expansion_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (I : (n : ℕ) →
      Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : ∀ n, GreensCDRP.IsMultipleWienerIntegral P S.W n (I n))
    (s : ℝ) (T : {a : ℝ // 0 < a}) (x : ℝ) :
    ∃ (A : ℕ → ℝ × Ω → ℝ) (U : ℕ → ℝ → Lp ℝ 2 P)
      (K : (n : ℕ) → Lp (Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) 2 P)
      (Q : ℕ → Lp ℝ 2 P) (V : Lp ℝ 2 P),
      (∀ n, Measurable[MeasurableSpace.prod inferInstance
        (MeasurableSpace.comap (fun ω h => S.W h ω) inferInstance)] (A n)) ∧
      (∀ n, ∀ᵐ y : ℝ ∂volume,
        (fun ω => A n (y, ω)) =ᵐ[P] (I n (greenChaosKernel n s T x y) : Ω → ℝ)) ∧
      (∀ n, ∀ᵐ y : ℝ ∂volume,
        (U n y : Ω → ℝ) =ᵐ[P] fun ω => initialProfile (S.B ω) 0 y * A n (y, ω)) ∧
      (∀ n, ∀ᵐ y : ℝ ∂volume,
        ‖U n y‖ = Real.exp |y| * GreensCDRP.heat T (x - y) * greenChaosNormFactor T n) ∧
      (∀ n, Integrable (U n) (volume : Measure ℝ)) ∧
      (∀ n, Q n = ∫ y, U n y) ∧
      (∀ n, Integrable (fun p : ℝ × Ω =>
        initialProfile (S.B p.2) 0 p.1 * A n p) (volume.prod P)) ∧
      (∀ n, ∀ᵐ ω ∂P,
        Integrable (fun y => initialProfile (S.B ω) 0 y * A n (y, ω)) ∧
        (Q n : Ω → ℝ) ω = ∫ y, initialProfile (S.B ω) 0 y * A n (y, ω)) ∧
      (∀ n, ∀ᵐ ω ∂P,
        Integrable (fun y => initialProfile (S.B ω) 0 y • greenChaosKernel n s T x y) ∧
        (K n : Ω → Lp ℝ 2 (volume : Measure (Fin n → ℝ × ℝ))) ω =
          ∫ y, initialProfile (S.B ω) 0 y • greenChaosKernel n s T x y) ∧
      (∀ n, ∀ᵐ ω ∂P, ∀ᵐ z : Fin n → ℝ × ℝ ∂volume,
        ∃ hb : Integrable (fun y => GreensCDRP.rhoK n s y (s + T) x z *
          initialProfile (S.B ω) 0 y),
          K n ω z = initialChaosKernel n s T x (initialProfile (S.B ω) 0)
            (fun i => (z i).1) (fun i => (z i).2) hb) ∧
      (∀ n, ∃ hK : K n ∈ initialChronologicalKernelSpace P S.B n,
        ∀ J, IsInitialChaosAction P S.B I J → Q n = J n ⟨K n, hK⟩) ∧
      (∀ n, ‖Q n‖ ^ 2 = ‖K n‖ ^ 2) ∧
      (∀ n j, n ≠ j → inner ℝ (Q n) (Q j) = 0) ∧
      (∀ᵐ ω ∂P,
        ∃ hb : Integrable (fun y => GreensCDRP.heat T (x - y) *
          initialProfile (S.B ω) 0 y),
          (Q 0 : Ω → ℝ) ω = initialHeatAverage T (initialProfile (S.B ω) 0) x hb) ∧
      Summable (fun n => ‖Q n‖) ∧
      HasSum Q V ∧
      (∀ᵐ ω ∂P,
        Integrable (fun y => GreensCDRP.greenFunction (Z ω) 1 s y (s + T) x
          (lt_add_of_pos_right s T.property) * initialProfile (S.B ω) 0 y) ∧
        (V : Ω → ℝ) ω = ∫ y, GreensCDRP.greenFunction (Z ω) 1 s y (s + T) x
          (lt_add_of_pos_right s T.property) * initialProfile (S.B ω) 0 y) ∧
      (∀ᵐ ω ∂P, 0 < (V : Ω → ℝ) ω ∧
        GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s T.property)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0)) ≠ ∞ ∧
        GreensCDRP.superposition (Z ω) 1 s (s + T) x
          (lt_add_of_pos_right s T.property)
          (GreensCDRP.initialDensityMeasure (initialProfile (S.B ω) 0)) =
            ENNReal.ofReal ((V : Ω → ℝ) ω)) := by
  classical
  have hB : Measurable S.B := aemeasurable_iff_measurable.mp
    S.brownian.aemeasurable_and_zero_provider.1
  obtain ⟨J, hJ, hJu, hJi, hJo⟩ := exists_initialChaosAction_provider P S I hI
  have hJn (n : ℕ) (F : initialChronologicalKernelSpace P S.B n) : ‖J n F‖ = ‖F.1‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [real_inner_self_eq_norm_sq] using (hJi n F F).1
  -- Form the initial-measurable tensors before integrating endpoints.
  obtain ⟨F, U, hFm, hFr, hUF, hUm, hUr, hFn, hUn, hFi, hUi⟩ :=
    exists_weighted_green_kernels P S I J hJ hJn s T x
  obtain ⟨A, hAm, hAr, _, hA0⟩ :=
    exists_greenChaos_representatives P S.W S.white_noise I hI s T x
  choose H hHr hHn hHs using fun y => greenChaos_series P S.W S.white_noise Z hZ I hI s T x y
  let L (y : ℝ) := ∑' n, U n y
  have hsumU (y : ℝ) : Summable (fun n => ‖U n y‖) := by
    simpa only [hUn] using (greenChaosNormFactor_summable_provider T x).2.2.1.mul_left
      (Real.exp |y| * GreensCDRP.heat T (x - y))
  have hsL (y : ℝ) : HasSum (fun n => U n y) (L y) := (hsumU y).of_norm.hasSum
  have hLr (y : ℝ) : (L y : Ω → ℝ) =ᵐ[P] fun ω =>
      initialProfile (S.B ω) 0 y * GreensCDRP.greenFunction (Z ω) 1 s y (s + T) x
        (lt_add_of_pos_right s T.property) := by
    have h := L2_hasSum_weighted_coe P (fun n => I n (greenChaosKernel n s T x y))
      (fun n => U n y) (H y) (L y) (fun ω => initialProfile (S.B ω) 0 y)
      (hHn y) (hsumU y) (hHs y) (hsL y) (fun n => hUr n y)
    filter_upwards [h, hHr y] with ω hω hy
    rw [hω, hy]
  have ha : Integrable (fun y : ℝ => Real.exp |y| * GreensCDRP.heat T (x - y)) := by
    simpa only [(greenChaosNormFactor_summable_provider T x).1, mul_one] using
      (greenChaosNormFactor_summable_provider T x).2.2.2.1 0
  -- Minkowski and the common summable envelope permit termwise integration.
  obtain ⟨K, hK, Q, V, hLi, _, _, hKs, hKo, hQJ, hQU, hV, hQn, hQs⟩ :=
    exists_integrated_initialChaos_series volume P S.B hB J F U L
      (fun y : ℝ => Real.exp |y| * GreensCDRP.heat T (x - y))
      (greenChaosNormFactor T) (fun n => (hFm n).aestronglyMeasurable)
      (fun n => (hUm n).aestronglyMeasurable) ha
      (greenChaosNormFactor_summable_provider T x).2.2.1
      (fun n y => (hFn n y).le) (fun n y => (hUn n y).le) hUF hsL
  have hcompare := initialChaosAction_kernel_comparisons P S.B I J hJu hJn hJo K hK Q hQJ
  let b : ℝ × Ω → ℝ := fun p => initialProfile (S.B p.2) 0 p.1
  have hbm : StronglyMeasurable b := by
    simp only [b, initialProfile, ContinuousMap.coe_mk, zero_mul, add_zero]
    exact (continuous_eval.measurable.comp ((hB.comp measurable_snd).prodMk measurable_fst)).exp.stronglyMeasurable
  have hmnoise : MeasurableSpace.comap (fun ω h => S.W h ω) inferInstance ≤
      (inferInstance : MeasurableSpace Ω) := (measurable_pi_iff.mpr S.white_noise.1).comap_le
  have hAsm (n : ℕ) : StronglyMeasurable (A n) :=
    ((hAm n).comp (measurable_fst.prodMk (measurable_snd.mono le_rfl hmnoise))).stronglyMeasurable
  have hUrA (n : ℕ) (y : ℝ) : (fun ω => b (y, ω) * A n (y, ω)) =ᵐ[P] (U n y : Ω → ℝ) := by
    filter_upwards [hUr n y, hAr n y] with ω hu ha
    exact (hu.trans (congrArg (fun c => initialProfile (S.B ω) 0 y * c) ha.symm)).symm
  have hscalar (n : ℕ) := GaussianAnalysis.integral_parameterized_image_ae_provider
    volume P (ContinuousLinearMap.id ℝ (Lp ℝ 2 P)) (U n) (hUi n)
    (fun p => b p * A n p) (hbm.mul (hAsm n)) (ae_of_all _ (hUrA n))
  have hQr (n : ℕ) : ∀ᵐ ω ∂P,
      Integrable (fun y => initialProfile (S.B ω) 0 y * A n (y, ω)) ∧
      (Q n : Ω → ℝ) ω = ∫ y, initialProfile (S.B ω) 0 y * A n (y, ω) := by
    rw [hQU n]
    filter_upwards [(hscalar n).2.1, (hscalar n).2.2.2.2] with ω hi hr
    exact ⟨hi, hr.symm⟩
  -- Literal kernel identification: vector and scalar Fubini integrate the same first heat factor.
  have hKr (n : ℕ) := integral_initialChronologicalKernel_section_pair volume P S.B hB n
    (F n) (hFi n) (greenChaosKernel n s T x)
    (stronglyMeasurable_greenChaosKernel n s T x)
    (fun p => GreensCDRP.rhoK n s p.1 (s + T) x p.2)
    (measurable_rhoK_comp n measurable_const measurable_fst measurable_const measurable_const measurable_snd).stronglyMeasurable
    (fun y => (greenChaosKernel_spec_provider P S.W S.white_noise I hI s T x).1 n y |>.1)
    b hbm (hFr n) (K n) (hKs n) (hKo n)
  have hKliteral (n : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ z : Fin n → ℝ × ℝ ∂volume,
      ∃ hb : Integrable (fun y => GreensCDRP.rhoK n s y (s + T) x z * initialProfile (S.B ω) 0 y),
        K n ω z = initialChaosKernel n s T x (initialProfile (S.B ω) 0)
          (fun i => (z i).1) (fun i => (z i).2) hb := by
    filter_upwards [(hKr n).2] with ω hω
    filter_upwards [hω] with z hz
    have hi : Integrable (fun y => GreensCDRP.rhoK n s y (s + T) x z * initialProfile (S.B ω) 0 y) := by
      simpa only [b, mul_comm] using hz.1
    refine ⟨hi, ?_⟩
    simpa only [initialChaosKernel, b, Prod.mk.eta, mul_comm] using hz.2
  let R : ℝ × Ω → ℝ := fun p => initialProfile (S.B p.2) 0 p.1 *
    GreensCDRP.greenFunction (Z p.2) 1 s p.1 (s + T) x (lt_add_of_pos_right s T.property)
  have hRm : StronglyMeasurable R := by
    let : LocallyCompactSpace ↥GreensCDRP.timeOrderedQuadruples :=
      GreensCDRP.isClosed_orderedQuad.locallyCompactSpace
    apply hbm.mul
    unfold GreensCDRP.greenFunction GreensCDRP.normalizedGreen
    apply Measurable.stronglyMeasurable
    apply Measurable.mul
    · exact GreensCDRP.measurable_heat.comp (measurable_const.prodMk (measurable_const.sub measurable_fst))
    · have hcoord : Measurable (fun p : ℝ × Ω =>
          ((⟨(s, p.1, s + T, x), (lt_add_of_pos_right s T.property).le⟩ :
            ↥GreensCDRP.timeOrderedQuadruples), (1 : ℝ))) :=
        ((measurable_const.prodMk (measurable_fst.prodMk
          (measurable_const.prodMk measurable_const))).subtype_mk).prodMk measurable_const
      exact continuous_eval.measurable.comp ((hZ.1.comp measurable_snd).prodMk hcoord)
  have hVr := GaussianAnalysis.integral_parameterized_image_ae_provider volume P
    (ContinuousLinearMap.id ℝ (Lp ℝ 2 P)) L hLi R hRm
    (ae_of_all _ (fun y => (hLr y).symm))
  have hVrep : ∀ᵐ ω ∂P,
      Integrable (fun y => GreensCDRP.greenFunction (Z ω) 1 s y (s + T) x
        (lt_add_of_pos_right s T.property) * initialProfile (S.B ω) 0 y) ∧
      (V : Ω → ℝ) ω = ∫ y, GreensCDRP.greenFunction (Z ω) 1 s y (s + T) x
        (lt_add_of_pos_right s T.property) * initialProfile (S.B ω) 0 y := by
    rw [hV]
    filter_upwards [hVr.2.1, hVr.2.2.2.2] with ω hi he
    exact ⟨by simpa only [R, mul_comm] using hi,
      by simpa only [R, mul_comm, ContinuousLinearMap.id_apply] using he.symm⟩
  refine ⟨A, U, K, Q, V, hAm, fun n => ae_of_all _ (hAr n), ?_, ?_, hUi, hQU,
    fun n => (hscalar n).1, hQr, fun n => (hKr n).1, hKliteral,
    hcompare.1, hcompare.2.1, hcompare.2.2, ?_, hQn, hQs, hVrep, ?_⟩
  · intro n
    apply ae_of_all
    intro y
    exact (hUrA n y).symm
  · exact fun n => ae_of_all _ (hUn n)
  · filter_upwards [hQr 0] with ω hω
    have he (y : ℝ) : initialProfile (S.B ω) 0 y * A 0 (y, ω) =
        GreensCDRP.heat T (x - y) * initialProfile (S.B ω) 0 y := by rw [hA0]; ring
    refine ⟨hω.1.congr (ae_of_all _ he), ?_⟩
    exact hω.2.trans (integral_congr_ae (ae_of_all _ he))
  · filter_upwards [hVrep, brownian_superposition_ae_provider P S Z hZ 0 s] with ω hv hs
    obtain ⟨_, hp, hf, he⟩ := (hs (s + T) (lt_add_of_pos_right s T.property)).1 x
    exact ⟨hv.2 ▸ hp, hf.ne, he.symm.trans (congrArg ENNReal.ofReal hv.2.symm)⟩

end KPZInvariance

end
