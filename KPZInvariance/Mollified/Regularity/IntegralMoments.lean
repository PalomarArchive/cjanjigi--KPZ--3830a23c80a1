module

public import KPZInvariance.Mollified.Regularity.GaussianMoments
public import KPZInvariance.Mollified.HeightMeasurable
public import Mathlib.MeasureTheory.Integral.Prod

/-! Path averages, normalization and spatial moment estimates for [BI-5.2]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

/-- Probability Jensen transfers an annealed nonnegative weight moment to
its path average, retaining the numerical bound; [BI-5.2]. -/
theorem path_average_rpow_moment {A Ω : Type*}
    [MeasurableSpace A] [MeasurableSpace Ω]
    (ρ : Measure A) [IsProbabilityMeasure ρ] (P : Measure Ω) [SFinite P]
    (f : A × Ω → ℝ) (hm : Measurable f) (hpos : ∀ a ω, 0 ≤ f (a, ω))
    (hf : Integrable f (ρ.prod P)) (q : ℝ) (hq : 1 ≤ q)
    (hpow : Integrable (fun z => f z ^ q) (ρ.prod P)) :
    (∀ᵐ ω ∂P, Integrable (fun a => f (a, ω)) ρ) ∧
    Integrable (fun ω => (∫ a, f (a, ω) ∂ρ) ^ q) P ∧
    (∫ ω, (∫ a, f (a, ω) ∂ρ) ^ q ∂P) ≤ ∫ z, f z ^ q ∂ρ.prod P := by
  refine ⟨hf.prod_left_ae, ?_⟩
  have haverage (ω : Ω) : 0 ≤ ∫ a, f (a, ω) ∂ρ := integral_nonneg fun a => hpos a ω
  have hJ : ∀ᵐ ω ∂P, (∫ a, f (a, ω) ∂ρ) ^ q ≤ ∫ a, f (a, ω) ^ q ∂ρ := by
    filter_upwards [hf.prod_left_ae, hpow.prod_left_ae] with ω hω hqω
    exact (convexOn_rpow hq).map_integral_le
      (Real.continuous_rpow_const (zero_le_one.trans hq)).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun a => hpos a ω) hω hqω
  have hi : Integrable (fun ω => (∫ a, f (a, ω) ∂ρ) ^ q) P := by
    apply hpow.integral_prod_right.mono'
      (hm.stronglyMeasurable.integral_prod_left'.measurable.pow_const q).aestronglyMeasurable
    filter_upwards [hJ] with ω hω
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (haverage ω) q)]
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ ω, ∫ a, f (a, ω) ^ q ∂ρ ∂P := integral_mono_ae hi hpow.integral_prod_right hJ
    _ = _ := (integral_prod_symm _ hpow).symm

/-- The elementary Hölder bound for a normalized nonnegative numerator;
used for the two insertions in [BI-5.2]. -/
theorem div_rpow_le_add_double_rpow {n z : ℝ} (hn : 0 ≤ n) (hz : 0 < z) (q : ℝ) :
    (n / z) ^ q ≤ n ^ (2 * q) + z ^ (-2 * q) := by
  rw [Real.div_rpow hn hz.le, div_eq_mul_inv, ← Real.rpow_neg hz.le]
  have ha : 0 ≤ n ^ q := Real.rpow_nonneg hn _
  have hb : 0 ≤ z ^ (-q) := Real.rpow_nonneg hz.le _
  have hyoung : n ^ q * z ^ (-q) ≤ (n ^ q) ^ 2 + (z ^ (-q)) ^ 2 := by
    nlinarith only [sq_nonneg (n ^ q - z ^ (-q)), mul_nonneg ha hb]
  have ha2 : (n ^ q) ^ 2 = n ^ (2 * q) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hn]
    congr 1
    ring
  have hb2 : (z ^ (-q)) ^ 2 = z ^ (-2 * q) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hz.le]
    congr 1
    ring
  rwa [ha2, hb2] at hyoung

/-- An endpoint exponential majorant integrates a jointly measurable
nonnegative path functional, uniformly in the reference Wiener law; [BI-5.2]. -/
theorem path_function_integral_bound {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (ν : StandardWienerLaw) (T : ℝ≥0) (x : ℝ)
    (f : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω → ℝ) (hm : Measurable f)
    (hn : ∀ X ω, 0 ≤ f (X, ω)) (hf : ∀ X, Integrable (fun ω => f (X, ω)) P)
    (B c : ℝ) (hc : 0 ≤ c)
    (hb : ∀ X, (∫ ω, f (X, ω) ∂P) ≤ B * Real.exp (c * |X ⟨T, T.2, le_rfl⟩|)) :
    Integrable f ((referencePathLaw ν T x).prod P) ∧
    (∫ z, f z ∂(referencePathLaw ν T x).prod P) ≤
      B * (4 * Real.exp (c * |x| + c ^ 2 * (T : ℝ) / 2)) := by
  have : IsProbabilityMeasure (referencePathLaw ν T x) := by
    unfold referencePathLaw
    infer_instance
  have hi : Integrable f ((referencePathLaw ν T x).prod P) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall hf, ?_⟩
    apply ((referencePathLaw_endpoint_exp_integrable ν T x c hc).const_mul B).mono'
      hm.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards with X
    simp_rw [Real.norm_of_nonneg (hn X _)]
    rw [Real.norm_of_nonneg (integral_nonneg (hn X))]
    exact hb X
  have hB : 0 ≤ B := by
    obtain ⟨X⟩ : Nonempty C(Icc (0 : ℝ) (T : ℝ), ℝ) := inferInstance
    have h := (integral_nonneg (hn X)).trans (hb X)
    exact nonneg_of_mul_nonneg_left h (Real.exp_pos _)
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi]
  calc
    _ ≤ ∫ X : C(Icc (0 : ℝ) (T : ℝ), ℝ),
        B * Real.exp (c * |X ⟨T, T.2, le_rfl⟩|) ∂referencePathLaw ν T x :=
      integral_mono_ae hi.integral_prod_left
        ((referencePathLaw_endpoint_exp_integrable ν T x c hc).const_mul _)
        (Filter.Eventually.of_forall hb)
    _ = B * (∫ X : C(Icc (0 : ℝ) (T : ℝ), ℝ),
        Real.exp (c * |X ⟨T, T.2, le_rfl⟩|) ∂referencePathLaw ν T x) := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (referencePathLaw_endpoint_exp_bound ν T x c hc).2 hB

/-- Positive path averages normalized by a positive random denominator
have moments controlled by doubled numerator and inverse-denominator moments;
the Hölder normalization step of [BI-5.2]. -/
theorem normalized_path_average_rpow_bound {A Ω : Type*}
    [MeasurableSpace A] [MeasurableSpace Ω]
    (ρ : Measure A) [IsProbabilityMeasure ρ] (P : Measure Ω) [SFinite P]
    (f : A × Ω → ℝ) (hm : Measurable f) (hn : ∀ a ω, 0 ≤ f (a, ω))
    (hf : Integrable f (ρ.prod P)) (p : ℝ) (hp : 1 ≤ p)
    (hpow : Integrable (fun z => f z ^ (2 * p)) (ρ.prod P))
    (Z : Ω → ℝ) (mZ : Measurable Z) (hZ : ∀ ω, 0 < Z ω)
    (hZi : Integrable (fun ω => Z ω ^ (-2 * p)) P) :
    (∫⁻ ω, ((∫⁻ a, ENNReal.ofReal (f (a, ω)) ∂ρ) / ENNReal.ofReal (Z ω)) ^ p ∂P) ≤
      ENNReal.ofReal ((∫ z, f z ^ (2 * p) ∂ρ.prod P) + (∫ ω, Z ω ^ (-2 * p) ∂P)) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  have hmoment := (path_average_rpow_moment ρ P f hm hn hf (2 * p) (by linarith only [hp]) hpow).2
  let N := fun ω => ∫ a, f (a, ω) ∂ρ
  have hN (ω : Ω) : 0 ≤ N ω := integral_nonneg (fun a => hn a ω)
  have mN : Measurable N := hm.stronglyMeasurable.integral_prod_left'.measurable
  have hNp : MemLp (fun ω => N ω ^ p) 2 P := by
    apply (memLp_two_iff_integrable_sq (mN.pow_const p).aestronglyMeasurable).mpr
    simpa only [← Real.rpow_two, ← Real.rpow_mul (hN _), mul_comm p 2] using hmoment.1
  have hZp : MemLp (fun ω => Z ω ^ (-p)) 2 P := by
    apply (memLp_two_iff_integrable_sq (mZ.pow_const (-p)).aestronglyMeasurable).mpr
    convert hZi using 1
    funext ω
    rw [← Real.rpow_two, ← Real.rpow_mul (hZ ω).le]
    congr 1
    ring
  have hquot (ω : Ω) : (N ω / Z ω) ^ p = N ω ^ p * Z ω ^ (-p) := by
    rw [Real.div_rpow (hN ω) (hZ ω).le, Real.rpow_neg (hZ ω).le, div_eq_mul_inv]
  -- Hölder separates the numerator from the inverse normalization.
  have hi : Integrable (fun ω => (N ω / Z ω) ^ p) P :=
    (hNp.integrable_mul hZp).congr (Filter.Eventually.of_forall fun ω => (hquot ω).symm)
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (hN ω) p)
    (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (hZ ω).le (-p))
    (by simpa only [ENNReal.ofReal_ofNat] using hNp)
    (by simpa only [ENNReal.ofReal_ofNat] using hZp)
  have hF (ω : Ω) : (N ω ^ p) ^ (2 : ℝ) = N ω ^ (2 * p) := by
    rw [← Real.rpow_mul (hN ω)]
    congr 1
    ring
  have hG (ω : Ω) : (Z ω ^ (-p)) ^ (2 : ℝ) = Z ω ^ (-2 * p) := by
    rw [← Real.rpow_mul (hZ ω).le]
    congr 1
    ring
  simp_rw [hF, hG, ← Real.sqrt_eq_rpow] at hCS
  have hI : 0 ≤ ∫ ω, N ω ^ (2 * p) ∂P := integral_nonneg fun ω => Real.rpow_nonneg (hN ω) _
  have hJ : 0 ≤ ∫ ω, Z ω ^ (-2 * p) ∂P := integral_nonneg fun ω => Real.rpow_nonneg (hZ ω).le _
  have hsum : Real.sqrt (∫ ω, N ω ^ (2 * p) ∂P) * Real.sqrt (∫ ω, Z ω ^ (-2 * p) ∂P) ≤
      (∫ ω, N ω ^ (2 * p) ∂P) + (∫ ω, Z ω ^ (-2 * p) ∂P) := by
    nlinarith only [sq_nonneg (Real.sqrt (∫ ω, N ω ^ (2 * p) ∂P) -
      Real.sqrt (∫ ω, Z ω ^ (-2 * p) ∂P)), Real.sq_sqrt hI, Real.sq_sqrt hJ, hI, hJ]
  have heq : (fun ω => ((∫⁻ a, ENNReal.ofReal (f (a, ω)) ∂ρ) / ENNReal.ofReal (Z ω)) ^ p) =ᵐ[P]
      fun ω => ENNReal.ofReal (((∫ a, f (a, ω) ∂ρ) / Z ω) ^ p) := by
    filter_upwards [hf.prod_left_ae] with ω hω
    rw [← ofReal_integral_eq_lintegral_ofReal hω (Filter.Eventually.of_forall (hn · ω)),
      ← ENNReal.ofReal_div_of_pos (hZ ω),
      ← ENNReal.ofReal_rpow_of_nonneg (div_nonneg (hN ω) (hZ ω).le) hp0]
  rw [lintegral_congr_ae heq, ← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (div_nonneg (hN ω) (hZ ω).le) p)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = ∫ ω, N ω ^ p * Z ω ^ (-p) ∂P := integral_congr_ae (Filter.Eventually.of_forall hquot)
    _ ≤ _ := hCS.trans (hsum.trans (add_le_add hmoment.2 le_rfl))

/-- The pathwise initial slope is jointly measurable in the continuous
Brownian profile and spatial argument, by scalar difference quotients;
[BI-5.2]. -/
theorem mollifiedSlope_joint_measurable (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) :
    Measurable (fun q : C(ℝ, ℝ) × ℝ => mollifiedSlope φ ε q.1 q.2) := by
  have mh := mollifiedHeight_joint_measurable φ ε
  let t := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have ht : Filter.Tendsto t Filter.atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Filter.Eventually.of_forall fun n => by change 0 < 1 / ((n : ℝ) + 1); positivity⟩
  apply measurable_of_tendsto_metrizable (f := fun n q =>
    (t n)⁻¹ * (mollifiedHeight φ ε q.1 (q.2 + t n) - mollifiedHeight φ ε q.1 q.2))
  · intro n
    exact ((mh.comp (measurable_fst.prodMk (measurable_snd.add_const (t n)))).sub mh).const_mul _
  · apply tendsto_pi_nhds.mpr
    intro q
    exact ((mollifiedHeight_smooth_provider φ ε q.1).2.2.2 q.2).tendsto_slope_zero_right.comp ht

/-- Integrating a nonnegative insertion against a normalized density is
the unnormalized insertion integral divided by its mass; [BI-5.2]. -/
theorem lintegral_withDensity_normalized (A : Type*) [MeasurableSpace A]
    (ρ : Measure A) (L g : A → ℝ) (mL : Measurable L) (mg : Measurable g)
    (hL : ∀ a, 0 ≤ L a) (z : ℝ≥0∞) :
    (∫⁻ a, ENNReal.ofReal (g a) ∂ρ.withDensity (fun a => ENNReal.ofReal (L a) / z)) =
      (∫⁻ a, ENNReal.ofReal (L a * g a) ∂ρ) / z := by
  rw [lintegral_withDensity_eq_lintegral_mul ρ (mL.ennreal_ofReal.div_const z) mg.ennreal_ofReal]
  have heq (a : A) : (ENNReal.ofReal (L a) / z) * ENNReal.ofReal (g a) =
      ENNReal.ofReal (L a * g a) * z⁻¹ := by
    rw [ENNReal.ofReal_mul (hL a), div_eq_mul_inv, mul_right_comm]
  simp_rw [Pi.mul_apply, heq]
  exact lintegral_mul_const _ ((mL.mul mg).ennreal_ofReal)

/-- Finite-measure Jensen turns product moments into an Lᵖ bound for a
nonnegative spatial integral; the compact-support step of [BI-3.1a]. -/
theorem finite_path_average_memLp {A Ω : Type*} [MeasurableSpace A] [MeasurableSpace Ω]
    (ρ : Measure A) [IsFiniteMeasure ρ] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : A × Ω → ℝ) (hm : Measurable f) (hn : ∀ a ω, 0 ≤ f (a, ω))
    (hf : Integrable f (ρ.prod P)) (p : ℝ) (hp : 1 ≤ p)
    (hpow : Integrable (fun z => f z ^ p) (ρ.prod P)) :
    (∀ᵐ ω ∂P, Integrable (fun a => f (a, ω)) ρ) ∧
    MemLp (fun ω => ∫ a, f (a, ω) ∂ρ) (ENNReal.ofReal p) P := by
  refine ⟨hf.prod_left_ae, ?_⟩
  by_cases hzero : ρ = 0
  · subst ρ
    simpa only [integral_zero_measure] using (MemLp.zero' (μ := P) (p := ENNReal.ofReal p) (ε := ℝ))
  have : NeZero ρ := ⟨hzero⟩
  let c := ρ.real univ
  have hc : 0 < c := ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 hzero)
    (measure_ne_top ρ univ)
  have hN (ω : Ω) : 0 ≤ ∫ a, f (a, ω) ∂ρ := integral_nonneg (hn · ω)
  have hJ : ∀ᵐ ω ∂P, (∫ a, f (a, ω) ∂ρ) ^ p ≤
      (c ^ p * c⁻¹) * ∫ a, f (a, ω) ^ p ∂ρ := by
    filter_upwards [hf.prod_left_ae, hpow.prod_left_ae] with ω hω hpω
    have h := (convexOn_rpow hp).map_average_le
      (Real.continuous_rpow_const (zero_le_one.trans hp)).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall (hn · ω)) hω hpω
    simp only [average_eq, smul_eq_mul] at h
    have hh := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hc.le p)
    rw [Real.mul_rpow (inv_nonneg.mpr hc.le) (hN ω), ← mul_assoc,
      ← Real.mul_rpow hc.le (inv_nonneg.mpr hc.le), mul_inv_cancel₀ hc.ne', Real.one_rpow,
      one_mul] at hh
    simpa only [mul_assoc] using hh
  have mN : Measurable (fun ω => ∫ a, f (a, ω) ∂ρ) :=
    hm.stronglyMeasurable.integral_prod_left'.measurable
  have hi : Integrable (fun ω => (∫ a, f (a, ω) ∂ρ) ^ p) P := by
    apply (hpow.integral_prod_right.const_mul (c ^ p * c⁻¹)).mono' (mN.pow_const p).aestronglyMeasurable
    filter_upwards [hJ] with ω hω
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg (hN ω) p)]
  apply (integrable_norm_rpow_iff mN.aestronglyMeasurable
    (ne_of_gt (ENNReal.ofReal_pos.mpr (by linarith only [hp]))) ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal (zero_le_one.trans hp), Real.norm_of_nonneg (hN _)] using hi

/-- A path integral is jointly measurable in its starting point and
environment, using the common translated Wiener law; [BI-3.1a]. -/
theorem lintegral_referencePathLaw_measurable {Ω : Type*} [MeasurableSpace Ω]
    (T : ℝ≥0) (ν : StandardWienerLaw)
    (F : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω → ℝ≥0∞) (mF : Measurable F) :
    Measurable (fun q : ℝ × Ω => ∫⁻ X, F (X, q.2) ∂referencePathLaw ν T q.1) := by
  have ms : Measurable (fun q : ℝ × C(ℝ≥0, ℝ) => PathLaws.brownianSegment T q.1 q.2) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact measurable_fst.add ((ContinuousMap.measurable_eval _).comp measurable_snd)
  have mp : Measurable (fun q : (ℝ × Ω) × C(ℝ≥0, ℝ) =>
      (PathLaws.brownianSegment T q.1.1 q.2, q.1.2)) :=
    (ms.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd
  have h := (mF.comp (f := fun q : (ℝ × Ω) × C(ℝ≥0, ℝ) =>
    (PathLaws.brownianSegment T q.1.1 q.2, q.1.2)) mp).lintegral_prod_right' (ν := ν.1.toMeasure)
  have heq (q : ℝ × Ω) : (∫⁻ X, F (X, q.2) ∂referencePathLaw ν T q.1) =
      ∫⁻ w, F (PathLaws.brownianSegment T q.1 w, q.2) ∂ν.1.toMeasure :=
    lintegral_map (mF.comp (f := fun X => (X, q.2)) measurable_prodMk_right)
      (PathLaws.measurable_segment T q.1)
  simpa only [heq, Function.comp_apply] using h

/-- A locally uniform moment bound makes a compactly supported spatial
integral integrable and Lᵖ; the spatial Hölder argument of [BI-3.1a]. -/
theorem compact_spatial_integral_memLp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : ℝ × Ω → ℝ)
    (mA : Measurable A) (nA : ∀ x ω, 0 ≤ A (x, ω))
    (f : ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) (p : ℝ) (hp : 1 ≤ p)
    (hMom : ∀ q : ℝ, 1 ≤ q → ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ tsupport f,
      (∫⁻ ω, ENNReal.ofReal (A (x, ω)) ^ q ∂P) ≤ ENNReal.ofReal C) :
    (∀ᵐ ω ∂P, Integrable (fun x => |f x| * A (x, ω))) ∧
      MemLp (fun ω => ∫ x, |f x| * A (x, ω)) (ENNReal.ofReal p) P := by
  let F := fun z : ℝ × Ω => |f z.1| * A z
  have mF : Measurable F := (hf.measurable.comp measurable_fst).norm.mul mA
  have nF (x ω) : 0 ≤ F (x, ω) := mul_nonneg (abs_nonneg _) (nA x ω)
  have hi (q : ℝ) (hq : 1 ≤ q) : Integrable (fun z => F z ^ q) (volume.prod P) := by
    obtain ⟨C, hC, hCbound⟩ := hMom q hq
    have hq0 : 0 < q := zero_lt_one.trans_le hq
    have hsection (x : ℝ) : Integrable (fun ω => F (x, ω) ^ q) P ∧
        (∫ ω, F (x, ω) ^ q ∂P) ≤ |f x| ^ q * C := by
      by_cases hx : x ∈ tsupport f
      · have ma : Measurable (fun ω => A (x, ω) ^ q) :=
          (mA.comp (f := fun ω => (x, ω)) measurable_prodMk_left).pow_const q
        have hbound : (∫⁻ ω, ENNReal.ofReal (A (x, ω) ^ q) ∂P) ≤ ENNReal.ofReal C := by
          simpa only [ENNReal.ofReal_rpow_of_nonneg (nA x _) hq0.le] using hCbound x hx
        have ia := (lintegral_ofReal_ne_top_iff_integrable ma.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (nA x ω) q)).mp
            (lt_of_le_of_lt hbound ENNReal.ofReal_lt_top).ne
        have hmean : (∫ ω, A (x, ω) ^ q ∂P) ≤ C := by
          rw [← ofReal_integral_eq_lintegral_ofReal ia
            (Filter.Eventually.of_forall fun ω => Real.rpow_nonneg (nA x ω) q)] at hbound
          exact (ENNReal.ofReal_le_ofReal_iff hC).mp hbound
        have heq : (fun ω => F (x, ω) ^ q) =
            fun ω => |f x| ^ q * A (x, ω) ^ q := by
          funext ω
          exact Real.mul_rpow (abs_nonneg _) (nA x ω)
        rw [heq]
        exact ⟨ia.const_mul _, by rw [integral_const_mul]; exact
          mul_le_mul_of_nonneg_left hmean (Real.rpow_nonneg (abs_nonneg _) q)⟩
      · have hz : f x = 0 := image_eq_zero_of_notMem_tsupport hx
        simp only [F, hz, abs_zero, zero_mul, Real.zero_rpow hq0.ne', integral_zero,
          le_refl]
        exact ⟨integrable_zero Ω ℝ P, trivial⟩
    apply (integrable_prod_iff (mF.pow_const q).aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall fun x => (hsection x).1, ?_⟩
    have hmajor : Integrable (fun x => |f x| ^ q * C) :=
      ((hf.norm.rpow_const (fun _ => Or.inr hq0.le)).integrable_of_hasCompactSupport
        (hc.norm.rpow_const hq0.ne')).mul_const C
    apply hmajor.mono' (mF.pow_const q).aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards with x
    simp_rw [Real.norm_of_nonneg (Real.rpow_nonneg (nF x _) q)]
    rw [Real.norm_of_nonneg (integral_nonneg fun ω => Real.rpow_nonneg (nF x ω) q)]
    exact (hsection x).2
  have hF : Integrable F (volume.prod P) := by simpa only [Real.rpow_one] using hi 1 le_rfl
  refine ⟨hF.prod_left_ae, ?_⟩
  let ρ := volume.restrict (tsupport f)
  have : IsFiniteMeasure ρ := ⟨by simpa only [ρ, Measure.restrict_apply_univ] using hc.measure_lt_top⟩
  have hle : ρ.prod P ≤ volume.prod P := Measure.prod_mono Measure.restrict_le_self le_rfl
  have hLp := (finite_path_average_memLp ρ P F mF nF (hF.mono_measure hle) p hp ((hi p hp).mono_measure hle)).2
  have heq : (fun ω => ∫ x, F (x, ω) ∂ρ) =ᵐ[P] fun ω => ∫ x, |f x| * A (x, ω) := by
    filter_upwards with ω
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      change |f x| * A (x, ω) = 0
      rw [image_eq_zero_of_notMem_tsupport hx, abs_zero, zero_mul]
  exact (memLp_congr_ae heq).mp hLp

/-- Integrability under a nonnegative density divided by a positive finite
denominator gives an integrable weighted numerator and the corresponding
ordinary integral identity; [BI-5.2]. -/
theorem integral_withDensity_normalized {A : Type*} [MeasurableSpace A]
    (ρ : Measure A) (L g : A → ℝ) (mL : Measurable L) (hL : ∀ a, 0 ≤ L a)
    (z : ℝ≥0∞) (hz : 0 < z) (hz_top : z < ⊤)
    (hg : Integrable g (ρ.withDensity (fun a => ENNReal.ofReal (L a) / z))) :
    Integrable (fun a => L a * g a) ρ ∧
    (∫ a, g a ∂ρ.withDensity (fun a => ENNReal.ofReal (L a) / z)) =
      (∫ a, L a * g a ∂ρ) / z.toReal := by
  have hfinite : ∀ᵐ a ∂ρ, ENNReal.ofReal (L a) / z < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.div_lt_top ENNReal.ofReal_ne_top hz.ne'
  have hscaled := (integrable_withDensity_iff_integrable_smul'
    (mL.ennreal_ofReal.div_const z) hfinite).mp hg
  have hdiv : Integrable (fun a => (L a * g a) / z.toReal) ρ := by
    simpa only [ENNReal.toReal_div, ENNReal.toReal_ofReal (hL _), smul_eq_mul,
      div_mul_eq_mul_div] using hscaled
  have hz_real : z.toReal ≠ 0 := (ENNReal.toReal_pos hz.ne' hz_top.ne).ne'
  refine ⟨?_, ?_⟩
  · simpa only [div_mul_cancel₀ _ hz_real] using hdiv.mul_const z.toReal
  rw [integral_withDensity_eq_integral_toReal_smul (mL.ennreal_ofReal.div_const z)
    hfinite]
  simp_rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (hL _), smul_eq_mul]
  simp_rw [div_mul_eq_mul_div]
  exact integral_div _ _

end KPZInvariance
