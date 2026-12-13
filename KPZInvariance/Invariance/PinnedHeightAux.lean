module

public import KPZInvariance.Invariance.DriftBridge.PositiveVersion
public import KPZInvariance.StateSpace.Slice
public import GaussianAnalysis.Operators.SpatialConvolution
public import PathLaws.Brownian.TwoSided
public import PathLaws.Measure.FiniteEvaluationExt
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology Convolution

namespace KPZInvariance

/-- Scalar convolution of a mollifier with a continuous function is absolutely
integrable at each point; the deterministic step in [BI-7.1]. -/
theorem mollifier_continuous_integrable (φ : GaussianAnalysis.RealMollifier)
    (δ : {d : ℝ // 0 < d}) {H : ℝ → ℝ} (hH : Continuous H) (b : ℝ) :
    Integrable (fun v => φ.rescale δ v * H (b - v)) :=
  ((φ.rescale_continuous δ).mul (hH.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    (φ.rescale_compactSupport δ).mul_right

/-- Shrinking mollifiers recover a continuous function at each point;
the pathwise approximate identity in [BI-7.1]. -/
theorem mollifier_continuous_tendsto (φ : GaussianAnalysis.RealMollifier)
    {H : ℝ → ℝ} (hH : Continuous H) (b : ℝ) :
    (∀ δ : {d : ℝ // 0 < d}, Integrable (fun v => φ.rescale δ v * H (b - v))) ∧
    Tendsto (fun δ : {d : ℝ // 0 < d} => ∫ v, φ.rescale δ v * H (b - v))
      (comap Subtype.val (𝓝[>] (0 : ℝ))) (𝓝 (H b)) := by
  refine ⟨fun δ => mollifier_continuous_integrable φ δ hH b, ?_⟩
  let l := comap (Subtype.val : {d : ℝ // 0 < d} → ℝ) (𝓝[>] (0 : ℝ))
  have hδ : Tendsto (fun δ : {d : ℝ // 0 < d} => (δ : ℝ)) l (𝓝 0) :=
    tendsto_comap.mono_right nhdsWithin_le_nhds
  -- A fixed compact interval bounds the continuous function after rescaling.
  have hK : IsCompact (H '' Icc (b - φ.radius) (b + φ.radius)) := isCompact_Icc.image hH
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  have hsmall : ∀ᶠ δ : {d : ℝ // 0 < d} in l, (δ : ℝ) ≤ 1 :=
    hδ.eventually (eventually_le_nhds zero_lt_one)
  have hlim : Tendsto (fun δ : {d : ℝ // 0 < d} =>
      ∫ w, φ.toFun w * H (b - (δ : ℝ) * w)) l (𝓝 (∫ w, φ.toFun w * H b)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun w => ‖φ.toFun w‖ * C)
    · exact Eventually.of_forall fun δ =>
        (φ.smooth.continuous.mul (hH.comp
          (continuous_const.sub (continuous_const.mul continuous_id)))).aestronglyMeasurable
    · filter_upwards [hsmall] with δ hδ1
      exact Eventually.of_forall fun w => by
        by_cases hw : φ.toFun w = 0
        · simp only [hw, zero_mul, norm_zero, le_refl]
        · have hwR := φ.support_subset (subset_closure hw)
          have hwabs : |(δ : ℝ) * w| ≤ φ.radius := by
            rw [abs_mul, abs_of_pos δ.property]
            exact (mul_le_mul_of_nonneg_right hδ1 (abs_nonneg w)).trans
              (by simpa only [one_mul] using abs_le.mpr hwR)
          have hm : b - (δ : ℝ) * w ∈ Icc (b - φ.radius) (b + φ.radius) := by
            rcases abs_le.mp hwabs with ⟨hl, hr⟩
            constructor <;> linarith only [hl, hr]
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hC _ (mem_image_of_mem H hm)) (norm_nonneg _)
    · exact φ.integrable.norm.mul_const C
    · exact Eventually.of_forall fun w => tendsto_const_nhds.mul
        (hH.continuousAt.tendsto.comp (by
          simpa only [zero_mul, sub_zero] using tendsto_const_nhds.sub (hδ.mul_const w)))
  -- The change of variable v = δw leaves a fixed integrable density.
  have hchange (δ : {d : ℝ // 0 < d}) :
      (∫ v, φ.rescale δ v * H (b - v)) =
        ∫ w, φ.toFun w * H (b - (δ : ℝ) * w) := by
    have he : (fun v => φ.rescale δ v * H (b - v)) =
        fun v => (δ : ℝ)⁻¹ * (φ.toFun (v / (δ : ℝ)) *
          H (b - (δ : ℝ) * (v / (δ : ℝ)))) := by
      funext v
      rw [mul_div_cancel₀ _ δ.property.ne']
      exact mul_assoc _ _ _
    rw [he, integral_const_mul]
    change (δ : ℝ)⁻¹ * (∫ v, (fun w => φ.toFun w * H (b - (δ : ℝ) * w))
      (v / (δ : ℝ))) = _
    rw [Measure.integral_comp_div (fun w => φ.toFun w * H (b - (δ : ℝ) * w)) (δ : ℝ),
      abs_of_pos δ.property,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ δ.property.ne', one_mul]
  simpa only [← hchange, integral_mul_const, φ.integral_eq_one, one_mul] using hlim

/-- The characteristic function of a centered finite Gaussian family is
determined by its second moments; the finite-family calculation in [BI-7.1]. -/
theorem centered_fin_gaussian_charFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Ω → Fin n → ℝ}
    (hX : HasGaussianLaw X P)
    (hzero : ∀ i, Integrable (fun ω => X ω i) P ∧ (∫ ω, X ω i ∂P) = 0)
    (L : StrongDual ℝ (Fin n → ℝ)) :
    (∀ i j, Integrable (fun ω => X ω i * X ω j) P) ∧
    charFunDual (P.map X) L = Complex.exp (-(
      (∑ i, ∑ j, L (Pi.single i 1) * L (Pi.single j 1) *
        (∫ ω, X ω i * X ω j ∂P)) : ℝ) / 2) := by
  classical
  refine ⟨fun i j => (hX.eval i).memLp_two.integrable_mul (hX.eval j).memLp_two, ?_⟩
  let c := fun i => L (Pi.single i 1)
  have hL (v : Fin n → ℝ) : L v = ∑ i, c i * v i := by
    calc
      L v = L (∑ i, v i • Pi.single i 1) := by
        congr 1
        ext j
        simp [Pi.single_apply]
      _ = ∑ i, c i * v i := by
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [map_smul, smul_eq_mul, mul_comm]
  have hi (i : Fin n) : MemLp (fun ω => X ω i) 2 P := (hX.eval i).memLp_two
  have hm : (∫ ω, L (X ω) ∂P) = 0 := by
    simp_rw [hL]
    rw [integral_finsetSum _ (fun i _ => ((hi i).integrable (by norm_num)).const_mul (c i))]
    simp only [integral_const_mul, fun i => (hzero i).2, mul_zero, Finset.sum_const_zero]
  have hv : Var[fun ω => L (X ω); P] =
      ∑ i, ∑ j, c i * c j * (∫ ω, X ω i * X ω j ∂P) := by
    simp_rw [hL]
    rw [variance_fun_sum (fun i => (hi i).const_mul (c i))]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [covariance_const_mul_left, covariance_const_mul_right,
      covariance_eq_sub (hi i) (hi j)]
    simp only [fun i => (hzero i).2, mul_zero, sub_zero, mul_assoc, Pi.mul_apply]
  rw [hX.charFunDual_map_eq_fun, hm, hv]
  simp only [Complex.ofReal_zero, zero_mul, zero_sub, Complex.ofReal_sum,
    Complex.ofReal_mul, neg_div, c]

/-- Almost sure limits of centered finite Gaussian families have the Gaussian
law specified by the limiting covariance. Bounded characteristic functions
justify the limit passage in [BI-7.1], including singular covariance matrices. -/
theorem identDistrib_of_centered_gaussian_limit {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {X : ℕ → Ω → Fin n → ℝ} {Y B : Ω → Fin n → ℝ}
    (hX : ∀ k, HasGaussianLaw (X k) P)
    (hzero : ∀ k i, Integrable (fun ω => X k ω i) P ∧ (∫ ω, X k ω i ∂P) = 0)
    (hY : AEMeasurable Y P) (hB : HasGaussianLaw B P)
    (hBzero : ∀ i, Integrable (fun ω => B ω i) P ∧ (∫ ω, B ω i ∂P) = 0)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k => X k ω) atTop (𝓝 (Y ω)))
    (hcov : ∀ i j, (∀ k, Integrable (fun ω => X k ω i * X k ω j) P) ∧
      Integrable (fun ω => B ω i * B ω j) P ∧
      Tendsto (fun k => ∫ ω, X k ω i * X k ω j ∂P)
      atTop (𝓝 (∫ ω, B ω i * B ω j ∂P))) : IdentDistrib Y B P P := by
  refine ⟨hY, hB.aemeasurable, Measure.ext_of_charFunDual (funext fun L => ?_)⟩
  -- Dominated convergence uses the unit bound on characteristic functions.
  have hcf : Tendsto (fun k => charFunDual (P.map (X k)) L) atTop
      (𝓝 (charFunDual (P.map Y) L)) := by
    have hm (A : Ω → Fin n → ℝ) (hA : AEMeasurable A P) :
        charFunDual (P.map A) L = ∫ ω, Complex.exp ((L (A ω) : ℂ) * Complex.I) ∂P := by
      rw [charFunDual_apply, integral_map hA]
      exact ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const).cexp.aestronglyMeasurable
    simp_rw [hm _ (hX _).aemeasurable, hm _ hY]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    · exact Eventually.of_forall fun k =>
        ((L.measurable.comp_aemeasurable (hX k).aemeasurable).complex_ofReal.mul_const
          Complex.I).cexp.aestronglyMeasurable
    · exact Eventually.of_forall fun k => Eventually.of_forall fun ω => by
        rw [Complex.norm_exp_ofReal_mul_I]
    · exact integrable_const 1
    · filter_upwards [hlim] with ω hω
      exact (Complex.continuous_exp.tendsto _).comp
        (((Complex.continuous_ofReal.tendsto _).comp
          (L.continuous.continuousAt.tendsto.comp hω)).mul_const Complex.I)
  -- The explicit finite covariance sums converge term by term.
  have hformula := (centered_fin_gaussian_charFun hB hBzero L).2
  have hexp : Tendsto (fun k => charFunDual (P.map (X k)) L) atTop
      (𝓝 (charFunDual (P.map B) L)) := by
    simp_rw [(centered_fin_gaussian_charFun (hX _) (hzero _) L).2, hformula]
    apply (Complex.continuous_exp.tendsto _).comp
    apply Tendsto.div_const
    apply Tendsto.neg
    apply Complex.continuous_ofReal.continuousAt.tendsto.comp
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (hcov i j).2.2.const_mul (L (Pi.single i 1) * L (Pi.single j 1))
  exact tendsto_nhds_unique hcf hexp

/-- Finite evaluation laws determine the compact-open continuous-path law,
using rational evaluations as in [BI-7.1]. -/
theorem identDistrib_continuous_of_fin_eval {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {U B : Ω → C(ℝ, ℝ)}
    (hU : Measurable U) (hB : Measurable B)
    (hfin : ∀ (n : ℕ) (a : Fin n → ℝ),
      IdentDistrib (fun ω i => U ω (a i)) (fun ω i => B ω (a i)) P P) :
    IdentDistrib U B P P := by
  exact PathLaws.identDistrib_continuous_of_fin_eval hU.aemeasurable hB.aemeasurable hfin

/-- The positive Brownian superposition has a measurable positive-profile
version on one common event for every spatial point; [BI-2.2], [BI-7.1]. -/
theorem exists_positive_brownian_superposition {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z) (s t : ℝ) (hst : s < t) :
    ∃ U : Ω → PositiveProfile, Measurable U ∧ ∀ᵐ ω ∂P,
      IsBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s t hst (U ω).1 := by
  exact exists_positive_brownian_superposition_version P S Z hZ 0 s t hst

end KPZInvariance
