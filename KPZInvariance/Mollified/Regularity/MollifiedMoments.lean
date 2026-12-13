module

public import KPZInvariance.Mollified.Regularity.IntegralMoments
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.Probability.Independence.Integration

/-! Mollified partition-domain and annealed moment estimates for [BI-3.1a]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance

/-- The frozen-path moment estimate in the spatial proof of [BI-5.2],
including negative real powers and the Wick subtraction per path. -/
theorem pathWeight_moment_provider {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (p : ℝ)
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    Integrable (fun ω => pathWeight S b φ ε s T X ω ^ p) P ∧
    (∫ ω, pathWeight S b φ ε s T X ω ^ p ∂P) ≤
      Real.exp ((p ^ 2 - p) * (T : ℝ) * φ.covariance ε 0 / 2 +
        p ^ 2 * |X ⟨T, T.2, le_rfl⟩| / 2) := by
  have _hε := hε
  have _hT := hT
  clear hε hT
  -- Realize the initial height and the forcing as independent Gaussian coordinates.
  obtain ⟨ζ, hζ, _⟩ := exists_brownian_interval_realization_provider P S
  let k := pathKernel φ ε s T X
  let y := X ⟨T, T.2, le_rfl⟩
  let j := φ.intervalTest ε y
  have hheight := (mollified_initial_realization_provider P S ζ hζ.2.1 φ ε y).1
  have hpair := (path_pairing_eq_ae_provider P S b φ ε s T X).2.2
  have hnoise := GaussianAnalysis.integral_wickExp_rpow_provider P S.W S.white_noise k p
  have hinit := GaussianAnalysis.integral_exp_sum_isonormal_provider P
    (fun h => (ζ h : Ω → ℝ)) hζ.2.2.1 1 (fun _ => p) (fun _ => j)
  simp only [Fin.sum_univ_one, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hinit
  have hindep : IndepFun (fun ω => GaussianAnalysis.wickExp S.W k ω ^ p)
      (fun ω => Real.exp (p * (ζ j : Ω → ℝ) ω)) P := by
    exact hζ.2.2.2.2.symm.comp
      (((measurable_pi_apply k).sub_const (‖k‖ ^ 2 / 2)).exp.pow_const p)
      (((measurable_pi_apply j).const_mul p).exp)
  -- Gaussian factorization gives the exact Wick-corrected frozen-path moment.
  have heq : (fun ω => pathWeight S b φ ε s T X ω ^ p) =ᵐ[P]
      fun ω => GaussianAnalysis.wickExp S.W k ω ^ p *
        Real.exp (p * (ζ j : Ω → ℝ) ω) := by
    filter_upwards [hheight, hpair] with ω hh hw
    rw [pathWeight, hw, hh,
      Real.mul_rpow (show 0 ≤ GaussianAnalysis.wickExp S.W k ω from (Real.exp_pos _).le)
        (Real.exp_pos _).le,
      ← Real.exp_mul, mul_comm ((ζ j : Ω → ℝ) ω) p]
  have hi := hindep.integrable_mul hnoise.1 hinit.1
  refine ⟨hi.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq,
    hindep.integral_fun_mul_eq_mul_integral hnoise.1.aestronglyMeasurable
      hinit.1.aestronglyMeasurable, hnoise.2, hinit.2, ← Real.exp_add]
  -- Contraction of the mollified interval test bounds its variance by |X_T|.
  have hk := (pathKernel_contractions_provider φ ε s T X X).2.2.2.2.1
  have hj := (φ.intervalTest_properties_provider ε).2.2.1 y
  dsimp only [k] at *
  rw [hk]
  apply Real.exp_le_exp.mpr
  dsimp only [j, y] at hj ⊢
  nlinarith only [hj, sq_nonneg p]

/-- Integrating the frozen-path estimate over the reference Brownian path
gives every real annealed weight moment, with an explicit bound depending
only on the fixed scale, time, exponent and start; [BI-5.2]. -/
theorem pathWeight_annealed_moment {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) (x p : ℝ) :
    Integrable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      pathWeight S b φ ε s T q.1 q.2 ^ p) ((referencePathLaw ν T x).prod P) ∧
    (∫ q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω,
      pathWeight S b φ ε s T q.1 q.2 ^ p ∂(referencePathLaw ν T x).prod P) ≤
      Real.exp ((p ^ 2 - p) * (T : ℝ) * φ.covariance ε 0 / 2) *
        (4 * Real.exp ((p ^ 2 / 2) * |x| + (p ^ 2 / 2) ^ 2 * (T : ℝ) / 2)) := by
  have mw := ((pathWeight_joint_provider P S b φ ε s T).2.2.2.1).pow_const p
  have hn (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (ω : Ω) :
      0 ≤ pathWeight S b φ ε s T X ω ^ p := Real.rpow_nonneg
    ((pathWeight_joint_provider P S b φ ε s T).2.2.2.2 X ω).2.1.le p
  have hm (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :=
    pathWeight_moment_provider P S b φ ε hε s T hT p X
  apply path_function_integral_bound P ν T x _ mw hn (fun X => (hm X).1)
    (Real.exp ((p ^ 2 - p) * (T : ℝ) * φ.covariance ε 0 / 2))
    (p ^ 2 / 2) (div_nonneg (sq_nonneg p) (by norm_num))
  intro X
  rw [← Real.exp_add]
  convert (hm X).2 using 1
  congr 1
  ring

/-- The extended partition is jointly measurable under the common translated
Wiener parameterization; [BI-3.1a]. -/
theorem mollifiedPartition_measurable {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (ν : StandardWienerLaw) :
    Measurable (fun q : ℝ × Ω => mollifiedPartition S b φ ε s T ν q.1 q.2) := by
  exact lintegral_referencePathLaw_measurable T ν _
    (pathWeight_joint_provider P S b φ ε s T).2.2.2.1.ennreal_ofReal

/-- At each fixed start the partition is positive and finite almost surely;
[BI-3.1a]. The pullback of `P` to that measurable full-measure domain is
a probability measure, so moments below never use invalid real values. -/
theorem mollifiedPartition_domain_ae_provider {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) :
    Measurable (fun q : ℝ × Ω => mollifiedPartition S b φ ε s T ν q.1 q.2) ∧
    ∀ x : ℝ, MeasurableSet (polymerDomain S b φ ε s T ν x) ∧
      (∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x) ∧
      IsProbabilityMeasure
        (P.comap (Subtype.val : polymerDomain S b φ ε s T ν x → Ω)) := by
  have mz := mollifiedPartition_measurable P S b φ ε s T ν
  have mw := (pathWeight_joint_provider P S b φ ε s T).2.2.2.1
  have hpos := (pathWeight_joint_provider P S b φ ε s T).2.2.2.2
  refine ⟨mz, fun x => ?_⟩
  let μ := referencePathLaw ν T x
  have : IsProbabilityMeasure μ := by dsimp only [μ, referencePathLaw]; infer_instance
  have mzx : Measurable (mollifiedPartition S b φ ε s T ν x) :=
    mz.comp (measurable_const.prodMk measurable_id)
  have ms : MeasurableSet (polymerDomain S b φ ε s T ν x) :=
    (measurableSet_lt measurable_const mzx).inter (measurableSet_lt mzx measurable_const)
  -- The first annealed moment is finite by the Brownian endpoint bound.
  have hi : Integrable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      pathWeight S b φ ε s T q.1 q.2) (μ.prod P) := by
    simpa only [Real.rpow_one] using
      (pathWeight_annealed_moment P S b φ ε hε s T hT ν x 1).1
  -- Tonelli gives finiteness almost surely, while every path weight is strictly positive.
  have hfull : ∀ᵐ ω ∂P, ω ∈ polymerDomain S b φ ε s T ν x := by
    filter_upwards [hi.prod_left_ae] with ω hω
    have mf := mw.comp (measurable_id.prodMk (measurable_const (a := ω)))
    constructor
    · apply pos_iff_ne_zero.mpr
      intro hz
      have hzero := (lintegral_eq_zero_iff mf.ennreal_ofReal).mp hz
      have : ∀ᵐ X ∂μ, False := hzero.mono fun X hX =>
        (ENNReal.ofReal_pos.mpr (hpos X ω).2.1).ne' hX
      simpa using ae_iff.mp this
    · exact (lintegral_ofReal_ne_top_iff_integrable mf.aestronglyMeasurable
        (Filter.Eventually.of_forall fun X => (hpos X ω).2.1.le)).mpr hω |>.lt_top
  refine ⟨ms, hfull, (MeasurableEmbedding.subtype_coe ms).isProbabilityMeasure_comap ?_⟩
  simpa only [Subtype.range_coe] using hfull

/-- Positive and negative real partition moments follow from probability
Jensen and the annealed path moment estimate, on the exact normalization
domain; [BI-5.2]. The bound is independent of the realization and basis. -/
theorem mollifiedPartition_real_moment {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) (x p : ℝ)
    (hp : 1 ≤ p ∨ p ≤ 0) :
    let μ := P.comap (Subtype.val : polymerDomain S b φ ε s T ν x → Ω)
    Integrable (fun ω => (mollifiedPartition S b φ ε s T ν x ω.1).toReal ^ p) μ ∧
    (∫ ω, (mollifiedPartition S b φ ε s T ν x ω.1).toReal ^ p ∂μ) ≤
      Real.exp ((p ^ 2 - p) * (T : ℝ) * φ.covariance ε 0 / 2) *
        (4 * Real.exp ((p ^ 2 / 2) * |x| + (p ^ 2 / 2) ^ 2 * (T : ℝ) / 2)) := by
  let μ := P.comap (Subtype.val : polymerDomain S b φ ε s T ν x → Ω)
  let ρ := referencePathLaw ν T x
  have : IsProbabilityMeasure ρ := by dsimp only [ρ, referencePathLaw]; infer_instance
  have hdom := (mollifiedPartition_domain_ae_provider P S b φ ε hε s T hT ν).2 x
  have hmp : MeasurePreserving
      (Subtype.val : polymerDomain S b φ ε s T ν x → Ω) μ P := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [map_comap_subtype_coe hdom.1, Measure.restrict_eq_self_of_ae_mem hdom.2.1]
  have hmoment := pathWeight_annealed_moment P S b φ ε hε s T hT ν x p
  have hinv := pathWeight_annealed_moment P S b φ ε hε s T hT ν x (-1)
  have hpos (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (ω : Ω) :
      0 < pathWeight S b φ ε s T X ω :=
    ((pathWeight_joint_provider P S b φ ε s T).2.2.2.2 X ω).2.1
  let F := fun ω => ∫ X, pathWeight S b φ ε s T X ω ^ p ∂ρ
  have hFi : Integrable F P := hmoment.1.integral_prod_right
  have hFμ : Integrable (fun ω : polymerDomain S b φ ε s T ν x => F ω.1) μ :=
    (integrableOn_iff_comap_subtypeVal hdom.1).mp hFi.integrableOn
  -- Apply Jensen in each environment where the needed path sections are integrable.
  have hJ : ∀ᵐ ω ∂μ, (mollifiedPartition S b φ ε s T ν x ω.1).toReal ^ p ≤ F ω.1 := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hmoment.1.prod_left_ae,
      hmp.quasiMeasurePreserving.ae hinv.1.prod_left_ae] with ω hpω hiω
    have hlaw := polymerLaw_probability_provider P S b φ ε s T ν x ω
    rw [← hlaw.2.1]
    rcases hp with hp | hp
    · exact (convexOn_rpow hp).map_integral_le
        (Real.continuous_rpow_const (zero_le_one.trans hp)).continuousOn isClosed_Ici
        (Filter.Eventually.of_forall fun X => (hpos X ω.1).le) hlaw.1 hpω
    · have hlog := integrable_log_of_integrable_inv hlaw.1
        (by simpa only [Real.rpow_neg_one] using hiω)
        (Filter.Eventually.of_forall fun X => hpos X ω.1)
      exact integral_rpow_nonpos_le hlaw.1 hlog
        (Filter.Eventually.of_forall fun X => hpos X ω.1) hp hpω
  -- Transfer the domination to the full-measure normalization subtype.
  have mz : Measurable (fun ω : polymerDomain S b φ ε s T ν x =>
      (mollifiedPartition S b φ ε s T ν x ω.1).toReal ^ p) :=
    ((((mollifiedPartition_measurable P S b φ ε s T ν).comp
      (measurable_const.prodMk measurable_subtype_coe)).ennreal_toReal).pow_const p)
  have hi : Integrable (fun ω : polymerDomain S b φ ε s T ν x =>
      (mollifiedPartition S b φ ε s T ν x ω.1).toReal ^ p) μ := by
    apply hFμ.mono' mz.aestronglyMeasurable
    filter_upwards [hJ] with ω hω
    rwa [Real.norm_of_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg p)]
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ ω : polymerDomain S b φ ε s T ν x, F ω.1 ∂μ :=
      integral_mono_ae hi hFμ hJ
    _ = ∫ ω, F ω ∂P := hmp.integral_comp (MeasurableEmbedding.subtype_coe hdom.1) F
    _ = ∫ q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω,
        pathWeight S b φ ε s T q.1 q.2 ^ p ∂ρ.prod P :=
      (integral_prod_symm _ hmoment.1).symm
    _ ≤ _ := hmoment.2

/-- Logarithmic partition moments are dominated by positive and inverse
partition moments on the normalization domain; [BI-5.2]. -/
theorem mollifiedPartition_log_moment {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) (x p : ℝ) (hp : 1 ≤ p) :
    let μ := P.comap (Subtype.val : polymerDomain S b φ ε s T ν x → Ω)
    Integrable (fun ω => (mollifiedPartition S b φ ε s T ν x ω.1).toReal ^ p) μ ∧
    Integrable (fun ω => (mollifiedPartition S b φ ε s T ν x ω.1).toReal ^ (-p)) μ ∧
    Integrable (fun ω => |Real.log
      (mollifiedPartition S b φ ε s T ν x ω.1).toReal| ^ p) μ ∧
    (∫ ω, |Real.log (mollifiedPartition S b φ ε s T ν x ω.1).toReal| ^ p ∂μ) ≤
      (∫ ω, (mollifiedPartition S b φ ε s T ν x ω.1).toReal ^ p ∂μ) +
      (∫ ω, (mollifiedPartition S b φ ε s T ν x ω.1).toReal ^ (-p) ∂μ) := by
  let μ := P.comap (Subtype.val : polymerDomain S b φ ε s T ν x → Ω)
  have hpositive := mollifiedPartition_real_moment P S b φ ε hε s T hT ν x p (Or.inl hp)
  have hnegative := mollifiedPartition_real_moment P S b φ ε hε s T hT ν x (-p)
    (Or.inr (neg_nonpos.mpr (zero_le_one.trans hp)))
  refine ⟨hpositive.1, hnegative.1, ?_⟩
  have hsum := hpositive.1.add hnegative.1
  have hm : Measurable (fun ω : polymerDomain S b φ ε s T ν x =>
      |Real.log (mollifiedPartition S b φ ε s T ν x ω.1).toReal| ^ p) :=
    (((mollifiedPartition_measurable P S b φ ε s T ν).comp
      (measurable_const.prodMk measurable_subtype_coe)).ennreal_toReal.log.norm.pow_const p)
  have hbound (ω : polymerDomain S b φ ε s T ν x) :=
    abs_log_rpow_le_rpow_add_rpow_neg
      (ENNReal.toReal_pos ω.2.1.ne' ω.2.2.ne) (zero_le_one.trans hp)
  have hi : Integrable (fun ω : polymerDomain S b φ ε s T ν x =>
      |Real.log (mollifiedPartition S b φ ε s T ν x ω.1).toReal| ^ p) μ := by
    apply hsum.mono' hm.aestronglyMeasurable
    filter_upwards with ω
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hbound ω
  refine ⟨hi, ?_⟩
  rw [← integral_add hpositive.1 hnegative.1]
  exact integral_mono_ae hi hsum (Filter.Eventually.of_forall hbound)

/-- The unnormalized forcing numerator has all nonnegative annealed moments,
with an explicit endpoint bound; [BI-5.2]. -/
theorem pathWeight_forcing_annealed_moment {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (ν : StandardWienerLaw) (x q : ℝ) (hq : 0 ≤ q) :
    Integrable (fun z => deriv (φ.rescale ε) z ^ 2) ∧
    Integrable (fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      (pathWeight S b φ ε s T z.1 z.2 * |GaussianAnalysis.basisSeriesRepresentative b S.W
        (pathKernelDerivative φ ε s T z.1) z.2|) ^ q) ((referencePathLaw ν T x).prod P) ∧
    (∫ z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω,
      (pathWeight S b φ ε s T z.1 z.2 * |GaussianAnalysis.basisSeriesRepresentative b S.W
        (pathKernelDerivative φ ε s T z.1) z.2|) ^ q ∂(referencePathLaw ν T x).prod P) ≤
      (2 * Real.exp (q ^ 2 * (T : ℝ) * (∫ z, deriv (φ.rescale ε) z ^ 2) +
        q ^ 2 * (T : ℝ) * φ.covariance ε 0)) *
        (4 * Real.exp ((q ^ 2 / 2) * |x| + (q ^ 2 / 2) ^ 2 * (T : ℝ) / 2))  := by
  refine ⟨(norm_sq_reflectedTranslate _
    ((φ.rescale_properties_provider ε).1.continuous_deriv (by simp))
    (rescale_hasCompactSupport_provider φ ε).deriv 0).1, ?_⟩
  have hweight := pathWeight_joint_provider P S b φ ε s T
  have hm := (hweight.2.2.2.1.mul hweight.2.1.norm).pow_const q
  have hn (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (ω : Ω) :
      0 ≤ (pathWeight S b φ ε s T X ω * |GaussianAnalysis.basisSeriesRepresentative b S.W
        (pathKernelDerivative φ ε s T X) ω|) ^ q :=
    Real.rpow_nonneg (mul_nonneg (hweight.2.2.2.2 X ω).2.1.le (abs_nonneg _)) q
  have hf (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) := (pathWeight_forcing_moment P S b φ ε s T X q hq).2
  apply path_function_integral_bound P ν T x _ hm hn (fun X => (hf X).1)
    (2 * Real.exp (q ^ 2 * (T : ℝ) * (∫ z, deriv (φ.rescale ε) z ^ 2) +
      q ^ 2 * (T : ℝ) * φ.covariance ε 0)) (q ^ 2 / 2) (by positivity)
  intro X
  convert (hf X).2 using 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The unnormalized initial-slope numerator has all nonnegative annealed
moments, with an explicit endpoint bound; [BI-5.2]. -/
theorem pathWeight_slope_annealed_moment {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (ν : StandardWienerLaw) (x q : ℝ) (hq : 0 ≤ q) :
    Integrable (fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      (pathWeight S b φ ε s T z.1 z.2 *
        |mollifiedSlope φ ε (S.B z.2) (z.1 ⟨T, T.2, le_rfl⟩)|) ^ q)
      ((referencePathLaw ν T x).prod P) ∧
    (∫ z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω,
      (pathWeight S b φ ε s T z.1 z.2 *
        |mollifiedSlope φ ε (S.B z.2) (z.1 ⟨T, T.2, le_rfl⟩)|) ^ q
        ∂(referencePathLaw ν T x).prod P) ≤
      (2 * Real.exp (q ^ 2 * φ.covariance ε 0 + q ^ 2 * (T : ℝ) * φ.covariance ε 0 / 2)) *
        (4 * Real.exp ((q ^ 2) * |x| + (q ^ 2) ^ 2 * (T : ℝ) / 2)) := by
  have hweight := pathWeight_joint_provider P S b φ ε s T
  have mB : Measurable S.B := aemeasurable_iff_measurable.mp S.brownian.aemeasurable_and_zero_provider.1
  have mg : Measurable (fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      mollifiedSlope φ ε (S.B z.2) (z.1 ⟨T, T.2, le_rfl⟩)) :=
    (mollifiedSlope_joint_measurable φ ε).comp ((mB.comp measurable_snd).prodMk
      ((ContinuousMap.measurable_eval _).comp measurable_fst))
  have hm := (hweight.2.2.2.1.mul mg.norm).pow_const q
  have hn (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) (ω : Ω) :
      0 ≤ (pathWeight S b φ ε s T X ω * |mollifiedSlope φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩)|) ^ q :=
    Real.rpow_nonneg (mul_nonneg (hweight.2.2.2.2 X ω).2.1.le (abs_nonneg _)) q
  have hf (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) := pathWeight_slope_moment P S b φ ε s T X q hq
  apply path_function_integral_bound P ν T x _ hm hn (fun X => (hf X).1)
    (2 * Real.exp (q ^ 2 * φ.covariance ε 0 + q ^ 2 * (T : ℝ) * φ.covariance ε 0 / 2))
    (q ^ 2) (sq_nonneg q)
  intro X
  convert (hf X).2 using 1
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- The Hölder normalization estimate for any nonnegative polymer insertion;
the numerator hypotheses are the annealed moments proved in [BI-5.2]. -/
theorem polymer_insertion_moment {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) (x p : ℝ) (hp : 1 ≤ p)
    (G : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω → ℝ) (mG : Measurable G)
    (hG : ∀ X ω, 0 ≤ G (X, ω))
    (hF : Integrable (fun z => pathWeight S b φ ε s T z.1 z.2 * G z)
      ((referencePathLaw ν T x).prod P))
    (hFq : Integrable (fun z => (pathWeight S b φ ε s T z.1 z.2 * G z) ^ (2 * p))
      ((referencePathLaw ν T x).prod P)) :
    let μ := P.comap (Subtype.val : polymerDomain S b φ ε s T ν x → Ω)
    (∫⁻ ω, (∫⁻ X, ENNReal.ofReal (G (X, ω.1)) ∂polymerLaw S b φ ε s T ν x ω) ^ p ∂μ) ≤
      ENNReal.ofReal ((∫ z, (pathWeight S b φ ε s T z.1 z.2 * G z) ^ (2 * p)
        ∂(referencePathLaw ν T x).prod P) +
        Real.exp (((-2 * p) ^ 2 - (-2 * p)) * (T : ℝ) * φ.covariance ε 0 / 2) *
          (4 * Real.exp (((-2 * p) ^ 2 / 2) * |x| +
            ((-2 * p) ^ 2 / 2) ^ 2 * (T : ℝ) / 2))) := by
  let D := polymerDomain S b φ ε s T ν x
  let μ := P.comap (Subtype.val : D → Ω)
  let ρ := referencePathLaw ν T x
  have : IsProbabilityMeasure ρ := by dsimp only [ρ, referencePathLaw]; infer_instance
  have hd := (mollifiedPartition_domain_ae_provider P S b φ ε hε s T hT ν).2 x
  have : IsProbabilityMeasure μ := hd.2.2
  have hmp : MeasurePreserving (Subtype.val : D → Ω) μ P := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [map_comap_subtype_coe hd.1, Measure.restrict_eq_self_of_ae_mem hd.2.1]
  have hprod := (MeasurePreserving.id ρ).prod hmp
  have mw := (pathWeight_joint_provider P S b φ ε s T).2.2.2.1
  let F := fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × D =>
    pathWeight S b φ ε s T z.1 z.2.1 * G (z.1, z.2.1)
  let Z := fun ω : D => (mollifiedPartition S b φ ε s T ν x ω.1).toReal
  have mpair : Measurable (Prod.map (id : C(Icc (0 : ℝ) (T : ℝ), ℝ) → _) (Subtype.val : D → Ω)) :=
    measurable_id.prodMap measurable_subtype_coe
  have mF : Measurable F := (mw.mul mG).comp
    (f := Prod.map (id : C(Icc (0 : ℝ) (T : ℝ), ℝ) → _) (Subtype.val : D → Ω)) mpair
  have nF (X) (ω : D) : 0 ≤ F (X, ω) := mul_nonneg
    ((pathWeight_joint_provider P S b φ ε s T).2.2.2.2 X ω.1).2.1.le (hG X ω.1)
  have mZ : Measurable Z := ((mollifiedPartition_measurable P S b φ ε s T ν).comp
    (measurable_const.prodMk measurable_subtype_coe)).ennreal_toReal
  have nZ (ω : D) : 0 < Z ω := ENNReal.toReal_pos ω.2.1.ne' ω.2.2.ne
  have hinv := mollifiedPartition_real_moment P S b φ ε hε s T hT ν x (-2 * p)
    (Or.inr (by linarith only [hp]))
  have hFμ : Integrable F (ρ.prod μ) := hprod.integrable_comp_of_integrable
    (g := fun z => pathWeight S b φ ε s T z.1 z.2 * G z) hF
  have hFqμ : Integrable (fun z => F z ^ (2 * p)) (ρ.prod μ) :=
    hprod.integrable_comp_of_integrable
      (g := fun z => (pathWeight S b φ ε s T z.1 z.2 * G z) ^ (2 * p)) hFq
  have hnorm := normalized_path_average_rpow_bound ρ μ F mF nF hFμ p hp hFqμ Z mZ nZ hinv.1
  have heq (ω : D) : (∫⁻ X, ENNReal.ofReal (G (X, ω.1))
      ∂polymerLaw S b φ ε s T ν x ω) =
      (∫⁻ X, ENNReal.ofReal (F (X, ω)) ∂ρ) / ENNReal.ofReal (Z ω) := by
    have ml : Measurable (fun X => pathWeight S b φ ε s T X ω.1) := mw.of_uncurry_right
    have mg : Measurable (fun X => G (X, ω.1)) :=
      mG.comp (f := fun X => (X, ω.1)) measurable_prodMk_right
    rw [polymerLaw, lintegral_withDensity_normalized _ ρ
      (fun X => pathWeight S b φ ε s T X ω.1) (fun X => G (X, ω.1)) ml mg
      (fun X => ((pathWeight_joint_provider P S b φ ε s T).2.2.2.2 X ω.1).2.1.le)]
    rw [ENNReal.ofReal_toReal ω.2.2.ne]
  simp_rw [heq]
  apply hnorm.trans
  apply ENNReal.ofReal_le_ofReal
  apply add_le_add _ hinv.2
  have hmapped : AEStronglyMeasurable
      (fun z => (pathWeight S b φ ε s T z.1 z.2 * G z) ^ (2 * p))
      (Measure.map (Prod.map id (Subtype.val : D → Ω)) (ρ.prod μ)) := by
    rw [hprod.map_eq]
    exact hFq.aestronglyMeasurable
  have he := integral_map hprod.measurable.aemeasurable hmapped
  rw [hprod.map_eq] at he
  exact le_of_eq he.symm

end KPZInvariance
