module

public import KPZInvariance.Frozen.BI.K9BSecondMoment.FourPathPosition
public import KPZInvariance.Frozen.BI.K9BSecondMoment.FourPathAveragedWeight
public import KPZInvariance.Frozen.BI.K9BSecondMoment.FourPathJProduct
public import KPZInvariance.Frozen.BI.K9BSecondMoment.ReplicaStarts
public import KPZInvariance.Frozen.BI.K9BSecondMoment.FourReferencePaths
public import KPZInvariance.Cancellation.FirstMeeting
public import KPZInvariance.FourPath.TerminalReward
public import GaussianAnalysis.Exponential.Wick
public import PathLaws.Brownian.OccupationExponential.Basic
public import PathLaws.Brownian.FeynmanKacRegularity.BrownianMoments
public import Mathlib.MeasureTheory.Measure.Comap

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace KPZInvariance.SecondMomentAux

/-- Splitting four independent coordinates into two pairs preserves the
product law; the reference-coordinate transport in [BI-4.4]. -/
theorem split_four_measurePreserving {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun w : Fin 4 → A => ((w 0, w 1), (w 2, w 3)))
      (Measure.pi (fun _ : Fin 4 => ν)) ((ν.prod ν).prod (ν.prod ν)) := by
  have h₀ := measurePreserving_piFinSuccAbove (fun _ : Fin 4 => ν) 0
  have h₁ := (MeasurePreserving.id ν).prod
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => ν) 0)
  have h₂ := (MeasurePreserving.id ν).prod
    ((MeasurePreserving.id ν).prod (measurePreserving_finTwoArrow ν))
  have h₃ := (measurePreserving_prodAssoc ν ν (ν.prod ν)).symm
  exact h₃.comp (h₂.comp (h₁.comp h₀))

/-- The four Wiener coordinates induce two independent copies of the
reference pair law; this is the replica law used in [BI-4.4]. -/
theorem four_pairs_measurePreserving (T : ℝ≥0) (ν : StandardWienerLaw) (x : Fin 2 → ℝ) :
    MeasurePreserving (fun w : Fin 4 → C(ℝ≥0, ℝ) =>
      ((PathLaws.brownianSegment T (x 0) (w 0), PathLaws.brownianSegment T (x 1) (w 1)),
        (PathLaws.brownianSegment T (x 0) (w 2), PathLaws.brownianSegment T (x 1) (w 3))))
      (Measure.pi (fun _ : Fin 4 => ν.1.toMeasure))
      ((referencePairLaw ν T x).prod (referencePairLaw ν T x)) := by
  have h (i : Fin 2) : MeasurePreserving (PathLaws.brownianSegment T (x i))
      ν.1.toMeasure (referencePathLaw ν T (x i)) :=
    ⟨PathLaws.measurable_segment T (x i), rfl⟩
  exact ((h 0).prod (h 1) |>.prod ((h 0).prod (h 1))).comp
    (split_four_measurePreserving ν.1.toMeasure)

end KPZInvariance.SecondMomentAux

namespace KPZInvariance


/-- The time integral of Vε along every continuous four-path family is
absolute; [BI-4.4]. This supplies the domain of the averaged weight. -/
theorem fourPathPotential_time_integrable_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) {T : ℝ≥0}
    (X : Fin 4 → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    Integrable (fun v : Iic T => fourPathPotential φ ε (fourPathPosition X v))
      (PathLaws.occupationTimeMeasure T) := by
  have hV : Continuous (fourPathPotential φ ε) := by
    unfold fourPathPotential
    apply continuous_finsetSum
    intro i _
    apply continuous_finsetSum
    intro j _
    exact (φ.covariance_properties_provider ε).1.continuous.comp (by fun_prop)
  have hX : Continuous (fourPathPosition X) := by
    unfold fourPathPosition
    fun_prop
  exact ((hV.comp hX).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))





private theorem initial_four_exp_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (y : Fin 4 → ℝ) :
    Integrable (fun ω => Real.exp (∑ i, mollifiedHeight φ ε (S.B ω) (y i))) P ∧
    (∫ ω, Real.exp (∑ i, mollifiedHeight φ ε (S.B ω) (y i)) ∂P) =
      Real.exp (‖∑ i, φ.intervalTest ε (y i)‖ ^ 2 / 2) := by
  -- Realize all four initial heights in the same spatial isonormal process.
  obtain ⟨ζ, hζ, _⟩ := exists_brownian_interval_realization_provider P S
  have hh (i : Fin 4) := (mollified_initial_realization_provider P S ζ hζ.2.1 φ ε (y i)).1
  have heq : (fun ω => Real.exp (∑ i, mollifiedHeight φ ε (S.B ω) (y i))) =ᵐ[P]
      fun ω => Real.exp (∑ i, (ζ (φ.intervalTest ε (y i)) : Ω → ℝ) ω) := by
    filter_upwards [ae_all_iff.mpr hh] with ω hω
    exact congrArg Real.exp (Finset.sum_congr rfl (fun i _ => hω i))
  have hm := GaussianAnalysis.integral_exp_sum_isonormal_provider P
    (fun h => (ζ h : Ω → ℝ)) hζ.2.2.1 4 (fun _ => 1) (fun i => φ.intervalTest ε (y i))
  simp only [one_mul, one_smul] at hm
  exact ⟨hm.1.congr heq.symm, (integral_congr_ae heq).trans hm.2⟩

private theorem four_weight_average_raw {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X : Fin 4 → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    Integrable (fun ω => ∏ i : Fin 4, pathWeight S b φ ε s T (X i) ω) P ∧
    (∫ ω, ∏ i : Fin 4, pathWeight S b φ ε s T (X i) ω ∂P) =
      Real.exp ((∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j),
        inner ℝ (pathKernel φ ε s T (X i)) (pathKernel φ ε s T (X j))) +
        ‖∑ i : Fin 4, φ.intervalTest ε (X i ⟨T, T.2, le_rfl⟩)‖ ^ 2 / 2) := by
  let k := fun i => pathKernel φ ε s T (X i)
  let y := fun i => X i ⟨T, T.2, le_rfl⟩
  let f := fun ω => ∏ i : Fin 4, GaussianAnalysis.wickExp S.W (k i) ω
  let g := fun ω => Real.exp (∑ i : Fin 4, mollifiedHeight φ ε (S.B ω) (y i))
  -- One Wick subtraction per forcing path leaves exactly the six contractions.
  have hf := GaussianAnalysis.integral_prod_wickExp_provider P S.W S.white_noise 4 k
  have hg := initial_four_exp_moment P S φ ε y
  have mf : Measurable (fun w : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → ℝ =>
      ∏ i : Fin 4, Real.exp (w (k i) - ‖k i‖ ^ 2 / 2)) := by
    exact Finset.measurable_prod _ (fun i _ => ((measurable_pi_apply (k i)).sub_const _).exp)
  have mg : Measurable (fun B : C(ℝ, ℝ) =>
      Real.exp (∑ i : Fin 4, mollifiedHeight φ ε B (y i))) := by
    apply Measurable.exp
    apply Finset.measurable_sum
    intro i _
    exact (mollifiedHeight_joint_measurable φ ε).comp
      (measurable_id.prodMk measurable_const)
  -- The two fields are independent before taking either exponential average.
  have hind : IndepFun f g P := S.independent.symm.comp mf mg
  have hi := hind.integrable_mul hf.1 hg.1
  have heq : (fun ω => ∏ i : Fin 4, pathWeight S b φ ε s T (X i) ω) =ᵐ[P]
      fun ω => f ω * g ω := by
    have hw (i : Fin 4) := (path_pairing_eq_ae_provider P S b φ ε s T (X i)).2.2
    filter_upwards [ae_all_iff.mpr hw] with ω hω
    simp only [pathWeight, Finset.prod_mul_distrib, ← Real.exp_sum, f, g]
    congr 1
    exact Finset.prod_congr rfl (fun i _ => hω i)
  refine ⟨hi.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq,
    hind.integral_fun_mul_eq_mul_integral hf.1.aestronglyMeasurable hg.1.aestronglyMeasurable,
    hf.2, hg.2, ← Real.exp_add]

private theorem pathKernel_inner_occupation (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X Y : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    inner ℝ (pathKernel φ ε s T X) (pathKernel φ ε s T Y) =
      ∫ v : Iic T, φ.covariance ε
        (X ⟨v.1, v.1.2, v.2⟩ - Y ⟨v.1, v.1.2, v.2⟩)
        ∂PathLaws.occupationTimeMeasure T := by
  -- Reverse the inner product to match V's coordinate-difference orientation.
  rw [real_inner_comm, (pathKernel_contractions_provider φ ε s T Y X).2.2.1,
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (T : ℝ) from T.2), ← integral_Icc_eq_integral_Ioc]
  let f := fun v : ℝ => φ.covariance ε (X.IccExtend T.2 v - Y.IccExtend T.2 v)
  have he : MeasurableEmbedding (fun u : Iic T => (u.1 : ℝ)) :=
    (NNReal.isClosedEmbedding_coe.comp isClosed_Iic.isClosedEmbedding_subtypeVal).measurableEmbedding
  have hp : MeasurePreserving (fun u : Iic T => (u.1 : ℝ))
      (PathLaws.occupationTimeMeasure T) (volume.restrict (Icc 0 (T : ℝ))) :=
    ⟨he.measurable, PathLaws.OccupationExponential.map_occupationTimeMeasure T⟩
  rw [← hp.integral_comp he f]
  apply integral_congr_ae
  filter_upwards with v
  exact congrArg₂ (fun a b => φ.covariance ε (a - b))
    (Set.IccExtend_of_mem T.2 X ⟨v.1.2, v.2⟩)
    (Set.IccExtend_of_mem T.2 Y ⟨v.1.2, v.2⟩)

private theorem forcing_contractions_eq_potential (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X : Fin 4 → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    (∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j),
      inner ℝ (pathKernel φ ε s T (X i)) (pathKernel φ ε s T (X j))) =
      ∫ v : Iic T, fourPathPotential φ ε (fourPathPosition X v)
        ∂PathLaws.occupationTimeMeasure T := by
  classical
  -- Integrate the finite sum of the six continuous covariance functions.
  have hi (i j : Fin 4) : Integrable (fun v : Iic T => φ.covariance ε
      (X i ⟨v.1, v.1.2, v.2⟩ - X j ⟨v.1, v.1.2, v.2⟩))
      (PathLaws.occupationTimeMeasure T) := by
    have hc : Continuous (fun v : Iic T => φ.covariance ε
        (X i ⟨v.1, v.1.2, v.2⟩ - X j ⟨v.1, v.1.2, v.2⟩)) :=
      (φ.covariance_properties_provider ε).1.continuous.comp (by fun_prop)
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [pathKernel_inner_occupation]
  unfold fourPathPotential fourPathPosition
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  exact (integral_finsetSum _ (fun j _ => hi i j)).symm

/-- Averaging the four Wick-corrected weights over both independent
Gaussian fields leaves the six forcing contractions and exp(Gε) at the
terminal positions; [BI-4.4]. The frozen paths are arbitrary continuous
paths, and the environment integral is absolute. -/
theorem fourPath_gaussian_average_provider {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T)
    (X : Fin 4 → C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    Integrable (fun ω => ∏ i : Fin 4, pathWeight S b φ ε s T (X i) ω) P ∧
    (∫ ω, ∏ i : Fin 4, pathWeight S b φ ε s T (X i) ω ∂P) =
      fourPathAveragedWeight φ ε X := by
  have _hscale := hε
  have _htime := hT
  -- Average the independent fields, then identify the literal V and G.
  have hm := four_weight_average_raw P S b φ ε s T X
  refine ⟨hm.1, hm.2.trans ?_⟩
  rw [forcing_contractions_eq_potential]
  rfl

private theorem four_signed_integrable {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw)
    (x : EuclideanSpace ℝ (Fin 4)) :
    Integrable (fun z : Ω × (Fin 4 → C(ℝ≥0, ℝ)) =>
      (∏ i : Fin 4, pathWeight S b φ ε s T (fourReferencePaths T x z.2 i) z.1) *
        fourPathJProduct φ ε (fourReferencePaths T x z.2))
      (P.prod (Measure.pi (fun _ : Fin 4 => ν.1.toMeasure))) := by
  let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)
  let X := fourReferencePaths T x
  let L := fun (z : Ω × (Fin 4 → C(ℝ≥0, ℝ))) (i : Fin 4) =>
    pathWeight S b φ ε s T (X z.2 i) z.1
  have mX (i : Fin 4) : Measurable (fun w => X w i) :=
    (PathLaws.measurable_segment T (x i)).comp (measurable_pi_apply i)
  have mw := (pathWeight_joint_provider P S b φ ε s T).2.2.2.1
  have mL (i : Fin 4) : Measurable (fun z => L z i) := by
    have hm := mw.comp (((mX i).comp (measurable_snd : Measurable (Prod.snd : Ω × (Fin 4 → C(ℝ≥0, ℝ)) → _))).prodMk measurable_fst)
    convert hm using 1
    rfl
  have mJ : Measurable (fun w => fourPathJProduct φ ε (X w)) := by
    change Measurable (fun w => preMeetingJ φ ε (X w 0, X w 1) * preMeetingJ φ ε (X w 2, X w 3))
    exact ((preMeetingJ_measurable_provider φ ε T).comp ((mX 0).prodMk (mX 1))).mul
      ((preMeetingJ_measurable_provider φ ε T).comp ((mX 2).prodMk (mX 3)))
  have mprod : Measurable (fun z => ∏ i : Fin 4, L z i) :=
    Finset.measurable_prod _ (fun i _ => mL i)
  -- Average the nonnegative product over both independent environment fields.
  have havg (w) := fourPath_gaussian_average_provider P S b φ ε hε s T hT (X w)
  have hnonneg (z) : 0 ≤ ∏ i : Fin 4, L z i :=
    Finset.prod_nonneg fun i _ => by
      dsimp only [L, pathWeight, pathWickWeight, GaussianAnalysis.wickExp]
      positivity
  have mavg : AEStronglyMeasurable (fun w => fourPathAveragedWeight φ ε (X w)) μ :=
    mprod.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun w => (havg w).2)
  -- Bounded V and G(y) ≤ 2∑|yᵢ| reduce the path average to Gaussian endpoints.
  obtain ⟨K, hK⟩ := fourPath_fixed_scale_bounds_provider φ ε hε
  have hend := PathLaws.FeynmanKacRegularityAux.integrable_exp_sum_abs μ
    (fun (i : Fin 4) w => w i T) (fun _ => T)
    (fun i => (ν.2.hasLaw_eval T).comp
      (measurePreserving_eval (fun _ : Fin 4 => ν.1.toMeasure) i).hasLaw) 2
  have hbound (w) : fourPathAveragedWeight φ ε (X w) ≤
      Real.exp ((PathLaws.occupationTimeMeasure T).real univ * K + 2 * ∑ i, |x i|) *
        Real.exp (2 * ∑ i : Fin 4, |w i T|) := by
    have htime : (∫ v : Iic T, fourPathPotential φ ε (fourPathPosition (X w) v)
        ∂PathLaws.occupationTimeMeasure T) ≤ (PathLaws.occupationTimeMeasure T).real univ * K := by
      calc
        _ ≤ ∫ _v : Iic T, (K : ℝ) ∂PathLaws.occupationTimeMeasure T :=
          integral_mono (fourPathPotential_time_integrable_provider φ ε (X w))
            (integrable_const _) (fun v => (le_abs_self _).trans (hK _).1)
        _ = _ := by rw [integral_const, smul_eq_mul]
    have hterminal : fourPathTerminalLog φ ε
        (fourPathPosition (X w) ⟨T, le_rfl⟩) ≤
          2 * ∑ i, |x i| + 2 * ∑ i : Fin 4, |w i T| := by
      apply (fourPathTerminalLog_growth_provider φ ε hε _).2.trans
      calc
        _ ≤ 2 * ∑ i : Fin 4, (|x i| + |w i T|) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact Finset.sum_le_sum fun i _ => abs_add_le _ _
        _ = _ := by rw [Finset.sum_add_distrib, mul_add]
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [htime, hterminal])
  have hiavg : Integrable (fun w => fourPathAveragedWeight φ ε (X w)) μ :=
    (hend.const_mul (Real.exp ((PathLaws.occupationTimeMeasure T).real univ * K +
      2 * ∑ i, |x i|))).mono' mavg (Filter.Eventually.of_forall fun w => by
      rw [Real.norm_eq_abs]
      change |Real.exp _| ≤ _
      rw [abs_of_pos (Real.exp_pos _)]
      exact hbound w)
  -- Nonnegative Tonelli gives absolute integrability before signed Fubini.
  have hprod : Integrable (fun z => ∏ i : Fin 4, L z i) (P.prod μ) := by
    apply (integrable_prod_iff' mprod.aestronglyMeasurable).mpr
    refine ⟨Filter.Eventually.of_forall fun w => (havg w).1, ?_⟩
    have heq (w) : (∫ ω, ‖∏ i : Fin 4, L (ω, w) i‖ ∂P) =
        fourPathAveragedWeight φ ε (X w) := by
      simp only [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)]
      exact (havg w).2
    exact hiavg.congr (Filter.Eventually.of_forall fun w => (heq w).symm)
  -- Both stopped J factors are bounded on every continuous path.
  apply hprod.mul_bdd (mJ.comp measurable_snd).aestronglyMeasurable
  let C := 1 + (T : ℝ) * covarianceDerivativeSupNorm φ ε
  refine Filter.Eventually.of_forall fun z => ?_
  change ‖preMeetingJ φ ε (X z.2 0, X z.2 1) * preMeetingJ φ ε (X z.2 2, X z.2 3)‖ ≤ C * C
  rw [norm_mul]
  have hb₁ : ‖preMeetingJ φ ε (X z.2 0, X z.2 1)‖ ≤ C :=
    pathFunctionalJ_abs_le_provider φ ε _ _ _
  have hb₂ : ‖preMeetingJ φ ε (X z.2 2, X z.2 3)‖ ≤ C :=
    pathFunctionalJ_abs_le_provider φ ε _ _ _
  exact mul_le_mul hb₁ hb₂ (norm_nonneg _) ((norm_nonneg _).trans hb₁)

private theorem four_square_identity {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    {P : Measure Ω} (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) (x : Fin 2 → ℝ)
    (ω : firstMeetingDomain S b φ ε s T ν x) :
    let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)
    let X := fourReferencePaths T (replicaStarts x)
    let f := fun w => (∏ i : Fin 4, pathWeight S b φ ε s T (X w i) ω.1) *
      fourPathJProduct φ ε (X w)
    Integrable f μ ∧ firstMeetingNumerator S b φ ε s T ν x ω ^ 2 = ∫ w, f w ∂μ := by
  let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)
  let X := fourReferencePaths T (replicaStarts x)
  let q := fun w : Fin 4 → C(ℝ≥0, ℝ) => ((X w 0, X w 1), (X w 2, X w 3))
  let F := fun p => pairPathWeight S b φ ε s T p ω.1 * preMeetingJ φ ε p
  have hq : MeasurePreserving q μ ((referencePairLaw ν T x).prod (referencePairLaw ν T x)) :=
    SecondMomentAux.four_pairs_measurePreserving T ν x
  -- Two independent copies of the defining integrable numerator square it.
  have hF : Integrable F (referencePairLaw ν T x) := ω.2.2
  have : IsProbabilityMeasure (referencePairLaw ν T x) := by
    unfold referencePairLaw referencePathLaw
    infer_instance
  have hFF := hF.mul_prod hF
  have heq (w) : (∏ i : Fin 4, pathWeight S b φ ε s T (X w i) ω.1) *
      fourPathJProduct φ ε (X w) = F (q w).1 * F (q w).2 := by
    simp only [Fin.prod_univ_four, fourPathJProduct, F, q, pairPathWeight]
    ring
  have hi := hq.integrable_comp_of_integrable hFF
  simp only [Function.comp_def] at hi
  refine ⟨hi.congr (Filter.Eventually.of_forall fun w => (heq w).symm), ?_⟩
  change _ = ∫ w, (∏ i : Fin 4, pathWeight S b φ ε s T (X w i) ω.1) * fourPathJProduct φ ε (X w) ∂μ
  simp_rw [heq]
  have hm : AEStronglyMeasurable (fun p => F p.1 * F p.2) (μ.map q) :=
    hq.map_eq.symm ▸ hFF.aestronglyMeasurable
  rw [← integral_map hq.measurable.aemeasurable hm, hq.map_eq, integral_prod_mul]
  exact pow_two _

/-- Two independent reference pairs square K8's numerator. The four-weight
integrand with J₁J₂ is jointly absolutely integrable, so the signed Fubini
interchange is justified; [BI-4.4]. No integrability or moment conclusion
is assumed as a premise. The repeated starts include x₁ = x₂. -/
theorem fourPath_signed_fubini_provider {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) (x : Fin 2 → ℝ) :
    let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)
    let X := fourReferencePaths T (replicaStarts x)
    let π := P.comap (Subtype.val : firstMeetingDomain S b φ ε s T ν x → Ω)
    let integrand := fun (w : Fin 4 → C(ℝ≥0, ℝ)) (ω : Ω) =>
      (∏ i : Fin 4, pathWeight S b φ ε s T (X w i) ω) * fourPathJProduct φ ε (X w)
    Integrable (fun z : Ω × (Fin 4 → C(ℝ≥0, ℝ)) => integrand z.2 z.1) (P.prod μ) ∧
    (∀ᵐ ω ∂π, Integrable (fun w => integrand w ω.1) μ ∧
      firstMeetingNumerator S b φ ε s T ν x ω ^ 2 = ∫ w, integrand w ω.1 ∂μ) ∧
    Integrable (fun ω => firstMeetingNumerator S b φ ε s T ν x ω ^ 2) π ∧
    (∀ w, Integrable (integrand w) P) ∧
    Integrable (fun w => ∫ ω, integrand w ω ∂P) μ ∧
    (∫ ω, firstMeetingNumerator S b φ ε s T ν x ω ^ 2 ∂π) =
      ∫ w, (∫ ω, integrand w ω ∂P) ∂μ := by
  let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)
  let X := fourReferencePaths T (replicaStarts x)
  let π := P.comap (Subtype.val : firstMeetingDomain S b φ ε s T ν x → Ω)
  let f := fun (w : Fin 4 → C(ℝ≥0, ℝ)) (ω : Ω) =>
    (∏ i : Fin 4, pathWeight S b φ ε s T (X w i) ω) * fourPathJProduct φ ε (X w)
  have hi : Integrable (fun z : Ω × (Fin 4 → C(ℝ≥0, ℝ)) => f z.2 z.1) (P.prod μ) :=
    four_signed_integrable P S b φ ε hε s T hT ν (replicaStarts x)
  -- Squaring uses two independent copies of the same reference pair.
  have hs (ω : firstMeetingDomain S b φ ε s T ν x) :
      Integrable (fun w => f w ω.1) μ ∧
        firstMeetingNumerator S b φ ε s T ν x ω ^ 2 = ∫ w, f w ω.1 ∂μ :=
    four_square_identity S b φ ε s T ν x ω
  have hd := firstMeetingDomain_ae_provider P S b φ ε hε s T hT ν x
  have hp : MeasurePreserving (Subtype.val : firstMeetingDomain S b φ ε s T ν x → Ω) π P :=
    hd.2.2.2
  -- Full-measure inclusion transfers the environment integral to its domain.
  have hN : Integrable (fun ω => firstMeetingNumerator S b φ ε s T ν x ω ^ 2) π :=
    (hp.integrable_comp_of_integrable hi.integral_prod_left).congr
      (Filter.Eventually.of_forall fun ω => (hs ω).2.symm)
  have hsections (w) : Integrable (f w) P :=
    (fourPath_gaussian_average_provider P S b φ ε hε s T hT (X w)).1.mul_const _
  refine ⟨hi, Filter.Eventually.of_forall hs, hN, hsections, hi.integral_prod_right, ?_⟩
  -- Absolute integrability permits the signed Fubini interchange.
  calc
    _ = ∫ ω, (∫ w, f w ω.1 ∂μ) ∂π :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω => (hs ω).2)
    _ = ∫ ω, (∫ w, f w ω ∂μ) ∂P :=
      hp.integral_comp (MeasurableEmbedding.subtype_coe hd.1) (fun ω => ∫ w, f w ω ∂μ)
    _ = ∫ w, (∫ ω, f w ω ∂P) ∂μ := integral_integral_swap hi


/-- The repaired second-moment identity E[N²] = 𝐄[exp(∫Vε + Gε)J₁J₂],
with both sides absolutely integrable; [BI-4.4]. The left measure is K8's
pullback of the environment to its full-measure numerator domain. The right
measure is four independent standard Wiener coordinates, translated by
(x₁,x₂,x₁,x₂), so K13 can apply K10 with this same reference law. -/
theorem fourPath_second_moment_provider {Ω ι : Type*} [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) (x : Fin 2 → ℝ) :
    let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)
    let X := fourReferencePaths T (replicaStarts x)
    let π := P.comap (Subtype.val : firstMeetingDomain S b φ ε s T ν x → Ω)
    Integrable (fun ω => firstMeetingNumerator S b φ ε s T ν x ω ^ 2) π ∧
    Integrable (fun w => fourPathAveragedWeight φ ε (X w) * fourPathJProduct φ ε (X w)) μ ∧
    (∫ ω, firstMeetingNumerator S b φ ε s T ν x ω ^ 2 ∂π) =
      ∫ w, fourPathAveragedWeight φ ε (X w) * fourPathJProduct φ ε (X w) ∂μ := by
  let μ := Measure.pi (fun _ : Fin 4 => ν.1.toMeasure)
  let X := fourReferencePaths T (replicaStarts x)
  have hf := fourPath_signed_fubini_provider P S b φ ε hε s T hT ν x
  -- Conditional Gaussian averaging replaces the four weights by exp(∫V + G).
  have he (w : Fin 4 → C(ℝ≥0, ℝ)) :
      (∫ ω, (∏ i : Fin 4, pathWeight S b φ ε s T (X w i) ω) *
        fourPathJProduct φ ε (X w) ∂P) =
      fourPathAveragedWeight φ ε (X w) * fourPathJProduct φ ε (X w) := by
    rw [integral_mul_const, (fourPath_gaussian_average_provider P S b φ ε hε s T hT (X w)).2]
  refine ⟨hf.2.2.1, ?_, ?_⟩
  · exact hf.2.2.2.2.1.congr (Filter.Eventually.of_forall he)
  · exact hf.2.2.2.2.2.trans (integral_congr_ae (Filter.Eventually.of_forall he))


end KPZInvariance

end
