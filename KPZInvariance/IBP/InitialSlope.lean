module

public import KPZInvariance.IBP.InitialSlopeAux
public import GaussianAnalysis.Characterization.Stein
public import GaussianAnalysis.Isonormal.HilbertBasis
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

/-- The oriented contraction is `rε(w) + rε(z-w)`, is bounded by one,
and has the diagonal and exchange identities used in [BI-3.3]. The
oriented covariance integral is absolutely integrable for either sign of `z`.
This specializes A1's accepted slope–interval contraction. -/
theorem initialSlope_contraction_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (w z : ℝ) :
    IntervalIntegrable (fun a => φ.covariance ε (w - a)) volume 0 z ∧
    initialSlopeContraction φ ε w z =
      (∫ a in 0..z, φ.covariance ε (w - a)) ∧
    initialSlopeContraction φ ε w z =
      φ.covariancePrimitive ε w + φ.covariancePrimitive ε (z - w) ∧
    |initialSlopeContraction φ ε w z| ≤ 1 ∧
    initialSlopeContraction φ ε w w = φ.covariancePrimitive ε w ∧
    initialSlopeContraction φ ε w w - initialSlopeContraction φ ε w z =
      -φ.covariancePrimitive ε (z - w) ∧
    initialSlopeContraction φ ε w z + initialSlopeContraction φ ε z w =
      initialSlopeContraction φ ε w w + initialSlopeContraction φ ε z z := by
  -- A1 gives the oriented covariance integral and its bounded primitive form.
  have hc := φ.slope_interval_contraction_provider ε w z
  have he (a b : ℝ) : initialSlopeContraction φ ε a b =
      φ.covariancePrimitive ε a + φ.covariancePrimitive ε (b - a) := by
    rw [initialSlopeContraction, real_inner_comm]
    exact (φ.slope_interval_contraction_provider ε a b).2.2.1
  have hd (a : ℝ) : initialSlopeContraction φ ε a a = φ.covariancePrimitive ε a := by
    rw [he, sub_self, show φ.covariancePrimitive ε 0 = 0 from
      intervalIntegral.integral_same, add_zero]
  have ho := (φ.covariancePrimitive_properties_provider ε).2.2.1
  refine ⟨hc.1, ?_, he w z, ?_, hd w, ?_, ?_⟩
  · rw [initialSlopeContraction, real_inner_comm]
    exact hc.2.1
  · rw [initialSlopeContraction, real_inner_comm]
    exact hc.2.2.2
  · rw [hd, he]
    ring
  · rw [he w z, he z w, hd w, hd z]
    have hn : φ.covariancePrimitive ε (w - z) =
        -φ.covariancePrimitive ε (z - w) := by
      simpa only [neg_sub] using ho (z - w)
    rw [hn]
    ring

/-- K4's initial-slope direction has precisely the frozen-endpoint
coefficient `c_w(z)` of [BI-3.3], with no forcing component. -/
theorem initialSlope_shiftCoefficient_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X₁ X₂ : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    polymerShiftCoefficient φ ε s T
      (polymerInsertionDirection φ ε s T .initialSlope X₁) X₂ =
      initialSlopeContraction φ ε
        (X₁ ⟨T, T.2, le_rfl⟩) (X₂ ⟨T, T.2, le_rfl⟩) := by
  -- The initial direction has zero forcing component.
  change inner ℝ (WithLp.toLp 2
    (pathKernel φ ε s T X₂, φ.intervalTest ε (X₂ ⟨T, T.2, le_rfl⟩)))
    (WithLp.toLp 2 (0, φ.slopeTest ε (X₁ ⟨T, T.2, le_rfl⟩))) = _
  rw [WithLp.prod_inner_apply]
  simp only [inner_zero_right, zero_add, initialSlopeContraction]

/-- The normalized-weight derivative has zero average over exchangeable
same-start replicas; [BI-3.3]. Here `μ` is their common endpoint law in a
fixed environment. The bounded contraction supplies absolute integrability. -/
theorem initialSlope_normalization_cancellation_provider
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun p : ℝ × ℝ => initialSlopeContraction φ ε p.1 p.1 -
      initialSlopeContraction φ ε p.1 p.2) (μ.prod μ) ∧
    (∫ p : ℝ × ℝ, initialSlopeContraction φ ε p.1 p.1 -
      initialSlopeContraction φ ε p.1 p.2 ∂μ.prod μ) = 0 := by
  -- The contraction difference is the negative odd primitive of the endpoint difference.
  let d : ℝ × ℝ → ℝ := fun p => initialSlopeContraction φ ε p.1 p.1 -
    initialSlopeContraction φ ε p.1 p.2
  have hd (p : ℝ × ℝ) : d p = -φ.covariancePrimitive ε (p.2 - p.1) :=
    (initialSlope_contraction_provider φ ε p.1 p.2).2.2.2.2.2.1
  have hr := φ.covariancePrimitive_properties_provider ε
  have hm : Continuous d := by
    have he : d = fun p : ℝ × ℝ => -φ.covariancePrimitive ε (p.2 - p.1) := funext hd
    rw [he]
    exact (hr.2.1.continuous.comp (continuous_snd.sub continuous_fst)).neg
  have hi : Integrable d (μ.prod μ) := Integrable.of_bound hm.aestronglyMeasurable (1 / 2)
    (Filter.Eventually.of_forall fun p => by
      rw [hd, Real.norm_eq_abs, abs_neg]
      exact hr.2.2.2.2.1 _)
  -- Swapping the two replicas preserves their product law and negates the integrand.
  have hs (p : ℝ × ℝ) : d p.swap = -d p := by
    rw [hd, hd]
    change -φ.covariancePrimitive ε (p.1 - p.2) = - -φ.covariancePrimitive ε (p.2 - p.1)
    have ho := hr.2.2.1 (p.2 - p.1)
    simpa only [neg_sub, neg_neg] using congrArg Neg.neg ho
  have he := integral_prod_swap (μ := μ) (ν := μ) d
  simp_rw [hs] at he
  rw [integral_neg] at he
  exact ⟨hi, by linarith only [he]⟩

/-- The constant endpoint contribution `rε(w)` disappears against `f'`
in the second start; [BI-3.3]. Both scalar integrals are absolute. -/
theorem initialSlope_constant_endpoint_term_provider
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (f : SpatialTestFunction) (w : ℝ) :
    Integrable (deriv f.1) ∧ (∫ x, deriv f.1 x) = 0 ∧
    Integrable (fun x => deriv f.1 x * φ.covariancePrimitive ε w) ∧
    (∫ x, deriv f.1 x * φ.covariancePrimitive ε w) = 0 := by
  -- Compact support makes the smooth derivative absolutely integrable.
  have hi : Integrable (deriv f.1) :=
    (f.2.1.continuous_deriv (by simp)).integrable_of_hasCompactSupport f.2.2.deriv
  have hf : Integrable f.1 := f.2.1.continuous.integrable_of_hasCompactSupport f.2.2
  -- Integration by parts against the constant function removes the boundary term.
  have he := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f.1) (u' := deriv f.1) (v := fun _ : ℝ => (1 : ℝ)) (v' := fun _ => (0 : ℝ))
    (fun x _ => (f.2.1.differentiable (by simp) x).hasDerivAt)
    (fun x _ => hasDerivAt_const x (1 : ℝ))
    (by simpa only [Pi.mul_def, mul_zero, zero_mul] using (hf.const_mul 0))
    (by simpa only [Pi.mul_def, mul_one] using hi)
    (by simpa only [Pi.mul_def, mul_one] using hf)
  have hz : (∫ x, deriv f.1 x) = 0 := by
    simp only [mul_zero, integral_zero, mul_one] at he
    linarith only [he]
  refine ⟨hi, hz, hi.mul_const _, ?_⟩
  rw [integral_mul_const, hz, zero_mul]

/-- Same-start terminal primitives have zero mean by the normalization cancellation; [BI-3.3]. -/
theorem terminalCovariancePrimitive_same_start {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι] {P : Measure Ω}
    [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P) (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw)
    (C : (ℝ × ℝ) × Ω → ℝ) (hC : IsTerminalCovariancePrimitiveVersion S b φ ε s T ν C)
    (x : ℝ) : ∀ᵐ ω ∂P, C ((x, x), ω) = 0 := by
  filter_upwards [hC.2 x x] with ω hc
  obtain ⟨_, he⟩ := hc.2.2 hc.1 hc.2.1
  let μ := polymerLaw S b φ ε s T ν x ⟨ω, hc.1⟩
  let e : C(Icc (0 : ℝ) (T : ℝ), ℝ) → ℝ := fun X => X ⟨T, T.2, le_rfl⟩
  have : IsProbabilityMeasure μ := (polymerLaw_probability_provider P S b φ ε s T ν x
    ⟨ω, hc.1⟩).2.2
  -- Apply the approved cancellation to the common endpoint pushforward law.
  have hi := initialSlope_normalization_cancellation_provider φ ε (μ.map e)
  have ht := integral_pair_endpoints T μ μ _ hi.1
  -- Transport back to the same two paths, using the contraction's sign.
  have hdiff (w z : ℝ) : initialSlopeContraction φ ε w w -
      initialSlopeContraction φ ε w z = -φ.covariancePrimitive ε (z - w) :=
    (initialSlope_contraction_provider φ ε w z).2.2.2.2.2.1
  rw [hi.2] at ht
  simp only [hdiff, integral_neg] at ht
  rw [he]
  change (∫ p, φ.covariancePrimitive ε (e p.2 - e p.1) ∂μ.prod μ) = 0
  exact neg_eq_zero.mp ht.symm

/-- Averaging the frozen-endpoint contraction over the first polymer gives
 its constant endpoint mean plus the terminal two-replica mean, with both
 path means absolutely integrable; [BI-3.3]. -/
theorem initialSlope_average_contraction {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw)
    (A : C(Icc (0 : ℝ) (T : ℝ), ℝ) × ℝ × Ω → ℝ) (mA : Measurable A)
    (hA : ∀ X₁ x, ∀ᵐ ω ∂P, ∀ hω : ω ∈ polymerDomain S b φ ε s T ν x,
      Integrable (fun X₂ => initialSlopeContraction φ ε (X₁ ⟨T, T.2, le_rfl⟩) (X₂ ⟨T, T.2, le_rfl⟩))
        (polymerLaw S b φ ε s T ν x ⟨ω, hω⟩) ∧
      A (X₁, x, ω) = ∫ X₂, initialSlopeContraction φ ε
        (X₁ ⟨T, T.2, le_rfl⟩) (X₂ ⟨T, T.2, le_rfl⟩)
        ∂polymerLaw S b φ ε s T ν x ⟨ω, hω⟩)
    (C : (ℝ × ℝ) × Ω → ℝ) (hC : IsTerminalCovariancePrimitiveVersion S b φ ε s T ν C)
    (x₁ x₂ : ℝ) :
    ∀ᵐ ω ∂P, ∀ (h₁ : ω ∈ polymerDomain S b φ ε s T ν x₁)
      (_h₂ : ω ∈ polymerDomain S b φ ε s T ν x₂),
      Integrable (fun X₁ => A (X₁, x₂, ω)) (polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩) ∧
      Integrable (fun X₁ => φ.covariancePrimitive ε (X₁ ⟨T, T.2, le_rfl⟩))
        (polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩) ∧
      (∫ X₁, A (X₁, x₂, ω) ∂polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩) =
        (∫ X₁, φ.covariancePrimitive ε (X₁ ⟨T, T.2, le_rfl⟩)
          ∂polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩) + C ((x₁, x₂), ω) := by
  have : IsProbabilityMeasure (referencePathLaw ν T x₁) := by unfold referencePathLaw; infer_instance
  have : IsProbabilityMeasure (referencePathLaw ν T x₂) := by unfold referencePathLaw; infer_instance
  let E := fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) => X ⟨T, T.2, le_rfl⟩
  have me : Measurable E := ContinuousMap.measurable_eval _
  have mc : Measurable (fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      initialSlopeContraction φ ε (E p.1) (E p.2)) := by
    have heq : (fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
        initialSlopeContraction φ ε (E p.1) (E p.2)) =
        (fun p => φ.covariancePrimitive ε (E p.1) + φ.covariancePrimitive ε (E p.2 - E p.1)) :=
      funext fun p => (initialSlope_contraction_provider φ ε (E p.1) (E p.2)).2.2.1
    rw [heq]
    have mr := (φ.covariancePrimitive_properties_provider ε).2.1.continuous.measurable
    exact (mr.comp (me.comp measurable_fst)).add
      (mr.comp ((me.comp measurable_snd).sub (me.comp measurable_fst)))
  have hw := pathWeight_joint_provider P S b φ ε s T
  let H := fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
    (∫ X₂, pathWeight S b φ ε s T X₂ q.2 * initialSlopeContraction φ ε (E q.1) (E X₂)
      ∂referencePathLaw ν T x₂) / (mollifiedPartition S b φ ε s T ν x₂ q.2).toReal
  have mH : Measurable H := by
    simpa only [mul_comm] using
      (measurable_normalized_path_mean (referencePathLaw ν T x₂)
        _ mc (fun q => pathWeight S b φ ε s T q.1 q.2) hw.2.2.2.1
        (fun ω => (mollifiedPartition S b φ ε s T ν x₂ ω).toReal)
        (((mollifiedPartition_measurable P S b φ ε s T ν).comp
          (measurable_const.prodMk measurable_id)).ennreal_toReal))
  have hH (X₁ ω) (h₂ : ω ∈ polymerDomain S b φ ε s T ν x₂) :
      H (X₁, ω) = ∫ X₂, initialSlopeContraction φ ε (E X₁) (E X₂)
        ∂polymerLaw S b φ ε s T ν x₂ ⟨ω, h₂⟩ := by
    have : IsProbabilityMeasure (polymerLaw S b φ ε s T ν x₂ ⟨ω, h₂⟩) :=
      (polymerLaw_probability_provider P S b φ ε s T ν x₂ ⟨ω, h₂⟩).2.2
    have hi : Integrable (fun X₂ => initialSlopeContraction φ ε (E X₁) (E X₂))
        (polymerLaw S b φ ε s T ν x₂ ⟨ω, h₂⟩) :=
      Integrable.of_bound (mc.comp measurable_prodMk_left).aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun X₂ => by simpa only [Real.norm_eq_abs] using
          (initialSlope_contraction_provider φ ε (E X₁) (E X₂)).2.2.2.1)
    exact (integral_polymerLaw P S b φ ε s T ν x₂ ⟨ω, h₂⟩ _ hi).symm
  have md : MeasurableSet {q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω |
      q.2 ∈ polymerDomain S b φ ε s T ν x₂ → A (q.1, x₂, q.2) = H q} := by
    have mdom : MeasurableSet {q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω |
        q.2 ∈ polymerDomain S b φ ε s T ν x₂} := (measurableSet_lt measurable_const
      ((mollifiedPartition_measurable P S b φ ε s T ν).comp
        (measurable_const.prodMk measurable_snd))).inter
      (measurableSet_lt ((mollifiedPartition_measurable P S b φ ε s T ν).comp
        (measurable_const.prodMk measurable_snd)) measurable_const)
    have ms := mdom.compl.union (measurableSet_eq_fun
      (mA.comp (f := fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => (q.1, x₂, q.2))
        (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))) mH)
    convert ms using 1
    ext q
    simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, Function.comp_apply, imp_iff_not_or]
  have ha := (Measure.ae_ae_comm (μ := referencePathLaw ν T x₁) (ν := P) md).mp
    (Filter.Eventually.of_forall fun X₁ => (hA X₁ x₂).mono fun ω hω h₂ =>
      (hω h₂).2.trans (hH X₁ ω h₂).symm)
  filter_upwards [ha, hC.2 x₁ x₂] with ω ha hc
  intro h₁ h₂
  have := (polymerLaw_probability_provider P S b φ ε s T ν x₁ ⟨ω, h₁⟩).2.2
  have := (polymerLaw_probability_provider P S b φ ε s T ν x₂ ⟨ω, h₂⟩).2.2
  have heq : (fun X₁ => A (X₁, x₂, ω)) =ᵐ[polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩]
      fun X₁ => ∫ X₂, initialSlopeContraction φ ε (E X₁) (E X₂)
        ∂polymerLaw S b φ ε s T ν x₂ ⟨ω, h₂⟩ :=
    (withDensity_absolutelyContinuous _ _).ae_le (ha.mono fun X₁ hx => (hx h₂).trans (hH X₁ ω h₂))
  have hi : Integrable (fun p => initialSlopeContraction φ ε (E p.1) (E p.2))
      ((polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩).prod
        (polymerLaw S b φ ε s T ν x₂ ⟨ω, h₂⟩)) :=
    Integrable.of_bound mc.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun p => by
      simpa only [Real.norm_eq_abs] using (initialSlope_contraction_provider φ ε (E p.1) (E p.2)).2.2.2.1)
  obtain ⟨hic, hec⟩ := hc.2.2 h₁ h₂
  have hir : Integrable (fun p : C(Icc (0 : ℝ) (T : ℝ), ℝ) × C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      φ.covariancePrimitive ε (E p.1))
      ((polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩).prod
        (polymerLaw S b φ ε s T ν x₂ ⟨ω, h₂⟩)) :=
    Integrable.of_bound ((φ.covariancePrimitive_properties_provider ε).2.1.continuous.measurable.comp
      (me.comp measurable_fst)).aestronglyMeasurable (1 / 2)
      (Filter.Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using
        (φ.covariancePrimitive_properties_provider ε).2.2.2.2.1 (E p.1))
  have hiA := hi.integral_prod_left.congr heq.symm
  have hir₁ : Integrable (fun X₁ => φ.covariancePrimitive ε (E X₁))
      (polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩) := by
    simpa only [integral_const, probReal_univ, one_smul] using hir.integral_prod_left
  refine ⟨hiA, hir₁, ?_⟩
  rw [integral_congr_ae heq, ← integral_prod _ hi]
  simp_rw [(initialSlope_contraction_provider φ ε _ _).2.2.1]
  rw [integral_add hir hic, integral_prod _ hir]
  simp only [integral_const, probReal_univ, one_smul]
  exact congrArg ((∫ X₁, φ.covariancePrimitive ε (E X₁)
    ∂polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩) + ·) hec.symm

/-- The contraction averaging holds on a spatial full-measure set for
 almost every environment, with absolute path integration and the
 same-start cancellation; [BI-3.3]. -/
theorem initialSlope_average_contraction_spatial {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw)
    (A : C(Icc (0 : ℝ) (T : ℝ), ℝ) × ℝ × Ω → ℝ) (mA : Measurable A)
    (M : ℝ) (bA : ∀ X x ω, |A (X, x, ω)| ≤ M)
    (hA : ∀ X₁ x, ∀ᵐ ω ∂P, ∀ hω : ω ∈ polymerDomain S b φ ε s T ν x,
      Integrable (fun X₂ => initialSlopeContraction φ ε (X₁ ⟨T, T.2, le_rfl⟩) (X₂ ⟨T, T.2, le_rfl⟩))
        (polymerLaw S b φ ε s T ν x ⟨ω, hω⟩) ∧
      A (X₁, x, ω) = ∫ X₂, initialSlopeContraction φ ε
        (X₁ ⟨T, T.2, le_rfl⟩) (X₂ ⟨T, T.2, le_rfl⟩)
        ∂polymerLaw S b φ ε s T ν x ⟨ω, hω⟩)
    (C : (ℝ × ℝ) × Ω → ℝ) (hC : IsTerminalCovariancePrimitiveVersion S b φ ε s T ν C)
    (x₁ : ℝ) :
    ∀ᵐ ω ∂P, ∀ h₁ : ω ∈ polymerDomain S b φ ε s T ν x₁,
      (∀ x, Integrable (fun X => A (X, x, ω)) (polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩)) ∧
      Integrable (fun X => φ.covariancePrimitive ε (X ⟨T, T.2, le_rfl⟩))
        (polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩) ∧
      (∀ᵐ x, (∫ X, A (X, x, ω) ∂polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩) =
        (∫ X, φ.covariancePrimitive ε (X ⟨T, T.2, le_rfl⟩)
          ∂polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩) + C ((x₁, x), ω)) ∧
      (∫ X, A (X, x₁, ω) ∂polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩) =
        ∫ X, φ.covariancePrimitive ε (X ⟨T, T.2, le_rfl⟩)
          ∂polymerLaw S b φ ε s T ν x₁ ⟨ω, h₁⟩ := by
  have : IsProbabilityMeasure (referencePathLaw ν T x₁) := by unfold referencePathLaw; infer_instance
  have hw := pathWeight_joint_provider P S b φ ε s T
  let z := fun ω => (mollifiedPartition S b φ ε s T ν x₁ ω).toReal
  have mz : Measurable z := ((mollifiedPartition_measurable P S b φ ε s T ν).comp
    (measurable_const.prodMk measurable_id)).ennreal_toReal
  let K := fun q : ℝ × Ω => (∫ X, pathWeight S b φ ε s T X q.2 * A (X, q.1, q.2)
    ∂referencePathLaw ν T x₁) / z q.2
  have mk : Measurable K :=
    (((hw.2.2.2.1.comp (f := fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × (ℝ × Ω) => (q.1, q.2.2))
      (measurable_fst.prodMk measurable_snd.snd)).mul mA).stronglyMeasurable.integral_prod_left'.measurable).div
      (mz.comp measurable_snd)
  let r := fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) => φ.covariancePrimitive ε (X ⟨T, T.2, le_rfl⟩)
  have mr : Measurable r := (φ.covariancePrimitive_properties_provider ε).2.1.continuous.measurable.comp
    (ContinuousMap.measurable_eval _)
  let J := fun ω => (∫ X, pathWeight S b φ ε s T X ω * r X ∂referencePathLaw ν T x₁) / z ω
  have mj : Measurable J := ((hw.2.2.2.1.mul (mr.comp measurable_fst)).stronglyMeasurable.integral_prod_left'.measurable).div mz
  have hk (x ω) (h : ω ∈ polymerDomain S b φ ε s T ν x₁) :
      Integrable (fun X => A (X, x, ω)) (polymerLaw S b φ ε s T ν x₁ ⟨ω, h⟩) ∧
      K (x, ω) = ∫ X, A (X, x, ω) ∂polymerLaw S b φ ε s T ν x₁ ⟨ω, h⟩ := by
    have : IsProbabilityMeasure (polymerLaw S b φ ε s T ν x₁ ⟨ω, h⟩) :=
      (polymerLaw_probability_provider P S b φ ε s T ν x₁ ⟨ω, h⟩).2.2
    have hi : Integrable (fun X => A (X, x, ω)) (polymerLaw S b φ ε s T ν x₁ ⟨ω, h⟩) :=
      Integrable.of_bound (mA.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))).aestronglyMeasurable M
        (Filter.Eventually.of_forall fun X => by simpa only [Real.norm_eq_abs] using bA X x ω)
    exact ⟨hi, (integral_polymerLaw P S b φ ε s T ν x₁ ⟨ω, h⟩ _ hi).symm⟩
  have hj (ω) (h : ω ∈ polymerDomain S b φ ε s T ν x₁) :
      Integrable r (polymerLaw S b φ ε s T ν x₁ ⟨ω, h⟩) ∧ J ω = ∫ X, r X ∂polymerLaw S b φ ε s T ν x₁ ⟨ω, h⟩ := by
    have : IsProbabilityMeasure (polymerLaw S b φ ε s T ν x₁ ⟨ω, h⟩) :=
      (polymerLaw_probability_provider P S b φ ε s T ν x₁ ⟨ω, h⟩).2.2
    have hi : Integrable r (polymerLaw S b φ ε s T ν x₁ ⟨ω, h⟩) :=
      Integrable.of_bound mr.aestronglyMeasurable (1 / 2) (Filter.Eventually.of_forall fun X => by
        simpa only [Real.norm_eq_abs] using (φ.covariancePrimitive_properties_provider ε).2.2.2.2.1 _)
    exact ⟨hi, (integral_polymerLaw P S b φ ε s T ν x₁ ⟨ω, h⟩ r hi).symm⟩
  have ha := initialSlope_average_contraction P S b φ ε s T ν A mA hA C hC x₁
  have he (x) : (fun ω => K (x, ω)) =ᵐ[P] fun ω => J ω + C ((x₁, x), ω) := by
    filter_upwards [ha x, hC.2 x₁ x] with ω hav hc
    rw [(hk x ω hc.1).2, (hj ω hc.1).2]
    exact (hav hc.1 hc.2.1).2.2
  have hspace := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := P)
    (measurableSet_eq_fun mk ((mj.comp measurable_snd).add
      (hC.1.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))))).mp
      (Filter.Eventually.of_forall he)
  filter_upwards [hspace, he x₁, terminalCovariancePrimitive_same_start S b φ ε s T ν C hC x₁] with ω hs hx hzero
  intro h₁
  refine ⟨fun x => (hk x ω h₁).1, (hj ω h₁).1, hs.mono (fun x hx => ?_), ?_⟩
  · rw [← (hk x ω h₁).2, ← (hj ω h₁).2]
    exact hx
  · rw [← (hk x₁ ω h₁).2, ← (hj ω h₁).2, hx, hzero, add_zero]

/-- At each fixed start the integrated initial-noise derivative reduces to
 the terminal term after the two cancellations, with absolute inner spatial
 and outer environment integration; [BI-3.3]. -/
theorem initialSlope_fixed_start_identity {Ω ι κ : Type*}
    [MeasurableSpace Ω] [Encodable ι] [Encodable κ]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (bW : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (b : HilbertBasis κ ℝ PolymerGaussianSpace)
    (ζ : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hζ : ∀ y, (ζ (GaussianAnalysis.orientedIntervalTest y) : Ω → ℝ) =ᵐ[P] fun ω => S.B ω y)
    (hζiso : GaussianAnalysis.IsIsonormalProcess P (fun h => (ζ h : Ω → ℝ)))
    (hindep : IndepFun (fun ω h => (ζ h : Ω → ℝ) ω) (fun ω h => S.W h ω) P)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw)
    (Z : Ω → PositiveProfile) (hZ : IsMollifiedPartitionC1Version S bW φ ε s T ν Z)
    (U : ℝ × Ω → ℝ) (hU : IsInitialSlopeInsertionVersion S bW φ ε s T ν U)
    (C : (ℝ × ℝ) × Ω → ℝ) (hC : IsTerminalCovariancePrimitiveVersion S bW φ ε s T ν C)
    (bC : ∀ x₁ x₂ ω, |C ((x₁, x₂), ω)| ≤ 1 / 2)
    (f : SpatialTestFunction) (F : ℝ → ℝ) (hF : GaussianAnalysis.is_bounded_c1 F) (x₁ : ℝ) :
    Integrable (fun ω => F (slopePairing f (Z ω)) * U (x₁, ω)) P ∧
    (∀ ω, Integrable (fun x => deriv f.1 x * C ((x₁, x), ω))) ∧
    Integrable (fun ω => deriv F (slopePairing f (Z ω)) * (∫ x, deriv f.1 x * C ((x₁, x), ω))) P ∧
    (∫ ω, F (slopePairing f (Z ω)) * U (x₁, ω) ∂P) =
      -(∫ ω, deriv F (slopePairing f (Z ω)) * (∫ x, deriv f.1 x * C ((x₁, x), ω)) ∂P) := by
  let ρ := referencePathLaw ν T x₁
  have : IsProbabilityMeasure ρ := by unfold ρ referencePathLaw; infer_instance
  -- Freeze the first path and apply the initial-noise directional IBP.
  obtain ⟨M, Z', A, mZ', mA, bA, hz', ha, _, hiL, hiR, he⟩ :=
    exists_initial_directional_ibp P S bW b ζ hζ hζiso hindep φ ε hε s T hT ν f F hF x₁
  dsimp only at hiL hiR he
  have hZZ : Z' =ᵐ[P] Z := positive_profile_versions_ae_eq P Z' Z mZ' hZ.1 (fun x => by
    filter_upwards [hz' x, hZ.2.2 x] with ω h₁ h₂
    exact h₁.2.trans h₂.2.symm)
  let y := fun ω => slopePairing f (Z' ω)
  let g := polymerInsertionDirection φ ε s T .initialSlope
  let c := fun X₁ X₂ => polymerShiftCoefficient φ ε s T (g X₁) X₂
  let L := fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
    mollifiedSlope φ ε (S.B z.2) (z.1 ⟨T, T.2, le_rfl⟩) *
      (F (y z.2) * pathWeight S bW φ ε s T z.1 z.2 / (mollifiedPartition S bW φ ε s T ν x₁ z.2).toReal)
  let G := fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
    deriv F (y z.2) * (-(∫ x, deriv f.1 x * A (z.1, x, z.2))) +
      F (y z.2) * (c z.1 z.1 - A (z.1, x₁, z.2))
  let R := fun z : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => G z *
    (pathWeight S bW φ ε s T z.1 z.2 / (mollifiedPartition S bW φ ε s T ν x₁ z.2).toReal)
  change Integrable L (ρ.prod P) at hiL
  change Integrable R (ρ.prod P) at hiR
  change (∫ z, L z ∂ρ.prod P) = ∫ z, R z ∂ρ.prod P at he
  have hw := pathWeight_joint_provider P S bW φ ε s T
  have hca : ∀ X₁ x, ∀ᵐ ω ∂P, ∀ hω : ω ∈ polymerDomain S bW φ ε s T ν x,
      Integrable (fun X₂ => initialSlopeContraction φ ε (X₁ ⟨T, T.2, le_rfl⟩) (X₂ ⟨T, T.2, le_rfl⟩))
        (polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩) ∧
      A (X₁, x, ω) = ∫ X₂, initialSlopeContraction φ ε
        (X₁ ⟨T, T.2, le_rfl⟩) (X₂ ⟨T, T.2, le_rfl⟩)
        ∂polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩ := by
    intro X₁ x
    filter_upwards [ha X₁ x] with ω hω
    intro hd
    simpa only [initialSlope_shiftCoefficient_provider] using hω hd
  -- Replica averaging separates the constant endpoint mean and terminal term.
  have hmeans := initialSlope_average_contraction_spatial P S bW φ ε s T ν A mA M bA hca C hC x₁
  -- The left side is the guarded signed initial insertion.
  have hleft : (fun ω => ∫ X, L (X, ω) ∂ρ) =ᵐ[P] fun ω => F (y ω) * U (x₁, ω) := by
    filter_upwards [hU.2 x₁] with ω hu
    obtain ⟨hi, heU⟩ := hu.2 hu.1
    have hn := integral_withDensity_normalized ρ (fun X => pathWeight S bW φ ε s T X ω)
      (fun X => mollifiedSlope φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩))
      hw.2.2.2.1.of_uncurry_right (fun X => (hw.2.2.2.2 X ω).2.1.le) _ hu.1.1 hu.1.2 hi
    rw [heU]
    have hnp : initialSlopeInsertion S bW φ ε s T ν x₁ ⟨⟨ω, hu.1⟩, hi⟩ =
        (∫ X, pathWeight S bW φ ε s T X ω * mollifiedSlope φ ε (S.B ω) (X ⟨T, T.2, le_rfl⟩) ∂ρ) /
          (mollifiedPartition S bW φ ε s T ν x₁ ω).toReal := hn.2
    rw [hnp, ← integral_div, ← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun X => by dsimp only [L]; ring
  -- Normalize the derivative, cancel same-start replicas, and remove the constant against f′.
  have hright : (fun ω => ∫ X, R (X, ω) ∂ρ) =ᵐ[P]
      fun ω => -(deriv F (y ω) * (∫ x, deriv f.1 x * C ((x₁, x), ω))) := by
    filter_upwards [hz' x₁, hiR.prod_left_ae, hmeans] with ω hz hri hm
    let μ := polymerLaw S bW φ ε s T ν x₁ ⟨ω, hz.1⟩
    have : IsProbabilityMeasure μ := (polymerLaw_probability_provider P S bW φ ε s T ν x₁ ⟨ω, hz.1⟩).2.2
    have md : Measurable (fun X => ENNReal.ofReal (pathWeight S bW φ ε s T X ω) /
        mollifiedPartition S bW φ ε s T ν x₁ ω) := hw.2.2.2.1.of_uncurry_right.ennreal_ofReal.div_const _
    have hd : ∀ᵐ X ∂ρ, ENNReal.ofReal (pathWeight S bW φ ε s T X ω) /
        mollifiedPartition S bW φ ε s T ν x₁ ω < ⊤ := Filter.Eventually.of_forall fun _ =>
      ENNReal.div_lt_top ENNReal.ofReal_ne_top hz.1.1.ne'
    have hiG : Integrable (fun X => G (X, ω)) μ := by
      apply (integrable_withDensity_iff_integrable_smul' md hd).mpr
      apply hri.congr
      filter_upwards with X
      simp only [ENNReal.toReal_div, ENNReal.toReal_ofReal (hw.2.2.2.2 X ω).2.1.le, smul_eq_mul]
      change G (X, ω) * (_ / _) = (_ / _) * G (X, ω)
      exact mul_comm _ _
    have hn := integral_withDensity_normalized ρ (fun X => pathWeight S bW φ ε s T X ω)
      (fun X => G (X, ω)) hw.2.2.2.1.of_uncurry_right
      (fun X => (hw.2.2.2.2 X ω).2.1.le) _ hz.1.1 hz.1.2 hiG
    have heR : (∫ X, R (X, ω) ∂ρ) = ∫ X, G (X, ω) ∂μ := by
      have hnp : (∫ X, G (X, ω) ∂μ) =
          (∫ X, pathWeight S bW φ ε s T X ω * G (X, ω) ∂ρ) /
            (mollifiedPartition S bW φ ε s T ν x₁ ω).toReal := hn.2
      rw [hnp, ← integral_div]
      exact integral_congr_ae (Filter.Eventually.of_forall fun X => by dsimp only [R]; ring)
    rw [heR]
    let r := fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) => φ.covariancePrimitive ε (X ⟨T, T.2, le_rfl⟩)
    have mr : Measurable r := (φ.covariancePrimitive_properties_provider ε).2.1.continuous.measurable.comp
      (ContinuousMap.measurable_eval _)
    have hir : Integrable r μ := Integrable.of_bound mr.aestronglyMeasurable (1 / 2)
      (Filter.Eventually.of_forall fun X => by simpa only [Real.norm_eq_abs] using
        (φ.covariancePrimitive_properties_provider ε).2.2.2.2.1 _)
    have hiA : Integrable (fun X => A (X, x₁, ω)) μ := Integrable.of_bound
      (mA.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun X => by simpa only [Real.norm_eq_abs] using bA X x₁ ω)
    have hnorm : (∫ X, r X - A (X, x₁, ω) ∂μ) = 0 := by
      rw [integral_sub hir hiA, (hm hz.1).2.2.2, sub_self]
    have hc (X) : c X X = r X :=
      (initialSlope_shiftCoefficient_provider φ ε s T X X).trans
        (initialSlope_contraction_provider φ ε (X ⟨T, T.2, le_rfl⟩) (X ⟨T, T.2, le_rfl⟩)).2.2.2.2.1
    have hG : (fun X => G (X, ω)) = (fun X => deriv F (y ω) * (-(∫ x, deriv f.1 x * A (X, x, ω))) +
        F (y ω) * (r X - A (X, x₁, ω))) := funext fun X => by dsimp only [G]; rw [hc]
    rw [hG]
    obtain ⟨_, _, _, _, _, _, hh⟩ := initialSlope_chain_cancellation μ f (initialSlope_constant_endpoint_term_provider φ ε f 0).2.1
      (fun q => A (q.1, q.2, ω)) (mA.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
      M (fun X x => bA X x ω) r hir (fun x => C ((x₁, x), ω))
      (hC.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const))
      (fun x => bC x₁ x ω) x₁ (deriv F (y ω)) (F (y ω)) (hm hz.1).2.2.1 hnorm
    simpa only [neg_mul] using hh
  have hil := hiL.integral_prod_right.congr hleft
  have hir : Integrable (fun ω => deriv F (y ω) * (∫ x, deriv f.1 x * C ((x₁, x), ω))) P := by
    apply (hiR.integral_prod_right.congr hright).neg.congr
    filter_upwards with ω
    change - -(deriv F (y ω) * (∫ x, deriv f.1 x * C ((x₁, x), ω))) = _
    exact neg_neg _
  have hf : Integrable (deriv f.1) := (f.2.1.continuous_deriv (by simp)).integrable_of_hasCompactSupport f.2.2.deriv
  refine ⟨hil.congr (hZZ.mono fun ω hω => by dsimp only [y]; rw [hω]), fun ω =>
    hf.mul_bdd (hC.1.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using bC x₁ x ω),
    hir.congr (hZZ.mono fun ω hω => by dsimp only [y]; rw [hω]), ?_⟩
  have hleftE := (integral_prod_symm _ hiL).trans (integral_congr_ae hleft)
  have hrightE := (integral_prod_symm _ hiR).trans (integral_congr_ae hright)
  rw [integral_neg] at hrightE
  have hfinal := hleftE.symm.trans (he.trans hrightE)
  calc
    _ = ∫ ω, F (y ω) * U (x₁, ω) ∂P := integral_congr_ae (hZZ.mono fun ω hω => by dsimp only [y]; rw [hω])
    _ = _ := hfinal.trans (congrArg Neg.neg (integral_congr_ae (hZZ.mono fun ω hω => by dsimp only [y]; rw [hω])))

/-- The matched finite-scale initial-slope identity of [BI-3.3]. `Z` is
the positive C¹ partition version, `U(x,ω) = ⟨uε(X_T)⟩_x` and
`C((x₁,x₂),ω) = ⟨rε(X²_T-X¹_T)⟩_(x₁,x₂)` are jointly measurable versions.
They are produced from the standing setting, before choosing `f,F`, and
identified a.e. for every fixed start or pair of starts. All path, spatial
and environment integrals needed for the identity and Fubini are absolute.
K7b adds this identity to K5's forcing identity, using the same scale and
the same terminal orientation to cancel the terminal two-replica terms. -/
theorem exists_initialSlope_identity_provider {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw) :
    ∃ (Z : Ω → PositiveProfile) (U : ℝ × Ω → ℝ) (C : (ℝ × ℝ) × Ω → ℝ),
      IsMollifiedPartitionC1Version S b φ ε s T ν Z ∧
      IsInitialSlopeInsertionVersion S b φ ε s T ν U ∧
      IsTerminalCovariancePrimitiveVersion S b φ ε s T ν C ∧
      (∀ x₁ x₂ ω, |C ((x₁, x₂), ω)| ≤ 1 / 2) ∧
      ∀ f : SpatialTestFunction,
        (∀ ω, Integrable (fun x => deriv f.1 x * Real.log ((Z ω).1 x))) ∧
        Integrable (fun q : ℝ × Ω => f.1 q.1 * U q) ((volume : Measure ℝ).prod P) ∧
        (∀ᵐ ω ∂P, Integrable (fun x => f.1 x * U (x, ω))) ∧
        ∀ (F : ℝ → ℝ), GaussianAnalysis.is_bounded_c1 F →
          Integrable (fun ω => F (slopePairing f (Z ω)) *
            (∫ x, f.1 x * U (x, ω))) P ∧
          (∀ x₁ x₂, Integrable (fun ω => deriv F (slopePairing f (Z ω)) *
            C ((x₁, x₂), ω)) P) ∧
          Integrable (fun q : (ℝ × ℝ) × Ω => f.1 q.1.1 * deriv f.1 q.1.2 *
            (deriv F (slopePairing f (Z q.2)) * C q))
            (((volume : Measure ℝ).prod volume).prod P) ∧
          Integrable (fun p : ℝ × ℝ => f.1 p.1 * deriv f.1 p.2 *
            (∫ ω, deriv F (slopePairing f (Z ω)) * C (p, ω) ∂P))
            ((volume : Measure ℝ).prod volume) ∧
          (∫ ω, F (slopePairing f (Z ω)) * (∫ x, f.1 x * U (x, ω)) ∂P) =
            -(∫ p : ℝ × ℝ, f.1 p.1 * deriv f.1 p.2 *
              (∫ ω, deriv F (slopePairing f (Z ω)) * C (p, ω) ∂P)
              ∂(volume : Measure ℝ).prod volume) := by
  -- Choose the three process versions before the spatial and scalar tests.
  obtain ⟨Z, mZ, hreg, hz⟩ := exists_mollifiedPartition_c1_provider P S b φ ε hε s T hT ν
  have hZ : IsMollifiedPartitionC1Version S b φ ε s T ν Z :=
    ⟨mZ, hreg, fun x => (hz x).mono fun ω hω => ⟨hω.1, (hω.2 hω.1).2.1⟩⟩
  obtain ⟨U, hU⟩ := exists_initialSlope_insertion_version P S b φ ε hε s T hT ν
  obtain ⟨C, hC, bC⟩ := exists_terminalCovariancePrimitive_version P S b φ ε hε s T hT ν
  obtain ⟨ζ, hζ, _⟩ := exists_brownian_interval_realization_provider P S
  let _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by norm_num⟩
  obtain ⟨κ, hκ, ⟨bb⟩⟩ := GaussianAnalysis.exists_countable_hilbertBasis (H := PolymerGaussianSpace)
  let _ : Countable κ := hκ
  let _ : Encodable κ := Encodable.ofCountable κ
  refine ⟨Z, U, C, hZ, hU, hC, bC, fun f => ?_⟩
  have hiU := initialSlope_version_spatial_integrable P S b φ ε hε s T hT ν U hU f
  refine ⟨fun ω => slopePairing_integrable_provider f (Z ω), hiU, hiU.prod_left_ae, fun F hF => ?_⟩
  have my := measurable_slopePairing_version f Z mZ
  obtain ⟨B, hB⟩ := hF.2
  have mF := hF.1.continuous.measurable.comp my
  have md := (hF.1.continuous_deriv le_rfl).measurable.comp my
  have hiV : Integrable (fun q : ℝ × Ω => F (slopePairing f (Z q.2)) * (f.1 q.1 * U q)) (volume.prod P) :=
    hiU.bdd_mul (mF.comp measurable_snd).aestronglyMeasurable (Filter.Eventually.of_forall fun q => (hB _).1)
  have hiL := hiU.integral_prod_right.bdd_mul mF.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => (hB _).1)
  obtain ⟨hiC, hiR, hiOuter⟩ := bounded_terminal_integrability P Z mZ C hC.1 bC f F hF
  refine ⟨hiL, hiC, hiR, hiOuter, ?_⟩
  have hfixed (x₁ : ℝ) := initialSlope_fixed_start_identity P S b bb ζ hζ.2.1 hζ.2.2.1 hζ.2.2.2.2
    φ ε hε s T hT ν Z hZ U hU C hC bC f F hF x₁ |>.2.2.2
  -- The bounded terminal mean justifies spatial-environment Fubini.
  have hswap (x₁ : ℝ) :
      (∫ ω, deriv F (slopePairing f (Z ω)) * (∫ x, deriv f.1 x * C ((x₁, x), ω)) ∂P) =
        ∫ x, deriv f.1 x * (∫ ω, deriv F (slopePairing f (Z ω)) * C ((x₁, x), ω) ∂P) := by
    have hf : Integrable (deriv f.1) := (f.2.1.continuous_deriv (by simp)).integrable_of_hasCompactSupport f.2.2.deriv
    have mg : Measurable (fun q : ℝ × Ω => deriv F (slopePairing f (Z q.2)) * C ((x₁, q.1), q.2)) :=
      (md.comp measurable_snd).mul (hC.1.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
    have hb (q : ℝ × Ω) : ‖deriv F (slopePairing f (Z q.2)) * C ((x₁, q.1), q.2)‖ ≤ B * (1 / 2) := by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using (hB _).2) (bC x₁ q.1 q.2)
        (abs_nonneg _) ((norm_nonneg (deriv F 0)).trans (hB 0).2)
    have hib := (hf.mul_prod (integrable_const (1 : ℝ) : Integrable (fun _ : Ω => (1 : ℝ)) P)).mul_bdd
      mg.aestronglyMeasurable (Filter.Eventually.of_forall hb)
    have hi : Integrable (fun q : ℝ × Ω => deriv f.1 q.1 * (deriv F (slopePairing f (Z q.2)) * C ((x₁, q.1), q.2)))
        (volume.prod P) := by simpa only [mul_one] using hib
    have heω (ω) : deriv F (slopePairing f (Z ω)) * (∫ x, deriv f.1 x * C ((x₁, x), ω)) =
        ∫ x, deriv f.1 x * (deriv F (slopePairing f (Z ω)) * C ((x₁, x), ω)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by ring
    simp_rw [heω]
    rw [← integral_prod_symm _ hi, integral_prod _ hi]
    simp only [integral_const_mul]
  -- Integrate the fixed-start identity against the first spatial test.
  have hp (x₁ : ℝ) : f.1 x₁ * (∫ ω, F (slopePairing f (Z ω)) * U (x₁, ω) ∂P) =
      -(∫ x₂, f.1 x₁ * deriv f.1 x₂ * (∫ ω, deriv F (slopePairing f (Z ω)) * C ((x₁, x₂), ω) ∂P)) := by
    rw [hfixed x₁, hswap x₁, mul_neg, ← integral_const_mul]
    apply congrArg Neg.neg
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x₂ => by ring
  calc
    _ = ∫ ω, (∫ x, F (slopePairing f (Z ω)) * (f.1 x * U (x, ω))) ∂P := by simp only [integral_const_mul]
    _ = ∫ x, ∫ ω, F (slopePairing f (Z ω)) * (f.1 x * U (x, ω)) ∂P := (integral_integral_swap hiV).symm
    _ = ∫ x, f.1 x * (∫ ω, F (slopePairing f (Z ω)) * U (x, ω) ∂P) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => by ring
    _ = _ := by simp_rw [hp]; rw [integral_neg, ← integral_prod _ hiOuter]

end KPZInvariance
