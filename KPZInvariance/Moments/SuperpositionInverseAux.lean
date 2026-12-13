module

public import KPZInvariance.Mollified.HeightMeasurable
public import KPZInvariance.Moments.BridgeInverse
public import KPZInvariance.Mollified.PathKernels
public import Mathlib.Probability.Moments.IntegrableExpMul

@[expose] public section

/-! Endpoint measurability and the supporting-line form of Jensen for [BI-4.3]. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance.SuperpositionInverseAux

/-- Multiplication by the initial exponential separates inverse powers, as
used in the independence step of [BI-4.3]. -/
theorem inverse_mul_exp (a h p : ℝ) (ha : 0 ≤ a) :
    (a * Real.exp h) ^ (-p) = a ^ (-p) * Real.exp (-p * h) := by
  rw [Real.mul_rpow ha (Real.exp_pos h).le, ← Real.exp_mul, mul_comm h]

/-- The tangent-line inequality for a negative real power on the positive
half-line; the convexity calculation behind Jensen in [BI-4.3]. -/
theorem inverse_tangent (a m p : ℝ) (ha : 0 < a) (hm : 0 < m) (hp : 0 < p) :
    m ^ (-p) * (1 + (-p) * (a / m - 1)) ≤ a ^ (-p) := by
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha hm)
  have hmul := mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr hp.le)
  have he := Real.add_one_le_exp ((-p) * Real.log (a / m))
  have ht : 1 + (-p) * (a / m - 1) ≤ Real.exp ((-p) * Real.log (a / m)) := by
    linarith only [hmul, he]
  have hr : m ^ (-p) * Real.exp ((-p) * Real.log (a / m)) = a ^ (-p) := by
    rw [mul_comm (-p), ← Real.rpow_def_of_pos (div_pos ha hm),
      ← Real.mul_rpow hm.le (div_pos ha hm).le, mul_div_cancel₀ _ hm.ne']
  exact (mul_le_mul_of_nonneg_left ht (Real.rpow_nonneg hm.le _)).trans_eq hr

/-- Jensen for an inverse real power under a probability measure, with
positive sections and both integrability conditions explicit; [BI-4.3]. -/
theorem inverse_jensen {A : Type*} [MeasurableSpace A] (μ : Measure A)
    [IsProbabilityMeasure μ] (f : A → ℝ) (p : ℝ) (hp : 0 < p)
    (hf : Integrable f μ) (hpos : ∀ᵐ a ∂μ, 0 < f a)
    (hm : 0 < ∫ a, f a ∂μ) (hi : Integrable (fun a => f a ^ (-p)) μ) :
    (∫ a, f a ∂μ) ^ (-p) ≤ ∫ a, f a ^ (-p) ∂μ := by
  let m := ∫ a, f a ∂μ
  have hl : Integrable (fun a => m ^ (-p) * (1 + (-p) * (f a / m - 1))) μ :=
    ((integrable_const 1).add (((hf.div_const m).sub (integrable_const 1)).const_mul (-p))).const_mul _
  have ht := integral_mono_ae hl hi (hpos.mono (fun a ha => inverse_tangent (f a) m p ha hm hp))
  have hlin : Integrable (fun a => (-p) * (f a / m - 1)) μ :=
    (((hf.div_const m).sub (integrable_const 1)).const_mul (-p))
  have he : (∫ a, m ^ (-p) * (1 + (-p) * (f a / m - 1)) ∂μ) = m ^ (-p) := by
    rw [integral_const_mul, integral_add (integrable_const 1)
      hlin, integral_const_mul,
      integral_sub (hf.div_const m) (integrable_const 1), integral_div]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    change m ^ (-p) * (1 + (-p) * (m / m - 1)) = _
    rw [div_self hm.ne', sub_self, mul_zero, add_zero, mul_one]
  exact he ▸ ht

/-- Initial exponential factors are measurable functions of the Brownian path; [BI-4.3]. -/
theorem initial_exp_measurable
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (p y : ℝ) :
    Measurable (fun B : C(ℝ, ℝ) => Real.exp (-p * mollifiedHeight φ ε B y)) := by
  have hmap : Measurable (fun B : C(ℝ, ℝ) => (B, y)) :=
    measurable_id.prodMk measurable_const
  exact (((mollifiedHeight_joint_measurable φ ε).comp hmap).const_mul (-p)).exp

/-- Independence gives integrable path weights and their Gaussian endpoint bound; [BI-4.3]. -/
theorem pathWeight_initial_moment {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    Integrable (fun ω => pathWeight S b φ ε s T X ω) P ∧
    (∫ ω, pathWeight S b φ ε s T X ω ∂P) ≤
      Real.exp (|X ⟨T, T.2, le_rfl⟩| / 2) := by
  let y := X ⟨T, T.2, le_rfl⟩
  let k := pathKernel φ ε s T X
  have hw : Integrable (GaussianAnalysis.wickExp S.W k) P ∧
      (∫ ω, GaussianAnalysis.wickExp S.W k ω ∂P) = 1 := by
    simpa only [Real.rpow_one, one_pow, sub_self, zero_mul, zero_div, Real.exp_zero] using
      GaussianAnalysis.integral_wickExp_rpow_provider P S.W S.white_noise k 1
  have hg := mollifiedHeight_exponential_moment_provider P S φ ε 1 y
  have hind : IndepFun (GaussianAnalysis.wickExp S.W k)
      (fun ω => Real.exp (mollifiedHeight φ ε (S.B ω) y)) P := by
    have h := S.independent.symm.comp
      (show Measurable (fun w : (Lp ℝ 2 (volume : Measure (ℝ × ℝ))) → ℝ =>
        Real.exp (w k - ‖k‖ ^ 2 / 2)) from
          ((measurable_pi_apply k).sub_const _).exp)
      (initial_exp_measurable φ ε (-1) y)
    change IndepFun (fun ω => Real.exp (S.W k ω - ‖k‖ ^ 2 / 2)) _ P
    simpa only [neg_neg, one_mul, Function.comp_def] using h
  have hi := hind.integrable_mul hw.1 (by simpa only [one_mul] using hg.1)
  have heq : (fun ω => pathWeight S b φ ε s T X ω) =ᵐ[P]
      (fun ω => GaussianAnalysis.wickExp S.W k ω *
        Real.exp (mollifiedHeight φ ε (S.B ω) y)) :=
    (path_pairing_eq_ae_provider P S b φ ε s T X).2.2.mul (Filter.EventuallyEq.rfl)
  refine ⟨hi.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq, hind.integral_fun_mul_eq_mul_integral hw.1.aestronglyMeasurable
    (by simpa only [one_mul] using hg.1.aestronglyMeasurable), hw.2, one_mul]
  simpa only [one_pow, one_mul] using hg.2.2

/-- Gaussian endpoint integrability and Fubini give integrable quenched path sections; [BI-4.3]. -/
theorem pathWeight_integrable_ae {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) (x : ℝ) :
    ∀ᵐ ω ∂P, Integrable (fun X => pathWeight S b φ ε s T X ω)
      (referencePathLaw ν T x) := by
  let μ := referencePathLaw ν T x
  have : IsProbabilityMeasure μ := by
    dsimp only [μ, referencePathLaw]
    infer_instance
  have hm := (pathWeight_joint_provider P S b φ ε s T).2.2.2.1
  have hpos := (pathWeight_joint_provider P S b φ ε s T).2.2.2.2
  have hgi : Integrable (fun y : ℝ => Real.exp (|y| / 2)) (gaussianReal x T) := by
    simpa only [div_mul_eq_mul_div, one_mul] using
      (integrable_exp_mul_abs
        (integrable_exp_mul_gaussianReal (μ := x) (v := T) (1 / 2))
        (integrable_exp_mul_gaussianReal (μ := x) (v := T) (-(1 / 2))))
  have hl : HasLaw (fun w : C(ℝ≥0, ℝ) => x + w T) (gaussianReal x T)
      (ν.1 : Measure C(ℝ≥0, ℝ)) := by
    simpa only [zero_add] using gaussianReal_const_add (ν.2.hasLaw_eval T) x
  have he : Integrable (fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
      Real.exp (|X ⟨T, T.2, le_rfl⟩| / 2)) μ := by
    apply (integrable_map_measure
      (show AEStronglyMeasurable (fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
        Real.exp (|X ⟨T, T.2, le_rfl⟩| / 2)) (μ) from
          (show Continuous (fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
            Real.exp (|X ⟨T, T.2, le_rfl⟩| / 2)) from by fun_prop).measurable.aestronglyMeasurable)
      (PathLaws.measurable_segment T x).aemeasurable).2
    exact hl.integrable_comp hgi
  have hj : Integrable (fun a : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      pathWeight S b φ ε s T a.1 a.2) (μ.prod P) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    refine ⟨ae_of_all _ fun X => (pathWeight_initial_moment P S b φ ε s T X).1, ?_⟩
    apply he.mono' hm.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards [] with X
    simp_rw [Real.norm_eq_abs, abs_of_pos (hpos X _).2.1]
    rw [abs_of_nonneg (integral_nonneg (fun ω => (hpos X ω).2.1.le))]
    exact (pathWeight_initial_moment P S b φ ε s T X).2
  exact hj.prod_left_ae


/-- Integrating the jointly measurable full weight over Brownian segments gives
joint measurability in the start and environment; [BI-4.3]. -/
theorem mollifiedPartition_joint_measurable {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι] (P : Measure Ω)
    [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (b : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (ν : StandardWienerLaw) :
    Measurable (fun a : ℝ × Ω => mollifiedPartition S b φ ε s T ν a.1 a.2) := by
  have hm := (pathWeight_joint_provider P S b φ ε s T).2.2.2.1
  have hs : Measurable (fun a : ℝ × C(ℝ≥0, ℝ) => PathLaws.brownianSegment T a.1 a.2) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    exact measurable_fst.add ((ContinuousMap.measurable_eval
      (⟨q.1, q.2.1⟩ : ℝ≥0)).comp measurable_snd)
  have ht : Measurable (fun a : (ℝ × Ω) × C(ℝ≥0, ℝ) =>
      (PathLaws.brownianSegment T a.1.1 a.2, a.1.2)) :=
    (hs.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd
  have hf := (hm.comp ht).ennreal_ofReal
  have he (a : ℝ × Ω) : mollifiedPartition S b φ ε s T ν a.1 a.2 =
      ∫⁻ w, ENNReal.ofReal (pathWeight S b φ ε s T
        (PathLaws.brownianSegment T a.1 w) a.2) ∂(ν.1 : Measure _) := by
    unfold mollifiedPartition referencePathLaw
    have hmap : Measurable (fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) => (X, a.2)) :=
      measurable_id.prodMk measurable_const
    exact lintegral_map (hm.comp hmap).ennreal_ofReal (PathLaws.measurable_segment T a.1)
  simp_rw [he]
  exact hf.lintegral_prod_right

end KPZInvariance.SuperpositionInverseAux
