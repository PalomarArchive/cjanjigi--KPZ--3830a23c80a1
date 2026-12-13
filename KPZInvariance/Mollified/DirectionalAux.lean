module

public import KPZInvariance.Frozen.BI.K4Directional.PolymerGaussianSpace
public import KPZInvariance.Frozen.BI.K4Directional.PolymerGaussianProcess
public import KPZInvariance.Frozen.BI.K4Directional.PolymerLogKernel
public import KPZInvariance.Frozen.BI.K4Directional.PolymerShiftCoefficient
public import KPZInvariance.Frozen.BI.K4Directional.PolymerNoise
public import KPZInvariance.Frozen.BI.K4Directional.PolymerInsertionDirection
public import KPZInvariance.Frozen.BI.K4Directional.ShiftedPathWeight
public import KPZInvariance.Frozen.BI.K4Directional.ShiftedPathPartition
public import KPZInvariance.Frozen.BI.K4Directional.ShiftedPathDomain
public import KPZInvariance.Frozen.BI.K4Directional.ResidualPathWeight
public import KPZInvariance.Frozen.BI.K4Directional.ResidualPositiveStarts
public import KPZInvariance.Frozen.BI.K4Directional.ResidualPolymerGoodSet
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import KPZInvariance.Mollified.Regularity
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Tactic
public import GaussianAnalysis.Isonormal.JointRepresentative
public import GaussianAnalysis.IntegrationByParts.Directional

/-! Dominated exponential differentiation for [BI-5.2]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal ENNReal

namespace KPZInvariance

/-- A bounded measurable exponent admits an integrable exponential majorant;
this is the domination step in [BI-5.2]. -/
theorem integrable_bounded_exponential {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (L c : X → ℝ) (hL : Integrable L μ)
    (hc : Measurable c) (M : ℝ) (hM : ∀ x, |c x| ≤ M) (a : ℝ) :
    Integrable (fun x => L x * Real.exp (a * c x)) μ := by
  apply (hL.norm.const_mul (Real.exp (|a| * M))).mono'
    (hL.aestronglyMeasurable.mul ((measurable_const.mul hc).exp.aestronglyMeasurable))
  filter_upwards with x
  simp only [Pi.mul_apply, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    ‖L x‖ * Real.exp (a * c x) ≤ ‖L x‖ * Real.exp (|a| * M) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Real.exp_le_exp.mpr
      exact (le_abs_self (a * c x)).trans
        ((abs_mul a (c x)) ▸ mul_le_mul_of_nonneg_left (hM x) (abs_nonneg a))
    _ = Real.exp (|a| * M) * ‖L x‖ := mul_comm _ _

/-- Bounded insertions in an exponential mixture have continuous integrals;
local domination supplies the continuity step of [BI-5.2]. -/
theorem continuous_integral_bounded_exponential {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (L c : X → ℝ) (hL : Integrable L μ)
    (hc : Measurable c) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ x, |c x| ≤ M) :
    Continuous (fun a : ℝ => ∫ x, L x * Real.exp (a * c x) ∂μ) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply continuousAt_of_dominated
    (bound := fun x => Real.exp ((|a| + 1) * M) * ‖L x‖)
  · exact Eventually.of_forall fun b =>
      (integrable_bounded_exponential μ L c hL hc M hM b).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds a zero_lt_one] with b hb
    filter_upwards with x
    simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hb' : |b| ≤ |a| + 1 := by
      have ht := norm_add_le (b - a) a
      rw [sub_add_cancel] at ht
      have hd : ‖b - a‖ < 1 := hb
      simpa only [Real.norm_eq_abs] using (ht.trans (by linarith only [hd] : ‖b - a‖ + ‖a‖ ≤ ‖a‖ + 1))
    have he' : b * c x ≤ (|a| + 1) * M :=
      ((le_abs_self _).trans ((abs_mul b (c x)) ▸
        mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _))).trans
        (mul_le_mul_of_nonneg_right hb' hM0)
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he') (abs_nonneg (L x))).trans_eq
      (mul_comm _ _)
  · exact hL.norm.const_mul _
  · exact Eventually.of_forall fun x => by fun_prop

/-- Dominated differentiation inserts the bounded coefficient, and the inserted
integral is continuous; these are the partition calculus steps of [BI-5.2]. -/
theorem bounded_exponential_c1 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (L c : X → ℝ) (hL : Integrable L μ)
    (hc : Measurable c) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ x, |c x| ≤ M) :
    ContDiff ℝ 1 (fun a : ℝ => ∫ x, L x * Real.exp (a * c x) ∂μ) ∧
    ∀ a : ℝ, HasDerivAt (fun b => ∫ x, L x * Real.exp (b * c x) ∂μ)
      (∫ x, c x * (L x * Real.exp (a * c x)) ∂μ) a := by
  have hcL : Integrable (fun x => c x * L x) μ :=
    hL.bdd_mul hc.aestronglyMeasurable (Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hM x)
  have hd (a : ℝ) : HasDerivAt (fun b => ∫ x, L x * Real.exp (b * c x) ∂μ)
      (∫ x, c x * (L x * Real.exp (a * c x)) ∂μ) a := by
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (F := fun b x => L x * Real.exp (b * c x))
      (F' := fun b x => c x * (L x * Real.exp (b * c x)))
      (bound := fun x => (M * Real.exp ((|a| + 1) * M)) * ‖L x‖)
      (Metric.ball_mem_nhds a zero_lt_one)
      (Eventually.of_forall fun b =>
        (integrable_bounded_exponential μ L c hL hc M hM b).aestronglyMeasurable)
      (integrable_bounded_exponential μ L c hL hc M hM a)
      (hc.aestronglyMeasurable.mul
        (integrable_bounded_exponential μ L c hL hc M hM a).aestronglyMeasurable)
      ?_ (hL.norm.const_mul _) ?_
    · exact h.2
    · filter_upwards with x
      intro b hb
      have hb' : |b| ≤ |a| + 1 := by
        have ht := norm_add_le (b - a) a
        rw [sub_add_cancel] at ht
        have he : ‖b - a‖ < 1 := hb
        simpa only [Real.norm_eq_abs] using ht.trans (by linarith only [he] : ‖b - a‖ + ‖a‖ ≤ ‖a‖ + 1)
      have he : b * c x ≤ (|a| + 1) * M :=
        ((le_abs_self _).trans ((abs_mul b (c x)) ▸
          mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _))).trans
          (mul_le_mul_of_nonneg_right hb' hM0)
      simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      calc
        |c x| * (|L x| * Real.exp (b * c x)) ≤
            M * (|L x| * Real.exp ((|a| + 1) * M)) :=
          mul_le_mul (hM x)
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (abs_nonneg _))
            (by positivity) hM0
        _ = (M * Real.exp ((|a| + 1) * M)) * |L x| := by ring
    · filter_upwards with x
      intro b _
      simpa only [id_eq, one_mul, mul_comm, mul_left_comm, mul_assoc] using
        (((hasDerivAt_id b).mul_const (c x)).exp.const_mul (L x))
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun a => (hd a).differentiableAt, ?_⟩, hd⟩
  have heq : deriv (fun a => ∫ x, L x * Real.exp (a * c x) ∂μ) =
      fun a => ∫ x, (c x * L x) * Real.exp (a * c x) ∂μ := by
    funext a
    rw [(hd a).deriv]
    apply integral_congr_ae
    filter_upwards with x
    ring
  rw [heq]
  exact continuous_integral_bounded_exponential μ _ c hcL hc M hM0 hM

/-- The basis series of the orthogonal residual recovers the projected
Gaussian pairing at each fixed test, as used in [BI-5.2]. -/
theorem residual_basis_series {H Ω ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) (W : H → Ω → ℝ) (hW : GaussianAnalysis.IsIsonormalProcess P W)
    (b : HilbertBasis ι ℝ H) (g : {g : H // g ≠ 0}) (h : H) :
    (fun ω => GaussianAnalysis.basisSeriesRepresentative b
      (fun (k : H) (r : (H → ℝ) × Unit) => r.1 k) h
      (GaussianAnalysis.gaussianResidualWithAux W g (fun _ : Ω => ()) ω)) =ᵐ[P]
      fun ω => GaussianAnalysis.orthogonalResidual W g ω h := by
  classical
  let e := GaussianAnalysis.unitDirection g
  let v : ℕ → ℝ := fun m => match Encodable.decode₂ ι m with
    | none => 0
    | some i => inner ℝ (b i) h * inner ℝ (b i) e
  -- Expand the projected scalar coefficient in the full Hilbert basis.
  have hv : HasSum v (inner ℝ h e) := by
    apply ((@Encodable.encode_injective ι _).hasSum_iff (fun m hm => ?_)).mp
    · have heq : v ∘ Encodable.encode = fun i => inner ℝ h (b i) * inner ℝ (b i) e := by
        funext i
        simp only [Function.comp_apply, v, Encodable.decode₂_encode]
        rw [real_inner_comm (b i) h]
      rw [heq]
      exact b.hasSum_inner_mul_inner h e
    · have hn : Encodable.decode₂ ι m = none :=
        Option.eq_none_iff_forall_not_mem.mpr fun i hi => hm ⟨i, Encodable.mem_decode₂.mp hi⟩
      simp only [v, hn]
  have hdec := hW.direction_decomposition_provider P W g
  have hall : ∀ᵐ ω ∂P, ∀ i, W (b i) ω =
      GaussianAnalysis.orthogonalResidual W g ω (b i) + W e ω * inner ℝ (b i) e :=
    ae_all_iff.mpr fun i => hdec.2.2.2.2 (b i)
  filter_upwards [hall,
    (GaussianAnalysis.basisSeriesRepresentative_spec_provider P b W hW h).1,
    hdec.2.2.2.2 h] with ω hw ht hh
  -- Subtract the scalar coordinate in each finite partial sum.
  have heq (n : ℕ) : GaussianAnalysis.basisPartialSum b
      (fun (k : H) (r : (H → ℝ) × Unit) => r.1 k) n h
      (GaussianAnalysis.gaussianResidualWithAux W g (fun _ : Ω => ()) ω) =
      GaussianAnalysis.basisPartialSum b W n h ω - W e ω * ∑ m ∈ Finset.range n, v m := by
    unfold GaussianAnalysis.basisPartialSum
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    cases hm : Encodable.decode₂ ι m with
    | none => simp only [v, hm, mul_zero, sub_self]
    | some i =>
      simp only [v, hm, GaussianAnalysis.gaussianResidualWithAux]
      rw [hw i]
      ring
  -- Pass to the limit at this fixed test using the countable coordinate event.
  have hlim : Filter.Tendsto (fun n => GaussianAnalysis.basisPartialSum b
      (fun (k : H) (r : (H → ℝ) × Unit) => r.1 k) n h
      (GaussianAnalysis.gaussianResidualWithAux W g (fun _ : Ω => ()) ω))
      Filter.atTop (𝓝 (GaussianAnalysis.orthogonalResidual W g ω h)) := by
    simp_rw [heq]
    have h := ht.sub ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => W e ω)
      Filter.atTop (𝓝 (W e ω))).mul hv.tendsto_sum_nat)
    simpa only [hh, e, add_sub_cancel_right] using h
  have hc : ∃ l : ℝ, Filter.Tendsto (fun n => GaussianAnalysis.basisPartialSum b
      (fun (k : H) (r : (H → ℝ) × Unit) => r.1 k) n h
      (GaussianAnalysis.gaussianResidualWithAux W g (fun _ : Ω => ()) ω))
      Filter.atTop (𝓝 l) := ⟨_, hlim⟩
  unfold GaussianAnalysis.basisSeriesRepresentative
  rw [dite_eq_left hc]
  exact tendsto_nhds_unique (Classical.choose_spec hc) hlim

/-- A measurable path integrand has a measurable Wiener average in the
starting point and parameter, as used in [BI-5.2]. -/
theorem integral_referencePathLaw_measurable {R : Type*} [MeasurableSpace R]
    (T : ℝ≥0) (ν : StandardWienerLaw)
    (F : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) × R → ℝ) (hF : Measurable F) :
    Measurable (fun q : ℝ × R => ∫ X, F (X, q.2) ∂referencePathLaw ν T q.1) := by
  have ms : Measurable (fun q : (ℝ × R) × C(ℝ≥0, ℝ) =>
      (PathLaws.brownianSegment T q.1.1 q.2, q.1.2)) := by
    refine (ContinuousMap.measurable_iff_eval.mpr ?_).prodMk measurable_fst.snd
    intro u
    exact measurable_fst.fst.add ((ContinuousMap.measurable_eval _).comp measurable_snd)
  have hm := (hF.comp ms).stronglyMeasurable.integral_prod_right'
    (ν := ν.1.toMeasure)
  have heq (q : ℝ × R) : (∫ X, F (X, q.2) ∂referencePathLaw ν T q.1) =
      ∫ w, F (PathLaws.brownianSegment T q.1 w, q.2) ∂ν.1.toMeasure := by
    exact integral_map (μ := ν.1.toMeasure)
      (f := fun X => F (X, q.2)) (PathLaws.measurable_segment T q.1).aemeasurable
      (hF.comp (f := fun X => (X, q.2)) measurable_prodMk_right).aestronglyMeasurable
  simpa only [heq, Function.comp_apply] using hm.measurable

/-- A continuously differentiable integrand with an integrable uniform
bound on its derivative has a continuously differentiable integral;
this is the spatial dominated-differentiation step of [BI-5.2]. -/
theorem dominated_c1_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (F G : ℝ → X → ℝ) (B : X → ℝ)
    (hF : ∀ a, Integrable (F a) μ) (hG : ∀ a, AEStronglyMeasurable (G a) μ)
    (hB : Integrable B μ) (hbound : ∀ᵐ x ∂μ, ∀ a, ‖G a x‖ ≤ B x)
    (hder : ∀ᵐ x ∂μ, ∀ a, HasDerivAt (fun b => F b x) (G a x) a)
    (hcont : ∀ᵐ x ∂μ, Continuous (fun a => G a x)) :
    ContDiff ℝ 1 (fun a => ∫ x, F a x ∂μ) ∧
      ∀ a, HasDerivAt (fun b => ∫ x, F b x ∂μ) (∫ x, G a x ∂μ) a := by
  have hd (a : ℝ) : HasDerivAt (fun b => ∫ x, F b x ∂μ) (∫ x, G a x ∂μ) a := by
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (s := Set.univ) (bound := B) (Filter.univ_mem)
      (Filter.Eventually.of_forall fun b => (hF b).aestronglyMeasurable)
      (hF a) (hG a) (hbound.mono fun x hx a _ => hx a) hB
      (hder.mono fun x hx a _ => hx a)).2
  refine ⟨contDiff_one_iff_deriv.mpr ⟨fun a => (hd a).differentiableAt, ?_⟩, hd⟩
  have heq : deriv (fun a => ∫ x, F a x ∂μ) = fun a => ∫ x, G a x ∂μ :=
    funext fun a => (hd a).deriv
  rw [heq]
  exact continuous_of_dominated hG (fun a => hbound.mono fun x hx => hx a) hB hcont

/-- Multiplication by a bounded exponential shift preserves integrability
in both directions, as used for the common domain in [BI-5.2]. -/
theorem integrable_bounded_exponential_iff {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (L c : X → ℝ) (hc : Measurable c)
    (M : ℝ) (hM : ∀ x, |c x| ≤ M) (a : ℝ) :
    Integrable (fun x => L x * Real.exp (a * c x)) μ ↔ Integrable L μ := by
  constructor
  · intro h
    have hi := integrable_bounded_exponential μ _ c h hc M hM (-a)
    have heq : (fun x => (L x * Real.exp (a * c x)) * Real.exp (-a * c x)) = L := by
      funext x
      rw [mul_assoc, ← Real.exp_add, show a * c x + -a * c x = 0 by ring,
        Real.exp_zero, mul_one]
    exact heq ▸ hi
  · intro h
    exact integrable_bounded_exponential μ L c h hc M hM a

/-! ### Literal definitions, [BI-5.2] -/













/-- The forcing coefficient has the negative covariance-derivative sign,
and the initial-slope coefficient is the sum of two oriented primitives;
[BI-5.2]. These are the coefficients consumed by K5 and K6. -/
theorem polymer_insertion_direction_contractions_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (X₁ X₂ : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    IntervalIntegrable (fun v => deriv (φ.covariance ε)
      (X₂.IccExtend T.2 v - X₁.IccExtend T.2 v)) volume 0 T ∧
    polymerShiftCoefficient φ ε s T
      (polymerInsertionDirection φ ε s T .forcing X₁) X₂ =
      -(∫ v in (0 : ℝ)..(T : ℝ), deriv (φ.covariance ε)
        (X₂.IccExtend T.2 v - X₁.IccExtend T.2 v)) ∧
    polymerShiftCoefficient φ ε s T
      (polymerInsertionDirection φ ε s T .initialSlope X₁) X₂ =
      φ.covariancePrimitive ε (X₁ ⟨T, T.2, le_rfl⟩) +
        φ.covariancePrimitive ε (X₂ ⟨T, T.2, le_rfl⟩ - X₁ ⟨T, T.2, le_rfl⟩) ∧
    |polymerShiftCoefficient φ ε s T
      (polymerInsertionDirection φ ε s T .initialSlope X₁) X₂| ≤ 1 := by
  -- The forcing component is the accepted frozen-path contraction.
  have hk := pathKernel_contractions_provider φ ε s T X₁ X₂
  have hs := φ.slope_interval_contraction_provider ε
    (X₁ ⟨T, T.2, le_rfl⟩) (X₂ ⟨T, T.2, le_rfl⟩)
  have hf : polymerShiftCoefficient φ ε s T
      (polymerInsertionDirection φ ε s T .forcing X₁) X₂ =
      inner ℝ (pathKernelDerivative φ ε s T X₁) (pathKernel φ ε s T X₂) := by
    change inner ℝ (pathKernel φ ε s T X₂) (pathKernelDerivative φ ε s T X₁) +
      inner ℝ (φ.intervalTest ε (X₂ ⟨T, T.2, le_rfl⟩)) 0 = _
    rw [inner_zero_right, add_zero, real_inner_comm]
  -- The initial component uses the oriented slope–interval contraction.
  have hi : polymerShiftCoefficient φ ε s T
      (polymerInsertionDirection φ ε s T .initialSlope X₁) X₂ =
      inner ℝ (φ.slopeTest ε (X₁ ⟨T, T.2, le_rfl⟩))
        (φ.intervalTest ε (X₂ ⟨T, T.2, le_rfl⟩)) := by
    change inner ℝ (pathKernel φ ε s T X₂) 0 +
      inner ℝ (φ.intervalTest ε (X₂ ⟨T, T.2, le_rfl⟩))
        (φ.slopeTest ε (X₁ ⟨T, T.2, le_rfl⟩)) = _
    rw [inner_zero_right, zero_add, real_inner_comm]
  exact ⟨hk.2.1, hf.trans hk.2.2.2.1, hi.trans hs.2.2.1, hi ▸ hs.2.2.2⟩

/-- The two frozen-path direction maps are continuous and uniformly bounded
in Hilbert norm; their shift coefficients are uniformly bounded as well.
These are conclusions from the literal kernels, not extra IBP premises;
[BI-5.2]. Constants depend only on the displayed deterministic parameters. -/
theorem polymer_insertion_direction_bounds_provider (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0) (noise : PolymerNoise) :
    Continuous (polymerInsertionDirection φ ε s T noise) ∧
    ∃ M N : ℝ, 0 ≤ M ∧ 0 ≤ N ∧
      (∀ X, ‖polymerInsertionDirection φ ε s T noise X‖ ≤ N) ∧
      ∀ X₁ X₂, |polymerShiftCoefficient φ ε s T
        (polymerInsertionDirection φ ε s T noise X₁) X₂| ≤ M := by
  have hk := pathKernel_continuity_provider φ ε s T
  let C := Real.sqrt T * Real.sqrt (∫ z, deriv (φ.rescale ε) z ^ 2)
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  -- The uniform translation estimate bounds the derivative kernel.
  have hder (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
      ‖pathKernelDerivative φ ε s T X‖ ≤ C := by
    have hd := hasDerivAt_pathKernel_translate_provider φ ε s T X 0
    have hb : ∀ b : ℝ, ‖pathKernel φ ε s T (X + ContinuousMap.const _ b) -
        pathKernel φ ε s T (X + ContinuousMap.const _ 0)‖ ≤ C * ‖b - 0‖ := by
      intro b
      have h := (hk.2.2.2.2 (X + ContinuousMap.const _ b)
        (X + ContinuousMap.const _ 0)).1
      have hn : ‖(X + ContinuousMap.const _ b) -
          (X + ContinuousMap.const _ 0)‖ ≤ ‖b - 0‖ := by
        apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
        intro x
        simp only [ContinuousMap.sub_apply,
          ContinuousMap.const_apply, add_sub_add_left_eq_sub, le_refl]
      exact h.trans (mul_le_mul_of_nonneg_left hn hC)
    simpa only [ContinuousMap.const_zero, add_zero] using
      hd.le_of_lip' hC (Filter.Eventually.of_forall hb)
  -- All slope tests have the same norm by their covariance contraction.
  have hs (x : ℝ) : ‖φ.slopeTest ε x‖ = ‖φ.slopeTest ε 0‖ := by
    have hx := (φ.slope_contraction_provider ε x x).2.2
    have hz := (φ.slope_contraction_provider ε 0 0).2.2
    simp only [real_inner_self_eq_norm_sq, sub_self] at hx hz
    nlinarith only [hx, hz, norm_nonneg (φ.slopeTest ε x),
      norm_nonneg (φ.slopeTest ε 0)]
  cases noise with
  | forcing =>
    let K := ‖pathKernel φ ε s T (ContinuousMap.const _ 0)‖
    have hnorm (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) : ‖pathKernel φ ε s T X‖ = K := by
      have hx := (pathKernel_contractions_provider φ ε s T X X).2.2.2.2.1
      have hz := (pathKernel_contractions_provider φ ε s T
        (ContinuousMap.const _ 0) (ContinuousMap.const _ 0)).2.2.2.2.1
      dsimp only [K]
      nlinarith only [hx, hz, norm_nonneg (pathKernel φ ε s T X),
        norm_nonneg (pathKernel φ ε s T (ContinuousMap.const _ 0))]
    refine ⟨(WithLp.prod_continuous_toLp 2 _ _).comp
      (hk.2.2.2.1.prodMk continuous_const), K * C, C,
      mul_nonneg (norm_nonneg _) hC, hC, ?_, ?_⟩
    · intro X
      simpa only [polymerInsertionDirection, WithLp.norm_toLp_fst] using hder X
    · intro X₁ X₂
      change |inner ℝ (pathKernel φ ε s T X₂) (pathKernelDerivative φ ε s T X₁) +
        inner ℝ (φ.intervalTest ε (X₂ ⟨T, T.2, le_rfl⟩)) 0| ≤ _
      rw [inner_zero_right, add_zero]
      exact (abs_real_inner_le_norm _ _).trans
        (by rw [hnorm]; exact mul_le_mul_of_nonneg_left (hder X₁) (norm_nonneg _))
  | initialSlope =>
    have hc : Continuous (fun X : C(Icc (0 : ℝ) (T : ℝ), ℝ) =>
        φ.slopeTest ε (X ⟨T, T.2, le_rfl⟩)) :=
      (φ.contDiff_slopeTest ε).continuous.comp (continuous_eval_const _)
    refine ⟨(WithLp.prod_continuous_toLp 2 _ _).comp
      (continuous_const.prodMk hc), 1, ‖φ.slopeTest ε 0‖, zero_le_one,
      norm_nonneg _, ?_, ?_⟩
    · intro X
      simp only [polymerInsertionDirection, WithLp.norm_toLp_snd, hs, le_refl]
    · intro X₁ X₂
      exact (polymer_insertion_direction_contractions_provider φ ε s T X₁ X₂).2.2.2

/-- Square moments of a numerator and inverse denominator imply absolute
integrability of their quotient, the Hölder step in [BI-5.2]. -/
theorem integrable_ratio_of_square_moments {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (N Z : X → ℝ) (mN : Measurable N) (mZ : Measurable Z)
    (hZ : ∀ x, 0 < Z x) (hN : Integrable (fun x => N x ^ 2) μ)
    (hiZ : Integrable (fun x => Z x ^ (-2 : ℝ)) μ) :
    Integrable (fun x => N x / Z x) μ := by
  apply (hN.add hiZ).mono' (mN.div mZ).aestronglyMeasurable
  filter_upwards with x
  change |N x / Z x| ≤ N x ^ 2 + Z x ^ (-2 : ℝ)
  rw [abs_div, abs_of_pos (hZ x)]
  have h := div_rpow_le_add_double_rpow (abs_nonneg (N x)) (hZ x) 1
  simpa only [Real.rpow_one, mul_one, Real.rpow_two, sq_abs] using h

/-- The independent noises form one isonormal process on their Hilbert
product; [BI-2.1], used for the scalar decomposition in [BI-5.2]. The two
premises are standing properties of K1's spatial interval realization. -/
theorem polymer_gaussian_process_isonormal_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (S : Setting P)
    (ζ : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hζ : GaussianAnalysis.IsIsonormalProcess P (fun h => (ζ h : Ω → ℝ)))
    (hindep : IndepFun (fun ω h => (ζ h : Ω → ℝ) ω) (fun ω h => S.W h ω) P) :
    GaussianAnalysis.IsIsonormalProcess P (polymerGaussianProcess S ζ) := by
  have hW : GaussianAnalysis.IsIsonormalProcess P S.W := S.white_noise
  have hi (f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
      (g : Lp ℝ 2 (volume : Measure ℝ)) :
      IndepFun (S.W f) (fun ω => (ζ g : Ω → ℝ) ω) P :=
    hindep.symm.comp (measurable_pi_apply f) (measurable_pi_apply g)
  have hc (f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
      (g : Lp ℝ 2 (volume : Measure ℝ)) :
      Integrable (fun ω => S.W f ω * (ζ g : Ω → ℝ) ω) P ∧
      (∫ ω, S.W f ω * (ζ g : Ω → ℝ) ω ∂P) = 0 := by
    refine ⟨(hW.2.1.hasGaussianLaw_eval f).memLp_two.integrable_mul
      (hζ.2.1.hasGaussianLaw_eval g).memLp_two, ?_⟩
    rw [(hi f g).integral_fun_mul_eq_mul_integral
      (hW.1 f).aestronglyMeasurable (hζ.1 g).aestronglyMeasurable,
      (hW.2.2.1 f).2, zero_mul]
  refine ⟨fun f => (hW.1 f.fst).add (hζ.1 f.snd), ?_, ?_, ?_, ?_⟩
  · -- Independence combines the two finite Gaussian families.
    constructor
    intro I
    have h₁ := (hW.2.1.comp_right (fun h : PolymerGaussianSpace => h.fst)).hasGaussianLaw I
    have h₂ := (hζ.2.1.comp_right (fun h : PolymerGaussianSpace => h.snd)).hasGaussianLaw I
    have hind : IndepFun (fun ω => fun i : I => S.W i.1.fst ω)
        (fun ω => fun i : I => (ζ i.1.snd : Ω → ℝ) ω) P :=
      hindep.symm.comp (Measurable.of_eval fun i : I => measurable_pi_apply i.1.fst)
        (Measurable.of_eval fun i : I => measurable_pi_apply i.1.snd)
    exact (hind.hasGaussianLaw h₁ h₂).add
  · intro f
    have h₁ := hW.2.2.1 f.fst
    have h₂ := hζ.2.2.1 f.snd
    refine ⟨h₁.1.add h₂.1, ?_⟩
    change (∫ ω, S.W f.fst ω + (ζ f.snd : Ω → ℝ) ω ∂P) = 0
    rw [integral_add h₁.1 h₂.1, h₁.2, h₂.2, add_zero]
  · intro a b f g
    filter_upwards [hW.2.2.2.1 a b f.fst g.fst,
      hζ.2.2.2.1 a b f.snd g.snd] with ω hw hz
    change S.W (a • f.fst + b • g.fst) ω +
      (ζ (a • f.snd + b • g.snd) : Ω → ℝ) ω = _
    rw [hw, hz]
    unfold polymerGaussianProcess
    ring
  · -- Cross covariances vanish; within-component covariances add.
    intro f g
    have h₁ := hW.2.2.2.2 f.fst g.fst
    have h₂ := hc f.fst g.snd
    have h₃ := hc g.fst f.snd
    have h₄ := hζ.2.2.2.2 f.snd g.snd
    have hm : Integrable (fun ω => (ζ f.snd : Ω → ℝ) ω * S.W g.fst ω) P := by
      simpa only [mul_comm] using h₃.1
    have hexp : (fun ω => polymerGaussianProcess S ζ f ω * polymerGaussianProcess S ζ g ω) =
        (fun ω => (S.W f.fst ω * S.W g.fst ω + S.W f.fst ω * (ζ g.snd : Ω → ℝ) ω) +
          ((ζ f.snd : Ω → ℝ) ω * S.W g.fst ω +
            (ζ f.snd : Ω → ℝ) ω * (ζ g.snd : Ω → ℝ) ω)) := by
      funext ω
      unfold polymerGaussianProcess
      ring
    rw [hexp]
    refine ⟨(h₁.1.add h₂.1).add (hm.add h₄.1), ?_⟩
    have hleft : Integrable (fun ω => S.W f.fst ω * S.W g.fst ω +
        S.W f.fst ω * (ζ g.snd : Ω → ℝ) ω) P := h₁.1.add h₂.1
    have hright : Integrable (fun ω => (ζ f.snd : Ω → ℝ) ω * S.W g.fst ω +
        (ζ f.snd : Ω → ℝ) ω * (ζ g.snd : Ω → ℝ) ω) P := hm.add h₄.1
    rw [integral_add hleft hright, integral_add h₁.1 h₂.1,
      integral_add hm h₄.1, h₁.2, h₂.2, h₄.2]
    have hz : (∫ ω, (ζ f.snd : Ω → ℝ) ω * S.W g.fst ω ∂P) = 0 := by
      simpa only [mul_comm] using h₃.2
    rw [hz, add_zero, zero_add]
    rfl

/-- The residual basis series plus the scalar coordinate reconstructs the
literal polymer weight at every fixed frozen path; [BI-5.2]. This is an
a.e. identity for each path, allowing product Fubini without simultaneous
linearity over all Hilbert tests. -/
theorem residual_path_weight_reconstruction_provider {Ω ι κ : Type*}
    [MeasurableSpace Ω] [Encodable ι] [Encodable κ]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (bW : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (b : HilbertBasis κ ℝ PolymerGaussianSpace)
    (ζ : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hζ : ∀ y, (ζ (GaussianAnalysis.orientedIntervalTest y) : Ω → ℝ) =ᵐ[P]
      fun ω => S.B ω y)
    (hζiso : GaussianAnalysis.IsIsonormalProcess P (fun h => (ζ h : Ω → ℝ)))
    (hindep : IndepFun (fun ω h => (ζ h : Ω → ℝ) ω) (fun ω h => S.W h ω) P)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a})
    (s : ℝ) (T : ℝ≥0) (g : {g : PolymerGaussianSpace // g ≠ 0})
    (X : C(Icc (0 : ℝ) (T : ℝ), ℝ)) :
    let V := polymerGaussianProcess S ζ
    let ρ := GaussianAnalysis.gaussianResidualWithAux V g (fun _ : Ω => ())
    let c := fun X => polymerShiftCoefficient φ ε s T g.1 X / ‖g.1‖
    (fun ω => shiftedPathWeight (fun X => residualPathWeight b φ ε s T X (ρ ω))
      c (V (GaussianAnalysis.unitDirection g) ω) X) =ᵐ[P]
        fun ω => pathWeight S bW φ ε s T X ω := by
  let V := polymerGaussianProcess S ζ
  have hV := polymer_gaussian_process_isonormal_provider P S ζ hζiso hindep
  have hr := residual_basis_series P V hV b g (polymerLogKernel φ ε s T X)
  have hd := (hV.direction_decomposition_provider P V g).2.2.2.2
    (polymerLogKernel φ ε s T X)
  have hh := (mollified_initial_realization_provider P S ζ hζ φ ε
    (X ⟨T, T.2, le_rfl⟩)).1
  have hw := (path_pairing_eq_ae_provider P S bW φ ε s T X).1
  have hc : polymerShiftCoefficient φ ε s T g.1 X / ‖g.1‖ =
      inner ℝ (polymerLogKernel φ ε s T X) (GaussianAnalysis.unitDirection g) := by
    simp only [polymerShiftCoefficient, GaussianAnalysis.unitDirection,
      NormedSpace.normalize, inner_smul_right, div_eq_mul_inv, mul_comm]
  filter_upwards [hr, hd, hh, hw] with ω hr hd hh hw
  change Real.exp (GaussianAnalysis.basisSeriesRepresentative b (fun h r => r.1 h)
      (polymerLogKernel φ ε s T X)
      (GaussianAnalysis.gaussianResidualWithAux V g (fun _ : Ω => ()) ω) -
      ‖pathKernel φ ε s T X‖ ^ 2 / 2) *
      Real.exp (V (GaussianAnalysis.unitDirection g) ω *
        (polymerShiftCoefficient φ ε s T g.1 X / ‖g.1‖)) = _
  rw [hr, hc, ← Real.exp_add]
  unfold pathWeight pathWickWeight GaussianAnalysis.wickExp
  rw [hw, hh, ← Real.exp_add]
  apply congrArg Real.exp
  have hv : V (polymerLogKernel φ ε s T X) ω =
      S.W (pathKernel φ ε s T X) ω +
        (ζ (φ.intervalTest ε (X ⟨T, T.2, le_rfl⟩)) : Ω → ℝ) ω := rfl
  rw [hv] at hd
  linarith only [hd]


end KPZInvariance
