module
public import KPZInvariance.Mollified.Regularity
public import KPZInvariance.Mollified.DirectionalAux
public import GaussianAnalysis.IntegrationByParts.Directional
public import GaussianAnalysis.Characterization.Stein
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
@[expose] public section
/-! Directional polymer kernels and shifts, [BI-5.2]. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance
/-- Bounded shifts preserve the positive finite domain and differentiate
the partition, logarithm and normalized path weight; [BI-5.2].
Every real formula is used under the positive finite conclusion. -/
theorem shifted_partition_log_density_derivatives_provider {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (L c : X → ℝ)
    (hL : Measurable L) (hpos : ∀ X₁, 0 < L X₁) (hfinite : Integrable L μ)
    (hc : Measurable c) (M : ℝ) (hM : ∀ X₁, |c X₁| ≤ M) :
    shiftedPathDomain μ L c = univ ∧
    ContDiff ℝ 1 (fun a => (shiftedPathPartition μ L c a).toReal) ∧
    ContDiff ℝ 1 (fun a => Real.log (shiftedPathPartition μ L c a).toReal) ∧
    ∀ a : ℝ,
      Integrable (shiftedPathWeight L c a) μ ∧
      Integrable (fun X₁ => c X₁ * shiftedPathWeight L c a X₁) μ ∧
      Integrable (fun X₁ => c X₁ * shiftedPathWeight L c a X₁ /
        (shiftedPathPartition μ L c a).toReal) μ ∧
      let Z := (shiftedPathPartition μ L c a).toReal
      let m := ∫ X₁, c X₁ * shiftedPathWeight L c a X₁ / Z ∂μ
      HasDerivAt (fun b => (shiftedPathPartition μ L c b).toReal)
        (∫ X₁, c X₁ * shiftedPathWeight L c a X₁ ∂μ) a ∧
      HasDerivAt (fun b => Real.log (shiftedPathPartition μ L c b).toReal) m a ∧
      |m| ≤ M ∧
      ∀ X₁ : X,
        Real.exp (-|a| * M) * L X₁ ≤ shiftedPathWeight L c a X₁ ∧
        shiftedPathWeight L c a X₁ ≤ Real.exp (|a| * M) * L X₁ ∧
        HasDerivAt (fun b => shiftedPathWeight L c b X₁)
          (c X₁ * shiftedPathWeight L c a X₁) a ∧
        ContDiff ℝ 1 (fun b => shiftedPathWeight L c b X₁ /
          (shiftedPathPartition μ L c b).toReal) ∧
        HasDerivAt (fun b => shiftedPathWeight L c b X₁ /
          (shiftedPathPartition μ L c b).toReal)
          (shiftedPathWeight L c a X₁ / Z * (c X₁ - m)) a := by
  have hM0 : 0 ≤ M := by
    have : Nonempty X := nonempty_of_isProbabilityMeasure μ
    obtain ⟨x⟩ := this
    exact (abs_nonneg (c x)).trans (hM x)
  have hi (a : ℝ) : Integrable (shiftedPathWeight L c a) μ :=
    integrable_bounded_exponential μ L c hfinite hc M hM a
  have hp (a : ℝ) (x : X) : 0 < shiftedPathWeight L c a x :=
    mul_pos (hpos x) (Real.exp_pos _)
  have hir (a : ℝ) : (shiftedPathPartition μ L c a).toReal =
      ∫ x, shiftedPathWeight L c a x ∂μ :=
    (integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun x => (hp a x).le) (hi a).aestronglyMeasurable).symm
  have hz (a : ℝ) : 0 < (shiftedPathPartition μ L c a).toReal := by
    rw [hir]
    apply (integral_pos_iff_support_of_nonneg (fun x => (hp a x).le) (hi a)).mpr
    have hs : Function.support (shiftedPathWeight L c a) = univ :=
      Set.eq_univ_of_forall fun x => (hp a x).ne'
    rw [hs, measure_univ]
    exact zero_lt_one
  have hdom : shiftedPathDomain μ L c = univ := by
    apply Set.eq_univ_of_forall
    intro a
    exact ⟨(ENNReal.toReal_pos_iff.mp (hz a)).1,
      (ENNReal.toReal_pos_iff.mp (hz a)).2⟩
  -- Dominated differentiation of the partition precedes log and quotient calculus.
  have hcalc := bounded_exponential_c1 μ L c
    ⟨hL.stronglyMeasurable.aestronglyMeasurable, hfinite.2⟩ hc M hM0 hM
  have heq : (fun a => (shiftedPathPartition μ L c a).toReal) =
      (fun a => ∫ x, L x * Real.exp (a * c x) ∂μ) := funext hir
  have hC : ContDiff ℝ 1 (fun a => (shiftedPathPartition μ L c a).toReal) :=
    heq.symm ▸ hcalc.1
  have hd (a : ℝ) : HasDerivAt (fun b => (shiftedPathPartition μ L c b).toReal)
      (∫ x, c x * shiftedPathWeight L c a x ∂μ) a := by
    rw [heq]
    exact hcalc.2 a
  refine ⟨hdom, hC, hC.log (fun a => (hz a).ne'), ?_⟩
  intro a
  have hic : Integrable (fun x => c x * shiftedPathWeight L c a x) μ :=
    (hi a).bdd_mul hc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      simpa only [Real.norm_eq_abs] using hM x)
  have him := hic.div_const (shiftedPathPartition μ L c a).toReal
  refine ⟨hi a, hic, him, hd a, ?_, ?_, ?_⟩
  · simpa only [integral_div] using (hd a).log (hz a).ne'
  · -- The normalized mean is bounded by the uniform coefficient bound.
    have hb : ∀ x, |c x * shiftedPathWeight L c a x /
        (shiftedPathPartition μ L c a).toReal| ≤
        M * (shiftedPathWeight L c a x / (shiftedPathPartition μ L c a).toReal) := by
      intro x
      rw [abs_div, abs_mul, abs_of_pos (hp a x), abs_of_pos (hz a)]
      simpa only [mul_div_assoc] using div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hM x) (hp a x).le) (hz a).le
    apply (abs_integral_le_integral_abs).trans
    apply (integral_mono_ae him.abs ((hi a).div_const _ |>.const_mul M)
      (Filter.Eventually.of_forall hb)).trans_eq
    rw [integral_const_mul, integral_div, ← hir, div_self (hz a).ne', mul_one]
  · intro x
    have he : |a * c x| ≤ |a| * M := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg a)
    have hw : HasDerivAt (fun b => shiftedPathWeight L c b x)
        (c x * shiftedPathWeight L c a x) a := by
      simpa only [shiftedPathWeight, id_eq, one_mul, mul_comm, mul_left_comm, mul_assoc]
        using (((hasDerivAt_id a).mul_const (c x)).exp.const_mul (L x))
    have hcw : ContDiff ℝ 1 (fun b => shiftedPathWeight L c b x) := by
      unfold shiftedPathWeight
      fun_prop
    refine ⟨?_, ?_, hw, hcw.div hC (fun b => (hz b).ne'), ?_⟩
    · unfold shiftedPathWeight
      have hlo : -|a| * M ≤ a * c x := by
        have h := neg_abs_le (a * c x)
        linarith only [h, he]
      simpa only [mul_comm] using
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlo) (hpos x).le
    · unfold shiftedPathWeight
      rw [mul_comm (L x)]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr ((le_abs_self _).trans he)) (hpos x).le
    · convert hw.div (hd a) (hz a).ne' using 1
      rw [integral_div]
      field_simp [(hz a).ne']
/-- On the baseline positive finite starts, the pairing is `C¹` for every
shift and its derivative is `-∫ f' ⟨c⟩`; [BI-5.2]. Its bound is independent
of the shift parameter. The only assumptions describe the baseline domain
and the source's bounded deterministic shift. -/
theorem exists_shifted_pairing_c1_provider (ν : StandardWienerLaw) (T : ℝ≥0)
    (L c : C(Icc (0 : ℝ) (T : ℝ), ℝ) → ℝ)
    (hL : Measurable L) (hpos : ∀ X, 0 < L X) (hc : Measurable c)
    (M : ℝ) (hM : ∀ X, |c X| ≤ M) (f : SpatialTestFunction) (x₁ : ℝ)
    (hgood : () ∈ residualPolymerGoodSet ν T (fun X (_ : Unit) => L X) c f x₁) :
    let V := residualPositiveStarts ν T (fun X (_ : Unit) => L X) c 0 ()
    Integrable (fun x => |deriv f.1 x|) ∧
    ∃ Y : ℝ → ℝ, ContDiff ℝ 1 Y ∧ ∀ a : ℝ,
      residualPositiveStarts ν T (fun X (_ : Unit) => L X) c a () = V ∧
      IntegrableOn (fun x => deriv f.1 x * Real.log
        (shiftedPathPartition (referencePathLaw ν T x) L c a).toReal) V ∧
      Y a = -(∫ x in V, deriv f.1 x * Real.log
        (shiftedPathPartition (referencePathLaw ν T x) L c a).toReal) ∧
      (∀ x ∈ V, Integrable (fun X => c X * shiftedPathWeight L c a X /
        (shiftedPathPartition (referencePathLaw ν T x) L c a).toReal)
          (referencePathLaw ν T x)) ∧
      IntegrableOn (fun x => deriv f.1 x *
        (∫ X, c X * shiftedPathWeight L c a X /
          (shiftedPathPartition (referencePathLaw ν T x) L c a).toReal
            ∂referencePathLaw ν T x)) V ∧
      HasDerivAt Y (-(∫ x in V, deriv f.1 x *
        (∫ X, c X * shiftedPathWeight L c a X /
          (shiftedPathPartition (referencePathLaw ν T x) L c a).toReal
            ∂referencePathLaw ν T x))) a ∧
      |deriv Y a| ≤ M * ∫ x, |deriv f.1 x| := by
  -- Establish the common positive finite domain for every shift.
  let V := residualPositiveStarts ν T (fun X (_ : Unit) => L X) c 0 ()
  let Z := fun a x => (shiftedPathPartition (referencePathLaw ν T x) L c a).toReal
  let A := fun a x => ∫ X, c X * shiftedPathWeight L c a X / Z a x
    ∂referencePathLaw ν T x
  have hprob (x : ℝ) : IsProbabilityMeasure (referencePathLaw ν T x) := by
    unfold referencePathLaw
    infer_instance
  have hnonneg (a : ℝ) : ∀ X, 0 ≤ shiftedPathWeight L c a X :=
    fun X => (mul_pos (hpos X) (Real.exp_pos _)).le
  have hm (a : ℝ) : Measurable (shiftedPathWeight L c a) :=
    hL.mul (measurable_const.mul hc).exp
  have hi (x a : ℝ) (hx : a ∈ shiftedPathDomain (referencePathLaw ν T x) L c) :
      Integrable L (referencePathLaw ν T x) := by
    have h := (lintegral_ofReal_ne_top_iff_integrable
      (hm a).aestronglyMeasurable (Filter.Eventually.of_forall (hnonneg a))).mp hx.2.ne
    exact (integrable_bounded_exponential_iff _ L c hc M hM a).mp h
  have hbase (x : ℝ) (hx : x ∈ V) : Integrable L (referencePathLaw ν T x) := hi x 0 hx
  have hcalc (x : ℝ) (hx : x ∈ V) :=
    @shifted_partition_log_density_derivatives_provider _ _ (referencePathLaw ν T x)
      (hprob x) L c hL hpos (hbase x hx) hc M hM
  have hdomain (a : ℝ) : residualPositiveStarts ν T (fun X (_ : Unit) => L X) c a () = V := by
    ext x
    constructor
    · intro hx
      have hh := @shifted_partition_log_density_derivatives_provider _ _
        (referencePathLaw ν T x) (hprob x) L c hL hpos (hi x a hx) hc M hM
      change (0 : ℝ) ∈ shiftedPathDomain (referencePathLaw ν T x) L c
      rw [hh.1]
      exact mem_univ _
    · intro hx
      change a ∈ shiftedPathDomain (referencePathLaw ν T x) L c
      rw [(hcalc x hx).1]
      exact mem_univ _
  have mZ : Measurable (fun q : ℝ × ℝ => Z q.2 q.1) := by
    apply Measurable.ennreal_toReal
    exact lintegral_referencePathLaw_measurable T ν
      (fun q => ENNReal.ofReal (shiftedPathWeight L c q.2 q.1))
      ((hL.comp measurable_fst).mul
        ((measurable_snd.mul (hc.comp measurable_fst)).exp)).ennreal_ofReal
  have mV : MeasurableSet V := by
    have mz := lintegral_referencePathLaw_measurable T ν
      (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Unit => ENNReal.ofReal (L q.1))
      (hL.comp measurable_fst).ennreal_ofReal
    have hz := mz.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ => ())))
    change MeasurableSet {x | 0 < shiftedPathPartition (referencePathLaw ν T x) L c 0 ∧
      shiftedPathPartition (referencePathLaw ν T x) L c 0 < ⊤}
    simpa only [shiftedPathPartition, shiftedPathWeight, zero_mul, Real.exp_zero, mul_one,
      Function.comp_apply, id_eq, Set.ofPred_and]
      using (measurableSet_lt measurable_const hz).inter (measurableSet_lt hz measurable_const)
  have mA (a : ℝ) : Measurable (A a) := by
    have h := integral_referencePathLaw_measurable T ν
      (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Unit => c q.1 * shiftedPathWeight L c a q.1)
      ((hc.comp measurable_fst).mul ((hm a).comp measurable_fst))
    have hn := h.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ => ())))
    have hz := mZ.comp (measurable_id.prodMk (measurable_const : Measurable (fun _ : ℝ => a)))
    have heq : A a = (fun x => (∫ X, c X * shiftedPathWeight L c a X
        ∂referencePathLaw ν T x) / Z a x) := funext fun x => integral_div _ _
    rw [heq]
    exact hn.div hz
  -- Bound the logarithmic derivative and its change from the baseline.
  have hder (x : ℝ) (hx : x ∈ V) (a : ℝ) :
      HasDerivAt (fun b => Real.log (Z b x)) (A a x) a := (hcalc x hx).2.2.2 a |>.2.2.2.2.1
  have hb (x : ℝ) (hx : x ∈ V) (a : ℝ) : |A a x| ≤ M :=
    (hcalc x hx).2.2.2 a |>.2.2.2.2.2.1
  have hM0 : 0 ≤ M := (abs_nonneg (A 0 x₁)).trans (hb x₁ hgood.1 0)
  have hdif (x : ℝ) (hx : x ∈ V) (a : ℝ) :
      |Real.log (Z a x) - Real.log (Z 0 x)| ≤ M * |a| := by
    simpa only [Real.norm_eq_abs, sub_zero] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (s := univ) (fun b _ => (hder x hx b).hasDerivWithinAt)
        (fun b _ => by simpa only [Real.norm_eq_abs] using hb x hx b)
        (convex_univ : Convex ℝ (univ : Set ℝ)) (mem_univ 0) (mem_univ a)
  have hf : Integrable (fun x => |deriv f.1 x|) :=
    ((f.2.1.continuous_deriv (by simp)).abs).integrable_of_hasCompactSupport f.2.2.deriv.abs
  have hlog (a : ℝ) : IntegrableOn (fun x => deriv f.1 x * Real.log (Z a x)) V := by
    have hz := (mZ.comp (measurable_id.prodMk
      (measurable_const : Measurable (fun _ : ℝ => a)))).log
    apply (hgood.2.2.norm.add (hf.integrableOn.const_mul (M * |a|))).mono'
      (((f.2.1.continuous_deriv (by simp)).measurable.mul hz).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem mV] with x hx
    change |deriv f.1 x * Real.log (Z a x)| ≤
      |deriv f.1 x * Real.log (Z 0 x)| + (M * |a|) * |deriv f.1 x|
    have he := abs_sub_abs_le_abs_sub (Real.log (Z a x)) (Real.log (Z 0 x))
    have ht := hdif x hx a
    simp only [abs_mul]
    nlinarith only [he, ht, abs_nonneg (deriv f.1 x)]
  have hg (a : ℝ) : IntegrableOn (fun x => deriv f.1 x * A a x) V := by
    apply (hf.integrableOn.const_mul M).mono'
      (((f.2.1.continuous_deriv (by simp)).measurable.mul (mA a)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem mV] with x hx
    simpa only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, mul_comm] using
      mul_le_mul_of_nonneg_left (hb x hx a) (abs_nonneg (deriv f.1 x))
  -- Differentiate the spatial pairing under the integral using the uniform bound.
  have hY := dominated_c1_integral (volume.restrict V)
    (fun a x => deriv f.1 x * Real.log (Z a x)) (fun a x => deriv f.1 x * A a x)
    (fun x => M * |deriv f.1 x|) hlog (fun a => (hg a).aestronglyMeasurable)
    (hf.integrableOn.const_mul M) ?_ ?_ ?_
  · refine ⟨hf, (fun a => -(∫ x in V, deriv f.1 x * Real.log (Z a x))), hY.1.neg, ?_⟩
    intro a
    refine ⟨hdomain a, hlog a, rfl, ?_, hg a, (hY.2 a).neg, ?_⟩
    · intro x hx
      exact (hcalc x hx).2.2.2 a |>.2.2.1
    · have hdY : HasDerivAt (fun a => -(∫ x in V, deriv f.1 x * Real.log (Z a x)))
          (-(∫ x in V, deriv f.1 x * A a x)) a := (hY.2 a).neg
      rw [hdY.deriv, abs_neg]
      apply (abs_integral_le_integral_abs).trans
      apply (integral_mono_ae (hg a).abs (hf.integrableOn.const_mul M) ?_).trans
      · rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_mono_measure Measure.restrict_le_self
          (Filter.Eventually.of_forall fun x => abs_nonneg _) hf) hM0
      · filter_upwards [ae_restrict_mem mV] with x hx
        simpa only [abs_mul, mul_comm] using
          mul_le_mul_of_nonneg_left (hb x hx a) (abs_nonneg (deriv f.1 x))
  · filter_upwards [ae_restrict_mem mV] with x hx
    intro a
    simpa only [Real.norm_eq_abs, abs_mul, mul_comm] using
      mul_le_mul_of_nonneg_left (hb x hx a) (abs_nonneg (deriv f.1 x))
  · filter_upwards [ae_restrict_mem mV] with x hx
    intro a
    exact (hder x hx a).const_mul _
  · filter_upwards [ae_restrict_mem mV] with x hx
    have hC := (hcalc x hx).2.2.1
    have heq : (fun a => A a x) = deriv (fun a => Real.log (Z a x)) :=
      funext fun a => (hder x hx a).deriv.symm
    have hca : Continuous (fun a => A a x) := heq.symm ▸ hC.continuous_deriv le_rfl
    exact hca.const_mul _

/-- Joint absolute integration over the frozen reference path and environment
for the two Gaussian-coordinate products used by K5 and K6; [BI-5.2]. The
common measurable versions `Z,Q` are characterized before any integration.
The derivative terms are dominated by the normalized density times the
constant in `exists_polymer_directional_sections`. -/
theorem polymer_directional_products_integrable_provider {Ω ι : Type*}
    [MeasurableSpace Ω] [Encodable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (bW : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw)
    (f : SpatialTestFunction) (F : ℝ → ℝ) (hF : GaussianAnalysis.is_bounded_c1 F)
    (x₁ : ℝ) :
    ∃ (Z : Ω → PositiveProfile)
      (Q D : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω → ℝ),
      Measurable Z ∧ Measurable Q ∧ Measurable D ∧
      (∀ x, ∀ᵐ ω ∂P, ω ∈ polymerDomain S bW φ ε s T ν x ∧
        (Z ω).1 x = (mollifiedPartition S bW φ ε s T ν x ω).toReal) ∧
      (∀ᵐ z ∂(referencePathLaw ν T x₁).prod P,
        z.2 ∈ polymerDomain S bW φ ε s T ν x₁ ∧
        D z = pathWeight S bW φ ε s T z.1 z.2 /
          (mollifiedPartition S bW φ ε s T ν x₁ z.2).toReal ∧
        Q z = F (slopePairing f (Z z.2)) * D z) ∧
      Integrable D ((referencePathLaw ν T x₁).prod P) ∧
      (∫ z, D z ∂(referencePathLaw ν T x₁).prod P) = 1 ∧
      Integrable Q ((referencePathLaw ν T x₁).prod P) ∧
      Integrable (fun z => GaussianAnalysis.basisSeriesRepresentative bW S.W
        (pathKernelDerivative φ ε s T z.1) z.2 * Q z)
        ((referencePathLaw ν T x₁).prod P) ∧
      Integrable (fun z => mollifiedSlope φ ε (S.B z.2)
        (z.1 ⟨T, T.2, le_rfl⟩) * Q z) ((referencePathLaw ν T x₁).prod P) := by
  let ρ := referencePathLaw ν T x₁
  have : IsProbabilityMeasure ρ := by unfold ρ referencePathLaw; infer_instance
  obtain ⟨Z, mZ, _, hZ⟩ := exists_mollifiedPartition_c1_provider P S bW φ ε hε s T hT ν
  let z : Ω → ℝ := fun ω => (Z ω).1 x₁
  have mz : Measurable z := (ContinuousMap.measurable_eval _).comp (measurable_subtype_coe.comp mZ)
  have pz : ∀ ω, 0 < z ω := fun ω => (Z ω).2 x₁
  have hzae : ∀ᵐ ω ∂P, z ω = (mollifiedPartition S bW φ ε s T ν x₁ ω).toReal :=
    (hZ x₁).mono fun ω hω => (hω.2 hω.1).2.1
  -- Transfer the inverse moment from K3's positive finite domain.
  have hd := (mollifiedPartition_domain_ae_provider P S bW φ ε hε s T hT ν).2 x₁
  let E := polymerDomain S bW φ ε s T ν x₁
  let μ := P.comap (Subtype.val : E → Ω)
  have hmp : MeasurePreserving (Subtype.val : E → Ω) μ P := by
    refine ⟨measurable_subtype_coe, ?_⟩
    rw [map_comap_subtype_coe hd.1, Measure.restrict_eq_self_of_ae_mem hd.2.1]
  have mp := (mollifiedPartition_measurable P S bW φ ε s T ν).comp
    ((measurable_const : Measurable (fun _ : Ω => x₁)).prodMk measurable_id)
  have hinv : Integrable (fun ω => (mollifiedPartition S bW φ ε s T ν x₁ ω).toReal ^ (-2 : ℝ)) P :=
    (hmp.integrable_comp (mp.ennreal_toReal.pow_const (-2 : ℝ)).aestronglyMeasurable).mp
      (mollifiedPartition_real_moment P S bW φ ε hε s T hT ν x₁ (-2) (Or.inr (by norm_num))).1
  have hiz : Integrable (fun ω => z ω ^ (-2 : ℝ)) P :=
    hinv.congr (hzae.mono fun ω hω => congrArg (fun t : ℝ => t ^ (-2 : ℝ)) hω.symm)
  have hw := pathWeight_joint_provider P S bW φ ε s T
  let L : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω → ℝ :=
    fun q => pathWeight S bW φ ε s T q.1 q.2
  have mL : Measurable L := hw.2.2.2.1
  let D := fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => L q / z q.2
  have mD : Measurable D := mL.div (mz.comp measurable_snd)
  have hiD : Integrable D (ρ.prod P) := by
    apply integrable_ratio_of_square_moments _ L _ mL (mz.comp measurable_snd) (fun q => pz q.2)
    · simpa only [Real.rpow_two] using
        (pathWeight_annealed_moment P S bW φ ε hε s T hT ν x₁ 2).1
    · exact hiz.comp_snd ρ
  have mY := measurable_slopePairing_version f Z mZ
  obtain ⟨B, hB⟩ := hF.2
  have mF : Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      F (slopePairing f (Z q.2))) := hF.1.continuous.measurable.comp (mY.comp measurable_snd)
  have bF : ∀ᵐ q ∂ρ.prod P, ‖F (slopePairing f (Z q.2))‖ ≤ B :=
    Filter.Eventually.of_forall fun q => (hB _).1
  let Q := fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => F (slopePairing f (Z q.2)) * D q
  have hiQ : Integrable Q (ρ.prod P) := hiD.bdd_mul mF.aestronglyMeasurable bF
  have hpair : ∀ᵐ q ∂ρ.prod P, q.2 ∈ E ∧
      D q = pathWeight S bW φ ε s T q.1 q.2 /
        (mollifiedPartition S bW φ ε s T ν x₁ q.2).toReal := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := ρ) (ν := P)).ae hd.2.1,
      (Measure.quasiMeasurePreserving_snd (μ := ρ) (ν := P)).ae hzae] with q hq hz
    exact ⟨hq, by dsimp only [D, L]; rw [hz]⟩
  have hmass : (∫ q, D q ∂ρ.prod P) = 1 := by
    rw [integral_prod_symm _ hiD]
    have hsec : (fun ω => ∫ X, D (X, ω) ∂ρ) =ᵐ[P] fun _ => (1 : ℝ) := by
      filter_upwards [hZ x₁] with ω hω
      have hh := hω.2 hω.1
      change (∫ X, pathWeight S bW φ ε s T X ω / z ω ∂ρ) = 1
      rw [integral_div, (polymerLaw_probability_provider P S bW φ ε s T ν x₁ ⟨ω, hω.1⟩).2.1,
        ← hh.2.1]
      exact div_self (pz ω).ne'
    rw [integral_congr_ae hsec]
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  refine ⟨Z, Q, D, mZ, mF.mul mD, mD, ?_, ?_, hiD, hmass, hiQ, ?_, ?_⟩
  · intro x
    exact (hZ x).mono fun ω hω => ⟨hω.1, (hω.2 hω.1).2.1⟩
  · exact hpair.mono fun q hq => ⟨hq.1, hq.2, rfl⟩
  · let G := fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      GaussianAnalysis.basisSeriesRepresentative bW S.W (pathKernelDerivative φ ε s T q.1) q.2
    have mG : Measurable G := hw.2.1
    have hnum : Integrable (fun q => (L q * G q) ^ 2) (ρ.prod P) := by
      simpa only [Real.rpow_two, mul_pow, sq_abs] using
        (pathWeight_forcing_annealed_moment P S bW φ ε s T ν x₁ 2 (by norm_num)).2.1
    have hi := integrable_ratio_of_square_moments (ρ.prod P) (fun q => L q * G q)
      (fun q => z q.2) (mL.mul mG) (mz.comp measurable_snd) (fun q => pz q.2) hnum (hiz.comp_snd ρ)
    have hi' := hi.bdd_mul mF.aestronglyMeasurable bF
    convert hi' using 1
    funext q
    dsimp only [Q, D]
    ring
  · let G := fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      mollifiedSlope φ ε (S.B q.2) (q.1 ⟨T, T.2, le_rfl⟩)
    have mB : Measurable S.B := aemeasurable_iff_measurable.mp S.brownian.aemeasurable_and_zero_provider.1
    have mG : Measurable G := (mollifiedSlope_joint_measurable φ ε).comp
      ((mB.comp measurable_snd).prodMk ((ContinuousMap.measurable_eval _).comp measurable_fst))
    have hnum : Integrable (fun q => (L q * G q) ^ 2) (ρ.prod P) := by
      simpa only [Real.rpow_two, mul_pow, sq_abs] using
        (pathWeight_slope_annealed_moment P S bW φ ε s T ν x₁ 2 (by norm_num)).1
    have hi := integrable_ratio_of_square_moments (ρ.prod P) (fun q => L q * G q)
      (fun q => z q.2) (mL.mul mG) (mz.comp measurable_snd) (fun q => pz q.2) hnum (hiz.comp_snd ρ)
    have hi' := hi.bdd_mul mF.aestronglyMeasurable bF
    convert hi' using 1
    funext q
    dsimp only [Q, D]
    ring

/-- Bounded shifts preserve the common good residual conditions of [BI-5.2]. -/
theorem shifted_good_conditions (ν : StandardWienerLaw) (T : ℝ≥0)
    (L c : C(Icc (0 : ℝ) (T : ℝ), ℝ) → ℝ)
    (hL : Measurable L) (hpos : ∀ X, 0 < L X) (hc : Measurable c)
    (M : ℝ) (hM : ∀ X, |c X| ≤ M) (f : SpatialTestFunction) (x₁ a : ℝ)
    (hg : () ∈ residualPolymerGoodSet ν T (fun X (_ : Unit) => L X) c f x₁) :
    () ∈ residualPolymerGoodSet ν T
      (fun X (_ : Unit) => shiftedPathWeight L c a X) c f x₁ := by
  have h := (exists_shifted_pairing_c1_provider ν T L c hL hpos hc M hM f x₁ hg).2
  obtain ⟨Y, _, hy⟩ := h
  have heq : residualPositiveStarts ν T
      (fun X (_ : Unit) => shiftedPathWeight L c a X) c 0 () =
      residualPositiveStarts ν T (fun X (_ : Unit) => L X) c a () := by
    ext x
    simp only [residualPositiveStarts, shiftedPathDomain, shiftedPathPartition, shiftedPathWeight, mem_ofPred_eq]
    simp only [zero_mul, Real.exp_zero, mul_one]
  have hdom := heq.trans (hy a).1
  change x₁ ∈ _ ∧ (∀ᵐ x ∂volume.restrict (Function.support (deriv f.1)), x ∈ _) ∧ _
  refine ⟨hdom.symm ▸ hg.1, ?_, ?_⟩
  · exact hg.2.1.mono fun x hx => hdom.symm ▸ hx
  · have hi := (hy a).2.1
    rw [← hdom] at hi
    simpa only [shiftedPathPartition, shiftedPathWeight, zero_mul, Real.exp_zero, mul_one] using hi

/-- Parameter measurability of the baseline good residual set in [BI-5.2]. -/
theorem measurable_residual_good_set {R : Type*} [MeasurableSpace R]
    (ν : StandardWienerLaw) (T : ℝ≥0)
    (L : C(Icc (0 : ℝ) (T : ℝ), ℝ) → R → ℝ)
    (mL : Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × R => L q.1 q.2))
    (c : C(Icc (0 : ℝ) (T : ℝ), ℝ) → ℝ) (f : SpatialTestFunction) (x₁ : ℝ) :
    MeasurableSet (residualPolymerGoodSet ν T L c f x₁) := by
  let Z := fun q : ℝ × R => shiftedPathPartition (referencePathLaw ν T q.1)
    (fun X => L X q.2) c 0
  have mZ : Measurable Z := by
    simpa only [Z, shiftedPathPartition, shiftedPathWeight, zero_mul, Real.exp_zero, mul_one] using
      lintegral_referencePathLaw_measurable T ν (fun q => ENNReal.ofReal (L q.1 q.2)) mL.ennreal_ofReal
  let S := {q : ℝ × R | 0 < Z q ∧ Z q < ⊤}
  have mS : MeasurableSet S := (measurableSet_lt measurable_const mZ).inter
    (measurableSet_lt mZ measurable_const)
  have hs (r : R) : MeasurableSet (residualPositiveStarts ν T L c 0 r) :=
    mS.preimage (measurable_prodMk_right (y := r))
  have h₁ : MeasurableSet {r | x₁ ∈ residualPositiveStarts ν T L c 0 r} :=
    mS.preimage (measurable_prodMk_left (x := x₁))
  have h₂ : MeasurableSet {r | ∀ᵐ x ∂volume.restrict (Function.support (deriv f.1)),
      x ∈ residualPositiveStarts ν T L c 0 r} := by
    simp only [ae_iff]
    exact measurableSet_eq_fun
      (measurable_measure_prodMk_right (μ := volume.restrict (Function.support (deriv f.1))) mS.compl)
      measurable_const
  let H := fun q : ℝ × R => deriv f.1 q.1 * Real.log (Z q).toReal
  have mH : Measurable H := ((f.2.1.continuous_deriv (by simp)).measurable.comp measurable_fst).mul
    mZ.ennreal_toReal.log
  have h₃ : MeasurableSet {r | IntegrableOn (fun x => H (x, r))
      (residualPositiveStarts ν T L c 0 r)} := by
    have hi := _root_.measurableSet_integrable (μ := (volume : Measure ℝ))
      (f := fun r x => S.indicator H (x, r))
      ((mH.indicator mS).comp measurable_swap).stronglyMeasurable
    have heq : {r | IntegrableOn (fun x => H (x, r)) (residualPositiveStarts ν T L c 0 r)} =
        {r | Integrable (fun x => S.indicator H (x, r))} := by
      ext r
      exact (integrable_indicator_iff (hs r)).symm
    exact heq.symm ▸ hi
  exact h₁.inter (h₂.inter h₃)

/-- The residual weight is jointly measurable in path and residual coordinates;
this is the representative construction of [BI-5.2]. -/
theorem measurable_residual_weight {κ : Type*} [Encodable κ]
    (b : HilbertBasis κ ℝ PolymerGaussianSpace) (φ : GaussianAnalysis.RealMollifier)
    (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0) :
    Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × ((PolymerGaussianSpace → ℝ) × Unit) =>
      residualPathWeight b φ ε s T q.1 q.2) := by
  let : MeasurableSpace PolymerGaussianSpace := borel PolymerGaussianSpace
  let : BorelSpace PolymerGaussianSpace := ⟨rfl⟩
  have hk := pathKernel_continuity_provider φ ε s T
  have hK : Continuous (polymerLogKernel φ ε s T) :=
    (WithLp.prod_continuous_toLp 2 _ _).comp
      (hk.2.2.1.prodMk (((φ.intervalTest_properties_provider ε).1.continuous).comp (continuous_eval_const _)))
  have hb := GaussianAnalysis.measurable_basisSeriesRepresentative_provider b
    (fun (h : PolymerGaussianSpace) (r : (PolymerGaussianSpace → ℝ) × Unit) => r.1 h)
    (fun i => (measurable_pi_apply (b i)).comp measurable_fst)
  exact ((hb.comp ((hK.measurable.comp measurable_fst).prodMk measurable_snd)).sub
    (((hk.2.2.1.norm.pow 2).measurable.comp measurable_fst).div_const 2)).exp

/-- Product Fubini reconstructs the residual shifted partition at each fixed
start, the partition-identification step of [BI-5.2]. -/
theorem residual_partition_reconstruction {Ω ι κ : Type*}
    [MeasurableSpace Ω] [Encodable ι] [Encodable κ]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (bW : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (b : HilbertBasis κ ℝ PolymerGaussianSpace)
    (ζ : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hζ : ∀ y, (ζ (GaussianAnalysis.orientedIntervalTest y) : Ω → ℝ) =ᵐ[P] fun ω => S.B ω y)
    (hζiso : GaussianAnalysis.IsIsonormalProcess P (fun h => (ζ h : Ω → ℝ)))
    (hindep : IndepFun (fun ω h => (ζ h : Ω → ℝ) ω) (fun ω h => S.W h ω) P)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (s : ℝ) (T : ℝ≥0)
    (ν : StandardWienerLaw) (g : {g : PolymerGaussianSpace // g ≠ 0}) :
    let V := polymerGaussianProcess S ζ
    let ρ := GaussianAnalysis.gaussianResidualWithAux V g (fun _ : Ω => ())
    let d := fun X => polymerShiftCoefficient φ ε s T g.1 X / ‖g.1‖
    ∀ x, (fun ω => shiftedPathPartition (referencePathLaw ν T x)
      (fun X => residualPathWeight b φ ε s T X (ρ ω)) d
      (V (GaussianAnalysis.unitDirection g) ω)) =ᵐ[P]
      mollifiedPartition S bW φ ε s T ν x := by
  intro V ρ d x
  have : IsProbabilityMeasure (referencePathLaw ν T x) := by unfold referencePathLaw; infer_instance
  have hV := polymer_gaussian_process_isonormal_provider P S ζ hζiso hindep
  have hρ : Measurable ρ := ((hV.direction_decomposition_provider P V g).2.2.1).prodMk measurable_const
  have hK : Continuous (polymerLogKernel φ ε s T) :=
    (WithLp.prod_continuous_toLp 2 _ _).comp
      ((pathKernel_continuity_provider φ ε s T).2.2.1.prodMk
        (((φ.intervalTest_properties_provider ε).1.continuous).comp (continuous_eval_const _)))
  have md : Measurable d := (hK.inner continuous_const).measurable.div_const _
  have ml : Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω =>
      shiftedPathWeight (fun X => residualPathWeight b φ ε s T X (ρ q.2)) d
        (V (GaussianAnalysis.unitDirection g) q.2) q.1) :=
    ((measurable_residual_weight b φ ε s T).comp
      (measurable_fst.prodMk (hρ.comp measurable_snd))).mul
      ((((hV.1 _).comp measurable_snd).mul (md.comp measurable_fst)).exp)
  have mr := (pathWeight_joint_provider P S bW φ ε s T).2.2.2.1
  have hset := measurableSet_eq_fun ml mr
  have hsections : ∀ᵐ X ∂referencePathLaw ν T x,
      (fun ω => shiftedPathWeight (fun X => residualPathWeight b φ ε s T X (ρ ω)) d
        (V (GaussianAnalysis.unitDirection g) ω) X) =ᵐ[P]
      (fun ω => pathWeight S bW φ ε s T X ω) :=
    Filter.Eventually.of_forall fun X => residual_path_weight_reconstruction_provider
      P S bW b ζ hζ hζiso hindep φ ε s T g X
  have hswap := (Measure.ae_ae_comm hset).mp hsections
  exact hswap.mono fun ω hω => lintegral_congr_ae (hω.mono fun X hX => congrArg ENNReal.ofReal hX)

/-- Joint partition versions and bounded shifts give a measurable full-measure
good residual set, the good-set argument of [BI-5.2]. -/
theorem residual_good_of_partition_versions {Ω R : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    (P : Measure Ω) [SFinite P] (ν : StandardWienerLaw) (T : ℝ≥0)
    (L₀ : C(Icc (0 : ℝ) (T : ℝ), ℝ) → R → ℝ)
    (mL₀ : Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × R => L₀ q.1 q.2))
    (pL₀ : ∀ X r, 0 < L₀ X r)
    (c : C(Icc (0 : ℝ) (T : ℝ), ℝ) → ℝ) (mc : Measurable c)
    (M : ℝ) (hM : ∀ X, |c X| ≤ M) (f : SpatialTestFunction) (x₁ : ℝ)
    (ρ : Ω → R) (mρ : Measurable ρ) (B : Ω → ℝ) (mB : Measurable B)
    (Z : Ω → PositiveProfile) (mZ : Measurable Z)
    (hZ : ∀ x, (fun ω => shiftedPathPartition (referencePathLaw ν T x)
      (fun X => L₀ X (ρ ω)) c (B ω)) =ᵐ[P] fun ω => ENNReal.ofReal ((Z ω).1 x)) :
    MeasurableSet (residualPolymerGoodSet ν T L₀ c f x₁) ∧
    (∀ᵐ r ∂P.map ρ, r ∈ residualPolymerGoodSet ν T L₀ c f x₁) := by
  have hE := measurable_residual_good_set ν T L₀ mL₀ c f x₁
  -- Push the environment event to the same residual law.
  refine ⟨hE, (ae_map_iff mρ.aemeasurable hE).mpr ?_⟩
  let L := fun X ω => shiftedPathWeight (fun X => L₀ X (ρ ω)) c (B ω) X
  have mL : Measurable (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => L q.1 q.2) :=
    (mL₀.comp (measurable_fst.prodMk (mρ.comp measurable_snd))).mul
      (((mB.comp measurable_snd).mul (mc.comp measurable_fst)).exp)
  have mP := lintegral_referencePathLaw_measurable T ν
    (fun q : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω => ENNReal.ofReal (L q.1 q.2)) mL.ennreal_ofReal
  have mz : Measurable (fun q : ℝ × Ω => ENNReal.ofReal ((Z q.2).1 q.1)) :=
    (continuous_eval.measurable.comp
      (((measurable_subtype_coe.comp mZ).comp measurable_snd).prodMk measurable_fst)).ennreal_ofReal
  have hset := measurableSet_eq_fun mP mz
  have hall := (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) hset).mp
    (Filter.Eventually.of_forall hZ)
  filter_upwards [hall, hZ x₁] with ω hw hx₁
  -- Reconstruct goodness at the actual scalar coordinate.
  have hgood : () ∈ residualPolymerGoodSet ν T (fun X (_ : Unit) => L X ω) c f x₁ := by
    have heq (x : ℝ) : shiftedPathPartition (referencePathLaw ν T x) (fun X => L X ω) c 0 =
        shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X (ρ ω)) c (B ω) := by
      simp only [shiftedPathPartition, shiftedPathWeight, zero_mul, Real.exp_zero, mul_one, L]
    have hpos (x : ℝ) (hx : shiftedPathPartition (referencePathLaw ν T x)
        (fun X => L₀ X (ρ ω)) c (B ω) = ENNReal.ofReal ((Z ω).1 x)) : x ∈ residualPositiveStarts ν T (fun X (_ : Unit) => L X ω) c 0 () := by
      change 0 < shiftedPathPartition _ _ _ _ ∧ shiftedPathPartition _ _ _ _ < ⊤
      rw [heq, hx]
      exact ⟨ENNReal.ofReal_pos.mpr ((Z ω).2 x), ENNReal.ofReal_lt_top⟩
    refine ⟨hpos x₁ hx₁, (ae_restrict_of_ae hw).mono fun x hx => hpos x hx, ?_⟩
    have hi : Integrable (fun x => deriv f.1 x * Real.log
        (shiftedPathPartition (referencePathLaw ν T x) (fun X => L X ω) c 0).toReal) := by
      apply (slopePairing_integrable_provider f (Z ω)).congr
      filter_upwards [hw] with x hx
      rw [heq, hx, ENNReal.toReal_ofReal ((Z ω).2 x).le]
    exact hi.integrableOn
  -- Shift back to zero on the same path and spatial event.
  have hg := shifted_good_conditions ν T (fun X => L X ω) c
    (mL.comp measurable_prodMk_right)
    (fun X => mul_pos (pL₀ X (ρ ω)) (Real.exp_pos _)) mc M hM f x₁ (-B ω) hgood
  have heq : (fun X (_ : Unit) => shiftedPathWeight (fun X => L X ω) c (-B ω) X) =
      (fun X (_ : Unit) => L₀ X (ρ ω)) := by
    funext X u
    dsimp only [L, shiftedPathWeight]
    rw [mul_assoc, ← Real.exp_add, show B ω * c X + -B ω * c X = 0 by ring,
      Real.exp_zero, mul_one]
  rw [heq] at hg
  exact hg

end KPZInvariance
