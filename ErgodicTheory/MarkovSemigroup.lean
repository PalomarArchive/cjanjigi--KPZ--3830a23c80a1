module

public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.MetricSpace.Equicontinuity
public import Mathlib.Topology.Order.LeftRight

/-! Stationary Markov kernels and their strongly continuous L² contraction semigroup. Application: `pr:bfP3`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace ErgodicTheory

variable {X : Type*}

/-- Invariant, stochastically continuous Markov transition kernels, as used in
`pr:bfP3` for the continuous-time mean ergodic argument. -/
def IsStationaryMarkovSemigroup
    [MeasurableSpace X] [TopologicalSpace X]
    (P : ProbabilityMeasure X) (K : ℝ≥0 → Kernel X X) : Prop :=
  (∀ t, IsMarkovKernel (K t)) ∧
  Measurable (fun q : ℝ≥0 × X => K q.1 q.2) ∧
  (∀ x, K 0 x = Measure.dirac x) ∧
  (∀ s t x A, MeasurableSet A →
    Integrable (fun y => (K t y).real A) (K s x) ∧
    (K (s + t) x).real A = ∫ y, (K t y).real A ∂K s x) ∧
  (∀ t A, MeasurableSet A →
    Integrable (fun x => (K t x).real A) (P : Measure X) ∧
    (∫ x, (K t x).real A ∂(P : Measure X)) = (P : Measure X).real A) ∧
  ∀ (b : X →ᵇ ℝ) x,
    (∀ t, Integrable b (K t x)) ∧
    Tendsto (fun t : ℝ≥0 => ∫ y, b y ∂K t x)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (b x))

section

variable [MeasurableSpace X] [TopologicalSpace X]
    {P : ProbabilityMeasure X} {K : ℝ≥0 → Kernel X X}

/-- The setwise invariance premise gives invariance as an equality of measures.
This is the invariance step in the kernel argument for `pr:bfP3`. -/
theorem IsStationaryMarkovSemigroup.bind_eq (hK : IsStationaryMarkovSemigroup P K) (t : ℝ≥0) :
    (P : Measure X).bind (K t) = (P : Measure X) := by
  let : IsMarkovKernel (K t) := hK.1 t
  -- Convert the real-valued set integrals back to nonnegative integrals.
  ext A hA
  rw [Measure.bind_apply hA (K t).measurable.aemeasurable]
  have hfinite : ∀ᵐ x ∂(P : Measure X), K t x A < ∞ :=
    ae_of_all _ fun x => measure_lt_top (K t x) A
  have hreal := integral_toReal ((K t).measurable_coe hA).aemeasurable hfinite
  have htop : (∫⁻ x, K t x A ∂(P : Measure X)) ≠ ∞ := by
    apply ne_of_lt
    calc
      (∫⁻ x, K t x A ∂(P : Measure X)) ≤ ∫⁻ _ : X, 1 ∂(P : Measure X) :=
        lintegral_mono fun x => prob_le_one
      _ < ∞ := by simp
  apply (ENNReal.toReal_eq_toReal_iff' htop (measure_ne_top _ _)).mp
  exact hreal.symm.trans (hK.2.2.2.2.1 t A hA).2

/-- An invariant kernel preserves almost-everywhere equality in almost every fiber.
This justifies independence of representatives in the L² argument for `pr:bfP3`. -/
theorem IsStationaryMarkovSemigroup.ae_ae (hK : IsStationaryMarkovSemigroup P K) (t : ℝ≥0)
    {p : X → Prop} (hp : ∀ᵐ y ∂(P : Measure X), p y) :
    ∀ᵐ x ∂(P : Measure X), ∀ᵐ y ∂K t x, p y := by
  -- Transport the full-measure event through the invariant mixture.
  apply Measure.ae_ae_of_ae_bind (K t).measurable.aemeasurable
  rwa [hK.bind_eq t]

/-- L² inputs are integrable in almost every transition fiber under the invariant
law. This is the fiber integrability step for `pr:bfP3`. -/
theorem IsStationaryMarkovSemigroup.ae_integrable (hK : IsStationaryMarkovSemigroup P K)
    (t : ℝ≥0) {f : X → ℝ} (hf : MemLp f 2 (P : Measure X)) :
    ∀ᵐ x ∂(P : Measure X), Integrable f (K t x) := by
  -- Invariance transports L¹ integrability to the kernel mixture.
  have hi : Integrable f ((K t) ∘ₘ (P : Measure X)) := by
    rw [hK.bind_eq t]
    exact hf.integrable (by norm_num)
  exact Measure.ae_integrable_of_integrable_comp hi

/-- Kernel integrals of L² inputs agree for almost every starting point when their
inputs agree almost everywhere under the invariant law. Both inputs are integrable
in almost every transition fiber, as required in pr:bfP3. -/
theorem IsStationaryMarkovSemigroup.integral_congr (hK : IsStationaryMarkovSemigroup P K)
    (t : ℝ≥0) {f g : X → ℝ} (hf : MemLp f 2 (P : Measure X))
    (hfg : f =ᵐ[(P : Measure X)] g) :
    (∀ᵐ x ∂(P : Measure X), Integrable f (K t x)) ∧
    (∀ᵐ x ∂(P : Measure X), Integrable g (K t x)) ∧
    (fun x => ∫ y, f y ∂K t x) =ᵐ[(P : Measure X)]
      (fun x => ∫ y, g y ∂K t x) := by
  -- Invariance supplies fiber integrability for both L² representatives.
  refine ⟨hK.ae_integrable t hf, hK.ae_integrable t ((memLp_congr_ae hfg).mp hf), ?_⟩
  -- Apply fiberwise almost-everywhere equality before passing to the quotient.
  filter_upwards [hK.ae_ae t hfg] with x hx
  exact integral_congr_ae hx

/-- Integrating an integrable test through an invariant kernel preserves its mean.
This is the integrated invariance step of `pr:bfP3`. -/
theorem IsStationaryMarkovSemigroup.integral_integral (hK : IsStationaryMarkovSemigroup P K)
    (t : ℝ≥0) {f : X → ℝ} (hf : Integrable f (P : Measure X)) :
    (∀ᵐ x ∂(P : Measure X), Integrable f (K t x)) ∧
    Integrable (fun x => ∫ y, f y ∂K t x) (P : Measure X) ∧
    (∫ x, ∫ y, f y ∂K t x ∂(P : Measure X)) = ∫ x, f x ∂(P : Measure X) := by
  -- Express the invariant mixture as a composition with a constant kernel.
  have heq : ((K t) ∘ₖ Kernel.const Unit (P : Measure X)) () = (P : Measure X) := by
    rw [Kernel.comp_apply, Kernel.const_apply, hK.bind_eq t]
  have hi : Integrable f (((K t) ∘ₖ Kernel.const Unit (P : Measure X)) ()) :=
    heq.symm ▸ hf
  exact ⟨hi.ae_of_comp, hi.integral_comp, (Kernel.integral_comp hi).symm.trans
    (congrArg (fun μ => ∫ x, f x ∂μ) heq)⟩

/-- Almost every transition fiber sees an L² input as an L² function.
This supplies the fiberwise Jensen hypotheses in `pr:bfP3`. -/
theorem IsStationaryMarkovSemigroup.ae_memLp (hK : IsStationaryMarkovSemigroup P K)
    (t : ℝ≥0) {f : X → ℝ} (hf : MemLp f 2 (P : Measure X)) :
    ∀ᵐ x ∂(P : Measure X), MemLp f 2 (K t x) := by
  -- Transfer the measurable representative and its integrable square separately.
  have hs : Integrable (fun y => f y ^ 2) ((K t) ∘ₘ (P : Measure X)) := by
    rw [hK.bind_eq t]
    exact hf.integrable_sq
  filter_upwards [Measure.ae_integrable_of_integrable_comp hs,
    hK.ae_ae t hf.aestronglyMeasurable.ae_eq_mk] with x hx heq
  have hm : AEStronglyMeasurable f (K t x) :=
    ⟨_, hf.aestronglyMeasurable.stronglyMeasurable_mk, heq⟩
  exact (memLp_two_iff_integrable_sq hm).mpr hx

/-- The kernel integral of an L² input is again in L². Jensen's square inequality
and invariance give this step in `pr:bfP3`. -/
theorem IsStationaryMarkovSemigroup.memLp_integral (hK : IsStationaryMarkovSemigroup P K)
    (t : ℝ≥0) {f : X → ℝ} (hf : MemLp f 2 (P : Measure X)) :
    (∀ᵐ x ∂(P : Measure X), Integrable f (K t x)) ∧
    MemLp (fun x => ∫ y, f y ∂K t x) 2 (P : Measure X) := by
  refine ⟨hK.ae_integrable t hf, ?_⟩
  let : IsMarkovKernel (K t) := hK.1 t
  have hi := hK.integral_integral t (hf.integrable (by norm_num))
  have hs := hK.integral_integral t hf.integrable_sq
  -- Jensen bounds the square by the kernel integral of the square.
  have hj : ∀ᵐ x ∂(P : Measure X),
      (∫ y, f y ∂K t x) ^ 2 ≤ ∫ y, f y ^ 2 ∂K t x := by
    filter_upwards [hK.ae_memLp t hf] with x hx
    have hv := variance_nonneg f (K t x)
    rw [variance_eq_sub hx] at hv
    exact sub_nonneg.mp hv
  apply (memLp_two_iff_integrable_sq hi.2.1.aestronglyMeasurable).mpr
  apply Integrable.mono' hs.2.1 (hi.2.1.aestronglyMeasurable.pow 2)
  filter_upwards [hj] with x hx
  simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (_ : ℝ))] using hx

omit [TopologicalSpace X] in
private theorem norm_sq_toLp (f : X → ℝ) (hf : MemLp f 2 (P : Measure X)) :
    Integrable (fun x => f x ^ 2) (P : Measure X) ∧
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂(P : Measure X) := by
  refine ⟨hf.integrable_sq, ?_⟩
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  simp only [hx, inner_self_eq_norm_sq_to_K, Real.norm_eq_abs, sq_abs,
    RCLike.ofReal_real_eq_id, id_eq]

/-- Jensen and invariance give the L² contraction bound in `pr:bfP3`. -/
theorem IsStationaryMarkovSemigroup.norm_integral_le (hK : IsStationaryMarkovSemigroup P K)
    (t : ℝ≥0) {f : X → ℝ} (hf : MemLp f 2 (P : Measure X)) :
    (∀ᵐ x ∂(P : Measure X), Integrable f (K t x)) ∧
    ‖(hK.memLp_integral t hf).2.toLp (fun x => ∫ y, f y ∂K t x)‖ ≤ ‖hf.toLp f‖ := by
  refine ⟨hK.ae_integrable t hf, ?_⟩
  let : IsMarkovKernel (K t) := hK.1 t
  -- Integrate the pointwise square inequality and use invariance.
  have hj : ∀ᵐ x ∂(P : Measure X),
      (∫ y, f y ∂K t x) ^ 2 ≤ ∫ y, f y ^ 2 ∂K t x := by
    filter_upwards [hK.ae_memLp t hf] with x hx
    have hv := variance_nonneg f (K t x)
    rw [variance_eq_sub hx] at hv
    exact sub_nonneg.mp hv
  have hle := integral_mono_ae (hK.memLp_integral t hf).2.integrable_sq
    (hK.integral_integral t hf.integrable_sq).2.1 hj
  rw [(hK.integral_integral t hf.integrable_sq).2.2,
    ← (norm_sq_toLp _ (hK.memLp_integral t hf).2).2, ← (norm_sq_toLp _ hf).2] at hle
  nlinarith only [hle, norm_nonneg (hf.toLp f),
    norm_nonneg ((hK.memLp_integral t hf).2.toLp (fun x => ∫ y, f y ∂K t x))]

/-- The linear contraction induced by an invariant Markov transition kernel.
Its construction is the L² quotient step in `pr:bfP3`. -/
noncomputable def IsStationaryMarkovSemigroup.operator (hK : IsStationaryMarkovSemigroup P K)
    (t : ℝ≥0) : Lp ℝ 2 (P : Measure X) →L[ℝ] Lp ℝ 2 (P : Measure X) :=
  LinearMap.mkContinuous
    { toFun := fun v => (hK.memLp_integral t (Lp.memLp v)).2.toLp
        (fun x => ∫ y, v y ∂K t x)
      map_add' := by
        intro v w
        apply Lp.ext
        filter_upwards [(hK.memLp_integral t (Lp.memLp (v + w))).2.coeFn_toLp,
          Lp.coeFn_add
            ((hK.memLp_integral t (Lp.memLp v)).2.toLp (fun x => ∫ y, v y ∂K t x))
            ((hK.memLp_integral t (Lp.memLp w)).2.toLp (fun x => ∫ y, w y ∂K t x)),
          (hK.memLp_integral t (Lp.memLp v)).2.coeFn_toLp,
          (hK.memLp_integral t (Lp.memLp w)).2.coeFn_toLp,
          (hK.integral_congr t (Lp.memLp (v + w)) (Lp.coeFn_add v w)).2.2,
          hK.ae_integrable t (Lp.memLp v), hK.ae_integrable t (Lp.memLp w)]
          with x hsum hadd hv hw hrep hiv hiw
        rw [hsum, hadd, Pi.add_apply, hv, hw, hrep]
        exact integral_add hiv hiw
      map_smul' := by
        intro c v
        apply Lp.ext
        filter_upwards [(hK.memLp_integral t (Lp.memLp (c • v))).2.coeFn_toLp,
          Lp.coeFn_smul c
            ((hK.memLp_integral t (Lp.memLp v)).2.toLp (fun x => ∫ y, v y ∂K t x)),
          (hK.memLp_integral t (Lp.memLp v)).2.coeFn_toLp,
          (hK.integral_congr t (Lp.memLp (c • v)) (Lp.coeFn_smul c v)).2.2] with x hsum hsmul hv hrep
        change _ = (c • ((hK.memLp_integral t (Lp.memLp v)).2.toLp (fun x => ∫ y, v y ∂K t x))) x
        rw [hsum, hsmul, Pi.smul_apply, hv, hrep]
        exact integral_smul c v }
    1 (fun v => by
      change ‖(hK.memLp_integral t (Lp.memLp v)).2.toLp (fun x => ∫ y, v y ∂K t x)‖ ≤ 1 * ‖v‖
      simpa only [one_mul, Lp.toLp_coeFn] using (hK.norm_integral_le t (Lp.memLp v)).2)

/-- The constructed L² contraction acts by kernel integration on every L²
representative, as required in `pr:bfP3`. -/
theorem IsStationaryMarkovSemigroup.operator_coe (hK : IsStationaryMarkovSemigroup P K)
    (t : ℝ≥0) {f : X → ℝ} (hf : MemLp f 2 (P : Measure X)) :
    (∀ᵐ x ∂(P : Measure X), Integrable f (K t x)) ∧
    (hK.operator t (hf.toLp f) : X → ℝ) =ᵐ[(P : Measure X)]
      (fun x => ∫ y, f y ∂K t x) := by
  refine ⟨hK.ae_integrable t hf, ?_⟩
  exact ((hK.memLp_integral t (Lp.memLp (hf.toLp f))).2.coeFn_toLp).trans
    (hK.integral_congr t (Lp.memLp (hf.toLp f)) hf.coeFn_toLp).2.2

/-- The kernel operator has norm at most one, as used in `pr:bfP3`. -/
theorem IsStationaryMarkovSemigroup.operator_norm (hK : IsStationaryMarkovSemigroup P K)
    (t : ℝ≥0) : ‖hK.operator t‖ ≤ 1 := by
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem operator_apply_ae (hK : IsStationaryMarkovSemigroup P K)
    (t : ℝ≥0) (v : Lp ℝ 2 (P : Measure X)) :
    (∀ᵐ x ∂(P : Measure X), Integrable v (K t x)) ∧
    (hK.operator t v : X → ℝ) =ᵐ[(P : Measure X)] (fun x => ∫ y, v y ∂K t x) :=
  ⟨hK.ae_integrable t (Lp.memLp v), (hK.memLp_integral t (Lp.memLp v)).2.coeFn_toLp⟩

/-- The transition kernels compose according to their elapsed times.
This is the kernel semigroup step in `pr:bfP3`. -/
theorem IsStationaryMarkovSemigroup.comp_eq (hK : IsStationaryMarkovSemigroup P K)
    (s t : ℝ≥0) : K (s + t) = (K t) ∘ₖ (K s) := by
  let : IsMarkovKernel (K s) := hK.1 s
  let : IsMarkovKernel (K t) := hK.1 t
  let : IsMarkovKernel (K (s + t)) := hK.1 (s + t)
  -- Convert the real-valued Chapman–Kolmogorov identity to measure equality.
  ext x A hA
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have hr := integral_toReal ((K t).measurable_coe hA).aemeasurable
    (ae_of_all (K s x) fun y => measure_lt_top (K t y) A)
  rw [← Kernel.comp_apply' (K t) (K s) x hA] at hr
  exact (hK.2.2.2.1 s t x A hA).2.trans hr

/-- The L² kernel operator at zero is the identity, as used in `pr:bfP3`. -/
theorem IsStationaryMarkovSemigroup.operator_zero [MeasurableSingletonClass X]
    (hK : IsStationaryMarkovSemigroup P K) : hK.operator 0 = 1 := by
  ext v
  filter_upwards [(operator_apply_ae hK 0 v).2] with x hx
  change (hK.operator 0 v : X → ℝ) x = v x
  simpa only [hK.2.2.1 x, integral_dirac] using hx

/-- The L² kernel operators satisfy the semigroup law in `pr:bfP3`. -/
theorem IsStationaryMarkovSemigroup.operator_add (hK : IsStationaryMarkovSemigroup P K)
    (s t : ℝ≥0) : hK.operator (s + t) = (hK.operator t).comp (hK.operator s) := by
  ext v
  -- Use the reversed time order, which is equal by commutativity of addition.
  have hc : K (s + t) = (K s) ∘ₖ (K t) := by
    rw [add_comm s t, hK.comp_eq t s]
  filter_upwards [(operator_apply_ae hK (s + t) v).2,
    (operator_apply_ae hK t (hK.operator s v)).2,
    (hK.integral_congr t (Lp.memLp (hK.operator s v)) (operator_apply_ae hK s v).2).2.2,
    hK.ae_integrable (s + t) (Lp.memLp v)] with x hst ht hrep hi
  change (hK.operator (s + t) v : X → ℝ) x =
    (hK.operator t (hK.operator s v) : X → ℝ) x
  rw [hst, ht, hrep]
  rw [hc] at hi ⊢
  exact Kernel.integral_comp hi

end

variable [MeasurableSpace X] {P : ProbabilityMeasure X} {K : ℝ≥0 → Kernel X X}

/-- Bounded continuous tests converge strongly at zero under stochastic
continuity. This is the dominated convergence step in `pr:bfP3`. -/
theorem IsStationaryMarkovSemigroup.operator_tendsto_bounded
    [MetricSpace X] [BorelSpace X]
    (hK : IsStationaryMarkovSemigroup P K) (b : X →ᵇ ℝ) :
    Tendsto (fun t : ℝ≥0 => hK.operator t
      ((b.memLp_top (μ := (P : Measure X))).mono_exponent (by simp) |>.toLp b))
      (nhdsWithin 0 (Ioi 0))
      (𝓝 ((b.memLp_top (μ := (P : Measure X))).mono_exponent (by simp) |>.toLp b)) := by
  let hb : MemLp b 2 (P : Measure X) :=
    (b.memLp_top (μ := (P : Measure X))).mono_exponent (by simp)
  let v := hb.toLp b
  let F := fun t : ℝ≥0 => fun x => (∫ y, b y ∂K t x) - b x
  -- Uniform boundedness dominates the squared differences.
  have hbound : ∀ t x, ‖F t x‖ ≤ 2 * ‖b‖ := by
    intro t x
    let : IsMarkovKernel (K t) := hK.1 t
    have hi : ‖∫ y, b y ∂K t x‖ ≤ ‖b‖ := by
      simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
        norm_integral_le_of_norm_le_const (ae_of_all (K t x) b.norm_coe_le_norm)
    exact (norm_sub_le _ _).trans (by linarith [b.norm_coe_le_norm x])
  have hlim : Tendsto (fun t => ∫ x, F t x ^ 2 ∂(P : Measure X))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hm : ∀ t, AEStronglyMeasurable (fun x => F t x ^ 2) (P : Measure X) := by
      intro t
      exact ((hK.memLp_integral t hb).2.aestronglyMeasurable.sub
        hb.aestronglyMeasurable).pow 2
    have hd := tendsto_integral_filter_of_dominated_convergence
      (μ := (P : Measure X)) (f := fun _ => (0 : ℝ)) (fun _ => (2 * ‖b‖) ^ 2)
      (Eventually.of_forall hm) (Eventually.of_forall fun t => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        simpa only [Real.norm_eq_abs, sq_abs] using
          pow_le_pow_left₀ (norm_nonneg _) (hbound t x) 2)
      (integrable_const _) (ae_of_all _ fun x => by
        have ht := ((hK.2.2.2.2.2 b x).2.sub_const (b x)).pow 2
        simpa only [sub_self, zero_pow (by decide : 2 ≠ 0)] using ht)
    simpa only [integral_zero] using hd
  have heq : ∀ t, ‖hK.operator t v - v‖ ^ 2 = ∫ x, F t x ^ 2 ∂(P : Measure X) := by
    intro t
    have hv := Lp.memLp (hK.operator t v - v)
    have hn := (norm_sq_toLp _ hv).2
    rw [Lp.toLp_coeFn] at hn
    rw [hn]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (hK.operator t v) v, (hK.operator_coe t hb).2,
      hb.coeFn_toLp] with x hsub ht hx
    dsimp only [v] at hsub ⊢
    simp only [hsub, Pi.sub_apply, ht, hx, F]
  have hn : Tendsto (fun t => ‖hK.operator t v - v‖) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hh := hlim.sqrt
    simpa only [← heq, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hh
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn

/-- Contraction and bounded continuous density extend strong convergence at zero
from tests to all L² inputs in `pr:bfP3`. -/
theorem IsStationaryMarkovSemigroup.operator_tendsto_zero
    [MetricSpace X] [BorelSpace X] [PolishSpace X]
    (hK : IsStationaryMarkovSemigroup P K) (v : Lp ℝ 2 (P : Measure X)) :
    Tendsto (fun t : ℝ≥0 => hK.operator t v) (nhdsWithin 0 (Ioi 0)) (𝓝 v) := by
  -- The common contraction bound makes the family equicontinuous in its input.
  have he : Equicontinuous (fun t : ℝ≥0 => hK.operator t) := by
    intro w
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    refine ⟨ε, hε, fun z hz t => ?_⟩
    have hl : LipschitzWith 1 (hK.operator t) :=
      ContinuousLinearMap.lipschitzWith_of_opNorm_le (hK.operator_norm t)
    have hd : dist (hK.operator t w) (hK.operator t z) ≤ dist z w := by
      simpa only [NNReal.coe_one, one_mul, dist_comm w z] using hl.dist_le_mul w z
    exact hd.trans_lt hz
  have hs := he.isClosed_setOfPred_tendsto (l := nhdsWithin 0 (Ioi 0)) continuous_id
  -- The closed convergence set contains the dense range of bounded continuous tests.
  apply closure_minimal (s := Set.range (BoundedContinuousFunction.toLp 2 (P : Measure X) ℝ)) ?_ hs
    (BoundedContinuousFunction.toLp_denseRange (p := 2) (E := ℝ) (P : Measure X) ℝ (by norm_num) v)
  rintro w ⟨b, rfl⟩
  let hb : MemLp b 2 (P : Measure X) :=
    (b.memLp_top (μ := (P : Measure X))).mono_exponent (by simp)
  have hbEq : BoundedContinuousFunction.toLp 2 (P : Measure X) ℝ b = hb.toLp b := by
    apply Lp.ext
    exact (BoundedContinuousFunction.coeFn_toLp 2 (P : Measure X) ℝ b).trans hb.coeFn_toLp.symm
  rw [hbEq]
  exact hK.operator_tendsto_bounded b

/-- The kernel semigroup is strongly continuous at every elapsed time.
This is the semigroup extension of continuity at zero in `pr:bfP3`. -/
theorem IsStationaryMarkovSemigroup.operator_continuous
    [MetricSpace X] [BorelSpace X] [PolishSpace X]
    (hK : IsStationaryMarkovSemigroup P K) (v : Lp ℝ 2 (P : Measure X)) :
    Continuous (fun t : ℝ≥0 => hK.operator t v) := by
  -- Include the identity time in the right-hand continuity statement.
  have hz : ContinuousAt (fun t : ℝ≥0 => hK.operator t v) 0 := by
    have hw : ContinuousWithinAt (fun t : ℝ≥0 => hK.operator t v) (Ioi 0) 0 := by
      simpa only [ContinuousWithinAt, hK.operator_zero, one_apply_eq_self]
        using hK.operator_tendsto_zero v
    have hw' := continuousWithinAt_Ioi_iff_Ici.mp hw
    have he : Ici (0 : ℝ≥0) = univ := by ext t; simp
    rwa [he, continuousWithinAt_univ] at hw'
  have hz' : Tendsto (fun t : ℝ≥0 => hK.operator t v) (𝓝 0) (𝓝 v) := by
    simpa only [hK.operator_zero, one_apply_eq_self] using hz.tendsto
  apply continuous_iff_continuousAt.mpr
  intro a
  -- On each side of a, contraction bounds the change by the increment at zero.
  have hbound : ∀ t : ℝ≥0, dist (hK.operator t v) (hK.operator a v) ≤
      dist (hK.operator (t - a) v) v + dist (hK.operator (a - t) v) v := by
    intro t
    rcases le_total a t with h | h
    · have he : t = (t - a) + a := (tsub_add_cancel_of_le h).symm
      have hl : LipschitzWith 1 (hK.operator a) :=
        ContinuousLinearMap.lipschitzWith_of_opNorm_le (hK.operator_norm a)
      have hd := hl.dist_le_mul (hK.operator (t - a) v) v
      have hop : hK.operator t v = hK.operator a (hK.operator (t - a) v) := by
        conv_lhs => rw [he, hK.operator_add]
        rfl
      rw [hop]
      have hd' : dist (hK.operator a (hK.operator (t - a) v)) (hK.operator a v) ≤
          dist (hK.operator (t - a) v) v := by
        simpa only [NNReal.coe_one, one_mul] using hd
      exact hd'.trans (le_add_of_nonneg_right dist_nonneg)
    · have he : a = (a - t) + t := (tsub_add_cancel_of_le h).symm
      have hl : LipschitzWith 1 (hK.operator t) :=
        ContinuousLinearMap.lipschitzWith_of_opNorm_le (hK.operator_norm t)
      have hd := hl.dist_le_mul (hK.operator (a - t) v) v
      have hop : hK.operator a v = hK.operator t (hK.operator (a - t) v) := by
        conv_lhs => rw [he, hK.operator_add]
        rfl
      rw [hop, dist_comm]
      have hd' : dist (hK.operator t (hK.operator (a - t) v)) (hK.operator t v) ≤
          dist (hK.operator (a - t) v) v := by
        simpa only [NNReal.coe_one, one_mul] using hd
      exact hd'.trans (le_add_of_nonneg_left dist_nonneg)
  have hp : Tendsto (fun t : ℝ≥0 => t - a) (𝓝 a) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ≥0 => t - a) := by fun_prop
    simpa only [tsub_self] using (hc.continuousAt (x := a)).tendsto
  have hm : Tendsto (fun t : ℝ≥0 => a - t) (𝓝 a) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ≥0 => a - t) := by fun_prop
    simpa only [tsub_self] using (hc.continuousAt (x := a)).tendsto
  have hd := ((hz'.comp hp).dist (tendsto_const_nhds (x := v))).add
    ((hz'.comp hm).dist (tendsto_const_nhds (x := v)))
  change Tendsto (fun t => hK.operator t v) (𝓝 a) (𝓝 (hK.operator a v))
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) hbound (by simpa only [Function.comp_apply, dist_self, add_zero] using hd)

/-- An invariant stochastically continuous Markov semigroup induces a strongly
continuous contraction semigroup on L², as used in `pr:bfP3`. -/
theorem kernel_L2_semigroup
    [MetricSpace X] [BorelSpace X] [PolishSpace X]
    (P : ProbabilityMeasure X) (K : ℝ≥0 → Kernel X X)
    (hK : IsStationaryMarkovSemigroup P K) :
    ∃ U : ℝ≥0 → Lp ℝ 2 (P : Measure X) →L[ℝ] Lp ℝ 2 (P : Measure X),
      U 0 = 1 ∧
      (∀ s t, U (s + t) = (U t).comp (U s)) ∧
      (∀ t, ‖U t‖ ≤ 1) ∧
      (∀ v, Continuous (fun t => U t v)) ∧
      ∀ t (f : X → ℝ) (hf : MemLp f 2 (P : Measure X)),
        (∀ᵐ x ∂(P : Measure X), Integrable f (K t x)) ∧
        (fun x => ∫ y, f y ∂K t x) =ᵐ[(P : Measure X)]
          (U t (hf.toLp f) : X → ℝ) := by
  exact ⟨hK.operator, hK.operator_zero, hK.operator_add, hK.operator_norm,
    hK.operator_continuous, fun t _ hf => ⟨hK.ae_integrable t hf, (hK.operator_coe t hf).2.symm⟩⟩

end ErgodicTheory
