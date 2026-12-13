module

public import KPZHorizon.OCY.BoundaryTruncation
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Abstract boundary product integrals for H `lem:L1conv_bd` and KH-E51. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace KPZHorizon

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- H `lem:L1conv_bd`: a finite weighted mean mass makes the boundary
product integrable on the product space, using independence in each spatial section. -/
theorem boundary_product_integrable [IsProbabilityMeasure P]
    {f K : Ω → ℝ → ℝ} {w : ℝ → ℝ}
    (hf : Measurable (Function.uncurry f)) (hK : Measurable (Function.uncurry K))
    (hf0 : ∀ ω x, 0 ≤ f ω x) (hK0 : ∀ x, ∀ᵐ ω ∂P, 0 ≤ K ω x)
    (hfi : ∀ x, Integrable (fun ω => f ω x) P)
    (hKi : ∀ x, Integrable (fun ω => K ω x) P)
    (hind : ∀ x, IndepFun (fun ω => f ω x) (fun ω => K ω x) P)
    (hmean : ∀ x, (∫ ω, f ω x ∂P) ≤ w x)
    (hmass : Integrable (fun x => w x * ∫ ω, K ω x ∂P)) :
    Integrable (fun z : Ω × ℝ => f z.1 z.2 * K z.1 z.2) (P.prod volume) := by
  have hprod : StronglyMeasurable (fun z : Ω × ℝ => f z.1 z.2 * K z.1 z.2) :=
    (hf.mul hK).stronglyMeasurable
  have hsection (x : ℝ) : Integrable (fun ω => f ω x * K ω x) P :=
    (hind x).integrable_mul (hfi x) (hKi x)
  -- Tonelli reduces product integrability to an integral of section norms.
  apply (integrable_prod_iff' hprod.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall hsection, ?_⟩
  have heq (x : ℝ) : (∫ ω, ‖f ω x * K ω x‖ ∂P) =
      (∫ ω, f ω x ∂P) * ∫ ω, K ω x ∂P := by
    calc
      _ = ∫ ω, f ω x * K ω x ∂P := integral_congr_ae (by
        filter_upwards [hK0 x] with ω hω
        exact Real.norm_of_nonneg (mul_nonneg (hf0 ω x) hω))
      _ = _ := (hind x).integral_fun_mul_eq_mul_integral
        (hfi x).aestronglyMeasurable (hKi x).aestronglyMeasurable
  apply hmass.mono' hprod.norm.integral_prod_left'.aestronglyMeasurable
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _), heq]
    exact mul_le_mul_of_nonneg_right (hmean x) (integral_nonneg_of_ae (hK0 x))

/-- H `lem:L1conv_bd`, KH-E51: positive boundary data with an exponential
first-moment bound transfer pointwise kernel L¹ convergence to L¹ convergence
of spatial product integrals. Separate independence from each kernel suffices.
All prelimit integrals are measurable real functions, including early indices;
their integrability and spatial representations hold eventually. -/
theorem boundary_product_l1_tendsto [IsProbabilityMeasure P]
    {f K : Ω → ℝ → ℝ} {KN : ℕ+ → Ω → ℝ → ℝ}
    (hf : Measurable (Function.uncurry f))
    (hK : Measurable (Function.uncurry K))
    (hKN : ∀ N, Measurable (Function.uncurry (KN N)))
    (hf0 : ∀ ω x, 0 < f ω x)
    (hfi : ∀ x, Integrable (fun ω => f ω x) P)
    (hKi : ∀ x, Integrable (fun ω => K ω x) P)
    (hKNi : ∀ N x, Integrable (fun ω => KN N ω x) P)
    (hK0 : ∀ x, ∀ᵐ ω ∂P, 0 ≤ K ω x)
    (hKN0 : ∀ N x, ∀ᵐ ω ∂P, 0 ≤ KN N ω x)
    (hind : ∀ x, IndepFun (fun ω => f ω x) (fun ω => K ω x) P)
    (hindN : ∀ N x, IndepFun (fun ω => f ω x) (fun ω => KN N ω x) P)
    (hconv : ∀ x, Tendsto (fun N => ∫ ω, |KN N ω x - K ω x| ∂P) atTop (𝓝 0))
    (α : ℝ) (hα : 0 < α)
    (hmean : ∀ x, (∫ ω, f ω x ∂P) ≤ Real.exp (α * |x|))
    (hmass : Integrable (fun x => Real.exp (α * |x|) * ∫ ω, K ω x ∂P))
    (hmassN : ∀ᶠ N in atTop,
      Integrable (fun x => Real.exp (α * |x|) * ∫ ω, KN N ω x ∂P))
    (hmeanconv : Tendsto (fun N => ∫ x, Real.exp (α * |x|) *
      |(∫ ω, KN N ω x ∂P) - ∫ ω, K ω x ∂P|) atTop (𝓝 0)) :
    let U : ℕ+ → Ω → ℝ := fun N ω => ∫ x, f ω x * KN N ω x
    let V : Ω → ℝ := fun ω => ∫ x, f ω x * K ω x
    (∀ N, Measurable (U N)) ∧ Integrable V P ∧
      (∀ᵐ ω ∂P, Integrable (fun x => f ω x * K ω x)) ∧
      (∀ᶠ N in atTop,
        (∀ᵐ ω ∂P, Integrable (fun x => f ω x * KN N ω x)) ∧
        Integrable (U N) P ∧ Integrable (fun ω => |U N ω - V ω|) P) ∧
      Tendsto (fun N => ∫ ω, |U N ω - V ω| ∂P) atTop (𝓝 0) := by
  let w : ℝ → ℝ := fun x => Real.exp (α * |x|)
  let p : ℝ → ℝ := fun x => ∫ ω, K ω x ∂P
  let pN : ℕ+ → ℝ → ℝ := fun N x => ∫ ω, KN N ω x ∂P
  let G : ℕ+ → ℝ → ℝ := fun N x => ∫ ω, |KN N ω x - K ω x| ∂P
  let m : ℕ → ℝ → ℝ := fun M x => ∫ ω, max (f ω x - M) 0 ∂P
  let H : ℕ+ → ℝ → ℝ := fun N x => ∫ ω, f ω x * |KN N ω x - K ω x| ∂P
  let U : ℕ+ → Ω → ℝ := fun N ω => ∫ x, f ω x * KN N ω x
  let V : Ω → ℝ := fun ω => ∫ x, f ω x * K ω x
  change (∀ N, Measurable (U N)) ∧ Integrable V P ∧ _
  have hw (x : ℝ) : 1 ≤ w x := Real.one_le_exp (mul_nonneg hα.le (abs_nonneg x))
  have hp0 (x : ℝ) : 0 ≤ p x := integral_nonneg_of_ae (hK0 x)
  have hpN0 (N : ℕ+) (x : ℝ) : 0 ≤ pN N x := integral_nonneg_of_ae (hKN0 N x)
  have hfm (x : ℝ) : 0 ≤ᵐ[P] fun ω => f ω x :=
    Eventually.of_forall fun ω => (hf0 ω x).le
  have hpm : StronglyMeasurable p := hK.stronglyMeasurable.integral_prod_left'
  have hGm (N : ℕ+) : StronglyMeasurable (G N) := by
    have hdiffm : StronglyMeasurable (fun z : Ω × ℝ => KN N z.1 z.2 - K z.1 z.2) :=
      ((hKN N).sub hK).stronglyMeasurable
    simpa only [Real.norm_eq_abs] using hdiffm.norm.integral_prod_left' (μ := P)
  have hm (M : ℕ) : StronglyMeasurable (m M) :=
    ((hf.sub measurable_const).max measurable_const).stronglyMeasurable.integral_prod_left'
  -- Separate independence and weighted masses give all product integrability claims.
  have hprod := boundary_product_integrable hf hK (fun ω x => (hf0 ω x).le)
    hK0 hfi hKi hind hmean hmass
  have hprodN : ∀ᶠ N in atTop,
      Integrable (fun z : Ω × ℝ => f z.1 z.2 * KN N z.1 z.2) (P.prod volume) := by
    filter_upwards [hmassN] with N hN
    exact boundary_product_integrable hf (hKN N) (fun ω x => (hf0 ω x).le)
      (hKN0 N) hfi (hKNi N) (hindN N) hmean hN
  have hUi (N : ℕ+) : Measurable (U N) :=
    (hf.mul (hKN N)).stronglyMeasurable.integral_prod_right'.measurable
  have hVi : Integrable V P := hprod.integral_prod_left
  have hspatial : ∀ᵐ ω ∂P, Integrable (fun x => f ω x * K ω x) := hprod.prod_right_ae
  have hevent : ∀ᶠ N in atTop,
      (∀ᵐ ω ∂P, Integrable (fun x => f ω x * KN N ω x)) ∧
        Integrable (U N) P ∧ Integrable (fun ω => |U N ω - V ω|) P := by
    filter_upwards [hprodN] with N hN
    exact ⟨hN.prod_right_ae, hN.integral_prod_left, (hN.integral_prod_left.sub hVi).abs⟩
  refine ⟨hUi, hVi, hspatial, hevent, ?_⟩
  -- The kernel difference has vanishing spatial first moment after clipping at 2p.
  have hGb (N : ℕ+) (x : ℝ) : G N x ≤ pN N x + p x := by
    rw [← integral_add (hKNi N x) (hKi x)]
    apply integral_mono_ae (hKNi N x |>.sub (hKi x) |>.abs)
      ((hKNi N x).add (hKi x))
    filter_upwards [hKN0 N x, hK0 x] with ω hN h
    change |KN N ω x - K ω x| ≤ KN N ω x + K ω x
    simpa only [abs_of_nonneg hN, abs_of_nonneg h] using abs_sub (KN N ω x) (K ω x)
  obtain ⟨hGi, hGt⟩ := boundary_kernel_difference_tendsto hw hp0 hpN0
    hpm.aestronglyMeasurable (fun N => (hGm N).aestronglyMeasurable)
    (fun N x => integral_nonneg fun _ => abs_nonneg _) hGb hconv hmass hmassN hmeanconv
  -- Remove the data tail, first under P and then in the spatial variable.
  have htail (x : ℝ) := boundary_tail_mean_tendsto (hfi x) (hfm x)
  have hm0 (M : ℕ) (x : ℝ) : 0 ≤ m M x := (htail x).2.1 M |>.1
  have hmb (M : ℕ) (x : ℝ) : m M x ≤ w x := ((htail x).2.1 M).2.trans (hmean x)
  obtain ⟨hmpi, hmpt⟩ := boundary_weighted_tail_tendsto hp0 hm0 hmb
    (fun M => ((hm M).mul hpm).aestronglyMeasurable) hmass (fun x => (htail x).2.2)
  -- The full product difference is integrable before applying Fubini.
  have hprodDiff : ∀ᶠ N in atTop, Integrable (fun z : Ω × ℝ =>
      f z.1 z.2 * |KN N z.1 z.2 - K z.1 z.2|) (P.prod volume) := by
    filter_upwards [hprodN] with N hN
    apply (hN.sub' hprod).abs.congr
    exact Eventually.of_forall fun z => by
      change |f z.1 z.2 * KN N z.1 z.2 - f z.1 z.2 * K z.1 z.2| = _
      rw [← mul_sub, abs_mul, abs_of_pos (hf0 z.1 z.2)]
  have hHi : ∀ᶠ N in atTop, Integrable (H N) :=
    hprodDiff.mono fun _ h => h.integral_prod_right
  have hweightedDiff : ∀ᶠ N in atTop, Integrable (fun x => w x * |pN N x - p x|) := by
    filter_upwards [hmassN] with N hN
    change Integrable (fun x => w x * pN N x) at hN
    have hmass' : Integrable (fun x => w x * p x) := hmass
    apply (hN.sub hmass').abs.congr
    exact Eventually.of_forall fun x => by
      simp only [Pi.sub_apply, ← mul_sub, abs_mul,
        abs_of_nonneg (le_trans zero_le_one (hw x))]
  have hestimate : ∀ᶠ N in atTop, ∀ M : ℕ,
      (∫ x, H N x) ≤ (M : ℝ) * (∫ x, G N x) +
        2 * (∫ x, m M x * p x) + ∫ x, w x * |pN N x - p x| := by
    filter_upwards [hHi, hGi, hweightedDiff] with N hHN hGN hdN M
    have hbound (x : ℝ) : H N x ≤ (M : ℝ) * G N x +
        2 * (m M x * p x) + w x * |pN N x - p x| := by
      have ht := boundary_truncation_estimate (hfi x) (hKNi N x) (hKi x)
        (hfm x) (hKN0 N x) (hK0 x) (hindN N x) (hind x) (M : ℝ) (Nat.cast_nonneg M)
      have hdiff := mul_le_mul_of_nonneg_left (le_abs_self (pN N x - p x)) (hm0 M x)
      have hwgt := mul_le_mul_of_nonneg_right (hmb M x) (abs_nonneg (pN N x - p x))
      change H N x ≤ (M : ℝ) * G N x + m M x * (pN N x + p x) at ht
      nlinarith only [ht, hdiff, hwgt]
    have hi := integral_mono_ae hHN
      (((hGN.const_mul (M : ℝ)).add ((hmpi M).const_mul 2)).add hdN)
      (Eventually.of_forall hbound)
    rw [integral_add' ((hGN.const_mul (M : ℝ)).add ((hmpi M).const_mul 2)) hdN,
      integral_add' (hGN.const_mul (M : ℝ)) ((hmpi M).const_mul 2),
      integral_const_mul, integral_const_mul] at hi
    exact hi
  -- Choose the truncation level first, and only then let the kernel index grow.
  have hHt : Tendsto (fun N => ∫ x, H N x) atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall fun N => ha.trans_le (integral_nonneg fun x =>
        integral_nonneg fun ω => mul_nonneg (hf0 ω x).le (abs_nonneg _))
    · intro b hb
      obtain ⟨M, hM⟩ := ((hmpt.const_mul 2).eventually_lt_const
        (show 2 * 0 < b / 2 by linarith)).exists
      have hc : Tendsto (fun N => (M : ℝ) * (∫ x, G N x) +
          ∫ x, w x * |pN N x - p x|) atTop (𝓝 0) := by
        simpa only [mul_zero, add_zero] using (hGt.const_mul (M : ℝ)).add hmeanconv
      filter_upwards [hestimate, hc.eventually_lt_const (show 0 < b / 2 by linarith)]
        with N hN hcN
      linarith only [hN M, hM, hcN]
  -- Fubini and the integral triangle inequality transfer this estimate to U-V.
  apply squeeze_zero' (Eventually.of_forall fun N => integral_nonneg fun _ => abs_nonneg _)
    (g := fun N => ∫ x, H N x) _ hHt
  filter_upwards [hprodDiff, hevent] with N hdiff hNe
  calc
    (∫ ω, |U N ω - V ω| ∂P) ≤
        ∫ ω, (∫ x, f ω x * |KN N ω x - K ω x|) ∂P := by
      apply integral_mono_ae hNe.2.2 hdiff.integral_prod_left
      filter_upwards [hNe.1, hspatial] with ω hωN hω
      dsimp only [U, V]
      rw [← integral_sub hωN hω]
      calc
        _ ≤ ∫ x, |f ω x * KN N ω x - f ω x * K ω x| := abs_integral_le_integral_abs
        _ = _ := integral_congr_ae (Eventually.of_forall fun x => by
          change |f ω x * KN N ω x - f ω x * K ω x| = _
          rw [← mul_sub, abs_mul, abs_of_pos (hf0 ω x)])
    _ = ∫ x, H N x := integral_integral_swap hdiff

end KPZHorizon

end
