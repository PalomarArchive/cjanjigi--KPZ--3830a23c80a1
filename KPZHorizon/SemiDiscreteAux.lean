module

public import PathLaws.Polymer.SemiDiscrete.Boundary
public import PathLaws.Queues.Basic
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! # Boundary convolution for the semi-discrete polymer

Source: H `Zcomp`, `Zf`, and the induction computation of `prop:OCYinvar`.
The nonnegative Fubini argument keeps both the integrability implication and
its converse, needed to construct the next boundary domain from a queue.
-/

open MeasureTheory Set
open PathLaws.Queues PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

/-- H `prop:OCYinvar`: for a nonnegative measurable function whose sections are
integrable, Tonelli identifies product integrability with integrability of the
section integrals. -/
theorem nonneg_integrable_prod_iff {f : ℝ × ℝ → ℝ} (hm : StronglyMeasurable f)
    (hp : ∀ p, 0 ≤ f p) (hi : ∀ x, Integrable (fun w => f (x, w))) :
    Integrable f (volume.prod volume) ↔ Integrable (fun x => ∫ w, f (x, w)) := by
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  have he : (fun x => ∫ w, ‖f (x, w)‖) = (fun x => ∫ w, f (x, w)) := by
    funext x
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun w => Real.norm_of_nonneg (hp (x, w))
  rw [he]
  exact and_iff_right (Filter.Eventually.of_forall hi)

/-- H `prop:OCYinvar`, induction computation: `Zcomp` and nonnegative Fubini
identify the next boundary domain and its value with the final-layer convolution. -/
theorem boundary_succ_convolution (β : InverseTemperature) (B : Environment) (n : ℕ)
    (f : C(ℝ, ℝ)) (hf : ∀ x, 0 ≤ f x)
    (h : boundary_path_domain B β (n : ℤ) f) (y : ℝ) :
    (boundary_domain B β ((n : ℤ) + 1) f y ↔
      IntegrableOn (fun w : ℝ => Real.exp (β.1 * (B ((n : ℤ) + 1) y -
        B ((n : ℤ) + 1) w)) * (zBoundary B β (n : ℤ) f w (h w)).1) (Iic y)) ∧
    ∀ hn : boundary_domain B β ((n : ℤ) + 1) f y,
      (zBoundary B β ((n : ℤ) + 1) f y hn).1 =
        ∫ w in Iic y, Real.exp (β.1 * (B ((n : ℤ) + 1) y - B ((n : ℤ) + 1) w)) *
          (zBoundary B β (n : ℤ) f w (h w)).1 := by
  classical
  -- Work on the ordered region x ≤ w ≤ y. The minimum only supplies a
  -- continuous kernel extension for the measurability argument.
  let K := fun (r : ℤ) (hr : 0 ≤ r) (x w : ℝ) =>
    (zSd B β ⟨(0, r), hr⟩ ⟨(min x w, w), min_le_right _ _⟩).1
  have hK (r : ℤ) (hr : 0 ≤ r) : Continuous (fun p : ℝ × ℝ => K r hr p.1 p.2) :=
    continuous_zSd_min B β _
  have hKe (r : ℤ) (hr : 0 ≤ r) (x w : ℝ) (hxw : x ≤ w) :
      K r hr x w = (zSd B β ⟨(0, r), hr⟩ ⟨(x, w), hxw⟩).1 := by
    have he : (⟨(min x w, w), min_le_right _ _⟩ : OrderedEndpoints) =
        ⟨(x, w), hxw⟩ := Subtype.ext (Prod.ext (min_eq_left hxw) rfl)
    exact congrArg (fun xy : OrderedEndpoints => (zSd B β ⟨(0, r), hr⟩ xy).1) he
  let E := fun w : ℝ => Real.exp (β.1 * (B ((n : ℤ) + 1) y - B ((n : ℤ) + 1) w))
  have hE : Continuous E := by fun_prop
  let D : Set (ℝ × ℝ) := {p | p.1 ≤ p.2 ∧ p.2 ≤ y}
  have hD : MeasurableSet D :=
    (isClosed_le continuous_fst continuous_snd).measurableSet.inter (isClosed_le continuous_snd continuous_const).measurableSet
  let F := D.indicator (fun p => f p.1 * (E p.2 * K n (by omega) p.1 p.2))
  have hm : StronglyMeasurable F :=
    ((f.continuous.comp continuous_fst).mul
      ((hE.comp continuous_snd).mul (hK n (by omega)))).stronglyMeasurable.indicator hD
  have hp (p : ℝ × ℝ) : 0 ≤ F p :=
    indicator_nonneg (fun q _ => mul_nonneg (hf q.1)
      (mul_nonneg (Real.exp_pos _).le (zSd_nonneg_provider B β _ _))) p
  -- `Zcomp`: integrate the final jump w over [x,y] to recover the next kernel.
  have hsx (x : ℝ) : (fun w => F (x, w)) =
      (Icc x y).indicator (fun w => f x * (E w * K n (by omega) x w)) := by
    funext w
    simp only [F, D, indicator_apply, mem_ofPred_eq, mem_Icc]
  have hix (x : ℝ) : Integrable (fun w => F (x, w)) := by
    rw [hsx]
    exact ((hE.mul ((hK n (by omega)).comp
      (continuous_const.prodMk continuous_id))).const_mul (f x)).continuousOn.integrableOn_compact
        isCompact_Icc |>.integrable_indicator measurableSet_Icc
  have hcomp (x : ℝ) (hxy : x ≤ y) : K ((n : ℤ) + 1) (by omega) x y =
      ∫ w in Icc x y, E w * K n (by omega) x w := by
    have hc := (zSd_comp_set B β 0 ((n : ℤ) + 1) ((n : ℤ) + 1)
      (by omega) le_rfl x y hxy).2
    rw [hKe _ _ x y hxy]
    refine hc.trans ?_
    apply setIntegral_congr_fun measurableSet_Icc
    intro w hw
    simp only []
    rw [zSd_same_level_provider B β ((n : ℤ) + 1) _]
    dsimp only [Subtype.coe_mk, Prod.fst, Prod.snd]
    rw [min_eq_left hw.2]
    have hl : (⟨(0, (n : ℤ) + 1 - 1), by omega⟩ : LevelInterval) =
        ⟨(0, n), by omega⟩ := Subtype.ext
          (Prod.ext rfl (show (n : ℤ) + 1 - 1 = (n : ℤ) by omega))
    exact congrArg (fun mn : LevelInterval => E w *
      (zSd B β mn ⟨(min x w, w), min_le_right _ _⟩).1) hl
  have hx (x : ℝ) : (∫ w, F (x, w)) =
      (Iic y).indicator (fun x => f x * K ((n : ℤ) + 1) (by omega) x y) x := by
    rw [hsx, integral_indicator measurableSet_Icc, integral_const_mul]
    by_cases hxy : x ≤ y
    · rw [indicator_of_mem (s := Iic y) hxy, hcomp x hxy]
    · rw [indicator_of_notMem (s := Iic y) hxy, Icc_eq_empty_of_lt (lt_of_not_ge hxy)]
      simp only [Measure.restrict_empty, integral_zero_measure, mul_zero]
  -- `Zf`: integrate the boundary coordinate x over (-∞,w] to recover
  -- the previous boundary value, leaving the final Brownian increment.
  have hsw (w : ℝ) : (fun x => F (x, w)) = if w ≤ y then
      (Iic w).indicator (fun x => E w * (f x * K n (by omega) x w)) else 0 := by
    funext x
    by_cases hw : w ≤ y <;> by_cases hxw : x ≤ w <;>
      simp only [F, D, indicator_apply, mem_ofPred_eq, hw, hxw, mem_Iic,
        and_self, false_and, and_false, ite_true, ite_false, Pi.zero_apply]
    ring
  have hiw (w : ℝ) : Integrable (fun x => F (x, w)) := by
    have hi : IntegrableOn (fun x => f x * K n (by omega) x w) (Iic w) := by
      rw [integrableOn_iff_comap_subtypeVal measurableSet_Iic]
      convert (h w).2 (by omega) using 1
      funext x
      exact congrArg (fun t => f x.1 * t) (hKe n (by omega) x.1 w x.2)
    rw [hsw]
    split_ifs
    · exact (integrable_indicator_iff measurableSet_Iic).mpr (hi.const_mul (E w))
    · exact integrable_zero _ _ _
  have hw (w : ℝ) : (∫ x, F (x, w)) =
      (Iic y).indicator (fun w => E w * (zBoundary B β n f w (h w)).1) w := by
    rw [hsw]
    by_cases hwy : w ≤ y
    · rw [ite_eq_left hwy, indicator_of_mem (s := Iic y) hwy, integral_indicator measurableSet_Iic,
        integral_const_mul, (zBoundary B β n f w (h w)).2.2 (by omega) |>.2]
      rw [← integral_subtype_comap measurableSet_Iic]
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x =>
        congrArg (fun t => f x.1 * t) (hKe n (by omega) x.1 w x.2)
    · rw [ite_eq_right hwy, indicator_of_notMem (s := Iic y) hwy]
      exact integral_zero _ _
  -- Tonelli in the two orders equates the next boundary domain with
  -- integrability of the convolution; this also proves the converse used by queues.
  have hnext : boundary_domain B β ((n : ℤ) + 1) f y ↔
      Integrable (fun x => (Iic y).indicator
        (fun x => f x * K ((n : ℤ) + 1) (by omega) x y) x) := by
    rw [integrable_indicator_iff measurableSet_Iic,
      integrableOn_iff_comap_subtypeVal measurableSet_Iic]
    have he : (fun x : Set.Iic y => f x.1 * K ((n : ℤ) + 1) (by omega) x.1 y) =
        boundaryWeight B β ((n : ℤ) + 1) (by omega) f y := by
      funext x
      exact congrArg (fun t => f x.1 * t) (hKe _ _ x.1 y x.2)
    change boundary_domain B β ((n : ℤ) + 1) f y ↔
      Integrable (fun x : Set.Iic y => f x.1 * K ((n : ℤ) + 1) (by omega) x.1 y) _
    rw [he]
    exact ⟨fun hn => hn.2 (by omega), fun hi => ⟨by omega, fun _ => hi⟩⟩
  have hprod : boundary_domain B β ((n : ℤ) + 1) f y ↔
      Integrable F (volume.prod volume) := by
    rw [nonneg_integrable_prod_iff hm hp hix]
    simp_rw [hx]
    exact hnext
  constructor
  · rw [hprod, ← integrable_swap_iff]
    rw [nonneg_integrable_prod_iff (hm.comp_measurable measurable_swap)
      (fun p => hp p.swap) hiw]
    change Integrable (fun w => ∫ x, F (x, w)) ↔ _
    have heq : (fun w => ∫ x, F (x, w)) =
        (Iic y).indicator (fun w => E w * (zBoundary B β n f w (h w)).1) := funext hw
    rw [heq]
    exact integrable_indicator_iff measurableSet_Iic
  · intro hn
    -- With product integrability established, Fubini exchanges x and w.
    have hz : (zBoundary B β ((n : ℤ) + 1) f y hn).1 = ∫ x, ∫ w, F (x, w) := by
      simp_rw [hx]
      rw [integral_indicator measurableSet_Iic,
        ← integral_subtype_comap measurableSet_Iic]
      rw [(zBoundary B β ((n : ℤ) + 1) f y hn).2.2 (by omega) |>.2]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x =>
        congrArg (fun t => f x.1 * t) (hKe _ _ x.1 y x.2).symm
    rw [hz, integral_integral_swap (f := fun x w => F (x, w)) (hprod.mp hn)]
    simp_rw [hw]
    exact integral_indicator measurableSet_Iic

end KPZHorizon
