module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import GreensCDRP.Computations.Provider.BridgeSquareIntegral
import GreensCDRP.Computations.Provider.BridgeSquareHead
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Bridge time increments near zero

Squared bridge densities control the time increment near the initial endpoint (`lem:near0`).
-/

public section
namespace GreensCDRP.Provider
open MeasureTheory

private lemma heat_nonneg (t x : ℝ) : 0 ≤ heat t x := by
  unfold heat
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Real.exp_pos _).le) (Set.indicator_nonneg (fun _ _ => zero_le_one) t)

private lemma heat_measurable {β : Type*} [MeasurableSpace β]
    {f g : β → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun y => heat (f y) (g y)) := by
  unfold heat
  exact (((((measurable_const.mul hf).sqrt).inv).mul
    ((hg.pow_const 2).neg.div (measurable_const.mul hf)).exp).mul
    ((measurable_const.indicator measurableSet_Ioi).comp hf))

private lemma bridge_measurable (s x : ℝ) :
    Measurable (fun p : ℝ × ℝ => heat (s - p.1) (x - p.2) * heat p.1 p.2 / heat s x) := by
  exact ((heat_measurable (measurable_const.sub measurable_fst)
    (measurable_const.sub measurable_snd)).mul
    (heat_measurable measurable_fst measurable_snd)).div_const _

private lemma square_bound (s t x r z : ℝ) :
    (heat (s - r) (x - z) * heat r z / heat s x -
      heat (t - r) (x - z) * heat r z / heat t x) ^ 2 ≤
    heat (s - r) (x - z) ^ 2 * heat r z ^ 2 / heat s x ^ 2 +
    heat (t - r) (x - z) ^ 2 * heat r z ^ 2 / heat t x ^ 2 := by
  have ha := div_nonneg (mul_nonneg (heat_nonneg (s-r) (x-z)) (heat_nonneg r z))
    (heat_nonneg s x)
  have hb := div_nonneg (mul_nonneg (heat_nonneg (t-r) (x-z)) (heat_nonneg r z))
    (heat_nonneg t x)
  calc
    _ ≤ (heat (s-r) (x-z) * heat r z / heat s x)^2 +
        (heat (t-r) (x-z) * heat r z / heat t x)^2 := by
      nlinarith [mul_nonneg ha hb]
    _ = _ := by simp only [div_pow, mul_pow]

private lemma value_bound (t h α : ℝ) (hh : h ∈ Set.Icc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (ht : t ∈ Set.Icc 0 (h ^ α)) :
    Real.sqrt (t + h) / (2 * Real.sqrt Real.pi) *
      (Real.arcsin (1 - 2 * h / (t + h)) + Real.pi / 2) +
      Real.sqrt (t * Real.pi) / 2 ≤ 10 * h ^ (α / 2) := by
  have hp := Real.sqrt_pos.mpr Real.pi_pos
  have hp2 := Real.sq_sqrt Real.pi_pos.le
  have hp_lt : Real.sqrt Real.pi ≤ 2 := by nlinarith [Real.pi_lt_four]
  have hpow : h ≤ h ^ α := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge' hh.1 hh.2 hα.1.le hα.2
  have hq : Real.sqrt (h ^ α) = h ^ (α / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hh.1]
    congr 1
    ring
  have hq0 : 0 ≤ h ^ (α / 2) := Real.rpow_nonneg hh.1 _
  have hs0 : 0 ≤ Real.sqrt (t+h) := Real.sqrt_nonneg _
  have hs : Real.sqrt (t+h) ≤ 2 * h ^ (α/2) := by
    have hsq := Real.sq_sqrt (show 0 ≤ t+h by linarith [ht.1, hh.1])
    have hqq := Real.sq_sqrt (Real.rpow_nonneg hh.1 α)
    rw [hq] at hqq
    nlinarith [ht.2]
  have htq : Real.sqrt t ≤ h ^ (α/2) := by
    rw [← hq]
    exact Real.sqrt_le_sqrt ht.2
  have hfirst : Real.sqrt (t+h) / (2 * Real.sqrt Real.pi) *
      (Real.arcsin (1 - 2*h/(t+h)) + Real.pi/2) ≤ Real.sqrt (t+h) := by
    calc
      _ ≤ Real.sqrt (t+h) / (2 * Real.sqrt Real.pi) * Real.pi := by
        apply mul_le_mul_of_nonneg_left
        · linarith [Real.arcsin_le_pi_div_two (1-2*h/(t+h))]
        · positivity
      _ = Real.sqrt (t+h) * Real.sqrt Real.pi / 2 := by
        field_simp
        nlinarith [hp2]
      _ ≤ Real.sqrt (t+h) := by nlinarith
  rw [Real.sqrt_mul ht.1]
  nlinarith [Real.sqrt_nonneg t]

/-- Squared bridge densities control the time increment near the initial endpoint (`lem:near0`). -/
theorem integral_bridge_time_increment_sq_le_near_zero :
    ∀ h ∈ Set.Icc (0 : ℝ) 1, ∀ α ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 (h ^ α), ∀ x : ℝ,
      (∀ r ∈ Set.Ioo 0 t,
        Integrable (fun z : ℝ =>
          (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2)) ∧
      IntegrableOn
        (fun r : ℝ => ∫ z : ℝ,
          (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2)
        (Set.Ioo 0 t) ∧
      (∫ r in Set.Ioo 0 t, ∫ z : ℝ,
          (heat (t + h - r) (x - z) * heat r z / heat (t + h) x -
            heat (t - r) (x - z) * heat r z / heat t x) ^ 2) ≤
        10 * h ^ (α / 2) := by
  intro h hh α hα t ht x
  by_cases ht0 : t = 0
  · subst t
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      exact (not_lt_of_ge hr.1.le hr.2).elim
    · simp only [Set.Ioo_self, integrableOn_empty]
    · rw [Set.Ioo_self, Measure.restrict_empty, integral_zero_measure]
      exact mul_nonneg (by norm_num) (Real.rpow_nonneg hh.1 _)
  have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
  have hhpos : 0 < h := by
    by_contra hn
    have hz : h = 0 := le_antisymm (not_lt.mp hn) hh.1
    rw [hz, Real.zero_rpow (ne_of_gt hα.1)] at ht
    linarith [ht.2]
  -- Bound the squared increment by the two squared bridge densities.
  obtain ⟨hiA, hoA, hvA⟩ := GreensCDRP.Provider.integral_bridge_sq_over_initial_time_interval t h htpos hhpos x
  obtain ⟨hiB, hoB, hvB⟩ := GreensCDRP.Provider.integral_bridge_sq t htpos x
  let F : ℝ → ℝ → ℝ := fun r z =>
    (heat (t+h-r) (x-z) * heat r z / heat (t+h) x -
      heat (t-r) (x-z) * heat r z / heat t x)^2
  let A : ℝ → ℝ → ℝ := fun r z =>
    heat (t+h-r) (x-z)^2 * heat r z^2 / heat (t+h) x^2
  let B : ℝ → ℝ → ℝ := fun r z =>
    heat (t-r) (x-z)^2 * heat r z^2 / heat t x^2
  have hm : Measurable (fun p : ℝ × ℝ => F p.1 p.2) :=
    ((bridge_measurable (t+h) x).sub (bridge_measurable t x)).pow_const 2
  have hiF : ∀ r ∈ Set.Ioo 0 t, Integrable (F r) := by
    intro r hr
    apply ((hiA r hr).add (hiB r hr)).mono_nonneg
      ((hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
    · exact Filter.Eventually.of_forall (fun z => sq_nonneg _)
    · exact Filter.Eventually.of_forall (fun z => square_bound (t+h) t x r z)
  have houter : ∀ r ∈ Set.Ioo 0 t, (∫ z, F r z) ≤ (∫ z, A r z) + ∫ z, B r z := by
    intro r hr
    rw [← integral_add (hiA r hr) (hiB r hr)]
    exact integral_mono (hiF r hr) ((hiA r hr).add (hiB r hr))
      (fun z => square_bound (t+h) t x r z)
  have hoF : IntegrableOn (fun r => ∫ z, F r z) (Set.Ioo 0 t) := by
    apply (hoA.add hoB).mono_nonneg
      hm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun r => integral_nonneg (fun z => sq_nonneg _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact houter r hr
  -- Insert their integral formulas and absorb the near-zero powers.
  refine ⟨hiF, hoF, ?_⟩
  calc
    _ ≤ ∫ r in Set.Ioo 0 t, ((∫ z, A r z) + ∫ z, B r z) := by
      apply integral_mono_ae hoF (hoA.add hoB)
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact houter r hr
    _ = Real.sqrt (t+h) / (2 * Real.sqrt Real.pi) *
        (Real.arcsin (1-2*h/(t+h)) + Real.pi/2) + Real.sqrt (t*Real.pi)/2 := by
      rw [integral_add hoA hoB, hvA, hvB]
    _ ≤ 10 * h ^ (α/2) := value_bound t h α hh hα ht

end GreensCDRP.Provider
end
