module

public import GreensCDRP.Frozen.Assumptions.AsymptoticSlopeClass
public import GreensCDRP.Frozen.Assumptions.ICM
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# Exponential density of a height with prescribed slopes

A Borel locally bounded height with asymptotic slopes has a nonzero admissible exponential
density. The half-line affine bounds implement the first step of `prop:cons`, with L17,
arXiv:2208.11255v3, lines 1287–1297.
-/

public section

namespace GreensCDRP

open Filter MeasureTheory Set Topology
open scoped ENNReal

theorem hoa_abs_sub_slope_le {f : ℝ → ℝ} {lm lp : ℝ} (hf : f ∈ asymptoticSlopeClass lm lp)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ,
      |f x - (if x ≤ 0 then lm else lp) * x| ≤ A + ε * |x| := by
  obtain ⟨Npos, hpos⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.1 hf.2.2.2) ε hε)
  obtain ⟨Nneg, hneg⟩ := eventually_atBot.mp
    ((Metric.tendsto_nhds.1 hf.2.2.1) ε hε)
  let R := |Npos| + |Nneg| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hRp : Npos ≤ R := by dsimp [R]; linarith [le_abs_self Npos, abs_nonneg Nneg]
  have hRm : -R ≤ Nneg := by dsimp [R]; linarith [neg_le_abs Nneg, abs_nonneg Npos]
  obtain ⟨C, hC⟩ := hf.2.1 R
  have hCp : 0 ≤ C := (abs_nonneg (f 0)).trans (hC 0 ⟨by linarith, hR.le⟩)
  let A := C + (|lm| + |lp|) * R
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A, hA, fun x => ?_⟩
  have htail (slope : ℝ) (hx : x ≠ 0) (hSlope : dist (f x / x) slope < ε) :
      |f x - slope * x| ≤ ε * |x| := by
    rw [Real.dist_eq] at hSlope
    rw [show f x - slope * x = (f x / x - slope) * x by field_simp, abs_mul]
    exact mul_le_mul_of_nonneg_right hSlope.le (abs_nonneg x)
  by_cases hx : x ∈ Icc (-R) R
  · have hbound : |if x ≤ 0 then lm else lp| ≤ |lm| + |lp| := by
      split <;> (have := abs_nonneg lm; have := abs_nonneg lp; linarith)
    calc
      |f x - (if x ≤ 0 then lm else lp) * x| ≤ |f x| + |(if x ≤ 0 then lm else lp) * x| :=
        abs_sub _ _
      _ ≤ A := by
        rw [abs_mul]
        exact add_le_add (hC x hx) (mul_le_mul hbound (abs_le.mpr hx)
          (abs_nonneg x) (by positivity))
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hε.le (abs_nonneg x))
  · by_cases hn : x ≤ 0
    · have hl : x < -R := by
        by_contra hn'
        exact hx ⟨le_of_not_gt hn', hn.trans hR.le⟩
      rw [ite_eq_left hn]
      exact (htail lm (by linarith) (hneg x (hl.le.trans hRm))).trans
        (le_add_of_nonneg_left hA)
    · have hr : R < x := by
        by_contra hp'
        exact hx ⟨by linarith [lt_of_not_ge hn], le_of_not_gt hp'⟩
      rw [ite_eq_right hn]
      exact (htail lp (by linarith) (hpos x (hRp.trans hr.le))).trans
        (le_add_of_nonneg_left hA)

theorem withDensity_exp_mem_icm_of_mem_hoa {f : ℝ → ℝ} {lm lp : ℝ} (hf : f ∈ asymptoticSlopeClass lm lp) :
    volume.withDensity (fun x => ENNReal.ofReal (Real.exp (f x))) ∈ icm := by
  have hfmeas : Measurable (fun x => ENNReal.ofReal (Real.exp (f x))) :=
    (Real.continuous_exp.measurable.comp hf.1).ennreal_ofReal
  obtain ⟨A, _, hA⟩ := hoa_abs_sub_slope_le hf 1 one_pos
  let D := |lm| + |lp| + 1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hf_le (x : ℝ) : f x ≤ A + D * |x| := by
    have hl := (le_abs_self _).trans (hA x)
    have hSlope : (if x ≤ 0 then lm else lp) * x ≤ (|lm| + |lp|) * |x| := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg x)
      split <;> (have := abs_nonneg lm; have := abs_nonneg lp; linarith)
    dsimp [D]
    nlinarith only [hl, hSlope]
  refine ⟨?_, ?_⟩
  · intro hz
    have he := (withDensity_eq_zero_iff hfmeas.aemeasurable).mp hz
    have hn := ae_of_all (volume : Measure ℝ) (fun x : ℝ =>
      (ENNReal.ofReal_pos.2 (Real.exp_pos (f x))).ne')
    have : ∀ᵐ x ∂(volume : Measure ℝ), False :=
      (he.and hn).mono fun _ hx => hx.2 hx.1
    exact this.exists.elim fun _ hx => hx
  · intro a ha
    rw [lintegral_withDensity_eq_lintegral_mul _ hfmeas (by fun_prop)]
    have hquad (x : ℝ) : D * |x| ≤ a / 2 * x ^ 2 + D ^ 2 / (2 * a) := by
      have heq : a / 2 * x ^ 2 + D ^ 2 / (2 * a) - D * |x| =
          (a * |x| - D) ^ 2 / (2 * a) := by
        field_simp
        rw [← sq_abs x]
        ring
      exact sub_nonneg.mp (heq.symm ▸ (by positivity : 0 ≤ (a * |x| - D) ^ 2 / (2 * a)))
    have hbound (x : ℝ) : ENNReal.ofReal (Real.exp (f x)) *
        ENNReal.ofReal (Real.exp (-(a * x ^ 2))) ≤
          ENNReal.ofReal (Real.exp (A + D ^ 2 / (2 * a))) *
            ENNReal.ofReal (Real.exp (-(a / 2 * x ^ 2))) := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← Real.exp_add, ← Real.exp_add]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      linarith only [hf_le x, hquad x]
    apply (lintegral_mono hbound).trans_lt
    rw [lintegral_const_mul _ (by fun_prop)]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    simpa only [neg_mul] using
      (integrable_exp_neg_mul_sq (by positivity : 0 < a / 2)).lintegral_lt_top

end GreensCDRP
end
