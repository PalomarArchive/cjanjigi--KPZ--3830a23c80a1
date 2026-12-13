module

public import GreensCDRP.Frozen.Assumptions.ICM
public import Mathlib.MeasureTheory.Measure.WithDensity
import GaussianAnalysis.HeatKernel.JointGaussianTestWeight
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

/-!
# Bounds for Gaussian-dominated test measures

The tests used in arXiv:2208.11255v3, lines 1543–1553, yield an ICM measure when they are not
identically zero. After the L24 weight estimate, translation invariance integrates the
remaining centered Gaussian uniformly against Lebesgue measure.
-/

public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

theorem withDensity_mem_icm_of_gaussian_test {f : ℝ → ℝ} {A a : ℝ}
    (hfc : Continuous f) (hf0 : f ≠ 0) (hA : 0 < A) (ha : 0 < a)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ A * Real.exp (-(a * x ^ 2))) :
    volume.withDensity (fun x => ENNReal.ofReal (f x)) ∈ icm := by
  have hm : Measurable (fun x => ENNReal.ofReal (f x)) := hfc.measurable.ennreal_ofReal
  refine ⟨?_, ?_⟩
  · intro hz
    apply hf0
    apply (hfc.ae_eq_iff_eq volume continuous_zero).mp
    filter_upwards [(withDensity_eq_zero_iff hm.aemeasurable).mp hz] with x hx
    have he := congrArg ENNReal.toReal hx
    simpa only [ENNReal.toReal_ofReal (hf x).1, ENNReal.toReal_zero, Pi.zero_apply] using he
  · intro c hc
    rw [lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)]
    have hle (x : ℝ) : ENNReal.ofReal (f x) * ENNReal.ofReal (Real.exp (-(c * x ^ 2))) ≤
        ENNReal.ofReal A * ENNReal.ofReal (Real.exp (-(a * x ^ 2))) := by
      calc
        _ ≤ ENNReal.ofReal (f x) * 1 := by
          gcongr
          rw [← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          exact Real.exp_le_one_iff.2 (neg_nonpos.mpr (by positivity))
        _ ≤ _ := by
          rw [mul_one, ← ENNReal.ofReal_mul hA.le]
          exact ENNReal.ofReal_le_ofReal (hf x).2
    refine (lintegral_mono hle).trans_lt ?_
    rw [lintegral_const_mul _ (by fun_prop)]
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    simpa only [neg_mul] using (integrable_exp_neg_mul_sq ha).lintegral_lt_top

private theorem lintegral_withDensity_section {f : ℝ → ℝ≥0∞} {w : ℝ → ℝ → ℝ≥0∞}
    (hf : Measurable f) (hw : Measurable (Function.uncurry w)) (x : ℝ) :
    (∫⁻ y, w x y ∂volume.withDensity f) = ∫⁻ y, f y * w x y := by
  have hsection : Measurable (w x) := hw.of_uncurry_left
  exact lintegral_withDensity_eq_lintegral_mul (volume : Measure ℝ) hf hsection

private theorem measurable_gaussian_test_weight (b : ℝ) :
    Measurable (Function.uncurry fun x y : ℝ =>
      ENNReal.ofReal ((1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) *
        Real.exp (-(b * (x - y) ^ 2)))) := by
  change Measurable (fun p : ℝ × ℝ => ENNReal.ofReal
    ((1 + |p.1| ^ (4 : ℝ) + |p.2| ^ (4 : ℝ)) * Real.exp (-(b * (p.1 - p.2) ^ 2))))
  fun_prop (disch := positivity)

theorem exists_gaussian_test_pair_lintegral_le {f : ℝ → ℝ} {A a b : ℝ}
    (hfm : Measurable f) (hA : 0 < A) (ha : 0 < a) (hb : 0 < b)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ A * Real.exp (-(a * x ^ 2))) :
    ∃ D : ℝ≥0∞, D < ∞ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (μ : Measure ℝ) [SFinite μ],
        let ν := volume.withDensity (fun y => ENNReal.ofReal (f y))
        (∫⁻ x : ℝ, ∫⁻ y : ℝ,
          ENNReal.ofReal ((1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) *
            Real.exp (-(b * (x - y) ^ 2))) ∂ν ∂μ) ≤
          D * (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(c * x ^ 2))) ∂μ) ∧
        (∫⁻ x : ℝ, ∫⁻ y : ℝ,
          ENNReal.ofReal ((1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) *
            Real.exp (-(b * (x - y) ^ 2))) ∂μ ∂ν) ≤
          D * (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(c * x ^ 2))) ∂μ) := by
  obtain ⟨C, c, hC, hc, hCQ⟩ := GaussianAnalysis.exists_gaussian_test_weight_le ha hb
  let G : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-(b / 2 * x ^ 2)))
  let H : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-(c * x ^ 2)))
  let I := ∫⁻ x, G x
  have hI : I < ∞ := by
    simpa only [I, G, neg_mul] using
      (integrable_exp_neg_mul_sq (by positivity : 0 < b / 2)).lintegral_lt_top
  have hG : Measurable G := by dsimp only [G]; fun_prop
  have hH : Measurable H := by dsimp only [H]; fun_prop
  let K := ENNReal.ofReal (A * C)
  let D := K * I
  have hD : D < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI
  refine ⟨D, hD, c, hc, fun μ _ => ?_⟩
  let ν := volume.withDensity (fun y => ENNReal.ofReal (f y))
  let W (x y : ℝ) := (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) *
    Real.exp (-(b * (x - y) ^ 2))
  let w (x y : ℝ) := ENNReal.ofReal (W x y)
  have hw : Measurable (Function.uncurry w) := measurable_gaussian_test_weight b
  have hWsymm (x y : ℝ) : W x y = W y x := by
    dsimp only [W]
    rw [show (y - x) ^ 2 = (x - y) ^ 2 by ring]
    ring
  have hAC : 0 ≤ A * C := mul_nonneg hA.le hC.le
  have hmain (x y : ℝ) : ENNReal.ofReal (f y) * w x y ≤ K * H x * G (x - y) := by
    have hWnn : 0 ≤ W x y := by dsimp only [W]; positivity
    have hreal : f y * W x y ≤
        (A * C * Real.exp (-(c * x ^ 2))) * Real.exp (-(b / 2 * (x - y) ^ 2)) := by
      calc
        _ ≤ (A * Real.exp (-(a * y ^ 2))) * W x y :=
          mul_le_mul_of_nonneg_right (hf y).2 hWnn
        _ = A * (W x y * Real.exp (-(a * y ^ 2))) := by ring
        _ ≤ A * (C * Real.exp (-(c * x ^ 2)) * Real.exp (-(b / 2 * (x - y) ^ 2))) :=
          mul_le_mul_of_nonneg_left (hCQ x y) hA.le
        _ = _ := by ring
    calc
      _ = ENNReal.ofReal (f y * W x y) := (ENNReal.ofReal_mul (hf y).1).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal hreal
      _ = _ := by
        dsimp only [K, H, G]
        rw [ENNReal.ofReal_mul (mul_nonneg hAC (Real.exp_pos _).le), ENNReal.ofReal_mul hAC]
  have hintegral (x : ℝ) : (∫⁻ y, w x y ∂ν) ≤ D * H x := by
    have hshift : Measurable (fun y : ℝ => G (x - y)) :=
      hG.comp (measurable_const.sub measurable_id)
    have htranslate : (∫⁻ y, G (x - y)) = I :=
      lintegral_sub_left_eq_self (μ := (volume : Measure ℝ)) G x
    calc
      _ = (∫⁻ y, ENNReal.ofReal (f y) * w x y) :=
        lintegral_withDensity_section (w := w) hfm.ennreal_ofReal hw x
      _ ≤ (∫⁻ y, (K * H x) * G (x - y)) := lintegral_mono (hmain x)
      _ = (K * H x) * I := (lintegral_const_mul (K * H x) hshift).trans
        (congrArg (fun v => (K * H x) * v) htranslate)
      _ = _ := by dsimp only [D]; ac_rfl
  have hbound : (∫⁻ x, ∫⁻ y, w x y ∂ν ∂μ) ≤ D * (∫⁻ x, H x ∂μ) :=
    (lintegral_mono hintegral).trans_eq (lintegral_const_mul D hH)
  change (∫⁻ x, ∫⁻ y, w x y ∂ν ∂μ) ≤ D * (∫⁻ x, H x ∂μ) ∧
    (∫⁻ x, ∫⁻ y, w x y ∂μ ∂ν) ≤ D * (∫⁻ x, H x ∂μ)
  refine ⟨hbound, ?_⟩
  calc
    (∫⁻ x, ∫⁻ y, w x y ∂μ ∂ν) = (∫⁻ x, ∫⁻ y, w y x ∂ν ∂μ) :=
      lintegral_lintegral_swap (μ := ν) (ν := μ) (f := w) hw.aemeasurable
    _ = (∫⁻ x, ∫⁻ y, w x y ∂ν ∂μ) :=
      lintegral_congr fun x => lintegral_congr fun y => congrArg ENNReal.ofReal (hWsymm y x)
    _ ≤ _ := hbound

end GreensCDRP
end
