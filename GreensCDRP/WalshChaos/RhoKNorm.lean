module

public import GreensCDRP.GaussianAdapters.HeatKernel
public import GreensCDRP.WalshChaos.RhoKMeasurable
public import GreensCDRP.Analysis.RhoKCoefficient
public import GreensCDRP.MeasureTheory.FinSnoc
public import GreensCDRP.Frozen.Assumptions.RhoK
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import GreensCDRP.WalshChaos.RhoKSnoc
import GreensCDRP.Analysis.HeatSquareOneStep
import GreensCDRP.Analysis.BetaIntegral
import GreensCDRP.Analysis.HeatMeasurable
import Mathlib.MeasureTheory.Function.L2Space

/-! # Exact squared norm of the normalized chaos kernel -/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace GreensCDRP

private lemma coeff_step (k : ℕ) :
    rhoKNormCoefficient k * (∫ v in Set.Ioo (0 : ℝ) 1,
      (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ ((k : ℝ) / 2 - 1 / 2)) /
      (2 * Real.sqrt Real.pi) = rhoKNormCoefficient (k + 1) := by
  have hγ : -(1 / 2 : ℝ) < (k : ℝ) / 2 := by
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hb := (integrableOn_and_integral_one_sub_rpow_mul_rpow ((k : ℝ) / 2) hγ).2
  change (∫ v in Set.Ioo (0 : ℝ) 1,
    (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ ((k : ℝ) / 2 - 1 / 2)) = _ at hb
  rw [hb, Real.Gamma_one_half_eq]
  dsimp [rhoKNormCoefficient]
  rw [Nat.cast_add, Nat.cast_one, pow_succ,
    show (k : ℝ) / 2 + 1 / 2 = ((k : ℝ) + 1) / 2 by ring,
    show (k : ℝ) / 2 + 1 = ((k : ℝ) + 1 + 1) / 2 by ring]
  have hg : Real.Gamma (((k : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg' : Real.Gamma (((k : ℝ) + 1 + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hs : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hp : (2 : ℝ) ^ k ≠ 0 := (pow_pos (by norm_num) k).ne'
  field_simp


private lemma unnormalized (k : ℕ) (s y t x : ℝ) :
    (∫⁻ q : Fin k → ℝ × ℝ, ENNReal.ofReal (rhoK k s y t x q ^ 2)) =
      ENNReal.ofReal (heat (t - s) (x - y) ^ 2 * rhoKNormCoefficient k * (t - s) ^ ((k : ℝ) / 2)) := by
  have hcoeff : ∀ j, 0 ≤ rhoKNormCoefficient j := fun j => (rhoK_norm_coefficient_pos j).le
  induction k generalizing t x with
  | zero =>
    have hr : ∀ q : Fin 0 → ℝ × ℝ, rhoK 0 s y t x q = heat (t - s) (x - y) := by
      intro q
      delta rhoK
      simp
      change heat ((Fin.snoc (α := fun _ => ℝ × ℝ) q (t, x) (Fin.last 0)).1 - s)
        ((Fin.snoc (α := fun _ => ℝ × ℝ) q (t, x) (Fin.last 0)).2 - y) = _
      rw [Fin.snoc_last]
    simp_rw [hr]
    rw [Measure.volume_pi_eq_dirac, lintegral_dirac]
    rw [show rhoKNormCoefficient 0 = 1 from rhoK_norm_coefficient_zero]
    simp only [mul_one, Nat.cast_zero, zero_div, Real.rpow_zero]
  | succ k ih =>
    have hm := (measurable_rhoK (k + 1) s y t x).pow_const 2 |>.ennreal_ofReal
    rw [← (measurePreserving_snoc k).lintegral_comp hm]
    rw [lintegral_prod_symm
      (fun a : (Fin k → ℝ × ℝ) × (ℝ × ℝ) =>
        ENNReal.ofReal (rhoK (k + 1) s y t x (Fin.snoc (α := fun _ => ℝ × ℝ) a.1 a.2) ^ 2))
      (hm.comp (f := fun a : (Fin k → ℝ × ℝ) × (ℝ × ℝ) =>
        Fin.snoc (α := fun _ => ℝ × ℝ) a.1 a.2)
        (measurePreserving_snoc k).measurable).aemeasurable]
    have hsnoc (q : Fin k → ℝ × ℝ) (rz : ℝ × ℝ) :
        rhoK (k + 1) s y t x (Fin.snoc (α := fun _ => ℝ × ℝ) q rz) =
          heat (t - rz.1) (x - rz.2) * rhoK k s y rz.1 rz.2 q := by
      rcases rz with ⟨r, z⟩
      exact rhoK_succ_snoc k s y t x r z q
    have hsq (a b : ℝ) : ENNReal.ofReal ((a * b) ^ 2) =
        ENNReal.ofReal (a ^ 2) * ENNReal.ofReal (b ^ 2) := by
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg a)]
    have hinner (rz : ℝ × ℝ) :
        (∫⁻ q : Fin k → ℝ × ℝ, ENNReal.ofReal
          (rhoK (k + 1) s y t x (Fin.snoc (α := fun _ => ℝ × ℝ) q rz) ^ 2)) =
        ENNReal.ofReal (heat (t - rz.1) (x - rz.2) ^ 2) *
          ENNReal.ofReal (heat (rz.1 - s) (rz.2 - y) ^ 2 * rhoKNormCoefficient k *
            (rz.1 - s) ^ ((k : ℝ) / 2)) := by
      simp_rw [hsnoc, hsq]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ih]
    simp_rw [hinner]
    have hpoint : ∀ rz : ℝ × ℝ,
        ENNReal.ofReal (heat (t - rz.1) (x - rz.2) ^ 2) *
          ENNReal.ofReal (heat (rz.1 - s) (rz.2 - y) ^ 2 * rhoKNormCoefficient k *
            (rz.1 - s) ^ ((k : ℝ) / 2)) =
        ENNReal.ofReal (rhoKNormCoefficient k) * ENNReal.ofReal
          (heat (t - rz.1) (x - rz.2) ^ 2 * heat (rz.1 - s) (rz.2 - y) ^ 2 *
            (rz.1 - s) ^ ((k : ℝ) / 2)) := by
      intro rz
      rw [← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_mul (hcoeff k)]
      congr 1
      ring
    simp_rw [hpoint]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h1 : Measurable (fun rz : ℝ × ℝ => heat (t - rz.1) (x - rz.2)) :=
      measurable_heat.comp (f := fun rz : ℝ × ℝ => (t - rz.1, x - rz.2))
        ((measurable_const.sub measurable_fst).prodMk
        (measurable_const.sub measurable_snd))
    have h2 : Measurable (fun rz : ℝ × ℝ => heat (rz.1 - s) (rz.2 - y)) :=
      measurable_heat.comp (f := fun rz : ℝ × ℝ => (rz.1 - s, rz.2 - y))
        ((measurable_fst.sub measurable_const).prodMk
        (measurable_snd.sub measurable_const))
    have hF : Measurable (fun rz : ℝ × ℝ => ENNReal.ofReal
        (heat (t - rz.1) (x - rz.2) ^ 2 * heat (rz.1 - s) (rz.2 - y) ^ 2 *
          (rz.1 - s) ^ ((k : ℝ) / 2))) :=
      (((h1.pow_const 2).mul (h2.pow_const 2)).mul
      ((measurable_fst.sub measurable_const).pow_const ((k : ℝ) / 2))).ennreal_ofReal
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      lintegral_prod _ hF.aemeasurable]
    have hsupp : Function.support (fun r : ℝ => ∫⁻ z, ENNReal.ofReal
        (heat (t - r) (x - z) ^ 2 * heat (r - s) (z - y) ^ 2 *
          (r - s) ^ ((k : ℝ) / 2))) ⊆ Set.Ioo s t := by
      intro r hr
      by_contra hn
      apply hr
      have hz : ∀ z, heat (t - r) (x - z) ^ 2 * heat (r - s) (z - y) ^ 2 *
          (r - s) ^ ((k : ℝ) / 2) = 0 := by
        intro z
        by_cases hsr : s < r
        · have htr : t ≤ r := le_of_not_gt (fun hrt => hn ⟨hsr, hrt⟩)
          rw [HeatKernel.heat_eq_zero_of_nonpos (sub_nonpos.mpr htr) (x - z)]
          ring
        · rw [HeatKernel.heat_eq_zero_of_nonpos (sub_nonpos.mpr (le_of_not_gt hsr)) (z - y)]
          ring
      simp_rw [hz, ENNReal.ofReal_zero]
      exact lintegral_zero
    rw [← setLIntegral_eq_of_support_subset hsupp,
      (lintegral_heat_sq_mul_heat_sq_rpow s y t x ((k : ℝ) / 2)
        (by have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k; linarith)).2,
      ← ENNReal.ofReal_mul (hcoeff k)]
    congr 1
    rw [show ((k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) / 2 + 1 / 2 by push_cast; ring]
    calc
      _ = heat (t - s) (x - y) ^ 2 *
          (rhoKNormCoefficient k * (∫ v in Set.Ioo (0 : ℝ) 1,
            (1 - v) ^ (-(1 / 2 : ℝ)) * v ^ ((k : ℝ) / 2 - 1 / 2)) /
              (2 * Real.sqrt Real.pi)) * (t - s) ^ ((k : ℝ) / 2 + 1 / 2) := by ring
      _ = _ := by rw [coeff_step]

/-- Exact normalized kernel norm on its source domain; order zero is included (`eq:rnchaos`). -/
theorem memLp_and_lintegral_normalized_rhoK_sq (k : ℕ) (s y t x : ℝ) (hst : s < t) :
    MemLp (fun q : Fin k → ℝ × ℝ => rhoK k s y t x q / heat (t - s) (x - y))
      2 volume ∧
      (∫⁻ q : Fin k → ℝ × ℝ,
        ENNReal.ofReal ((rhoK k s y t x q / heat (t - s) (x - y)) ^ 2)) =
        ENNReal.ofReal (Real.sqrt Real.pi /
          ((2 : ℝ) ^ k * Real.Gamma (((k : ℝ) + 1) / 2)) *
            (t - s) ^ ((k : ℝ) / 2)) := by
  have hh : 0 < heat (t - s) (x - y) := HeatKernel.heat_pos (sub_pos.mpr hst) _
  have hcoeff : 0 ≤ rhoKNormCoefficient k := (rhoK_norm_coefficient_pos k).le
  have hm : Measurable (fun q : Fin k → ℝ × ℝ =>
      rhoK k s y t x q / heat (t - s) (x - y)) :=
    (measurable_rhoK k s y t x).div_const _
  have hn : (∫⁻ q : Fin k → ℝ × ℝ,
      ENNReal.ofReal ((rhoK k s y t x q / heat (t - s) (x - y)) ^ 2)) =
      ENNReal.ofReal (rhoKNormCoefficient k * (t - s) ^ ((k : ℝ) / 2)) := by
    simp_rw [div_pow, div_eq_mul_inv,
      ENNReal.ofReal_mul (sq_nonneg _)]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, unnormalized,
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (sq_nonneg _) hcoeff)
        (Real.rpow_nonneg (sub_pos.mpr hst).le _))]
    congr 1
    field_simp [hh.ne']
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_, hn⟩
  refine ⟨(hm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (fun q => sq_nonneg _)), hn]
  exact ENNReal.ofReal_lt_top

end GreensCDRP

end
