module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic

@[expose] public section

namespace GreensCDRP
open MeasureTheory Filter
open scoped ENNReal Topology

/-- D3 (`cor:growth`): a finite mesh with polynomial cardinality and uniform
point moments has an eventual dyadic upper bound. -/
theorem field_mesh_eventually_lt
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {ι : ℕ → Type*} (F : ∀ n, Finset (ι n)) (f : ∀ n, ι n → Ω → ℝ)
    (hf : ∀ n i, Measurable (f n i))
    (c C e q : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C) (hq : 0 < q)
    (heq : 602 < e * q)
    (hcard : ∀ n, ((F n).card : ℝ) ≤ c * ((2 : ℝ)^n)^602)
    (hmom : ∀ n i, i ∈ F n →
      (∫⁻ ω, ENNReal.ofReal ((f n i ω)^q) ∂P) ≤ ENNReal.ofReal C) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ i ∈ F n,
      f n i ω < ((2 : ℝ)^n)^e / 2 := by
  let a := fun n => ((2 : ℝ)^n)^e / 2
  let b := fun n => c * C * (2 : ℝ)^q * ((2 : ℝ)^(602 - e*q))^n
  have ha : ∀ n, 0 < a n := fun n => by dsimp [a]; positivity
  -- Markov bounds each individual mesh exceedance.
  have hpt : ∀ n i, i ∈ F n → P {ω | a n ≤ f n i ω} ≤
      ENNReal.ofReal (C / (a n)^q) := by
    intro n i hi
    have hap : 0 < (a n)^q := Real.rpow_pos_of_pos (ha n) _
    calc
      _ ≤ P {ω | ENNReal.ofReal ((a n)^q) ≤
          ENNReal.ofReal ((f n i ω)^q)} := by
        apply measure_mono
        intro ω hω
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (ha n).le hω hq.le)
      _ ≤ (∫⁻ ω, ENNReal.ofReal ((f n i ω)^q) ∂P) /
          ENNReal.ofReal ((a n)^q) :=
        meas_ge_le_lintegral_div
          ((ENNReal.measurable_ofReal.comp ((hf n i).pow_const q)).aemeasurable)
          (ENNReal.ofReal_pos.mpr hap).ne' ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C / ENNReal.ofReal ((a n)^q) := by
        gcongr
        exact hmom n i hi
      _ = _ := (ENNReal.ofReal_div_of_pos hap).symm
  -- The mesh count leaves a strictly decaying geometric series.
  have htail : ∀ n, P (⋃ i ∈ F n, {ω | a n ≤ f n i ω}) ≤ ENNReal.ofReal (b n) := by
    intro n
    have hk : 0 < (2 : ℝ)^n := by positivity
    calc
      _ ≤ ∑ i ∈ F n, P {ω | a n ≤ f n i ω} := measure_biUnion_finset_le _ _
      _ ≤ ∑ _i ∈ F n, ENNReal.ofReal (C / (a n)^q) :=
        Finset.sum_le_sum (fun i hi => hpt n i hi)
      _ = ENNReal.ofReal (((F n).card : ℝ) * (C / (a n)^q)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
        simp
      _ ≤ ENNReal.ofReal (c * ((2 : ℝ)^n)^602 * (C / (a n)^q)) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right (hcard n) (by positivity)
      _ = ENNReal.ofReal (b n) := by
        congr 1
        dsimp [a, b]
        have hid : ((2 : ℝ)^(602-e*q))^n =
            ((2 : ℝ)^n)^602 / ((2 : ℝ)^n)^(e*q) := by
          calc
            _ = (2 : ℝ)^((602-e*q)*(n : ℝ)) :=
              (Real.rpow_mul_natCast (by norm_num) _ n).symm
            _ = (2 : ℝ)^((n : ℝ)*(602-e*q)) := by congr 1; ring
            _ = ((2 : ℝ)^n)^(602-e*q) :=
              Real.rpow_natCast_mul (by norm_num) n _
            _ = _ := by rw [Real.rpow_sub hk, Real.rpow_ofNat]
        rw [hid, Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hk.le, div_div_eq_mul_div]
        ring
  have hr : (2 : ℝ)^(602-e*q) < 1 := by
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hs : Summable b :=
    (summable_geometric_of_lt_one (by positivity) hr).mul_left _
  have hfin : (∑' n, P (⋃ i ∈ F n, {ω | a n ≤ f n i ω})) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum htail)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by dsimp [b]; positivity) hs]
    exact ENNReal.ofReal_ne_top
  -- Borel–Cantelli excludes every mesh exceedance eventually.
  filter_upwards [ae_eventually_notMem hfin] with ω hω
  filter_upwards [hω] with n hn
  intro i hi
  change f n i ω < a n
  exact lt_of_not_ge (fun h => hn (Set.mem_iUnion.mpr ⟨i,
    Set.mem_iUnion.mpr ⟨hi, h⟩⟩))

end GreensCDRP
end
