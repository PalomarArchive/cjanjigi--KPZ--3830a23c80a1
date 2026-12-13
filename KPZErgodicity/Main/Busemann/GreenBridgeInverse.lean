module

public import GreensCDRP.Chaos.Moment.NegativeExponential
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Setting.GreenFunction
import GreensCDRP.Chaos.Positivity.Positive
import GreensCDRP.Probability.MomentGrowth
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Inverse moments for fixed-gap bridge concentration

The inverse-moment and moving-endpoint steps toward fixed-gap bridge concentration use
`GreensCDRP.isRnField_negative_root_moment_exponential` and
`GreensCDRP.ae_eventually_lt_of_summable_moment_bound`.
-/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory

/-- The inverse-moment step toward fixed-gap bridge concentration, using
`GreensCDRP.isRnField_eval_root_identDistrib` and
`GreensCDRP.isRnField_negative_root_moment_exponential`. -/
theorem normalized_green_inverse_moment_exponential :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (W : GreensCDRP.SpaceTimeNoise Ω) (_hW : GreensCDRP.IsWhiteNoise P W)
        (Z : GreensCDRP.NormalizedGreenField Ω)
        (_hZ : GreensCDRP.IsNormalizedGreenField P W Z)
        (s y t x : ℝ) (hst : s < t),
        Integrable (fun ω => (Z ω (⟨(s, y, t, x), hst.le⟩, 1))⁻¹) P ∧
        (∫ ω, (Z ω (⟨(s, y, t, x), hst.le⟩, 1))⁻¹ ∂P) ≤
          C * Real.exp (C * (t - s)) := by
  obtain ⟨C, hC, hb⟩ := GreensCDRP.isRnField_negative_root_moment_exponential 1 one_pos
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ W hW Z hZ s y t x hst
  -- Transfer the inverse law from the centered root.
  have hd := (GreensCDRP.isRnField_eval_root_identDistrib P W hW Z hZ s y t x 1 hst).comp measurable_id.inv
  dsimp only [Function.comp_def, id_eq] at hd
  obtain ⟨hi, hbound⟩ := hb Ω P W hW Z hZ (t - s) (sub_pos.mpr hst).le
  simp only [Real.rpow_neg_one] at hi hbound
  exact ⟨hd.symm.integrable_snd hi, hd.integral_eq.trans_le hbound⟩


/-- The moving-endpoint step toward fixed-gap bridge concentration, using
`normalized_green_inverse_moment_exponential`, `GreensCDRP.isRnField_ae_positive`,
and `GreensCDRP.ae_eventually_lt_of_summable_moment_bound`. -/
theorem normalized_green_moving_inverse_eventually_le :
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : GreensCDRP.SpaceTimeNoise Ω) (_hW : GreensCDRP.IsWhiteNoise P W)
      (Z : GreensCDRP.NormalizedGreenField Ω)
      (_hZ : GreensCDRP.IsNormalizedGreenField P W Z)
      (s y t x : ℕ → ℝ) (hst : ∀ n, s n < t n)
      (D ε : ℝ), 0 < D → 0 < ε →
      (∀ n, t n - s n ≤ D * ((n : ℝ) + 1)) →
      ∀ᵐ ω ∂P, ∀ᶠ n in Filter.atTop,
        (Z ω (⟨(s n, y n, t n, x n), (hst n).le⟩, 1))⁻¹ ≤
          Real.exp (ε * ((n : ℝ) + 1)^2) := by
  intro Ω _ P _ W hW Z hZ s y t x hst D ε hD hε hdur
  obtain ⟨C, hC, hm⟩ := normalized_green_inverse_moment_exponential
  let F : ℕ → Ω → ℝ := fun n ω =>
    (Z ω (⟨(s n, y n, t n, x n), (hst n).le⟩, 1))⁻¹
  let a : ℕ → ℝ := fun n => Real.exp (ε * ((n : ℝ) + 1)^2)
  let b : ℕ → ℝ := fun n => C * Real.exp (C * D * ((n : ℝ) + 1) - ε * ((n : ℝ) + 1)^2)
  have hF (n : ℕ) : Integrable (F n) P := (hm Ω P W hW Z hZ _ _ _ _ (hst n)).1
  have hpos : ∀ᵐ ω ∂P, ∀ n, 0 ≤ F n ω := by
    filter_upwards [GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ] with ω hω
    intro n
    exact inv_nonneg.mpr (hω _ _ _ _ _ _).le
  have hb0 (n : ℕ) : 0 ≤ b n := by dsimp [b]; positivity
  -- Quadratic decay dominates a geometric series after a deterministic index.
  obtain ⟨N, hN⟩ := exists_nat_gt ((C * D + 1) / ε)
  have hN' : C * D + 1 ≤ ε * (N : ℝ) := by
    have := (div_lt_iff₀ hε).mp hN
    nlinarith
  have hsum : Summable b := by
    apply (summable_nat_add_iff N).mp
    refine Summable.of_nonneg_of_le (fun n => hb0 (n + N)) ?_
      ((Real.summable_exp_neg_nat).mul_left C)
    intro n
    dsimp [b]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.exp_le_exp.mpr
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hlarge : C * D + 1 ≤ ε * ((n + N : ℕ) : ℝ) := by
      push_cast
      nlinarith
    have hmul := mul_nonneg (sub_nonneg.mpr hlarge) (show (0 : ℝ) ≤ ((n + N : ℕ) : ℝ) + 1 by positivity)
    push_cast at *
    nlinarith
  have hY (n : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (F n ω)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (hF n).aestronglyMeasurable.aemeasurable
  have hmom (n : ℕ) :
      (∫⁻ ω, (ENNReal.ofReal (F n ω)) ^ (1 : ℝ) ∂P) ≤
        ENNReal.ofReal (b n * a n ^ (1 : ℝ)) := by
    simp only [ENNReal.rpow_one, Real.rpow_one]
    rw [← ofReal_integral_eq_lintegral_ofReal (hF n) (hpos.mono fun _ h => h n)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ C * Real.exp (C * (t n - s n)) := (hm Ω P W hW Z hZ _ _ _ _ (hst n)).2
      _ ≤ C * Real.exp (C * D * ((n : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hdur n) hC.le
      _ = b n * a n := by
        dsimp [a, b]
        conv_rhs => rw [mul_assoc, ← Real.exp_add]
        congr 2; ring
  -- Summable Markov bounds and Borel–Cantelli control the same field values.
  have hev := GreensCDRP.ae_eventually_lt_of_summable_moment_bound hY (p := 1)
    one_pos (c := a) (b := b) (fun n => by dsimp [a]; positivity) hb0 hsum hmom
  filter_upwards [hev] with ω hω
  filter_upwards [hω] with n hn
  exact le_of_lt ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mp hn)

end KPZErgodicity
