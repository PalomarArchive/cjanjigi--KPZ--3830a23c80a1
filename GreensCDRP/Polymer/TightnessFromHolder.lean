module

public import PathLaws.Convergence.Provider.Tightness
public import GreensCDRP.Polymer.PathLaw
public import GreensCDRP.Polymer.HolderMeasurable
public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Tactic

/-! # Tightness from a uniform Hölder moment -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

/-- Initial tails and a uniform positive Hölder moment imply tightness by
Billingsley Theorem 7.3, as used in `prop:polyexist`. -/
theorem isTightMeasureSet_of_eval_tail_of_holder_bound : ∀ (s t : ℝ) (h : s ≤ t) (S : Set (PathLaw s t)) (η : ℝ), 0 < η →
    (∀ ρ : ℝ≥0∞, 0 < ρ → ∃ M : ℝ, 0 ≤ M ∧ ∀ Q ∈ S,
      Q.toMeasure {X | M < |X ⟨s, le_rfl, h⟩|} ≤ ρ) →
    (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ Q ∈ S, (∫⁻ X, pathHolderSeminorm η X ∂Q.toMeasure) ≤ C) →
      IsTightMeasureSet ((fun Q : PathLaw s t => Q.toMeasure) '' S) := by
  intro s t h S η hη htail hmoment
  apply (PathLaws.isTightMeasureSet_continuousMap_Icc_iff_provider s t h S).2
  refine ⟨htail, ?_⟩
  intro ε hε ρ hρ
  obtain ⟨C, hC, hbound⟩ := hmoment
  -- Choose a Markov threshold with uniformly small tail probability.
  obtain ⟨d, hd, hdC⟩ := ENNReal.exists_nnreal_pos_mul_lt hC.ne hρ.ne'
  have hdreal : 0 < (d : ℝ) := hd
  let δ : ℝ := (ε * (d : ℝ)) ^ η⁻¹
  have hδ : 0 < δ := Real.rpow_pos_of_pos (mul_pos hε hdreal) _
  have hδpow : δ ^ η = ε * (d : ℝ) :=
    Real.rpow_inv_rpow (mul_pos hε hdreal).le hη.ne'
  refine ⟨δ, hδ, ?_⟩
  intro Q hQ
  -- A short increment larger than ε forces the seminorm above the threshold.
  have hsubset : {X : Path s t | ∃ u v : Icc s t,
      dist u v ≤ δ ∧ ε < dist (X u) (X v)} ⊆
      {X | (d : ℝ≥0∞)⁻¹ ≤ pathHolderSeminorm η X} := by
    rintro X ⟨u, v, huvδ, huvε⟩
    have huv : u ≠ v := by
      intro heq
      subst v
      simp only [dist_self] at huvε
      exact (hε.trans huvε).false
    have hdist : 0 < |u.1 - v.1| := abs_pos.mpr (sub_ne_zero.mpr
      (fun heq => huv (Subtype.ext heq)))
    have hdenom : 0 < |u.1 - v.1| ^ η := Real.rpow_pos_of_pos hdist _
    have hsmall : |u.1 - v.1| ^ η ≤ ε * (d : ℝ) := by
      rw [← hδpow]
      apply Real.rpow_le_rpow (abs_nonneg _) _ hη.le
      simpa only [Subtype.dist_eq, Real.dist_eq] using huvδ
    have hratio : (d : ℝ)⁻¹ ≤ |X u - X v| / |u.1 - v.1| ^ η := by
      apply (le_div_iff₀ hdenom).2
      calc
        (d : ℝ)⁻¹ * |u.1 - v.1| ^ η ≤ (d : ℝ)⁻¹ * (ε * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hsmall (inv_nonneg.mpr hdreal.le)
        _ = ε := by field_simp [hdreal.ne']
        _ ≤ |X u - X v| := (by simpa only [Real.dist_eq] using huvε.le)
    calc
      (d : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((d : ℝ)⁻¹) := by
        rw [ENNReal.ofReal_inv_of_pos hdreal, ENNReal.ofReal_coe_nnreal]
      _ ≤ ENNReal.ofReal (|X u - X v| / |u.1 - v.1| ^ η) :=
        ENNReal.ofReal_le_ofReal hratio
      _ ≤ pathHolderSeminorm η X := le_iSup_of_le u (le_iSup_of_le v (le_iSup_of_le huv le_rfl))
  -- Markov's inequality converts the uniform moment into the modulus tail.
  calc
    Q.toMeasure _ ≤ Q.toMeasure {X | (d : ℝ≥0∞)⁻¹ ≤ pathHolderSeminorm η X} :=
      measure_mono hsubset
    _ ≤ (∫⁻ X, pathHolderSeminorm η X ∂Q.toMeasure) / (d : ℝ≥0∞)⁻¹ :=
      meas_ge_le_lintegral_div (measurable_pathHolder s t η).aemeasurable
        (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)
        (ENNReal.inv_ne_top.mpr (ENNReal.coe_ne_zero.mpr hd.ne'))
    _ ≤ C / (d : ℝ≥0∞)⁻¹ := ENNReal.div_le_div_right (hbound Q hQ) _
    _ ≤ ρ := by
      rw [div_eq_mul_inv, inv_inv, mul_comm]
      exact hdC.le

end GreensCDRP
