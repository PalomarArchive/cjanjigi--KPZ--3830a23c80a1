module

public import GreensCDRP.Polymer.PathLaw
public import GreensCDRP.Frozen.Assumptions.PathHolderSeminorm
import GreensCDRP.Continuity.Provider.KolmogorovChentsovIsotropic
import GreensCDRP.Continuity.Provider.KolmogorovChentsovVersion
import GreensCDRP.Continuity.KCRoundNest
import GreensCDRP.Continuity.RnFieldLowerJensen
import Mathlib.Tactic

/-!
# Quantitative path Hölder bounds from increments

The isotropic application of `thm:KC` in `lem:Qbridge`: rescale the time interval,
identify the continuous modification, restrict to an edge, and take the moment root.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

private theorem triangle_holder_moment_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → ↥(kolmogorovChentsovIndexSet 0 0) → ℝ)
    (hFc : ∀ ω, Continuous (F ω)) (hFm : ∀ r, Measurable fun ω => F ω r)
    (A α γ η : ℝ) (hA : 0 ≤ A) (hα : 0 < α) (hγ : 0 < γ)
    (hη : η ∈ Ioo 0 (α / γ))
    (hinc : ∀ r s : ↥(kolmogorovChentsovIndexSet 0 0),
      (∫⁻ ω, ENNReal.ofReal (|F ω s - F ω r| ^ γ) ∂μ) ≤
        ENNReal.ofReal (A * ∑ i, |s.1 i - r.1 i| ^ (2 + α))) :
    (∫⁻ ω, (⨆ (r : ↥(kolmogorovChentsovIndexSet 0 0)) (s : ↥(kolmogorovChentsovIndexSet 0 0)) (_ : r ≠ s),
      ENNReal.ofReal (|F ω s - F ω r| / ∑ i : Fin 2, |s.1 i - r.1 i| ^ η)) ^ γ ∂μ) ≤
      ENNReal.ofReal (A * (∑ _i : Fin 2, (2 : ℝ) ^ (η + 1) /
        ((1 - (2 : ℝ) ^ (η - α / γ)) * (1 - (2 : ℝ) ^ (-(α / γ))))) ^ γ) := by
  -- Apply the sealed isotropic theorem to the dyadic evaluations.
  let X : ↥(kolmogorovChentsovDyadicSet 0 0) → Ω → ℝ := fun r ω =>
    F ω ⟨r.1, kcDyadicSet_subset_kcIndexSet 0 0 r.2⟩
  obtain ⟨Y, hYc, hYm, hYd, hYb⟩ :=
    Provider.kolmogorov_chentsov_isotropic 0 0 ⟨le_rfl, one_pos⟩ ℝ Ω μ X
      (fun r => hFm _) A α γ hA hα hγ (fun r s => by
        simpa only [X, Real.dist_eq, Nat.reduceAdd, Nat.cast_ofNat] using
          hinc ⟨r.1, kcDyadicSet_subset_kcIndexSet 0 0 r.2⟩
            ⟨s.1, kcDyadicSet_subset_kcIndexSet 0 0 s.2⟩)
  -- The sealed version theorem identifies the continuous processes simultaneously.
  have hYF : ∀ᵐ ω ∂μ, ∀ s, Y s ω = F ω s :=
    (Provider.kolmogorov_chentsov_isModification_of_ae_eq_on_dyadics 0 0 ⟨le_rfl, one_pos⟩ ℝ Ω μ
      (fun r ω => F ω r) hFm A (fun _ => α) γ hA (fun _ => hα) hγ
      (fun r s => by
        simpa only [Real.dist_eq, Nat.reduceAdd, Nat.cast_ofNat] using hinc r s)
      Y hYc hYm hYd).2 (ae_of_all _ hFc)
  refine (le_of_eq (lintegral_congr_ae ?_)).trans (hYb (fun _ => η) (fun _ => hη))
  filter_upwards [hYF] with ω h
  have h' : ∀ s, Y s ω = F ω s := h
  change (ENNReal.orderIsoRpow γ hγ _ : ℝ≥0∞) = _
  simp only [OrderIso.map_iSup, ENNReal.orderIsoRpow_apply, h', Real.dist_eq]
  refine iSup_congr fun r => iSup_congr fun s => iSup_congr fun _ => ?_
  have hden : 0 ≤ ∑ i : Fin 2, |s.1 i - r.1 i| ^ η :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hden),
    ENNReal.ofReal_rpow_of_nonneg (div_nonneg (abs_nonneg _) hden) hγ.le]

/-- `lem:Qbridge`: a uniform increment moment bound gives the expected path Hölder
seminorm, with duration factor `(t-s)^(1/2-η)`. The constant depends only on `η,γ`. -/
theorem lintegral_pathHolder_le_of_increment_bound :
    ∀ η γ : ℝ, 4 < γ → η ∈ Ioo 0 (1 / 2 - 2 / γ) →
    ∃ C : ℝ, 0 < C ∧ ∀ (s t : ℝ) (_h : s < t) (Q : PathLaw s t) (A : ℝ),
      0 ≤ A →
      (∀ u v : ↥(Icc s t),
        (∫⁻ w, ENNReal.ofReal (|w u - w v| ^ γ) ∂Q.toMeasure) ≤
          ENNReal.ofReal (A * dist u v ^ (γ / 2))) →
      (∫⁻ w, pathHolderSeminorm η w ∂Q.toMeasure) ≤
        ENNReal.ofReal (C * A ^ (1 / γ) * (t - s) ^ (1 / 2 - η)) := by
  intro η γ hγ4 hη
  have hγ : 0 < γ := lt_trans (by norm_num) hγ4
  let α := γ / 2 - 2
  have hα : 0 < α := by dsimp [α]; linarith
  have hαγ : α / γ = 1 / 2 - 2 / γ := by dsimp [α]; field_simp
  let B : ℝ := ∑ _i : Fin 2, (2 : ℝ) ^ (η + 1) /
    ((1 - (2 : ℝ) ^ (η - α / γ)) * (1 - (2 : ℝ) ^ (-(α / γ))))
  have hB : 0 < B := by
    have h₁ : (2 : ℝ) ^ (η - α / γ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by rw [hαγ]; linarith [hη.2])
    have h₂ : (2 : ℝ) ^ (-(α / γ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos (div_pos hα hγ))
    have hden : 0 < (1 - (2 : ℝ) ^ (η - α / γ)) * (1 - (2 : ℝ) ^ (-(α / γ))) :=
      mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)
    dsimp [B]
    simp only [Fin.sum_univ_two]
    positivity
  refine ⟨B, hB, ?_⟩
  intro s t hst Q A hA hinc
  let L := t - s
  have hL : 0 < L := sub_pos.mpr hst
  -- Rescale the time triangle to the given interval and use one coordinate of the field.
  let e : ↥(kolmogorovChentsovIndexSet 0 0) → ↥(Icc s t) := fun r =>
    ⟨s + L * r.1 1, by
      have hr := mem_Icc_of_mem_kcIndexSet r.2 (1 : Fin 2)
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg hL.le hr.1)
      · have hh := mul_le_mul_of_nonneg_left hr.2 hL.le
        dsimp [L] at hh ⊢
        linarith⟩
  let F : Path s t → ↥(kolmogorovChentsovIndexSet 0 0) → ℝ := fun w r => w (e r)
  have he : Continuous e := by
    apply Continuous.subtype_mk
    exact continuous_const.add (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))
  have hFc : ∀ w, Continuous (F w) := fun w => w.continuous.comp he
  have hFm : ∀ r, Measurable fun w => F w r := fun r =>
    ContinuousMap.measurable_eval (e r)
  have hscaled : ∀ r q : ↥(kolmogorovChentsovIndexSet 0 0),
      dist (e r) (e q) = L * |r.1 1 - q.1 1| := by
    intro r q
    change |(s + L * r.1 1) - (s + L * q.1 1)| = _
    rw [show (s + L * r.1 1) - (s + L * q.1 1) = L * (r.1 1 - q.1 1) by ring,
      abs_mul, abs_of_pos hL]
  have hincF : ∀ r q : ↥(kolmogorovChentsovIndexSet 0 0),
      (∫⁻ w, ENNReal.ofReal (|F w q - F w r| ^ γ) ∂Q.toMeasure) ≤
        ENNReal.ofReal ((A * L ^ (γ / 2)) * ∑ i : Fin 2, |q.1 i - r.1 i| ^ (2 + α)) := by
    intro r q
    refine (hinc (e q) (e r)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hscaled, Real.mul_rpow hL.le (abs_nonneg _)]
    have hexp : 2 + α = γ / 2 := by dsimp [α]; ring
    rw [hexp, Fin.sum_univ_two]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _))
      (mul_nonneg hA (Real.rpow_nonneg hL.le _))
  let K : Path s t → ℝ≥0∞ := fun w =>
    ⨆ (r : ↥(kolmogorovChentsovIndexSet 0 0)) (q : ↥(kolmogorovChentsovIndexSet 0 0)) (_ : r ≠ q),
      ENNReal.ofReal (|F w q - F w r| / ∑ i : Fin 2, |q.1 i - r.1 i| ^ η)
  have hKC : (∫⁻ w, K w ^ γ ∂Q.toMeasure) ≤
      ENNReal.ofReal ((A * L ^ (γ / 2)) * B ^ γ) :=
    triangle_holder_moment_le Q.toMeasure F hFc hFm (A * L ^ (γ / 2)) α γ η
      (mul_nonneg hA (Real.rpow_nonneg hL.le _)) hα hγ (by rwa [hαγ]) hincF
  -- Read the original interval from the edge whose first coordinate is zero.
  let R : ↥(Icc s t) → ↥(kolmogorovChentsovIndexSet 0 0) := fun u =>
    ⟨![0, (u.1 - s) / L], by
      have hu₀ : 0 ≤ (u.1 - s) / L := div_nonneg (sub_nonneg.mpr u.2.1) hL.le
      have hu₁ : (u.1 - s) / L ≤ 1 := (div_le_one hL).mpr (by dsimp [L]; linarith [u.2.2])
      refine ⟨fun i => Fin.elim0 i, ?_⟩
      change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0 + 0 ∧
        0 + 0 ≤ (u.1 - s) / L ∧ (u.1 - s) / L ≤ 1
      simpa only [add_zero] using
        (show 0 ≤ (0 : ℝ) ∧ (0 : ℝ) ≤ 0 ∧ 0 ≤ (u.1 - s) / L ∧ (u.1 - s) / L ≤ 1
          from ⟨le_rfl, le_rfl, hu₀, hu₁⟩)⟩
  have heR : ∀ u, e (R u) = u := by
    intro u
    apply Subtype.ext
    change s + L * ((u.1 - s) / L) = u.1
    rw [mul_comm L, div_mul_cancel₀ _ hL.ne']
    ring
  have hcmp : ∀ w, pathHolderSeminorm η w ≤ ENNReal.ofReal (L ^ (-η)) * K w := by
    intro w
    refine iSup_le fun u => iSup_le fun v => iSup_le fun huv => ?_
    have hRvRu : R v ≠ R u := fun h => huv (by rw [← heR u, ← heR v, h])
    have hpair : ENNReal.ofReal (|F w (R u) - F w (R v)| /
        ∑ i : Fin 2, |(R u).1 i - (R v).1 i| ^ η) ≤ K w :=
      le_iSup_of_le (R v) (le_iSup_of_le (R u) (le_iSup_of_le hRvRu le_rfl))
    have hden : (∑ i : Fin 2, |(R u).1 i - (R v).1 i| ^ η) =
        |u.1 - v.1| ^ η / L ^ η := by
      simp only [R, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        sub_self, abs_zero, Real.zero_rpow hη.1.ne', zero_add]
      rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hL,
        Real.div_rpow (abs_nonneg _) hL.le]
    have hnum : F w (R u) - F w (R v) = w u - w v := by dsimp [F]; rw [heR, heR]
    have hratio : |w u - w v| / |u.1 - v.1| ^ η =
        L ^ (-η) * (|F w (R u) - F w (R v)| /
          ∑ i : Fin 2, |(R u).1 i - (R v).1 i| ^ η) := by
      rw [hnum, hden, Real.rpow_neg hL.le]
      have hpow : L ^ η ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hL _)
      rw [div_div_eq_mul_div, mul_comm (|w u - w v|) (L ^ η),
        ← mul_div_assoc, inv_mul_cancel_left₀ hpow]
    rw [hratio, ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _)]
    exact mul_le_mul_right hpair _
  -- Undo the seminorm scaling, then apply the probability-space moment-root inequality.
  have hroot : (∫⁻ w, K w ∂Q.toMeasure) ≤
      ENNReal.ofReal (((A * L ^ (γ / 2)) * B ^ γ) ^ (1 / γ)) := by
    have hJ := lintegral_rpow_le_rpow_lintegral_rpow (Path s t) Q.toMeasure K 1 γ
      one_pos (by linarith)
    simp only [ENNReal.rpow_one] at hJ
    refine hJ.trans ((ENNReal.rpow_le_rpow hKC (by positivity)).trans_eq ?_)
    exact ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)
  calc
    (∫⁻ w, pathHolderSeminorm η w ∂Q.toMeasure)
        ≤ ∫⁻ w, ENNReal.ofReal (L ^ (-η)) * K w ∂Q.toMeasure := lintegral_mono hcmp
    _ = ENNReal.ofReal (L ^ (-η)) * ∫⁻ w, K w ∂Q.toMeasure :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (L ^ (-η)) *
        ENNReal.ofReal (((A * L ^ (γ / 2)) * B ^ γ) ^ (1 / γ)) := mul_le_mul_right hroot _
    _ = ENNReal.ofReal (B * A ^ (1 / γ) * L ^ (1 / 2 - η)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hL.le _),
        Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow hA (by positivity),
        ← Real.rpow_mul hL.le]
      have h₁ : γ / 2 * (1 / γ) = (1 : ℝ) / 2 := by field_simp
      have hBroot : (B ^ γ) ^ (1 / γ) = B := by
        simpa only [one_div] using Real.rpow_rpow_inv hB.le hγ.ne'
      rw [h₁, hBroot]
      congr 1
      rw [show 1 / 2 - η = -η + 1 / 2 by ring, Real.rpow_add hL]
      ring

end GreensCDRP

end
