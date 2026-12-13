module

public import KPZErgodicity.Frozen.AppendixC.Green
public import KPZErgodicity.Frozen.AppendixC.PositiveFiniteIntegral
public import GreensCDRP.KMG.Provider.StrictTotalPositivity
public import PathLaws.Measure.HalfLineRatio
public import Mathlib.Order.Fin.Tuple

/-! Ordered Green-function ratios and their weighted half-line comparisons. -/

@[expose] public section

namespace KPZErgodicity.AppendixC

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

private theorem green_pos (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z) (s t : ℝ) (hst : s < t) (v x : ℝ) :
    0 < green z s v t x hst := by
  have h := hz 1 (by decide) s t hst 1 (fun _ => x) (fun _ => v)
    (by intro i j hij; have : i = j := Subsingleton.elim _ _; exact (ne_of_lt hij this).elim)
    (by intro i j hij; have : i = j := Subsingleton.elim _ _; exact (ne_of_lt hij this).elim)
  change 0 < Matrix.det (Matrix.of (fun (_ : Fin 1) (_ : Fin 1) => green z s v t x hst)) at h
  rw [Matrix.det_fin_one] at h
  exact h

private theorem green_minor (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z) (s t : ℝ) (hst : s < t)
    (v w x y : ℝ) (hvw : v < w) (hxy : x < y) :
    0 < green z s v t x hst * green z s w t y hst -
      green z s v t y hst * green z s w t x hst := by
  have h := hz 2 (by decide) s t hst 1 ![x, y] ![v, w]
    (strictMono_vecEmpty.vecCons hxy)
    (strictMono_vecEmpty.vecCons hvw)
  change 0 < Matrix.det (Matrix.of (fun (i j : Fin 2) =>
    green z s (![v, w] i) t (![x, y] j) hst)) at h
  rw [Matrix.det_fin_two] at h
  exact h

/-- `lm:comp`: one measurable probability-one event supports all the ordered
point comparisons and both pairs of weighted half-line comparisons. -/
theorem comparison_principle_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ Ω₀ : Set Ω, MeasurableSet Ω₀ ∧ P Ω₀ = 1 ∧ ∀ ω ∈ Ω₀,
      -- crossing
      (∀ (x y : ℝ), x < y → ∀ (s t : ℝ) (hst : s < t) (v w : ℝ), v < w →
        green (Z ω) s v t y hst / green (Z ω) s v t x hst <
          green (Z ω) s w t y hst / green (Z ω) s w t x hst) ∧
      -- comp
      (∀ (x y : ℝ), x < y → ∀ (s t : ℝ) (hst : s < t) (z : ℝ) (f : ℝ → ℝ),
        (∀ u, 0 ≤ f u) →
        positive_finite_integral (fun w => green (Z ω) s w t y hst * f w) (Iic z) →
        positive_finite_integral (fun w => green (Z ω) s w t x hst * f w) (Iic z) →
        positive_finite_integral (fun w => green (Z ω) s w t y hst * f w) (Ici z) →
        positive_finite_integral (fun w => green (Z ω) s w t x hst * f w) (Ici z) →
        (∫ w in Iic z, green (Z ω) s w t y hst * f w) /
            (∫ w in Iic z, green (Z ω) s w t x hst * f w) <
          green (Z ω) s z t y hst / green (Z ω) s z t x hst ∧
        green (Z ω) s z t y hst / green (Z ω) s z t x hst <
          (∫ w in Ici z, green (Z ω) s w t y hst * f w) /
            (∫ w in Ici z, green (Z ω) s w t x hst * f w)) ∧
      -- comp2
      (∀ (v z : ℝ), v < z → ∀ (s t : ℝ) (hst : s < t) (x : ℝ) (f : ℝ → ℝ),
        (∀ u, 0 ≤ f u) →
        positive_finite_integral (fun u => green (Z ω) s z t u hst * f u) (Iic x) →
        positive_finite_integral (fun u => green (Z ω) s v t u hst * f u) (Iic x) →
        positive_finite_integral (fun u => green (Z ω) s z t u hst * f u) (Ici x) →
        positive_finite_integral (fun u => green (Z ω) s v t u hst * f u) (Ici x) →
        (∫ u in Iic x, green (Z ω) s z t u hst * f u) /
            (∫ u in Iic x, green (Z ω) s v t u hst * f u) <
          green (Z ω) s z t x hst / green (Z ω) s v t x hst ∧
        green (Z ω) s z t x hst / green (Z ω) s v t x hst <
          (∫ u in Ici x, green (Z ω) s z t u hst * f u) /
            (∫ u in Ici x, green (Z ω) s v t u hst * f u)) :=
by
  -- Choose a measurable probability-one subset of the common positivity event.
  have hae := GreensCDRP.Provider.greenFunction_strict_total_positivity_ae Ω P W hW Z hZ
  obtain ⟨N, hNsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hae)
  refine ⟨Nᶜ, hNm.compl, ?_, ?_⟩
  · exact (prob_compl_eq_one_iff hNm).mpr hN
  intro ω hω
  have hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction (Z ω) := by
    by_contra hn
    exact hω (hNsub hn)
  have hp := green_pos (Z ω) hz
  -- Expand the ordered two-by-two determinant and divide by positive entries.
  have hc : ∀ x y : ℝ, x < y → ∀ s t : ℝ, ∀ hst : s < t,
      StrictMono (fun v => green (Z ω) s v t y hst / green (Z ω) s v t x hst) := by
    intro x y hxy s t hst v w hvw
    apply (div_lt_div_iff₀ (hp s t hst v x) (hp s t hst w x)).mpr
    have hm := green_minor (Z ω) hz s t hst v w x y hvw hxy
    nlinarith only [hm]
  have ht : ∀ v w : ℝ, v < w → ∀ s t : ℝ, ∀ hst : s < t,
      StrictMono (fun x => green (Z ω) s w t x hst / green (Z ω) s v t x hst) := by
    intro v w hvw s t hst x y hxy
    apply (div_lt_div_iff₀ (hp s t hst v x) (hp s t hst v y)).mpr
    have hm := green_minor (Z ω) hz s t hst v w x y hvw hxy
    nlinarith only [hm]
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy s t hst v w hvw
    exact hc x y hxy s t hst hvw
  · -- Apply the weighted half-line result in the starting variable.
    intro x y hxy s t hst c f hf hAL hBL hAR hBR
    apply PathLaws.strict_halfLine_ratios _ _ f c
      (fun v => hp s t hst v x) hf (hc x y hxy s t hst)
    intro S hS
    rcases hS with rfl | rfl
    · exact ⟨hAL.1, hBL.1, hBL.2⟩
    · exact ⟨hAR.1, hBR.1, hBR.2⟩
  · -- Apply the same result in the terminal variable.
    intro v w hvw s t hst c f hf hAL hBL hAR hBR
    apply PathLaws.strict_halfLine_ratios _ _ f c
      (fun x => hp s t hst v x) hf (ht v w hvw s t hst)
    intro S hS
    rcases hS with rfl | rfl
    · exact ⟨hAL.1, hBL.1, hBL.2⟩
    · exact ⟨hAR.1, hBR.1, hBR.2⟩

end KPZErgodicity.AppendixC

end
