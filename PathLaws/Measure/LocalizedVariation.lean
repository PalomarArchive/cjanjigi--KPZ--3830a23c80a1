module

public import PathLaws.Measure.ProbabilityVariation
public import Mathlib.MeasureTheory.VectorMeasure.WithDensityVec
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.Tactic

/-! Localized density deficits for probability measures. -/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace PathLaws

/-- The positive density deficit represents half the variation and the largest
signed event difference, and localizes with a complement error (`lm:var-dist`). -/
theorem localized_density_deficit
    {X : Type*} [MeasurableSpace X]
    (P Q : ProbabilityMeasure X)
    (f : X → ℝ≥0) (hf : Measurable f)
    (hd : (P : Measure X).withDensity
      (fun x => (f x : ℝ≥0∞)) = (Q : Measure X))
    (B : Set X) (hB : MeasurableSet B) :
    let δ := fun x => max (1 - (f x : ℝ)) 0
    Integrable (fun x => (f x : ℝ)) (P : Measure X) ∧
    Integrable δ (P : Measure X) ∧
    IntegrableOn δ B (P : Measure X) ∧
    (1 / 2 : ℝ) *
      (((P : Measure X).toSignedMeasure -
        (Q : Measure X).toSignedMeasure).totalVariation univ).toReal =
        ∫ x, δ x ∂(P : Measure X) ∧
    sSup {r : ℝ | ∃ A : Set X, MeasurableSet A ∧
      r = (P : Measure X).real A - (Q : Measure X).real A} =
        ∫ x, δ x ∂(P : Measure X) ∧
    (∫ x, δ x ∂(P : Measure X)) ≤
      (∫ x in B, δ x ∂(P : Measure X)) + (P : Measure X).real Bᶜ := by
  let μ := (P : Measure X)
  let g := fun x => 1 - (f x : ℝ)
  let δ := fun x => max (g x) 0
  -- The density has mass one, so the signed density has mass zero.
  have hfi : Integrable (fun x => (f x : ℝ)) μ := by
    have hc : Integrable (fun _ : X => (1 : ℝ))
        (μ.withDensity (fun x => (f x : ℝ≥0∞))) := by
      rw [hd]
      exact integrable_const 1
    simpa only [smul_eq_mul, mul_one] using
      (integrable_withDensity_iff_integrable_coe_smul hf).1 hc
  have hset (A : Set X) (hA : MeasurableSet A) :
      (Q : Measure X).real A = ∫ x in A, (f x : ℝ) ∂μ := by
    have h := setIntegral_withDensity_eq_setIntegral_smul₀
      (μ := μ) hf.aemeasurable (fun _ : X => (1 : ℝ)) hA
    simpa [μ, hd, integral_const, measureReal_def, NNReal.smul_def] using h
  have hmass : (∫ x, (f x : ℝ) ∂μ) = 1 := by
    simpa [measureReal_def] using (hset univ MeasurableSet.univ).symm
  have hgi : Integrable g μ := (integrable_const 1).sub hfi
  have hδi : Integrable δ μ := hgi.sup (integrable_const 0)
  have hgzero : (∫ x, g x ∂μ) = 0 := by
    rw [integral_sub (integrable_const 1) hfi, hmass]
    simp [μ]
  have hevent (A : Set X) (hA : MeasurableSet A) :
      (P : Measure X).real A - (Q : Measure X).real A = ∫ x in A, g x ∂μ := by
    rw [integral_sub (integrable_const 1) hfi.integrableOn, ← hset A hA]
    simp [μ, integral_const, measureReal_def]
  let D := {x | 0 ≤ g x}
  have hD : MeasurableSet D := measurableSet_le measurable_const
    (measurable_const.sub hf.coe_nnreal_real)
  have hsplit (A C : Set X) (hC : MeasurableSet C) :
      (∫ x in A, g x ∂μ) =
        (∫ x in A ∩ C, g x ∂μ) + ∫ x in A ∩ Cᶜ, g x ∂μ := by
    simpa only [sdiff_eq] using
      (integral_inter_add_sdiff (s := A) hC hgi.integrableOn).symm
  -- On the two density sign regions, Q is respectively below and above P.
  have hpositive (A : Set X) (hA : MeasurableSet A) :
      0 ≤ (P : Measure X).real (A ∩ D) - (Q : Measure X).real (A ∩ D) := by
    rw [hevent (A ∩ D) (hA.inter hD)]
    exact setIntegral_nonneg (hA.inter hD) fun _ hx => hx.2
  have hnegative (A : Set X) (hA : MeasurableSet A) :
      (P : Measure X).real (A ∩ Dᶜ) - (Q : Measure X).real (A ∩ Dᶜ) ≤ 0 := by
    rw [hevent (A ∩ Dᶜ) (hA.inter hD.compl)]
    exact setIntegral_nonpos (hA.inter hD.compl) fun x hx =>
      (lt_of_not_ge (show ¬0 ≤ g x from hx.2)).le
  have hDmass (C : Set X) : (∫ x in C ∩ D, g x ∂μ) = ∫ x in C, δ x ∂μ := by
    rw [← setIntegral_indicator hD]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      by_cases hx : 0 ≤ g x
      · simp [D, δ, hx]
      · simp [D, δ, hx, max_eq_right (le_of_not_ge hx)]
  -- Localize an arbitrary event, discard its nonpositive region, then enlarge
  -- the positive region by subtracting the nonnegative complementary event.
  have hlocalized (A C : Set X) (hA : MeasurableSet A) (hC : MeasurableSet C) :
      (P : Measure X).real (A ∩ C) - (Q : Measure X).real (A ∩ C) ≤
        ∫ x in C, δ x ∂μ := by
    have hn := hnegative (A ∩ C) (hA.inter hC)
    rw [hevent _ ((hA.inter hC).inter hD.compl)] at hn
    have hp := hpositive (Aᶜ ∩ C) (hA.compl.inter hC)
    rw [hevent _ ((hA.compl.inter hC).inter hD)] at hp
    have hexpand : (∫ x in C ∩ D, g x ∂μ) =
        (∫ x in (A ∩ C) ∩ D, g x ∂μ) + ∫ x in (Aᶜ ∩ C) ∩ D, g x ∂μ := by
      simpa only [inter_assoc, inter_left_comm, inter_comm] using hsplit (C ∩ D) A hA
    rw [hevent (A ∩ C) (hA.inter hC), hsplit (A ∩ C) D hD, ← hDmass C]
    linarith only [hn, hp, hexpand]
  -- Split the original event at B; its complementary signed mass is at most P(Bᶜ).
  have hbound (A : Set X) (hA : MeasurableSet A) :
      (P : Measure X).real A - (Q : Measure X).real A ≤
        (∫ x in B, δ x ∂μ) + μ.real Bᶜ := by
    have hlocalA := hlocalized A B hA hB
    have hcompl : (P : Measure X).real (A ∩ Bᶜ) -
        (Q : Measure X).real (A ∩ Bᶜ) ≤ μ.real Bᶜ := by
      exact (sub_le_self _ (measureReal_nonneg)).trans
        (measureReal_mono inter_subset_right (measure_ne_top _ _))
    rw [hevent (A ∩ B) (hA.inter hB)] at hlocalA
    rw [hevent (A ∩ Bᶜ) (hA.inter hB.compl)] at hcompl
    rw [hevent A hA, hsplit A B hB]
    exact add_le_add hlocalA hcompl
  -- Take the event supremum only after the localized estimate is established.
  have hsupLocal : sSup {r : ℝ | ∃ A : Set X, MeasurableSet A ∧
      r = (P : Measure X).real A - (Q : Measure X).real A} ≤
        (∫ x in B, δ x ∂μ) + μ.real Bᶜ := by
    have hupper : ∀ r ∈ {r : ℝ | ∃ A : Set X, MeasurableSet A ∧
        r = (P : Measure X).real A - (Q : Measure X).real A},
        r ≤ (∫ x in B, δ x ∂μ) + μ.real Bᶜ := by
      rintro r ⟨A, hA, rfl⟩
      exact hbound A hA
    exact csSup_le ⟨0, ∅, MeasurableSet.empty, by simp⟩ hupper
  -- At C = univ, the same local argument bounds every event by the full deficit;
  -- the density sign region attains that bound.
  have hsup : sSup {r : ℝ | ∃ A : Set X, MeasurableSet A ∧
      r = (P : Measure X).real A - (Q : Measure X).real A} = ∫ x, δ x ∂μ := by
    have hupper : ∀ r ∈ {r : ℝ | ∃ A : Set X, MeasurableSet A ∧
        r = (P : Measure X).real A - (Q : Measure X).real A},
        r ≤ ∫ x, δ x ∂μ := by
      rintro r ⟨A, hA, rfl⟩
      simpa only [inter_univ, Measure.restrict_univ] using
        hlocalized A univ hA MeasurableSet.univ
    have hattain : (P : Measure X).real D - (Q : Measure X).real D =
        ∫ x, δ x ∂μ := by
      exact (hevent D hD).trans (by
        simpa only [univ_inter, Measure.restrict_univ] using hDmass univ)
    apply le_antisymm
    · exact csSup_le ⟨0, ∅, MeasurableSet.empty, by simp⟩ hupper
    · exact le_csSup ⟨_, hupper⟩ ⟨D, hD, hattain.symm⟩
  -- The variation of the signed density is its absolute integral; zero mass
  -- makes the positive and negative masses equal.
  have hsigned : (P : Measure X).toSignedMeasure - (Q : Measure X).toSignedMeasure =
      μ.withDensityᵥ g := by
    ext A hA
    rw [Measure.toSignedMeasure_sub_apply hA, withDensityᵥ_apply hgi hA]
    exact hevent A hA
  have hvar : (((P : Measure X).toSignedMeasure -
      (Q : Measure X).toSignedMeasure).totalVariation univ).toReal =
      ∫ x, |g x| ∂μ := by
    rw [hsigned, SignedMeasure.totalVariation_eq_variation,
      Measure.variation_withDensityᵥ hgi, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]
    rw [← ofReal_integral_norm_eq_lintegral_enorm hgi,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => norm_nonneg _)]
    rfl
  have hhalf : (1 / 2 : ℝ) * (((P : Measure X).toSignedMeasure -
      (Q : Measure X).toSignedMeasure).totalVariation univ).toReal = ∫ x, δ x ∂μ := by
    have habs := integral_abs_eq_two_mul_integral_posPart_sub_integral hgi
    rw [hgzero, sub_zero] at habs
    rw [hvar, habs]
    change (1 / 2 : ℝ) * (2 * ∫ x, δ x ∂μ) = _
    ring
  have hlocal : (∫ x, δ x ∂μ) ≤ (∫ x in B, δ x ∂μ) + μ.real Bᶜ := by
    rw [← hsup]
    exact hsupLocal
  exact ⟨hfi, hδi, hδi.integrableOn, hhalf, hsup, hlocal⟩

end PathLaws
