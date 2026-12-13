module

public import GreensCDRP.Frozen.Assumptions.FormalTV
public import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure

/-!
# Compact restrictions of formal total variation

The formal difference in Appendix `app:top` has compatible total variations on
the intervals `[-n,n]`. Their supremum restricts to the finite signed variation
on each such interval and is bounded by the sum of the two positive measures.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set

private theorem totalVariation_sub_restrict {α : Type*} [MeasurableSpace α]
    (μ ζ : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ζ]
    {E : Set α} (hE : MeasurableSet E) :
    ((μ.restrict E).toSignedMeasure - (ζ.restrict E).toSignedMeasure).totalVariation =
      (μ.toSignedMeasure - ζ.toSignedMeasure).totalVariation.restrict E := by
  rw [SignedMeasure.totalVariation_eq_variation, SignedMeasure.totalVariation_eq_variation,
    ← VectorMeasure.variation_restrict hE, VectorMeasure.restrict_sub,
    VectorMeasure.restrict_toSignedMeasure hE, VectorMeasure.restrict_toSignedMeasure hE]

private theorem restrict_iSup {α ι : Type*} [MeasurableSpace α]
    (ν : ι → Measure α) {E : Set α} (hE : MeasurableSet E) :
    (⨆ i, ν i).restrict E = ⨆ i, (ν i).restrict E := by
  -- Split each measure over the set and its complement before taking the supremum.
  have hbound : (⨆ i, ν i) ≤ (⨆ i, (ν i).restrict E) + (⨆ i, ν i).restrict Eᶜ := by
    refine iSup_le fun i => ?_
    calc
      ν i = (ν i).restrict E + (ν i).restrict Eᶜ :=
        (Measure.restrict_add_restrict_compl hE).symm
      _ ≤ (⨆ i, (ν i).restrict E) + (⨆ i, ν i).restrict Eᶜ :=
        add_le_add (le_iSup (fun j => (ν j).restrict E) i)
          (Measure.restrict_mono_measure (le_iSup ν i) Eᶜ)
  apply le_antisymm
  · calc
      (⨆ i, ν i).restrict E ≤
          ((⨆ i, (ν i).restrict E) + (⨆ i, ν i).restrict Eᶜ).restrict E :=
        Measure.restrict_mono_measure hbound E
      _ = (⨆ i, (ν i).restrict E).restrict E := by
        rw [Measure.restrict_add, Measure.restrict_restrict hE, inter_compl_self,
          Measure.restrict_empty, add_zero]
      _ ≤ ⨆ i, (ν i).restrict E := Measure.restrict_le_self
  · exact iSup_le fun i => Measure.restrict_mono_measure (le_iSup ν i) E

private theorem totalVariation_Icc_restrict (μ ζ : Measure ℝ)
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ζ] {m n : ℕ} (hmn : m ≤ n) :
    letI : IsFiniteMeasure (μ.restrict (Icc (-(n : ℝ)) n)) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    letI : IsFiniteMeasure (ζ.restrict (Icc (-(n : ℝ)) n)) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    letI : IsFiniteMeasure (μ.restrict (Icc (-(m : ℝ)) m)) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    letI : IsFiniteMeasure (ζ.restrict (Icc (-(m : ℝ)) m)) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    (((μ.restrict (Icc (-(n : ℝ)) n)).toSignedMeasure -
      (ζ.restrict (Icc (-(n : ℝ)) n)).toSignedMeasure).totalVariation).restrict
        (Icc (-(m : ℝ)) m) =
      ((μ.restrict (Icc (-(m : ℝ)) m)).toSignedMeasure -
        (ζ.restrict (Icc (-(m : ℝ)) m)).toSignedMeasure).totalVariation := by
  let : IsFiniteMeasure (μ.restrict (Icc (-(n : ℝ)) n)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  let : IsFiniteMeasure (ζ.restrict (Icc (-(n : ℝ)) n)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hsubset : Icc (-(m : ℝ)) m ⊆ Icc (-(n : ℝ)) n :=
    Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hmn)) (Nat.cast_le.mpr hmn)
  -- Restriction of both positive measures commutes with signed variation.
  simpa only [Measure.restrict_restrict_of_subset hsubset] using
    (totalVariation_sub_restrict (μ.restrict (Icc (-(n : ℝ)) n))
      (ζ.restrict (Icc (-(n : ℝ)) n)) (E := Icc (-(m : ℝ)) m) measurableSet_Icc).symm

/-- On `[-n,n]`, formal total variation equals the variation of the finite signed
difference there (Appendix `app:top`, formal signed measures). -/
theorem formalTV_restrict_Icc (μ ζ : Measure ℝ)
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ζ] (n : ℕ) :
    let E := Icc (-(n : ℝ)) n
    letI : IsFiniteMeasure (μ.restrict E) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    letI : IsFiniteMeasure (ζ.restrict E) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    (formalTV μ ζ).restrict E =
      ((μ.restrict E).toSignedMeasure - (ζ.restrict E).toSignedMeasure).totalVariation := by
  let ν : ℕ → Measure ℝ := fun m =>
    letI : IsFiniteMeasure (μ.restrict (Icc (-(m : ℝ)) m)) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    letI : IsFiniteMeasure (ζ.restrict (Icc (-(m : ℝ)) m)) :=
      isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
    ((μ.restrict (Icc (-(m : ℝ)) m)).toSignedMeasure -
      (ζ.restrict (Icc (-(m : ℝ)) m)).toSignedMeasure).totalVariation
  have hcompatible : ∀ m k, m ≤ k → (ν k).restrict (Icc (-(m : ℝ)) m) = ν m :=
    fun _ _ hmk => totalVariation_Icc_restrict μ ζ hmk
  -- Compatibility makes the finite-interval variations an increasing family.
  have hmono : Monotone ν := fun m k hmk =>
    (hcompatible m k hmk).symm.le.trans Measure.restrict_le_self
  have hupper : ∀ m, (ν m).restrict (Icc (-(n : ℝ)) n) ≤ ν n := by
    intro m
    rcases le_total m n with hmn | hnm
    · exact Measure.restrict_le_self.trans (hmono hmn)
    · exact (hcompatible n m hnm).le
  -- Restrict the defining supremum; its n-th term attains this restricted supremum.
  change (⨆ m, ν m).restrict (Icc (-(n : ℝ)) n) = ν n
  rw [restrict_iSup ν measurableSet_Icc]
  exact le_antisymm (iSup_le hupper)
    ((hcompatible n n le_rfl).symm.le.trans
      (le_iSup (fun m => (ν m).restrict (Icc (-(n : ℝ)) n)) n))

/-- Formal total variation is bounded by the sum of its two positive measures
(Appendix `app:top`, formal signed measures; used in `prop:m2mboch:TV`). -/
theorem formalTV_le_add (μ ζ : Measure ℝ)
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ζ] :
    formalTV μ ζ ≤ μ + ζ := by
  -- Bound each finite signed variation by the sum using the variation triangle inequality.
  unfold formalTV
  refine iSup_le fun n => ?_
  let : IsFiniteMeasure (μ.restrict (Icc (-(n : ℝ)) n)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  let : IsFiniteMeasure (ζ.restrict (Icc (-(n : ℝ)) n)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  rw [SignedMeasure.totalVariation_eq_variation]
  exact VectorMeasure.variation_sub_le.trans
    (by
      rw [Measure.variation_toSignedMeasure, Measure.variation_toSignedMeasure]
      exact add_le_add Measure.restrict_le_self Measure.restrict_le_self)

end GreensCDRP

end
