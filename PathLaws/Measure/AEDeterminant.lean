module

public import Mathlib.LinearAlgebra.Matrix.Nonsingular
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Almost-everywhere nonsingularity from null preimages of proper subspaces. -/

@[expose] public section

open MeasureTheory

namespace PathLaws

/-- The Fubini step in `prop:KMG` (D1): if a measurable vector function has null
preimages of every proper subspace, almost every square tuple of its values has
nonzero determinant. -/
theorem ae_det_ne_zero_of_null_subspace_preimages
    {A : Type*} [MeasurableSpace A]
    (ν : Measure A) [SigmaFinite ν] {n : ℕ} (v : A → Fin n → ℝ) (hv : Measurable v)
    (hnull : ∀ H : Submodule ℝ (Fin n → ℝ), H ≠ ⊤ →
      ν (v ⁻¹' (H : Set (Fin n → ℝ))) = 0) :
    ∀ᵐ w ∂Measure.pi (fun _ : Fin n => ν), Matrix.det (fun i j => v (w j) i) ≠ 0 := by
  classical
  -- Induct on the number of columns, keeping the ambient dimension fixed.
  have hind : ∀ k : ℕ, k ≤ n →
      ∀ᵐ w ∂Measure.pi (fun _ : Fin k => ν),
        LinearIndependent ℝ (fun j => v (w j)) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact Filter.Eventually.of_forall fun _ => linearIndependent_empty_type
    | succ k ih =>
        intro hk
        let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => A) 0
        -- The independence locus is Borel, so the sectional null statements admit Fubini.
        have hmeas : MeasurableSet
            {p : A × (Fin k → A) | LinearIndependent ℝ (fun j => v (e.symm p j))} :=
          isOpen_setOfPred_linearIndependent.measurableSet.preimage <|
            measurable_pi_iff.mpr fun j =>
              hv.comp ((measurable_pi_apply j).comp e.symm.measurable)
        have hsections : ∀ᵐ w ∂Measure.pi (fun _ : Fin k => ν),
            ∀ᵐ a ∂ν, LinearIndependent ℝ (fun j => v (e.symm (a, w) j)) := by
          filter_upwards [ih (Nat.le_of_succ_le hk)] with w hw
          -- Fewer than n columns span a proper subspace.
          have hproper : Submodule.span ℝ (Set.range (fun j => v (w j))) ≠ ⊤ := by
            intro htop
            have hdim := finrank_le_of_span_eq_top htop
            simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
            omega
          -- The next column avoids that span almost everywhere.
          have havoid : ∀ᵐ a ∂ν,
              v a ∉ Submodule.span ℝ (Set.range (fun j => v (w j))) := by
            filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hnull _ hproper)] with a ha
            exact fun hmem => ha (Set.mem_preimage.mpr (SetLike.mem_coe.mpr hmem))
          filter_upwards [havoid] with a ha
          have he : e.symm (a, w) = Fin.cons a w := by
            change Fin.insertNthEquiv (fun _ : Fin (k + 1) => A) 0 (a, w) = _
            rw [Fin.insertNthEquiv_zero]
            rfl
          rw [he]
          change LinearIndependent ℝ (v ∘ Fin.cons a w)
          rw [Fin.comp_cons]
          exact hw.finCons ha
        -- Fubini joins the new column to the preceding independent columns.
        have hprod := (Measure.ae_prod_iff_ae_ae hmeas).mpr
          ((Measure.ae_ae_comm hmeas).mpr hsections)
        have hpull := (measurePreserving_piFinSuccAbove
          (fun _ : Fin (k + 1) => ν) 0).quasiMeasurePreserving.ae hprod
        change ∀ᵐ w ∂Measure.pi (fun _ : Fin (k + 1) => ν),
          LinearIndependent ℝ (fun j => v (e.symm (e w) j)) at hpull
        simpa only [MeasurableEquiv.symm_apply_apply] using hpull
  -- At n columns, linear independence is equivalent to a nonzero determinant.
  filter_upwards [hind n le_rfl] with w hw
  exact Matrix.nonsingular_iff_det_ne_zero.mp (Matrix.Nonsingular.of_linearIndependent_col hw)

end PathLaws
