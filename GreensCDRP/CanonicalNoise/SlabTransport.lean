module

public import GreensCDRP.Noise.SigmaBasic
public import GreensCDRP.Frozen.Assumptions.S7Shift
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Exact transport of CDRP noise slabs

The supported tests and the ambient measurable null events both transport under a
measure-preserving equivalence. Covariance is used separately for each test, with
null-event absorption as in `sec:setting`; the sign is that of Appendix E time shifts.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter

local notation "PlaneL2" => Lp ℝ 2 (volume : Measure (ℝ × ℝ))

private theorem null_comap_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e P P) :
    MeasurableSpace.comap e (nullSigmaAlgebra P) ≤ nullSigmaAlgebra P := by
  rw [nullSigmaAlgebra, MeasurableSpace.comap_generateFrom]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨A, hA, rfl⟩
  exact MeasurableSpace.measurableSet_generateFrom
    ⟨e.measurable hA.1, (he.measure_preimage hA.1.nullMeasurableSet).trans hA.2⟩

/-- Ambient measurable null events transport exactly under a preserving equivalence
(`sec:setting`, the null augmentation). -/
theorem nullSigmaAlgebra_comap
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (e : Ω ≃ᵐ Ω)
    (he : MeasurePreserving e P P) :
    MeasurableSpace.comap e (GreensCDRP.nullSigmaAlgebra P) =
      GreensCDRP.nullSigmaAlgebra P := by
  -- Apply null-event transport in both directions.
  apply le_antisymm (null_comap_le P e he)
  have h := MeasurableSpace.comap_mono (g := e) (null_comap_le P e.symm (he.symm e))
  simpa only [MeasurableSpace.comap_comp, e.symm_comp_self, MeasurableSpace.comap_id] using h

private theorem translated_test (u : ℝ) (f : PlaneL2) (a b : EReal) (hab : a < b)
    (habu : a + (u : EReal) < b + (u : EReal)) (hf : f ∈ timeBandL2 a b hab) :
    ∃ g : PlaneL2, g ∈ timeBandL2 (a + (u : EReal)) (b + (u : EReal)) habu ∧
      (g : ℝ × ℝ → ℝ) =ᵐ[volume] shiftFun (-u) 0 f := by
  -- Pull back the test along the inverse time translation.
  let T : ℝ × ℝ → ℝ × ℝ := fun p => (p.1 + -u, p.2 + 0)
  have hT : MeasurePreserving T volume volume := (measurePreserving_add_right (volume : Measure ℝ) (-u)).prod
      (measurePreserving_add_right volume 0)
  let g := Lp.compMeasurePreserving T hT f
  have hg : (g : ℝ × ℝ → ℝ) =ᵐ[volume] shiftFun (-u) 0 f :=
    Lp.coeFn_compMeasurePreserving f hT
  refine ⟨g, ?_, hg⟩
  have hs := hT.quasiMeasurePreserving.ae hf
  filter_upwards [hg, hs] with p hp hsupport hout
  rw [hp]
  apply hsupport
  intro hin
  apply hout
  have ht : ((p.1 + -u : ℝ) : EReal) + (u : EReal) = p.1 := by
    rw [← EReal.coe_add]
    simp only [neg_add_cancel_right]
  have hleft : a + (u : EReal) ≤ ((p.1 + -u : ℝ) : EReal) + (u : EReal) := by
    simpa only [T, add_comm] using add_le_add_right hin.1 (u : EReal)
  have hright : ((p.1 + -u : ℝ) : EReal) + (u : EReal) ≤ b + (u : EReal) := by
    simpa only [T, add_comm] using add_le_add_right hin.2 (u : EReal)
  exact ⟨ht ▸ hleft, ht ▸ hright⟩

/-- CDRP proper slabs translate exactly with the Appendix E covariance sign
(`sec:setting`, Appendix E time shifts). -/
theorem noiseSigma_comap_timeShift
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : PlaneL2 → Ω → ℝ)
    (hW : ∀ f, Measurable (W f))
    (e : Ω ≃ᵐ Ω) (he : MeasurePreserving e P P) (u : ℝ)
    (hcov : ∀ f g : PlaneL2,
      (g : ℝ × ℝ → ℝ) =ᵐ[volume]
        GreensCDRP.shiftFun (-u) 0 f →
      (fun ω => W f (e ω)) =ᵐ[P] W g)
    (a b : EReal) (hab : a < b)
    (habu : a + (u : EReal) < b + (u : EReal)) :
    MeasurableSpace.comap e (GreensCDRP.noiseSigma P W a b hab) =
      GreensCDRP.noiseSigma P W
        (a + (u : EReal)) (b + (u : EReal)) habu := by
  have hnull := nullSigmaAlgebra_comap P e he
  -- The forward inclusion transports each supported generator and the null field.
  apply le_antisymm
  · unfold noiseSigma
    rw [MeasurableSpace.comap_sup, hnull]
    refine sup_le ?_ le_sup_right
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    refine iSup₂_le fun f hf => ?_
    obtain ⟨g, hg, hfg⟩ := translated_test u f a b hab habu hf
    exact (measurable_of_ae_eq_of_nullSigmaAlgebra_le P
      (nullSigmaAlgebra_le_noiseSigma P W _ _ _)
      (measurable_noiseSigma_of_mem_timeBandL2 P W _ _ _ g hg)
      ((hW f).comp e.measurable) (hcov f g hfg)).comap_le
  · -- Inverse test translation supplies every target generator.
    have hN : nullSigmaAlgebra P ≤ MeasurableSpace.comap e (noiseSigma P W a b hab) := by
      rw [← hnull]
      exact MeasurableSpace.comap_mono (nullSigmaAlgebra_le_noiseSigma P W a b hab)
    unfold noiseSigma
    refine sup_le (iSup₂_le fun g hg => ?_) hN
    have ha : a + (u : EReal) + ((-u : ℝ) : EReal) = a := by
      cases a with
      | bot => rfl
      | top => rfl
      | coe r => exact congrArg (fun x : ℝ => (x : EReal)) (add_neg_cancel_right r u)
    have hb : b + (u : EReal) + ((-u : ℝ) : EReal) = b := by
      cases b with
      | bot => rfl
      | top => rfl
      | coe r => exact congrArg (fun x : ℝ => (x : EReal)) (add_neg_cancel_right r u)
    have hab' := EReal.add_lt_add_right_coe habu (-u)
    obtain ⟨f, hf, hgf⟩ := translated_test (-u) g _ _ habu hab' hg
    have hf' : f ∈ timeBandL2 a b hab := by
      change ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), (p.1 : EReal) ∉ Set.Icc a b → f p = 0
      change ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)),
        (p.1 : EReal) ∉ Set.Icc (a + (u : EReal) + ((-u : ℝ) : EReal))
          (b + (u : EReal) + ((-u : ℝ) : EReal)) → f p = 0 at hf
      simpa only [ha, hb] using hf
    have hback : (g : ℝ × ℝ → ℝ) =ᵐ[volume] shiftFun (-u) 0 f := by
      have hT : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + -u, p.2 + 0)) volume volume :=
        (measurePreserving_add_right (volume : Measure ℝ) (-u)).prod
          (measurePreserving_add_right volume 0)
      have hh := hT.quasiMeasurePreserving.ae hgf
      filter_upwards [hh] with p hp
      simpa [shiftFun] using hp.symm
    have hm : Measurable[MeasurableSpace.comap e (noiseSigma P W a b hab)]
        (fun ω => W f (e ω)) :=
      (measurable_noiseSigma_of_mem_timeBandL2 P W a b hab f hf').comp
        (Measurable.of_comap_le le_rfl)
    exact (measurable_of_ae_eq_of_nullSigmaAlgebra_le P hN hm (hW g)
      (hcov f g hback).symm).comap_le

end GreensCDRP

end
