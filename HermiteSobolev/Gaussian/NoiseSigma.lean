module

public import HermiteSobolev.Space.DualBorel
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Gaussian.IsWhiteNoise
public import HermiteSobolev.Frozen.ProbabilitySpace.NoiseSigma
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure

/-! # The completed noise sigma-algebra

Basis evaluations generate the Borel events, and adjoining completed null events
recovers every completed event, as required in `sec:WNsetting`.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped symmDiff

namespace HermiteSobolev

/-- The noise evaluations and completed null events generate the completion
(`sec:WNsetting`). -/
theorem noiseSigma_eq_completion
    (ι : Inclusion) (μ : CanonicalMeasure ι)
    (W : L2 → HDual → ℝ) (hW : IsWhiteNoise μ.val W)
    (hW_evaluation : ∀ (f : H) (φ : HDual), W (ι.val f) φ = evaluation f φ) :
    letI : MeasurableSpace HDual := completedSigma μ.val
    noiseSigma (completedMeasure μ.val) W = completedSigma μ.val := by
  -- Borel measurable noise evaluations remain measurable in the completion.
  have hbase : borel HDual ≤ completedSigma μ.val :=
    fun _ hs => hs.nullMeasurableSet
  have hnoise : (⨆ f : L2, MeasurableSpace.comap (W f) (borel ℝ)) ≤
      completedSigma μ.val :=
    iSup_le fun f => (hW.1 f).comap_le.trans hbase
  let : MeasurableSpace HDual := completedSigma μ.val
  apply le_antisymm
  · exact sup_le hnoise (MeasurableSpace.generateFrom_le fun _ hs => hs.1)
  -- Pointwise agreement with dual evaluation identifies each basis evaluation with a noise coordinate.
  have hborel : borel HDual ≤ noiseSigma (completedMeasure μ.val) W := by
    rw [HDual.borel_eq_iSup_evaluation]
    apply iSup_le
    intro i
    have heq : (fun φ : HDual => φ (sobolevBasis i)) = W (ι.val (sobolevBasis i)) := by
      funext φ
      exact (hW_evaluation (sobolevBasis i) φ).symm
    rw [heq]
    exact (le_iSup (fun f : L2 => MeasurableSpace.comap (W f) (borel ℝ))
      (ι.val (sobolevBasis i))).trans le_sup_left
  -- A completed event differs from a Borel representative by a completed null event.
  intro A hA
  have hAn : @NullMeasurableSet HDual instMeasurableSpaceHDual A μ.val := hA
  obtain ⟨B, _, hB, hBA⟩ := hAn.exists_measurable_superset_ae_eq
  have hBn : @MeasurableSet HDual (noiseSigma (completedMeasure μ.val) W) B :=
    hborel B hB
  have hnull : (completedMeasure μ.val) (A ∆ B) = 0 :=
    measure_symmDiff_eq_zero_iff.mpr hBA.symm
  have hdiff : @MeasurableSet HDual (noiseSigma (completedMeasure μ.val) W) (A ∆ B) :=
    (show nullSigma (completedMeasure μ.val) ≤ noiseSigma (completedMeasure μ.val) W from
      le_sup_right) _ (MeasurableSpace.measurableSet_generateFrom
      ⟨hA.symmDiff (hbase B hB), hnull⟩)
  simpa only [symmDiff_symmDiff_cancel_right] using hdiff.symmDiff hBn

end HermiteSobolev
