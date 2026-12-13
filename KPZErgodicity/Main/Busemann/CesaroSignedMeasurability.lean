module

public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedProbability
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedSigma
public import KPZErgodicity.Frozen.Main.ExtendedSpace.ExtendedBusemann
public import KPZErgodicity.Frozen.Main.SignedCocycle.DenseSignedLimit
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedCocycleSigma
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

/-- The limits in `dense_signed_limit` determine a measurable signed cocycle. -/
theorem measurable_cesaro_signed_of_dense_limits
    {Ω : Type*} [MeasurableSpace Ω]
    (D : Set ℝ) (hD : Dense D)
    (ν : Measure (ExtendedSpace Ω D))
    (F : ExtendedSpace Ω D → SignedCocycle)
    (hlim : ∀ᵐ p ∂extendedProbability ν,
      ∀ (lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ)),
        dense_signed_limit D (extendedBusemann p) lam sig q (F p lam sig q)) :
    @Measurable (ExtendedSpace Ω D) SignedCocycle
      (extendedSigma ν) signedCocycleSigma F := by
  -- The literal dense coordinates are measurable in the product structure.
  have hcoord (d : D) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
      Measurable (fun p : ExtendedSpace Ω D => extendedBusemann p d q) := by
    exact (ContinuousMap.measurable_eval q).comp
      ((measurable_pi_apply d).comp measurable_snd)
  -- Transport the coordinates to the completed source.
  have hcoordC (d : D) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
      @Measurable (ExtendedSpace Ω D) ℝ (extendedSigma ν) (borel ℝ)
        (fun p => extendedBusemann p d q) :=
    (hcoord d q).nullMeasurable.measurable'
  -- Select a strict-side sequence once per slope and sign.
  have hsequence (lam : ℝ) (sig : BusemannSign) :
      ∃ u : ℕ → D, ∀ (c : D → ContinuousCocycle) q v,
        dense_signed_limit D c lam sig q v →
        Tendsto (fun n => c (u n) q) atTop (𝓝 v) := by
    cases sig with
    | minus =>
      obtain ⟨w, _, hmem, hw⟩ := hD.exists_seq_strictMono_tendsto lam
      let u : ℕ → D := fun n => ⟨w n, (hmem n).2⟩
      have hu : Tendsto u atTop (Filter.comap (fun d : D => (d : ℝ)) (𝓝[<] lam)) := by
        apply tendsto_comap_iff.mpr
        apply tendsto_nhdsWithin_iff.mpr
        exact ⟨hw, Filter.Eventually.of_forall (fun n => (hmem n).1)⟩
      exact ⟨u, fun c q v h => h.comp hu⟩
    | plus =>
      obtain ⟨w, _, hmem, hw⟩ := hD.exists_seq_strictAnti_tendsto lam
      let u : ℕ → D := fun n => ⟨w n, (hmem n).2⟩
      have hu : Tendsto u atTop (Filter.comap (fun d : D => (d : ℝ)) (𝓝[>] lam)) := by
        apply tendsto_comap_iff.mpr
        apply tendsto_nhdsWithin_iff.mpr
        exact ⟨hw, Filter.Eventually.of_forall (fun n => (hmem n).1)⟩
      exact ⟨u, fun c q v h => h.comp hu⟩
  have hreal (lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
      @Measurable (ExtendedSpace Ω D) ℝ (extendedSigma ν) (borel ℝ)
        (fun p => F p lam sig q) := by
    obtain ⟨u, hu⟩ := hsequence lam sig
    let : MeasurableSpace (ExtendedSpace Ω D) := extendedSigma ν
    let : (extendedProbability ν).IsComplete := inferInstanceAs ν.completion.IsComplete
    -- The common event supplies convergence of the measurable coordinates.
    have hlimseq : ∀ᵐ p ∂extendedProbability ν,
        Tendsto (fun n => extendedBusemann p (u n) q) atTop (𝓝 (F p lam sig q)) := by
      filter_upwards [hlim] with p hp
      exact hu (extendedBusemann p) q _ (hp lam sig q)
    have hae : AEMeasurable (fun p => F p lam sig q) (extendedProbability ν) :=
      aemeasurable_of_tendsto_metrizable_ae' (fun n => (hcoordC (u n) q).aemeasurable) hlimseq
    -- The actual completion is complete.
    exact aemeasurable_iff_measurable.mp hae
  -- Evaluation detects measurability of each continuous cocycle.
  have hcontinuous (lam : ℝ) (sig : BusemannSign) :
      @Measurable (ExtendedSpace Ω D) ContinuousCocycle (extendedSigma ν)
        (borel ContinuousCocycle) (fun p => F p lam sig) := by
    let : MeasurableSpace (ExtendedSpace Ω D) := extendedSigma ν
    apply ContinuousMap.measurable_iff_eval.mpr
    intro q
    exact hreal lam sig q
  -- Assemble the coordinates through the defining supremum of comaps.
  apply Measurable.of_comap_le
  simp only [signedCocycleSigma, MeasurableSpace.comap_iSup]
  apply iSup_le
  intro lam
  apply iSup_le
  intro sig
  rw [MeasurableSpace.comap_comp]
  exact (hcontinuous lam sig).comap_le

end KPZErgodicity

end
