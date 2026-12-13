module

public import KPZErgodicity.Main.Shape.CesaroAddedSlopeSignedIdentification
public import KPZErgodicity.Main.Shape.CesaroDenseCocycleBoxShape
public import KPZErgodicity.Main.Busemann.CesaroSignedMeasurability
public import KPZErgodicity.Main.Busemann.CesaroEnlargedSlopeLaw
public import Mathlib.MeasureTheory.MeasurableSpace.MeasurablyGenerated
public import KPZErgodicity.Frozen.Main.SignedCocycle.UnsignedBusemann
public import HermiteSobolev.Symmetry.TestActions
public import HermiteSobolev.Symmetry.L2Actions

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter Set
open scoped Topology ENNReal

private theorem measurable_box_error {Ω : Type*} [MeasurableSpace Ω]
    (b : Ω → ContinuousCocycle) (hb : Measurable b) (lam C : ℝ) (n : ℕ+) :
    Measurable (fun p => cocycleExpandingBoxError (b p) lam C n) := by
  -- A continuous function on the separable box has a measurable supremum.
  unfold cocycleExpandingBoxError
  apply Measurable.const_mul
  have hm : Measurable (⨆ q : cocycleExpandingBox C n,
      fun p => ENNReal.ofReal |cocycleShapeError (b p) lam q.1|) := by
    apply measurable_iSup_of_lowerSemicontinuous
    · intro q
      apply ENNReal.continuous_ofReal.measurable.comp
      apply Measurable.abs
      unfold cocycleShapeError
      exact (((ContinuousMap.measurable_eval q.1).comp hb).sub measurable_const).sub
        measurable_const
    · intro p
      apply Continuous.lowerSemicontinuous
      apply ENNReal.continuous_ofReal.comp
      apply Continuous.abs
      unfold cocycleShapeError
      fun_prop
  have he : (⨆ q : cocycleExpandingBox C n,
      fun p => ENNReal.ofReal |cocycleShapeError (b p) lam q.1|) =
      (fun p => ⨆ q : cocycleExpandingBox C n,
        ENNReal.ofReal |cocycleShapeError (b p) lam q.1|) := by
    funext p
    exact iSup_apply
  exact he ▸ hm

private theorem box_error_mono (b : ContinuousCocycle) (lam C R : ℝ)
    (hCR : C ≤ R) (n : ℕ+) :
    cocycleExpandingBoxError b lam C n ≤ cocycleExpandingBoxError b lam R n := by
  -- Enlarging the radius enlarges the index set of the supremum.
  unfold cocycleExpandingBoxError
  gcongr
  apply iSup_le
  intro q
  have h : q.1 ∈ cocycleExpandingBox R n := by
    have hn : (0 : ℝ) ≤ (n : ℝ) := by positivity
    have hh := mul_le_mul_of_nonneg_right hCR hn
    rcases q.2 with ⟨h₁, h₂, h₃, h₄⟩
    exact ⟨h₁.trans hh, h₂.trans hh, h₃.trans hh, h₄.trans hh⟩
  exact le_iSup_of_le ⟨q.1, h⟩ le_rfl

private theorem box_shape_of_nat (b : ContinuousCocycle) (lam : ℝ)
    (h : ∀ k : ℕ, Tendsto (cocycleExpandingBoxError b lam ((k : ℝ) + 1)) atTop (𝓝 0)) :
    ∀ C : ℝ, Tendsto (cocycleExpandingBoxError b lam C) atTop (𝓝 0) := by
  -- A natural radius dominates each fixed real radius.
  intro C
  obtain ⟨k, hk⟩ := exists_nat_gt C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h k)
    (fun _ => bot_le) (box_error_mono b lam C (k + 1) (by linarith))

/-- The extended CDRP cocycle has the expanding-box shape, as in `pr:b-shape`
and `cocycle` (KE40). -/
theorem extended_cocycle_shape_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν)
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F) (lam : ℝ) :
    ∀ᵐ p ∂extendedProbability ν, ∃ heq : lam ∈ equalSignDomain (F p),
      ∀ C : ℝ, 0 < C →
        Tendsto (cocycleExpandingBoxError
          (unsignedBusemann (F p) ⟨lam, heq⟩) lam C) atTop (𝓝 0) := by
  classical
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  let : Countable ↥(insert lam D) := ((Set.to_countable D).insert lam).to_subtype
  -- Enlarge the actual Cesàro law at the fixed slope, retaining its projection.
  obtain ⟨_, _, _, _, _, _, _, μ, _, _, _, _, _, _, _, hμ, hmap⟩ :=
    exists_cesaro_limit_law_enlarged_slope ι P W hW Z hZ BM hBM D
      (Set.to_countable D) hdense lam ν hconstructed
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual (insert lam D)) := extendedSigma μ
  obtain ⟨A₀, hA, _⟩ := HermiteSobolev.exists_unique_l2_actions_provider
  let A : HermiteSobolev.L2Actions := ⟨A₀, hA⟩
  obtain ⟨R₀, hR, _⟩ := HermiteSobolev.exists_unique_test_actions_provider ι A
  let R : HermiteSobolev.TestActions ι A := ⟨R₀, hR⟩
  have hshape := cesaro_dense_cocycle_box_shape_ae ι A R P W hW hrecall Z hZ BM hBM
    (insert lam D) μ hμ
  have hid := cesaro_added_slope_signed_identification ι P W hW Z hZ BM hBM D hdense
    lam ν μ hmap hconstructed hμ F hF
  have hp := completed_enlarged_slope_projection D lam ν μ hmap
  -- Dense limits give measurable signed coordinates on the completed original law.
  have hFm := measurable_cesaro_signed_of_dense_limits D hdense ν F hF
  have hcoord (sig : BusemannSign) : Measurable (fun p => F p lam sig) := by
    have hev : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
        (fun b : SignedCocycle => b lam sig) :=
      Measurable.of_comap_le (le_iSup_of_le lam (le_iSup_of_le sig le_rfl))
    exact hev.comp hFm
  let E : Set (ExtendedSpace HermiteSobolev.HDual D) :=
    {p | F p lam .minus = F p lam .plus ∧ ∀ k : ℕ,
      Tendsto (cocycleExpandingBoxError (F p lam .minus) lam ((k : ℝ) + 1)) atTop (𝓝 0)}
  have hEmeas : MeasurableSet E := by
    have hm : @MeasurableSet _ (extendedSigma ν) (⋂ k : ℕ, {p |
        Tendsto (cocycleExpandingBoxError (F p lam .minus) lam ((k : ℝ) + 1)) atTop (𝓝 0)}) := by
      apply MeasurableSet.iInter
      intro k
      exact measurableSet_tendsto (𝓝 0) (fun n =>
        measurable_box_error _ (hcoord .minus) lam (k + 1) n)
    have he : (⋂ k : ℕ, {p | Tendsto
        (cocycleExpandingBoxError (F p lam .minus) lam ((k : ℝ) + 1)) atTop (𝓝 0)}) =
        {p | ∀ k : ℕ, Tendsto
        (cocycleExpandingBoxError (F p lam .minus) lam ((k : ℝ) + 1)) atTop (𝓝 0)} := by
      ext p
      simp only [mem_iInter, mem_ofPred_eq]
    have hm' : @MeasurableSet _ (extendedSigma ν) {p | ∀ k : ℕ, Tendsto
        (cocycleExpandingBoxError (F p lam .minus) lam ((k : ℝ) + 1)) atTop (𝓝 0)} := he ▸ hm
    exact (measurableSet_eq_fun (hcoord .minus) (hcoord .plus)).inter hm'
  -- Identify both signs with the inserted coordinate, then transfer the event.
  have hEpull : ∀ᵐ p ∂extendedProbability μ,
      (p.1, fun l : D => p.2 ⟨l.1, subset_insert lam D l.2⟩) ∈ E := by
    filter_upwards [hshape, hid] with p hs hi
    refine ⟨(hi .minus).trans (hi .plus).symm, ?_⟩
    intro k
    rw [hi .minus]
    exact hs ⟨lam, mem_insert lam D⟩ (k + 1) (by positivity)
  have hEae : ∀ᵐ p ∂extendedProbability ν, p ∈ E := by
    rw [← hp.map_eq]
    exact (ae_map_iff hp.measurable.aemeasurable hEmeas).2 hEpull
  filter_upwards [hEae] with p hpE
  refine ⟨hpE.1, fun C _ => ?_⟩
  simpa only [unsignedBusemann] using box_shape_of_nat (F p lam .minus) lam hpE.2 C

end KPZErgodicity

end
