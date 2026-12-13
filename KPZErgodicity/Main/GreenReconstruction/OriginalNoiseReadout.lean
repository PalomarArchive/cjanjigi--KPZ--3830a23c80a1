module

public import KPZErgodicity.Main.GreenReconstruction.RationalCocycleReadout
public import KPZErgodicity.Frozen.Main.GreenReconstruction.OriginalNoiseSigma
public import GreensCDRP.WalshChaos.RnFieldMeasurable
public import GreensCDRP.Noise.SigmaBasic

@[expose] public section

namespace KPZErgodicity

open MeasureTheory

/-- The original noise sigma algebra contains the ambient noise sigma algebra in
`cor:what->w`, including its null sets. -/
theorem noiseSigma_le_originalNoiseSigma (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual) :
    GreensCDRP.noiseSigma P W ⊥ ⊤ bot_lt_top ≤ originalNoiseSigma P W := by
  unfold GreensCDRP.noiseSigma originalNoiseSigma
  -- The noise generators are unchanged.
  refine sup_le (le_sup_of_le_left le_rfl) ?_
  refine le_sup_of_le_right ?_
  unfold GreensCDRP.nullSigmaAlgebra
  refine MeasurableSpace.generateFrom_le ?_
  intro A hA
  apply MeasurableSpace.measurableSet_generateFrom
  -- Ambient measurable null sets are null measurable in the completion.
  exact ⟨hA.1.nullMeasurableSet, hA.2⟩

/-- The physical Green readout is measurable for the original noise in `cor:what->w`. -/
theorem measurable_originalNoise_countableGreenReadout
    (P : Measure HermiteSobolev.HDual) (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : HermiteSobolev.HDual → GreensCDRP.NormalizedGreenFunction)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    Measurable[originalNoiseSigma P W] (fun ω => countableGreenReadout (Z ω)) := by
  have hh : ∀ q, Measurable[originalNoiseSigma P W] (fun ω => countableGreenReadout (Z ω) q) := by
   intro q
   have ht : (q.1.1.1 : ℝ) < (q.1.2.1 : ℝ) := Rat.cast_lt.mpr q.2
   -- The normalized field is measurable on the finite time slab.
   have hm := GreensCDRP.measurable_noiseSigma_rnField_apply P W Z hZ
     (q.1.1.1 : ℝ) (q.1.1.2 : ℝ) (q.1.2.1 : ℝ) (q.1.2.2 : ℝ) 1 ht
   have hle := (GreensCDRP.noiseSigma_mono P W (EReal.coe_lt_coe_iff.mpr ht) bot_lt_top bot_le le_top).trans
     (noiseSigma_le_originalNoiseSigma P W)
   have hm' := hm.mono hle le_rfl
   -- Multiply by the deterministic heat factor to recover the Green readout.
   change Measurable[originalNoiseSigma P W] (fun ω =>
     GreensCDRP.heat ((q.1.2.1 : ℝ) - q.1.1.1) ((q.1.2.2 : ℝ) - q.1.1.2) *
       Z ω (⟨((q.1.1.1 : ℝ), q.1.1.2, q.1.2.1, q.1.2.2), ht.le⟩, 1))
   exact measurable_const.mul hm'
  -- Coordinate measurability gives measurability into the product space.
  let _ : MeasurableSpace HermiteSobolev.HDual := originalNoiseSigma P W
  exact Measurable.of_eval hh

/-- The physical Green readout is measurable for the completed space in `cor:what->w`. -/
theorem measurable_completed_countableGreenReadout
    (P : Measure HermiteSobolev.HDual) (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : HermiteSobolev.HDual → GreensCDRP.NormalizedGreenFunction)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    Measurable[HermiteSobolev.completedSigma P] (fun ω => countableGreenReadout (Z ω)) := by
  have hh : ∀ q, Measurable[HermiteSobolev.completedSigma P] (fun ω => countableGreenReadout (Z ω) q) := by
   intro q
   -- Evaluate the ambient measurable field, then pass to the completed space.
   have hm : Measurable (fun ω => countableGreenReadout (Z ω) q) := by
     have ht : (q.1.1.1 : ℝ) < (q.1.2.1 : ℝ) := Rat.cast_lt.mpr q.2
     change Measurable (fun ω =>
       GreensCDRP.heat ((q.1.2.1 : ℝ) - q.1.1.1) ((q.1.2.2 : ℝ) - q.1.1.2) *
         Z ω (⟨((q.1.1.1 : ℝ), q.1.1.2, q.1.2.1, q.1.2.2), ht.le⟩, 1))
     exact measurable_const.mul ((ContinuousMap.measurable_eval _).comp hZ.1)
   exact fun A hA => (hm hA).nullMeasurableSet
  let _ : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  exact Measurable.of_eval hh

/-- Every measurable factor of the physical readout is measurable for both spaces in
`cor:what->w`. -/
theorem measurable_countableGreenReadout_comp {T : Type*} [MeasurableSpace T]
    (P : Measure HermiteSobolev.HDual) (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : HermiteSobolev.HDual → GreensCDRP.NormalizedGreenFunction)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (F : CountableGreenReadout → T)
    (hF : Measurable F) :
    Measurable[originalNoiseSigma P W] (fun ω => F (countableGreenReadout (Z ω))) ∧
    Measurable[HermiteSobolev.completedSigma P] (fun ω => F (countableGreenReadout (Z ω))) :=
  ⟨hF.comp (measurable_originalNoise_countableGreenReadout P W Z hZ),
    hF.comp (measurable_completed_countableGreenReadout P W Z hZ)⟩

/-- The rational cocycle lift is measurable for both spaces in `cor:what->w`. -/
theorem measurable_rationalCocycleLift_countableGreenReadout
    (P : Measure HermiteSobolev.HDual) (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : HermiteSobolev.HDual → GreensCDRP.NormalizedGreenFunction)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (lam : ℚ) :
    Measurable[originalNoiseSigma P W]
      (fun ω => rationalCocycleLift lam (countableGreenReadout (Z ω))) ∧
    Measurable[HermiteSobolev.completedSigma P]
      (fun ω => rationalCocycleLift lam (countableGreenReadout (Z ω))) :=
  measurable_countableGreenReadout_comp P W Z hZ _ (measurable_rationalCocycleLift lam)

end KPZErgodicity
end
