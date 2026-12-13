module

public import KPZErgodicity.Main.Shape.CesaroCrossTimeFlanks
public import KPZErgodicity.Main.Provider.GreenShape.GreenShape
public import KPZErgodicity.Main.Shape.CesaroDenseCocycleBoxShape
public import KPZErgodicity.Main.Busemann.CesaroSignedMeasurability
public import HermiteSobolev.Symmetry.TestActions
public import HermiteSobolev.Symmetry.L2Actions

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

/-- Green and dense cocycle shape events on the Cesàro extension. Sources:
`thm:Z-cont` and `pr:b-shape` (KE40). -/
theorem cesaro_flank_shape_events
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D]
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) :
    (∀ᵐ p ∂extendedProbability ν, ∃ hp : green_positive (Z p.1),
      Tendsto (greenExpandingBoxError ⟨Z p.1, hp⟩ 1) atTop (𝓝 0)) ∧
    (∀ᵐ p ∂extendedProbability ν, ∀ l : D,
      Tendsto (cocycleExpandingBoxError (p.2 l) l 1) atTop (𝓝 0)) := by
  classical
  obtain ⟨U, hreadout, hkernel, hU, S, hν, hS, hweak⟩ := hconstructed
  let : IsProbabilityMeasure ν := hν
  let : IsProbabilityMeasure P.1 := P.property.1
  have hbase := cesaro_limit_completed_base ι P BM D 0 U (hreadout 0)
    (hkernel 0) ν S hS (hweak 0)
  have hgreen := green_shape_provider P.1 W hW Z hZ
  have hg0 : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∃ hp : green_positive (Z ω),
        Tendsto (greenExpandingBoxError ⟨Z ω, hp⟩ 1) atTop (𝓝 0) := by
    -- Specialize Green shape at radius one, retaining its positivity witness.
    change ∀ᵐ ω ∂P.1.completion, _
    rw [Measure.ae_completion]
    filter_upwards [hgreen] with ω hω
    obtain ⟨hp, hshape⟩ := hω
    exact ⟨hp, hshape 1 (by norm_num)⟩
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  have hg : ∀ᵐ p ∂extendedProbability ν, ∃ hp : green_positive (Z p.1),
      Tendsto (greenExpandingBoxError ⟨Z p.1, hp⟩ 1) atTop (𝓝 0) := by
    -- Pull the completed-noise event back through the completed base projection.
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    exact hbase.quasiMeasurePreserving.ae hg0
  -- The canonical actions let the accepted dense cocycle shape theorem apply.
  obtain ⟨A₀, hA, _⟩ := HermiteSobolev.exists_unique_l2_actions_provider
  let A : HermiteSobolev.L2Actions := ⟨A₀, hA⟩
  obtain ⟨R₀, hR, _⟩ := HermiteSobolev.exists_unique_test_actions_provider ι A
  let R : HermiteSobolev.TestActions ι A := ⟨R₀, hR⟩
  have hb := cesaro_dense_cocycle_box_shape_ae ι A R P W hW hrecall Z hZ BM hBM
    D ν ⟨U, hreadout, hkernel, hU, S, hν, hS, hweak⟩
  refine ⟨hg, hb.mono ?_⟩
  intro p hp l
  exact hp l 1 (by norm_num)

end KPZErgodicity

end
