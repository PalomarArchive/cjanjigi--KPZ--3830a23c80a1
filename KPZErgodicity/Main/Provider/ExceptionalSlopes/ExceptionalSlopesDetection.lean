module

public import KPZErgodicity.Main.Provider.StrictEdges.BusemannStrictEdges
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalProfileSlopes
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalEdgeSlopes

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

/-- The simultaneous detection assertion `L-char2` follows from
`busemann_strict_edges_provider`. -/
theorem exceptional_slopes_detection_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      ∀ a : {a : ℝ // a ≠ 0},
        exceptionalSlopes (B ω) = exceptionalProfileSlopes (B ω) ∧
        exceptionalProfileSlopes (B ω) = exceptionalEdgeSlopes (B ω) a := by
  -- Use the single completed-measurable event supplied by strict edges.
  obtain ⟨E, hEm, hE, hstrict⟩ :=
    busemann_strict_edges_provider ι P W hW hrecall Z hZ B hB
  refine ⟨E, hEm, hE, ?_⟩
  intro ω hω a
  have hedge : ∀ lam : ℝ, lam ∈ exceptionalSlopes (B ω) ↔
      lam ∈ exceptionalEdgeSlopes (B ω) a := by
    intro lam
    constructor
    · -- Every nonzero edge detects an exceptional slope, in either orientation.
      intro hlam
      exact (hstrict ω hω).1 lam hlam 0 0 a.1 (Ne.symm a.2)
    · -- An unequal edge is a witness in the definition of exceptionality.
      intro hlam
      exact ⟨0, 0, 0, a.1, hlam⟩
  have hprofile : ∀ lam : ℝ, lam ∈ exceptionalSlopes (B ω) ↔
      lam ∈ exceptionalProfileSlopes (B ω) := by
    intro lam
    constructor
    · -- The unit edge witnesses inequality of the two spatial profiles.
      intro hlam heq
      have hunit := (hstrict ω hω).1 lam hlam 0 0 1 (by norm_num)
      exact hunit (congrArg (fun f : C(ℝ, ℝ) => f 1) heq)
    · -- Equal cocycles would give equal profiles at every spatial point.
      intro hp
      by_contra hn
      apply hp
      apply ContinuousMap.ext
      intro x
      by_contra hx
      exact hn ⟨0, 0, 0, x, hx⟩
  -- Extensionality turns the pointwise equivalences into both set equalities.
  constructor
  · ext lam
    exact hprofile lam
  · ext lam
    exact (hprofile lam).symm.trans (hedge lam)

end KPZErgodicity
end
