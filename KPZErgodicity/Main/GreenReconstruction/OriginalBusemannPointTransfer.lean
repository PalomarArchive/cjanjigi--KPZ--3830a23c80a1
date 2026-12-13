module

public import KPZErgodicity.Main.GreenReconstruction.ExtendedBusemannPullback
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExistsExtendedProbabilityLaw
public import KPZErgodicity.Frozen.Main.ExtendedBusemann.ExistsSignedBusemannExtension
public import KPZErgodicity.Frozen.Main.ExtendedPointLimit.ExtendedPointRatioLimit
public import KPZErgodicity.Frozen.Main.ExtendedPointLimit.ExtendedPointConeBounds
public import HermiteSobolev.Frozen.Symmetry.ExistsUniqueL2Actions
public import HermiteSobolev.Frozen.Symmetry.ExistsUniqueTestActions
public import PathLaws.Frozen.KH.BrownianTools.ExistsUniqueTwoSidedBrownianWithDriftLaw

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The construction in `cor:what->w` gives a signed extension agreeing almost
  everywhere with any original-noise Busemann field. -/
theorem original_busemann_point_extension
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    ∃ (BM : Measure C(ℝ, ℝ)) (_ : IsProbabilityMeasure BM)
      (ν : Measure (ExtendedSpace HermiteSobolev.HDual rationalBusemannSlopes))
      (_ : IsProbabilityMeasure ν)
      (F : ExtendedSpace HermiteSobolev.HDual rationalBusemannSlopes → SignedCocycle),
      PathLaws.is_two_sided_brownian_with_drift (fun b => b) BM 1 0 ∧
      is_cesaro_limit_law P BM rationalBusemannSlopes Z ν ∧
      ν.map extendedBase = P.1 ∧ is_dense_signed_extension ν F ∧
      (∀ lam : ℝ, ∀ᵐ p ∂extendedProbability ν, lam ∈ equalSignDomain (F p)) ∧
      (∀ᵐ p ∂extendedProbability ν, F p = B (extendedBase p)) := by
  classical
  -- Use the canonical actions and one fixed Brownian law.
  obtain ⟨v, hv, _⟩ := HermiteSobolev.exists_unique_l2_actions
  let V : HermiteSobolev.L2Actions := ⟨v, hv⟩
  obtain ⟨r, hr, _⟩ := HermiteSobolev.exists_unique_test_actions ι V
  let R : HermiteSobolev.TestActions ι V := ⟨r, hr⟩
  obtain ⟨BM, ⟨hBMprob, hBM⟩, _⟩ :=
    PathLaws.existsUnique_two_sided_brownian_with_drift_law 1 0 (by norm_num)
  let : IsProbabilityMeasure BM := hBMprob
  let D := rationalBusemannSlopes
  let : Countable D := (Set.countable_range (fun q : ℚ => (q : ℝ))).to_subtype
  have hdense : Dense D := Rat.denseRange_cast
  -- Retain the same law and extension for both point theorems.
  obtain ⟨U, hrout, hk, hU, ν, S, hν, hS, hprob, hweak, hbase, hcompleted,
    htrans, hindep, hpair, hspatial, herg⟩ :=
    exists_extended_probability_law ι V R P W hW hrecall Z hZ BM hBM D hdense
  let : IsProbabilityMeasure ν := hν
  obtain ⟨F, _, hequal, _, ⟨A, hAm, hAone, hA⟩, hag⟩ :=
    exists_signed_busemann_extension ι V R P W hW hrecall Z hZ BM hBM D hdense ν
      ⟨U, hrout, hk, hU, S, hν, hS, hprob, hweak, hbase, hcompleted,
        htrans, hindep, hpair, hspatial, herg⟩
  have hAae : ∀ᵐ p ∂extendedProbability ν, p ∈ A := by
    let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    let : IsProbabilityMeasure (extendedProbability ν) :=
      ⟨(Measure.completion_apply ν Set.univ).trans measure_univ⟩
    exact (mem_ae_iff_prob_eq_one hAm).2 hAone
  have hF : is_dense_signed_extension ν F := by
    filter_upwards [hAae] with p hp
    intro lam sig q
    rcases q with ⟨⟨s, x⟩, ⟨t, y⟩⟩
    exact (hA p hp).1 lam sig s x t y
  have hces : is_cesaro_limit_law P BM D Z ν :=
    ⟨U, hrout, hk, hU, S, hν, hS, hweak⟩
  -- The point limit certifies equality with the supplied original field.
  have hpoint := extended_point_ratio_limit ι P W hW hrecall Z hZ BM hBM D hdense ν hces F hF
  have heq := extended_busemann_eq_original_ae P.1 W Z B hB ν hcompleted F hF hag
    (fun a => hequal a) hpoint
  exact ⟨BM, hBMprob, ν, hν, F, hBM, hces, hbase, hF, hequal, heq⟩

end KPZErgodicity
end
