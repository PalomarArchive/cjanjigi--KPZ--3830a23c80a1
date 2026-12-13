module

public import KPZErgodicity.Main.GreenReconstruction.ExtendedBusemannPullback
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExistsExtendedProbabilityLaw
public import KPZErgodicity.Frozen.Main.ExtendedBusemann.ExistsSignedBusemannExtension
public import KPZErgodicity.Frozen.Main.ExtendedPointLimit.ExtendedPointRatioLimit
public import HermiteSobolev.Frozen.Symmetry.ExistsUniqueL2Actions
public import HermiteSobolev.Frozen.Symmetry.ExistsUniqueTestActions
public import PathLaws.Frozen.KH.BrownianTools.ExistsUniqueTwoSidedBrownianWithDriftLaw

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-- The original-noise Busemann field of `cor:what->w` is obtained from the
simultaneous limits of `eq:buslimhat`. -/
theorem exists_original_noise_busemann_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z) :
    ∃ B : HermiteSobolev.HDual → SignedCocycle,
      is_original_noise_busemann P.1 W Z B := by
  classical
  -- Choose the canonical actions and unit Brownian law.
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
  -- Retain every law of the same extended construction.
  obtain ⟨U, hrout, hk, hU, ν, S, hν, hS, hprob, hweak, hbase, hcompleted,
    htrans, hindep, hpair, hspatial, herg⟩ :=
    exists_extended_probability_law ι V R P W hW hrecall Z hZ BM hBM D hdense
  let : IsProbabilityMeasure ν := hν
  obtain ⟨F, _, hequal, _, ⟨A, hAm, hAone, hA⟩, hag⟩ :=
    exists_signed_busemann_extension ι V R P W hW hrecall Z hZ BM hBM D hdense ν ⟨U, hrout, hk, hU, S, hν, hS, hprob, hweak, hbase, hcompleted,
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
  obtain ⟨E, hEm, hEone, hpoint⟩ :=
    extended_point_ratio_limit ι P W hW hrecall Z hZ BM hBM D hdense ν hces F hF
  have hEae : ∀ᵐ p ∂extendedProbability ν, p ∈ E := by
    let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    let : IsProbabilityMeasure (extendedProbability ν) :=
      ⟨(Measure.completion_apply ν Set.univ).trans measure_univ⟩
    exact (mem_ae_iff_prob_eq_one hEm).2 hEone
  have hag' : ∀ᵐ p ∂extendedProbability ν, ∀ a : ℚ,
      F p (a : ℝ) .minus = extendedBusemann p ⟨(a : ℝ), ⟨a, rfl⟩⟩ :=
    ae_all_iff.mpr (fun a => (hag ⟨(a : ℝ), ⟨a, rfl⟩⟩).mono (fun _ h => h.1))
  have hequal' : ∀ᵐ p ∂extendedProbability ν, ∀ a : ℚ,
      (a : ℝ) ∈ equalSignDomain (F p) := ae_all_iff.mpr (fun a => hequal a)
  -- All rational rays and all signed limits hold for one field on one event.
  have hwitness : ∀ᵐ p ∂extendedProbability ν, ∃ b : SignedCocycle,
      (∀ lam : ℚ, is_dense_green_ratio_limit (Z p.1) lam (b (lam : ℝ) .minus)) ∧
      ∀ (lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ)),
        dense_signed_limit rationalBusemannSlopes (fun mu => b mu.1 .minus)
          lam sig q (b lam sig q) := by
    filter_upwards [hF, hag', hequal', hEae] with p hf ha hs hpE
    refine ⟨F p, ?_, ?_⟩
    · intro a
      have hn : (a : ℝ) ∉ extendedExceptionalSlopes (F p) := by
        intro hex
        obtain ⟨s, x, t, y, hne⟩ := hex
        exact hne (congrArg (fun c : ContinuousCocycle => c ((s,x),(t,y))) (hs a))
      obtain ⟨hsgn, h⟩ := hpoint p hpE (a : ℝ) hn
      exact dense_green_ratio_limit_of_uniform_point_source (Z p.1) (F p) a hsgn h
    · intro lam sig q
      have he : (fun mu : rationalBusemannSlopes => F p mu.1 .minus) = extendedBusemann p := by
        funext mu
        obtain ⟨a, hae⟩ := mu.2
        have hm : (⟨(a : ℝ), ⟨a, rfl⟩⟩ : rationalBusemannSlopes) = mu := Subtype.ext hae
        simpa only [hm, hae] using ha a
      rw [he]
      exact hf lam sig q
  -- Descend the simultaneous witness, then use the explicit measurable factor.
  have hdesc := exists_fiber_witness_ae ν P.1 hbase _ hwitness
  refine ⟨fun ω => greenFactor (countableGreenReadout (Z ω)),
    greenFactor_is_original_noise_busemann P.1 W Z hZ ?_⟩
  filter_upwards [hdesc] with ω hω
  obtain ⟨c, hc⟩ := hω
  exact hc

end KPZErgodicity
end
