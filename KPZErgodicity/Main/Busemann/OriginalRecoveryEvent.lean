module

public import KPZErgodicity.Main.Busemann.OriginalRecoveryGaps
public import KPZErgodicity.Main.Busemann.OriginalRecoverySigned
public import KPZErgodicity.Main.Shape.CghSpatialShift

@[expose] public section

open MeasureTheory Filter

namespace KPZErgodicity

/-- Actual-field signed recovery on one completed-measurable event, from
`original_busemann_rational_recovery_ae` and `original_recovery_signed_of_rational`;
see `runs/KM-PROVE-RECOVERY-SIGNED/plan.md`. -/
theorem original_busemann_signed_recovery_event
    (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P W Z B) :
    ∃ E : Set HermiteSobolev.HDual,
      MeasurableSet[HermiteSobolev.completedSigma P] E ∧
      HermiteSobolev.completedMeasure P E = 1 ∧
      ∀ ω ∈ E, ∀ (r t s x y lam : ℝ) (sig : BusemannSign) (hrt : r < t),
        let g := signedRecoveryIntegrand (Z ω) (B ω lam sig) s x r t y hrt
        Integrable g ∧ 0 < ∫ w, g w ∧
          Real.exp (B ω lam sig ((s,x),(t,y))) = ∫ w, g w := by
  have hp : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P, green_positive (Z ω) :=
    cgh_green_positive_ae P W hW Z hZ
  -- Intersect the common events before choosing any slope or endpoint.
  have hall := hp.and ((original_busemann_rational_recovery_ae P W hW Z hZ B hB).and
    ((original_noise_busemann_additivity P W Z B hB).and
      ((original_noise_busemann_spatial_slope_monotonicity P W hW Z hZ B hB).and
        hB.2.2.2)))
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P) := ⟨measure_univ (μ := P)⟩
  obtain ⟨N, hN, hmN, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  refine ⟨Nᶜ, hmN.compl, (prob_compl_eq_one_iff hmN).mpr hnull, ?_⟩
  intro ω hω r t s x y lam sig hrt
  have hw := not_not.mp (fun hn => hω (hN hn))
  -- Apply deterministic recovery to the actual field, for arbitrary parameters.
  have hr (p : ℚ) (a b c d e : ℝ) (hab : a < b) := hw.2.1 p a b c d e hab
  have h := original_recovery_signed_of_rational (Z ω) (B ω) hw.1 hw.2.2.1
    hw.2.2.2.1 hw.2.2.2.2.2
    (fun p a b c d e hab => ⟨(hr p a b c d e hab).1, (hr p a b c d e hab).2.2.symm⟩)
    lam sig r t s x y hrt
  exact ⟨h.1, h.2.1, h.2.2.symm⟩

end KPZErgodicity
end
