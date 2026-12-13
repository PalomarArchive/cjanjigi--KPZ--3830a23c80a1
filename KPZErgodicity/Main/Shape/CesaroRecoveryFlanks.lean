module

public import KPZErgodicity.Main.Shape.RecoveryFlankUniform
public import KPZErgodicity.Main.Provider.RecoveryIntegrals.RecoveryIntegralsContinuous
public import KPZErgodicity.Frozen.Main.RecoveryIntegrals.RecoveryEndpointCompact

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

/-- The endpoint box of `pr:buslim` is compact when the time gap is positive. -/
theorem isCompact_recoveryEndpointCompact (C tau : ℝ) (htau : 0 < tau) :
    IsCompact (recoveryEndpointCompact C tau) := by
  -- Intersect the bounded ambient closed box with the closed gap condition.
  let A : Set (ℝ × ℝ × ℝ × ℝ) :=
    Set.Icc (-C, -C, -C, -C) (C, C, C, C) ∩
      {q | tau ≤ q.2.2.1 - q.1}
  have hA : IsCompact A := by
    apply isCompact_Icc.inter_right
    exact isClosed_le continuous_const (by fun_prop)
  -- The positive gap puts every ambient point in the strict-time subtype.
  have himage : Subtype.val '' recoveryEndpointCompact C tau = A := by
    ext q
    constructor
    · rintro ⟨q, hq, rfl⟩
      rcases hq with ⟨h1, h2, h3, h4, hgap⟩
      exact ⟨⟨⟨(abs_le.mp h1).1, (abs_le.mp h2).1, (abs_le.mp h3).1, (abs_le.mp h4).1⟩,
        ⟨(abs_le.mp h1).2, (abs_le.mp h2).2, (abs_le.mp h3).2, (abs_le.mp h4).2⟩⟩, hgap⟩
    · rintro ⟨⟨hl, hu⟩, hgap⟩
      change tau ≤ q.2.2.1 - q.1 at hgap
      have htime : q.1 < q.2.2.1 := by linarith
      refine ⟨⟨q, htime⟩, ?_, rfl⟩
      exact ⟨abs_le.mpr ⟨hl.1, hu.1⟩, abs_le.mpr ⟨hl.2.1, hu.2.1⟩,
        abs_le.mpr ⟨hl.2.2.1, hu.2.2.1⟩, abs_le.mpr ⟨hl.2.2.2, hu.2.2.2⟩, hgap⟩
  rw [Subtype.isCompact_iff, himage]
  exact hA

/-- The supplied Cesàro signed extension admits the compact dense-flank selection
of `pr:buslim`, with the literal untruncated recovery integrals. -/
theorem cesaro_dense_recovery_flanks_compact_ae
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
    (hF : is_dense_signed_extension ν F) :
    ∀ᵐ p ∂extendedProbability ν, ∀ (lam : ℝ) (K : Set RecoveryEndpoint), IsCompact K →
      ∀ (ε : ℝ), 0 < ε → ∀ sig : BusemannSign, ∃ mu : DenseSlopeIndex D,
        (match sig with | .minus => (mu : ℝ) < lam | .plus => lam < (mu : ℝ)) ∧
        ∀ q ∈ K, ∃ R L r l : ℝ,
          is_right_recovery_integral (Z p.1) (extendedBusemann p mu) none q R ∧
          is_left_recovery_integral (Z p.1) (extendedBusemann p mu) none q L ∧
          is_right_recovery_integral (Z p.1) (F p lam sig) none q r ∧
          is_left_recovery_integral (Z p.1) (F p lam sig) none q l ∧
          ((1 + ε)⁻¹ * r ≤ R ∧ R ≤ (1 + ε) * r) ∧
          ((1 + ε)⁻¹ * l ≤ L ∧ L ≤ (1 + ε) * l) := by
  classical
  obtain ⟨U, hreadout, hkernel, hU, S, hν, hS, hweak⟩ := hconstructed
  let : IsProbabilityMeasure ν := hν
  -- Pull positivity to the completed extension and retain the common dense events.
  have hbase := cesaro_limit_completed_base ι P BM D 0 U (hreadout 0)
    (hkernel 0) ν S hS (hweak 0)
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  have hz0 : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, green_positive (Z ω) := by
    change ∀ᵐ ω ∂P.1.completion, _
    rw [Measure.ae_completion]
    exact cgh_green_positive_ae P.1 W hW Z hZ
  have hz : ∀ᵐ p ∂extendedProbability ν, green_positive (Z p.1) := by
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    exact hbase.quasiMeasurePreserving.ae hz0
  have ha := cesaro_limit_cocycle_completed_ae ι P BM D U hreadout hkernel ν S hS hweak
  have ho := cesaro_limit_slope_order_completed_ae ι P W hW Z hZ BM hBM D U hU
    hreadout hkernel ν S hS hweak
  have hc := dense_recovery_integrals_continuous_ae ι P W hW Z hZ BM hBM D ν
    ⟨U, hreadout, hkernel, hU, S, hν, hS, hweak⟩
  have hs := recovery_integrals_continuous_provider ι P W hW hrecall Z hZ BM hBM D hdense ν
    ⟨U, hreadout, hkernel, hU, S, hν, hS, hweak⟩ F hF none
  filter_upwards [hz, ha, ho, hF, hc, hs] with p hp pa po pf pc ps
  intro lam K hK ε hε sig
  -- Choose continuous representatives and apply the deterministic flank theorem.
  choose R L hRL using pc
  choose r l hrl using ps lam
  obtain ⟨mu, hside, hcomp⟩ := dense_recovery_flanks_compact_factor D hdense (Z p.1) hp
    (extendedBusemann p) (F p) (fun mu x y w => (pa mu).1 x y w)
    (fun t x y hxy a b hab => po a b hab t x y hxy) lam (pf lam)
    R L r l hRL hrl K hK ε hε sig
  refine ⟨mu, hside, ?_⟩
  intro q hq
  exact ⟨R mu q, L mu q, r sig q, l sig q, (hRL mu q).1, (hRL mu q).2,
    (hrl sig q).1, (hrl sig q).2, hcomp q hq⟩

 /-- The endpoint-box form of `cesaro_dense_recovery_flanks_compact_ae` in `pr:buslim`. -/
theorem cesaro_dense_recovery_flanks_box_ae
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
    (hF : is_dense_signed_extension ν F) :
    ∀ᵐ p ∂extendedProbability ν, ∀ (lam C tau ε : ℝ), 0 < C → 0 < tau → 0 < ε →
      ∀ sig : BusemannSign, ∃ mu : DenseSlopeIndex D,
        (match sig with | .minus => (mu : ℝ) < lam | .plus => lam < (mu : ℝ)) ∧
        ∀ q ∈ recoveryEndpointCompact C tau, ∃ R L r l : ℝ,
          is_right_recovery_integral (Z p.1) (extendedBusemann p mu) none q R ∧
          is_left_recovery_integral (Z p.1) (extendedBusemann p mu) none q L ∧
          is_right_recovery_integral (Z p.1) (F p lam sig) none q r ∧
          is_left_recovery_integral (Z p.1) (F p lam sig) none q l ∧
          ((1 + ε)⁻¹ * r ≤ R ∧ R ≤ (1 + ε) * r) ∧
          ((1 + ε)⁻¹ * l ≤ L ∧ L ≤ (1 + ε) * l) := by
  -- Positive gap makes the ambient closed box compact in the endpoint carrier.
  filter_upwards [cesaro_dense_recovery_flanks_compact_ae ι P W hW hrecall Z hZ BM hBM
    D hdense ν hconstructed F hF] with p hp
  intro lam C tau ε _ htau hε sig
  exact hp lam (recoveryEndpointCompact C tau) (isCompact_recoveryEndpointCompact C tau htau)
    ε hε sig

end KPZErgodicity

end
