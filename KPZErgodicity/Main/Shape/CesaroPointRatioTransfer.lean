module

public import KPZErgodicity.Main.Shape.CesaroPointConeTransfer
public import KPZErgodicity.Main.Shape.ExtendedPointRatioFromCone
public import KPZErgodicity.Main.Provider.RecoveryIntegrals.RecoveryIntegralsContinuous
public import KPZErgodicity.Frozen.Main.ExtendedPointLimit.ExtendedExceptionalSlopes
public import KPZErgodicity.Frozen.Main.SignedCocycle.UnsignedBusemann

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

/-- The literal dense limits preserve the additive identity on either side,
using the nontrivial filters of `exists_dense_signed_continuous_cocycle`. -/
theorem supplied_signed_additive_of_dense_limits
    (D : Set ℝ) (hdense : Dense D) (c : DenseSlopeIndex D → ContinuousCocycle)
    (b : SignedCocycle)
    (ha : ∀ (mu : D) (x y z : ℝ × ℝ), c mu (x,y) + c mu (y,z) = c mu (x,z))
    (hb : ∀ lam sig q, dense_signed_limit D c lam sig q (b lam sig q)) :
    ∀ lam sig x y z, b lam sig (x,y) + b lam sig (y,z) = b lam sig (x,z) := by
  intro lam sig x y z
  -- Add the two limits along the same side and identify the third limit.
  cases sig with
  | minus =>
    let _ := dense_slope_left_neBot D hdense lam
    have h := (hb lam .minus (x,y)).add (hb lam .minus (y,z))
    have h' : Tendsto (fun mu => c mu (x,z)) (Filter.comap (fun mu : D => (mu : ℝ)) (𝓝[<] lam)) (𝓝 (b lam .minus (x,y) + b lam .minus (y,z))) := by
      apply h.congr'
      filter_upwards with mu
      exact ha mu x y z
    exact tendsto_nhds_unique h' (hb lam .minus (x,z))
  | plus =>
    let _ := dense_slope_right_neBot D hdense lam
    have h := (hb lam .plus (x,y)).add (hb lam .plus (y,z))
    have h' : Tendsto (fun mu => c mu (x,z)) (Filter.comap (fun mu : D => (mu : ℝ)) (𝓝[>] lam)) (𝓝 (b lam .plus (x,y) + b lam .plus (y,z))) := by
      apply h.congr'
      filter_upwards with mu
      exact ha mu x y z
    exact tendsto_nhds_unique h' (hb lam .plus (x,z))

/-- The positive-gap signed cone from `cesaro_point_cone_transfer` yields the
full point ratio conclusion of `pr:buslim` on the completed Cesàro law. -/
theorem cesaro_point_ratio_transfer
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν)
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F)
    (hcone : ∃ E : Set (ExtendedSpace HermiteSobolev.HDual D),
      @MeasurableSet _ (extendedSigma ν) E ∧ extendedProbability ν E = 1 ∧
      ∀ p ∈ E, ∀ lam C eps tau : ℝ, 0 < C → 0 < eps → 0 < tau →
        ∃ R delta : ℝ, R < 0 ∧ 0 < delta ∧
          ∀ r : ℝ, r ≤ R → ∀ z : ℝ, |z / r + lam| < delta →
            ∀ q ∈ recoveryEndpointCompact C tau, ∃ ratio upper lower : ℝ,
              is_point_source_ratio (Z p.1) r z q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 ratio ∧
              is_flank_recovery_sum (Z p.1) (F p lam .plus) (F p lam .minus) q upper ∧
              is_flank_recovery_sum (Z p.1) (F p lam .minus) (F p lam .plus) q lower ∧
              ratio ≤ (1 + eps) ^ 2 * upper ∧
              (1 + eps) ^ (-3 : ℤ) * lower ≤ ratio) :
    ∃ E : Set (ExtendedSpace HermiteSobolev.HDual D),
      @MeasurableSet _ (extendedSigma ν) E ∧ extendedProbability ν E = 1 ∧
      ∀ p ∈ E, ∀ lam : ℝ, lam ∉ extendedExceptionalSlopes (F p) →
        ∃ hlam : lam ∈ equalSignDomain (F p),
          ∀ C eps : ℝ, 0 < C → 0 < eps →
            ∃ R delta : ℝ, R < 0 ∧ 0 < delta ∧
              ∀ r : ℝ, r ≤ R → ∀ z : ℝ, |z / r + lam| < delta →
                ∀ q ∈ ratioEndpointBox C, ∃ ratio : ℝ,
                  is_point_source_ratio (Z p.1) r z q.1.1 q.1.2 q.2.1 q.2.2 ratio ∧
                  |ratio - Real.exp (unsignedBusemann (F p) ⟨lam,hlam⟩ q)| < eps := by
  classical
  obtain ⟨U, hreadout, hkernel, hU, S, hν, hS, hweak⟩ := hconstructed
  let : IsProbabilityMeasure ν := hν
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  let : IsProbabilityMeasure (extendedProbability ν) :=
    ⟨(Measure.completion_apply ν Set.univ).trans measure_univ⟩
  have hbase := cesaro_limit_completed_base ι P BM D 0 U (hreadout 0)
    (hkernel 0) ν S hS (hweak 0)
  have hz0 : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, green_positive (Z ω) := by
    change ∀ᵐ ω ∂P.1.completion, _
    rw [Measure.ae_completion]
    exact cgh_green_positive_ae P.1 W hW Z hZ
  -- Pull positivity to the completed extension and intersect the actual events.
  have hz : ∀ᵐ p ∂extendedProbability ν, green_positive (Z p.1) := by
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    exact hbase.quasiMeasurePreserving.ae hz0
  have ha := cesaro_limit_cocycle_completed_ae ι P BM D U hreadout hkernel ν S hS hweak
  have hr := supplied_signed_recovery_ae ι P W hW Z hZ BM hBM D hdense ν
    ⟨U, hreadout, hkernel, hU, S, hν, hS, hweak⟩ F hF
  obtain ⟨E, hEm, hEone, hEc⟩ := hcone
  have hEae : ∀ᵐ p ∂extendedProbability ν, p ∈ E :=
    (mem_ae_iff_prob_eq_one hEm).mpr hEone
  have hall : ∀ᵐ p ∂extendedProbability ν, ∀ lam : ℝ,
      lam ∉ extendedExceptionalSlopes (F p) →
        ∃ hlam : lam ∈ equalSignDomain (F p),
          ∀ C eps : ℝ, 0 < C → 0 < eps →
            ∃ R delta : ℝ, R < 0 ∧ 0 < delta ∧
              ∀ r : ℝ, r ≤ R → ∀ z : ℝ, |z / r + lam| < delta →
                ∀ q ∈ ratioEndpointBox C, ∃ ratio : ℝ,
                  is_point_source_ratio (Z p.1) r z q.1.1 q.1.2 q.2.1 q.2.2 ratio ∧
                  |ratio - Real.exp (unsignedBusemann (F p) ⟨lam,hlam⟩ q)| < eps := by
    filter_upwards [hz, ha, hr, hF, hEae] with p hp pa pr pf pe
    intro lam hn
    -- Outside the literal exceptional set the signed functions agree everywhere.
    have heq : F p lam .minus = F p lam .plus := by
      ext q
      rcases q with ⟨⟨s,x⟩,⟨t,y⟩⟩
      by_contra hne
      exact hn ⟨s,x,t,y,hne⟩
    have hlam : lam ∈ equalSignDomain (F p) := heq
    refine ⟨hlam, ?_⟩
    have hadd := supplied_signed_additive_of_dense_limits D hdense (extendedBusemann p)
      (F p) (fun mu x y z => (pa mu).1 x y z) pf
    -- Use one unsigned cocycle for additivity, recovery and both signed flanks.
    apply extended_point_ratio_from_cone (Z p.1) hp (unsignedBusemann (F p) ⟨lam,hlam⟩)
      lam (hadd lam .minus) (fun s x t y hst => pr lam .minus s s x t y hst)
    intro C eps tau hC heps htau
    obtain ⟨R, delta, hR, hd, hc⟩ := hEc p pe lam C eps tau hC heps htau
    refine ⟨R, delta, hR, hd, ?_⟩
    intro r hrr z hzz q hq
    obtain ⟨ratio, upper, lower, hratio, hu, hl, hub, hlb⟩ := hc r hrr z hzz q hq
    refine ⟨ratio, upper, lower, hratio, ?_, ?_, hub, hlb⟩
    · simpa only [unsignedBusemann, heq] using hu
    · simpa only [unsignedBusemann, heq] using hl
  -- Extract an explicit measurable probability-one subset of the intersection.
  obtain ⟨A, hAae, hAm, hA⟩ := hall.exists_measurable_mem
  exact ⟨A, hAm, (mem_ae_iff_prob_eq_one hAm).mp hAae, hA⟩

end KPZErgodicity

end
