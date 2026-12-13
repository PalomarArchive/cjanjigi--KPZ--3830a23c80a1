module

public import KPZErgodicity.Main.Shape.CesaroRecoveryFlanks
public import KPZErgodicity.Frozen.Main.CrossTimeBounds.IsFlankRecoverySum
public import KPZErgodicity.Frozen.Main.SameTimeBounds.IsPointSourceRatio
import Mathlib.Tactic

@[expose] public section

namespace KPZErgodicity

/-- The point-source quotient in `pr:buslim` is independent of its witnesses. -/
theorem point_source_ratio_unique
    (z : GreensCDRP.NormalizedGreenFunction) (r w s x t y a b : ℝ)
    (ha : is_point_source_ratio z r w s x t y a)
    (hb : is_point_source_ratio z r w s x t y b) : a = b := by
  -- Both witnesses are the same Green quotient, including their time guards.
  obtain ⟨_, _, _, rfl⟩ := ha
  obtain ⟨_, _, _, rfl⟩ := hb
  rfl

/-- Literal right half-line recovery masses in `pr:buslim` are unique. -/
theorem right_recovery_integral_unique
    (z : GreensCDRP.NormalizedGreenFunction) (b : ContinuousCocycle)
    (q : RecoveryEndpoint) (a c : ℝ)
    (ha : is_right_recovery_integral z b none q a)
    (hc : is_right_recovery_integral z b none q c) : a = c := by
  -- Both values are the same literal integral.
  exact ha.2.trans hc.2.symm

/-- Literal left half-line recovery masses in `pr:buslim` are unique. -/
theorem left_recovery_integral_unique
    (z : GreensCDRP.NormalizedGreenFunction) (b : ContinuousCocycle)
    (q : RecoveryEndpoint) (a c : ℝ)
    (ha : is_left_recovery_integral z b none q a)
    (hc : is_left_recovery_integral z b none q c) : a = c := by
  -- Both values are the same literal integral.
  exact ha.2.trans hc.2.symm

/-- The factor assembly for the signed flank bounds of `pr:buslim`. -/
theorem signed_flank_factor_assembly
    (eps e rp lm rm lp Rp Lm Rm Lp ratio : ℝ)
    (heps : 0 < eps) (he : 0 < e) (hee : e ≤ eps)
    (hrp : 0 ≤ rp) (hlm : 0 ≤ lm) (hrm : 0 ≤ rm) (hlp : 0 ≤ lp)
    (hRp : Rp ≤ (1 + eps) * rp) (hLm : Lm ≤ (1 + eps) * lm)
    (hRm : (1 + eps)⁻¹ * rm ≤ Rm) (hLp : (1 + eps)⁻¹ * lp ≤ Lp)
    (hu : ratio ≤ (1 + e) * (Rp + Lm))
    (hl : ((1 + e) ^ 2)⁻¹ * (Rm + Lp) ≤ ratio) :
    ratio ≤ (1 + eps) ^ 2 * (rp + lm) ∧
      (1 + eps) ^ (-3 : ℤ) * (rm + lp) ≤ ratio := by
  -- Compare the upper dense sum to the signed upper sum.
  have hp : 0 < 1 + eps := by linarith
  have hq : 0 < 1 + e := by linarith
  have hsum : 0 ≤ rp + lm := add_nonneg hrp hlm
  have hu' : Rp + Lm ≤ (1 + eps) * (rp + lm) := by nlinarith
  have hupper : ratio ≤ (1 + eps) ^ 2 * (rp + lm) := by
    calc
      ratio ≤ (1 + e) * (Rp + Lm) := hu
      _ ≤ (1 + e) * ((1 + eps) * (rp + lm)) := mul_le_mul_of_nonneg_left hu' hq.le
      _ ≤ (1 + eps) ^ 2 * (rp + lm) := by
        have h := mul_le_mul_of_nonneg_right (show 1 + e ≤ 1 + eps by linarith) (mul_nonneg hp.le hsum)
        nlinarith only [h]
  -- Compare the lower dense sum and the two inverse factors.
  have hsum' : 0 ≤ rm + lp := add_nonneg hrm hlp
  have hl' : (1 + eps)⁻¹ * (rm + lp) ≤ Rm + Lp := by nlinarith
  have hinv : (1 + eps)⁻¹ ≤ (1 + e)⁻¹ := inv_le_inv₀ hp hq |>.mpr (by linarith)
  have hlower : (1 + eps) ^ (-3 : ℤ) * (rm + lp) ≤ ratio := by
    have hi : 0 ≤ (1 + eps)⁻¹ := inv_nonneg.mpr hp.le
    have hj : 0 ≤ (1 + e)⁻¹ := inv_nonneg.mpr hq.le
    have hfac : ((1 + eps)⁻¹) ^ 3 ≤ ((1 + e) ^ 2)⁻¹ * (1 + eps)⁻¹ := by
      simp only [← inv_pow]
      have hs : ((1 + eps)⁻¹) ^ 2 ≤ ((1 + e)⁻¹) ^ 2 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hs) hi]
    calc
      (1 + eps) ^ (-3 : ℤ) * (rm + lp) = ((1 + eps)⁻¹) ^ 3 * (rm + lp) := by simp only [zpow_neg, zpow_ofNat, inv_pow]
      _ ≤ (((1 + e) ^ 2)⁻¹ * (1 + eps)⁻¹) * (rm + lp) := mul_le_mul_of_nonneg_right hfac hsum'
      _ = ((1 + e) ^ 2)⁻¹ * ((1 + eps)⁻¹ * (rm + lp)) := by ring
      _ ≤ ((1 + e) ^ 2)⁻¹ * (Rm + Lp) := mul_le_mul_of_nonneg_left hl' (inv_nonneg.mpr (sq_nonneg _))
      _ ≤ ratio := hl
  exact ⟨hupper, hlower⟩

end KPZErgodicity

namespace KPZErgodicity

open MeasureTheory Filter

/-- The signed positive-gap cone bounds follow from the dense cross-time event
of `cross_time_flank_bounds` and the Cesàro flank selection of `pr:buslim`. -/
theorem cesaro_point_cone_transfer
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
    (hF : is_dense_signed_extension ν F)
    (hcross : ∃ delta : (kappa mu : D) → (kappa : ℝ) < mu →
        (eps C tau : Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ),
      ∀ᵐ p ∂extendedProbability ν,
        ∀ (kappa mu : D) (hkm : (kappa : ℝ) < mu)
          (eps C tau : Set.Ioi (0 : ℝ)),
          ∃ R : Set.Iio (-C.1),
            ∀ lam ∈ Set.Icc ((kappa : ℝ) + eps.1) ((mu : ℝ) - eps.1),
              (∀ s ∈ Set.Icc (-C.1) C.1, ∀ x ∈ Set.Icc (-C.1) C.1,
                ∀ (t y : ℝ) (hst : s < t), ∀ r : ℝ, r ≤ R.1 → ∀ z : ℝ,
                  |z / r + lam| < (delta kappa mu hkm eps C tau).1 →
                    ∃ ratio sum : ℝ,
                      is_point_source_ratio (Z p.1) r z s x t y ratio ∧
                      is_flank_recovery_sum (Z p.1)
                        (extendedBusemann p mu) (extendedBusemann p kappa)
                        ⟨(s,x,t,y),hst⟩ sum ∧ ratio ≤ (1 + eps.1) * sum) ∧
              (∀ q ∈ recoveryEndpointCompact C.1 tau.1,
                ∀ r : ℝ, r ≤ R.1 → ∀ z : ℝ,
                  |z / r + lam| < (delta kappa mu hkm eps C tau).1 →
                    ∃ ratio sum : ℝ,
                      is_point_source_ratio (Z p.1) r z
                        q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 ratio ∧
                      is_flank_recovery_sum (Z p.1)
                        (extendedBusemann p kappa) (extendedBusemann p mu) q sum ∧
                      ((1 + eps.1) ^ 2)⁻¹ * sum ≤ ratio)) :
    ∃ E : Set (ExtendedSpace HermiteSobolev.HDual D),
      @MeasurableSet _ (extendedSigma ν) E ∧ extendedProbability ν E = 1 ∧
      ∀ p ∈ E, ∀ lam C eps tau : ℝ, 0 < C → 0 < eps → 0 < tau →
        ∃ R delta : ℝ, R < 0 ∧ 0 < delta ∧
          ∀ r : ℝ, r ≤ R → ∀ z : ℝ, |z / r + lam| < delta →
            ∀ q ∈ recoveryEndpointCompact C tau, ∃ ratio upper lower : ℝ,
              is_point_source_ratio (Z p.1) r z q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 ratio ∧
              is_flank_recovery_sum (Z p.1) (F p lam .plus) (F p lam .minus) q upper ∧
              is_flank_recovery_sum (Z p.1) (F p lam .minus) (F p lam .plus) q lower ∧
              ratio ≤ (1 + eps) ^ 2 * upper ∧
              (1 + eps) ^ (-3 : ℤ) * lower ≤ ratio := by
  classical
  obtain ⟨delta, hcross⟩ := hcross
  have hflank := cesaro_dense_recovery_flanks_box_ae ι P W hW hrecall Z hZ BM hBM
    D hdense ν hconstructed F hF
  obtain ⟨U, hreadout, hkernel, _, S, hν, hS, hweak⟩ := hconstructed
  let : IsProbabilityMeasure ν := hν
  have hbase := cesaro_limit_completed_base ι P BM D 0 U (hreadout 0)
    (hkernel 0) ν S hS (hweak 0)
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  let : IsProbabilityMeasure (extendedProbability ν) :=
    ⟨(Measure.completion_apply ν Set.univ).trans (measure_univ)⟩
  have hz0 : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, green_positive (Z ω) := by
    change ∀ᵐ ω ∂P.1.completion, _
    rw [Measure.ae_completion]
    exact cgh_green_positive_ae P.1 W hW Z hZ
  -- Pull Green positivity back through the completed base projection to the Cesàro extension.
  have hz : ∀ᵐ p ∂extendedProbability ν, green_positive (Z p.1) := by
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    exact hbase.quasiMeasurePreserving.ae hz0
  -- Intersect the cross-time, compact-flank and Green positivity events.
  have ha : ∀ᵐ p ∂extendedProbability ν,
      ∀ lam C eps tau : ℝ, 0 < C → 0 < eps → 0 < tau →
        ∃ R delta : ℝ, R < 0 ∧ 0 < delta ∧
          ∀ r : ℝ, r ≤ R → ∀ z : ℝ, |z / r + lam| < delta →
            ∀ q ∈ recoveryEndpointCompact C tau, ∃ ratio upper lower : ℝ,
              is_point_source_ratio (Z p.1) r z q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 ratio ∧
              is_flank_recovery_sum (Z p.1) (F p lam .plus) (F p lam .minus) q upper ∧
              is_flank_recovery_sum (Z p.1) (F p lam .minus) (F p lam .plus) q lower ∧
              ratio ≤ (1 + eps) ^ 2 * upper ∧
              (1 + eps) ^ (-3 : ℤ) * lower ≤ ratio := by
    filter_upwards [hcross, hflank, hz] with p hc hf hp
    intro lam C eps tau hC heps htau
    -- Choose one dense slope on each side for the same signed extension.
    obtain ⟨mu, hmu, hm⟩ := hf lam C tau eps hC htau heps .plus
    obtain ⟨kappa, hkappa, hk⟩ := hf lam C tau eps hC htau heps .minus
    -- Keep the slope inside the dense interval with a positive margin.
    have hkm : (kappa : ℝ) < mu := lt_trans hkappa hmu
    let e := min eps (min ((lam - kappa) / 2) ((mu - lam) / 2))
    have he : 0 < e := lt_min heps (lt_min (by linarith) (by linarith))
    have heeps : e ≤ eps := min_le_left _ _
    have hek : e ≤ (lam - kappa) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hem : e ≤ (mu - lam) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    let ep : Set.Ioi (0 : ℝ) := ⟨e, he⟩
    let Cp : Set.Ioi (0 : ℝ) := ⟨C, hC⟩
    let tp : Set.Ioi (0 : ℝ) := ⟨tau, htau⟩
    obtain ⟨R, hR⟩ := hc kappa mu hkm ep Cp tp
    have hlam : lam ∈ Set.Icc ((kappa : ℝ) + ep.1) ((mu : ℝ) - ep.1) := by
      constructor <;> dsimp [ep] <;> linarith
    obtain ⟨hupper, hlower⟩ := hR lam hlam
    refine ⟨R, (delta kappa mu hkm ep Cp tp).1, ?_,
      (delta kappa mu hkm ep Cp tp).2, ?_⟩
    · have hRn : (R : ℝ) < -C := R.2; linarith
    intro r hr z hzcone q hq
    -- Read both dense and signed half-line masses on this endpoint box.
    obtain ⟨Rp, Lp, rp, lp, hRp, hLp, hrp, hlp, hRpbound, hLpbound⟩ := hm q hq
    obtain ⟨Rm, Lm, rm, lm, hRm, hLm, hrm, hlm, hRmbound, hLmbound⟩ := hk q hq
    have hq' := hq
    rcases hq' with ⟨hs, hx, _, _, _⟩
    have hs' : q.1.1 ∈ Set.Icc (-Cp.1) Cp.1 := abs_le.mp hs
    have hx' : q.1.2.1 ∈ Set.Icc (-Cp.1) Cp.1 := abs_le.mp hx
    obtain ⟨ru, su, hru, ⟨ur, ul, hur, hul, hsu⟩, hub⟩ :=
      hupper q.1.1 hs' q.1.2.1 hx' q.1.2.2.1 q.1.2.2.2 q.2 r hr z hzcone
    obtain ⟨rl, sl, hrl, ⟨lr, ll, hlr, hll, hsl⟩, hlb⟩ :=
      hlower q hq r hr z hzcone
    -- The quotient and mass witnesses coincide with the chosen literal integrals.
    have hratio : ru = rl := point_source_ratio_unique _ _ _ _ _ _ _ _ _ hru hrl
    have hur' : ur = Rp := right_recovery_integral_unique _ _ _ _ _ hur hRp
    have hul' : ul = Lm := left_recovery_integral_unique _ _ _ _ _ hul hLm
    have hlr' : lr = Rm := right_recovery_integral_unique _ _ _ _ _ hlr hRm
    have hll' : ll = Lp := left_recovery_integral_unique _ _ _ _ _ hll hLp
    have hposp := recovery_flanks_positive (Z p.1) hp (F p lam .plus) q rp lp hrp hlp
    have hposm := recovery_flanks_positive (Z p.1) hp (F p lam .minus) q rm lm hrm hlm
    have hub' : ru ≤ (1 + e) * (Rp + Lm) := by simpa [hsu, hur', hul', ep] using hub
    have hlb' : ((1 + e) ^ 2)⁻¹ * (Rm + Lp) ≤ ru := by
      simpa [hsl, hlr', hll', ← hratio, ep] using hlb
    have hb := signed_flank_factor_assembly eps e rp lm rm lp Rp Lm Rm Lp ru
      heps he heeps hposp.1.le hposm.2.le hposm.1.le hposp.2.le
      hRpbound.2 hLmbound.2 hRmbound.1 hLpbound.1 hub' hlb'
    exact ⟨ru, rp + lm, rm + lp, hru, ⟨rp, lm, hrp, hlm, rfl⟩,
      ⟨rm, lp, hrm, hlp, rfl⟩, hb⟩
  -- Replace the almost-everywhere assertion with a measurable full-measure subset.
  obtain ⟨E, hEae, hEmeas, hE⟩ := ha.exists_measurable_mem
  exact ⟨E, hEmeas, (mem_ae_iff_prob_eq_one hEmeas).mp hEae, hE⟩

end KPZErgodicity

end
