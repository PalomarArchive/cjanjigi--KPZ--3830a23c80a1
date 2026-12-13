module

public import KPZErgodicity.Frozen.Main.CocycleGrowth.CocycleRemoteWindowError
public import KPZErgodicity.Frozen.Main.CocycleGrowth.CocycleRemoteGlobalError
public import KPZErgodicity.Frozen.Main.CocycleGrowth.CocycleSpatialGrowthError
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsCesaroLimitLaw
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsDenseSignedExtension
public import KPZErgodicity.Main.Shape.SignedSpatialGrowth
public import KPZErgodicity.Main.Shape.CesaroRemoteSpatialBlocks

/-! Provider for `KPZErgodicity.extended_cocycle_growth`, manuscript `bus:exp`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal

/-- The extended cocycle has the three remote and spatial growth limits
(`bus:exp`), from `signed_spatial_error_large_ae` for the window and
fixed-time clauses and `signed_remote_spatial_error_large_ae` for the direct
block argument in `bus:exp2` (KE41). -/
theorem extended_cocycle_growth_provider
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
    ∀ᵐ p ∂extendedProbability ν, ∀ (lam : ℝ) (sig : BusemannSign),
      (∀ C : ℝ, 0 < C →
        Tendsto (cocycleRemoteWindowError (F p lam sig) lam C)
          (Filter.comap (fun r : Set.Iio (0 : ℝ) => r.1) atBot) (𝓝 0)) ∧
      Tendsto (cocycleRemoteGlobalError (F p lam sig) lam)
        (Filter.comap (fun r : Set.Iio (0 : ℝ) => r.1) atBot) (𝓝 0) ∧
      ∀ t : ℝ, Tendsto (cocycleSpatialGrowthError (F p lam sig) lam t)
        (Filter.comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop) (𝓝 0) := by
  classical
  -- The signed large-scale estimate already holds on one common event.
  have hg := signed_spatial_error_large_ae ι P W hW hrecall Z hZ BM hBM D hdense ν hconstructed F hF
  have hremote := signed_remote_spatial_error_large_ae ι P W hW hrecall Z hZ BM hBM D hdense ν hconstructed F hF
  filter_upwards [hg, hremote] with p hg' hremote'
  intro lam sig
  have hbound := hg' lam sig
  constructor
  · intro C hC
    apply ENNReal.tendsto_nhds_zero.2
    intro ε hε
    obtain ⟨δ, hδ, hδpos, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    have hδsmall : 0 < δ := ENNReal.ofReal_pos.1 hδpos
    obtain ⟨B, hB, hlarge⟩ := hbound (δ / (1 + C)) (by positivity)
    have hev : ∀ᶠ r : Set.Iio (0 : ℝ) in Filter.comap (fun r : Set.Iio (0 : ℝ) => r.1) atBot,
        r.1 ≤ -B := by
      apply Filter.eventually_comap.mpr
      filter_upwards [eventually_atBot.2 ⟨-B, fun r hr => hr⟩] with y hy r hr
      subst y
      exact hy
    filter_upwards [hev] with r hr
    -- Every point of the window lies in the large spatial region.
    have hA : B ≤ |r.1| := by
      have : r.1 ≤ -B := hr
      have hneg : |r.1| = -r.1 := abs_of_neg r.2
      rw [hneg]
      linarith
    have hpoint : ∀ x : Set.Icc (-C * |r.1|) (C * |r.1|),
        ENNReal.ofReal |cocycleSpatialError (F p lam sig) lam r.1 x.1| ≤ ENNReal.ofReal (δ * |r.1|) := by
      intro x
      have hx : |x.1| ≤ C * |r.1| := by
        have := x.2.2
        have hC' : 0 ≤ C := le_of_lt hC
        rw [abs_le]
        constructor <;> nlinarith [x.2.1]
      have hmax : B ≤ max |r.1| |x.1| := le_trans hA (le_max_left _ _)
      have hb := hlarge r.1 x.1 hmax
      have hden : |r.1| + |x.1| ≤ (1 + C) * |r.1| := by nlinarith [abs_nonneg r.1]
      apply ENNReal.ofReal_le_ofReal
      have hm := mul_le_mul_of_nonneg_left hden (show 0 ≤ δ / (1 + C) by positivity)
      have heq : (δ / (1 + C)) * ((1 + C) * |r.1|) = δ * |r.1| := by
        field_simp
      change |F p lam sig ((r.1, 0), (r.1, x.1)) - lam * x.1| ≤ δ * |r.1|
      exact hb.trans (heq ▸ hm)
    have hsup : (⨆ x : Set.Icc (-C * |r.1|) (C * |r.1|),
        ENNReal.ofReal |cocycleSpatialError (F p lam sig) lam r.1 x.1|) ≤
        ENNReal.ofReal (δ * |r.1|) := iSup_le hpoint
    have hrpos : 0 < |r.1| := abs_pos.mpr (ne_of_lt r.2)
    calc
      cocycleRemoteWindowError (F p lam sig) lam C r
          ≤ ENNReal.ofReal (|r.1|⁻¹) * ENNReal.ofReal (δ * |r.1|) := by
            unfold cocycleRemoteWindowError
            exact mul_le_mul_right hsup _
      _ = ENNReal.ofReal δ := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hrpos.le)]
            congr 1
            field_simp
      _ ≤ ε := hδε.le
  · constructor
    · apply ENNReal.tendsto_nhds_zero.2
      intro ε hε
      obtain ⟨δ, hδ, hδpos, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
      have hδsmall : 0 < δ := ENNReal.ofReal_pos.1 hδpos
      obtain ⟨B, hB, hlarge⟩ := hremote' lam sig δ hδsmall
      have hev : ∀ᶠ r : Set.Iio (0 : ℝ) in Filter.comap (fun r : Set.Iio (0 : ℝ) => r.1) atBot,
          r.1 ≤ -B := by
        apply Filter.eventually_comap.mpr
        filter_upwards [eventually_atBot.2 ⟨-B, fun r hr => hr⟩] with y hy r hr
        subst y
        exact hy
      filter_upwards [hev] with r hr
      have hA : B ≤ |r.1| := by
        have : r.1 ≤ -B := hr
        rw [abs_of_neg r.2]
        linarith
      -- Divide the uniform large-scale bound by the positive global denominator.
      have hpoint : ∀ x : ℝ, ENNReal.ofReal
          (|cocycleSpatialError (F p lam sig) lam r.1 x| / (|r.1| + |x|)) ≤ ENNReal.ofReal δ := by
        intro x
        have hb := hlarge r.1 x (le_trans hA (le_max_left _ _))
        have hden : 0 < |r.1| + |x| := add_pos_of_pos_of_nonneg (abs_pos.mpr (ne_of_lt r.2)) (abs_nonneg x)
        apply ENNReal.ofReal_le_ofReal
        apply (div_le_iff₀ hden).2
        simpa only [cocycleSpatialError] using hb
      have hsup : (⨆ x : ℝ, ENNReal.ofReal
          (|cocycleSpatialError (F p lam sig) lam r.1 x| / (|r.1| + |x|))) ≤ ENNReal.ofReal δ :=
        iSup_le hpoint
      simpa [cocycleRemoteGlobalError] using hsup.trans hδε.le
    · intro t
      apply ENNReal.tendsto_nhds_zero.2
      intro ε hε
      obtain ⟨δ, hδ, hδpos, hδε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
      have hδsmall : 0 < δ := ENNReal.ofReal_pos.1 hδpos
      obtain ⟨B, hB, hlarge⟩ := hbound (δ / 2) (by positivity)
      have hev : ∀ᶠ x : {x : ℝ // x ≠ 0} in
          Filter.comap (fun x : {x : ℝ // x ≠ 0} => |x.1|) atTop,
          max B |t| ≤ |x.1| := by
        apply Filter.eventually_comap.mpr
        filter_upwards [eventually_atTop.2 ⟨max B |t|, fun y hy => hy⟩] with y hy x hx
        subst y
        exact hy
      filter_upwards [hev] with x hx
      -- The threshold controls both the spatial scale and the fixed time.
      have hB' : B ≤ |x.1| := (le_max_left _ _).trans hx
      have ht : |t| ≤ |x.1| := (le_max_right _ _).trans hx
      have hmax : B ≤ max |t| |x.1| := hB'.trans (le_max_right _ _)
      have hb := hlarge t x.1 hmax
      have hsmall : |cocycleSpatialError (F p lam sig) lam t x.1| ≤ δ * |x.1| := by
        have hsum : |t| + |x.1| ≤ 2 * |x.1| := by linarith
        have hm := mul_le_mul_of_nonneg_left hsum (show 0 ≤ δ / 2 by positivity)
        change |F p lam sig ((t, 0), (t, x.1)) - lam * x.1| ≤ δ * |x.1|
        nlinarith [hb, hm]
      have hxpos : 0 < |x.1| := abs_pos.mpr x.2
      have hscaled : ENNReal.ofReal (|x.1|⁻¹ *
          |cocycleSpatialError (F p lam sig) lam t x.1|) ≤ ENNReal.ofReal δ := by
        apply ENNReal.ofReal_le_ofReal
        calc
          |x.1|⁻¹ * |cocycleSpatialError (F p lam sig) lam t x.1| ≤
              |x.1|⁻¹ * (δ * |x.1|) := mul_le_mul_of_nonneg_left hsmall (inv_nonneg.mpr hxpos.le)
          _ = δ := by field_simp
      simpa [cocycleSpatialGrowthError] using hscaled.trans hδε.le

end KPZErgodicity

end
