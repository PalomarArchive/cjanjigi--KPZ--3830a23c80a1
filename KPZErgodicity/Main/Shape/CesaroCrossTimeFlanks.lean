module

public import KPZErgodicity.Main.Shape.SameTimeFlankConcentration
public import KPZErgodicity.Main.Shape.CrossTimeFlankTransfer
public import KPZErgodicity.Main.Provider.SameTimeBounds.GreenCrossing

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

/-- The dense same-time comparisons on the Cesàro law follow from the Green
and dense cocycle shape events, via `same_time_flank_bounds_of_shapes` (KE44). -/
theorem cesaro_dense_same_time_flanks_ae
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D]
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν)
    (hg : ∀ᵐ p ∂extendedProbability ν, ∃ hp : green_positive (Z p.1),
      Tendsto (greenExpandingBoxError ⟨Z p.1, hp⟩ 1) atTop (𝓝 0))
    (hb : ∀ᵐ p ∂extendedProbability ν, ∀ l : D,
      Tendsto (cocycleExpandingBoxError (extendedBusemann p l) l 1) atTop (𝓝 0)) :
    ∀ᵐ p ∂extendedProbability ν, ∀ (kappa mu : D), (kappa : ℝ) < mu →
      ∀ (eps C : ℝ), 0 < eps → 0 < C →
      ∃ R : Set.Iio (-C), ∀ lam ∈ Set.Icc ((kappa : ℝ) + eps) ((mu : ℝ) - eps),
        ∀ t ∈ Set.Icc (-C) C, ∀ x ∈ Set.Icc (-C) C,
        ∀ r : ℝ, r ≤ R.1 → ∀ z : ℝ, |z / r + lam| < eps / 2 →
          (∀ y : ℝ, x < y → ∃ ratio : ℝ, is_point_source_ratio (Z p.1) r z t x t y ratio ∧
            ratio ≤ (1 + eps) * Real.exp (extendedBusemann p mu ((t,x),(t,y)))) ∧
          (∀ y : ℝ, y < x → ∃ ratio : ℝ, is_point_source_ratio (Z p.1) r z t x t y ratio ∧
            ratio ≤ (1 + eps) * Real.exp (extendedBusemann p kappa ((t,x),(t,y)))) := by
  classical
  obtain ⟨U, hreadout, hkernel, hU, S, hν, hS, hweak⟩ := hconstructed
  let : IsProbabilityMeasure ν := hν
  let : IsProbabilityMeasure P.1 := P.property.1
  have hbase := cesaro_limit_completed_base ι P BM D 0 U (hreadout 0)
    (hkernel 0) ν S hS (hweak 0)
  obtain ⟨E, hE, hPE, hcross⟩ := green_crossing_provider P.1 W hW Z hZ
  have hc0 : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∀ x y : ℝ, x < y → ∀ s t : ℝ, s < t → ∀ v w : ℝ, v < w →
        ∃ qv qw : ℝ, is_point_source_ratio (Z ω) s v t x t y qv ∧
          is_point_source_ratio (Z ω) s w t x t y qw ∧ qv < qw := by
    change ∀ᵐ ω ∂P.1.completion, _
    rw [Measure.ae_completion]
    filter_upwards [(mem_ae_iff_prob_eq_one hE).mpr hPE] with ω hω
    exact hcross ω hω
  have hz0 : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, green_positive (Z ω) := by
    change ∀ᵐ ω ∂P.1.completion, _
    rw [Measure.ae_completion]
    exact cgh_green_positive_ae P.1 W hW Z hZ
  -- Pull Green positivity and crossing through the completed base projection.
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  have hz : ∀ᵐ p ∂extendedProbability ν, green_positive (Z p.1) := by
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    exact hbase.quasiMeasurePreserving.ae hz0
  have hc : ∀ᵐ p ∂extendedProbability ν,
      ∀ x y : ℝ, x < y → ∀ s t : ℝ, s < t → ∀ v w : ℝ, v < w →
        ∃ qv qw : ℝ, is_point_source_ratio (Z p.1) s v t x t y qv ∧
          is_point_source_ratio (Z p.1) s w t x t y qw ∧ qv < qw := by
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    exact hbase.quasiMeasurePreserving.ae hc0
  have ha := cesaro_limit_cocycle_completed_ae ι P BM D U hreadout hkernel ν S hS hweak
  have hr := recovery_dense_integrable_ae ι P W hW Z hZ BM hBM D ν
    ⟨U, hreadout, hkernel, hU, S, hν, hS, hweak⟩
  -- Intersect both shape events with dense additivity and full recovery.
  filter_upwards [hg, hb, hz, hc, ha, hr] with p hgp hbp hp hcp hap hrp
  obtain ⟨hpShape, hshape⟩ := hgp
  -- The two positivity proofs determine the same positive Green function.
  have hshape' : Tendsto (greenExpandingBoxError ⟨Z p.1, hp⟩ 1) atTop (𝓝 0) := hshape
  intro kappa mu _ eps C heps hC
  apply same_time_flank_bounds_of_shapes ⟨Z p.1, hp⟩ (extendedBusemann p kappa)
    (extendedBusemann p mu) kappa mu eps C heps hC hshape' (hbp kappa) (hbp mu)
    (hap kappa).1 (hap mu).1
  · intro r t hrt a c hac v w hvw
    exact hcp a c hac r t hrt v w hvw
  · intro b hb r t q hrt
    rcases hb with rfl | rfl
    · exact hrp kappa r r t 0 q hrt
    · exact hrp mu r r t 0 q hrt

/-- The dense cross-time comparisons on the Cesàro extension follow from
`cesaro_dense_same_time_flanks_ae` and `cross_time_flank_lower_compact_ae`
(Bus-bnds2, KE44 and KE46). -/
theorem cesaro_dense_cross_time_flanks_ae
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D]
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν)
    (hg : ∀ᵐ p ∂extendedProbability ν, ∃ hp : green_positive (Z p.1),
      Tendsto (greenExpandingBoxError ⟨Z p.1, hp⟩ 1) atTop (𝓝 0))
    (hb : ∀ᵐ p ∂extendedProbability ν, ∀ l : D,
      Tendsto (cocycleExpandingBoxError (extendedBusemann p l) l 1) atTop (𝓝 0)) :
    ∃ delta : (kappa mu : D) → (kappa : ℝ) < mu →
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
                      ((1 + eps.1) ^ 2)⁻¹ * sum ≤ ratio) := by
  classical
  let delta : (kappa mu : D) → (kappa : ℝ) < mu →
      (eps C tau : Set.Ioi (0 : ℝ)) → Set.Ioi (0 : ℝ) :=
    fun _ _ _ eps _ _ => ⟨eps.1 / 2, div_pos eps.2 (by norm_num)⟩
  refine ⟨delta, ?_⟩
  have hsame := cesaro_dense_same_time_flanks_ae ι P W hW Z hZ BM hBM D ν hconstructed hg hb
  have hcont := dense_recovery_integrals_continuous_ae ι P W hW Z hZ BM hBM D ν hconstructed
  obtain ⟨U, hreadout, hkernel, _, S, hν, hS, hweak⟩ := hconstructed
  let : IsProbabilityMeasure ν := hν
  let : IsProbabilityMeasure P.1 := P.property.1
  have hbase := cesaro_limit_completed_base ι P BM D 0 U (hreadout 0)
    (hkernel 0) ν S hS (hweak 0)
  have hpull (Q : HermiteSobolev.HDual → Prop) (hQ : ∀ᵐ ω ∂P.1, Q ω) :
      ∀ᵐ p ∂extendedProbability ν, Q p.1 := by
    have hQc : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, Q ω := by
      change ∀ᵐ ω ∂P.1.completion, _
      rw [Measure.ae_completion]
      exact hQ
    let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    exact hbase.quasiMeasurePreserving.ae hQc
  -- Pull positivity and both Chapman–Kolmogorov comparisons to the extension.
  have hz := hpull _ (cgh_green_positive_ae P.1 W hW Z hZ)
  have hu := hpull _ (cross_time_flank_upper_ae _ P.1 W hW Z hZ)
  have hl := hpull _ (cross_time_flank_lower_compact_ae _ P.1 W hW Z hZ)
  have ha := cesaro_limit_cocycle_completed_ae ι P BM D U hreadout hkernel ν S hS hweak
  filter_upwards [hsame, hcont, hz, hu, hl, ha] with p hs hc hp hu hl ha
  intro kappa mu hkm eps C tau
  choose right left hmass using hc
  -- Choose the finite lower-comparison window before choosing a source or endpoint.
  obtain ⟨M, hM, hlow⟩ := hl (extendedBusemann p kappa) (extendedBusemann p mu)
    (right kappa) (left mu) hp (ha kappa).1 (ha mu).1
    (fun q => (hmass kappa q).1) (fun q => (hmass mu q).2)
    C.1 tau.1 eps.1 tau.2 eps.2
  -- Enlarge the anchor box while retaining the same deterministic cone width.
  let B : ℝ := M
  have hCB : C.1 ≤ B := hM.le
  have hMB : (M : ℝ) ≤ B := le_rfl
  have hB : 0 < B := lt_of_lt_of_le C.2 hCB
  obtain ⟨R₀, hR₀⟩ := hs kappa mu hkm eps.1 B eps.2 hB
  let R : Set.Iio (-C.1) := ⟨min R₀.1 (-C.1 - 1),
    lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
  refine ⟨R, ?_⟩
  intro lam hlam
  have hcut : ∀ r : ℝ, r ≤ R.1 → r ≤ R₀.1 := fun r hr => hr.trans (min_le_left _ _)
  have hrs : ∀ r s : ℝ, r ≤ R.1 → s ∈ Set.Icc (-C.1) C.1 → r < s := by
    intro r s hr hs
    have hRneg : R.1 < -C.1 := R.2
    linarith [hs.1, hRneg]
  have hbox : ∀ x : ℝ, x ∈ Set.Icc (-C.1) C.1 → x ∈ Set.Icc (-B) B := by
    intro x hx
    constructor <;> linarith [hx.1, hx.2]
  constructor
  -- Integrate the unrestricted same-time comparisons at the original anchor.
  · intro s hs' x hx t y hst r hr z hz
    have hrt := hrs r s hr hs'
    have hscomp := hR₀ lam hlam s (hbox s hs') x (hbox x hx) r (hcut r hr) z hz
    let q : RecoveryEndpoint := ⟨(s,x,t,y), hst⟩
    let ratio := AppendixC.green (Z p.1) r z t y (hrt.trans hst) /
      AppendixC.green (Z p.1) r z s x hrt
    have hpos : 0 < AppendixC.green (Z p.1) r z s x hrt := by
      change 0 < GreensCDRP.heat (s-r) (x-z) * (Z p.1) (⟨(r,z,s,x), hrt.le⟩, 1)
      exact mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hrt) _) (hp _)
    have hratio : is_point_source_ratio (Z p.1) r z s x t y ratio := ⟨hrt, hrt.trans hst, hpos, rfl⟩
    have hsum : is_flank_recovery_sum (Z p.1) (extendedBusemann p mu)
        (extendedBusemann p kappa) q (right mu q + left kappa q) :=
      ⟨_, _, (hmass mu q).1, (hmass kappa q).2, rfl⟩
    exact ⟨ratio, _, hratio, hsum, hu r z s x t y eps.1 ratio _ hrt hst _ _ hp
      hratio hsum hscomp.1 hscomp.2⟩
  -- Reverse the comparisons at anchors inside the selected finite window.
  · intro q hq r hr z hz
    have hs' : q.1.1 ∈ Set.Icc (-C.1) C.1 := abs_le.mp hq.1
    have hrt := hrs r q.1.1 hr hs'
    let ratio := AppendixC.green (Z p.1) r z q.1.2.2.1 q.1.2.2.2 (hrt.trans q.2) /
      AppendixC.green (Z p.1) r z q.1.1 q.1.2.1 hrt
    have hpos : 0 < AppendixC.green (Z p.1) r z q.1.1 q.1.2.1 hrt := by
      change 0 < GreensCDRP.heat (q.1.1-r) (q.1.2.1-z) *
        (Z p.1) (⟨(r,z,q.1.1,q.1.2.1), hrt.le⟩, 1)
      exact mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hrt) _) (hp _)
    have hratio : is_point_source_ratio (Z p.1) r z q.1.1 q.1.2.1
        q.1.2.2.1 q.1.2.2.2 ratio := ⟨hrt, hrt.trans q.2, hpos, rfl⟩
    have hsum : is_flank_recovery_sum (Z p.1) (extendedBusemann p kappa)
        (extendedBusemann p mu) q (right kappa q + left mu q) :=
      ⟨_, _, (hmass kappa q).1, (hmass mu q).2, rfl⟩
    refine ⟨ratio, _, hratio, hsum, hlow q hq r z ratio _ hrt hratio hsum ?_ ?_⟩
    · intro w hxw hwM
      have hw : w ∈ Set.Icc (-B) B := by
        have hx := (abs_le.mp hq.2.1).1
        constructor <;> linarith
      exact (hR₀ lam hlam q.1.1 (hbox _ hs') w hw r (hcut r hr) z hz).2 _ hxw
    · intro w hwM hwx
      have hw : w ∈ Set.Icc (-B) B := by
        have hx := (abs_le.mp hq.2.1).2
        constructor <;> linarith
      exact (hR₀ lam hlam q.1.1 (hbox _ hs') w hw r (hcut r hr) z hz).1 _ hwx

end KPZErgodicity

end
