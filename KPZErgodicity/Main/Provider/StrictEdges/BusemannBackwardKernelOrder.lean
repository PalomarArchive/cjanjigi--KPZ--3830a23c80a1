module

public import KPZErgodicity.Main.StrictEdges.BackwardKernelExistence
public import KPZErgodicity.Main.Busemann.OriginalRecoveryEvent
public import GreensCDRP.KMG.Provider.StrictTotalPositivity
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
import HermiteSobolev.Gaussian.NoiseSigma

@[expose] public section

namespace KPZErgodicity
open MeasureTheory Filter
open scoped Topology ENNReal

-- Select a null cover in the noise sigma-algebra using the evaluation identification.
private theorem noise_measurable_null_superset
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (bad : Set HermiteSobolev.HDual)
    (hbad : HermiteSobolev.completedMeasure P.1 bad = 0) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    ∃ N, bad ⊆ N ∧
      @MeasurableSet _ (HermiteSobolev.noiseSigma (HermiteSobolev.completedMeasure P.1) W) N ∧
      HermiteSobolev.completedMeasure P.1 N = 0 := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  rw [HermiteSobolev.noiseSigma_eq_completion ι P W hW hrecall]
  exact exists_measurable_superset_of_null hbad

/-- The frozen `busemann_backward_kernel_order` follows from
`original_busemann_signed_recovery_event`, `original_noise_busemann_additivity`,
`original_noise_busemann_spatial_slope_monotonicity`,
`GreensCDRP.Provider.greenFunction_strict_total_positivity_ae`,
`busemann_backward_kernel_exists_unique`, `busemann_backward_kernel_slope_cdf`, and
`busemann_backward_kernel_terminal_cdf`. -/
theorem busemann_backward_kernel_order_provider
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
      ∀ (r t : ℝ) (hrt : r < t) (v y lam mu : ℝ), v ≤ y → lam < mu →
        ∃ Qlm Qlp Qmm Qmp Qym Qyp : ProbabilityMeasure ℝ,
          is_busemann_backward_kernel (Z ω) (B ω) lam .minus r t hrt v Qlm ∧
          is_busemann_backward_kernel (Z ω) (B ω) lam .plus r t hrt v Qlp ∧
          is_busemann_backward_kernel (Z ω) (B ω) mu .minus r t hrt v Qmm ∧
          is_busemann_backward_kernel (Z ω) (B ω) mu .plus r t hrt v Qmp ∧
          is_busemann_backward_kernel (Z ω) (B ω) lam .minus r t hrt y Qym ∧
          is_busemann_backward_kernel (Z ω) (B ω) lam .plus r t hrt y Qyp ∧
          ∀ a : ℝ,
            ProbabilityTheory.cdf (Qmp : Measure ℝ) a ≤
              ProbabilityTheory.cdf (Qmm : Measure ℝ) a ∧
            ProbabilityTheory.cdf (Qmm : Measure ℝ) a ≤
              ProbabilityTheory.cdf (Qlp : Measure ℝ) a ∧
            ProbabilityTheory.cdf (Qlp : Measure ℝ) a ≤
              ProbabilityTheory.cdf (Qlm : Measure ℝ) a ∧
            ProbabilityTheory.cdf (Qym : Measure ℝ) a ≤
              ProbabilityTheory.cdf (Qlm : Measure ℝ) a ∧
            ProbabilityTheory.cdf (Qyp : Measure ℝ) a ≤
              ProbabilityTheory.cdf (Qlp : Measure ℝ) a :=
by
  let : IsProbabilityMeasure P.1 := P.property.1
  obtain ⟨R, hRm, hR, hrec⟩ := original_busemann_signed_recovery_event P.1 W hW Z hZ B hB
  have hp : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      GreensCDRP.HasStrictlyTotallyPositiveGreenFunction (Z ω) :=
    GreensCDRP.Provider.greenFunction_strict_total_positivity_ae _ P.1 W hW Z hZ
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  have hRae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ R :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hRm).mpr hR)
  -- Intersect all actual-field events before fixing any parameters.
  have hall := hRae.and ((original_noise_busemann_additivity P.1 W Z B hB).and
    ((original_noise_busemann_spatial_slope_monotonicity P.1 W hW Z hZ B hB).and hp))
  -- Select the common event from the noise, then view it in the completion.
  obtain ⟨N, hN, hnN, hnull⟩ := noise_measurable_null_superset ι P W hW hrecall _ (ae_iff.mp hall)
  have hnoise : HermiteSobolev.noiseSigma (HermiteSobolev.completedMeasure P.1) W ≤
      HermiteSobolev.completedSigma P.1 := by
    apply sup_le
    · exact iSup_le fun f => (hW.1 f).comap_le.trans (fun _ hs => hs.nullMeasurableSet)
    · exact MeasurableSpace.generateFrom_le fun _ hs => hs.1
  have hmN := hnoise N hnN
  refine ⟨Nᶜ, hmN.compl, (prob_compl_eq_one_iff hmN).mpr hnull, ?_⟩
  intro ω hω r t hrt v y lam mu hvy hlm
  have hw := not_not.mp (fun hn => hω (hN hn))
  have ha (s : ℝ) (sig : BusemannSign) (p q u : ℝ × ℝ) :
      B ω s sig (p,q) + B ω s sig (q,u) = B ω s sig (p,u) :=
    hw.2.1 s sig p.1 p.2 q.1 q.2 u.1 u.2
  -- Recovery and additivity construct each actual kernel.
  have hex (s : ℝ) (sig : BusemannSign) (x : ℝ) :=
    (busemann_backward_kernel_exists_unique (Z ω) hw.2.2.2 (B ω) s sig r t x hrt
      (ha s sig) (hrec ω hw.1 r t t x x s sig hrt)).exists
  obtain ⟨Qlm, hlm₁⟩ := hex lam .minus v
  obtain ⟨Qlp, hlp⟩ := hex lam .plus v
  obtain ⟨Qmm, hmm⟩ := hex mu .minus v
  obtain ⟨Qmp, hmp⟩ := hex mu .plus v
  obtain ⟨Qym, hym⟩ := hex lam .minus y
  obtain ⟨Qyp, hyp⟩ := hex lam .plus y
  refine ⟨Qlm, Qlp, Qmm, Qmp, Qym, Qyp, hlm₁, hlp, hmm, hmp, hym, hyp, ?_⟩
  intro a
  -- Slope order reverses at the CDF; terminal order includes equality.
  have hs := busemann_backward_kernel_slope_cdf (Z ω) hw.2.2.2 (B ω) lam mu hlm r t hrt
    (fun s sig _ => ha s sig)
    (fun h a c hac => ⟨(hw.2.2.1 r a c lam mu hac h).1,
      (hw.2.2.1 r a c lam mu hac h).2.1, (hw.2.2.1 r a c lam mu hac h).2.2.1⟩)
    v Qlm Qlp Qmm Qmp hlm₁ hlp hmm hmp a
  exact ⟨hs.1, hs.2.1, hs.2.2,
    busemann_backward_kernel_terminal_cdf (Z ω) hw.2.2.2 (B ω) lam .minus r t hrt
      (ha lam .minus) v y hvy Qlm Qym hlm₁ hym a,
    busemann_backward_kernel_terminal_cdf (Z ω) hw.2.2.2 (B ω) lam .plus r t hrt
      (ha lam .plus) v y hvy Qlp Qyp hlp hyp a⟩

end KPZErgodicity
end
