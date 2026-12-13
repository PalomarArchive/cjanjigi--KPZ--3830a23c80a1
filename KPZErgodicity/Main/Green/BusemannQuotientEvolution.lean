module

public import KPZErgodicity.Frozen.Main.StationaryTuple.BusemannTupleState
public import KPZErgodicity.Frozen.Main.ExtendedBusemann.SignedRecoveryIntegrand
public import KPZErgodicity.Main.StrictEdges.StrictGreenPropagation
public import KPZErgodicity.Main.State.QuotientReadouts
public import KPZErgodicity.Frozen.Main.MarkovEvolution.IsQuotientEvolution
public import KPZErgodicity.Main.GreenReconstruction.BusemannPathEvent
import GreensCDRP.KMG.Provider.StrictTotalPositivity

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal NNReal

/-- `original_busemann_path_event`: recovery and additivity identify the evolved
integral with a positive scalar times the normalized Busemann profile. -/
theorem busemann_recovery_normalized {n : ℕ} (lam : Fin n → ℝ)
    (b : busemannTupleDomain lam) (z : GreensCDRP.NormalizedGreenFunction)
    (i : Fin n) (s t : ℝ) (hst : s < t)
    (hadd : ∀ x : ℝ, b.1 (lam i) .minus ((s,0),(t,0)) +
      b.1 (lam i) .minus ((t,0),(t,x)) = b.1 (lam i) .minus ((s,0),(t,x)))
    (hrec : ∀ x : ℝ,
      Integrable (signedRecoveryIntegrand z (b.1 (lam i) .minus) s 0 s t x hst) ∧
      Real.exp (b.1 (lam i) .minus ((s,0),(t,x))) =
        ∫ w, signedRecoveryIntegrand z (b.1 (lam i) .minus) s 0 s t x hst w) :
    ∀ x : ℝ, Integrable (signedRecoveryIntegrand z (b.1 (lam i) .minus) s 0 s t x hst) ∧
      (∫ w, signedRecoveryIntegrand z (b.1 (lam i) .minus) s 0 s t x hst w) =
        Real.exp (b.1 (lam i) .minus ((s,0),(t,0))) *
          (busemannTupleState lam b t i).1.1 x := by
  intro x
  -- Recovery supplies the integrability and the unnormalized density.
  refine ⟨(hrec x).1, ?_⟩
  rw [← (hrec x).2, ← hadd x, Real.exp_add]
  rfl

/-- `original_busemann_path_event` and `strict_green_positive`: the SHE
superposition of the normalized initial density is the positively scaled
normalized terminal density. -/
theorem busemann_she_evolution {n : ℕ} (lam : Fin n → ℝ)
    (b : busemannTupleDomain lam) (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (i : Fin n) (s t : ℝ) (hst : s < t)
    (hadd : ∀ x : ℝ, b.1 (lam i) .minus ((s,0),(t,0)) +
      b.1 (lam i) .minus ((t,0),(t,x)) = b.1 (lam i) .minus ((s,0),(t,x)))
    (hrec : ∀ x : ℝ,
      Integrable (signedRecoveryIntegrand z (b.1 (lam i) .minus) s 0 s t x hst) ∧
      Real.exp (b.1 (lam i) .minus ((s,0),(t,x))) =
        ∫ w, signedRecoveryIntegrand z (b.1 (lam i) .minus) s 0 s t x hst w) :
    sheEvolution z t s hst.le (AppendixCExtension.density (busemannTupleState lam b s i).1) =
      (ENNReal.ofReal (Real.exp (b.1 (lam i) .minus ((s,0),(t,0))))) •
        AppendixCExtension.density (busemannTupleState lam b t i).1 := by
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (b.1 (lam i) .minus ((s,0),(t,0))))
  have hsuper (x : ℝ) : GreensCDRP.superposition z 1 s t x hst
      (AppendixCExtension.density (busemannTupleState lam b s i).1) =
      c * ENNReal.ofReal ((busemannTupleState lam b t i).1.1 x) := by
    -- Convert the superposition to the integrable real recovery integral.
    have hk : Measurable (fun w : ℝ => ENNReal.ofReal
        (GreensCDRP.sheGreen z 1 ⟨(s,w,t,x), hst⟩)) := by
      exact ((GreensCDRP.sheGreen z 1).continuous.comp (by fun_prop)).measurable.ennreal_ofReal
    have hf : Measurable (fun w : ℝ => ENNReal.ofReal
        ((busemannTupleState lam b s i).1.1 w)) :=
      (busemannTupleState lam b s i).1.2.1.measurable.ennreal_ofReal
    have hnonneg (w : ℝ) : 0 ≤ signedRecoveryIntegrand z (b.1 (lam i) .minus)
        s 0 s t x hst w := by
      exact mul_nonneg (strict_green_positive z hz s t hst w x).le (Real.exp_nonneg _)
    change (∫⁻ w, ENNReal.ofReal (GreensCDRP.sheGreen z 1 ⟨(s,w,t,x), hst⟩)
      ∂(volume.withDensity (fun w => ENNReal.ofReal ((busemannTupleState lam b s i).1.1 w)))) = _
    rw [lintegral_withDensity_eq_lintegral_mul _ hf hk]
    simp only [Pi.mul_apply]
    rw [show (∫⁻ w, (ENNReal.ofReal ((busemannTupleState lam b s i).1.1 w)) *
      ENNReal.ofReal (GreensCDRP.sheGreen z 1 ⟨(s,w,t,x), hst⟩)) =
      ∫⁻ w, ENNReal.ofReal (signedRecoveryIntegrand z (b.1 (lam i) .minus) s 0 s t x hst w) from
        lintegral_congr (fun w => by
          simp only [signedRecoveryIntegrand, busemannTupleState]
          rw [mul_comm (GreensCDRP.sheGreen z 1 ⟨(s,w,t,x), hst⟩), ENNReal.ofReal_mul (Real.exp_nonneg _)]),
      ← ofReal_integral_eq_lintegral_ofReal (hrec x).1 (ae_of_all _ hnonneg)]
    · -- Additivity identifies the real integral with the scaled terminal profile.
      rw [(busemann_recovery_normalized lam b z i s t hst hadd hrec x).2]
      rw [ENNReal.ofReal_mul (Real.exp_nonneg _)]
  -- Apply the positive-time definition and move the scalar outside the density.
  simp only [sheEvolution, GreensCDRP.initialMeasureEvolution, dite_eq_left hst,
    ]
  simp_rw [hsuper]
  change volume.withDensity (c • (fun x => ENNReal.ofReal ((busemannTupleState lam b t i).1.1 x))) =
    c • volume.withDensity (fun x => ENNReal.ofReal ((busemannTupleState lam b t i).1.1 x))
  exact withDensity_smul' c _ ENNReal.ofReal_ne_top

private theorem scaled_density_class (f : AppendixCExtension.Profile) (c : ℝ≥0) (hc : 0 < c) :
    AppendixD.quotientProjection (radonState (c • AppendixCExtension.density f)) =
      AppendixD.quotientProjection (radonState (AppendixCExtension.density f)) := by
  classical
  -- Positive finite scaling preserves support and local finiteness.
  have hf := QuotientReadouts.density_radon f
  let : IsFiniteMeasureOnCompacts (AppendixCExtension.density f) := hf.1
  have hs : (c • AppendixCExtension.density f).support = Set.univ := by
    rw [← hf.2]
    ext x
    rw [Measure.mem_support_iff_forall, Measure.mem_support_iff_forall]
    change (∀ U ∈ nhds x, 0 < (c : ℝ≥0∞) * AppendixCExtension.density f U) ↔ _
    constructor
    · intro h U hU
      by_contra hn
      have hz : AppendixCExtension.density f U = 0 := le_antisymm (le_of_not_gt hn) bot_le
      simpa only [hz, mul_zero, lt_self_iff_false] using h U hU
    · intro h U hU
      exact ENNReal.mul_pos (ne_of_gt (ENNReal.coe_pos.mpr hc)) (ne_of_gt (h U hU))
  have hscaled : IsFiniteMeasureOnCompacts (c • AppendixCExtension.density f) ∧
      (c • AppendixCExtension.density f).support = Set.univ := ⟨inferInstance, hs⟩
  -- The two actual Radon representatives differ by the same scalar.
  apply Quotient.sound
  simp only [radonState, dite_eq_left hf, dite_eq_left hscaled]
  exact ⟨c, hc, rfl⟩

/-- `original_busemann_path_event`, `strict_green_positive`, and `Sst`:
recovery and cocycle additivity give the quotient evolution of every guarded
Busemann tuple coordinate. -/
theorem busemann_quotient_evolution {n : ℕ} (lam : Fin n → ℝ)
    (b : busemannTupleDomain lam) (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (i : Fin n) (s t : ℝ) (hst : s ≤ t)
    (hadd : ∀ x : ℝ, b.1 (lam i) .minus ((s,0),(t,0)) +
      b.1 (lam i) .minus ((t,0),(t,x)) = b.1 (lam i) .minus ((s,0),(t,x)))
    (hrec : ∀ (h : s < t) (x : ℝ),
      Integrable (signedRecoveryIntegrand z (b.1 (lam i) .minus) s 0 s t x h) ∧
      Real.exp (b.1 (lam i) .minus ((s,0),(t,x))) =
        ∫ w, signedRecoveryIntegrand z (b.1 (lam i) .minus) s 0 s t x h w) :
    is_quotient_evolution z ⟨(s,t), hst⟩
      (continuousStateClass (busemannTupleState lam b s i))
      (continuousStateClass (busemannTupleState lam b t i)) := by
  -- Use the literal Radon representative of the initial continuous state.
  refine ⟨radonState (AppendixCExtension.density (busemannTupleState lam b s i).1), rfl, ?_⟩
  rw [radonState_density]
  change AppendixD.quotientProjection (radonState (sheEvolution z t s hst
      (AppendixCExtension.density (busemannTupleState lam b s i).1))) = _
  by_cases h : s < t
  · -- Recovery gives an actual positive scalar multiple of the terminal density.
    rw [busemann_she_evolution lam b z hz i s t h hadd (hrec h)]
    let c : ℝ≥0 := ⟨Real.exp (b.1 (lam i) .minus ((s,0),(t,0))), (Real.exp_pos _).le⟩
    have hc : ENNReal.ofReal (Real.exp (b.1 (lam i) .minus ((s,0),(t,0)))) =
        (c : ℝ≥0∞) := by
      change ENNReal.ofReal (c : ℝ) = (c : ℝ≥0∞)
      exact ENNReal.ofReal_coe_nnreal
    rw [hc]
    change AppendixD.quotientProjection (radonState (c •
      AppendixCExtension.density (busemannTupleState lam b t i).1)) = _
    exact scaled_density_class _ c (Real.exp_pos _)
  · -- The equal-time SHE branch is the identity.
    have heq : s = t := le_antisymm hst (le_of_not_gt h)
    subst t
    simp only [sheEvolution, GreensCDRP.initialMeasureEvolution, lt_self_iff_false, dite_false,
      continuousStateClass]

/-- `original_busemann_path_event`, `GreensCDRP.Provider.greenFunction_strict_total_positivity_ae`,
and `Sst`: on a single full event, every guarded Busemann tuple coordinate
satisfies the quotient evolution at every pair of ordered times. -/
theorem original_busemann_quotient_evolution_event
    (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P W Z B) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P) E ∧
      HermiteSobolev.completedMeasure P E = 1 ∧
      ∀ ω ∈ E, ∀ (n : ℕ) (lam : Fin n → ℝ) (hdom : B ω ∈ busemannTupleDomain lam)
        (i : Fin n) (st : ForwardTimes),
        is_quotient_evolution (Z ω) st
          (continuousStateClass (busemannTupleState lam ⟨B ω, hdom⟩ st.1.1 i))
          (continuousStateClass (busemannTupleState lam ⟨B ω, hdom⟩ st.1.2 i)) := by
  obtain ⟨S, hSm, hS, hpath⟩ := original_busemann_path_event P W hW Z hZ B hB
  have hp : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
      GreensCDRP.HasStrictlyTotallyPositiveGreenFunction (Z ω) :=
    GreensCDRP.Provider.greenFunction_strict_total_positivity_ae _ P W hW Z hZ
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P) := ⟨measure_univ (μ := P)⟩
  have hs : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P, ω ∈ S :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hSm).mpr hS)
  -- Select one measurable full event for recovery, additivity, and positivity.
  obtain ⟨N, hN, hmN, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp (hs.and hp))
  refine ⟨Nᶜ, hmN.compl, (prob_compl_eq_one_iff hmN).mpr hnull, ?_⟩
  intro ω hω n lam hdom i st
  have hw := not_not.mp (fun hn => hω (hN hn))
  obtain ⟨_, _, hadd, _, hrec⟩ := hpath ω hw.1
  -- Specialize the deterministic theorem to the selected tuple coordinate.
  apply busemann_quotient_evolution lam ⟨B ω, hdom⟩ (Z ω) hw.2 i st.1.1 st.1.2 st.2
  · intro x
    exact hadd (lam i) .minus st.1.1 0 st.1.2 0 st.1.2 x
  · intro h x
    exact ⟨(hrec st.1.1 st.1.2 st.1.1 0 x (lam i) .minus h).1,
      (hrec st.1.1 st.1.2 st.1.1 0 x (lam i) .minus h).2.2⟩

end KPZErgodicity
end
