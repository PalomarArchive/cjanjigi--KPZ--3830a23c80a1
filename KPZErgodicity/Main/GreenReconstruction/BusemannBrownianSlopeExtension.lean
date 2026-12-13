module

public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.SignedCocycle.SignedSpatialIncrements
public import Mathlib.Topology.Instances.Real.Lemmas
public import KPZErgodicity.Frozen.Main.BrownianRestart.BrownianSpatialIncrements
public import PathLaws.Measure.FiniteEvaluationExt
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter ProbabilityTheory
open scoped Topology

/-- The common event in `is_original_noise_busemann` and `dense_signed_limit`
provides a deterministic rational sequence approaching each signed slope, with
pointwise convergence at all spatial endpoints. See
`runs/KM-PROVE-BUSEMANN-BROWNIAN/plan.md`. -/
theorem signed_spatial_rational_approximation
    (P : Measure HermiteSobolev.HDual)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P W Z B) (lam : ℝ) (sig : BusemannSign) :
    ∃ u : ℕ → ℚ, Tendsto (fun n => (u n : ℝ)) atTop (𝓝 lam) ∧
      ∀ᵐ ω ∂HermiteSobolev.completedMeasure P, ∀ (t x y : ℝ),
        Tendsto (fun n => signedSpatialIncrements (B ω) (u n : ℝ) .minus t (x, y))
          atTop (𝓝 (signedSpatialIncrements (B ω) lam sig t (x, y))) := by
  -- Choose a deterministic sequence from the correct side of the slope.
  cases sig with
  | minus =>
    obtain ⟨u, _, hu, ht⟩ := Real.exists_seq_rat_strictMono_tendsto lam
    let uD : ℕ → DenseSlopeIndex rationalBusemannSlopes :=
      fun n => ⟨(u n : ℝ), ⟨u n, rfl⟩⟩
    have htD : Tendsto uD atTop
        (comap (fun mu : DenseSlopeIndex rationalBusemannSlopes => (mu : ℝ))
          (𝓝[<] lam)) :=
      tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hu⟩)
    refine ⟨u, ht, ?_⟩
    -- Apply the one-sided limit simultaneously at every endpoint on the common event.
    filter_upwards [hB.2.2.2] with ω hω
    intro t x y
    exact (hω.2 lam .minus ((t, x), (t, y))).comp htD
  | plus =>
    obtain ⟨u, _, hu, ht⟩ := Real.exists_seq_rat_strictAnti_tendsto lam
    let uD : ℕ → DenseSlopeIndex rationalBusemannSlopes :=
      fun n => ⟨(u n : ℝ), ⟨u n, rfl⟩⟩
    have htD : Tendsto uD atTop
        (comap (fun mu : DenseSlopeIndex rationalBusemannSlopes => (mu : ℝ))
          (𝓝[>] lam)) :=
      tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall hu⟩)
    refine ⟨u, ht, ?_⟩
    -- Apply the one-sided limit simultaneously at every endpoint on the common event.
    filter_upwards [hB.2.2.2] with ω hω
    intro t x y
    exact (hω.2 lam .plus ((t, x), (t, y))).comp htD

/-- The reconstruction `dense_signed_limit` extends rational spatial laws to
all signed slopes by finite-dimensional convergence and continuous-path
uniqueness. See `runs/KM-PROVE-BUSEMANN-BROWNIAN/plan.md`. -/
theorem signed_spatial_law_of_rational
    (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P W Z B)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hrat : ∀ (t : ℝ) (q : ℚ),
      @IdentDistrib HermiteSobolev.HDual C(ℝ, ℝ) C(ℝ × ℝ, ℝ)
        (HermiteSobolev.completedSigma P) inferInstance inferInstance
        (fun ω => signedSpatialIncrements (B ω) (q : ℝ) .minus t)
        (fun f => brownianSpatialIncrements f (q : ℝ))
        (HermiteSobolev.completedMeasure P) BM)
    (t lam : ℝ) (sig : BusemannSign) :
    @IdentDistrib HermiteSobolev.HDual C(ℝ, ℝ) C(ℝ × ℝ, ℝ)
      (HermiteSobolev.completedSigma P) inferInstance inferInstance
      (fun ω => signedSpatialIncrements (B ω) lam sig t)
      (fun f => brownianSpatialIncrements f lam)
      (HermiteSobolev.completedMeasure P) BM := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P) :=
    ⟨measure_univ (μ := P)⟩
  -- Evaluation generates the signed cocycle sigma field.
  have hpath : Measurable (fun ω => signedSpatialIncrements (B ω) lam sig t) := by
    have hev : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
        (fun b : SignedCocycle => b lam sig) :=
      Measurable.of_comap_le (le_iSup_of_le lam (le_iSup_of_le sig le_rfl))
    let Q : C(ℝ × ℝ, (ℝ × ℝ) × (ℝ × ℝ)) :=
      ⟨fun p => ((t, p.1), (t, p.2)), by fun_prop⟩
    exact (ContinuousMap.continuous_precomp Q).measurable.comp (hev.comp hB.1)
  have hbrown (r : ℝ) : AEMeasurable (fun f => brownianSpatialIncrements f r) BM := by
    apply PathLaws.aemeasurable_continuousMap_of_eval
    intro p
    change AEMeasurable (fun f : C(ℝ, ℝ) => f p.2 - f p.1 + r * (p.2 - p.1)) BM
    exact (((ContinuousMap.measurable_eval p.2).sub (ContinuousMap.measurable_eval p.1)).add measurable_const).aemeasurable
  obtain ⟨u, hu, hlim⟩ := signed_spatial_rational_approximation P W Z B hB lam sig
  -- Finite evaluations converge almost surely on both probability spaces.
  apply PathLaws.identDistrib_continuous_of_fin_eval hpath.aemeasurable (hbrown lam)
  intro n x
  let X : ℕ → HermiteSobolev.HDual → (Fin n → ℝ) :=
    fun k ω i => signedSpatialIncrements (B ω) (u k : ℝ) .minus t (x i)
  let Y : ℕ → C(ℝ, ℝ) → (Fin n → ℝ) :=
    fun k f i => brownianSpatialIncrements f (u k : ℝ) (x i)
  let Xlim : HermiteSobolev.HDual → (Fin n → ℝ) :=
    fun ω i => signedSpatialIncrements (B ω) lam sig t (x i)
  let Ylim : C(ℝ, ℝ) → (Fin n → ℝ) :=
    fun f i => brownianSpatialIncrements f lam (x i)
  have heval : Measurable (fun f : C(ℝ × ℝ, ℝ) => fun i => f (x i)) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval (x i)
  have hlaw (k : ℕ) : IdentDistrib (X k) (Y k) (HermiteSobolev.completedMeasure P) BM :=
    (hrat t (u k)).comp heval
  have hx : AEMeasurable Xlim (HermiteSobolev.completedMeasure P) :=
    heval.comp_aemeasurable hpath.aemeasurable
  have hy : AEMeasurable Ylim BM := heval.comp_aemeasurable (hbrown lam)
  have hcx : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
      Tendsto (fun k => X k ω) atTop (𝓝 (Xlim ω)) := by
    filter_upwards [hlim] with ω hω
    exact tendsto_pi_nhds.mpr fun i => hω t (x i).1 (x i).2
  have hcy : ∀ᵐ f ∂BM, Tendsto (fun k => Y k f) atTop (𝓝 (Ylim f)) := by
    filter_upwards with f
    apply tendsto_pi_nhds.mpr
    intro i
    change Tendsto (fun k => f (x i).2 - f (x i).1 + (u k : ℝ) *
      ((x i).2 - (x i).1)) atTop
      (𝓝 (f (x i).2 - f (x i).1 + lam * ((x i).2 - (x i).1)))
    exact tendsto_const_nhds.add (hu.mul tendsto_const_nhds)
  have hdx := tendstoInDistribution_of_ae_tendsto (fun k => (hlaw k).aemeasurable_fst) hx hcx
  have hdy := tendstoInDistribution_of_ae_tendsto (fun k => (hlaw k).aemeasurable_snd) hy hcy
  -- Identical finite laws have a unique weak limit.
  have hdy' : TendstoInDistribution X atTop Ylim
      (fun _ => HermiteSobolev.completedMeasure P) BM := by
    refine ⟨fun k => (hlaw k).aemeasurable_fst, hy, ?_⟩
    have heq : (fun k => (⟨(HermiteSobolev.completedMeasure P).map (X k),
        inferInstance⟩ : ProbabilityMeasure (Fin n → ℝ))) =
        (fun k => (⟨BM.map (Y k), inferInstance⟩ : ProbabilityMeasure (Fin n → ℝ))) := by
      funext k
      exact Subtype.ext (hlaw k).map_eq
    rw [heq]
    exact hdy.tendsto
  exact ⟨hx, hy, tendstoInDistribution_unique X hdx hdy'⟩

end KPZErgodicity

end
