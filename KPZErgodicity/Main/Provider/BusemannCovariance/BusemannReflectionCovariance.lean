module

public import KPZErgodicity.Frozen.Main.GreenReconstruction.IsOriginalNoiseBusemann
public import KPZErgodicity.Frozen.Main.BusemannCovariance.SignedCocycleReflection
public import HermiteSobolev.Symmetry.DualActions
public import HermiteSobolev.Symmetry.NoiseCovariance
public import GreensCDRP.Symmetry.Provider.RnReflection
public import Mathlib.Topology.DenseEmbedding
public import Mathlib.Topology.Instances.Real.Lemmas

/-! Spatial reflection of the CDRP reconstruction (`thm:bcov`, `cor:what->w`, `Buscont`). -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

private theorem dense_green_ratio_reflection
    {z₁ z₂ : GreensCDRP.NormalizedGreenFunction} {lam : ℚ}
    {b₁ b₂ : ContinuousCocycle}
    (hgreen : ∀ (r z t x : ℝ) (h : r < t),
      AppendixC.green z₂ r (-z) t (-x) h = AppendixC.green z₁ r z t x h)
    (h₁ : is_dense_green_ratio_limit z₁ lam b₁)
    (h₂ : is_dense_green_ratio_limit z₂ (-lam) b₂) :
    ∀ q : (ℝ × ℝ) × (ℝ × ℝ),
      b₁ q = b₂ ((q.1.1, -q.1.2), (q.2.1, -q.2.2)) := by
  -- Reflection identifies the two rational-endpoint Green-ratio sequences.
  have hrat (q : (ℚ × ℚ) × (ℚ × ℚ)) :
      b₁ (rationalCocycleEndpoint q) =
        b₂ (((q.1.1 : ℝ), -(q.1.2 : ℝ)), ((q.2.1 : ℝ), -(q.2.2 : ℝ))) := by
    let qR : (ℚ × ℚ) × (ℚ × ℚ) := ((q.1.1, -q.1.2), (q.2.1, -q.2.2))
    obtain ⟨v₁, hv₁, ht₁⟩ := h₁ q
    obtain ⟨v₂, hv₂, ht₂⟩ := h₂ qR
    have heq : v₁ =ᶠ[atTop] v₂ := by
      filter_upwards [hv₁, hv₂] with n hn₁ hn₂
      obtain ⟨hs₁, ht₁, _, heq₁⟩ := hn₁
      obtain ⟨hs₂, ht₂, _, heq₂⟩ := hn₂
      dsimp only [qR] at heq₂
      simp only [Rat.cast_neg, neg_mul] at heq₂
      rw [hgreen _ _ _ _ ht₂, hgreen _ _ _ _ hs₂] at heq₂
      exact heq₁.trans heq₂.symm
    -- Limit uniqueness and the injectivity of exp recover the cocycle values.
    have hlim := Real.exp_injective (tendsto_nhds_unique (ht₁.congr' heq) ht₂)
    simpa only [rationalCocycleEndpoint, qR, Rat.cast_neg] using hlim
  -- Continuity extends equality from the product of the four rational grids.
  have hdense : DenseRange rationalCocycleEndpoint :=
    (Rat.denseRange_cast.prodMap Rat.denseRange_cast).prodMap
      (Rat.denseRange_cast.prodMap Rat.denseRange_cast)
  have hc : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      b₂ ((q.1.1, -q.1.2), (q.2.1, -q.2.2))) := b₂.continuous.comp (by fun_prop)
  have heq := hdense.equalizer b₁.continuous hc (funext hrat)
  exact fun q => congrFun heq q

private theorem signed_limit_reflection
    {b₁ b₂ : SignedCocycle}
    (hrat : ∀ (lam : ℚ) (q : (ℝ × ℝ) × (ℝ × ℝ)),
      b₁ (lam : ℝ) .minus q =
        b₂ (-(lam : ℝ)) .minus ((q.1.1, -q.1.2), (q.2.1, -q.2.2)))
    (h₁ : ∀ (lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ)),
      dense_signed_limit rationalBusemannSlopes (fun mu => b₁ mu.1 .minus)
        lam sig q (b₁ lam sig q))
    (h₂ : ∀ (lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ)),
      dense_signed_limit rationalBusemannSlopes (fun mu => b₂ mu.1 .minus)
        lam sig q (b₂ lam sig q)) :
    ∀ (lam : ℝ) (sig : BusemannSign) (q : (ℝ × ℝ) × (ℝ × ℝ)),
      signedCocycleReflection b₂ lam sig q = b₁ lam sig q := by
  intro lam sig q
  -- Negate the same rational sequence, which reverses its side of approach.
  cases sig with
  | minus =>
    obtain ⟨u, _, hu, ht⟩ := Real.exists_seq_rat_strictMono_tendsto lam
    let uD : ℕ → DenseSlopeIndex rationalBusemannSlopes :=
      fun n => ⟨(u n : ℝ), ⟨u n, rfl⟩⟩
    let vD : ℕ → DenseSlopeIndex rationalBusemannSlopes :=
      fun n => ⟨((-u n : ℚ) : ℝ), ⟨-u n, rfl⟩⟩
    have htD : Tendsto uD atTop
        (comap (fun mu : DenseSlopeIndex rationalBusemannSlopes => (mu : ℝ))
          (𝓝[<] lam)) :=
      tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
        ⟨ht, Eventually.of_forall hu⟩)
    have hv : Tendsto (fun n => ((-u n : ℚ) : ℝ)) atTop (𝓝 (-lam)) := by
      simpa only [Rat.cast_neg] using ht.neg
    have hvD : Tendsto vD atTop
        (comap (fun mu : DenseSlopeIndex rationalBusemannSlopes => (mu : ℝ))
          (𝓝[>] (-lam))) :=
      tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
        ⟨hv, Eventually.of_forall (fun n => by
          change -lam < ((-u n : ℚ) : ℝ)
          simpa only [Rat.cast_neg] using neg_lt_neg (hu n))⟩)
    have hlim₁ := (h₁ lam .minus q).comp htD
    have hlim₂ := (h₂ (-lam) .plus ((q.1.1, -q.1.2), (q.2.1, -q.2.2))).comp hvD
    have heq : (fun n => b₁ (uD n).1 .minus q) =ᶠ[atTop]
        (fun n => b₂ (vD n).1 .minus ((q.1.1, -q.1.2), (q.2.1, -q.2.2))) := by
      exact Eventually.of_forall (fun n => by
        simpa only [uD, vD, Rat.cast_neg] using hrat (u n) q)
    exact (tendsto_nhds_unique (hlim₁.congr' heq) hlim₂).symm
  | plus =>
    obtain ⟨u, _, hu, ht⟩ := Real.exists_seq_rat_strictAnti_tendsto lam
    let uD : ℕ → DenseSlopeIndex rationalBusemannSlopes :=
      fun n => ⟨(u n : ℝ), ⟨u n, rfl⟩⟩
    let vD : ℕ → DenseSlopeIndex rationalBusemannSlopes :=
      fun n => ⟨((-u n : ℚ) : ℝ), ⟨-u n, rfl⟩⟩
    have htD : Tendsto uD atTop
        (comap (fun mu : DenseSlopeIndex rationalBusemannSlopes => (mu : ℝ))
          (𝓝[>] lam)) :=
      tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
        ⟨ht, Eventually.of_forall hu⟩)
    have hv : Tendsto (fun n => ((-u n : ℚ) : ℝ)) atTop (𝓝 (-lam)) := by
      simpa only [Rat.cast_neg] using ht.neg
    have hvD : Tendsto vD atTop
        (comap (fun mu : DenseSlopeIndex rationalBusemannSlopes => (mu : ℝ))
          (𝓝[<] (-lam))) :=
      tendsto_comap_iff.mpr (tendsto_nhdsWithin_iff.mpr
        ⟨hv, Eventually.of_forall (fun n => by
          change ((-u n : ℚ) : ℝ) < -lam
          simpa only [Rat.cast_neg] using neg_lt_neg (hu n))⟩)
    have hlim₁ := (h₁ lam .plus q).comp htD
    have hlim₂ := (h₂ (-lam) .minus ((q.1.1, -q.1.2), (q.2.1, -q.2.2))).comp hvD
    have heq : (fun n => b₁ (uD n).1 .minus q) =ᶠ[atTop]
        (fun n => b₂ (vD n).1 .minus ((q.1.1, -q.1.2), (q.2.1, -q.2.2))) := by
      exact Eventually.of_forall (fun n => by
        simpa only [uD, vD, Rat.cast_neg] using hrat (u n) q)
    exact (tendsto_nhds_unique (hlim₁.congr' heq) hlim₂).symm

/-- The original-noise CDRP signed Busemann cocycle transforms under spatial
reflection on one full-measure event (`thm:bcov`, `cor:what->w`, `Buscont`). -/
theorem busemann_reflection_covariance_provider
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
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
      HermiteSobolev.completedMeasure P.1 E = 1 ∧
      ∀ (s x t y lam : ℝ) (sig : BusemannSign) (ω : HermiteSobolev.HDual), ω ∈ E →
        signedCocycleReflection (B (HermiteSobolev.dualSymmetry R .spaceReflection ω))
          lam sig ((s,x),(t,y)) = B ω lam sig ((s,x),(t,y)) := by
  -- Canonical dual automorphisms preserve the supplied noise law.
  let : IsProbabilityMeasure P.1 := P.property.1
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have hcoe (q : HermiteSobolev.Symmetry) :
      (G q : HermiteSobolev.HDual → HermiteSobolev.HDual) =
        HermiteSobolev.dualSymmetry R q :=
    congrArg (fun T : HermiteSobolev.HDual →L[ℝ] HermiteSobolev.HDual =>
      (T : HermiteSobolev.HDual → HermiteSobolev.HDual)) (hG q)
  have hmp (q : HermiteSobolev.Symmetry) :
      MeasurePreserving (HermiteSobolev.dualSymmetry R q) P.1 P.1 := by
    have hp := HermiteSobolev.generated_dual_group_measurePreserving
      ι U R P G hG _ (Subgroup.subset_closure ⟨q, rfl⟩)
    change MeasurePreserving (G q : HermiteSobolev.HDual → HermiteSobolev.HDual) P.1 P.1 at hp
    rw [hcoe q] at hp
    exact hp
  have hnoise (q : HermiteSobolev.Symmetry) (f : HermiteSobolev.L2) :
      (fun ω => W f (HermiteSobolev.dualSymmetry R q ω)) =ᵐ[P.1]
        W (U.1 (HermiteSobolev.inverseSymmetry q) f) := by
    filter_upwards [HermiteSobolev.white_noise_symmetry
      ι U R P W hW hrecall G hG q f] with ω hω
    change W f ((G q : HermiteSobolev.HDual → HermiteSobolev.HDual) ω) = _ at hω
    rw [hcoe q] at hω
    exact hω
  -- S7 identifies both reflection actions needed by the accepted Green theorem.
  have htime (f g : HermiteSobolev.L2)
      (hg : (g : ℝ × ℝ → ℝ) =ᵐ[volume]
        GreensCDRP.timeReflectionFun (f : ℝ × ℝ → ℝ)) :
      (fun ω => W f (HermiteSobolev.dualSymmetry R .timeReflection ω)) =ᵐ[P.1] W g := by
    have heq : U.1 .timeReflection f = g := Lp.ext ((U.property .timeReflection f).trans hg.symm)
    simpa only [HermiteSobolev.inverseSymmetry, heq] using hnoise .timeReflection f
  have hspace (f g : HermiteSobolev.L2)
      (hg : (g : ℝ × ℝ → ℝ) =ᵐ[volume]
        GreensCDRP.spaceReflectionFun (f : ℝ × ℝ → ℝ)) :
      (fun ω => W f (HermiteSobolev.dualSymmetry R .spaceReflection ω)) =ᵐ[P.1] W g := by
    have heq : U.1 .spaceReflection f = g := Lp.ext ((U.property .spaceReflection f).trans hg.symm)
    simpa only [HermiteSobolev.inverseSymmetry, heq] using hnoise .spaceReflection f
  have hcov := GreensCDRP.Provider.greenFunction_and_normalizedGreen_reflection_covariance
    HermiteSobolev.HDual P.1 W hW Z hZ
    (HermiteSobolev.dualSymmetry R .timeReflection)
    (HermiteSobolev.dualSymmetry R .spaceReflection)
    (hmp .timeReflection) (hmp .spaceReflection) htime hspace
  have hgreen : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∀ (r z t x : ℝ) (h : r < t),
        AppendixC.green (Z (HermiteSobolev.dualSymmetry R .spaceReflection ω))
          r (-z) t (-x) h = AppendixC.green (Z ω) r z t x h := by
    filter_upwards [hcov] with ω hω
    intro r z t x h
    exact (hω.2 r z t x 1 h).2
  -- Intersect simultaneous reconstruction with its reflected pullback on the completion.
  have hmpc := (hmp .spaceReflection).completion_self
  have hrecon := hB.2.2.2
  have hreflected := hmpc.quasiMeasurePreserving.ae hrecon
  have hall : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∀ (s x t y lam : ℝ) (sig : BusemannSign),
        signedCocycleReflection (B (HermiteSobolev.dualSymmetry R .spaceReflection ω))
          lam sig ((s,x),(t,y)) = B ω lam sig ((s,x),(t,y)) := by
    filter_upwards [hgreen, hrecon, hreflected] with ω hg hω hRω
    have hrat (lam : ℚ) (q : (ℝ × ℝ) × (ℝ × ℝ)) :
        B ω (lam : ℝ) .minus q =
          B (HermiteSobolev.dualSymmetry R .spaceReflection ω) (-(lam : ℝ)) .minus
            ((q.1.1, -q.1.2), (q.2.1, -q.2.2)) := by
      exact dense_green_ratio_reflection hg (hω.1 lam)
        (by simpa only [Rat.cast_neg] using hRω.1 (-lam)) q
    intro s x t y lam sig
    exact signed_limit_reflection hrat hω.2 hRω.2 lam sig ((s,x),(t,y))
  -- A measurable null superset of the bad event gives one measurable event for all parameters.
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) :=
    ⟨measure_univ (μ := P.1)⟩
  obtain ⟨N, hN, hmN, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  refine ⟨Nᶜ, hmN.compl, ?_, ?_⟩
  · exact (prob_compl_eq_one_iff hmN).mpr hnull
  · intro s x t y lam sig ω hω
    have hgood : ∀ (s x t y lam : ℝ) (sig : BusemannSign),
        signedCocycleReflection (B (HermiteSobolev.dualSymmetry R .spaceReflection ω))
          lam sig ((s,x),(t,y)) = B ω lam sig ((s,x),(t,y)) := by
      by_contra hbad
      exact hω (hN hbad)
    exact hgood s x t y lam sig

end KPZErgodicity

end
