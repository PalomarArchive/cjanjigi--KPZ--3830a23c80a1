module

public import KPZErgodicity.Main.Busemann.ShiftCommonEvent
public import KPZErgodicity.Main.Shape.GreenShortGapRatio
public import KPZErgodicity.Main.GreenReconstruction.ReconstructionAdditivity

@[expose] public section
namespace KPZErgodicity
open MeasureTheory Filter

/-- shift-event-augment: restrict a completed full event to simultaneous additivity at
both samples and the shifted short-gap ratio tail. This combines
`busemann_shift_common_event`, `original_noise_busemann_additivity` and
`green_short_gap_ratio_eventually_small` as planned in
`runs/KM-PROVE-SHIFT-FINAL/plan.md`. -/
theorem busemann_shift_event_augment
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) (r z : ℝ)
    (E : Set HermiteSobolev.HDual)
    (hE : @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E)
    (hEfull : HermiteSobolev.completedMeasure P.1 E = 1) :
    ∃ E' : Set HermiteSobolev.HDual, E' ⊆ E ∧
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E' ∧
      HermiteSobolev.completedMeasure P.1 E' = 1 ∧
      ∀ ω ∈ E',
        (∀ q ∈ ({ω, HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) ω} : Set _),
          ∀ (lam : ℝ) (sig : BusemannSign) (a x b y c w : ℝ),
            B q lam sig ((a,x),(b,y)) + B q lam sig ((b,y),(c,w)) =
              B q lam sig ((a,x),(c,w))) ∧
        ∀ (d t e y : ℝ) (hdt : d < t) (hte : t < e), e - d < 1 →
          ∀ ε : ℝ, 0 < ε → ∃ δ Rtail : ℝ, 0 < δ ∧
            ∀ (u t' : ℝ) (hdt' : d < t'), |t' - t| < δ → Rtail ≤ |u| →
              GreensCDRP.greenFunction (Z (HermiteSobolev.dualSymmetry R
                (.shift (-r) (-z)) ω)) 1 d u t' y hdt' /
              GreensCDRP.greenFunction (Z (HermiteSobolev.dualSymmetry R
                (.shift (-r) (-z)) ω)) 1 d u e 0 (hdt.trans hte) < ε := by
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  -- The fixed shift preserves the original and completed measures.
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have hcoe : (G (.shift (-r) (-z)) : HermiteSobolev.HDual → HermiteSobolev.HDual) =
      HermiteSobolev.dualSymmetry R (.shift (-r) (-z)) :=
    congrArg (fun T : HermiteSobolev.HDual →L[ℝ] HermiteSobolev.HDual =>
      (T : HermiteSobolev.HDual → HermiteSobolev.HDual)) (hG _)
  have hmp : MeasurePreserving (HermiteSobolev.dualSymmetry R (.shift (-r) (-z))) P.1 P.1 := by
    have hp := HermiteSobolev.generated_dual_group_measurePreserving
      ι U R P G hG _ (Subgroup.subset_closure ⟨.shift (-r) (-z), rfl⟩)
    change MeasurePreserving (G (.shift (-r) (-z)) : HermiteSobolev.HDual → HermiteSobolev.HDual) P.1 P.1 at hp
    rw [hcoe] at hp
    exact hp
  -- Intersect the original additivity event with both shifted events.
  have hadd := original_noise_busemann_additivity P.1 W Z B hB
  have hratio := green_short_gap_ratio_eventually_small P.1 W hW Z hZ
  have hratioc : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, _ := hratio
  have hall := hadd.and ((hmp.completion_self.quasiMeasurePreserving.ae hadd).and
    (hmp.completion_self.quasiMeasurePreserving.ae hratioc))
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  have hEa : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hE).mpr hEfull)
  have hallE := hEa.and hall
  -- A measurable null superset handles predicates that need not be measurable.
  obtain ⟨A, hA, hmA, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hallE)
  refine ⟨Aᶜ, ?_, hmA.compl, (prob_compl_eq_one_iff hmA).mpr hnull, ?_⟩
  · intro ω hω
    exact (not_not.mp (fun hn => hω (hA hn))).1
  · intro ω hω
    have hw := not_not.mp (fun hn => hω (hA hn))
    refine ⟨?_, hw.2.2.2⟩
    intro q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · exact hw.2.1
    · exact hw.2.2.1
end KPZErgodicity
end
