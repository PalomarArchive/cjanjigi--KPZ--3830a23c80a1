module

public import KPZErgodicity.Main.Provider.ExceptionalSlopes.ExceptionalSlopesUnitEdge
public import KPZErgodicity.Main.ExceptionalSlopes.RationalJumpCriterion
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalIntervalHitEvent

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

-- Fixed coordinates are measurable in the supremum defining the cocycle sigma algebra.
private theorem measurable_signed_eval (lam : ℝ) (sig : BusemannSign)
    (q : (ℝ × ℝ) × (ℝ × ℝ)) :
    @Measurable _ _ signedCocycleSigma _ (fun b : SignedCocycle => b lam sig q) := by
  have hev : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
      (fun b : SignedCocycle => b lam sig) :=
    Measurable.of_comap_le (le_iSup_of_le lam (le_iSup_of_le sig le_rfl))
  exact (ContinuousMap.measurable_eval q).comp hev

-- The rational test is a countable union of intersections of unions of coordinate inequalities.
private theorem measurable_rational_test (P : Measure HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : @Measurable _ _ (HermiteSobolev.completedSigma P) signedCocycleSigma B)
    (kappa mu : ℝ) :
    @MeasurableSet _ (HermiteSobolev.completedSigma P)
      {ω | rational_busemann_jump_test (B ω) kappa mu} := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  simp only [rational_busemann_jump_test, Set.ofPred_exists, Set.ofPred_forall]
  apply MeasurableSet.iUnion
  intro ell
  apply MeasurableSet.iInter
  intro m
  apply MeasurableSet.iUnion
  intro p
  apply MeasurableSet.iUnion
  intro q
  have hm : Measurable (fun ω => B ω (q : ℝ) .minus ((0,0),(0,1)) -
      B ω (p : ℝ) .plus ((0,0),(0,1))) :=
    ((measurable_signed_eval q .minus _).comp hB).sub
      ((measurable_signed_eval p .plus _).comp hB)
  by_cases h : kappa - 1 / (m : ℝ) < (p : ℝ) ∧ p < q ∧
      (q : ℝ) < mu + 1 / (m : ℝ) ∧ (q : ℝ) - (p : ℝ) < 1 / (m : ℝ)
  · simpa only [h.1, h.2.1, h.2.2.1, h.2.2.2, true_and] using
      (measurableSet_lt measurable_const hm)
  · have : ∀ ω, ¬ (kappa - 1 / (m : ℝ) < (p : ℝ) ∧ p < q ∧
        (q : ℝ) < mu + 1 / (m : ℝ) ∧ (q : ℝ) - (p : ℝ) < 1 / (m : ℝ) ∧
        1 / (ell : ℝ) < B ω (q : ℝ) .minus ((0,0),(0,1)) -
          B ω (p : ℝ) .plus ((0,0),(0,1))) := fun _ hh => h ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1⟩
    simp only [this, Set.ofPred_false]
    exact MeasurableSet.empty

/-- The interval test follows from `exceptional_slopes_unit_edge_provider`,
`original_busemann_path_event`, and `rational_busemann_jump_test_iff_unit_edge_hit`. -/
theorem exceptional_interval_rational_jump_test_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B) :
    (∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      ∀ kappa mu : ℝ, kappa < mu →
        (ω ∈ exceptionalIntervalHitEvent B kappa mu ↔
          rational_busemann_jump_test (B ω) kappa mu)) ∧
    ∀ kappa mu : ℝ, kappa < mu →
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1)
        (exceptionalIntervalHitEvent B kappa mu) := by
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  -- Combine the two simultaneous completed-measurable full events.
  obtain ⟨D, hDm, hD, hdetect⟩ :=
    exceptional_slopes_unit_edge_provider ι P W hW hrecall Z hZ B hB
  obtain ⟨S, hSm, hS, hpath⟩ := original_busemann_path_event P.1 W hW Z hZ B hB
  have hd : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ D :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hDm).mpr hD)
  have hs : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ S :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hSm).mpr hS)
  have hfull : HermiteSobolev.completedMeasure P.1 (D ∩ S) = 1 :=
    (prob_compl_eq_zero_iff (hDm.inter hSm)).mp (ae_iff.mp (hd.and hs))
  have hequiv : ∀ ω ∈ D ∩ S, ∀ kappa mu : ℝ, kappa < mu →
      (ω ∈ exceptionalIntervalHitEvent B kappa mu ↔
        rational_busemann_jump_test (B ω) kappa mu) := by
    intro ω hω kappa mu hkm
    -- Instantiate cross-order, same-slope order, and both one-sided limits on the unit edge.
    have ho := (hpath ω hω.2).2.1
    have hc (a c : ℝ) (hac : a < c) :
        B ω a .plus ((0,0),(0,1)) ≤ B ω c .minus ((0,0),(0,1)) :=
      (ho 0 0 1 a c (by norm_num) hac).2.1
    have hsign (a : ℝ) : B ω a .minus ((0,0),(0,1)) ≤
        B ω a .plus ((0,0),(0,1)) :=
      (ho 0 0 1 a (a+1) (by norm_num) (by linarith)).1
    have hl (a : ℝ) := ((hpath ω hω.2).2.2.2.1 0 0 0 1 a .plus).1
    have hr (a : ℝ) := ((hpath ω hω.2).2.2.2.1 0 0 0 1 a .minus).2
    have hcrit := rational_busemann_jump_test_iff_unit_edge_hit
      (B ω) kappa mu hkm.le hc hsign hl hr
    -- Transfer the unit-edge hit to the exceptional-slope hit, including endpoints.
    change (Set.Icc kappa mu ∩ exceptionalSlopes (B ω)).Nonempty ↔ _
    rw [hdetect ω hω.1]
    exact hcrit.symm
  refine ⟨⟨D ∩ S, hDm.inter hSm, hfull, hequiv⟩, ?_⟩
  intro kappa mu hkm
  -- Completeness makes the disagreement inside the null complement measurable.
  have ht := measurable_rational_test P.1 B hB.1 kappa mu
  have hn : HermiteSobolev.completedMeasure P.1 (D ∩ S)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (hDm.inter hSm)).mpr hfull
  let : (HermiteSobolev.completedMeasure P.1).IsComplete := Measure.completion.isComplete P.1
  have hdif : MeasurableSet ((exceptionalIntervalHitEvent B kappa mu) \ (D ∩ S)) :=
    measurableSet_of_null (measure_mono_null (fun _ hx => hx.2) hn)
  have heq : exceptionalIntervalHitEvent B kappa mu ∩ (D ∩ S) =
      {ω | rational_busemann_jump_test (B ω) kappa mu} ∩ (D ∩ S) := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h, hw⟩ => ⟨(hequiv ω hw kappa mu hkm).mp h, hw⟩,
      fun ⟨h, hw⟩ => ⟨(hequiv ω hw kappa mu hkm).mpr h, hw⟩⟩
  have : exceptionalIntervalHitEvent B kappa mu =
      (exceptionalIntervalHitEvent B kappa mu ∩ (D ∩ S)) ∪
        (exceptionalIntervalHitEvent B kappa mu \ (D ∩ S)) := by
    exact (Set.inter_union_sdiff _ _).symm
  rw [this, heq]
  exact (ht.inter (hDm.inter hSm)).union hdif

end KPZErgodicity
end
