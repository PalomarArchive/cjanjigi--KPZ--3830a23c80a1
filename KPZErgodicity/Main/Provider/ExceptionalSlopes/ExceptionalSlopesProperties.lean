module

public import KPZErgodicity.Main.Provider.ExceptionalSlopes.ExceptionalSlopesUnitEdge
public import KPZErgodicity.Main.Provider.ExceptionalSlopes.ExceptionalIntervalZeroOne
public import KPZErgodicity.Main.Provider.BusemannCovariance.BusemannShearJointLaw
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalEmptyEvent
public import KPZErgodicity.Frozen.Main.ExceptionalSlopes.ExceptionalCountableDenseEvent

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

/-- The common event from `exceptional_slopes_unit_edge_provider` and
`original_busemann_path_event` has countably many exceptional slopes. -/
theorem exceptional_slopes_countable_event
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
      HermiteSobolev.completedMeasure P.1 E = 1 ∧
      ∀ ω ∈ E, (exceptionalSlopes (B ω)).Countable := by
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  obtain ⟨D, hDm, hD, hdetect⟩ :=
    exceptional_slopes_unit_edge_provider ι P W hW hrecall Z hZ B hB
  obtain ⟨S, hSm, hS, hpath⟩ := original_busemann_path_event P.1 W hW Z hZ B hB
  -- Intersect the unit-edge and cross-order events once for all slopes.
  have hd : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ D :=
    (ae_mem_iff_measure_eq hDm.nullMeasurableSet).2 (by simpa using hD)
  have hs : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ S :=
    (ae_mem_iff_measure_eq hSm.nullMeasurableSet).2 (by simpa using hS)
  refine ⟨D ∩ S, hDm.inter hSm, ?_, ?_⟩
  · simpa using (ae_mem_iff_measure_eq (hDm.inter hSm).nullMeasurableSet).1 (hd.and hs)
  · intro ω hω
    let lo : ℝ → ℝ := fun lam => B ω lam .minus ((0, 0), (0, 1))
    let hi : ℝ → ℝ := fun lam => B ω lam .plus ((0, 0), (0, 1))
    -- Cross-order makes the open jump intervals pairwise disjoint.
    have hdis : (exceptionalSlopes (B ω)).PairwiseDisjoint
        (fun lam => Set.Ioo (lo lam) (hi lam)) := by
      intro a ha b hb hab
      apply Set.disjoint_left.mpr
      intro x hxa hxb
      rcases lt_or_gt_of_ne hab with h | h
      · have hc := ((hpath ω hω.2).2.1 0 0 1 a b (by norm_num) h).2.1
        exact (not_lt_of_ge hc) (lt_trans hxb.1 hxa.2)
      · have hc := ((hpath ω hω.2).2.1 0 0 1 b a (by norm_num) h).2.1
        exact (not_lt_of_ge hc) (lt_trans hxa.1 hxb.2)
    -- Every interval is nonempty, so separability gives a countable family.
    apply hdis.countable_of_isOpen (fun _ _ => isOpen_Ioo)
    intro lam hlam
    apply Set.nonempty_Ioo.mpr
    have h := (hdetect ω hω.1).subset hlam
    exact h

/-- Translation of avoidance mass follows from `exceptional_slopes_symmetries_and_fixed_null`,
`exceptional_interval_zero_one_provider`, and `HermiteSobolev.generated_dual_group_measurePreserving`. -/
theorem exceptional_interval_avoid_translate (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (a b c : ℝ) (hab : a < b) :
    HermiteSobolev.completedMeasure P.1 (exceptionalIntervalAvoidEvent B a b) =
    HermiteSobolev.completedMeasure P.1 (exceptionalIntervalAvoidEvent B (a+c) (b+c)) := by
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  -- The canonical dual shear preserves the completed probability measure.
  obtain ⟨G, hG, _⟩ := HermiteSobolev.TestActions.exists_unique_dualAutomorphisms ι U R
  have hp := HermiteSobolev.generated_dual_group_measurePreserving
    ι U R P G hG _ (Subgroup.subset_closure ⟨HermiteSobolev.Symmetry.shear 0 c, rfl⟩)
  have hcoe : (G (.shear 0 c) : HermiteSobolev.HDual → HermiteSobolev.HDual) =
      HermiteSobolev.dualSymmetry R (.shear 0 c) :=
    congrArg (fun T : HermiteSobolev.HDual →L[ℝ] HermiteSobolev.HDual =>
      (T : HermiteSobolev.HDual → HermiteSobolev.HDual)) (hG (.shear 0 c))
  change MeasurePreserving (G (.shear 0 c) : HermiteSobolev.HDual → HermiteSobolev.HDual)
    P.1 P.1 at hp
  rw [hcoe] at hp
  have hmp := hp.completion_self
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  -- Use a single full covariance event for this fixed shear.
  obtain ⟨E, hE, hmass, hcov⟩ := (exceptional_slopes_symmetries_and_fixed_null ι U R P W hW hrecall Z hZ B hB).1 0 0 c
  have hae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E :=
    (ae_mem_iff_measure_eq hE.nullMeasurableSet).2 (by simpa using hmass)
  have hmeas := (exceptional_interval_zero_one_provider ι P W hW hrecall Z hZ B hB (a+c) (b+c) (by linarith)).1
  -- Subtracting c from each slope shifts the target interval by plus c.
  have heq : exceptionalIntervalAvoidEvent B a b =ᵐ[HermiteSobolev.completedMeasure P.1]
      (HermiteSobolev.dualSymmetry R (.shear 0 c)) ⁻¹' exceptionalIntervalAvoidEvent B (a+c) (b+c) := by
    filter_upwards [hae] with ω hω
    have hc := (hcov ω hω).2.1
    simp only [Set.mem_preimage, exceptionalIntervalAvoidEvent, Set.mem_ofPred_eq]
    apply propext
    rw [hc]
    simp only [Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff, Set.mem_Icc, Set.mem_image]
    constructor
    · intro h x ⟨⟨hax, hxb⟩, hx⟩
      exact h (x-c) ⟨⟨by linarith, by linarith⟩, x, hx, rfl⟩
    · intro h x ⟨⟨hax, hxb⟩, y, hy, hyx⟩
      apply h y
      exact ⟨⟨by linarith, by linarith⟩, hy⟩
  -- Transfer the event along the completed-measure-preserving action.
  calc
    _ = HermiteSobolev.completedMeasure P.1 ((HermiteSobolev.dualSymmetry R (.shear 0 c)) ⁻¹' exceptionalIntervalAvoidEvent B (a+c) (b+c)) := measure_congr heq
    _ = _ := hmp.measure_preimage hmeas.nullMeasurableSet

/-- The classification follows from `exceptional_slopes_symmetries_and_fixed_null`,
`exceptional_slopes_countable_event`, `exceptional_interval_avoid_translate`, and
`exceptional_interval_zero_one_provider`. -/
theorem exceptional_slopes_properties_provider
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
    (∀ t x c : ℝ, ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
        exceptionalSlopes (B ω) =
          exceptionalSlopes (B (HermiteSobolev.dualSymmetry R (.shift t x) ω)) ∧
        exceptionalSlopes (B ω) = (fun lam : ℝ => lam - c) ''
          exceptionalSlopes (B (HermiteSobolev.dualSymmetry R (.shear t c) ω)) ∧
        exceptionalSlopes (B ω) = (fun lam : ℝ => -lam) ''
          exceptionalSlopes (B (HermiteSobolev.dualSymmetry R .spaceReflection ω))) ∧
    (∀ lam : ℝ,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) (exceptionalSlopeEvent B lam) ∧
      HermiteSobolev.completedMeasure P.1 (exceptionalSlopeEvent B lam) = 0) ∧
    (HermiteSobolev.completedMeasure P.1 (exceptionalEmptyEvent B) = 1 ∨
      HermiteSobolev.completedMeasure P.1 (exceptionalCountableDenseEvent B) = 1) :=
by
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let μ := HermiteSobolev.completedMeasure P.1
  let : IsProbabilityMeasure μ := ⟨measure_univ (μ := P.1)⟩
  let : μ.IsComplete := by change P.1.completion.IsComplete; infer_instance
  have hsym := exceptional_slopes_symmetries_and_fixed_null ι U R P W hW hrecall Z hZ B hB
  refine ⟨hsym.1, hsym.2, ?_⟩
  -- A full almost-everywhere event has full mass under the completed measure.
  have full_of_ae (A : Set HermiteSobolev.HDual) (h : ∀ᵐ ω ∂μ, ω ∈ A) : μ A = 1 := by
    have hn : μ Aᶜ = 0 := ae_iff.mp h
    have hm : MeasurableSet A := by simpa using (measurableSet_of_null hn).compl
    simpa using (ae_mem_iff_measure_eq hm.nullMeasurableSet).1 h
  by_cases havoid : ∃ p q : ℚ, (p : ℝ) < q ∧
      μ (exceptionalIntervalAvoidEvent B p q) = 1
  · left
    obtain ⟨p, q, hpq, hp⟩ := havoid
    -- Every rational translate of this one full avoidance event is full.
    have htrans (r : ℚ) : ∀ᵐ ω ∂μ,
        ω ∈ exceptionalIntervalAvoidEvent B ((p : ℝ) + r) ((q : ℝ) + r) := by
      have hm := (exceptional_interval_zero_one_provider ι P W hW hrecall Z hZ B hB
        ((p : ℝ) + r) ((q : ℝ) + r) (by linarith)).1
      have he := exceptional_interval_avoid_translate ι U R P W hW hrecall Z hZ B hB p q r hpq
      apply (ae_mem_iff_measure_eq hm.nullMeasurableSet).2
      simpa [μ, ← he] using hp
    have hall := ae_all_iff.mpr htrans
    apply full_of_ae
    filter_upwards [hall] with ω hω
    change exceptionalSlopes (B ω) = ∅
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    -- A rational shift places x inside the translated interval.
    obtain ⟨r, hr₁, hr₂⟩ := exists_rat_btwn (show x - (q : ℝ) < x - (p : ℝ) by linarith)
    have hav := hω r
    change Set.Icc ((p : ℝ) + r) ((q : ℝ) + r) ∩ exceptionalSlopes (B ω) = ∅ at hav
    have : x ∈ Set.Icc ((p : ℝ) + r) ((q : ℝ) + r) ∩ exceptionalSlopes (B ω) :=
      ⟨⟨by linarith, by linarith⟩, hx⟩
    rw [hav] at this
    exact this
  · right
    obtain ⟨C, hCm, hC, hc⟩ := exceptional_slopes_countable_event ι P W hW hrecall Z hZ B hB
    have hcae : ∀ᵐ ω ∂μ, ω ∈ C :=
      (ae_mem_iff_measure_eq hCm.nullMeasurableSet).2 (by simpa [μ] using hC)
    -- Zero-one and the failure of the first branch force every rational interval to be hit.
    have hhit (p q : ℚ) : ∀ᵐ ω ∂μ, (p : ℝ) < q →
        (Set.Icc (p : ℝ) q ∩ exceptionalSlopes (B ω)).Nonempty := by
      by_cases hpq : (p : ℝ) < q
      · have hz := exceptional_interval_zero_one_provider ι P W hW hrecall Z hZ B hB p q hpq
        have hzero : μ (exceptionalIntervalAvoidEvent B p q) = 0 := by
          have h01 : μ (exceptionalIntervalAvoidEvent B p q) = 0 ∨
              μ (exceptionalIntervalAvoidEvent B p q) = 1 := by
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hz.2
          exact h01.resolve_right (fun h => havoid ⟨p, q, hpq, h⟩)
        have hae : ∀ᵐ ω ∂μ, ω ∉ exceptionalIntervalAvoidEvent B p q := ae_iff.mpr (by simpa using hzero)
        filter_upwards [hae] with ω hω _
        change ¬ (Set.Icc (p : ℝ) q ∩ exceptionalSlopes (B ω) = ∅) at hω
        exact Set.nonempty_iff_ne_empty.mpr hω
      · exact Filter.Eventually.of_forall (fun _ h => (hpq h).elim)
    have hall : ∀ᵐ ω ∂μ, ∀ p q : ℚ, (p : ℝ) < q →
        (Set.Icc (p : ℝ) q ∩ exceptionalSlopes (B ω)).Nonempty :=
      ae_all_iff.mpr (fun p => ae_all_iff.mpr (hhit p))
    apply full_of_ae
    filter_upwards [hcae, hall] with ω hω hh
    change (exceptionalSlopes (B ω)).Countable ∧ Dense (exceptionalSlopes (B ω))
    refine ⟨hc ω hω, dense_of_exists_between ?_⟩
    intro a b hab
    -- Two rational endpoints fit strictly inside any nonempty open interval.
    obtain ⟨p, hap, hpb⟩ := exists_rat_btwn hab
    obtain ⟨q, hpq, hqb⟩ := exists_rat_btwn hpb
    obtain ⟨x, hx, hxs⟩ := hh p q hpq
    exact ⟨x, hxs, lt_of_lt_of_le hap hx.1, lt_of_le_of_lt hx.2 hqb⟩

end KPZErgodicity
end
