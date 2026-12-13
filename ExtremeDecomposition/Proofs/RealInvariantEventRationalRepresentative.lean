module

public import ExtremeDecomposition.Proofs.RealInvariantEventPastTail
public import ExtremeDecomposition.Proofs.RealPastTailRationalReduction
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RationalTimeInvariantTailField

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

private theorem rational_tail_shift_preimage {E : Type*} [MeasurableSpace E]
    (q : ℚ) (B : Set (ProcessPath (fun _ : ℚ => E)))
    (hB : MeasurableSet[rationalTimeTailField E] B) :
    MeasurableSet[rationalTimeTailField E] (rationalTimeShift q ⁻¹' B) := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro s
  have hfield : (pastLE (fun _ : ℚ => E) (s - q)).comap (rationalTimeShift q) ≤
      pastLE (fun _ : ℚ => E) s := by
    change (⨆ t : Set.Iic (s - q), MeasurableSpace.comap
      (processCoordinate (E := fun _ : ℚ => E) t.val) inferInstance).comap
        (rationalTimeShift q) ≤ _
    rw [MeasurableSpace.comap_iSup]
    apply iSup_le
    intro t
    rw [MeasurableSpace.comap_comp]
    have ht : t.val + q ≤ s := le_sub_iff_add_le.mp t.property
    exact le_iSup_of_le (⟨t.val + q, ht⟩ : Set.Iic s) le_rfl
  exact hfield _ ((MeasurableSpace.measurableSet_iInf.mp hB (s - q)).preimage
    (show Measurable[(pastLE (fun _ : ℚ => E) (s - q)).comap
      (rationalTimeShift q), pastLE (fun _ : ℚ => E) (s - q)]
        (rationalTimeShift q) from measurable_iff_comap_le.mpr le_rfl))

/-- Dynkin Theorem 12.1, DY-A2: a real-flow event invariant almost surely has an
almost surely equal representative in the literal rational invariant past tail. -/
theorem realTime_aeInvariant_has_rationalInvariantTail_representative
    {E : Type*} [MeasurableSpace E] (p : ℝ≥0 → MarkovKernel E)
    (P : realTimeStationaryMarkovLaws p)
    (A : Set (ProcessPath (fun _ : ℝ => E)))
    (hA : IsAEInvariantRealFlowEvent realTimeShift P.val A) :
    ∃ B : Set (ProcessPath (fun _ : ℚ => E)),
      MeasurableSet[rationalTimeInvariantTailField E] B ∧
        ∀ᵐ ω ∂(P.val : Measure _), ω ∈ A ↔ rationalSkeleton ω ∈ B := by
  classical
  -- Reduce first to the real past tail and then to the literal rational past tail.
  obtain ⟨C, hC, hAC⟩ := realTime_aeInvariant_has_pastTail_representative p P A hA
  obtain ⟨D, hD, hCD⟩ := realTime_pastTail_has_rational_representative
    p P.val P.property.1 C hC
  have hAD : ∀ᵐ ω ∂(P.val : Measure _), ω ∈ A ↔ rationalSkeleton ω ∈ D := by
    filter_upwards [hAC, hCD] with ω hω1 hω2
    exact hω1.trans hω2
  -- Stationarity transports the agreement to every rational shift.
  have hshift (q : ℚ) : ∀ᵐ ω ∂(P.val : Measure _),
      rationalTimeShift q (rationalSkeleton ω) ∈ D ↔ rationalSkeleton ω ∈ D := by
    have htrans := (P.property.2 (q : ℝ)).quasiMeasurePreserving.ae hAD
    filter_upwards [hAD, htrans, hA.2 (q : ℝ)] with ω hω hωt hinv
    have hequiv : rationalSkeleton (realTimeShift (q : ℝ) ω) =
        rationalTimeShift q (rationalSkeleton ω) := by
      funext s
      change ω ((s : ℝ) + (q : ℝ)) = ω ((s + q : ℚ) : ℝ)
      rw [Rat.cast_add]
    rw [hequiv] at hωt
    exact hωt.symm.trans (hinv.symm.trans hω)
  -- Countable saturation stays in the past tail and is literally invariant.
  let B := ⋃ q : ℚ, rationalTimeShift q ⁻¹' D
  have hB : MeasurableSet[rationalTimeTailField E] B :=
    MeasurableSet.iUnion fun q => rational_tail_shift_preimage q D hD
  have hBinv (q : ℚ) : rationalTimeShift q ⁻¹' B = B := by
    ext ω
    simp only [B, mem_preimage, mem_iUnion]
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨r + q, ?_⟩
      have heq : rationalTimeShift (r + q) ω =
          rationalTimeShift r (rationalTimeShift q ω) := by
        funext s
        exact congrArg ω (add_assoc s r q).symm
      rw [heq]
      exact hr
    · rintro ⟨r, hr⟩
      refine ⟨r - q, ?_⟩
      have heq : rationalTimeShift (r - q) (rationalTimeShift q ω) =
          rationalTimeShift r ω := by
        funext s
        change ω ((s + (r - q)) + q) = ω (s + r)
        congr 1
        ring
      rw [heq]
      exact hr
  refine ⟨B, MeasurableSpace.measurableSet_iInf.mpr (fun q => ⟨hB, hBinv q⟩), ?_⟩
  -- On one conull set all rational translates agree with the original event.
  filter_upwards [hAD, ae_all_iff.mpr hshift] with ω hω hωshift
  simp only [B, mem_iUnion, mem_preimage]
  rw [hω]
  constructor
  · intro h
    exact ⟨0, (hωshift 0).mpr h⟩
  · rintro ⟨q, hq⟩
    exact (hωshift q).mp hq

end ExtremeDecomposition

end
