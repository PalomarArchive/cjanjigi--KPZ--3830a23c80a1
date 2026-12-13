module

public import KPZHorizon.HorizonJumps.EdgeLimits
public import KPZHorizon.HorizonAux
public import PathLaws.Monotone.MeasurableJumpSet

@[expose] public section

open MeasureTheory Set Topology

namespace KPZHorizon

private abbrev FullHorizon := ↥horizon_full_event

-- On the full event, ordered edges are monotone càdlàg paths.
private def edge (x y : ℝ) (hxy : x ≤ y) (F : FullHorizon) :
    PathLaws.Monotone.MonotoneCadlagPath :=
  ⟨horizonEdgePath F.1 x y, horizon_edge_monotone F.1 F.2 hxy⟩

private theorem measurable_edge (x y : ℝ) (hxy : x ≤ y) :
    Measurable (edge x y hxy) := by
  apply Measurable.subtype_mk
  apply (PathLaws.Cadlag.measurable_iff_eval_provider _).mpr
  intro t
  exact (((ContinuousMap.measurable_eval y).comp
    (PathLaws.Cadlag.measurable_eval_provider t)).sub
    ((ContinuousMap.measurable_eval x).comp
      (PathLaws.Cadlag.measurable_eval_provider t))).comp measurable_subtype_coe

private def unitEdge : FullHorizon → PathLaws.Monotone.MonotoneCadlagPath :=
  edge 0 1 zero_le_one

private theorem measurable_unitEdge : Measurable unitEdge :=
  measurable_edge 0 1 zero_le_one

private def rationalComparison (x y : ℚ) : Set FullHorizon :=
  {F | x < y →
    PathLaws.Monotone.jumpSet (horizonEdgePath F.1 x y) = horizonJumpSet F.1}

-- Each ordered rational edge is compared with the same canonical unit edge.
private theorem measurableSet_rationalComparison (x y : ℚ) :
    MeasurableSet (rationalComparison x y) := by
  by_cases hxy : x < y
  · have hle : (x : ℝ) ≤ (y : ℝ) := by exact_mod_cast hxy.le
    let pair : FullHorizon →
        PathLaws.Monotone.MonotoneCadlagPath × PathLaws.Monotone.MonotoneCadlagPath :=
      fun F => (edge x y hle F, unitEdge F)
    let source : Set FullHorizon := pair ⁻¹'
      {p | PathLaws.Monotone.jumpSet p.1.1 = PathLaws.Monotone.jumpSet p.2.1}
    have hsource : MeasurableSet source :=
      PathLaws.Monotone.MeasurableJumps.measurableSet_jumpSet_eq.preimage
        ((measurable_edge x y hle).prodMk measurable_unitEdge)
    have hsets : rationalComparison x y = source := by
      ext F
      change (x < y → PathLaws.Monotone.jumpSet (horizonEdgePath F.1 x y) =
        horizonJumpSet F.1) ↔
        PathLaws.Monotone.jumpSet (horizonEdgePath F.1 x y) = horizonJumpSet F.1
      exact ⟨fun h => h hxy, fun h _ => h⟩
    rw [hsets]
    exact hsource
  · have hsets : rationalComparison x y = (Set.univ : Set FullHorizon) := by
      ext F
      change (x < y → PathLaws.Monotone.jumpSet (horizonEdgePath F.1 x y) =
        horizonJumpSet F.1) ↔ True
      exact ⟨fun _ => trivial, fun _ h => False.elim (hxy h)⟩
    rw [hsets]
    exact MeasurableSet.univ

private def rationalComparisons : Set FullHorizon :=
  {F | ∀ x y : ℚ, x < y →
    PathLaws.Monotone.jumpSet (horizonEdgePath F.1 x y) = horizonJumpSet F.1}

-- The simultaneous comparison is a countable intersection of the single tests.
private theorem rationalComparisons_eq_iInter :
    rationalComparisons = ⋂ x : ℚ, ⋂ y : ℚ, rationalComparison x y := by
  ext F
  change (∀ x y : ℚ, x < y →
    PathLaws.Monotone.jumpSet (horizonEdgePath F.1 x y) = horizonJumpSet F.1) ↔ _
  rw [Set.mem_iInter]
  constructor
  · intro h x
    exact Set.mem_iInter.mpr (fun y => h x y)
  · intro h x y
    exact Set.mem_iInter.mp (h x) y

private theorem measurableSet_rationalComparisons : MeasurableSet rationalComparisons := by
  rw [rationalComparisons_eq_iInter]
  exact MeasurableSet.iInter (fun x =>
    MeasurableSet.iInter (fun y => measurableSet_rationalComparison x y))

private def denseJumps : Set FullHorizon := {F | Dense (horizonJumpSet F.1)}

-- The generic density event pulls back along the measurable unit-edge map.
private theorem measurableSet_denseJumps : MeasurableSet denseJumps := by
  let source : Set FullHorizon := unitEdge ⁻¹'
    {G : PathLaws.Monotone.MonotoneCadlagPath | Dense (PathLaws.Monotone.jumpSet G.1)}
  have hsource : MeasurableSet source :=
    PathLaws.Monotone.MeasurableJumps.measurableSet_dense_jumpSet.preimage
      measurable_unitEdge
  have hsets : denseJumps = source := by
    ext F
    change Dense (horizonJumpSet F.1) ↔ Dense (horizonJumpSet F.1)
    rfl
  rw [hsets]
  exact hsource

-- A finite real set is closed, so it cannot be dense in the infinite real line.
private theorem infinite_horizonJumpSet_of_dense (F : FullHorizon)
    (hdense : Dense (horizonJumpSet F.1)) : (horizonJumpSet F.1).Infinite := by
  intro hfinite
  have huniv : horizonJumpSet F.1 = Set.univ := by
    rw [← hfinite.isClosed.closure_eq, hdense.closure_eq]
  exact Set.infinite_univ (huniv ▸ hfinite)

private def rationalEventOnFull : Set FullHorizon :=
  {F | F.1 ∈ horizonRationalJumpEvent}

-- Countability is automatic on the full event; density supplies infinitude.
private theorem rationalEventOnFull_eq :
    rationalEventOnFull = denseJumps ∩ rationalComparisons := by
  ext F
  change F.1 ∈ horizonRationalJumpEvent ↔
    Dense (horizonJumpSet F.1) ∧
      ∀ x y : ℚ, x < y →
        PathLaws.Monotone.jumpSet (horizonEdgePath F.1 x y) = horizonJumpSet F.1
  constructor
  · intro h
    exact ⟨h.2.2.1, h.2.2.2⟩
  · rintro ⟨hdense, hequal⟩
    have hcount : (horizonJumpSet F.1).Countable :=
      PathLaws.Monotone.MeasurableJumps.jumpSet_countable (unitEdge F)
    exact ⟨hcount, infinite_horizonJumpSet_of_dense F hdense, hdense, hequal⟩

private theorem measurableSet_rationalEventOnFull : MeasurableSet rationalEventOnFull := by
  rw [rationalEventOnFull_eq]
  exact measurableSet_denseJumps.inter measurableSet_rationalComparisons

-- The subtype inclusion gives exactly the single intersection in the statement.
private theorem rationalEventOnFull_image :
    Subtype.val '' rationalEventOnFull = horizon_full_event ∩ horizonRationalJumpEvent := by
  ext F
  constructor
  · rintro ⟨G, hG, hGF⟩
    exact hGF ▸ ⟨G.2, hG⟩
  · intro hF
    exact ⟨⟨F, hF.1⟩, hF.2, rfl⟩

/-- H `thm:jumps_every_edge`, KH-E5: the simultaneous rational-edge jump event
is measurable on the horizon full event. -/
theorem measurableSet_horizon_rational_jumps_impl :
    MeasurableSet (horizon_full_event ∩ horizonRationalJumpEvent) := by
  rw [← rationalEventOnFull_image]
  exact MeasurableSet.subtype_image measurableSet_horizon_full_event
    measurableSet_rationalEventOnFull

end KPZHorizon

end
