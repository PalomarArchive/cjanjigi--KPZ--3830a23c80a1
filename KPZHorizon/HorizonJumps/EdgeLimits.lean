module

public import KPZHorizon.Frozen.Horizon.HorizonLeftProfile
public import KPZHorizon.Frozen.Horizon.HorizonFullEvent
public import KPZHorizon.Frozen.HorizonJumps.HorizonRationalJumpEvent
public import KPZHorizon.Frozen.HorizonJumps.HorizonJumpEvent
public import Mathlib.Tactic.Linarith

@[expose] public section

open Filter Topology

namespace KPZHorizon

/-- H `thm:jumps_every_edge`: spatial edge evaluation carries the left drift limit. -/
theorem horizon_edge_tendsto_left (F : HorizonPath) (x y lam : ℝ) :
    Tendsto (horizonEdgePath F x y).1 (𝓝[<] lam)
      (𝓝 (horizonLeftProfile F lam y - horizonLeftProfile F lam x)) := by
  -- Compose the profile left limit with the continuous spatial difference.
  have heval : Continuous (fun f : C(ℝ, ℝ) => f y - f x) := by fun_prop
  exact heval.continuousAt.tendsto.comp (F.2.tendsto_nhdsLT_leftLim lam)

/-- H `thm:jumps_every_edge`: a scalar edge jumps exactly when its two increments differ. -/
theorem mem_horizon_edge_jumpSet_iff_impl (F : HorizonPath) (x y lam : ℝ) :
    lam ∈ PathLaws.Monotone.jumpSet (horizonEdgePath F x y) ↔
      horizonLeftProfile F lam y - horizonLeftProfile F lam x ≠
        F.1 lam y - F.1 lam x := by
  -- Identify the scalar left limit, then combine left and right continuity.
  have hlim := horizon_edge_tendsto_left F x y lam
  have heq := leftLim_eq_of_tendsto hlim
  have hcont : ContinuousAt (horizonEdgePath F x y).1 lam ↔
      Function.leftLim (horizonEdgePath F x y).1 lam = (horizonEdgePath F x y).1 lam := by
    constructor
    · intro h
      exact leftLim_eq_of_tendsto (h.tendsto.mono_left nhdsWithin_le_nhds)
    · intro h
      apply continuousAt_iff_continuous_left'_right'.2
      have hl := (horizonEdgePath F x y).2.tendsto_nhdsLT_leftLim lam
      rw [h] at hl
      exact ⟨hl, (horizonEdgePath F x y).2.isRightContinuous lam⟩
  change ¬ ContinuousAt (horizonEdgePath F x y).1 lam ↔ _
  rw [hcont, heq]
  rfl

/-- H `thm:jumps_every_edge`: ordered spatial edges are monotone in drift. -/
theorem horizon_edge_monotone (F : HorizonPath) (hF : F ∈ horizon_full_event)
    {x y : ℝ} (hxy : x ≤ y) : Monotone (horizonEdgePath F x y).1 := by
  intro a b hab
  rcases hxy.eq_or_lt with rfl | hxy
  · simp only [horizonEdgePath, sub_self, le_refl]
  rcases hab.eq_or_lt with rfl | hab
  · exact le_refl _
  exact (hF.2 a b hab x y hxy).le

/-- H `thm:jumps_every_edge`, KH-E5: the right profile minus the left profile is
nondecreasing in space. -/
theorem horizon_jump_difference_monotone (F : HorizonPath)
    (hF : F ∈ horizon_full_event) (lam : ℝ) :
    Monotone (fun x => F.1 lam x - horizonLeftProfile F lam x) := by
  intro x y hxy
  -- Pass the drift increment inequality to its left limit.
  have hedge := horizon_edge_monotone F hF hxy
  have hle : horizonLeftProfile F lam y - horizonLeftProfile F lam x ≤
      F.1 lam y - F.1 lam x := by
    apply le_of_tendsto (horizon_edge_tendsto_left F x y lam)
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact hedge (le_of_lt ha)
  linarith only [hle]

/-- H `thm:jumps_every_edge`, KH-E5: jump increments increase under inclusion of edges. -/
theorem horizon_edge_jump_subset (F : HorizonPath) (hF : F ∈ horizon_full_event)
    {a x y b : ℝ} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b) :
    PathLaws.Monotone.jumpSet (horizonEdgePath F x y) ⊆
      PathLaws.Monotone.jumpSet (horizonEdgePath F a b) := by
  intro lam hlam
  rw [mem_horizon_edge_jumpSet_iff_impl] at hlam ⊢
  -- Nonnegative inner and outer increments force the nested jump inclusion.
  have hm := horizon_jump_difference_monotone F hF lam
  have h1 := hm hax
  have h2 := hm hxy
  have h3 := hm hyb
  intro heq
  apply hlam
  linarith only [h1, h2, h3, heq]

/-- H `thm:jumps_every_edge`: reversing an edge preserves its jump set. -/
theorem horizon_edge_jump_reverse (F : HorizonPath) (x y : ℝ) :
    PathLaws.Monotone.jumpSet (horizonEdgePath F x y) =
      PathLaws.Monotone.jumpSet (horizonEdgePath F y x) := by
  ext lam
  rw [mem_horizon_edge_jumpSet_iff_impl, mem_horizon_edge_jumpSet_iff_impl]
  -- Reversing the endpoints negates both scalar increments.
  constructor <;> intro h heq <;> apply h <;> linarith only [heq]

/-- H `thm:jumps_every_edge`, KH-E5: rational inner and enclosing edges determine
all real edge jumps, with the same canonical unit-edge set. -/
theorem horizon_rational_jumps_iff_impl (F : HorizonPath) (hF : F ∈ horizon_full_event) :
    F ∈ horizonRationalJumpEvent ↔ F ∈ horizonJumpEvent := by
  constructor
  · rintro ⟨hc, hi, hd, hr⟩
    have hordered : ∀ x y : ℝ, x < y →
        PathLaws.Monotone.jumpSet (horizonEdgePath F x y) = horizonJumpSet F := by
      intro x y hxy
      -- Choose a rational inner edge and a rational enclosing edge.
      obtain ⟨u, hxu, huy⟩ := exists_rat_btwn hxy
      obtain ⟨v, huv, hvy⟩ := exists_rat_btwn huy
      obtain ⟨a, hax⟩ := exists_rat_lt x
      obtain ⟨b, hyb⟩ := exists_rat_gt y
      have hab : a < b := by exact_mod_cast (hax.trans (hxy.trans hyb))
      have huv' : u < v := by exact_mod_cast huv
      apply Set.Subset.antisymm
      · rw [← hr a b hab]
        exact horizon_edge_jump_subset F hF hax.le hxy.le hyb.le
      · rw [← hr u v huv']
        exact horizon_edge_jump_subset F hF hxu.le huv.le hvy.le
    -- Keep the canonical set and its three properties, and reverse edges as needed.
    refine ⟨hc, hi, hd, ?_⟩
    intro x y hxy lam
    change lam ∈ PathLaws.Monotone.jumpSet (horizonEdgePath F x y) ↔ _
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact Set.ext_iff.mp (hordered x y hlt) lam
    · rw [← horizon_edge_jump_reverse F y x]
      exact Set.ext_iff.mp (hordered y x hgt) lam
  · rintro ⟨hc, hi, hd, hr⟩
    -- Restrict real edges to rational endpoints, preserving the same canonical set.
    refine ⟨hc, hi, hd, ?_⟩
    intro x y hxy
    ext lam
    exact hr x y (ne_of_lt (by exact_mod_cast hxy)) lam

end KPZHorizon
