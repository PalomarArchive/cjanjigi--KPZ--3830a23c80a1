module

public import GreensCDRP.Frozen.KMG.KmgFirstCollisionTime
public import GreensCDRP.Frozen.KMG.KmgLastCollisionTime
public import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.Compact

/-! Compact collision sets and closed-interval survival in `prop:KMG`, including E4. -/

@[expose] public section

namespace GreensCDRP

open Set

/-- The collision times preceding `prop:KMG` form a compact extended-real set,
including when no two paths collide. -/
theorem isCompact_kmgCollisionTimes {n : ℕ} {s t : ℝ}
    (X : Fin n → Path s t) : IsCompact (kmgCollisionTimes X) := by
  let C : Set ↥(Icc s t) := {u | ∃ i j : Fin n, i ≠ j ∧ X i u = X j u}
  -- Each pairwise collision set is closed, and there are finitely many pairs.
  have hC : IsClosed C := by
    simp only [C, ofPred_exists]
    refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j => ?_
    by_cases hij : i = j
    · simp only [hij, ne_eq, not_true_eq_false, false_and, ofPred_false]
      exact isClosed_empty
    · simp only [hij, ne_eq, not_false_eq_true, true_and]
      exact isClosed_eq (X i).continuous (X j).continuous
  -- Embed the compact set of collision times into the extended reals.
  have heq : kmgCollisionTimes X = (fun u : ↥(Icc s t) => (u.1 : EReal)) '' C := by
    ext v
    constructor
    · rintro ⟨u, rfl, hu⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, rfl, hu⟩
  rw [heq]
  exact hC.isCompact.image (continuous_coe_real_ereal.comp continuous_subtype_val)

/-- The first collision in `prop:KMG` exceeds the observation time precisely
when there is no collision on the observed closed interval. -/
theorem kmg_firstCollision_gt_iff {n : ℕ} {s t : ℝ}
    (X : Fin n → Path s t) (r : Icc s t) :
    (r.1 : EReal) < kmgFirstCollisionTime X ↔
      ¬ ∃ u : Icc s t, u ≤ r ∧ ∃ i j : Fin n, i ≠ j ∧ X i u = X j u := by
  -- Compactness makes the first collision attained; the empty set has infimum +∞.
  constructor
  · rintro hlt ⟨u, hur, i, j, hij, heq⟩
    have hle : kmgFirstCollisionTime X ≤ (u.1 : EReal) :=
      sInf_le (show (u.1 : EReal) ∈ kmgCollisionTimes X from ⟨u, rfl, i, j, hij, heq⟩)
    exact (hlt.trans_le hle).not_ge (EReal.coe_le_coe_iff.mpr hur)
  · intro hnone
    by_cases hne : (kmgCollisionTimes X).Nonempty
    · obtain ⟨u, hu, hcol⟩ := (isCompact_kmgCollisionTimes X).sInf_mem hne
      have hru : r < u := lt_of_not_ge fun hur => hnone ⟨u, hur, hcol⟩
      change (r.1 : EReal) < sInf (kmgCollisionTimes X)
      rw [hu]
      exact EReal.coe_lt_coe_iff.mpr hru
    · simp only [kmgFirstCollisionTime, not_nonempty_iff_eq_empty.mp hne, sInf_empty]
      exact EReal.coe_lt_top _

/-- The corrected last-collision event in `prop:KMG(i)`, E4, excludes exactly
the collisions on the observed closed interval. Compactness includes its left endpoint. -/
theorem kmgLastCollisionTime_lt_iff {n : ℕ} {s r t : ℝ}
    (X : Fin n → Path s t) :
    kmgLastCollisionTime X < (r : EReal) ↔
      ¬ ∃ u : ↥(Icc s t), r ≤ u.1 ∧
        ∃ i j : Fin n, i ≠ j ∧ X i u = X j u := by
  constructor
  · rintro h ⟨u, hru, i, j, hij, heq⟩
    have hu : (u.1 : EReal) ∈ kmgCollisionTimes X := ⟨u, rfl, i, j, hij, heq⟩
    exact (h.trans_le (EReal.coe_le_coe_iff.mpr hru)).not_ge (le_sSup hu)
  · intro hnone
    -- A nonempty compact collision set contains its last collision.
    by_cases hne : (kmgCollisionTimes X).Nonempty
    · obtain ⟨u, hu, hcol⟩ := (isCompact_kmgCollisionTimes X).sSup_mem hne
      have hur : u.1 < r := lt_of_not_ge fun hru => hnone ⟨u, hru, hcol⟩
      change sSup (kmgCollisionTimes X) < (r : EReal)
      rw [hu]
      exact EReal.coe_lt_coe_iff.mpr hur
    · simp only [kmgLastCollisionTime, not_nonempty_iff_eq_empty.mp hne, sSup_empty]
      exact EReal.bot_lt_coe r

end GreensCDRP
