module

public import KPZHorizon.Frozen.HorizonJumps.HorizonJumpSet
public import Mathlib.Topology.Algebra.GroupWithZero

@[expose] public section

namespace KPZHorizon

/-- H `thm:jumps_every_edge`, KH-E5: nonzero direction and height scaling
preserve discontinuity at the corresponding direction, for any spatial edge. -/
theorem horizon_edge_discontinuousAt_scaled_iff
    (F : HorizonPath) (G : ℝ → C(ℝ, ℝ)) (β : ℝ) (hβ : 0 < β)
    (hG : ∀ lam x, G (β * lam) x = β * F.1 lam x) (x y lam : ℝ) :
    (¬ ContinuousAt (fun d => G d y - G d x) (β * lam)) ↔
      lam ∈ PathLaws.Monotone.jumpSet (horizonEdgePath F x y) := by
  -- Reindex directions through the multiplication homeomorphism.
  have hd := (Homeomorph.mulLeft₀ β hβ.ne').comp_continuousAt_iff'
    (fun d => G d y - G d x) lam
  -- The independent height factor is also an invertible multiplication.
  have hh := (Homeomorph.mulLeft₀ β hβ.ne').comp_continuousAt_iff
    (fun d => F.1 d y - F.1 d x) lam
  have he : (fun d => G (β * d) y - G (β * d) x) =
      (fun d => β * (F.1 d y - F.1 d x)) := by
    funext d
    rw [hG, hG, mul_sub]
  change (¬ ContinuousAt (fun d => G d y - G d x) (β * lam)) ↔
    ¬ ContinuousAt (fun d => F.1 d y - F.1 d x) lam
  change ContinuousAt (fun d => G (β * d) y - G (β * d) x) lam ↔
    ContinuousAt (fun d => G d y - G d x) (β * lam) at hd
  change ContinuousAt (fun d => β * (F.1 d y - F.1 d x)) lam ↔
    ContinuousAt (fun d => F.1 d y - F.1 d x) lam at hh
  rw [he] at hd
  exact not_congr (hd.symm.trans hh)

/-- H `thm:jumps_every_edge`, KH-E5: the edge discontinuity set is the
image of the horizon edge jump set under direction multiplication. -/
theorem horizon_edge_discontinuitySet_scaled
    (F : HorizonPath) (G : ℝ → C(ℝ, ℝ)) (β : ℝ) (hβ : 0 < β)
    (hG : ∀ lam x, G (β * lam) x = β * F.1 lam x) (x y : ℝ) :
    {d | ¬ ContinuousAt (fun a => G a y - G a x) d} =
      (fun lam => β * lam) '' PathLaws.Monotone.jumpSet (horizonEdgePath F x y) := by
  ext d
  constructor
  · intro hd
    have he : β * (d / β) = d := by field_simp
    refine ⟨d / β, ?_, he⟩
    exact (horizon_edge_discontinuousAt_scaled_iff F G β hβ hG x y (d / β)).mp
      (by rw [he]; exact hd)
  · rintro ⟨lam, hlam, rfl⟩
    exact (horizon_edge_discontinuousAt_scaled_iff F G β hβ hG x y lam).mpr hlam

/-- H `thm:SHEjumps`, KH-E5: inverse direction scaling recovers the
horizon edge jump set from the edge discontinuity set. -/
theorem horizon_edge_jumpSet_div_image
    (F : HorizonPath) (G : ℝ → C(ℝ, ℝ)) (β : ℝ) (hβ : 0 < β)
    (hG : ∀ lam x, G (β * lam) x = β * F.1 lam x) (x y : ℝ) :
    PathLaws.Monotone.jumpSet (horizonEdgePath F x y) =
      (fun d => d / β) '' {d | ¬ ContinuousAt (fun a => G a y - G a x) d} := by
  rw [horizon_edge_discontinuitySet_scaled F G β hβ hG x y, Set.image_image]
  simp only [mul_div_cancel_left₀ _ hβ.ne', Set.image_id']

end KPZHorizon

end
