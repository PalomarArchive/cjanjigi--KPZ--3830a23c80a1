module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Continuous modifications are indistinguishable

Equality on a countable dense set extends by path continuity to one common event (`lem:uniq`).
-/

public section

namespace GreensCDRP

open MeasureTheory

/-- Modifications with almost surely continuous paths on `(s, ∞) × ℝ` are indistinguishable
(`lem:uniq`). -/
theorem ae_forall_eq_of_modification {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (s : ℝ)
    (U V : ℝ → ℝ → Ω → ℝ) (hUV : ∀ t : ℝ, s < t → ∀ x : ℝ, U t x =ᵐ[P] V t x)
    (hU : ∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 ω) (Set.Ioi s ×ˢ Set.univ))
    (hV : ∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2 ω) (Set.Ioi s ×ˢ Set.univ)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, s < t → ∀ x : ℝ, U t x ω = V t x ω := by
  -- Intersect equality events over a countable dense subset of the open domain.
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense (ℝ × ℝ)
  have hO : IsOpen (Set.Ioi s ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hcount : Countable ↥((Set.Ioi s ×ˢ (Set.univ : Set ℝ)) ∩ D) :=
    (hDc.mono Set.inter_subset_right).to_subtype
  have hDO : ∀ᵐ ω ∂P, ∀ p : ↥((Set.Ioi s ×ˢ (Set.univ : Set ℝ)) ∩ D),
      U p.1.1 p.1.2 ω = V p.1.1 p.1.2 ω := by
    rw [ae_all_iff]
    intro p
    exact hUV p.1.1 p.2.1.1 p.1.2
  filter_upwards [hU, hV, hDO] with ω hUω hVω hDω
  intro t ht x
  have hEq : Set.EqOn (fun p : ℝ × ℝ => U p.1 p.2 ω) (fun p : ℝ × ℝ => V p.1 p.2 ω)
      ((Set.Ioi s ×ˢ (Set.univ : Set ℝ)) ∩ D) := fun p hp => hDω ⟨p, hp⟩
  exact hEq.of_subset_closure hUω hVω Set.inter_subset_left
    (hD.open_subset_closure_inter hO) (Set.mk_mem_prod ht (Set.mem_univ x))

end GreensCDRP

end
