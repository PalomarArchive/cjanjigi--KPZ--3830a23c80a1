module

public import PathLaws.Topology.CompleteSeparableMetric
public import Mathlib.Topology.MetricSpace.Gluing
public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import Mathlib.Topology.Bases

/-!
Extending a bounded complete separable metric by an isolated cemetery point.
-/

@[expose] public section

open Filter TopologicalSpace Metric
open scoped Uniformity

variable {X : Type*}

/-- Compatibility name for the complete metric interface in `sec:quotient`. -/
abbrev CompleteMetricFor := PathLaws.CompleteSeparableMetricFor

namespace PathLaws

/-- Adjoin an isolated point at distance one (Appendix D, `sec:quotient`). -/
def cemeteryDistance [MetricSpace X] : X ⊕ Unit → X ⊕ Unit → ℝ
  | Sum.inl x, Sum.inl y => dist x y
  | Sum.inr _, Sum.inr _ => 0
  | Sum.inl _, Sum.inr _ => 1
  | Sum.inr _, Sum.inl _ => 1

/-- A bounded complete separable metric extends across a distance-one cemetery point.
This is the cemetery construction following Appendix D, `lem:subspace`. -/
theorem cemetery_complete_metric
    [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    (hdiam : ∀ x y : X, dist x y ≤ 1) :
    CompleteMetricFor (X ⊕ Unit) inferInstance cemeteryDistance := by
  -- Below distance one, entourages stay in a single component.
  have huni (s : Set ((X ⊕ Unit) × (X ⊕ Unit))) :
      s ∈ 𝓤 (X ⊕ Unit) ↔
        ∃ ε > 0, ∀ a b, cemeteryDistance a b < ε → (a, b) ∈ s := by
    constructor
    · rintro ⟨hsX, hsY⟩
      change _ ∈ 𝓤 X at hsX
      change _ ∈ 𝓤 Unit at hsY
      obtain ⟨εX, hεX, hX⟩ := mem_uniformity_dist.1 hsX
      obtain ⟨εY, hεY, hY⟩ := mem_uniformity_dist.1 hsY
      refine ⟨min (min εX εY) 1, lt_min (lt_min hεX hεY) zero_lt_one, ?_⟩
      rintro (a | a) (b | b) h
      · exact hX (lt_of_lt_of_le h ((min_le_left _ _).trans (min_le_left _ _)))
      · exact False.elim ((not_lt_of_ge (min_le_right _ _)) h)
      · exact False.elim ((not_lt_of_ge (min_le_right _ _)) h)
      · apply hY
        simpa only [cemeteryDistance, Subsingleton.elim a b, dist_self] using
          lt_of_lt_of_le h ((min_le_left _ _).trans (min_le_right _ _))
    · rintro ⟨ε, hε, H⟩
      constructor
      · rw [Filter.mem_map, mem_uniformity_dist]
        exact ⟨ε, hε, fun a b h => H (.inl a) (.inl b) h⟩
      · rw [Filter.mem_map, mem_uniformity_dist]
        refine ⟨ε, hε, fun a b h => H (.inr a) (.inr b) ?_⟩
        simpa only [cemeteryDistance, Subsingleton.elim a b, dist_self] using h
  -- The diameter bound gives the triangle inequality through the isolated point.
  let M : MetricSpace (X ⊕ Unit) :=
    { dist := cemeteryDistance
      dist_self := by rintro (a | a) <;> simp only [cemeteryDistance, dist_self]
      dist_comm := by rintro (a | a) (b | b) <;> simp only [cemeteryDistance, dist_comm]
      dist_triangle := by
        rintro (a | a) (b | b) (c | c)
        · exact dist_triangle a b c
        · exact le_add_of_nonneg_left dist_nonneg
        · exact (hdiam a c).trans (by norm_num [cemeteryDistance])
        · norm_num [cemeteryDistance]
        · exact le_add_of_nonneg_right dist_nonneg
        · norm_num [cemeteryDistance]
        · norm_num [cemeteryDistance]
        · norm_num [cemeteryDistance]
      eq_of_dist_eq_zero := by
        rintro (a | a) (b | b) h
        · exact congrArg Sum.inl (eq_of_dist_eq_zero h)
        · norm_num [cemeteryDistance] at h
        · norm_num [cemeteryDistance] at h
        · exact congrArg Sum.inr (Subsingleton.elim a b)
      toUniformSpace := Sum.instUniformSpace
      uniformity_dist := uniformity_dist_of_mem_uniformity _ _ huni }
  -- The sum uniformity is complete; the sum topology extends a countable dense set.
  exact ⟨M, fun _ _ => rfl, rfl, inferInstance, inferInstance⟩

end PathLaws
