module

public import ExtremeDecomposition.Frozen.Limits.SupportSystem.IsBSpace
public import ExtremeDecomposition.Provider.Limits.SupportSystem.IsSupportSystemGenerates
public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ExtremeDecomposition

/-- A B-space has a countably generated measurable field, as in Dynkin §4.2. -/
theorem IsBSpace.countablyGenerated_provider {Ω : Type*} [m : MeasurableSpace Ω]
    (hΩ : IsBSpace Ω) : MeasurableSpace.CountablyGenerated Ω := by
  classical
  obtain ⟨W, hW⟩ := hΩ
  let : Countable W := hW.1.to_subtype
  -- Pull back a countable real Borel generator along each support test.
  let G : W → Set (Set Ω) := fun f =>
    (fun s : Set ℝ => f.val ⁻¹' s) '' MeasurableSpace.countableGeneratingSet ℝ
  have hcount : (⋃ f : W, G f).Countable :=
    Set.countable_iUnion fun f =>
      (MeasurableSpace.countable_countableGeneratingSet (α := ℝ)).image _
  -- Each pullback family generates the field of its support test.
  have hgen (f : W) : MeasurableSpace.generateFrom (G f) =
      MeasurableSpace.comap f.val inferInstance := by
    change MeasurableSpace.generateFrom ((fun s : Set ℝ => f.val ⁻¹' s) '' MeasurableSpace.countableGeneratingSet ℝ) = _
    rw [← MeasurableSpace.comap_generateFrom,
      MeasurableSpace.generateFrom_countableGeneratingSet]
  -- The union generates the ambient field by the support-system result.
  have hambient : MeasurableSpace.generateFrom (⋃ f : W, G f) = m := by
    rw [← MeasurableSpace.iSup_generateFrom]
    simp_rw [hgen]
    exact IsSupportSystem.generates_provider W hW
  exact ⟨⟨_, hcount, hambient.symm⟩⟩

end ExtremeDecomposition

end
