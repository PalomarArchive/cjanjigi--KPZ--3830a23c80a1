module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Order.UpperLower.Basic

@[expose] public section

namespace PathLaws

open Set MeasureTheory

/-- The upward closure of a compact set is closed when the order relation is closed.
Source: KM-GEN-STOCHEXT, step 2 of the supplied helper argument for the
`prop:stochmon`/D8 callsite, rather than the paper's printed proof. -/
theorem isClosed_upperClosure_of_isCompact {α : Type*} [TopologicalSpace α]
    [Preorder α] [OrderClosedTopology α] {K : Set α} (hK : IsCompact K) :
    IsClosed {y : α | ∃ x ∈ K, x ≤ y} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hclosed : IsClosed {p : K × α | (p.1 : α) ≤ p.2} :=
    isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_snd
  convert isClosedMap_snd_of_compactSpace _ hclosed using 1
  ext y
  simp only [mem_image, mem_ofPred_eq, Prod.exists, Subtype.exists, exists_prop,
    exists_eq_right]

/-- For an inner regular measure, comparison on closed upper sets implies comparison
on measurable upper sets.
Source: KM-GEN-STOCHEXT, step 3 of the supplied helper argument for the
`prop:stochmon`/D8 callsite, rather than the paper's printed proof. -/
theorem measure_upper_le_of_closed_upper {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [BorelSpace α] [Preorder α] [OrderClosedTopology α]
    (μ ν : Measure α) [μ.InnerRegular]
    (hclosed : ∀ K : Set α, IsClosed K → IsUpperSet K → μ K ≤ ν K)
    {A : Set α} (hA : MeasurableSet A) (hupper : IsUpperSet A) : μ A ≤ ν A := by
  -- Approximate the upper set from inside by a compact set.
  apply le_of_forall_lt
  intro r hr
  obtain ⟨K, hKA, hK, hrK⟩ := hA.exists_lt_isCompact hr
  let U : Set α := {y | ∃ x ∈ K, x ≤ y}
  have hKU : K ⊆ U := fun x hx => ⟨x, hx, le_rfl⟩
  have hUA : U ⊆ A := by
    rintro y ⟨x, hx, hxy⟩
    exact hupper hxy (hKA hx)
  have hUupper : IsUpperSet U := by
    rintro x y hxy ⟨z, hz, hzx⟩
    exact ⟨z, hz, hzx.trans hxy⟩
  -- Its closed upward closure remains inside the original upper set.
  exact hrK.trans_le ((measure_mono hKU).trans
    ((hclosed U (isClosed_upperClosure_of_isCompact hK) hUupper).trans
      (measure_mono hUA)))

end PathLaws
