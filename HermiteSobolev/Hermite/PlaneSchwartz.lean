module

public import HermiteSobolev.Frozen.Hermite.PlaneHermite
public import HermiteSobolev.Frozen.Space.Schwartz
public import HermiteSobolev.Hermite.Schwartz
public import HermiteSobolev.Hermite.TensorSchwartz

/-! Plane Hermite Schwartz representatives in `sec:WNsetting`. -/

@[expose] public noncomputable section

namespace HermiteSobolev

open MeasureTheory Filter
open scoped SchwartzMap Topology ENNReal

/-- Plane Hermite Schwartz representatives in `sec:WNsetting`. -/
theorem Hermite.exists_unique_plane_schwartz (i : ℕ × ℕ) :
    ∃! e : Schwartz, ∀ z, e z = planeHermite i z := by
  -- Tensor the one-dimensional Schwartz representatives.
  obtain ⟨u, hu, _⟩ := Hermite.exists_unique_schwartz i.1
  obtain ⟨v, hv, _⟩ := Hermite.exists_unique_schwartz i.2
  obtain ⟨w, hw, _⟩ := exists_unique_tensor_schwartz u v
  have hw' : ∀ z, w z = planeHermite i z := by
    intro z
    rw [hw, hu, hv]
    rfl
  -- Pointwise values determine the Schwartz representative.
  exact ⟨w, hw', fun e he => SchwartzMap.ext fun z => (he z).trans (hw' z).symm⟩

/-- The plane Hermite Schwartz representatives in `sec:WNsetting`. -/
theorem plane_hermite_schwartz_provider (i : ℕ × ℕ) :
    ∃! e : Schwartz, ∀ z, e z = planeHermite i z := Hermite.exists_unique_plane_schwartz i

end HermiteSobolev
