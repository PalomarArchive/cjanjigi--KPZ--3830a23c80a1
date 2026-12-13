module

public import HermiteSobolev.Frozen.Hermite.PlaneHermite
public import HermiteSobolev.Frozen.Space.L2
public import HermiteSobolev.Hermite.Completeness
public import HermiteSobolev.Hermite.TensorBasis

/-! The tensor Hermite basis input cited in `sec:WNsetting`. -/

@[expose] public noncomputable section

namespace HermiteSobolev

open MeasureTheory Filter
open scoped SchwartzMap Topology ENNReal

/-- The tensor Hermite basis input cited in `sec:WNsetting`. -/
theorem Hermite.exists_unique_plane_hilbertBasis :
    ∃! b : HilbertBasis (ℕ × ℕ) ℝ L2,
      ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i := by
  -- Form the tensor basis from the one-dimensional Hermite basis.
  obtain ⟨b, hb, _⟩ := Hermite.exists_unique_hilbertBasis
  obtain ⟨c, hc, _⟩ := exists_unique_tensor_hilbertBasis b
  have hc' : ∀ i, (c i : Plane → ℝ) =ᵐ[volume] planeHermite i := by
    intro i
    -- Pull the two a.e. identities back along the product projections.
    have hfst := MeasureTheory.Measure.quasiMeasurePreserving_fst
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) |>.ae_eq_comp (hb i.1)
    have hsnd := MeasureTheory.Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) |>.ae_eq_comp (hb i.2)
    rw [← Measure.volume_eq_prod] at hfst hsnd
    filter_upwards [hc i, hfst, hsnd] with z hz h₁ h₂
    exact hz.trans (congrArg₂ (· * ·) h₁ h₂)
  -- The a.e. representatives determine every basis vector uniquely.
  exact ⟨c, hc', fun d hd => DFunLike.ext _ _ fun i =>
    Lp.ext ((hd i).trans (hc' i).symm)⟩

/-- The tensor Hermite basis input cited in `sec:WNsetting`. -/
theorem plane_hermite_hilbert_basis_provider :
    ∃! b : HilbertBasis (ℕ × ℕ) ℝ L2,
      ∀ i, (b i : Plane → ℝ) =ᵐ[volume] planeHermite i := Hermite.exists_unique_plane_hilbertBasis

end HermiteSobolev
