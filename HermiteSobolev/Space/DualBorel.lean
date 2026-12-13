module

public import HermiteSobolev.Space.HilbertDual
public import HermiteSobolev.Frozen.Space.SobolevBasis
public import HermiteSobolev.Frozen.Space.InstBorelSpaceHDual
public import HermiteSobolev.Frozen.Gaussian.Evaluation

/-! # The Hermite–Sobolev dual

Specialize countable Hilbert-dual topology and coordinate Borel generation to
the Sobolev basis. The general evaluation representation remains available from
`HilbertDual`. These facts provide the measurable setting used in
`sec:WNsetting` and `prop:mixing`.

Separability is proved in the separability and Hilbert–Schmidt lemma in
`sec:WNsetting`, following `eq:norm2`.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace HermiteSobolev

/-- The countable Sobolev basis makes H separable
(`sec:WNsetting`, separability and Hilbert–Schmidt lemma). -/
theorem H.separableSpace : TopologicalSpace.SeparableSpace H := by
  -- Apply separability of the closed span of a countable Hilbert basis.
  exact (countable_hilbert_dual_topology sobolevBasis).1

/-- Riesz representation makes the Sobolev dual Polish (`sec:WNsetting`). -/
theorem HDual.polishSpace : PolishSpace HDual := by
  -- Transfer the topology through the Hilbert-space Riesz isometry.
  exact (countable_hilbert_dual_topology sobolevBasis).2

/-- Basis evaluations generate the norm Borel structure (`sec:WNsetting`). -/
theorem HDual.borel_eq_iSup_evaluation :
    borel HDual =
      ⨆ i : ℕ × ℕ, MeasurableSpace.comap (fun φ : HDual => φ (sobolevBasis i)) (borel ℝ) := by
  -- Specialize the general measurable embedding by basis evaluations.
  exact dual_borel_eq_iSup_evaluation sobolevBasis

/-- Evaluation at a Sobolev vector is Borel measurable (`sec:WNsetting`). -/
theorem measurable_evaluation (f : H) : Measurable (evaluation f) := by
  -- Evaluation is a continuous linear map on the norm dual.
  exact (ContinuousLinearMap.apply ℝ ℝ f).continuous.measurable

/-- Separability of the Sobolev Hilbert space
(`sec:WNsetting`, separability and Hilbert–Schmidt lemma). -/
theorem separableSpace_H_provider : TopologicalSpace.SeparableSpace H :=
  H.separableSpace

/-- The Sobolev dual carries its Polish topology (`sec:WNsetting`). -/
theorem polishSpace_HDual : PolishSpace HDual :=
  HDual.polishSpace

/-- Sobolev basis evaluations generate the norm Borel structure (`sec:WNsetting`). -/
theorem borel_HDual_eq_iSup_evaluation :
    borel HDual =
      ⨆ i : ℕ × ℕ, MeasurableSpace.comap (fun φ : HDual => φ (sobolevBasis i)) (borel ℝ) :=
  HDual.borel_eq_iSup_evaluation

end HermiteSobolev

end
