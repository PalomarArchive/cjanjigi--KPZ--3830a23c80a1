module

public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.Symmetry.DualSymmetry
public import KPZErgodicity.Frozen.AppendixB.GeneratorsPreserve
public import KPZErgodicity.CanonicalNoise.LatticeAction

/-!
Reserved provider for `KPZErgodicity.exists_canonical_product_lattice_action` in
`KPZErgodicity/Frozen/CanonicalNoise/ExistsCanonicalProductLatticeAction.lean` (sec:prob-space, S7, S9, sec:WNsetting, app:stscc, lm:Bus54).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory HermiteSobolev Filter
open scoped Topology NNReal ENNReal

namespace KPZErgodicity

/-- Canonical translations restrict along prescribed lattice vectors (`sec:prob-space`, S7, S9, `sec:WNsetting`, `app:stscc`, `lm:Bus54`). -/
theorem exists_canonical_product_lattice_action_provider
    (ι : Inclusion) (U : L2Actions) (R : TestActions ι U)
    (μ : CanonicalMeasure ι) (G : Symmetry → HDual ≃L[ℝ] HDual)
    (hG : ∀ q, (G q).toContinuousLinearMap = dualSymmetry R q)
    {Ξ : Type*} [TopologicalSpace Ξ] [MeasurableSpace Ξ]
    [BorelSpace Ξ] [PolishSpace Ξ] (Q : Measure Ξ) [IsProbabilityMeasure Q]
    (d : ℕ) (v : Fin d → Plane) :
    ∃ T : AppendixB.LatticeAction d (HDual × Ξ),
      (∀ (k : AppendixB.Lattice d) (ω : HDual × Ξ),
        T.shift k ω =
          (G (.shift (∑ i : Fin d, (k i : ℝ) * (v i).1)
            (∑ i : Fin d, (k i : ℝ) * (v i).2)) ω.1, ω.2)) ∧
      AppendixB.generators_preserve (μ.val.prod Q) T :=
  exists_canonical_product_lattice_action_aux ι U R μ G hG Q d v

end KPZErgodicity

end
