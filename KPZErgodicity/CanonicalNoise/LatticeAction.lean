module

public import HermiteSobolev.Symmetry.ShiftGroupLaws
public import HermiteSobolev.Symmetry.Invariance
public import KPZErgodicity.Frozen.AppendixB.GeneratorsPreserve
public import Mathlib.MeasureTheory.Measure.Prod

/-! # Canonical lattice translations

Restrict the strict canonical translations to prescribed lattice vectors on the
Borel product, as in `app:stscc` and Appendix B `lm:Bus54`.
-/

@[expose] public section

noncomputable section

open MeasureTheory HermiteSobolev

namespace KPZErgodicity

/-- The canonical translations induce the Borel product lattice action of
`app:stscc` and preserve its coordinate generators (Appendix B `lm:Bus54`). -/
theorem exists_canonical_product_lattice_action_aux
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
      AppendixB.generators_preserve (μ.val.prod Q) T := by
  -- Form the two finite real translation sums.
  let a (k : AppendixB.Lattice d) : ℝ := ∑ i, (k i : ℝ) * (v i).1
  let b (k : AppendixB.Lattice d) : ℝ := ∑ i, (k i : ℝ) * (v i).2
  have ha (k l : AppendixB.Lattice d) : a (k + l) = a k + a l := by
    simp only [a, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  have hb (k l : AppendixB.Lattice d) : b (k + l) = b k + b l := by
    simp only [b, Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib]
  have hzero : a 0 = 0 ∧ b 0 = 0 := by
    simp only [a, b, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero,
      and_self]
  obtain ⟨hz, hadd⟩ := dual_shift_zero_add ι U R G hG
  -- Borel homeomorphisms provide measurable equivalences on the product.
  let e (k : AppendixB.Lattice d) : (HDual × Ξ) ≃ᵐ (HDual × Ξ) :=
    ((G (.shift (a k) (b k))).toHomeomorph.toMeasurableEquiv).prodCongr
      (MeasurableEquiv.refl Ξ)
  let T : AppendixB.LatticeAction d (HDual × Ξ) := {
    shift := e
    shift_zero := by
      intro ω
      change (G (.shift (a 0) (b 0)) ω.1, ω.2) = ω
      rw [hzero.1, hzero.2, hz]
    shift_add := by
      intro k l ω
      change (G (.shift (a k) (b k)) (G (.shift (a l) (b l)) ω.1), ω.2) =
        (G (.shift (a (k + l)) (b (k + l))) ω.1, ω.2)
      rw [ha, hb, hadd] }
  refine ⟨T, fun _ _ => rfl, ?_⟩
  -- Accepted Borel invariance lifts to the product with the identity.
  let : IsProbabilityMeasure μ.val := μ.property.1
  have hpres (q : Symmetry) : MeasurePreserving (G q) μ.val μ.val :=
    generated_dual_group_measurePreserving ι U R μ G hG (G q).toHomeomorph
      (Subgroup.subset_closure ⟨q, rfl⟩)
  intro i
  exact (hpres (.shift (a (AppendixB.latticeBasis i))
    (b (AppendixB.latticeBasis i)))).prod (MeasurePreserving.id Q)

end KPZErgodicity

end
