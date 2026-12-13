module

public import KPZErgodicity.Frozen.AppendixB.GeneratorsPreserve
public import KPZErgodicity.Frozen.AppendixB.IsCocycle
public import KPZErgodicity.Frozen.AppendixB.IsShiftCovariant
public import KPZErgodicity.Frozen.AppendixB.Edge
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-! Lattice shifts and section integrability in `app:stscc`. -/

@[expose] public section

namespace KPZErgodicity.AppendixB

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

private theorem lattice_induction {d : ℕ} (Q : Lattice d → Prop)
    (h0 : Q 0) (hadd : ∀ z w, Q z → Q w → Q (z + w))
    (hneg : ∀ z, Q z → Q (-z)) (he : ∀ i, Q (latticeBasis i))
    (z : Lattice d) : Q z := by
  classical
  refine Pi.single_induction Q z h0 hadd ?_
  intro i n
  induction n using Int.induction_on with
  | zero => simpa only [Pi.single_zero] using h0
  | succ n ih =>
    simpa only [latticeBasis, Pi.single_add] using hadd _ _ ih (he i)
  | pred n ih =>
    simpa only [latticeBasis, sub_eq_add_neg, Pi.single_add, Pi.single_neg] using
      hadd _ _ ih (hneg _ (he i))

/-- Generator preservation extends to every lattice shift in `app:stscc`. -/
theorem measurePreserving_lattice_shift
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : LatticeAction d Ω) (hT : generators_preserve P T) :
    ∀ z, MeasurePreserving (T.shift z) P P := by
  -- Products and inverses of preserving generators preserve the measure.
  apply lattice_induction
  · have heq : (⇑(T.shift 0)) = id := funext T.shift_zero
    rw [heq]
    exact MeasurePreserving.id P
  · intro z w hz hw
    have heq : (T.shift z) ∘ (T.shift w) = T.shift (z + w) :=
      funext (T.shift_add z w)
    rw [← heq]
    exact hz.comp hw
  · intro z hz
    have heq : (T.shift z).symm = T.shift (-z) := by
      ext ω
      apply (T.shift z).injective
      simp only [MeasurableEquiv.apply_symm_apply, T.shift_add, add_neg_cancel,
        T.shift_zero]
    rw [← heq]
    exact hz.symm _
  · exact hT

/-- The lattice restriction satisfies the additive cocycle identity in
Appendix B, `app:stscc`. -/
theorem lattice_section_add
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (T : LatticeAction d Ω) (F : Ω → Space d → Space d → ℝ)
    (hF : is_cocycle P F) (hCov : is_shift_covariant P T F)
    (z w : Lattice d) :
    ∀ᵐ ω ∂P, F ω 0 (latticeCast (z + w)) =
      F ω 0 (latticeCast z) + F (T.shift z ω) 0 (latticeCast w) := by
  obtain ⟨E, hEm, hEP, hE⟩ := hF.2
  obtain ⟨C, hCm, hCP, hC⟩ := hCov
  filter_upwards [(mem_ae_iff_prob_eq_one hEm).2 hEP,
    (mem_ae_iff_prob_eq_one hCm).2 hCP] with ω hωE hωC
  have hcast : latticeCast (z + w) = latticeCast w + latticeCast z := by
    ext i
    simp only [latticeCast, Pi.add_apply, Int.cast_add]
    exact add_comm _ _
  have hcov := hC ω hωC 0 (latticeCast w) z
  rw [zero_add, ← hcast] at hcov
  rw [← hcov]
  exact (hE ω hωE 0 (latticeCast z) (latticeCast (z + w))).symm

/-- Every lattice section inherits the edge moment order in `app:stscc`. -/
theorem lattice_sections_memLp
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P]
    (T : LatticeAction d Ω) (hT : generators_preserve P T)
    (F : Ω → Space d → Space d → ℝ)
    (hF : is_cocycle P F) (hCov : is_shift_covariant P T F)
    (p : ℝ≥0∞) (hEdge : ∀ i, MemLp (edge F i) p P) :
    ∀ z, MemLp (fun ω => F ω 0 (latticeCast z)) p P := by
  have hpres := measurePreserving_lattice_shift P T hT
  obtain ⟨E, hEm, hEP, hE⟩ := hF.2
  have hEa : ∀ᵐ ω ∂P, ω ∈ E := (mem_ae_iff_prob_eq_one hEm).2 hEP
  -- Additivity makes diagonal increments zero.
  have hzero : (fun ω => F ω 0 0) =ᵐ[P] (fun _ => (0 : ℝ)) := by
    filter_upwards [hEa] with ω hω
    have h := hE ω hω 0 0 0
    linarith only [h]
  -- Concatenation splits a path into a section and a translated section.
  have hadd : ∀ z w : Lattice d,
      (fun ω => F ω 0 (latticeCast z) + F (T.shift z ω) 0 (latticeCast w))
        =ᵐ[P] (fun ω => F ω 0 (latticeCast (z + w))) := by
    intro z w
    filter_upwards [lattice_section_add P T F hF hCov z w] with ω hω
    exact hω.symm
  apply lattice_induction
  · have hz : latticeCast (0 : Lattice d) = 0 := by
      ext i
      exact Int.cast_zero
    rw [hz]
    exact (MemLp.zero' : MemLp (fun _ : Ω => (0 : ℝ)) p P).ae_eq hzero.symm
  · intro z w hz hw
    exact (hz.add (hw.comp_measurePreserving (hpres z))).ae_eq (hadd z w)
  · intro z hz
    -- A reversed path is the negative of the path translated to its start.
    apply (hz.comp_measurePreserving (hpres (-z))).neg.ae_eq
    filter_upwards [hadd (-z) z, hzero] with ω hω hω0
    simp only [neg_add_cancel] at hω
    have hz0 : latticeCast (0 : Lattice d) = 0 := by
      ext i
      exact Int.cast_zero
    rw [hz0, hω0] at hω
    change -F (T.shift (-z) ω) 0 (latticeCast z) = F ω 0 (latticeCast (-z))
    linarith only [hω]
  · intro i
    have he : latticeCast (latticeBasis i) = basisVector i := by
      classical
      ext j
      simp only [latticeCast, latticeBasis, basisVector, Pi.single_apply]
      split_ifs <;> simp only [Int.cast_one, Int.cast_zero]
    rw [he]
    exact hEdge i

end KPZErgodicity.AppendixB

end
