module

public import Mathlib.Topology.Bases
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.PiSystem

/-! A countable open basis closed under finite intersections, for the probability foundations
used in `app:RDS` and `def-mu`. -/

@[expose] public section

open MeasureTheory TopologicalSpace Filter Set Topology

namespace PathLaws

variable (X : Type*) [TopologicalSpace X] [SecondCountableTopology X]

/-- Finite intersections of the countable open basis, including the empty intersection.
This is the open pi-system used in the foundations of `app:RDS`. -/
noncomputable def countablePiBasis : Set (Set X) :=
  range (fun s : Finset (countableBasis X) => ⋂ b ∈ s, (b : Set X))

/-- The finite-intersection basis in `app:RDS` is countable. -/
theorem countable_countablePiBasis : (countablePiBasis X).Countable :=
  countable_range _

/-- The finite-intersection basis in `app:RDS` contains the whole space. -/
theorem univ_mem_countablePiBasis : univ ∈ countablePiBasis X := by
  exact ⟨∅, by simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ]⟩

/-- The open pi-system in `app:RDS` is closed under intersections, even empty ones. -/
theorem inter_mem_countablePiBasis {s t : Set X}
    (hs : s ∈ countablePiBasis X) (ht : t ∈ countablePiBasis X) :
    s ∩ t ∈ countablePiBasis X := by
  classical
  obtain ⟨a, rfl⟩ := hs
  obtain ⟨b, rfl⟩ := ht
  refine ⟨a ∪ b, ?_⟩
  ext x
  simp only [mem_iInter, Finset.mem_union, or_imp, forall_and, mem_inter_iff]

/-- Finite intersections preserve the countable open basis, as used in `app:RDS`. -/
theorem isTopologicalBasis_countablePiBasis : IsTopologicalBasis (countablePiBasis X) := by
  -- Finite intersections are open and singleton intersections refine the original basis.
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨s, rfl⟩
    exact isOpen_biInter_finset fun b _ => isOpen_of_mem_countableBasis b.property
  intro x u hx hu
  obtain ⟨b, hb, hxb, hbu⟩ := (isBasis_countableBasis X).isOpen_iff.mp hu x hx
  refine ⟨b, ?_, hxb, hbu⟩
  exact ⟨{⟨b, hb⟩}, by simp only [Finset.mem_singleton, iInter_iInter_eq_left]⟩

/-- The finite-intersection basis is a pi-system for the measure arguments in `app:RDS`. -/
theorem isPiSystem_countablePiBasis : IsPiSystem (countablePiBasis X) :=
  fun _ hs _ ht _ => inter_mem_countablePiBasis X hs ht

/-- The countable pi-system refines every open neighborhood, as needed in `def-mu`. -/
theorem exists_countablePiBasis_subset {u : Set X} (hu : IsOpen u) {x : X} (hx : x ∈ u) :
    ∃ s ∈ countablePiBasis X, s ∈ 𝓝 x ∧ s ⊆ u := by
  obtain ⟨s, hs, hxs, hsu⟩ := (isTopologicalBasis_countablePiBasis X).isOpen_iff.mp hu x hx
  exact ⟨s, hs, ((isTopologicalBasis_countablePiBasis X).isOpen hs).mem_nhds hxs, hsu⟩

/-- The countable pi-system generates the Borel field, as used in `app:RDS`. -/
theorem borel_eq_generateFrom_countablePiBasis :
    borel X = MeasurableSpace.generateFrom (countablePiBasis X) :=
  (isTopologicalBasis_countablePiBasis X).borel_eq_generateFrom

end PathLaws
