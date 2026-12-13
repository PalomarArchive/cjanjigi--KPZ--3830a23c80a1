module

public import ExtremeDecomposition.Proofs.MeasurableFutureLaw
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.MarkovLaws
public import Mathlib.MeasureTheory.Integral.Lebesgue.Map

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

variable {S : Type*} [LinearOrder S] {E : S → Type*}
  [∀ s, MeasurableSpace (E s)]

/-- The chronological propagation to a cut in Dynkin (9.2), retaining its state
and imposing the intermediate rectangle events. -/
private noncomputable def toCut (p : TransitionKernels E)
    (A : ∀ s, Set (E s)) (hA : ∀ s, MeasurableSet (A s)) (s : S) :
    (t : S) → (ts : List S) → (t :: (ts ++ [s])).IsChain (· < ·) → Kernel (E t) (E s)
  | t, [], ht => p t s ht.rel
  | t, u :: us, ht => toCut p A hA s u us ht.tail ∘ₖ (p t u ht.rel).restrict (hA u)

private theorem toCut_congr (p : TransitionKernels E)
    (A B : ∀ s, Set (E s)) (hA : ∀ s, MeasurableSet (A s))
    (hB : ∀ s, MeasurableSet (B s)) (s t : S) (ts : List S)
    (ht : (t :: (ts ++ [s])).IsChain (· < ·))
    (h : ∀ u ∈ ts, A u = B u) :
    toCut p A hA s t ts ht = toCut p B hB s t ts ht := by
  induction ts generalizing t with
  | nil => rfl
  | cons u us ih =>
    change toCut p A hA s u us ht.tail ∘ₖ (p t u ht.rel).restrict (hA u) =
      toCut p B hB s u us ht.tail ∘ₖ (p t u ht.rel).restrict (hB u)
    rw [ih u ht.tail (fun v hv => h v (List.mem_cons_of_mem u hv))]
    congr 1
    ext x B hB'
    simp only [Kernel.restrict_apply' _ _ _ hB', h u List.mem_cons_self]

private theorem cylinderKernel_split (p : TransitionKernels E)
    (A : ∀ s, Set (E s)) (hA : ∀ s, MeasurableSet (A s))
    (s t : S) (ts vs : List S)
    (ht : (t :: (ts ++ s :: vs)).IsChain (· < ·))
    (hu : (t :: (ts ++ [s])).IsChain (· < ·))
    (hv : (s :: vs).IsChain (· < ·)) :
    cylinderKernel p A hA t (ts ++ s :: vs) ht =
      cylinderKernel p A hA s vs hv ∘ₖ (toCut p A hA s t ts hu).restrict (hA s) := by
  induction ts generalizing t with
  | nil => rfl
  | cons u us ih =>
    change (cylinderKernel p A hA u (us ++ s :: vs) ht.tail) ∘ₖ
        (p t u ht.rel).restrict (hA u) = _
    rw [ih u ht.tail hu.tail, Kernel.comp_assoc, Kernel.comp_restrict]
    rfl

/-- Dynkin (9.2)–(9.4): at a cut, an ordered rectangle factors as its past
indicator times the future cylinder evaluation. The cut event is included. -/
theorem ordered_cylinder_cut_integral (p : TransitionKernels E)
    (P : ProbabilityMeasure (ProcessPath E))
    (h : ∀ (t : S) (ts : List S) (ht : (t :: ts).IsChain (· < ·))
      (A : ∀ s, Set (E s)) (hA : ∀ s, MeasurableSet (A s)),
      (P : Measure (ProcessPath E)) {ω | ∀ s ∈ t :: ts, ω s ∈ A s} =
        ∫⁻ x, cylinderKernel p A hA t ts ht x univ
          ∂((P.map (processCoordinate t) : Measure (E t)).restrict (A t)))
    (s : S) (us vs : List S) (hu : (us ++ [s]).IsChain (· < ·))
    (hv : (s :: vs).IsChain (· < ·))
    (huv : (us ++ s :: vs).IsChain (· < ·))
    (A : ∀ s, Set (E s)) (hA : ∀ s, MeasurableSet (A s)) :
    (P : Measure (ProcessPath E)) {ω | ∀ t ∈ us ++ s :: vs, ω t ∈ A t} =
      ∫⁻ ω in {ω : ProcessPath E | ∀ t ∈ us ++ [s], ω t ∈ A t},
        cylinderKernel p A hA s vs hv (ω s) univ ∂(P : Measure (ProcessPath E)) := by
  classical
  let μ : Measure (ProcessPath E) := P
  have hcoord : Measurable (processCoordinate (E := E) s) := measurable_pi_apply s
  have hf := (cylinderKernel p A hA s vs hv).measurable_coe MeasurableSet.univ
  cases us with
  | nil =>
    simp only [List.nil_append] at *
    rw [h s vs hv A hA, ProbabilityMeasure.toMeasure_map P]
    simp only [List.forall_mem_singleton]
    exact setLIntegral_map (hA s) hf hcoord
  | cons t ts =>
    let C : Set (ProcessPath E) := {ω | ∀ u ∈ t :: ts, ω u ∈ A u}
    let K := toCut p A hA s t ts hu
    let ν : Measure (E s) :=
      ((P.map (processCoordinate t) : Measure (E t)).restrict (A t)).bind K
    -- Cylinder tests identify the cut-coordinate measure under the past rectangle.
    have hmap : (μ.restrict C).map (processCoordinate s) = ν := by
      ext B hB
      let A' := Function.update A s B
      have hA' : ∀ u, MeasurableSet (A' u) := by
        intro u
        by_cases he : u = s
        · subst u; simpa only [A', Function.update_self] using hB
        · simpa only [A', Function.update_of_ne he] using hA u
      have hne : ∀ u ∈ t :: ts, u ≠ s := by
        intro u hu'
        have hlt : u < s := (List.pairwise_append.mp
          (List.isChain_iff_pairwise.mp hu)).2.2 u hu' s (by simp)
        exact ne_of_lt hlt
      have hAt : A' t = A t := Function.update_of_ne (hne t List.mem_cons_self) B A
      have hAs : A' s = B := Function.update_self s B A
      have hK : toCut p A' hA' s t ts hu = K :=
        toCut_congr p A' A hA' hA s t ts hu
          (fun u hu' => Function.update_of_ne (hne u (List.mem_cons_of_mem t hu')) B A)
      have hevent : {ω : ProcessPath E | ∀ u ∈ t :: (ts ++ [s]), ω u ∈ A' u} =
          processCoordinate s ⁻¹' B ∩ C := by
        ext ω
        constructor
        · intro hw
          refine ⟨?_, ?_⟩
          · change ω s ∈ B
            rw [← hAs]
            exact hw s (by simp)
          · intro u hu'
            have hau : A' u = A u := Function.update_of_ne (hne u hu') B A
            rw [← hau]
            exact hw u (by simpa only [List.cons_append] using List.mem_append_left [s] hu')
        · rintro ⟨hs, hw⟩ u hu'
          have hmem : u ∈ (t :: ts) ++ [s] := by simpa only [List.cons_append] using hu'
          rcases List.mem_append.mp hmem with hu' | hu'
          · rw [show A' u = A u from Function.update_of_ne (hne u hu') B A]
            exact hw u hu'
          · obtain rfl := List.mem_singleton.mp hu'
            rw [hAs]
            exact hs
      rw [Measure.map_apply hcoord hB, Measure.restrict_apply (hB.preimage hcoord),
        ← hevent, h t (ts ++ [s]) hu A' hA',
        cylinderKernel_split p A' hA' s t ts [] hu hu (by simp), hK, hAt]
      simp_rw [Kernel.comp_apply' _ _ _ MeasurableSet.univ, Kernel.restrict_apply]
      simp only [cylinderKernel, measure_univ, lintegral_one, Measure.restrict_apply_univ, hAs]
      exact (Measure.bind_apply hB K.aemeasurable).symm
    -- Split the chronological kernel at the inserted cut.
    have hfull : μ {ω | ∀ u ∈ (t :: ts) ++ s :: vs, ω u ∈ A u} =
        ∫⁻ x in A s, cylinderKernel p A hA s vs hv x univ ∂ν := by
      change (P : Measure (ProcessPath E)) {ω | ∀ u ∈ t :: (ts ++ s :: vs), ω u ∈ A u} = _
      rw [h t (ts ++ s :: vs) huv A hA,
        cylinderKernel_split p A hA s t ts vs huv hu hv]
      simp_rw [Kernel.comp_apply' _ _ _ MeasurableSet.univ, Kernel.restrict_apply]
      rw [← lintegral_indicator (hA s),
        Measure.lintegral_bind K.aemeasurable (hf.indicator (hA s)).aemeasurable]
      simp_rw [lintegral_indicator (hA s)]
      rfl
    have hpast : {ω : ProcessPath E | ∀ u ∈ (t :: ts) ++ [s], ω u ∈ A u} =
        C ∩ processCoordinate s ⁻¹' A s := by
      ext ω
      simp only [List.forall_mem_append, List.forall_mem_singleton,
        Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, C, processCoordinate]
    rw [hfull, hpast, ← hmap,
      setLIntegral_map (hA s) hf hcoord,
      Measure.restrict_restrict (hA s |>.preimage hcoord), Set.inter_comm]
    rfl

/-- Dynkin (9.2)–(9.4): the defining lower integral holds for a past rectangle
and a future rectangle, inserting the cut with the whole space when absent. -/
theorem past_future_rectangle_integral (p : TransitionKernels E)
    (P : ProbabilityMeasure (ProcessPath E))
    (h : ∀ (t : S) (ts : List S) (ht : (t :: ts).IsChain (· < ·))
      (A : ∀ s, Set (E s)) (hA : ∀ s, MeasurableSet (A s)),
      (P : Measure (ProcessPath E)) {ω | ∀ s ∈ t :: ts, ω s ∈ A s} =
        ∫⁻ x, cylinderKernel p A hA t ts ht x univ
          ∂((P.map (processCoordinate t) : Measure (E t)).restrict (A t)))
    (s : S) (F : E s → ProbabilityMeasure (FuturePath E s))
    (hF : ∀ x, IsFutureLaw p s x (F x))
    (J : Finset (Iic s)) (C : ∀ t : Iic s, Set (E t.val))
    (hC : ∀ t, MeasurableSet (C t))
    (K : Finset (Ioi s)) (B : ∀ t : Ioi s, Set (E t.val))
    (hB : ∀ t, MeasurableSet (B t)) :
    (P : Measure (ProcessPath E))
        (restrictFuture s ⁻¹' (K : Set (Ioi s)).pi B ∩
          (fun ω : ProcessPath E => fun t : Iic s => ω t.val) ⁻¹' (J : Set (Iic s)).pi C) =
      ∫⁻ ω in (fun ω : ProcessPath E => fun t : Iic s => ω t.val) ⁻¹' (J : Set (Iic s)).pi C,
        (F (ω s) : Measure (FuturePath E s)) ((K : Set (Ioi s)).pi B)
        ∂(P : Measure (ProcessPath E)) := by
  classical
  -- Sort both supports, and include the cut even when it was not observed.
  let us : List S := ((J.image Subtype.val).erase s).sort (· ≤ ·)
  let vs : List S := (K.image Subtype.val).sort (· ≤ ·)
  let A (t : S) : Set (E t) := if ht : t ≤ s then
    if (⟨t, ht⟩ : Iic s) ∈ J then C ⟨t, ht⟩ else univ
    else B ⟨t, lt_of_not_ge ht⟩
  have hA (t : S) : MeasurableSet (A t) := by
    dsimp only [A]
    split
    · split
      · exact hC _
      · exact MeasurableSet.univ
    · exact hB _
  have hAp (t : Iic s) : A t.val = if t ∈ J then C t else univ := by
    exact dite_eq_left t.property
  have hAf (t : Ioi s) : A t.val = B t := by
    exact dite_eq_right (not_le.mpr t.property)
  have hus (u : S) (hu : u ∈ us) : u < s := by
    have hu' : u ≠ s ∧ ∃ t ∈ J, t.val = u := by
      simpa only [us, Finset.mem_sort, Finset.mem_erase, Finset.mem_image] using hu
    obtain ⟨hne, t, _, rfl⟩ := hu'
    exact lt_of_le_of_ne t.property hne
  have hvs (v : S) (hv : v ∈ vs) : s < v := by
    have hv' : v ∈ K.image Subtype.val := by simpa only [vs, Finset.mem_sort] using hv
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv'
    exact t.property
  have huschain : us.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hv : (s :: vs).IsChain (· < ·) := by
    apply List.isChain_iff_pairwise.mpr
    exact List.pairwise_cons.mpr ⟨hvs, (Finset.sortedLT_sort _).pairwise⟩
  have hu : (us ++ [s]).IsChain (· < ·) := by
    apply List.isChain_iff_pairwise.mpr
    apply List.pairwise_append.mpr
    exact ⟨huschain, by simp, fun u hu v hv => by
      obtain rfl := List.mem_singleton.mp hv
      exact hus u hu⟩
  have huv : (us ++ s :: vs).IsChain (· < ·) := by
    apply List.isChain_iff_pairwise.mpr
    apply List.pairwise_append.mpr
    refine ⟨huschain, List.isChain_iff_pairwise.mp hv, ?_⟩
    intro u hu v hv'
    rcases List.mem_cons.mp hv' with rfl | hv'
    · exact hus u hu
    · exact (hus u hu).trans (hvs v hv')
  have hmem (t : Ioi s) : t.val ∈ vs ↔ t ∈ K := by
    simp only [vs, Finset.mem_sort, Finset.mem_image, Subtype.val_injective.eq_iff,
      exists_eq_right]
  -- The future family has exactly the prescribed rectangle evaluations.
  have heval (x : E s) :
      (F x : Measure (FuturePath E s)) ((K : Set (Ioi s)).pi B) =
        cylinderKernel p A hA s vs hv x univ := by
    have he := hF x vs hv A hA
    simpa only [hmem, hAf, Set.pi, Finset.mem_coe] using he
  have hpast : {ω : ProcessPath E | ∀ t ∈ us ++ [s], ω t ∈ A t} =
      (fun ω : ProcessPath E => fun t : Iic s => ω t.val) ⁻¹' (J : Set (Iic s)).pi C := by
    ext ω
    constructor
    · intro hw t ht
      have ht' : t.val ∈ us ++ [s] := by
        by_cases he : t.val = s
        · exact List.mem_append_right _ (by simp only [List.mem_singleton, he])
        · apply List.mem_append_left
          simp only [us, Finset.mem_sort, Finset.mem_erase, Finset.mem_image]
          exact ⟨he, t, ht, rfl⟩
      have he := hw t.val ht'
      rw [hAp t, ite_eq_left (show t ∈ J from ht)] at he
      exact he
    · intro hw u hu'
      have hule : u ≤ s := by
        rcases List.mem_append.mp hu' with hu' | hu'
        · exact (hus u hu').le
        · obtain rfl := List.mem_singleton.mp hu'; exact le_rfl
      rw [hAp ⟨u, hule⟩]
      split_ifs with hj
      · exact hw _ hj
      · exact Set.mem_univ _
  have hfuture : {ω : ProcessPath E | ∀ t ∈ vs, ω t ∈ A t} =
      restrictFuture s ⁻¹' (K : Set (Ioi s)).pi B := by
    ext ω
    constructor
    · intro hw t ht
      simpa only [hAf t, restrictFuture] using hw t.val ((hmem t).mpr ht)
    · intro hw t ht
      have hst := hvs t ht
      simpa only [hAf ⟨t, hst⟩, restrictFuture] using hw ⟨t, hst⟩ ((hmem ⟨t, hst⟩).mp ht)
  have hfull : {ω : ProcessPath E | ∀ t ∈ us ++ s :: vs, ω t ∈ A t} =
      restrictFuture s ⁻¹' (K : Set (Ioi s)).pi B ∩
        (fun ω : ProcessPath E => fun t : Iic s => ω t.val) ⁻¹' (J : Set (Iic s)).pi C := by
    rw [← hpast, ← hfuture]
    ext ω
    simp only [List.forall_mem_append, List.forall_mem_cons,
      Set.mem_ofPred_eq, Set.mem_inter_iff]
    tauto
  have hcut := ordered_cylinder_cut_integral p P h s us vs hu hv huv A hA
  rw [hfull, hpast] at hcut
  simpa only [heval] using hcut

end ExtremeDecomposition

end
