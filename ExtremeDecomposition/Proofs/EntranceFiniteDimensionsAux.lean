module

public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.CylinderKernel
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.IsMarkovTransitionFunction
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.Data.Finset.Sort

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace ExtremeDecomposition

variable {S : Type*} [LinearOrder S] {E : S → Type*}
  [∀ s, MeasurableSpace (E s)]

/-- The chronological finite kernel product in Dynkin (9.2), retaining every
future coordinate in an iterated product. -/
noncomputable def entranceTailKernel (p : TransitionKernels E) :
    (s : S) → (ts : List S) → (s :: ts).IsChain (· < ·) →
      Kernel (E s) (List.TProd E ts)
  | s, [], _ => Kernel.discard (E s)
  | s, t :: ts, ht =>
      (Kernel.id ×ₖ entranceTailKernel p t ts ht.tail) ∘ₖ p s t ht.rel

/-- Dynkin (9.2): a finite product of probability transition kernels has mass one. -/
theorem entranceTailKernel_isMarkov (p : TransitionKernels E)
    (hp : IsMarkovTransitionFunction p) (s : S) (ts : List S)
    (ht : (s :: ts).IsChain (· < ·)) :
    IsMarkovKernel (entranceTailKernel p s ts ht) := by
  induction ts generalizing s with
  | nil => exact inferInstanceAs (IsMarkovKernel (Kernel.discard (E s)))
  | cons t ts ih =>
    have := hp.1 s t ht.rel
    have := ih t ht.tail
    exact inferInstanceAs
      (IsMarkovKernel ((Kernel.id ×ₖ entranceTailKernel p t ts ht.tail) ∘ₖ p s t ht.rel))

/-- Dynkin (9.2): evaluation of the ordered finite kernel product on a rectangle
is the recursively defined cylinder kernel. -/
theorem entranceTailKernel_tprod (p : TransitionKernels E)
    (hp : IsMarkovTransitionFunction p) (A : ∀ s, Set (E s))
    (hA : ∀ s, MeasurableSet (A s)) (s : S) (ts : List S)
    (ht : (s :: ts).IsChain (· < ·)) (x : E s) :
    entranceTailKernel p s ts ht x (Set.tprod ts A) =
      cylinderKernel p A hA s ts ht x univ := by
  induction ts generalizing s with
  | nil =>
    change (Kernel.discard (E s) x) univ = (Kernel.discard (E s) x) univ
    exact (measure_univ (μ := Kernel.discard (E s) x)).trans measure_univ.symm
  | cons t ts ih =>
    have := hp.1 s t ht.rel
    have := entranceTailKernel_isMarkov p hp t ts ht.tail
    change ((Kernel.id ×ₖ entranceTailKernel p t ts ht.tail) ∘ₖ p s t ht.rel) x
      (A t ×ˢ Set.tprod ts A) = _
    rw [Kernel.comp_apply' _ _ _ ((hA t).prod (.tProd ts hA))]
    change _ = (cylinderKernel p A hA t ts ht.tail ∘ₖ
      (p s t ht.rel).restrict (hA t)) x univ
    rw [Kernel.comp_apply' _ _ _ .univ, Kernel.restrict_apply]
    simp_rw [Kernel.prod_apply_prod, Kernel.id_apply,
      Measure.dirac_apply' _ (hA t), ih t ht.tail]
    rw [← lintegral_indicator (hA t)]
    congr 1
    funext y
    simpa only [Pi.one_apply, one_mul] using
      ((A t).indicator_mul_left (1 : E t → ℝ≥0∞)
        (fun z => cylinderKernel p A hA t ts ht.tail z univ) (i := y)).symm

/-- The finite-dimensional measure prescribed by Dynkin (10.1), with terminal
exit law equal to one, on an ordered iterated product. -/
noncomputable def entranceListMeasure (p : TransitionKernels E)
    (ν : (t : S) → ProbabilityMeasure (E t)) :
    (ts : List S) → ts.IsChain (· < ·) → Measure (List.TProd E ts)
  | [], _ => Measure.dirac PUnit.unit
  | t :: ts, ht => (ν t : Measure (E t)).bind
      (Kernel.id ×ₖ entranceTailKernel p t ts ht)

/-- Dynkin (10.1), with exit law one: every ordered finite-dimensional measure
is a probability measure, including the empty product. -/
theorem entranceListMeasure_isProbability (p : TransitionKernels E)
    (hp : IsMarkovTransitionFunction p) (ν : (t : S) → ProbabilityMeasure (E t))
    (ts : List S) (ht : ts.IsChain (· < ·)) :
    IsProbabilityMeasure (entranceListMeasure p ν ts ht) := by
  cases ts with
  | nil => exact inferInstanceAs (IsProbabilityMeasure (Measure.dirac PUnit.unit))
  | cons t ts =>
    have := entranceTailKernel_isMarkov p hp t ts ht
    change IsProbabilityMeasure ((ν t : Measure (E t)).bind
      (Kernel.id ×ₖ entranceTailKernel p t ts ht))
    exact isProbabilityMeasure_bind (Kernel.aemeasurable _)
      (Filter.Eventually.of_forall (fun _ => inferInstance))

/-- Dynkin (10.1), with exit law one: an ordered rectangle is evaluated by
integrating the future cylinder kernel over the entrance event. -/
theorem entranceListMeasure_tprod (p : TransitionKernels E)
    (hp : IsMarkovTransitionFunction p) (ν : (t : S) → ProbabilityMeasure (E t))
    (A : ∀ s, Set (E s)) (hA : ∀ s, MeasurableSet (A s))
    (t : S) (ts : List S) (ht : (t :: ts).IsChain (· < ·)) :
    entranceListMeasure p ν (t :: ts) ht (Set.tprod (t :: ts) A) =
      ∫⁻ x, cylinderKernel p A hA t ts ht x univ ∂((ν t : Measure (E t)).restrict (A t)) := by
  have := entranceTailKernel_isMarkov p hp t ts ht
  change ((ν t : Measure (E t)).bind
    (Kernel.id ×ₖ entranceTailKernel p t ts ht)) (A t ×ˢ Set.tprod ts A) = _
  rw [Measure.bind_apply ((hA t).prod (.tProd ts hA))
    (Kernel.aemeasurable _)]
  simp_rw [Kernel.prod_apply_prod, Kernel.id_apply, Measure.dirac_apply' _ (hA t),
    entranceTailKernel_tprod p hp A hA]
  rw [← lintegral_indicator (hA t)]
  congr 1
  funext y
  simpa only [Pi.one_apply, one_mul] using
    ((A t).indicator_mul_left (1 : E t → ℝ≥0∞)
      (fun z => cylinderKernel p A hA t ts ht z univ) (i := y)).symm

/-- Dynkin (9.1)–(9.2): deleting a universal intermediate event composes its two
transitions; deleting the last event uses mass one. -/
theorem cylinderKernel_delete (p : TransitionKernels E)
    (hp : IsMarkovTransitionFunction p) (A : ∀ s, Set (E s))
    (hA : ∀ s, MeasurableSet (A s)) (s t : S) (ts : List S)
    (ht : (s :: t :: ts).IsChain (· < ·)) (hAt : A t = univ)
    (hs : (s :: ts).IsChain (· < ·)) :
    cylinderKernel p A hA s (t :: ts) ht = cylinderKernel p A hA s ts hs := by
  have hrestrict : (p s t ht.rel).restrict (hA t) = p s t ht.rel := by
    ext x B hB
    rw [Kernel.restrict_apply, hAt, Measure.restrict_univ]
  cases ts with
  | nil =>
    have := hp.1 s t ht.rel
    change Kernel.discard (E t) ∘ₖ (p s t ht.rel).restrict (hA t) = Kernel.discard (E s)
    rw [hrestrict, Kernel.comp_discard]
  | cons u us =>
    change (cylinderKernel p A hA u us ht.tail.tail ∘ₖ
      (p t u ht.tail.rel).restrict (hA u)) ∘ₖ (p s t ht.rel).restrict (hA t) =
      cylinderKernel p A hA u us hs.tail ∘ₖ (p s u hs.rel).restrict (hA u)
    rw [hrestrict, Kernel.comp_assoc, Kernel.comp_restrict, ← hp.2 s t u ht.rel ht.tail.rel]

/-- Dynkin (9.2): restricting an ordered product to a sublist is equivalent to
setting the omitted rectangle events equal to the whole space. -/
theorem cylinderKernel_sublist (p : TransitionKernels E)
    (hp : IsMarkovTransitionFunction p) (A : ∀ s, Set (E s))
    (hA : ∀ s, MeasurableSet (A s)) {us ts : List S} (hsub : us.Sublist ts)
    (s : S) (ht : (s :: ts).IsChain (· < ·))
    (hu : (s :: us).IsChain (· < ·))
    (hfull : ∀ t ∈ ts, t ∉ us → A t = univ) :
    cylinderKernel p A hA s ts ht = cylinderKernel p A hA s us hu := by
  induction hsub generalizing s with
  | slnil => rfl
  | @cons us ts t hsub ih =>
    have hnodup : (t :: ts).Nodup :=
      (List.isChain_iff_pairwise.mp ht.tail).nodup
    have hnot : t ∉ us := fun h => hnodup.notMem (hsub.subset h)
    have hchain : (s :: ts).IsChain (· < ·) :=
      ht.sublist ((List.Sublist.refl ts).cons t |>.cons_cons s)
    rw [cylinderKernel_delete p hp A hA s t ts ht
      (hfull t List.mem_cons_self hnot) hchain]
    exact ih s hchain hu (fun u hut hnu => hfull u (List.mem_cons_of_mem t hut) hnu)
  | @cons_cons us ts t hsub ih =>
    have hnodup : (t :: ts).Nodup :=
      (List.isChain_iff_pairwise.mp ht.tail).nodup
    have htail : ∀ u ∈ ts, u ∉ us → A u = univ := by
      intro u hut hnu
      apply hfull u (List.mem_cons_of_mem t hut)
      simp only [List.mem_cons, not_or]
      exact ⟨fun heq => hnodup.notMem (heq ▸ hut), hnu⟩
    change cylinderKernel p A hA t ts ht.tail ∘ₖ (p s t ht.rel).restrict (hA t) =
      cylinderKernel p A hA t us hu.tail ∘ₖ (p s t hu.rel).restrict (hA t)
    rw [ih t ht.tail hu.tail htail]

/-- Dynkin (10.1): deleting the first universal event uses the entrance-law
identity to replace its propagated marginal by the next entrance measure. -/
theorem entranceListMeasure_delete_head (p : TransitionKernels E)
    (hp : IsMarkovTransitionFunction p) (ν : (t : S) → ProbabilityMeasure (E t))
    (hν : ∀ s t (hst : s < t),
      (ν s : Measure (E s)).bind (p s t hst) = (ν t : Measure (E t)))
    (A : ∀ s, Set (E s)) (hA : ∀ s, MeasurableSet (A s))
    (s t : S) (ts : List S) (ht : (s :: t :: ts).IsChain (· < ·))
    (hAs : A s = univ) :
    entranceListMeasure p ν (s :: t :: ts) ht (Set.tprod (s :: t :: ts) A) =
      entranceListMeasure p ν (t :: ts) ht.tail (Set.tprod (t :: ts) A) := by
  -- Integrate the first transition against its entrance marginal.
  have htail : (t :: ts).IsChain (· < ·) := ht.tail
  change _ = entranceListMeasure p ν (t :: ts) htail (Set.tprod (t :: ts) A)
  rw [entranceListMeasure_tprod p hp ν A hA s (t :: ts) ht, hAs, Measure.restrict_univ,
    entranceListMeasure_tprod p hp ν A hA t ts htail, ← lintegral_indicator (hA t),
    ← hν s t ht.rel,
    Measure.lintegral_bind (Kernel.aemeasurable _)
      (((cylinderKernel p A hA t ts ht.tail).measurable_coe .univ).indicator (hA t)).aemeasurable]
  apply lintegral_congr
  intro x
  change (cylinderKernel p A hA t ts ht.tail ∘ₖ
    (p s t ht.rel).restrict (hA t)) x univ = _
  rw [Kernel.comp_apply' _ _ _ .univ, Kernel.restrict_apply, lintegral_indicator (hA t)]

/-- Dynkin (9.2) and (10.1): deleting arbitrary coordinates is obtained by
successive first, intermediate, and terminal deletions. -/
theorem entranceListMeasure_sublist (p : TransitionKernels E)
    (hp : IsMarkovTransitionFunction p) (ν : (t : S) → ProbabilityMeasure (E t))
    (hν : ∀ s t (hst : s < t),
      (ν s : Measure (E s)).bind (p s t hst) = (ν t : Measure (E t)))
    (A : ∀ s, Set (E s)) (hA : ∀ s, MeasurableSet (A s))
    {us ts : List S} (hsub : us.Sublist ts)
    (ht : ts.IsChain (· < ·)) (hu : us.IsChain (· < ·))
    (hfull : ∀ t ∈ ts, t ∉ us → A t = univ) :
    entranceListMeasure p ν ts ht (Set.tprod ts A) =
      entranceListMeasure p ν us hu (Set.tprod us A) := by
  induction hsub with
  | slnil => rfl
  | @cons us ts t hsub ih =>
    have hnodup : (t :: ts).Nodup := (List.isChain_iff_pairwise.mp ht).nodup
    have hnot : t ∉ us := fun h => hnodup.notMem (hsub.subset h)
    have hAt := hfull t List.mem_cons_self hnot
    cases ts with
    | nil =>
      cases hsub
      have := entranceListMeasure_isProbability p hp ν [t] ht
      have := entranceListMeasure_isProbability p hp ν [] hu
      change entranceListMeasure p ν [t] ht (A t ×ˢ univ) = _
      rw [hAt, univ_prod_univ]
      change entranceListMeasure p ν [t] ht univ = entranceListMeasure p ν [] hu univ
      exact measure_univ.trans measure_univ.symm
    | cons u ts =>
      rw [entranceListMeasure_delete_head p hp ν hν A hA t u ts ht hAt]
      exact ih ht.tail hu (fun s hs hns => hfull s (List.mem_cons_of_mem t hs) hns)
  | @cons_cons us ts t hsub ih =>
    -- With the first coordinate retained, use the future-product deletion identity.
    have hnodup : (t :: ts).Nodup := (List.isChain_iff_pairwise.mp ht).nodup
    have htail : ∀ u ∈ ts, u ∉ us → A u = univ := by
      intro u hut hnu
      apply hfull u (List.mem_cons_of_mem t hut)
      simp only [List.mem_cons, not_or]
      exact ⟨fun heq => hnodup.notMem (heq ▸ hut), hnu⟩
    rw [entranceListMeasure_tprod p hp ν A hA, entranceListMeasure_tprod p hp ν A hA,
      cylinderKernel_sublist p hp A hA hsub t ht hu htail]

end ExtremeDecomposition

end
