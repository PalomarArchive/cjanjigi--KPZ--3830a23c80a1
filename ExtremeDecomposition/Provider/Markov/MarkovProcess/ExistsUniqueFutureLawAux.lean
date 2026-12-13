module

public import ExtremeDecomposition.Proofs.EntranceFiniteDimensions
public import ExtremeDecomposition.Proofs.OrderedCylinders
public import ExtremeDecomposition.Frozen.Markov.MarkovProcess.FuturePath
public import PathLaws.Extension.Provider.KolmogorovExtension

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

/-- Dynkin (9.2): restriction to the strict future preserves the transition
identities. -/
theorem futureTransitions_isMarkov {S : Type*} [LinearOrder S]
    {E : S → Type*} [∀ t, MeasurableSpace (E t)]
    (p : TransitionKernels E) (hp : IsMarkovTransitionFunction p) (s : S) :
    IsMarkovTransitionFunction
      (fun (t u : Ioi s) h => p t.val u.val h) := by
  exact ⟨fun t u h => hp.1 t.val u.val h,
    fun t u v htu huv => hp.2 t.val u.val v.val htu huv⟩

/-- Dynkin (9.2): the rows starting at a fixed state form a coherent entrance
law on the strict future. -/
theorem futureEntrance_coherent {S : Type*} [LinearOrder S]
    {E : S → Type*} [∀ t, MeasurableSpace (E t)]
    (p : TransitionKernels E) (hp : IsMarkovTransitionFunction p)
    (s : S) (x : E s) :
    ∀ (t u : Ioi s) (h : t < u),
      (p s t.val t.property x).bind (p t.val u.val h) = p s u.val u.property x := by
  intro t u h
  -- Chapman–Kolmogorov identifies the mixture of two consecutive rows.
  have hcomp := congrArg (fun k : Kernel (E s) (E u.val) => k x)
    (hp.2 s t.val u.val t.property h)
  exact hcomp.symm

/-- Dynkin (9.2): Kolmogorov extension supplies the path measure for the
entrance marginals on the strict future, including an empty future. -/
theorem exists_futureEntrance_extension {S : Type*} [LinearOrder S]
    {E : S → Type*} [∀ t, MeasurableSpace (E t)] [∀ t, StandardBorelSpace (E t)]
    (p : TransitionKernels E) (hp : IsMarkovTransitionFunction p)
    (s : S) (x : E s) :
    ∃ Q : ProbabilityMeasure (FuturePath E s),
      IsProjectiveLimit (Q : Measure (FuturePath E s))
        (entranceFiniteMeasure (fun (t u : Ioi s) h => p t.val u.val h)
          (fun t => ⟨p s t.val t.property x, (hp.1 s t.val t.property).isProbabilityMeasure x⟩)) := by
  let q : TransitionKernels (fun t : Ioi s => E t.val) :=
    fun t u h => p t.val u.val h
  let ν (t : Ioi s) : ProbabilityMeasure (E t.val) :=
    ⟨p s t.val t.property x, (hp.1 s t.val t.property).isProbabilityMeasure x⟩
  -- The entrance family is projective and every finite marginal has mass one.
  have hq : IsMarkovTransitionFunction q := futureTransitions_isMarkov p hp s
  have hν : ∀ (t u : Ioi s) (h : t < u),
      (ν t : Measure (E t.val)).bind (q t u h) = (ν u : Measure (E u.val)) :=
    futureEntrance_coherent p hp s x
  have hprob := entranceFiniteMeasure_isProbability q hq ν
  have : ∀ J, IsProbabilityMeasure (entranceFiniteMeasure q ν J) := hprob
  have hprojective := entranceFiniteMeasure_projective q hq ν hν
  -- Apply the sealed standard-Borel extension theorem to this family.
  obtain ⟨μ, hμ, _⟩ := PathLaws.existsUnique_projective_limit_probability_measure_provider
    (Ioi s) (fun t => E t.val) (entranceFiniteMeasure q ν) hprojective
  exact ⟨⟨μ, hμ.1⟩, hμ.2⟩

/-- Dynkin (9.2): reindexing future times leaves the chronological cylinder
kernel unchanged. -/
theorem cylinderKernel_future {S : Type*} [LinearOrder S]
    {E : S → Type*} [∀ t, MeasurableSpace (E t)]
    (p : TransitionKernels E) (s : S) (A : ∀ t, Set (E t))
    (hA : ∀ t, MeasurableSet (A t)) (t : Ioi s) (ts : List (Ioi s))
    (ht : (t :: ts).IsChain (· < ·)) :
    cylinderKernel (fun (u v : Ioi s) h => p u.val v.val h)
      (fun u => A u.val) (fun u => hA u.val) t ts ht =
    cylinderKernel p A hA t.val (ts.map Subtype.val)
      ((List.isChain_map Subtype.val).2 ht) := by
  induction ts generalizing t with
  | nil => rfl
  | cons u ts ih =>
    change cylinderKernel _ _ _ u ts ht.tail ∘ₖ _ =
      cylinderKernel _ _ _ u.val (ts.map Subtype.val) _ ∘ₖ _
    rw [ih u ht.tail]

/-- Dynkin (9.2): the extension of the entrance family has the prescribed
ordered rectangle evaluations in the original time notation. -/
theorem futureEntrance_extension_rectangle {S : Type*} [LinearOrder S]
    {E : S → Type*} [∀ t, MeasurableSpace (E t)]
    (p : TransitionKernels E) (hp : IsMarkovTransitionFunction p)
    (s : S) (x : E s) (Q : ProbabilityMeasure (FuturePath E s))
    (hQ : IsProjectiveLimit (Q : Measure (FuturePath E s))
      (entranceFiniteMeasure (fun (t u : Ioi s) h => p t.val u.val h)
        (fun t => ⟨p s t.val t.property x, (hp.1 s t.val t.property).isProbabilityMeasure x⟩)))
    (ts : List (Ioi s)) (ht : ts.IsChain (· < ·))
    (A : ∀ t, Set (E t)) (hA : ∀ t, MeasurableSet (A t))
    (hst : (s :: ts.map Subtype.val).IsChain (· < ·)) :
    (Q : Measure (FuturePath E s)) {y | ∀ t ∈ ts, y t ∈ A t.val} =
      cylinderKernel p A hA s (ts.map Subtype.val) hst x univ := by
  classical
  let : DecidableEq (Ioi s) := LinearOrder.toDecidableEq
  cases ts with
  | nil =>
    -- The empty rectangle has mass one, as does the discard kernel.
    simp only [List.not_mem_nil, IsEmpty.forall_iff, implies_true,
      ofPred_true, List.map_nil, cylinderKernel, measure_univ]
  | cons t ts =>
    let q : TransitionKernels (fun t : Ioi s => E t.val) :=
      fun t u h => p t.val u.val h
    let ν (t : Ioi s) : ProbabilityMeasure (E t.val) :=
      ⟨p s t.val t.property x, (hp.1 s t.val t.property).isProbabilityMeasure x⟩
    have hq := futureTransitions_isMarkov p hp s
    have hrect : MeasurableSet
        {z : (u : (t :: ts).toFinset) → E u.val.val | ∀ u, z u ∈ A u.val.val} :=
      MeasurableSet.univ_pi' (fun u => hA u.val.val)
    have hevent : {y : FuturePath E s | ∀ u ∈ t :: ts, y u ∈ A u.val} =
        cylinder (t :: ts).toFinset
          {z : (u : (t :: ts).toFinset) → E u.val.val | ∀ u, z u ∈ A u.val.val} := by
      ext y
      simp only [cylinder, mem_preimage, mem_ofPred_eq, List.mem_toFinset,
        Subtype.forall, Finset.restrict]
    -- Evaluate the projective marginal using its ordered entrance formula.
    rw [hevent, hQ.measure_cylinder _ hrect]
    change entranceFiniteMeasure q ν (t :: ts).toFinset
      {z | ∀ u : (t :: ts).toFinset, z u ∈ A u.val.val} = _
    have hfinite := entranceFiniteMeasure_ordered_rectangle q hq ν t ts ht
      (fun u => A u.val) (fun u => hA u.val)
    refine hfinite.trans ?_
    change (∫⁻ z, cylinderKernel (fun (u v : Ioi s) h => p u.val v.val h)
      (fun u => A u.val) (fun u => hA u.val) t ts ht z univ
      ∂((p s t.val t.property x).restrict (A t.val))) = _
    rw [cylinderKernel_future p s A hA t ts ht]
    -- The first entrance row is the transition from the fixed starting state.
    change _ = (cylinderKernel p A hA t.val (ts.map Subtype.val) _ ∘ₖ
      (p s t.val hst.rel).restrict (hA t.val)) x univ
    rw [Kernel.comp_apply' _ _ _ MeasurableSet.univ, Kernel.restrict_apply]

end ExtremeDecomposition

end
