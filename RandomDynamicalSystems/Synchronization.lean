module

public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-! Dense tail visits and synchronization identify a common target by Baire's theorem. -/

@[expose] public section

namespace RandomDynamicalSystems

open Set Filter
open scoped NNReal Topology

/-- The dense open tail unions in `syn=>uniq` contradict synchronization if their target differs. -/
theorem eq_of_dense_tail_visits
    {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    (K : Set X) (hK : IsCompact K) (hKne : K.Nonempty)
    (T : Set ℝ≥0) (ψ : ℝ≥0 → X → X) (u : ℝ≥0 → X) (a b : X)
    (hvisits : ∀ U ∈ TopologicalSpace.countableBasis X, (K ∩ U).Nonempty →
      ∀ N : ℕ, ∃ t ∈ T, (N : ℝ≥0) ≤ t ∧ u t ∈ K ∩ U)
    (hgraph : ∀ t ∈ T, ψ t (u t) = a)
    (hcont : ∀ t ∈ T, Continuous (ψ t))
    (hsync : ∀ x ∈ K, Tendsto (fun t => dist (ψ t x) b)
      (atTop ⊓ 𝓟 T) (𝓝 0)) : a = b := by
  classical
  by_contra hab
  let ε := dist a b / 2
  have hε : 0 < ε := half_pos (dist_pos.mpr hab)
  have hεab : ε < dist a b := half_lt_self (dist_pos.mpr hab)
  let : CompleteSpace K := hK.isComplete.completeSpace_coe
  let : Nonempty K := hKne.to_subtype
  let bad (N : ℕ) : Set K :=
    ⋃ t : {t : ℝ≥0 // t ∈ T ∧ (N : ℝ≥0) ≤ t},
      {x : K | ε < dist (ψ t.1 x.1) b}
  -- Continuity makes every tail union relatively open in the compact support.
  have hopen (N : ℕ) : IsOpen (bad N) := by
    apply isOpen_iUnion
    intro t
    exact isOpen_lt continuous_const
      (((hcont t.1 t.2.1).comp continuous_subtype_val).dist continuous_const)
  -- Visits in each relative basic open set make every tail union dense.
  have hdense (N : ℕ) : Dense (bad N) := by
    apply dense_iff_inter_open.mpr
    intro U hU ⟨x, hx⟩
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨W, hW, hxW, hWV⟩ :=
      (TopologicalSpace.isBasis_countableBasis X).exists_subset_of_mem_open hx hV
    obtain ⟨t, htT, htN, htu⟩ := hvisits W hW ⟨x.1, x.2, hxW⟩ N
    refine ⟨⟨u t, htu.1⟩, hWV htu.2, ?_⟩
    apply mem_iUnion.mpr
    refine ⟨⟨t, htT, htN⟩, ?_⟩
    change ε < dist (ψ t (u t)) b
    rw [hgraph t htT]
    exact hεab
  -- Baire gives a single basin point lying in every bad tail.
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen hopen hdense).nonempty
  have hsmall : ∀ᶠ t in atTop ⊓ 𝓟 T, dist (ψ t x.1) b < ε :=
    (tendsto_order.mp (hsync x.1 x.2)).2 ε hε
  obtain ⟨s, hs⟩ := eventually_atTop.mp (eventually_inf_principal.mp hsmall)
  obtain ⟨N, hN⟩ := exists_nat_ge s
  have hxN : x ∈ bad N := mem_iInter.mp hx N
  obtain ⟨t, htx⟩ := mem_iUnion.mp hxN
  exact (not_lt_of_ge (hs t.1 (hN.trans t.2.2) t.2.1).le) htx

end RandomDynamicalSystems

end
