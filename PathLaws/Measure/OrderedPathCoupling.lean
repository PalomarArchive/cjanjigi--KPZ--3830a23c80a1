module

public import PathLaws.Measure.OrderedPathCouplingAux
public import PathLaws.Measure.OrderedQuantile
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Ordered

/-!
# Ordered couplings on finite meshes and continuous paths

Shared uniform levels couple ordered real transition kernels. Iteration retains the
entire finite history. Compactness of couplings with fixed marginals then imposes order
on a countable dense mesh, and continuity extends it to every time.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace PathLaws

private instance : IsProbabilityMeasure
    (volume.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ)) := by
  constructor
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioo).comap_apply]
  simp only [Subtype.range_coe, image_univ, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

/-- The common-uniform quantile coupling of two real probability kernels. Its dependence
on the input is measurable by rational CDF tests. This is the one-step construction
used for ordered finite meshes in `lm:Q-mono`. -/
noncomputable def orderedQuantileCoupling {A : Type*} [MeasurableSpace A]
    (κ η : Kernel A ℝ) [IsMarkovKernel κ] [IsMarkovKernel η] : Kernel A (ℝ × ℝ) :=
  (Kernel.id ×ₖ Kernel.const A (volume.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ))).map
    (fun p : A × Ioo (0 : ℝ) 1 => (orderedQuantile (κ p.1) p.2, orderedQuantile (η p.1) p.2))

private theorem measurable_quantile_pair {A : Type*} [MeasurableSpace A]
    (κ η : Kernel A ℝ) [IsMarkovKernel κ] [IsMarkovKernel η] :
    Measurable (fun p : A × Ioo (0 : ℝ) 1 =>
      (orderedQuantile (κ p.1) p.2, orderedQuantile (η p.1) p.2)) :=
  (measurable_orderedQuantile κ).prodMk (measurable_orderedQuantile η)

private theorem measurable_quantile_at (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Measurable (orderedQuantile μ) :=
  (measurable_orderedQuantile (Kernel.const Unit μ)).comp
    (show Measurable (fun u : Ioo (0 : ℝ) 1 => ((), u)) from
      measurable_const.prodMk measurable_id)

/-- At each input the quantile coupling is the pushforward of one interior uniform
level by the two inverse CDFs. This is its sampling formula in `lm:Q-mono`. -/
theorem orderedQuantileCoupling_apply {A : Type*} [MeasurableSpace A]
    (κ η : Kernel A ℝ) [IsMarkovKernel κ] [IsMarkovKernel η] (a : A) :
    orderedQuantileCoupling κ η a =
      (volume.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ)).map
        (fun u => (orderedQuantile (κ a) u, orderedQuantile (η a) u)) := by
  rw [orderedQuantileCoupling, Kernel.map_apply _ (measurable_quantile_pair κ η),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map (measurable_quantile_pair κ η) measurable_prodMk_left]
  rfl

/-- The quantile coupling is a probability kernel. This is the normalization needed
to iterate the finite-mesh construction in `lm:Q-mono`. -/
instance orderedQuantileCoupling_isMarkovKernel {A : Type*} [MeasurableSpace A]
    (κ η : Kernel A ℝ) [IsMarkovKernel κ] [IsMarkovKernel η] :
    IsMarkovKernel (orderedQuantileCoupling κ η) := by
  unfold orderedQuantileCoupling
  exact Kernel.IsMarkovKernel.map
    (Kernel.id ×ₖ Kernel.const A (volume.comap ((↑) : Ioo (0 : ℝ) 1 → ℝ)))
    (measurable_quantile_pair κ η)

/-- The first marginal of the shared-uniform quantile coupling is the first kernel,
by the inverse transform theorem. This identifies the lower marginal in `lm:Q-mono`. -/
theorem fst_orderedQuantileCoupling {A : Type*} [MeasurableSpace A]
    (κ η : Kernel A ℝ) [IsMarkovKernel κ] [IsMarkovKernel η] :
    (orderedQuantileCoupling κ η).fst = κ := by
  ext a : 1
  rw [Kernel.fst_apply, orderedQuantileCoupling_apply]
  have hm : Measurable (fun u : Ioo (0 : ℝ) 1 =>
      (orderedQuantile (κ a) u, orderedQuantile (η a) u)) :=
    (measurable_quantile_at (κ a)).prodMk (measurable_quantile_at (η a))
  rw [Measure.map_map measurable_fst hm]
  exact map_orderedQuantile (κ a)

/-- The second marginal of the shared-uniform quantile coupling is the second kernel,
by the inverse transform theorem. This identifies the upper marginal in `lm:Q-mono`. -/
theorem snd_orderedQuantileCoupling {A : Type*} [MeasurableSpace A]
    (κ η : Kernel A ℝ) [IsMarkovKernel κ] [IsMarkovKernel η] :
    (orderedQuantileCoupling κ η).snd = η := by
  ext a : 1
  rw [Kernel.snd_apply, orderedQuantileCoupling_apply]
  have hm : Measurable (fun u : Ioo (0 : ℝ) 1 =>
      (orderedQuantile (κ a) u, orderedQuantile (η a) u)) :=
    (measurable_quantile_at (κ a)).prodMk (measurable_quantile_at (η a))
  rw [Measure.map_map measurable_snd hm]
  exact map_orderedQuantile (η a)

/-- Reversed CDF order makes the shared-uniform coupling ordered almost surely.
This is the one-step order comparison in the finite-mesh proof of `lm:Q-mono`. -/
theorem ae_le_orderedQuantileCoupling {A : Type*} [MeasurableSpace A]
    (κ η : Kernel A ℝ) [IsMarkovKernel κ] [IsMarkovKernel η] (a : A)
    (h : ∀ x, cdf (η a) x ≤ cdf (κ a) x) :
    ∀ᵐ p ∂orderedQuantileCoupling κ η a, p.1 ≤ p.2 := by
  rw [orderedQuantileCoupling_apply]
  apply (ae_map_iff ((measurable_quantile_pair κ η).comp measurable_prodMk_left).aemeasurable
    (measurableSet_le measurable_fst measurable_snd)).2
  exact ae_of_all _ fun u => orderedQuantile_le_of_cdf_le (κ a) (η a) h u

private theorem measurable_history_le (n : ℕ) :
    MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 ≤ p.2} := by
  change MeasurableSet {p : (Fin n → ℝ) × (Fin n → ℝ) | ∀ i, p.1 i ≤ p.2 i}
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun i : Fin n => measurableSet_le
    (show Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.1 i) from
      (measurable_pi_apply i).comp measurable_fst)
    (show Measurable (fun p : (Fin n → ℝ) × (Fin n → ℝ) => p.2 i) from
      (measurable_pi_apply i).comp measurable_snd)

/-- Ordered finite histories can be extended by transitions whose CDFs are ordered
at every pair of ordered histories. Both full history marginals are retained.
This is the induction step of the finite-mesh argument in `lm:Q-mono`. -/
theorem exists_ordered_coupling_compProd {n : ℕ}
    (μ ν : Measure (Fin n → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (κ η : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hκ : ∀ a b, a ≤ b → ∀ x, cdf (η b) x ≤ cdf (κ a) x)
    (π : Measure ((Fin n → ℝ) × (Fin n → ℝ))) [IsProbabilityMeasure π]
    (hfst : π.fst = μ) (hsnd : π.snd = ν) (hπ : ∀ᵐ p ∂π, p.1 ≤ p.2) :
    ∃ Γ : Measure (((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ)),
      IsProbabilityMeasure Γ ∧ Γ.fst = μ ⊗ₘ κ ∧ Γ.snd = ν ⊗ₘ η ∧
      ∀ᵐ p ∂Γ, p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2 := by
  let κ' : Kernel ((Fin n → ℝ) × (Fin n → ℝ)) ℝ := κ.comap Prod.fst measurable_fst
  let η' : Kernel ((Fin n → ℝ) × (Fin n → ℝ)) ℝ := η.comap Prod.snd measurable_snd
  let ζ := orderedQuantileCoupling κ' η'
  let r := fun p : ((Fin n → ℝ) × (Fin n → ℝ)) × (ℝ × ℝ) =>
    ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hr : Measurable r :=
    ((measurable_fst.fst).prodMk measurable_snd.fst).prodMk
      ((measurable_fst.snd).prodMk measurable_snd.snd)
  refine ⟨(π ⊗ₘ ζ).map r, inferInstance, ?_, ?_, ?_⟩
  · change ((π ⊗ₘ ζ).map r).map Prod.fst = μ ⊗ₘ κ
    rw [Measure.map_map measurable_fst hr]
    have hz : ζ.map Prod.fst = κ' :=
      (Kernel.fst_eq ζ).symm.trans (fst_orderedQuantileCoupling κ' η')
    rw [show Prod.fst ∘ r = Prod.map Prod.fst Prod.fst from rfl,
      map_compProd_of_map_kernel_eq π ζ κ measurable_fst measurable_fst hz]
    change π.fst ⊗ₘ κ = μ ⊗ₘ κ
    rw [hfst]
  · change ((π ⊗ₘ ζ).map r).map Prod.snd = ν ⊗ₘ η
    rw [Measure.map_map measurable_snd hr]
    have hz : ζ.map Prod.snd = η' :=
      (Kernel.snd_eq ζ).symm.trans (snd_orderedQuantileCoupling κ' η')
    rw [show Prod.snd ∘ r = Prod.map Prod.snd Prod.snd from rfl,
      map_compProd_of_map_kernel_eq π ζ η measurable_snd measurable_snd hz]
    change π.snd ⊗ₘ η = ν ⊗ₘ η
    rw [hsnd]
  · have hm : MeasurableSet {p : ((Fin n → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) |
        p.1.1 ≤ p.2.1 ∧ p.1.2 ≤ p.2.2} :=
      ((measurable_history_le n).preimage (measurable_fst.fst.prodMk measurable_snd.fst)).inter
        (measurableSet_le measurable_fst.snd measurable_snd.snd)
    apply (ae_map_iff hr.aemeasurable hm).2
    apply Measure.ae_compProd_of_ae_ae (hm.preimage hr)
    filter_upwards [hπ] with p hp
    have hz := ae_le_orderedQuantileCoupling κ' η' p (hκ p.1 p.2 hp)
    filter_upwards [hz] with q hq using ⟨hp, hq⟩

/-- The law of successive real observations generated by probability kernels depending
on the preceding finite history. This is the usual finite-dimensional Markov-kernel
factorization, allowing history dependence, used in `lm:Q-mono`. -/
noncomputable def finiteKernelLaw (κ : (n : ℕ) → Kernel (Fin n → ℝ) ℝ) :
    (n : ℕ) → Measure (Fin n → ℝ)
  | 0 => Measure.dirac Fin.elim0
  | n + 1 => (finiteKernelLaw κ n ⊗ₘ κ n).map (fun p => Fin.snoc p.1 p.2)

/-- A finite kernel-generated history law is a probability measure when all its
transitions are probability kernels, as required in `lm:Q-mono`. -/
instance finiteKernelLaw_isProbabilityMeasure
    (κ : (n : ℕ) → Kernel (Fin n → ℝ) ℝ) [∀ n, IsMarkovKernel (κ n)] (n : ℕ) :
    IsProbabilityMeasure (finiteKernelLaw κ n) := by
  induction n with
  | zero => change IsProbabilityMeasure (Measure.dirac Fin.elim0); infer_instance
  | succ n ih =>
    change IsProbabilityMeasure ((finiteKernelLaw κ n ⊗ₘ κ n).map _)
    infer_instance

/-- Iterating shared-uniform quantile transitions gives an ordered coupling of every
finite history law whenever the transition CDFs are ordered at ordered histories.
This proves finite-mesh order in `lm:Q-mono`. -/
theorem exists_ordered_coupling_finiteKernelLaw
    (κ η : (n : ℕ) → Kernel (Fin n → ℝ) ℝ)
    [∀ n, IsMarkovKernel (κ n)] [∀ n, IsMarkovKernel (η n)]
    (hκ : ∀ n a b, a ≤ b → ∀ x, cdf (η n b) x ≤ cdf (κ n a) x) (n : ℕ) :
    ∃ π : Measure ((Fin n → ℝ) × (Fin n → ℝ)),
      IsProbabilityMeasure π ∧ π.fst = finiteKernelLaw κ n ∧
      π.snd = finiteKernelLaw η n ∧ ∀ᵐ p ∂π, p.1 ≤ p.2 := by
  induction n with
  | zero =>
    -- The empty history has one possible value on both sides.
    refine ⟨Measure.dirac (Fin.elim0, Fin.elim0), inferInstance, ?_, ?_, ?_⟩
    · change (Measure.dirac (Fin.elim0, Fin.elim0)).map Prod.fst = _
      rw [Measure.map_dirac' measurable_fst]; rfl
    · change (Measure.dirac (Fin.elim0, Fin.elim0)).map Prod.snd = _
      rw [Measure.map_dirac' measurable_snd]; rfl
    · exact ae_of_all _ fun p i => Fin.elim0 i
  | succ n ih =>
    -- Extend the coupled histories with a common uniform level for the next kernels.
    obtain ⟨π, hπprob, hπfst, hπsnd, hπorder⟩ := ih
    obtain ⟨Γ, hΓprob, hΓfst, hΓsnd, hΓorder⟩ := exists_ordered_coupling_compProd
      (finiteKernelLaw κ n) (finiteKernelLaw η n) (κ n) (η n) (hκ n)
      π hπfst hπsnd hπorder
    let a : ((Fin n → ℝ) × ℝ) → (Fin (n + 1) → ℝ) := fun p => Fin.snoc p.1 p.2
    have ha : Measurable a := (continuous_fst.finSnoc continuous_snd).measurable
    -- Appending the new coordinate preserves both complete history marginals.
    refine ⟨Γ.map (Prod.map a a), inferInstance, ?_, ?_, ?_⟩
    · change (Γ.map (Prod.map a a)).map Prod.fst = finiteKernelLaw κ (n + 1)
      rw [Measure.map_map measurable_fst (ha.prodMap ha)]
      change Γ.map (a ∘ Prod.fst) = (finiteKernelLaw κ n ⊗ₘ κ n).map a
      rw [← Measure.map_map ha measurable_fst]
      change Γ.fst.map a = (finiteKernelLaw κ n ⊗ₘ κ n).map a
      rw [hΓfst]
    · change (Γ.map (Prod.map a a)).map Prod.snd = finiteKernelLaw η (n + 1)
      rw [Measure.map_map measurable_snd (ha.prodMap ha)]
      change Γ.map (a ∘ Prod.snd) = (finiteKernelLaw η n ⊗ₘ η n).map a
      rw [← Measure.map_map ha measurable_snd]
      change Γ.snd.map a = (finiteKernelLaw η n ⊗ₘ η n).map a
      rw [hΓsnd]
    · apply (ae_map_iff (ha.prodMap ha).aemeasurable (measurable_history_le (n + 1))).2
      filter_upwards [hΓorder] with p hp
      intro i
      -- Earlier coordinates retain their order and the final coordinates are quantile-ordered.
      change Fin.snoc (α := fun _ => ℝ) p.1.1 p.1.2 i ≤
        Fin.snoc (α := fun _ => ℝ) p.2.1 p.2.2 i
      exact Fin.lastCases (by simpa only [Fin.snoc_last] using hp.2)
        (fun j => by simpa only [Fin.snoc_castSucc] using hp.1 j) i

/-- On a countable product of real lines, ordered couplings of all finite-coordinate
marginals imply an ordered coupling of the full laws. The finite couplings need not
be consistent. This is the dense-mesh extension theorem used in `lm:Q-mono`. -/
theorem exists_ordered_coupling_of_finite_marginals {D : Type*} [Countable D]
    (μ ν : Measure (D → ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hfinite : ∀ F : Finset D, ∃ π : Measure ((F → ℝ) × (F → ℝ)),
      IsProbabilityMeasure π ∧
      π.fst = μ.map F.restrict ∧ π.snd = ν.map F.restrict ∧
      ∀ᵐ p ∂π, p.1 ≤ p.2) :
    ∃ Γ : Measure ((D → ℝ) × (D → ℝ)), IsProbabilityMeasure Γ ∧
      Γ.fst = μ ∧ Γ.snd = ν ∧ ∀ᵐ p ∂Γ, p.1 ≤ p.2 := by
  exact exists_coupling_of_finite_ordered_observations μ ν
    (fun d x => x d) (fun d y => y d) (fun d => continuous_apply d)
    (fun d => continuous_apply d) hfinite

/-- Continuous real path laws admit a pointwise ordered coupling when their finite
evaluation laws on a countable dense set admit ordered couplings. Compactness supplies
one common coupling and continuity extends order to every time, as in `lm:Q-mono`. -/
theorem exists_ordered_continuousMap_coupling {I : Type*} [TopologicalSpace I]
    [LocallyCompactSpace I] [SecondCountableTopology I]
    (μ ν : Measure C(I, ℝ)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D : Set I) [Countable D] (hD : Dense D)
    (hfinite : ∀ F : Finset D, ∃ π : Measure ((F → ℝ) × (F → ℝ)),
      IsProbabilityMeasure π ∧
      π.fst = μ.map (fun X d => X d.1.1) ∧
      π.snd = ν.map (fun Y d => Y d.1.1) ∧ ∀ᵐ p ∂π, p.1 ≤ p.2) :
    ∃ Γ : Measure (C(I, ℝ) × C(I, ℝ)), IsProbabilityMeasure Γ ∧
      Γ.fst = μ ∧ Γ.snd = ν ∧ ∀ᵐ p ∂Γ, p.1 ≤ p.2 := by
  obtain ⟨Γ, hΓprob, hΓfst, hΓsnd, hΓorder⟩ :=
    exists_coupling_of_finite_ordered_observations μ ν
      (fun (d : D) X => X d.1) (fun (d : D) Y => Y d.1)
      (fun d => continuous_eval_const d.1) (fun d => continuous_eval_const d.1) hfinite
  refine ⟨Γ, hΓprob, hΓfst, hΓsnd, ?_⟩
  filter_upwards [hΓorder] with p hp
  intro i
  exact le_on_closure (fun d hd => hp ⟨d, hd⟩)
    p.1.continuous.continuousOn p.2.continuous.continuousOn (hD i)

end PathLaws
