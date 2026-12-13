module

public import KPZHorizon.QueueChain
public import Mathlib.Probability.HasLaw

@[expose] public section

/-! # Law transport for the queue-chain projection

The measure restrictions in H, proof of `thm:OCYinvar`, keep the queue map
on its ordered-slope domain. No queue is extended to inadmissible inputs.
-/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues

namespace KPZHorizon

/-- H, `mubeta` and proof of `thm:OCYinvar`: a realization of the queue graph
over a Brownian input of law `ν` has the prescribed queue-image law `μ`.
The input is restricted to its full-measure ordered-slope domain. -/
theorem script_d_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β : PositiveTemperature) {n : ℕ}
    (lam : OrderedDrifts n) (ν : Measure (Fin n → PinnedPath)) (hν : is_nu lam ν)
    (μ : Measure (Fin n → PinnedPath)) (hμ : is_mu β lam μ)
    (Y η : Ω → (Fin n → PinnedPath)) (hY : HasLaw Y ν P) (mη : Measurable η)
    (hgraph : ∀ᵐ ω ∂P, is_script_d β (Y ω) (η ω)) : HasLaw η μ P := by
  let : IsProbabilityMeasure ν := hν.1
  obtain ⟨νY, hνY, F, hF, mF, hμF⟩ := hμ
  have my : MeasurableSet (ySpaceReal n) :=
    measurableSet_ySpace_provider n Set.univ MeasurableSet.univ
  -- A measurable representative changes no law or almost sure graph identity.
  let Ym := hY.aemeasurable.mk Y
  have mYm : Measurable Ym := hY.aemeasurable.measurable_mk
  have hYY : Y =ᵐ[P] Ym := hY.aemeasurable.ae_eq_mk
  have hYm : P.map Ym = ν := (Measure.map_congr hYY).symm.trans hY.map_eq
  have hfull : ∀ᵐ ω ∂P, Ym ω ∈ ySpaceReal n := by
    apply (ae_map_iff mYm.aemeasurable my).mp
    rw [hYm]
    exact (mem_ae_iff_prob_eq_one my).mpr (nu_supported_provider lam ν hν).2
  -- Restrict the sample space, so the lifted input belongs to the domain everywhere.
  let S := Ym ⁻¹' ySpaceReal n
  obtain ⟨Q, _, hQ⟩ := supported_subtype_law P S (mYm my) hfull
  let YS : S → ySpaceReal n := fun ω => ⟨Ym ω.1, ω.2⟩
  have mYS : Measurable YS := (mYm.comp measurable_subtype_coe).subtype_mk
  have hYS : Q.map YS = νY := by
    apply (MeasurableEmbedding.subtype_coe my).map_injective
    rw [Measure.map_map measurable_subtype_coe mYS]
    change Q.map (Ym ∘ Subtype.val) = νY.map Subtype.val
    rw [← Measure.map_map mYm measurable_subtype_coe, hQ, hYm]
    exact (nu_unique lam _ _ hν hνY)
  -- Single-valuedness identifies the realized output with the same measurable queue map.
  have hg : ∀ᵐ ω ∂P, is_script_d β (Ym ω) (η ω) := by
    filter_upwards [hgraph, hYY] with ω hω he
    exact he ▸ hω
  have hgS : ∀ᵐ ω ∂Q, is_script_d β (Ym ω.1) (η ω.1) := by
    have hgmap : ∀ᵐ ω ∂(Q.map (Subtype.val : S → Ω)),
        is_script_d β (Ym ω) (η ω) := hQ.symm ▸ hg
    exact ae_of_ae_map measurable_subtype_coe.aemeasurable hgmap
  have he : (fun ω : S => η ω.1) =ᵐ[Q] (fun ω => (F (YS ω)).1) := by
    filter_upwards [hgS] with ω hω
    exact (script_d_exists_unique_provider β n Set.univ (YS ω).1 (YS ω).2).unique
      hω (hF (YS ω))
  refine ⟨mη.aemeasurable, ?_⟩
  calc
    P.map η = Q.map (η ∘ Subtype.val) := by
      rw [← Measure.map_map mη measurable_subtype_coe, hQ]
    _ = Q.map (fun ω => (F (YS ω)).1) := Measure.map_congr he
    _ = (Q.map YS).map (fun Y => (F Y).1) :=
      (Measure.map_map (measurable_subtype_coe.comp mF) mYS).symm
    _ = μ := by rw [hYS, hμF]

/-- H, `eqn:OCYMC`: the second marginal of the joint transition law is the
measure pushed through the queue kernel. -/
theorem queue_output_law_eq_comp {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β : PositiveTemperature) (n : ℕ)
    (κ : Kernel (QueueChainState n) (QueueChainState n)) (hκ : is_queue_kernel β n κ)
    (B : Ω → ZeroSlopeDriver) (η ζ : Ω → QueueChainState n)
    (mB : Measurable B) (mη : Measurable η) (mζ : Measurable ζ)
    (hB : IsTwoSidedBrownianReal (fun ω => (B ω).1.1) P)
    (hInd : IndepFun B η P)
    (hupdate : ∀ᵐ ω ∂P, is_queue_update β (B ω).1 (η ω).1 (ζ ω).1) :
    P.map ζ = κ ∘ₘ (P.map η) := by
  let : IsMarkovKernel κ := queue_kernel_markov_provider β n κ hκ
  have hjoint := queue_transition_joint_law_provider P β n κ hκ B η ζ
    mB mη mζ hB hInd hupdate
  have he := congrArg Measure.snd hjoint
  rw [Measure.snd_compProd] at he
  simpa only [Measure.snd, Measure.map_map measurable_snd (mη.prodMk mζ),
    Function.comp_def] using he

end KPZHorizon
