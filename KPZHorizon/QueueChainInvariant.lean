module

public import KPZHorizon.QueueChainInvariantAux
public import KPZHorizon.MultilineInvariant

@[expose] public section

/-! # Invariance of the common-driver queue chain

H, `thm:OCYinvar`: the intertwining projection of the invariant multiline
law gives the invariant queue law using the Appendix A product-law theorem.
-/

open MeasureTheory ProbabilityTheory PathLaws.Queues PathLaws

namespace KPZHorizon

/-- H, thm:OCYinvar: project multiline invariance through the finite queue
map and identify its evolution with the common-driver kernel.
The empty vector needs no multiline theorem. -/
theorem mu_queue_invariant_provider (β : PositiveTemperature) {n : ℕ}
    (lam : OrderedDrifts n) (hlampos : ∀ i, 0 < lam.1 i)
    (μ : Measure (Fin n → PinnedPath)) (hμ : is_mu β lam μ)
    (κ : Kernel (QueueChainState n) (QueueChainState n)) (hκ : is_queue_kernel β n κ) :
    ∃ μX : Measure (QueueChainState n), IsProbabilityMeasure μX ∧
      Measure.map Subtype.val μX = μ ∧ Kernel.Invariant κ μX := by
  -- Realize the Brownian input on the actual positive-slope domain.
  obtain ⟨ν, hν, _⟩ := nu_exists_unique_provider n lam
  let : IsProbabilityMeasure ν := hν.1
  have hpos : ∀ᵐ Y ∂ν, Y ∈ ySpaceAbove n 0 := by
    filter_upwards [(nu_supported_provider lam ν hν).1] with Y hY
    exact ⟨lam.1, fun i => ⟨hlampos i, hY i⟩, lam.2⟩
  obtain ⟨νP, hνP, hνmap⟩ := supported_subtype_law ν (ySpaceAbove n 0)
    (measurableSet_ySpace_provider n (Set.Ioi 0) measurableSet_Ioi) hpos
  let : IsProbabilityMeasure νP := hνP
  obtain ⟨F, hF, mF⟩ : ∃ F : ySpaceAbove n 0 → QueueChainState n,
      (∀ Y : ySpaceAbove n 0, is_script_d β Y.1 (F Y).1) ∧ Measurable F :=
    script_d_map_measurable_provider β n (Set.Ioi 0) measurableSet_Ioi
  obtain ⟨μX, hμX, hμmap⟩ := mu_positive_state_law β lam hlampos μ hμ
  let : IsProbabilityMeasure μX := hμX
  have mx : MeasurableSet (xSpacePositive n) :=
    measurableSet_xSpace_provider n (Set.Ioi 0) measurableSet_Ioi
  have hFmap : νP.map F = μX := by
    apply (MeasurableEmbedding.subtype_coe mx).map_injective
    have h := script_d_hasLaw νP β lam ν hν μ hμ Subtype.val
      (fun Y => (F Y).1) ⟨measurable_subtype_coe.aemeasurable, hνmap⟩
      (measurable_subtype_coe.comp mF) (ae_of_all _ hF)
    exact (Measure.map_map measurable_subtype_coe mF).trans (h.map_eq.trans hμmap.symm)
  -- The product realization supplies a fresh independent Brownian driver.
  obtain ⟨W, hW, T, mT, hT, hκT⟩ := hκ
  let : IsProbabilityMeasure W := hW.1
  -- Lift the realization to the upstream statement's universe without changing its law.
  let Ω := ULift.{0} (ZeroSlopeDriver × ySpaceAbove n 0)
  let P : Measure Ω := (W.prod νP).map ULift.up
  let : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff measurable_up.aemeasurable).mpr inferInstance
  have hdown : HasLaw (ULift.down : Ω → ZeroSlopeDriver × ySpaceAbove n 0)
      (W.prod νP) P := by
    refine ⟨measurable_down.aemeasurable, ?_⟩
    rw [Measure.map_map measurable_down measurable_up]
    exact Measure.map_id
  let B : Ω → ZeroSlopeDriver := fun ω => ω.down.1
  let YP : Ω → ySpaceAbove n 0 := fun ω => ω.down.2
  let Y : Ω → (Fin n → PinnedPath) := fun ω => (YP ω).1
  let η : Ω → QueueChainState n := fun ω => F (YP ω)
  let ζ : Ω → QueueChainState n := fun ω => T (B ω, η ω)
  have mB : Measurable B := measurable_fst.comp measurable_down
  have mYP : Measurable YP := measurable_snd.comp measurable_down
  have mη : Measurable η := mF.comp mYP
  have mζ : Measurable ζ := mT.comp (mB.prodMk mη)
  have hBlaw : HasLaw B W P := measurePreserving_fst.hasLaw.comp hdown
  have hYPlaw : HasLaw YP νP P := measurePreserving_snd.hasLaw.comp hdown
  have hYlaw : HasLaw Y ν P :=
    (show HasLaw Subtype.val ν νP from
      ⟨measurable_subtype_coe.aemeasurable, hνmap⟩).comp hYPlaw
  have hηlaw : HasLaw η μX P :=
    (show HasLaw F μX νP from ⟨mF.aemeasurable, hFmap⟩).comp hYPlaw
  have hInd : IndepFun B YP P :=
    (indepFun_iff_hasLaw_prodMk_prod hBlaw hYPlaw).mpr hdown
  have hBrownianW : is_two_sided_brownian_with_drift
      (fun B : ZeroSlopeDriver => B.1.1) W 1 0 :=
    (isTwoSidedBrownianReal_iff_drift_one_zero_provider W _).mp hW.2
  have hBrownian : is_two_sided_brownian_with_drift
      (fun ω => (B ω).1.1) P 1 0 := by
    apply (brownian_map_iff P B mB (fun B => B.1.1)
      zeroSlopeDriver_measurableEmbedding.measurable 1 0).mp
    rw [hBlaw.map_eq]
    exact hBrownianW
  -- H, Theorem A.5: the multiline output retains the original product law.
  obtain ⟨C, Ybar, hupdate, hYbar⟩ :
      ∃ (C : Ω → (Fin (n + 1) → PinnedPath))
        (Ybar : Ω → (Fin n → PinnedPath)),
        (∀ᵐ ω ∂P, is_multiline_update β (B ω).1 (Y ω) (C ω) (Ybar ω)) ∧
          HasLaw Ybar ν P := by
    by_cases hn : 0 < n
    · exact multiline_invariant_distribution_provider P β n hn 0 lam hlampos (hlampos _)
        ν hν (fun ω => (B ω).1) Y hBrownian hYlaw
        (hInd.comp measurable_subtype_coe measurable_subtype_coe)
    · have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst n
      exact ⟨fun ω _ => (B ω).1, Y,
        ae_of_all _ (fun _ => ⟨rfl, fun i => Fin.elim0 i⟩), hYlaw⟩
  -- The merged projection identity is exactly the source's intertwining square.
  have hproject : ∀ᵐ ω ∂P, is_script_d β (Ybar ω) (ζ ω).1 := by
    filter_upwards [hupdate] with ω hω
    exact (queue_projection_provider β 0 (B ω).1 (Y ω) (η ω).1 (Ybar ω) (C ω)
      (B ω).2 (YP ω).2 (hF (YP ω)) hω (ζ ω).1).mp (hT (B ω, η ω))
  have hζlaw : HasLaw (fun ω => (ζ ω).1) μ P :=
    script_d_hasLaw P β lam ν hν μ hμ Ybar (fun ω => (ζ ω).1) hYbar
      (measurable_subtype_coe.comp mζ) hproject
  -- The inclusion is a Borel embedding, so equality of ambient laws is enough.
  have hζμX : P.map ζ = μX := by
    apply (MeasurableEmbedding.subtype_coe mx).map_injective
    rw [Measure.map_map measurable_subtype_coe mζ, hμmap]
    exact hζlaw.map_eq
  have hkernel : is_queue_kernel β n κ := ⟨W, hW, T, mT, hT, hκT⟩
  have hζcomp := queue_output_law_eq_comp P β n κ hkernel B η ζ mB mη mζ
    ((isTwoSidedBrownianReal_iff_drift_one_zero_provider P _).mpr hBrownian)
    (hInd.comp measurable_id mF) (ae_of_all _ (fun ω => hT (B ω, η ω)))
  refine ⟨μX, hμX, hμmap, ?_⟩
  -- The second transition marginal equals the original state law.
  change κ ∘ₘ μX = μX
  rw [hηlaw.map_eq, hζμX] at hζcomp
  exact hζcomp.symm

end KPZHorizon
