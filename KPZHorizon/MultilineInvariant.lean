module

public import KPZHorizon.MultilineInvariantAux
public import KPZHorizon.InputsLaw

@[expose] public section

/-! # Invariance of the multiline Brownian product law

H, Appendix A, Theorem A.5 `multiline invariant distribution`.
The two-output law in `thm:ocy` supplies the queue steps.
The product-law induction retains the drift-a residual
through the final line, as required by KH-E59.
-/

open MeasureTheory ProbabilityTheory PathLaws.Queues PathLaws

universe u

namespace KPZHorizon

/-- H, Appendix A, Theorem A.5 (multiline invariant distribution):
the multiline update preserves the product law of independent Brownian paths. -/
theorem multiline_invariant_distribution_provider
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (β : PositiveTemperature) (n : ℕ) (hn : 0 < n)
    (a : ℝ) (lam : OrderedDrifts n)
    (hlampos : ∀ i, 0 < lam.1 i) (ha : a < lam.1 ⟨0, hn⟩)
    (ν : Measure (Fin n → PinnedPath)) (hν : is_nu lam ν)
    (B : Ω → PinnedPath) (Y : Ω → (Fin n → PinnedPath))
    (hB : is_two_sided_brownian_with_drift (fun ω => (B ω).1) P 1 a)
    (hY : HasLaw Y ν P) (hInd : IndepFun B Y P) :
    ∃ (C : Ω → (Fin (n + 1) → PinnedPath))
      (Ybar : Ω → (Fin n → PinnedPath)),
      (∀ᵐ ω ∂P, is_multiline_update β (B ω) (Y ω) (C ω) (Ybar ω)) ∧
        HasLaw Ybar ν P := by
  classical
  -- The printed positive-drift premise is retained; the induction needs the gaps above a.
  have _ := hlampos
  have mB : AEMeasurable B P :=
    (is_two_sided_brownian_with_drift_aemeasurable_zero_provider P
      (fun ω => (B ω).1) 1 a hB).1.subtype_mk
  have mY (i : Fin n) : AEMeasurable (fun ω => Y ω i) P :=
    (measurable_pi_apply i).comp_aemeasurable hY.aemeasurable
  have hpathlaw := hY.identDistrib (HasLaw.id (μ := ν))
  have hYi (i : Fin n) :
      is_two_sided_brownian_with_drift (fun ω => (Y ω i).1) P 1 (lam.1 i) :=
    brownian_drift_of_identDistrib (hν.2.2 i)
      (hpathlaw.symm.comp (measurable_subtype_coe.comp (measurable_pi_apply i)))
  have hgap (i : Fin n) : a < lam.1 i :=
    ha.trans_le (lam.2.monotone (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le i.val))
  -- Apply the cited two-output Burke law to each independent input pair.
  have hstep (i : Fin n) := burke_product_law_provider P β a (lam.1 i) (hgap i)
    B (fun ω => Y ω i) hB (hYi i)
    (hInd.comp measurable_id (measurable_pi_apply i))
  choose R D hgraph hlaw using hstep
  choose F hpF hgF using fun i => queue_pair_product_map P β B (fun ω => Y ω i)
    (R i) (D i) mB (mY i) (hInd.comp measurable_id (measurable_pi_apply i))
    (hgraph i) (hlaw i)
  let ρ := P.map B
  let μ := fun i : Fin n => P.map (fun ω => Y ω i)
  let : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff mB).mpr inferInstance
  let (i : Fin n) : IsProbabilityMeasure (μ i) :=
    (Measure.isProbabilityMeasure_map_iff (mY i)).mpr inferInstance
  -- The definition of ν is the product of precisely these pinned-path marginals.
  have hind : iIndepFun (fun i (Y : Fin n → PinnedPath) => Y i) ν := by
    simpa only [iIndepFun_iff_iIndep, Subtype.instMeasurableSpace,
      MeasurableSpace.comap_comp, Function.comp_def] using hν.2.1
  have hνpi : ν = Measure.pi μ := by
    have hpi := hind.map_fun_eq_pi_map (fun i => (measurable_pi_apply i).aemeasurable)
    rw [show (fun (Y : Fin n → PinnedPath) i => Y i) = id from rfl, Measure.map_id] at hpi
    refine hpi.trans (congrArg Measure.pi (funext fun i => ?_))
    exact (hpathlaw.comp (measurable_pi_apply i)).map_eq.symm
  -- Iterate the independent two-output steps, including the final residual.
  obtain ⟨G, _, hgG, hpG⟩ := multiline_product_induction β n ρ μ F hpF hgF
  have hinput : HasLaw (fun ω => (B ω, Y ω)) (ρ.prod (Measure.pi μ)) P := by
    refine ⟨mB.prodMk hY.aemeasurable, ?_⟩
    rw [hInd.map_prod_eq_prod_map_map mB hY.aemeasurable, hY.map_eq, hνpi]
  have hfull : ∀ᵐ ω ∂P,
      is_multiline_update β (B ω) (Y ω) (G (B ω, Y ω)).1 (G (B ω, Y ω)).2 := by
    have h := hgG
    rw [← hinput.map_eq] at h
    exact ae_of_ae_map hinput.aemeasurable h
  -- Discarding the last residual leaves the unchanged law ν of the departures.
  have hout : HasLaw (fun ω => ((G (B ω, Y ω)).1 (Fin.last n), (G (B ω, Y ω)).2))
      (ρ.prod (Measure.pi μ)) P := hpG.hasLaw.comp hinput
  have hdepart : HasLaw (fun ω => (G (B ω, Y ω)).2) (Measure.pi μ) P :=
    (measurePreserving_snd (μ := ρ) (ν := Measure.pi μ)).hasLaw.comp hout
  exact ⟨fun ω => (G (B ω, Y ω)).1, fun ω => (G (B ω, Y ω)).2,
    hfull, hνpi.symm ▸ hdepart⟩

end KPZHorizon
