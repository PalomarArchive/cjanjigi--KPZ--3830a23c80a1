module

public import KPZHorizon.Multiline
public import Mathlib.Probability.HasLaw

@[expose] public section

/-! # Product-law adapters for the multiline induction

H, Appendix A, `multiline invariant distribution`: measurable dependence of
the two queue outputs and the finite product-law induction, with the terminal
residual retained. Queue graphs are used only on their actual domain.
-/

open MeasureTheory MeasureTheory.Measure ProbabilityTheory PathLaws.Queues

namespace KPZHorizon

/-- H, `thm:ocy` and `multiline invariant distribution`: the unique Borel queue
graph identifies a Burke pair with a measurable function of its two inputs.
The measurable extension is used only to represent random variables; its queue
graph is asserted on the full-measure queue domain. -/
theorem queue_pair_product_map {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β : PositiveTemperature)
    (B Y R D : Ω → PinnedPath)
    (hB : AEMeasurable B P) (hY : AEMeasurable Y P)
    (hInd : IndepFun B Y P)
    (hgraph : ∀ᵐ ω ∂P, is_r β (B ω) (Y ω) (R ω) ∧ is_d β (B ω) (Y ω) (D ω))
    (hlaw : IdentDistrib (fun ω => (R ω, D ω)) (fun ω => (B ω, Y ω)) P P) :
    ∃ F : PinnedPath × PinnedPath → PinnedPath × PinnedPath,
      MeasurePreserving F ((P.map B).prod (P.map Y)) ((P.map B).prod (P.map Y)) ∧
      ∀ᵐ p ∂((P.map B).prod (P.map Y)),
        is_r β p.1 p.2 (F p).1 ∧ is_d β p.1 p.2 (F p).2 := by
  obtain ⟨d, r, md, mr, hg⟩ := queue_output_extensions β
  -- Burke's product law uses (R,D), while the extension witnesses are ordered D,R.
  let F : PinnedPath × PinnedPath → PinnedPath × PinnedPath := fun p => (r p, d p)
  have mF : Measurable F := mr.prodMk md
  have hdom : ∀ᵐ ω ∂P, queue_domain (B ω) (Y ω) := by
    filter_upwards [hgraph] with ω hω
    obtain ⟨p, hp, _⟩ := hω.1
    have hd := p.2.1
    change queue_domain p.1.1 p.1.2 at hd
    rw [hp] at hd
    exact hd
  have hinput := hInd.map_prod_eq_prod_map_map hB hY
  have hdom' : ∀ᵐ p ∂((P.map B).prod (P.map Y)), queue_domain p.1 p.2 := by
    rw [← hinput]
    exact (ae_map_iff (hB.prodMk hY) measurableSet_queue_domain_provider).mpr hdom
  have hvalid (p : PinnedPath × PinnedPath) (hp : queue_domain p.1 p.2) :
      is_r β p.1 p.2 (F p).1 ∧ is_d β p.1 p.2 (F p).2 := by
    exact ⟨(hg p hp).2, (hg p hp).1⟩
  have heq : (fun ω => F (B ω, Y ω)) =ᵐ[P] (fun ω => (R ω, D ω)) := by
    filter_upwards [hgraph, hdom] with ω hω hp
    have hv := hvalid (B ω, Y ω) hp
    exact Prod.ext
      (queue_residual_unique β (B ω) (Y ω) (F (B ω, Y ω)).1 (R ω) hv.1 hω.1)
      (is_d_unique β (B ω) (Y ω) (F (B ω, Y ω)).2 (D ω) hv.2 hω.2)
  refine ⟨F, ⟨mF, ?_⟩, hdom'.mono fun p hp => hvalid p hp⟩
  rw [← hinput, AEMeasurable.map_map_of_aemeasurable mF.aemeasurable (hB.prodMk hY)]
  exact (Measure.map_congr heq).trans hlaw.map_eq

/-- H, `multiline invariant distribution`: splitting off the first coordinate
identifies the finite product law with the head law times the remaining laws. -/
theorem multiline_head_tail_preserving {n : ℕ}
    (μ : Fin (n + 1) → Measure PinnedPath) [∀ i, IsProbabilityMeasure (μ i)] :
    MeasurePreserving (fun Y : Fin (n + 1) → PinnedPath =>
      (Y 0, fun i : Fin n => Y i.succ)) (Measure.pi μ)
      ((μ 0).prod (Measure.pi fun i : Fin n => μ i.succ)) := by
  simpa only [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_zero,
    Fin.consEquiv, Equiv.coe_fn_symm_mk, Fin.tail_def, Fin.succAbove_zero] using
    measurePreserving_piFinSuccAbove μ 0

/-- H, `multiline invariant distribution`: composing the independent
two-output queue steps preserves the product of the residual law and all
departure laws. The induction includes the last queue and its residual. -/
theorem multiline_product_induction (β : PositiveTemperature) (n : ℕ)
    (ρ : Measure PinnedPath) [IsProbabilityMeasure ρ]
    (μ : Fin n → Measure PinnedPath) [∀ i, IsProbabilityMeasure (μ i)]
    (F : Fin n → (PinnedPath × PinnedPath → PinnedPath × PinnedPath))
    (hF : ∀ i, MeasurePreserving (F i) (ρ.prod (μ i)) (ρ.prod (μ i)))
    (hg : ∀ i, ∀ᵐ p ∂(ρ.prod (μ i)),
      is_r β p.1 p.2 (F i p).1 ∧ is_d β p.1 p.2 (F i p).2) :
    ∃ G : PinnedPath × (Fin n → PinnedPath) →
        (Fin (n + 1) → PinnedPath) × (Fin n → PinnedPath),
      Measurable G ∧
      (∀ᵐ p ∂(ρ.prod (Measure.pi μ)), is_multiline_update β p.1 p.2 (G p).1 (G p).2) ∧
      MeasurePreserving (fun p => ((G p).1 (Fin.last n), (G p).2))
        (ρ.prod (Measure.pi μ)) (ρ.prod (Measure.pi μ)) := by
  induction n with
  | zero =>
      let G : PinnedPath × (Fin 0 → PinnedPath) →
          (Fin 1 → PinnedPath) × (Fin 0 → PinnedPath) :=
        fun p => (fun _ => p.1, p.2)
      refine ⟨G, (Measurable.of_eval fun _ => measurable_fst).prodMk measurable_snd,
        Filter.Eventually.of_forall (fun _ => ⟨rfl, fun i => Fin.elim0 i⟩), ?_⟩
      exact MeasurePreserving.id _
  | succ n ih =>
      obtain ⟨G, mG, hgG, hpG⟩ := ih (fun i => μ i.succ) (fun i => F i.succ)
        (fun i => hF i.succ) (fun i => hg i.succ)
      let τ := Measure.pi (fun i : Fin n => μ i.succ)
      -- Split the first pair from the untouched inputs.
      let S : PinnedPath × (Fin (n + 1) → PinnedPath) →
          (PinnedPath × PinnedPath) × (Fin n → PinnedPath) :=
        fun p => ((p.1, p.2 0), fun i => p.2 i.succ)
      have hpS : MeasurePreserving S (ρ.prod (Measure.pi μ)) ((ρ.prod (μ 0)).prod τ) :=
        (measurePreserving_prodAssoc ρ (μ 0) τ).symm.comp
          ((MeasurePreserving.id ρ).prod (multiline_head_tail_preserving μ))
      let A := fun p => (F 0 (S p).1, (S p).2)
      have hpA : MeasurePreserving A (ρ.prod (Measure.pi μ)) ((ρ.prod (μ 0)).prod τ) :=
        ((hF 0).prod (MeasurePreserving.id τ)).comp hpS
      -- Keep the first departure independent of the residual and remaining inputs.
      let T : (PinnedPath × PinnedPath) × (Fin n → PinnedPath) →
          PinnedPath × (PinnedPath × (Fin n → PinnedPath)) :=
        fun p => (p.1.2, p.1.1, p.2)
      have hpT : MeasurePreserving T ((ρ.prod (μ 0)).prod τ) ((μ 0).prod (ρ.prod τ)) :=
        (measurePreserving_prodAssoc (μ 0) ρ τ).comp
          ((measurePreserving_swap (μ := ρ) (ν := μ 0)).prod (MeasurePreserving.id τ))
      let tailInput := fun p => ((A p).1.1, (A p).2)
      have hpTail : MeasurePreserving tailInput (ρ.prod (Measure.pi μ)) (ρ.prod τ) :=
        measurePreserving_snd.comp (hpT.comp hpA)
      let H : PinnedPath × (Fin (n + 1) → PinnedPath) →
          (Fin (n + 2) → PinnedPath) × (Fin (n + 1) → PinnedPath) := fun p =>
        (Fin.cons p.1 (G (tailInput p)).1, Fin.cons (A p).1.2 (G (tailInput p)).2)
      have mH : Measurable H := by
        apply Measurable.prodMk
        · apply Measurable.of_eval
          intro i
          exact Fin.cases measurable_fst (fun j =>
            (measurable_pi_apply j).comp (measurable_fst.comp (mG.comp hpTail.measurable))) i
        · apply Measurable.of_eval
          intro i
          exact Fin.cases (measurable_snd.comp (measurable_fst.comp hpA.measurable))
            (fun j => (measurable_pi_apply j).comp
              (measurable_snd.comp (mG.comp hpTail.measurable))) i
      refine ⟨H, mH, ?_, ?_⟩
      · have hfirst := (measurePreserving_fst.comp hpS).quasiMeasurePreserving.ae (hg 0)
        have htail := hpTail.quasiMeasurePreserving.ae hgG
        filter_upwards [hfirst, htail] with p hp ht
        have hc := multiline_update_cons β _ _ _ _ _ _ _ hp.1 hp.2 ht
        change is_multiline_update β p.1 (Fin.cons (p.2 0) (Fin.tail p.2))
          (H p).1 (H p).2 at hc
        rw [Fin.cons_self_tail] at hc
        exact hc
      · -- The recursive product-law identity also retains the final residual.
        have hp := ((MeasurePreserving.id (μ 0)).prod hpG).comp (hpT.comp hpA)
        have hback := (measurePreserving_prodAssoc ρ (μ 0) τ).comp
          (((measurePreserving_swap (μ := μ 0) (ν := ρ)).prod
            (MeasurePreserving.id τ)).comp (measurePreserving_prodAssoc (μ 0) ρ τ).symm)
        have hcons : MeasurePreserving
            (fun p : PinnedPath × (PinnedPath × (Fin n → PinnedPath)) =>
              (p.1, Fin.cons p.2.1 p.2.2))
            (ρ.prod ((μ 0).prod τ)) (ρ.prod (Measure.pi μ)) := by
          convert (MeasurePreserving.id ρ).prod
            (measurePreserving_piFinSuccAbove μ 0).symm using 1
          · funext p
            apply Prod.ext
            · rfl
            · change Fin.cons (α := fun _ => PinnedPath) p.2.1 p.2.2 =
                Fin.insertNth (α := fun _ => PinnedPath) 0 p.2.1 p.2.2
              simp only [Fin.insertNth_zero, cast_eq]
          · simp only [τ, Fin.succAbove_zero]
        convert hcons.comp (hback.comp hp) using 1
        funext p
        apply Prod.ext
        · change Fin.cons (α := fun _ => PinnedPath) p.1 (G (tailInput p)).1
              (Fin.last (n + 1)) =
            (G (tailInput p)).1 (Fin.last n)
          exact Fin.cons_last (α := fun _ => PinnedPath) p.1 (G (tailInput p)).1
        · rfl

end KPZHorizon
