module

public import ExtremeDecomposition.Proofs.SplicingAbsorptionAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition

variable {S : Type*} [LinearOrder S] {E : S → Type*}
  [∀ t, MeasurableSpace (E t)]

omit [LinearOrder S] in
private theorem rectangle_measurable (ts : List S) (A : ∀ t, Set (E t))
    (hA : ∀ t, MeasurableSet (A t)) :
    MeasurableSet {η : ProcessPath E | ∀ t ∈ ts, η t ∈ A t} := by
  convert MeasurableSet.biInter ts.finite_toSet.countable
    (fun t _ => (hA t).preimage (measurable_pi_apply t)) using 1
  ext η
  simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]

private theorem splicing_past_future_rectangle (p : TransitionKernels E) (s : S)
    (pi : MarkovKernel (ProcessPath E)) (hpi : IsSplicingKernel p s pi)
    (C : Set (ProcessPath E)) (hC : MeasurableSet C)
    (hfixed : ∀ η y, spliceFuture s η y ∈ C ↔ η ∈ C)
    (vs : List S) (hv : (s :: vs).IsChain (· < ·))
    (A : ∀ t, Set (E t)) (hA : ∀ t, MeasurableSet (A t))
    (η : ProcessPath E) :
    pi.val η (C ∩ {z | ∀ t ∈ vs, z t ∈ A t}) =
      C.indicator (fun z => cylinderKernel p A hA s vs hv (z s) univ) η := by
  classical
  obtain ⟨Q, hQ, hrow⟩ := hpi η
  have htimes : ∀ t ∈ vs, s < t :=
    (List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hv)).1
  have hpre : spliceFuture s η ⁻¹' {z | ∀ t ∈ vs, z t ∈ A t} =
      {y | ∀ t : Ioi s, t.val ∈ vs → y t ∈ A t.val} := by
    ext y
    constructor
    · intro h t ht
      have hst : s < t.val := t.property
      simpa only [spliceFuture, dite_eq_left hst] using h t.val ht
    · intro h t ht
      simpa only [spliceFuture, dite_eq_left (htimes t ht)] using
        h ⟨t, htimes t ht⟩ ht
  rw [hrow, Measure.map_apply (measurable_spliceFuture s η)
    (hC.inter (rectangle_measurable vs A hA)), Set.preimage_inter, hpre]
  by_cases hη : η ∈ C
  · have hpast : spliceFuture s η ⁻¹' C = univ := by
      ext y
      simp only [Set.mem_preimage, hfixed, hη, Set.mem_univ]
    rw [hpast, Set.univ_inter, hQ vs hv A hA, Set.indicator_of_mem hη]
  · have hpast : spliceFuture s η ⁻¹' C = ∅ := by
      ext y
      simp only [Set.mem_preimage, hfixed, hη, Set.mem_empty_iff_false]
    rw [hpast, Set.empty_inter, measure_empty, Set.indicator_of_notMem hη]

private theorem splicing_absorption_same [Countable S] [∀ t, StandardBorelSpace (E t)]
    (p : TransitionKernels E) (hp : IsMarkovTransitionFunction p) (r : S)
    (piR piS : MarkovKernel (ProcessPath E))
    (hR : IsSplicingKernel p r piR) (hS : IsSplicingKernel p r piS) :
    piS.val ∘ₖ piR.val = piR.val := by
  ext ω B hB
  obtain ⟨Q, hQ, hrow⟩ := hR ω
  -- At an equal cut the initial coordinate is fixed, so uniqueness fixes the future law.
  have hconstant (y : FuturePath E r) : piS.val (spliceFuture r ω y) = piR.val ω := by
    obtain ⟨R, hR', hrow'⟩ := hS (spliceFuture r ω y)
    have hr : spliceFuture r ω y r = ω r := dite_eq_right (lt_irrefl r)
    rw [hr] at hR'
    have heq : R = Q := (existsUnique_futureLaw_provider p hp r (ω r)).unique hR' hQ
    rw [hrow', hrow, heq]
    congr 1
    funext z t
    by_cases ht : r < t
    · simp only [spliceFuture, dite_eq_left ht]
    · simp only [spliceFuture, dite_eq_right ht]
  rw [Kernel.comp_apply' _ _ _ hB, hrow,
    lintegral_map (piS.val.measurable_coe hB) (measurable_spliceFuture r ω)]
  simp only [hconstant, lintegral_const, measure_univ, mul_one]
  exact congrArg (fun μ : Measure (ProcessPath E) => μ B) hrow

/-- Dynkin §9.1, (9.2)–(9.3), 5.1.B: resampling after a later cut preserves
the law obtained by resampling after an earlier cut. -/
theorem splicing_absorption {S : Type*} [LinearOrder S] [Countable S]
    {E : S → Type*} [∀ s, MeasurableSpace (E s)] [∀ s, StandardBorelSpace (E s)]
    (p : TransitionKernels E) (hp : IsMarkovTransitionFunction p)
    (r s : S) (hrs : r ≤ s) (piR piS : MarkovKernel (ProcessPath E))
    (hR : IsSplicingKernel p r piR) (hS : IsSplicingKernel p s piS) :
    piS.val ∘ₖ piR.val = piR.val := by
  classical
  rcases hrs.eq_or_lt with rfl | hrs
  · exact splicing_absorption_same p hp r piR piS hR hS
  let : IsMarkovKernel piR.val := piR.property
  let : IsMarkovKernel piS.val := piS.property
  ext ω : 1
  suffices heq : (⟨(piS.val ∘ₖ piR.val) ω, inferInstance⟩ :
      ProbabilityMeasure (ProcessPath E)) = ⟨piR.val ω, inferInstance⟩ from
    congrArg Subtype.val heq
  -- Ordered rectangles determine the two probability rows.
  apply eq_of_ordered_cylinder_eq
  intro ts _ A hA
  change ((piS.val ∘ₖ piR.val) ω) {η | ∀ t ∈ ts, η t ∈ A t} =
    piR.val ω {η | ∀ t ∈ ts, η t ∈ A t}
  let T : Finset (Ioi r) :=
    ts.toFinset.preimage Subtype.val Subtype.val_injective.injOn
  let U := T.filter (fun t => t.val < s)
  let V := T.filter (fun t => s < t.val)
  let us := U.sort (· ≤ ·)
  let vs := V.sort (· ≤ ·)
  let q : Ioi r := ⟨s, hrs⟩
  -- Insert the cut with a universal event when the original rectangle omits it.
  let B (t : S) : Set (E t) := if t ∈ ts then A t else univ
  have hB (t : S) : MeasurableSet (B t) := by
    dsimp only [B]
    split
    · exact hA t
    · exact MeasurableSet.univ
  have hmemU (t : Ioi r) : t ∈ us ↔ t.val ∈ ts ∧ t.val < s := by
    simp only [us, U, T, Finset.mem_sort, Finset.mem_filter, Finset.mem_preimage,
      List.mem_toFinset]
  have hmemV (t : Ioi r) : t ∈ vs ↔ t.val ∈ ts ∧ s < t.val := by
    simp only [vs, V, T, Finset.mem_sort, Finset.mem_filter, Finset.mem_preimage,
      List.mem_toFinset]
  have hu : (us ++ [q]).IsChain (· < ·) := by
    apply List.isChain_iff_pairwise.mpr
    apply List.pairwise_append.mpr
    refine ⟨(Finset.sortedLT_sort U).pairwise, by simp, ?_⟩
    intro u hu v hv
    obtain rfl := List.mem_singleton.mp hv
    exact (hmemU u).mp hu |>.2
  have hv : (q :: vs).IsChain (· < ·) := by
    apply List.isChain_iff_pairwise.mpr
    exact List.pairwise_cons.mpr
      ⟨fun v hv => (hmemV v).mp hv |>.2, (Finset.sortedLT_sort V).pairwise⟩
  have huv : (us ++ q :: vs).IsChain (· < ·) := by
    apply List.isChain_iff_pairwise.mpr
    apply List.pairwise_append.mpr
    refine ⟨(Finset.sortedLT_sort U).pairwise, List.isChain_iff_pairwise.mp hv, ?_⟩
    intro u hu v hv'
    rcases List.mem_cons.mp hv' with rfl | hv'
    · exact (hmemU u).mp hu |>.2
    · exact ((hmemU u).mp hu).2.trans ((hmemV v).mp hv').2
  let O : Set (ProcessPath E) := {η | ∀ t ∈ ts, t ≤ r → η t ∈ A t}
  let C : Set (ProcessPath E) := {η | ∀ t ∈ us ++ [q], η t.val ∈ B t.val}
  let D : Set (ProcessPath E) := {η | ∀ t ∈ us ++ q :: vs, η t.val ∈ B t.val}
  let H : Set (ProcessPath E) := {η | ∀ t ∈ vs.map Subtype.val, η t ∈ B t}
  have hO : MeasurableSet O := by
    convert MeasurableSet.biInter ts.finite_toSet.countable (fun t _ =>
      MeasurableSet.iInter (fun _ : t ≤ r => (hA t).preimage (measurable_pi_apply t))) using 1
    ext η
    simp only [O, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]
  have hC : MeasurableSet C := by
    convert rectangle_measurable ((us ++ [q]).map Subtype.val) B hB using 1
    ext η
    simp only [C, List.forall_mem_map, Set.mem_ofPred_eq]
  have hDC : D = C ∩ H := by
    ext η
    simp only [D, C, H, Set.mem_inter_iff, Set.mem_ofPred_eq,
      List.forall_mem_append, List.forall_mem_cons,
      List.forall_mem_map]
    tauto
  have hfull : {η : ProcessPath E | ∀ t ∈ ts, η t ∈ A t} = O ∩ D := by
    ext η
    constructor
    · intro hη
      refine ⟨fun t ht _ => hη t ht, ?_⟩
      intro t ht
      by_cases hts : t.val ∈ ts
      · exact (show B t.val = A t.val from ite_eq_left hts) ▸ hη t.val hts
      · simp only [B, ite_eq_right hts, Set.mem_univ]
    · rintro ⟨ho, hd⟩ t ht
      by_cases htr : t ≤ r
      · exact ho t ht htr
      · have hrt : r < t := lt_of_not_ge htr
        have hlist : (⟨t, hrt⟩ : Ioi r) ∈ us ++ q :: vs := by
          rcases lt_trichotomy t s with hts | rfl | hst
          · exact List.mem_append_left _ ((hmemU ⟨t, hrt⟩).mpr ⟨ht, hts⟩)
          · exact List.mem_append_right _ List.mem_cons_self
          · exact List.mem_append_right _ (List.mem_cons_of_mem q
              ((hmemV ⟨t, hrt⟩).mpr ⟨ht, hst⟩))
        simpa only [B, ite_eq_left ht] using hd ⟨t, hrt⟩ hlist
  have hOfixed (η : ProcessPath E) (y : FuturePath E s) :
      spliceFuture s η y ∈ O ↔ η ∈ O := by
    have he (t : S) (ht : t ≤ r) : spliceFuture s η y t = η t :=
      dite_eq_right (not_lt_of_ge (ht.trans hrs.le))
    simp only [O, Set.mem_ofPred_eq]
    exact forall_congr' fun t => forall_congr' fun _ => forall_congr' fun ht => by rw [he t ht]
  have hCfixed (η : ProcessPath E) (y : FuturePath E s) :
      spliceFuture s η y ∈ C ↔ η ∈ C := by
    have he (t : Ioi r) (ht : t ∈ us ++ [q]) : spliceFuture s η y t.val = η t.val := by
      have hts : t.val ≤ s := by
        rcases List.mem_append.mp ht with ht | ht
        · exact ((hmemU t).mp ht).2.le
        · obtain rfl := List.mem_singleton.mp ht; exact le_rfl
      exact dite_eq_right (not_lt_of_ge hts)
    simp only [C, Set.mem_ofPred_eq]
    exact forall_congr' fun t => forall_congr' fun ht => by rw [he t ht]
  let f : ProcessPath E → ℝ≥0∞ := fun η =>
    cylinderKernel p B hB s (vs.map Subtype.val) ((List.isChain_map Subtype.val).2 hv)
      (η s) univ
  have hrowS (η : ProcessPath E) :
      piS.val η {z | ∀ t ∈ ts, z t ∈ A t} = (O ∩ C).indicator f η := by
    rw [hfull, hDC, ← Set.inter_assoc]
    exact splicing_past_future_rectangle p s piS hS (O ∩ C) (hO.inter hC)
      (fun η y => and_congr (hOfixed η y) (hCfixed η y))
      (vs.map Subtype.val) ((List.isChain_map Subtype.val).2 hv) B hB η
  -- The old past is fixed throughout the first sampling step.
  obtain ⟨Q, _, hrowR⟩ := hR ω
  have hold (y : FuturePath E r) : spliceFuture r ω y ∈ O ↔ ω ∈ O := by
    have he (t : S) (ht : t ≤ r) : spliceFuture r ω y t = ω t :=
      dite_eq_right (not_lt_of_ge ht)
    simp only [O, Set.mem_ofPred_eq]
    exact forall_congr' fun t => forall_congr' fun _ => forall_congr' fun ht => by rw [he t ht]
  have hae : ∀ᵐ η ∂piR.val ω, η ∈ O ↔ ω ∈ O := by
    rw [hrowR]
    have hm : MeasurableSet {η : ProcessPath E | η ∈ O ↔ ω ∈ O} := by
      by_cases ho : ω ∈ O
      · simpa only [ho, iff_true, Set.ofPred_mem_eq] using hO
      · simpa only [ho, iff_false] using
          (show MeasurableSet {η : ProcessPath E | η ∉ O} from hO.compl)
    exact (ae_map_iff (measurable_spliceFuture r ω).aemeasurable hm).mpr
      (ae_of_all _ hold)
  have hcut := splicing_ordered_cylinder_cut_integral p r piR hR ω q us vs hu hv huv B hB
  change piR.val ω D = ∫⁻ η in C, f η ∂piR.val ω at hcut
  rw [Kernel.comp_apply' _ _ _ (rectangle_measurable ts A hA)]
  simp_rw [hrowS]
  -- Both samplings retain the past factors and supply the same future factors.
  by_cases ho : ω ∈ O
  · have hint : (O ∩ C).indicator f =ᵐ[piR.val ω] C.indicator f := by
      filter_upwards [hae] with η hη
      have hηO := hη.mpr ho
      rw [← Set.indicator_indicator, Set.indicator_of_mem hηO]
    have hmeasure : piR.val ω (O ∩ D) = piR.val ω D := by
      apply measure_congr
      filter_upwards [hae] with η hη
      simp only [Set.mem_inter_iff, hη.mpr ho, true_and]
    rw [lintegral_congr_ae hint, lintegral_indicator hC, ← hcut, hfull, hmeasure]
  · have hint : (O ∩ C).indicator f =ᵐ[piR.val ω] 0 := by
      filter_upwards [hae] with η hη
      exact Set.indicator_of_notMem (fun h => ho (hη.mp h.1)) f
    have hmeasure : piR.val ω (O ∩ D) = 0 := by
      apply measure_mono_null (Set.inter_subset_left)
      apply (measure_eq_zero_iff_ae_notMem).mpr
      filter_upwards [hae] with η hη
      exact fun h => ho (hη.mp h)
    rw [lintegral_congr_ae hint, hfull, hmeasure]
    exact lintegral_zero

end ExtremeDecomposition

end
