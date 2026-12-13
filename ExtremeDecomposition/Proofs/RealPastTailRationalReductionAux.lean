module

public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeMarkovLaws
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RealTimeTailField
public import ExtremeDecomposition.Frozen.RealTime.RealTimeMarkov.RationalTimeTailField
public import ExtremeDecomposition.Provider.RealTime.RealTimeMarkov.RationalSkeletonMeasurable
public import ExtremeDecomposition.Provider.ReverseMartingale.TendstoAeCondExpOfAntitone
public import ExtremeDecomposition.Proofs.OrderedCylinders
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology ProbabilityTheory

namespace ExtremeDecomposition.RealPastTailReduction

/-- Dynkin (9.6): enlarging the set of observed past coordinates enlarges its field. -/
theorem past_mono {S : Type*} [LinearOrder S] {E : S → Type*}
    [∀ s, MeasurableSpace (E s)] {r s : S} (hrs : r ≤ s) :
    pastLE E r ≤ pastLE E s := by
  apply iSup_le
  intro t
  exact le_iSup_of_le (⟨t.val, t.property.trans hrs⟩ : Set.Iic s) le_rfl

/-- Dynkin (9.4): each past field is contained in the product field. -/
theorem past_le {S : Type*} [LinearOrder S] {E : S → Type*}
    [∀ s, MeasurableSpace (E s)] (s : S) :
    pastLE E s ≤ (inferInstance : MeasurableSpace (ProcessPath E)) := by
  apply iSup_le
  intro t
  exact (measurable_pi_apply t.val).comap_le

/-- Dynkin (9.6): the pulled-back rational past is contained in the real past. -/
theorem rational_past_le {E : Type*} [MeasurableSpace E] (q : ℚ) :
    (pastLE (fun _ : ℚ => E) q).comap rationalSkeleton ≤
      pastLE (fun _ : ℝ => E) (q : ℝ) := by
  change (⨆ t : Set.Iic q, MeasurableSpace.comap
    (processCoordinate (E := fun _ : ℚ => E) t.val) inferInstance).comap rationalSkeleton ≤ _
  rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro t
  rw [MeasurableSpace.comap_comp]
  exact le_iSup_of_le
    (⟨(t.val : ℝ), Rat.cast_le.mpr t.property⟩ : Set.Iic (q : ℝ)) le_rfl

/-- Dynkin (9.6): negative integer cutoffs exhaust the real past tail. -/
theorem real_past_iInf {E : Type*} [MeasurableSpace E] :
    (⨅ n : ℕ, pastLE (fun _ : ℝ => E) (-(n : ℝ))) = realTimeTailField E := by
  apply le_antisymm
  · apply le_iInf
    intro r
    obtain ⟨n, hn⟩ := exists_nat_ge (-r)
    exact iInf_le_of_le n (past_mono (by linarith))
  · exact le_iInf fun n => iInf_le _ _

/-- Dynkin (9.6): negative integer cutoffs exhaust the rational past tail. -/
theorem rational_past_iInf {E : Type*} [MeasurableSpace E] :
    (⨅ n : ℕ, pastLE (fun _ : ℚ => E) (-(n : ℚ))) = rationalTimeTailField E := by
  apply le_antisymm
  · apply le_iInf
    intro r
    obtain ⟨n, hn⟩ := exists_nat_ge (-r)
    exact iInf_le_of_le n (past_mono (by linarith))
  · exact le_iInf fun n => iInf_le _ _

/-- Dynkin (9.6): a surjective restriction commutes with literal field intersections. -/
theorem comap_iInf_of_surjective {X Y I : Type*} [Nonempty I]
    (f : X → Y) (hf : Function.Surjective f) (m : I → MeasurableSpace Y) :
    (⨅ i, m i).comap f = ⨅ i, (m i).comap f := by
  apply le_antisymm
  · exact le_iInf fun i => MeasurableSpace.comap_mono (iInf_le _ i)
  · intro A hA
    have hAi := MeasurableSpace.measurableSet_iInf.mp hA
    obtain ⟨B, hB, hBA⟩ := hAi (Classical.choice inferInstance)
    refine ⟨B, MeasurableSpace.measurableSet_iInf.mpr (fun i => ?_), hBA⟩
    obtain ⟨C, hC, hCA⟩ := hAi i
    have hBC : B = C := hf.preimage_injective (hBA.trans hCA.symm)
    exact hBC ▸ hC

/-- Dynkin (9.4): conditioning a future rectangle agrees on the real and rational pasts
at a rational cutoff. The finite rectangle lies strictly after that cutoff. -/
theorem rectangle_condExp {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (hP : P ∈ realTimeMarkovLaws p) (q : ℚ) (ts : List ℝ)
    (ht : ((q : ℝ) :: ts).IsChain (· < ·)) (A : ℝ → Set E)
    (hA : ∀ t, MeasurableSet (A t)) :
    (P : Measure _)[{ω | ∀ t ∈ ts, ω t ∈ A t}.indicator (fun _ => (1 : ℝ)) |
      pastLE (fun _ : ℝ => E) (q : ℝ)] =ᵐ[(P : Measure _)]
    (P : Measure _)[{ω | ∀ t ∈ ts, ω t ∈ A t}.indicator (fun _ => (1 : ℝ)) |
      (pastLE (fun _ : ℚ => E) q).comap rationalSkeleton] := by
  classical
  let μ : Measure (ProcessPath (fun _ : ℝ => E)) := P
  let m := (pastLE (fun _ : ℚ => E) q).comap (rationalSkeleton (E := E))
  let K := cylinderKernel (realTimeTransitions p) A hA (q : ℝ) ts ht
  let B : Set (FuturePath (fun _ : ℝ => E) (q : ℝ)) :=
    {y | ∀ t : Set.Ioi (q : ℝ), t.val ∈ ts → y t ∈ A t.val}
  -- The future rectangle is measurable and pulls back to the original rectangle.
  have hB : MeasurableSet B := by
    have heq : B = ⋂ t ∈ ts, {y | ∀ h : (q : ℝ) < t, y ⟨t, h⟩ ∈ A t} := by
      ext y
      simp only [B, mem_ofPred_eq, mem_iInter]
      exact ⟨fun h t ht' hqt => h ⟨t, hqt⟩ ht', fun h t ht' => h t.val ht' t.property⟩
    rw [heq]
    refine ts.finite_toSet.measurableSet_biInter fun t _ => ?_
    have heq' : {y : FuturePath (fun _ : ℝ => E) (q : ℝ) |
        ∀ h : (q : ℝ) < t, y ⟨t, h⟩ ∈ A t} =
        ⋂ h : (q : ℝ) < t, (fun y => y ⟨t, h⟩) ⁻¹' A t := by ext y; simp
    rw [heq']
    exact MeasurableSet.iInter fun h => (hA t).preimage
      (measurable_pi_apply (⟨t, h⟩ : Set.Ioi (q : ℝ)))
  have hrect : restrictFuture (E := fun _ : ℝ => E) (q : ℝ) ⁻¹' B =
      {ω | ∀ t ∈ ts, ω t ∈ A t} := by
    ext ω
    exact ⟨fun h t ht' => h ⟨t, ht.rel_cons ht'⟩ ht', fun h t ht' => h t.val ht'⟩
  obtain ⟨Q, hQ, hcond⟩ := hP (q : ℝ)
  obtain ⟨hint, hce⟩ := hcond B hB
  have heval : (fun ω : ProcessPath (fun _ : ℝ => E) =>
      ((Q (ω (q : ℝ)) : Measure _) B).toReal) =
      (fun ω => (K (ω (q : ℝ)) univ).toReal) := by
    funext ω
    rw [hQ (ω (q : ℝ)) ts ht A hA]
  rw [hrect] at hint hce
  rw [heval] at hce
  -- The right side depends measurably only on the rational cutoff coordinate.
  have hcoord : @Measurable (ProcessPath (fun _ : ℝ => E)) E m inferInstance
      (fun ω => ω (q : ℝ)) := by
    apply measurable_iff_comap_le.mpr
    have hq : MeasurableSpace.comap (processCoordinate (E := fun _ : ℚ => E) q)
        inferInstance ≤ pastLE (fun _ : ℚ => E) q :=
      le_iSup_of_le (⟨q, le_refl q⟩ : Set.Iic q) le_rfl
    simpa only [MeasurableSpace.comap_comp, Function.comp_def, processCoordinate,
      rationalSkeleton] using MeasurableSpace.comap_mono (g := rationalSkeleton) hq
  have hmeas : StronglyMeasurable[m]
      (fun ω : ProcessPath (fun _ : ℝ => E) => (K (ω (q : ℝ)) univ).toReal) :=
    ((K.measurable_coe MeasurableSet.univ).ennreal_toReal.comp hcoord).stronglyMeasurable
  have hle : m ≤ MeasurableSpace.pi :=
    (rational_past_le q).trans (past_le (q : ℝ))
  have hintK := integrable_condExp.congr hce
  -- The tower through the smaller rational past fixes this measurable version.
  exact hce.trans ((Filter.EventuallyEq.of_eq
    (condExp_of_stronglyMeasurable hle hmeas hintK).symm).trans
    ((condExp_congr_ae hce.symm).trans
      (condExp_condExp_of_le (rational_past_le q) (past_le (q : ℝ)))))

/-- Dynkin (9.6): the two decreasing literal past fields give the same conditional
expectation of any finite ordered rectangle. -/
theorem rectangle_tail_condExp {E : Type*} [MeasurableSpace E]
    (p : ℝ≥0 → MarkovKernel E) (P : ProbabilityMeasure (ProcessPath (fun _ : ℝ => E)))
    (hP : P ∈ realTimeMarkovLaws p) (ts : List ℝ) (hts : ts.IsChain (· < ·))
    (A : ℝ → Set E) (hA : ∀ t, MeasurableSet (A t)) :
    (P : Measure _)[{ω | ∀ t ∈ ts, ω t ∈ A t}.indicator (fun _ => (1 : ℝ)) |
      realTimeTailField E] =ᵐ[(P : Measure _)]
    (P : Measure _)[{ω | ∀ t ∈ ts, ω t ∈ A t}.indicator (fun _ => (1 : ℝ)) |
      (rationalTimeTailField E).comap rationalSkeleton] := by
  classical
  let F (n : ℕ) := pastLE (fun _ : ℝ => E) (-(n : ℝ))
  let G (n : ℕ) := (pastLE (fun _ : ℚ => E) (-(n : ℚ))).comap
    (rationalSkeleton (E := E))
  let C : Set (ProcessPath (fun _ : ℝ => E)) := {ω | ∀ t ∈ ts, ω t ∈ A t}
  have hC : MeasurableSet C := by
    have heq : C = ⋂ t ∈ ts, (fun ω : ℝ → E => ω t) ⁻¹' A t := by
      ext ω
      simp only [C, mem_ofPred_eq, mem_iInter, mem_preimage]
    rw [heq]
    exact ts.finite_toSet.measurableSet_biInter fun t _ =>
      (hA t).preimage (measurable_pi_apply t)
  have hint : Integrable (C.indicator (fun _ => (1 : ℝ))) (P : Measure _) :=
    (integrable_const 1).indicator hC
  have hF : Antitone F := fun i j hij => past_mono (by exact neg_le_neg (Nat.cast_le.mpr hij))
  have hG : Antitone G := fun i j hij => MeasurableSpace.comap_mono
    (past_mono (by exact neg_le_neg (Nat.cast_le.mpr hij)))
  have hFle (n : ℕ) : F n ≤ MeasurableSpace.pi := past_le _
  have hGle (n : ℕ) : G n ≤ MeasurableSpace.pi :=
    (rational_past_le (-(n : ℚ))).trans (past_le _)
  -- Once the cutoff is before every support time, (9.4) and the tower agree.
  obtain ⟨b, hb⟩ := ts.finite_toSet.bddBelow
  obtain ⟨N, hN⟩ := exists_nat_gt (-b)
  have hevent : ∀ n ≥ N,
      (P : Measure _)[C.indicator (fun _ => (1 : ℝ)) | F n] =ᵐ[(P : Measure _)]
      (P : Measure _)[C.indicator (fun _ => (1 : ℝ)) | G n] := by
    intro n hn
    have hbefore (t : ℝ) (ht : t ∈ ts) : -(n : ℝ) < t := by
      have hbt := hb ht
      have hNn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith
    have hchain : (-(n : ℝ) :: ts).IsChain (· < ·) :=
      hts.isChain_cons fun hne => hbefore _ (List.head_mem hne)
    simpa only [Rat.cast_neg, Rat.cast_natCast] using
      rectangle_condExp p P hP (-(n : ℚ)) ts (by
        simpa only [Rat.cast_neg, Rat.cast_natCast] using hchain) A hA
  -- Apply (9.6) separately to the real past and the pulled-back rational past.
  have hlimF := tendsto_ae_condExp_of_antitone_provider (P : Measure _) F hF hFle _ hint
  have hlimG := tendsto_ae_condExp_of_antitone_provider (P : Measure _) G hG hGle _ hint
  have heq : (P : Measure _)[C.indicator (fun _ => (1 : ℝ)) | ⨅ n, F n] =ᵐ[(P : Measure _)]
      (P : Measure _)[C.indicator (fun _ => (1 : ℝ)) | ⨅ n, G n] := by
    filter_upwards [hlimF, hlimG, ae_all_iff.mpr (fun n => ae_all_iff.mpr (hevent n))]
      with ω hωF hωG hωeq
    exact tendsto_nhds_unique_of_eventuallyEq hωF hωG
      (eventually_atTop.mpr ⟨N, fun n hn => hωeq n hn⟩)
  -- Restriction is surjective, so the intersection remains a literal pullback.
  have hsurj : Function.Surjective (rationalSkeleton (E := E)) := by
    intro y
    refine ⟨Function.extend (fun q : ℚ => (q : ℝ)) y (fun _ => y 0), ?_⟩
    funext q
    exact Rat.cast_injective.extend_apply y (fun _ => y 0) q
  have hGi : (⨅ n, G n) = (rationalTimeTailField E).comap rationalSkeleton := by
    rw [← comap_iInf_of_surjective rationalSkeleton hsurj, rational_past_iInf]
  have hFi : (⨅ n, F n) = realTimeTailField E := real_past_iInf
  rwa [hFi, hGi] at heq

end ExtremeDecomposition.RealPastTailReduction

end
