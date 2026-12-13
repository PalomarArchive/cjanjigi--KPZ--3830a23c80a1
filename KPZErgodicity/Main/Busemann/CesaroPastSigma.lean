module

public import KPZErgodicity.Main.Busemann.CesaroPastLimit
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedPastCocycles
public import KPZErgodicity.Frozen.Main.ExtendedLaw.ExtendedFutureNoise

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace KPZErgodicity

private abbrev StrictPastIndex (D : Set ℝ) (T : ℝ) :=
  {q : D × ((ℝ × ℝ) × (ℝ × ℝ)) // q.2.1.1 < T ∧ q.2.2.1 < T}

private noncomputable abbrev strictPastSigma (Ω : Type*) (D : Set ℝ) (T : ℝ) :
    MeasurableSpace (ExtendedSpace Ω D) :=
  ⨆ q : StrictPastIndex D T, MeasurableSpace.comap
    (fun p : ExtendedSpace Ω D => p.2 q.1.1 q.1.2) (borel ℝ)

private theorem finite_strictPast_cuts {D : Set ℝ} {T : ℝ}
    (I : Finset (StrictPastIndex D T)) :
    ∃ R a : ℝ, R < a ∧ a < T ∧ ∀ q ∈ I,
      R ≤ q.1.2.1.1 ∧ q.1.2.1.1 ≤ a ∧ R ≤ q.1.2.2.1 ∧ q.1.2.2.1 ≤ a := by
  classical
  -- The empty collection admits any two cuts below T.  For an insertion,
  -- move the upper cut above both new endpoint times and the lower cut below them.
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨T - 2, T - 1, by linarith, by linarith, ?_⟩
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true]
  | @insert q I hq ih =>
    obtain ⟨R, a, hRa, haT, hI⟩ := ih
    obtain ⟨b, hb, hbT⟩ := exists_between (max_lt haT (max_lt q.2.1 q.2.2))
    refine ⟨min R (min q.1.2.1.1 q.1.2.2.1) - 1, b, ?_, hbT, ?_⟩
    · have := (le_min_iff.mp (le_refl (min R (min q.1.2.1.1 q.1.2.2.1)))).1
      have := (le_max_left a (max q.1.2.1.1 q.1.2.2.1)).trans_lt hb
      linarith
    · intro p hp
      have hR : min R (min q.1.2.1.1 q.1.2.2.1) - 1 ≤ R := by
        have := min_le_left R (min q.1.2.1.1 q.1.2.2.1); linarith
      have hab : a ≤ b := ((le_max_left a _).trans_lt hb).le
      rcases Finset.mem_insert.mp hp with rfl | hp
      · have h₁ := (le_max_left p.1.2.1.1 p.1.2.2.1).trans (le_max_right a _)
        have h₂ := (le_max_right p.1.2.1.1 p.1.2.2.1).trans (le_max_right a _)
        have hl₁ := (min_le_right R _).trans (min_le_left p.1.2.1.1 p.1.2.2.1)
        have hl₂ := (min_le_right R _).trans (min_le_right p.1.2.1.1 p.1.2.2.1)
        exact ⟨by linarith, (h₁.trans_lt hb).le, by linarith, (h₂.trans_lt hb).le⟩
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := hI p hp
        exact ⟨hR.trans h₁, h₂.trans hab, hR.trans h₃, h₄.trans hab⟩

private theorem indep_completion {X : Type*} [m : MeasurableSpace X] (μ : @Measure X m)
    (m₁ m₂ : MeasurableSpace X) (h : @Indep X m₁ m₂ m μ) :
    @Indep X m₁ m₂ (@NullMeasurableSpace.instMeasurableSpace X m μ) μ.completion := by
  -- Completion preserves the mass of each rectangle and each factor.
  apply (@Indep_iff X m₁ m₂ (@NullMeasurableSpace.instMeasurableSpace X m μ) μ.completion).2
  intro A B hA hB
  calc
    μ.completion (A ∩ B) = μ (A ∩ B) := Measure.completion_apply μ _
    _ = μ A * μ B := (Indep_iff m₁ m₂ μ).1 h A B hA hB
    _ = μ.completion A * μ.completion B := congrArg₂ (· * ·)
      (Measure.completion_apply μ A).symm (Measure.completion_apply μ B).symm

private theorem finite_strictPast_indep_future
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [NormalSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.WeaklyRegular]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (U : BrownianStartFamily Ω)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (hreadout : ∀ R : ℝ, ∀ Q : Set.Iic R,
      AEMeasurable (finiteStartLawReadout D R U Q) (P.prod BM))
    (hkernel : ∀ R : ℝ, Measurable (fun Q => finiteStartLaw P BM D R U Q (hreadout R Q)))
    (ν : Measure (ExtendedSpace Ω D)) [IsProbabilityMeasure ν]
    (hbase : ν.map extendedBase = P) (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hweak : ∀ R, cesaro_weak_convergence P BM D R U (hreadout R) (hkernel R) ν S)
    (T : ℝ) (I : Finset (StrictPastIndex D T)) :
    ∃ a : ℝ, a < T ∧ Indep
      (⨆ q ∈ I, MeasurableSpace.comap
        (fun p : ExtendedSpace Ω D => p.2 q.1.1 q.1.2) (borel ℝ))
      (MeasurableSpace.comap (fun p => KPZInvariance.futureNoise W a (extendedBase p))
        MeasurableSpace.pi) ν := by
  classical
  -- A finite collection has a common window and a strict future cut.
  obtain ⟨R, a, hRa, haT, hcut⟩ := finite_strictPast_cuts I
  let e : Fin I.card → I := I.equivFin.symm
  let q : Fin I.card → StrictPastIndex D T := fun i => (e i).1
  have hq (i : Fin I.card) := hcut (q i) (e i).2
  -- Enumerate the observations and apply the accepted finite-vector theorem.
  have hi := cesaro_limit_past_vector_indep_future P W hW Z hZ BM hBM D R a hRa U hU
    (hreadout R) (hkernel R) ν hbase S hS (hweak R) I.card
    (fun i => (q i).1.1) (fun i => (q i).1.2.1.1) (fun i => (q i).1.2.2.1)
    (fun i => (q i).1.2.1.2) (fun i => (q i).1.2.2.2)
    (fun i => (hq i).1) (fun i => (hq i).2.1)
    (fun i => (hq i).2.2.1) (fun i => (hq i).2.2.2)
  refine ⟨a, haT, indep_of_indep_of_le_left hi ?_⟩
  -- Every generator of the finite join is an evaluation of that vector.
  refine iSup₂_le fun j hj => ?_
  let k : Fin I.card := I.equivFin ⟨j, hj⟩
  have hk : q k = j := by simp only [q, e, k, Equiv.symm_apply_apply]
  have hm := (measurable_pi_apply k).comp (comap_measurable
    (fun p : ExtendedSpace Ω D => fun i => p.2 (q i).1.1 (q i).1.2))
  rw [← (BorelSpace.measurable_eq : (inferInstance : MeasurableSpace ℝ) = borel ℝ)]
  simpa only [Function.comp_def, hk, Prod.eta] using hm.comap_le

private theorem finite_strictPast_indep_completed_future
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [NormalSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.WeaklyRegular]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (U : BrownianStartFamily Ω)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (hreadout : ∀ R : ℝ, ∀ Q : Set.Iic R,
      AEMeasurable (finiteStartLawReadout D R U Q) (P.prod BM))
    (hkernel : ∀ R : ℝ, Measurable (fun Q => finiteStartLaw P BM D R U Q (hreadout R Q)))
    (ν : Measure (ExtendedSpace Ω D)) [IsProbabilityMeasure ν]
    (hbase : ν.map extendedBase = P) (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hweak : ∀ R, cesaro_weak_convergence P BM D R U (hreadout R) (hkernel R) ν S)
    (T : ℝ) (I : Finset (StrictPastIndex D T)) :
    @Indep (ExtendedSpace Ω D)
      (⨆ q ∈ I, MeasurableSpace.comap
        (fun p : ExtendedSpace Ω D => p.2 q.1.1 q.1.2) (borel ℝ))
      (extendedFutureNoise ν W T) (extendedSigma ν) (extendedProbability ν) := by
  -- Lift the raw finite-vector independence through completion.
  obtain ⟨a, ha, hi⟩ := finite_strictPast_indep_future P W hW Z hZ BM hBM D U hU
    hreadout hkernel ν hbase S hS hweak T I
  have hc := indep_completion ν _ _ hi
  let : MeasurableSpace (ExtendedSpace Ω D) := extendedSigma ν
  -- Adjoin ambient null events to the raw future vector.
  have hn := GreensCDRP.indep_sup_nullSigmaAlgebra_right (extendedProbability ν) hc
  have hb : Indep
      (⨆ q ∈ I, MeasurableSpace.comap
        (fun p : ExtendedSpace Ω D => p.2 q.1.1 q.1.2) (borel ℝ))
      (extendedNoiseBand ν W a ⊤ (EReal.coe_lt_top a)) (extendedProbability ν) := by
    rw [extendedNoiseBand, KPZInvariance.noiseSigma_future_eq_comap_sup_nullSigmaAlgebra_provider]
    exact hn
  -- The future germ is contained in the future band at every strict earlier cut.
  exact indep_of_indep_of_le_right hb (iInf_le_of_le a (iInf_le_of_le ha le_rfl))

private theorem extendedPastCocycles_le_strictPastSigma (Ω : Type*) (D : Set ℝ) (T : ℝ) :
    extendedPastCocycles Ω D T ≤ strictPastSigma Ω D T := by
  refine iSup₂_le fun lam q => ?_
  rw [← measurable_iff_comap_le]
  let : MeasurableSpace (ExtendedSpace Ω D) := strictPastSigma Ω D T
  -- Move both endpoint times strictly below the cut, retaining spatial coordinates.
  let u : ℕ → ℝ → ℝ := fun n t => min t (T - 1 / ((n : ℝ) + 1))
  have hu_lt (n : ℕ) (t : ℝ) : u n t < T := by
    dsimp [u]
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    exact (min_le_right _ _).trans_lt (sub_lt_self T hp)
  have hu_lim (t : ℝ) (ht : t ≤ T) : Tendsto (fun n => u n t) atTop (𝓝 t) := by
    have h := (tendsto_const_nhds (x := T)).sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hm := (tendsto_const_nhds (x := t)).min h
    simpa only [sub_zero, min_eq_left ht] using hm
  let v : ℕ → (ℝ × ℝ) × (ℝ × ℝ) := fun n =>
    ((u n q.1.1.1, q.1.2), (u n q.2.1.1, q.2.2))
  have hv : Tendsto v atTop (𝓝 ((q.1.1.1, q.1.2), (q.2.1.1, q.2.2))) :=
    ((hu_lim _ q.1.1.2).prodMk_nhds tendsto_const_nhds).prodMk_nhds
      ((hu_lim _ q.2.1.2).prodMk_nhds tendsto_const_nhds)
  -- Continuity of the actual cocycle transfers measurability to the endpoint.
  apply measurable_of_tendsto_metrizable (f := fun (n : ℕ) (p : ExtendedSpace Ω D) => p.2 lam (v n))
  · intro n
    exact measurable_iff_comap_le.mpr (le_iSup (fun j : StrictPastIndex D T =>
      MeasurableSpace.comap (fun p : ExtendedSpace Ω D => p.2 j.1.1 j.1.2) (borel ℝ))
      ⟨(lam, v n), hu_lt n _, hu_lt n _⟩)
  · exact tendsto_pi_nhds.mpr fun p => ((p.2 lam).continuous.tendsto _).comp hv

/-- Independence of the completed extended past and future under the actual Cesàro
limit, by `cesaro_limit_past_vector_indep_future` (`lm:tight`). -/
theorem cesaro_limit_pastCocycles_indep_futureNoise
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [NormalSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.WeaklyRegular]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (U : BrownianStartFamily Ω)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (hreadout : ∀ R : ℝ, ∀ Q : Set.Iic R,
      AEMeasurable (finiteStartLawReadout D R U Q) (P.prod BM))
    (hkernel : ∀ R : ℝ, Measurable (fun Q => finiteStartLaw P BM D R U Q (hreadout R Q)))
    (ν : Measure (ExtendedSpace Ω D)) [IsProbabilityMeasure ν]
    (hbase : ν.map extendedBase = P) (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hweak : ∀ R, cesaro_weak_convergence P BM D R U (hreadout R) (hkernel R) ν S)
    (T : ℝ) :
    @Indep (ExtendedSpace Ω D) (extendedPastCocycles Ω D T)
      (extendedFutureNoise ν W T) (extendedSigma ν) (extendedProbability ν) := by
  classical
  -- Literal evaluations and noise coordinates are measurable in the original product space.
  have heval (q : StrictPastIndex D T) : Measurable
      (fun p : ExtendedSpace Ω D => p.2 q.1.1 q.1.2) :=
    (ContinuousMap.measurable_eval _).comp ((measurable_pi_apply q.1.1).comp measurable_snd)
  let : MeasurableSpace (ExtendedSpace Ω D) := extendedSigma ν
  let : IsProbabilityMeasure (extendedProbability ν) :=
    ⟨(Measure.completion_apply ν Set.univ).trans (measure_univ)⟩
  have hleft (I : Finset (StrictPastIndex D T)) :
      (⨆ q ∈ I, MeasurableSpace.comap
        (fun p : ExtendedSpace Ω D => p.2 q.1.1 q.1.2) (borel ℝ)) ≤ extendedSigma ν := by
    refine iSup₂_le fun q _ => ?_
    rw [← measurable_iff_comap_le]
    intro A hA
    exact ((heval q) hA).nullMeasurableSet
  have hwm (f : Lp ℝ 2 (volume : Measure (ℝ × ℝ))) :
      Measurable (extendedWhiteNoise W D f) := by
    intro A hA
    exact (((hW.1 f).comp measurable_fst) hA).nullMeasurableSet
  have hright : extendedFutureNoise ν W T ≤ extendedSigma ν := by
    let a : ℝ := T - 1
    have ha : a < T := sub_lt_self T zero_lt_one
    exact (iInf_le_of_le a (iInf_le_of_le ha le_rfl)).trans
      (GreensCDRP.noiseSigma_le (extendedProbability ν) (extendedWhiteNoise W D) hwm
        a ⊤ (EReal.coe_lt_top a))
  -- Finite joins are directed by union and are independent of the future germ.
  have hind : Indep (strictPastSigma Ω D T) (extendedFutureNoise ν W T)
      (extendedProbability ν) := by
    change Indep (⨆ q : StrictPastIndex D T, MeasurableSpace.comap
      (fun p : ExtendedSpace Ω D => p.2 q.1.1 q.1.2) (borel ℝ)) _ _
    rw [iSup_eq_iSup_finset]
    apply indep_iSup_of_directed_le
    · intro I
      exact finite_strictPast_indep_completed_future P W hW Z hZ BM hBM D U hU
        hreadout hkernel ν hbase S hS hweak T I
    · exact hleft
    · exact hright
    · intro I J
      refine ⟨I ∪ J, ?_, ?_⟩
      · exact iSup₂_le fun q hq => le_iSup₂_of_le q (Finset.mem_union_left J hq) le_rfl
      · exact iSup₂_le fun q hq => le_iSup₂_of_le q (Finset.mem_union_right I hq) le_rfl
  -- Continuity supplies the observations whose endpoint time equals the cut.
  exact indep_of_indep_of_le_left hind (extendedPastCocycles_le_strictPastSigma Ω D T)

end KPZErgodicity

end
