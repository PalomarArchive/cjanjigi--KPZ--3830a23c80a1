module

public import KPZHorizon.SemiDiscrete
public import KPZHorizon.QueueChainInvariantAux

@[expose] public section

/-! # Measurable layer induction for H Proposition 4.1

Routine law and independence adapters for `prop:OCYinvar`. All queue updates
remain on their zero-slope driver and positive-slope state domains.
The realization retains the given sample space through a probability-one subtype.
-/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon.KHProveSemiDiscrete2

/-- H `prop:OCYinvar`: a full-measure restriction preserves independence. -/
theorem indep_comp_law {Ω Ω' A C : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace A] [MeasurableSpace C]
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω' → Ω) (mf : Measurable f) (hf : Q.map f = P)
    (X : Ω → A) (Y : Ω → C) (mX : Measurable X) (mY : Measurable Y)
    (hi : IndepFun X Y P) : IndepFun (X ∘ f) (Y ∘ f) Q := by
  apply indepFun_of_identDistrib_pair hi
  refine ⟨(mX.prodMk mY).aemeasurable, ((mX.prodMk mY).comp mf).aemeasurable, ?_⟩
  exact ((Measure.map_map (mX.prodMk mY) mf).symm.trans
    (congrArg (fun R => R.map (fun ω => (X ω, Y ω))) hf)).symm

/-- H `prop:OCYinvar`: induced measurable structures retain independence
when the paths are lifted to their actual domains. -/
theorem indep_of_embeddings {Ω A A' C C' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace A']
    [MeasurableSpace C] [MeasurableSpace C'] (P : Measure Ω)
    (X : Ω → A) (Y : Ω → C) (e : A → A') (f : C → C')
    (he : MeasurableEmbedding e) (hf : MeasurableEmbedding f)
    (hi : IndepFun (e ∘ X) (f ∘ Y) P) : IndepFun X Y P := by
  rw [IndepFun_iff_Indep, ← MeasurableSpace.comap_comp,
    ← MeasurableSpace.comap_comp, he.comap_eq, hf.comap_eq] at hi
  exact hi

/-- H `prop:OCYinvar`: reassociating three independent input blocks makes
the fresh driver independent of the preceding drivers together with the boundary. -/
theorem indep_pair_right {Ω A C D : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace C] [MeasurableSpace D]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → A) (Y : Ω → C) (Z : Ω → D)
    (mX : Measurable X) (mY : Measurable Y) (mZ : Measurable Z)
    (hXY : IndepFun X Y P) (hXYZ : IndepFun (fun ω => (X ω, Y ω)) Z P) :
    IndepFun X (fun ω => (Y ω, Z ω)) P := by
  have hYZ := (hXYZ.comp measurable_snd measurable_id).map_prod_eq_prod_map_map
    mY.aemeasurable mZ.aemeasurable
  apply (indepFun_iff_map_prod_eq_prod_map_map mX.aemeasurable
    (mY.prodMk mZ).aemeasurable).mpr
  rw [hYZ]
  calc
    P.map (fun ω => (X ω, Y ω, Z ω)) =
        (P.map (fun ω => ((X ω, Y ω), Z ω))).map MeasurableEquiv.prodAssoc :=
      (Measure.map_map MeasurableEquiv.prodAssoc.measurable
        ((mX.prodMk mY).prodMk mZ)).symm
    _ = ((P.map X).prod (P.map Y) |>.prod (P.map Z)).map
        MeasurableEquiv.prodAssoc := by
      rw [hXYZ.map_prod_eq_prod_map_map (mX.prodMk mY).aemeasurable mZ.aemeasurable,
        hXY.map_prod_eq_prod_map_map mX.aemeasurable mY.aemeasurable]
    _ = _ := Measure.prodAssoc_prod

/-- H `prop:OCYinvar`: the fresh coordinate is independent of the finite
past and the independently sampled boundary. -/
theorem fresh_indep_past {Ω D X : Type*} [MeasurableSpace Ω]
    [MeasurableSpace D] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℕ → Ω → D) (Y : Ω → X)
    (mB : ∀ j, Measurable (B j)) (mY : Measurable Y)
    (hB : iIndepFun B P) (hBY : IndepFun (fun ω j => B j ω) Y P) (t : ℕ) :
    IndepFun (B t) (fun ω => ((fun i : Fin t => B i.1 ω), Y ω)) P := by
  have hdis : Disjoint ({t} : Finset ℕ) (Finset.range t) := by
    simp only [Finset.disjoint_singleton_left, Finset.mem_range, lt_self_iff_false, not_false_eq_true]
  have hi := hB.indepFun_finset {t} (Finset.range t) hdis mB
  have hXY : IndepFun (B t) (fun ω => fun i : Fin t => B i.1 ω) P :=
    hi.comp (measurable_pi_apply (⟨t, Finset.mem_singleton_self t⟩ : ({t} : Finset ℕ)))
      (Measurable.of_eval fun i : Fin t =>
        measurable_pi_apply (⟨i.1, Finset.mem_range.mpr i.2⟩ : Finset.range t))
  have hXYZ : IndepFun (fun ω => (B t ω, fun i : Fin t => B i.1 ω)) Y P :=
    hBY.comp ((measurable_pi_apply t).prodMk
      (Measurable.of_eval fun i : Fin t => measurable_pi_apply i.1)) measurable_id
  -- Combine independence from the finite past and from the boundary into
  -- independence from their joint input to the next common-driver update.
  exact indep_pair_right P _ _ _ (mB t) (Measurable.of_eval fun i => mB i.1) mY hXY hXYZ

/-- H `prop:OCYinvar`: `t` successive common-driver updates, in increasing
integer-layer order, on the actual queue state space. -/
def layerSteps {k : ℕ}
    (T : ZeroSlopeDriver × QueueChainState k → QueueChainState k) :
    (t : ℕ) → (Fin t → ZeroSlopeDriver) × QueueChainState k → QueueChainState k
  | 0, p => p.2
  | t + 1, p => T (p.1 (Fin.last t), layerSteps T t ((fun i => p.1 i.castSucc), p.2))

/-- H `prop:OCYinvar`: the finite layer iteration is measurable. -/
theorem measurable_layerSteps {k : ℕ}
    (T : ZeroSlopeDriver × QueueChainState k → QueueChainState k) (mT : Measurable T)
    (t : ℕ) : Measurable (layerSteps T t) := by
  induction t with
  | zero => exact measurable_snd
  | succ t ih =>
    exact mT.comp (((measurable_pi_apply (Fin.last t)).comp measurable_fst).prodMk
      (ih.comp ((Measurable.of_eval fun i =>
        (measurable_pi_apply i.castSucc).comp measurable_fst).prodMk measurable_snd)))

/-- H `OCYZinvar`: exponentiate and bundle a finite tuple of continuous profiles. -/
noncomputable def expTuple (β : PositiveTemperature) {k : ℕ}
    (Y : Fin k → C(ℝ, ℝ)) : C(ℝ, Fin k → ℝ) :=
  PathLaws.WholeLine.bundleProfiles (fun i => expProfile β (Y i))

/-- H `OCYZinvar`: exponentiation is measurable in the continuous path carrier. -/
theorem measurable_expTuple (β : PositiveTemperature) (k : ℕ) :
    Measurable (expTuple β (k := k)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro y
  apply Measurable.of_eval
  intro i
  exact (measurable_const.mul
    ((ContinuousMap.measurable_eval y).comp (measurable_pi_apply i))).exp

/-- H `FY500` and `prop:OCYinvar`: forgetting state membership and pinning
is a Borel embedding into the continuous profile tuple. -/
theorem state_embedding (k : ℕ) :
    MeasurableEmbedding (fun η : QueueChainState k => fun i => (η.1 i).1) := by
  have he : MeasurableEmbedding (fun Y : Fin k → PinnedPath => fun i => (Y i).1) :=
    measurable_forget_pinning.measurableEmbedding (by
      intro Y Z h
      funext i
      exact Subtype.ext (congrFun h i))
  exact he.comp (MeasurableEmbedding.subtype_coe
    (measurableSet_xSpace_provider k (Set.Ioi 0) measurableSet_Ioi))

/-- H `prop:OCYinvar`: the finite past and boundary domains have their
induced measurable structure after forgetting slope certificates. -/
theorem past_embedding (t k : ℕ) :
    MeasurableEmbedding (fun p : (Fin t → ZeroSlopeDriver) × QueueChainState k =>
      ((fun i => (p.1 i).1.1), fun i => (p.2.1 i).1)) := by
  let : StandardBorelSpace ZeroSlopeDriver :=
    (measurableSet_has_left_slope_provider.preimage
      (measurable_id.prodMk measurable_const)).standardBorel
  let : StandardBorelSpace (QueueChainState k) :=
    (measurableSet_xSpace_provider k (Set.Ioi 0) measurableSet_Ioi).standardBorel
  have hm : Measurable (fun p : (Fin t → ZeroSlopeDriver) × QueueChainState k =>
      ((fun i => (p.1 i).1.1), fun i => (p.2.1 i).1)) :=
    (Measurable.of_eval fun i => zeroSlopeDriver_measurableEmbedding.measurable.comp
      ((measurable_pi_apply i).comp measurable_fst)).prodMk
        ((state_embedding k).measurable.comp measurable_snd)
  apply hm.measurableEmbedding
  intro p q hpq
  apply Prod.ext
  · funext i
    exact zeroSlopeDriver_measurableEmbedding.injective (congrFun (congrArg Prod.fst hpq) i)
  · exact (state_embedding k).injective (congrArg Prod.snd hpq)

/-- H `OCYpart` and `Zf`: a nonnegative boundary level uses only the
nonnegative environment coordinates, including in its integral domain. -/
theorem normalized_congr_nonneg (β : PositiveTemperature) (B B' : Environment)
    (n : ℕ) (f Z : C(ℝ, ℝ)) (hB : ∀ j : ℕ, B (j : ℤ) = B' (j : ℤ))
    (hZ : is_normalized_sd_boundary β B (n : ℤ) f Z) :
    is_normalized_sd_boundary β B' (n : ℤ) f Z := by
  have hw (y : ℝ) (hn : 0 ≤ (n : ℤ)) :
      boundaryWeight B β n hn f y = boundaryWeight B' β n hn f y := by
    funext x
    dsimp only [boundaryWeight, zSd, PathLaws.Polymer.SemiDiscrete.simplexWeight]
    simp only [zero_add]
    simp_rw [hB]
  obtain ⟨h, hc, hZ⟩ := hZ
  have h' : boundary_path_domain B' β n f := by
    intro y
    exact ⟨(h y).1, fun hn => (hw y hn) ▸ (h y).2 hn⟩
  have hv (y : ℝ) : (zBoundary B β n f y (h y)).1 =
      (zBoundary B' β n f y (h' y)).1 := by
    rw [(zBoundary B β n f y (h y)).2.2 (by omega) |>.2,
      (zBoundary B' β n f y (h' y)).2.2 (by omega) |>.2, hw]
  exact ⟨h', (hv 0) ▸ hc, fun y => (hZ y).trans (by rw [hv y, hv 0])⟩

/-- H `prop:OCYinvar`: realize the Brownian environment and the finite
boundary state on one measurable probability-one subtype of the given sample space. -/
theorem domain_realization {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (k : ℕ)
    (ν : Measure (QueueChainState k)) [IsProbabilityMeasure ν]
    (X : Ω → Fin k → C(ℝ, ℝ)) (mX : Measurable X)
    (hXlaw : P.map X = ν.map (fun η i => (η.1 i).1))
    (B : Ω → Environment)
    (hBmeas : ∀ j : ℕ, Measurable (fun ω => B ω (j : ℤ)))
    (hB : ∀ j : ℕ, IsTwoSidedBrownianReal (fun ω => B ω (j : ℤ)) P) :
    ∃ S : Set Ω, MeasurableSet S ∧ P S = 1 ∧
      ∃ PS : Measure S, IsProbabilityMeasure PS ∧ PS.map Subtype.val = P ∧
        ∃ Y : S → QueueChainState k, Measurable Y ∧ PS.map Y = ν ∧
          (∀ ω : S, (fun i => ((Y ω).1 i).1) = X ω.1) ∧
          ∃ D : ℕ → S → ZeroSlopeDriver, (∀ j, Measurable (D j)) ∧
            (∀ j (ω : S), (D j ω).1.1 = B ω.1 (j : ℤ)) ∧
            ∀ j, IsTwoSidedBrownianReal (fun ω => (D j ω).1.1) PS := by
  let e : QueueChainState k → Fin k → C(ℝ, ℝ) := fun η i => (η.1 i).1
  have me : MeasurableEmbedding e := state_embedding k
  -- Brownian law uniqueness puts every environment coordinate on the driver domain.
  obtain ⟨W, hW, _⟩ := standard_driver_law_exists_unique_provider
  let : IsProbabilityMeasure W := hW.1
  let d : ZeroSlopeDriver → C(ℝ, ℝ) := fun D => D.1.1
  have md : MeasurableEmbedding d := zeroSlopeDriver_measurableEmbedding
  have hBlaw (j : ℕ) : P.map (fun ω => B ω (j : ℤ)) = W.map d :=
    ((hB j).identDistrib_provider hW.2).map_eq
  have hXfull : ∀ᵐ ω ∂P, X ω ∈ Set.range e := by
    have hx : ∀ᵐ x ∂(ν.map e), x ∈ Set.range e :=
      (ae_map_iff me.measurable.aemeasurable me.measurableSet_range).mpr
        (ae_of_all _ fun η => ⟨η, rfl⟩)
    rw [← hXlaw] at hx
    exact ae_of_ae_map mX.aemeasurable hx
  have hBfull (j : ℕ) : ∀ᵐ ω ∂P, B ω (j : ℤ) ∈ Set.range d := by
    have hb : ∀ᵐ x ∂(W.map d), x ∈ Set.range d :=
      (ae_map_iff md.measurable.aemeasurable md.measurableSet_range).mpr
        (ae_of_all _ fun D => ⟨D, rfl⟩)
    rw [← hBlaw j] at hb
    exact ae_of_ae_map (hBmeas j).aemeasurable hb
  let S : Set Ω := {ω | X ω ∈ Set.range e ∧ ∀ j : ℕ, B ω (j : ℤ) ∈ Set.range d}
  have mS : MeasurableSet S := by
    change MeasurableSet ((X ⁻¹' Set.range e) ∩ {ω | ∀ j : ℕ, B ω (j : ℤ) ∈ Set.range d})
    apply (mX me.measurableSet_range).inter
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => hBmeas j md.measurableSet_range
  have hS : ∀ᵐ ω ∂P, ω ∈ S := hXfull.and (ae_all_iff.mpr hBfull)
  obtain ⟨PS, hPS, hPSmap⟩ := supported_subtype_law P S mS hS
  let : IsProbabilityMeasure PS := hPS
  -- Invert the domain embeddings only on their measurable full-measure ranges.
  let Y : S → QueueChainState k := fun ω => me.equivRange.symm ⟨X ω.1, ω.2.1⟩
  let D (j : ℕ) : S → ZeroSlopeDriver := fun ω =>
    md.equivRange.symm ⟨B ω.1 (j : ℤ), ω.2.2 j⟩
  have mY : Measurable Y := me.equivRange.symm.measurable.comp
    (mX.comp measurable_subtype_coe).subtype_mk
  have mD (j : ℕ) : Measurable (D j) := md.equivRange.symm.measurable.comp
    ((hBmeas j).comp measurable_subtype_coe).subtype_mk
  have hYval (ω : S) : e (Y ω) = X ω.1 := by
    have he := congrArg Subtype.val (me.equivRange.apply_symm_apply ⟨X ω.1, ω.2.1⟩)
    simpa only [MeasurableEmbedding.equivRange_apply] using he
  have hDval (j : ℕ) (ω : S) : d (D j ω) = B ω.1 (j : ℤ) := by
    have he := congrArg Subtype.val (md.equivRange.apply_symm_apply ⟨B ω.1 (j : ℤ), ω.2.2 j⟩)
    simpa only [MeasurableEmbedding.equivRange_apply] using he
  have hYlaw : PS.map Y = ν := by
    apply me.map_injective
    rw [Measure.map_map me.measurable mY]
    change PS.map (fun ω => e (Y ω)) = _
    simp_rw [hYval]
    exact (Measure.map_map mX measurable_subtype_coe).symm.trans
      ((congrArg (fun R => R.map X) hPSmap).trans hXlaw)
  have hDBrownian (j : ℕ) : IsTwoSidedBrownianReal (fun ω => (D j ω).1.1) PS := by
    have hb := (isTwoSidedBrownianReal_iff_drift_one_zero_provider P
      (fun ω => B ω (j : ℤ))).mp (hB j)
    have hbS := (brownian_map_iff PS Subtype.val measurable_subtype_coe
      (fun ω => B ω (j : ℤ)) (hBmeas j) 1 0).mp (hPSmap.symm ▸ hb)
    apply (isTwoSidedBrownianReal_iff_drift_one_zero_provider PS _).mpr
    have he : (fun ω : S => B ω.1 (j : ℤ)) = (fun ω => (D j ω).1.1) :=
      funext fun ω => (hDval j ω).symm
    exact he ▸ hbS
  exact ⟨S, mS, (mem_ae_iff_prob_eq_one mS).mp hS, PS, hPS, hPSmap,
    Y, mY, hYlaw, hYval, D, mD, hDval, hDBrownian⟩

end KPZHorizon.KHProveSemiDiscrete2
