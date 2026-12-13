module

public import KPZHorizon.ConsistencyLawAux
public import Mathlib.Order.Preorder.Finite

@[expose] public section

/-! # Consistency of the finite queue laws

H, Lemma 2.8 `lem:OCY_consis` and `eqn:marg`.
The suffix update preserves its Brownian product law and stays independent
of the untouched prefix; iterated deletions give every ordered marginal.
-/

open MeasureTheory ProbabilityTheory PathLaws.Queues PathLaws

namespace KPZHorizon

/-- H, eqn:marg: updating the suffix preserves the deleted product input law.
The untouched prefix stays independent because the update uses only the suffix. -/
theorem nu_deletion_update_provider
    (β : PositiveTemperature) {n : ℕ}
    (lam : OrderedDrifts (n + 1)) (i : Fin (n + 1))
    (ν : Measure (ySpaceReal (n + 1)))
    (hν : is_nu lam (Measure.map Subtype.val ν)) :
    ∃ F : ySpaceReal (n + 1) → (Fin n → PinnedPath),
      Measurable F ∧ (∀ Y, is_deletion_update β i Y.1 (F Y)) ∧
        is_nu (deleteDrifts lam i) (Measure.map F ν) := by
  let : IsProbabilityMeasure (ν.map Subtype.val) := hν.1
  let : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_of_map measurable_subtype_coe.aemeasurable
  let q := n - i.1
  -- Separate the untouched prefix from the deleted driver and its suffix.
  let e : Fin (q + 1) ↪o Fin (n + 1) := OrderEmbedding.ofStrictMono
    (fun k => ⟨i.1 + k.1, by dsimp [q]; omega⟩)
    (by intro j k hjk; change i.1 + j.1 < i.1 + k.1; omega)
  let T : ySpaceReal (n + 1) → ySpaceReal (q + 1) := fun Y =>
    ⟨pathSubvector e Y.1, ySpace_pathSubvector e Set.univ Y.1 Y.2⟩
  have mT : Measurable T :=
    ((measurable_pathSubvector e).comp measurable_subtype_coe).subtype_mk
  have hTν : is_nu (subvectorDrifts lam e) ((ν.map T).map Subtype.val) := by
    rw [Measure.map_map measurable_subtype_coe mT]
    have h := is_nu_pathSubvector lam _ hν e
    rw [Measure.map_map (measurable_pathSubvector e) measurable_subtype_coe] at h
    exact h
  obtain ⟨G, mG, hG⟩ := multiline_update_measurable_ordered β q
  let U : ySpaceReal (n + 1) → Fin i.1 → PinnedPath :=
    fun Y k => Y.1 ⟨k.1, by omega⟩
  let V : ySpaceReal (n + 1) → Fin q → PinnedPath := fun Y => deletionTail i Y.1
  let W : ySpaceReal (n + 1) → Fin q → PinnedPath := fun Y => (G (T Y)).2
  have mU : Measurable U := Measurable.of_eval fun k =>
    (measurable_pi_apply (⟨k.1, by omega⟩ : Fin (n + 1))).comp measurable_subtype_coe
  have mV : Measurable V := Measurable.of_eval fun k =>
    (measurable_pi_apply (⟨i.1 + 1 + k.1, by dsimp [q] at k; omega⟩ : Fin (n + 1))).comp
      measurable_subtype_coe
  have mW : Measurable W := measurable_snd.comp (mG.comp mT)
  have mtail : Measurable (fun Y : ySpaceReal (q + 1) =>
      fun j : Fin q => Y.1 j.succ) := Measurable.of_eval fun j =>
    (measurable_pi_apply j.succ).comp measurable_subtype_coe
  have htail (Y : ySpaceReal (n + 1)) :
      (fun k : Fin q => (T Y).1 k.succ) = V Y := by
    funext k
    apply congrArg Y.1
    apply Fin.ext
    change i.1 + (k.1 + 1) = i.1 + 1 + k.1
    omega
  -- Appendix A preserves the entire suffix product law, for real drifts too.
  have hWlaw : ν.map W = ν.map V := by
    calc
      ν.map W = (ν.map T).map (fun Y => (G Y).2) :=
        (Measure.map_map (measurable_snd.comp mG) mT).symm
      _ = (ν.map T).map (fun Y j => Y.1 j.succ) :=
        multiline_ordered_law β q
          (subvectorDrifts lam e) (ν.map T) hTν G mG hG
      _ = ν.map V := by
        rw [Measure.map_map mtail mT]
        exact congrArg (fun f => ν.map f) (funext htail)
  -- Both old and new suffixes are independent of the untouched prefix.
  have hUTval : IndepFun U (Subtype.val ∘ T) ν :=
    independent_path_blocks ν Subtype.val
      (fun j => (measurable_pi_apply j).comp measurable_subtype_coe)
      (nu_subtype_independent lam ν hν)
      (fun k : Fin i.1 => ⟨k.1, by omega⟩) e (by
        intro j k h
        have hv := congrArg Fin.val h
        change j.1 = i.1 + k.1 at hv
        omega)
  have hUT : IndepFun U T ν := by
    simpa only [IndepFun_iff_Indep, Subtype.instMeasurableSpace,
      MeasurableSpace.comap_comp] using hUTval
  have hUW : IndepFun U W ν := hUT.comp measurable_id (measurable_snd.comp mG)
  have hUV : IndepFun U V ν := by
    have h := hUT.comp measurable_id mtail
    exact h.congr (Filter.Eventually.of_forall fun _ => rfl)
      (Filter.Eventually.of_forall htail)
  have hpairs : ν.map (fun Y => (U Y, W Y)) = ν.map (fun Y => (U Y, V Y)) := by
    rw [hUW.map_prod_eq_prod_map_map mU.aemeasurable mW.aemeasurable,
      hUV.map_prod_eq_prod_map_map mU.aemeasurable mV.aemeasurable, hWlaw]
  -- Reassemble the prefix and suffix, keeping precisely the deletion indexing.
  let L : (Fin i.1 → PinnedPath) × (Fin q → PinnedPath) → Fin n → PinnedPath :=
    fun p j => if h : j.1 < i.1 then p.1 ⟨j.1, h⟩
      else p.2 ⟨j.1 - i.1, by dsimp [q]; omega⟩
  have mL : Measurable L := by
    apply Measurable.of_eval
    intro j
    by_cases hj : j.1 < i.1
    · simpa only [L, dite_eq_left hj, Function.comp_def] using
        (measurable_pi_apply (⟨j.1, hj⟩ : Fin i.1)).comp measurable_fst
    · simpa only [L, dite_eq_right hj, Function.comp_def] using
        (measurable_pi_apply (⟨j.1 - i.1, by dsimp [q]; omega⟩ : Fin q)).comp measurable_snd
  let F : ySpaceReal (n + 1) → Fin n → PinnedPath := fun Y => L (U Y, W Y)
  have mF : Measurable F := mL.comp (mU.prodMk mW)
  have hF (Y : ySpaceReal (n + 1)) : is_deletion_update β i Y.1 (F Y) := by
    refine ⟨(G (T Y)).1, W Y, ?_, ?_⟩
    · have h := hG (T Y)
      rw [htail] at h
      exact h
    · intro j
      dsimp only [F, L]
      split_ifs with hj
      · rw [Fin.succAbove_of_castSucc_lt i j hj]
        rfl
      · rfl
  have hraw (Y : ySpaceReal (n + 1)) : L (U Y, V Y) = deleteCoordinate i Y.1 := by
    funext j
    dsimp only [L]
    split_ifs with hj
    · rw [deleteCoordinate, Function.comp_apply, Fin.succAbove_of_castSucc_lt i j hj]
      rfl
    · rw [deleteCoordinate, Function.comp_apply,
        Fin.succAbove_of_le_castSucc i j (by change i.1 ≤ j.1; omega)]
      apply congrArg Y.1
      apply Fin.ext
      change i.1 + 1 + (j.1 - i.1) = j.1 + 1
      omega
  have hFlaw : ν.map F = (ν.map Subtype.val).map (deleteCoordinate i) := by
    calc
      ν.map F = (ν.map (fun Y => (U Y, W Y))).map L :=
        (Measure.map_map mL (mU.prodMk mW)).symm
      _ = (ν.map (fun Y => (U Y, V Y))).map L := congrArg (fun P => P.map L) hpairs
      _ = ν.map (fun Y => L (U Y, V Y)) := Measure.map_map mL (mU.prodMk mV)
      _ = ν.map (deleteCoordinate i ∘ Subtype.val) :=
        congrArg (fun f => ν.map f) (funext hraw)
      _ = _ := (Measure.map_map (measurable_pathSubvector i.succAboveOrderEmb)
        measurable_subtype_coe).symm
  refine ⟨F, mF, hF, ?_⟩
  rw [hFlaw]
  exact is_nu_pathSubvector lam _ hν i.succAboveOrderEmb

/-- H, Lemma 2.8 (lem:OCY_consis): the deterministic deletion identity
and the updated product input law give the deleted queue-output law. -/
theorem mu_delete_coordinate_provider
    (β : PositiveTemperature) {n : ℕ}
    (lam : OrderedDrifts (n + 1)) (μ : Measure (Fin (n + 1) → PinnedPath))
    (hμ : is_mu β lam μ) (i : Fin (n + 1)) :
    is_mu β (deleteDrifts lam i) (Measure.map (deleteCoordinate i) μ) := by
  -- The final coordinate uses only the original prefix, including an empty one.
  by_cases hi : i = Fin.last n
  · subst i
    exact mu_delete_last β lam μ hμ
  · -- For earlier coordinates, update the suffix and retain its independence.
    obtain ⟨ν, hν, Q, hQ, mQ, rfl⟩ := hμ
    obtain ⟨F, mF, hF, hνF⟩ :=
      nu_deletion_update_provider β lam i ν hν
    -- H's replacement input is ordered, and its queue image is the deleted output.
    have hordered (Y : ySpaceReal (n + 1)) : F Y ∈ ySpaceReal n :=
      deletion_update_mem_ySpace β i Y.1 (F Y) Y.2 (hF Y)
    have hqueue (Y : ySpaceReal (n + 1)) :
        is_script_d β (F Y) (deleteCoordinate i (Q Y).1) :=
      script_d_delete_coordinate_provider β i Y.1 (Q Y).1 (F Y) Y.2 (hQ Y) (hF Y)
    have h := is_mu_of_measurable_realization β (deleteDrifts lam i) ν F
      (fun Y => deleteCoordinate i (Q Y).1) mF hordered hqueue hνF
    have he : (ν.map (fun Y => (Q Y).1)).map (deleteCoordinate i) =
        ν.map (fun Y => deleteCoordinate i (Q Y).1) :=
      Measure.map_map (show Measurable (deleteCoordinate i) from
        measurable_pathSubvector i.succAboveOrderEmb)
        (show Measurable (fun Y => (Q Y).1) from measurable_subtype_coe.comp mQ)
    rw [he]
    exact h

/-- H, Lemma 2.8 (lem:OCY_consis): repeated one-coordinate deletion
retains every ordered subvector, including the empty marginal. -/
theorem mu_subvector_provider
    (β : PositiveTemperature) {n k : ℕ} (lam : OrderedDrifts n)
    (μ : Measure (Fin n → PinnedPath)) (hμ : is_mu β lam μ) (ι : Fin k ↪o Fin n) :
    is_mu β (subvectorDrifts lam ι) (Measure.map (pathSubvector ι) μ) := by
  classical
  induction n generalizing k with
  | zero =>
      have hk : k = 0 := by
        have hcard := Fintype.card_le_of_injective ι ι.injective
        simp only [Fintype.card_fin] at hcard
        omega
      subst k
      have hι : pathSubvector ι = id := by
        funext Y j
        exact Fin.elim0 j
      have hlam : subvectorDrifts lam ι = lam := Subtype.ext (by
        funext j
        exact Fin.elim0 j)
      simpa only [hι, hlam, Measure.map_id] using hμ
  | succ n ih =>
      have hcard : k ≤ n + 1 := by
        simpa only [Fintype.card_fin] using Fintype.card_le_of_injective ι ι.injective
      by_cases hk : k = n + 1
      · -- A full ordered subvector is the original vector.
        subst k
        have hι := ι.strictMono.eq_id
        have hpaths : pathSubvector ι = id := by
          funext Y j
          exact congrArg Y (congrFun hι j)
        have hlam : subvectorDrifts lam ι = lam := Subtype.ext (by
          funext j
          exact congrArg lam.1 (congrFun hι j))
        simpa only [hpaths, hlam, Measure.map_id] using hμ
      · -- Omit an index outside the selected range, then recurse.
        have hnot : ¬ Function.Surjective ι := by
          intro hs
          have hle := Fintype.card_le_of_surjective ι hs
          simp only [Fintype.card_fin] at hle
          omega
        simp only [Function.Surjective, not_forall, not_exists] at hnot
        obtain ⟨i, hi⟩ := hnot
        let κ : Fin k ↪o {x : Fin (n + 1) // x ≠ i} :=
          { toFun := fun j => ⟨ι j, hi j⟩
            inj' := fun j l h => ι.injective (congrArg Subtype.val h)
            map_rel_iff' := ι.map_rel_iff' }
        let ι' : Fin k ↪o Fin n := κ.comp (finSuccAboveOrderIso i).symm.toOrderEmbedding
        have hcomp (j : Fin k) : i.succAbove (ι' j) = ι j :=
          congrArg Subtype.val ((finSuccAboveOrderIso i).apply_symm_apply (κ j))
        have hlam : subvectorDrifts (deleteDrifts lam i) ι' = subvectorDrifts lam ι := by
          apply Subtype.ext
          funext j
          exact congrArg lam.1 (hcomp j)
        have hpaths : pathSubvector ι' ∘ deleteCoordinate i = pathSubvector ι := by
          funext Y j
          exact congrArg Y (hcomp j)
        have hdeleted := mu_delete_coordinate_provider β lam μ hμ i
        have h := ih (deleteDrifts lam i) (μ.map (deleteCoordinate i)) hdeleted ι'
        rw [hlam, Measure.map_map (measurable_pathSubvector ι')
          (show Measurable (deleteCoordinate i) from
            measurable_pathSubvector i.succAboveOrderEmb), hpaths] at h
        exact h

end KPZHorizon
