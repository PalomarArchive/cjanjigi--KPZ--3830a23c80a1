module

public import KPZHorizon.FiniteLaw
public import KPZHorizon.Multiline
public import PathLaws.Queues.Intertwining
public import Mathlib.Order.Fin.Tuple
public import KPZHorizon.Frozen.Consistency.PathSubvector
public import KPZHorizon.Frozen.Consistency.SubvectorDrifts
public import KPZHorizon.Frozen.Consistency.DeleteCoordinate
public import KPZHorizon.Frozen.Consistency.DeleteDrifts
public import KPZHorizon.Frozen.Consistency.JoinQueuePaths
public import KPZHorizon.Frozen.Consistency.DeletionTail
public import KPZHorizon.Frozen.Consistency.IsDeletionUpdate

@[expose] public section

/-!
# Finite queue-law consistency tools

Source: H, Lemma 2.8 `lem:OCY_consis` and Appendix A `queue_iter`.
Collapse the original suffix, intertwine its multiline update, and reassemble
the untouched prefix. The corresponding product-law argument is in
`ConsistencyLaw`.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Queues

namespace KPZHorizon

/-- H, `queue_iter`: replace a nonempty suffix by its right-nested output,
then right-nest it with the prefix. Both sides expose every queue guard. -/
-- ERRATUM KH-E61: D^(j) = D^(i)(Y¹,…,Y^{i-1},P_j), without an extra D.
theorem queue_iter_provider (β : PositiveTemperature) (p q : ℕ)
    (U : Fin p → PinnedPath) (V : Fin (q + 1) → PinnedPath)
    (P η : PinnedPath) (hP : is_d_iterate β q V P) :
    is_d_iterate β (p + q) (joinQueuePaths U V) η ↔
      is_d_iterate β p (Fin.snoc U P) η := by
  induction p generalizing η with
  | zero =>
      -- With no prefix, uniqueness identifies the suffix output with P.
      have hvec : joinQueuePaths U V =
          V ∘ Fin.cast (congrArg (fun k => k + 1) (Nat.zero_add q)) := by
        rw [joinQueuePaths, Fin.append_left_nil U V rfl]
        rfl
      rw [hvec, is_d_iterate_cast_iff β (Nat.zero_add q)]
      change is_d_iterate β q V η ↔ η = P
      exact ⟨fun h => is_d_iterate_unique β q V η P h hP,
        fun h => h.symm ▸ hP⟩
  | succ p ih =>
      -- Remove the first prefix path and apply the same right-nested recursion.
      have hU : U = Fin.cons (U 0) (fun i => U i.succ) := by
        funext i
        exact Fin.cases rfl (fun _ => rfl) i
      have hlen : (p + 1) + q = (p + q) + 1 := Nat.succ_add p q
      have hvec : joinQueuePaths U V =
          (Fin.cons (U 0) (joinQueuePaths (fun i => U i.succ) V)) ∘
            Fin.cast (congrArg (fun k => k + 1) hlen) := by
        rw [joinQueuePaths, hU, Fin.append_cons]
        rfl
      rw [hvec, is_d_iterate_cast_iff β hlen]
      have hsnoc : Fin.snoc (α := fun _ => PinnedPath) U P =
          Fin.cons (α := fun _ => PinnedPath) (U 0)
            (Fin.snoc (α := fun _ => PinnedPath) (fun i => U i.succ) P) := by
        rw [hU, ← Fin.cons_snoc_eq_snoc_cons]
        rfl
      rw [hsnoc]
      change (∃ Z, is_d_iterate β (p + q)
        (joinQueuePaths (fun i => U i.succ) V) Z ∧ is_d β (U 0) Z η) ↔
          ∃ Z, is_d_iterate β p (Fin.snoc (fun i => U i.succ) P) Z ∧
            is_d β (U 0) Z η
      exact exists_congr fun Z => and_congr (ih (fun i => U i.succ) Z) Iff.rfl

/-- H, `lem:OCY_consis`: coordinate restriction is Borel measurable. -/
theorem measurable_pathSubvector {n k : ℕ} (ι : Fin k ↪o Fin n) :
    Measurable (pathSubvector ι) :=
  Measurable.of_eval fun j => measurable_pi_apply (ι j)

/-- H, `lem:OCY_consis`: an ordered subvector retains its finite ordered slopes. -/
theorem ySpace_pathSubvector {n k : ℕ} (ι : Fin k ↪o Fin n)
    (A : Set ℝ) (Y : Fin n → PinnedPath) (hY : Y ∈ ySpace n A) :
    pathSubvector ι Y ∈ ySpace k A := by
  obtain ⟨a, ha, hmono⟩ := hY
  exact ⟨a ∘ ι, fun j => ha (ι j), hmono.comp ι.strictMono⟩

/-- H, `lem:OCY_consis`: restricting independent Brownian inputs keeps their
product-law characterization, including the empty subvector. -/
theorem is_nu_pathSubvector {n k : ℕ} (lam : OrderedDrifts n)
    (ν : Measure (Fin n → PinnedPath)) (hν : is_nu lam ν) (ι : Fin k ↪o Fin n) :
    is_nu (subvectorDrifts lam ι) (Measure.map (pathSubvector ι) ν) := by
  let : IsProbabilityMeasure ν := hν.1
  have hm := measurable_pathSubvector ι
  have mc (j : Fin k) : Measurable (fun Y : Fin k → PinnedPath => (Y j).1) :=
    measurable_subtype_coe.comp (measurable_pi_apply j)
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance,
    (indep_map_iff ν _ hm _ mc).mpr ?_, fun j => ?_⟩
  · -- Restrict independence of whole paths to the retained indices.
    exact hν.2.1.precomp ι.injective
  · -- Each retained coordinate has precisely its original Brownian drift.
    exact (brownian_map_iff ν _ hm _ (mc j) 1 _).mpr (hν.2.2 (ι j))

/-- H, proof of `lem:OCY_consis`: deleting the last output simply removes
its unused input, since every earlier output depends only on its prefix. -/
theorem is_script_d_delete_last (β : PositiveTemperature) {n : ℕ}
    (Y η : Fin (n + 1) → PinnedPath) (hη : is_script_d β Y η) :
    is_script_d β (deleteCoordinate (Fin.last n) Y)
      (deleteCoordinate (Fin.last n) η) := by
  intro j
  have hprefix : pathPrefix (deleteCoordinate (Fin.last n) Y) j =
      pathPrefix Y j.castSucc := by
    funext a
    simp only [pathPrefix, deleteCoordinate, Function.comp_apply, Fin.succAbove_last]
    rfl
  change is_d_iterate β j.1 (pathPrefix (deleteCoordinate (Fin.last n) Y) j)
    (η ((Fin.last n).succAbove j))
  rw [hprefix, Fin.succAbove_last]
  exact hη j.castSucc

/-- H, proof of `lem:OCY_consis`: the last-coordinate marginal needs only
the prefix definition of the queue map, including when the marginal is empty. -/
theorem mu_delete_last (β : PositiveTemperature) {n : ℕ}
    (lam : OrderedDrifts (n + 1)) (μ : Measure (Fin (n + 1) → PinnedPath))
    (hμ : is_mu β lam μ) :
    is_mu β (deleteDrifts lam (Fin.last n))
      (Measure.map (deleteCoordinate (Fin.last n)) μ) := by
  obtain ⟨ν, hν, F, hF, mF, rfl⟩ := hμ
  -- Restrict the inputs on their actual ordered-slope domain.
  let ι := (Fin.last n).succAboveOrderEmb
  let T : ySpaceReal (n + 1) → ySpaceReal n :=
    fun Y => ⟨deleteCoordinate (Fin.last n) Y.1,
      ySpace_pathSubvector ι Set.univ Y.1 Y.2⟩
  have md : Measurable (deleteCoordinate (Fin.last n)) := measurable_pathSubvector ι
  have mT : Measurable T := (md.comp measurable_subtype_coe).subtype_mk
  have hv : (ν.map T).map Subtype.val =
      (ν.map Subtype.val).map (deleteCoordinate (Fin.last n)) := by
    rw [Measure.map_map measurable_subtype_coe mT,
      Measure.map_map md measurable_subtype_coe]
    rfl
  obtain ⟨G, hG, mG⟩ := script_d_map_measurable_provider β n Set.univ MeasurableSet.univ
  refine ⟨ν.map T, hv.symm ▸ is_nu_pathSubvector lam _ hν ι, G, hG, mG, ?_⟩
  -- Deleting the last coordinate commutes pointwise with the queue graph.
  have he (Y : ySpaceReal (n + 1)) :
      deleteCoordinate (Fin.last n) (F Y).1 = (G (T Y)).1 :=
    (script_d_exists_unique_provider β n Set.univ (T Y).1 (T Y).2).unique
      (is_script_d_delete_last β Y.1 (F Y).1 (hF Y)) (hG (T Y))
  calc
    _ = ν.map (fun Y => deleteCoordinate (Fin.last n) (F Y).1) :=
      Measure.map_map md (measurable_subtype_coe.comp mF)
    _ = ν.map (fun Y => (G (T Y)).1) := congrArg (fun f => ν.map f) (funext he)
    _ = _ := (Measure.map_map
      (show Measurable (fun Y : ySpaceReal n => (G Y).1) from
        measurable_subtype_coe.comp mG) mT).symm

/-- H, `intertwining` and `queue_iter_2`: the full updated tuple has the
same right-nested output as the driver followed by its original inputs. -/
theorem multiline_iterate_intertwining (β : PositiveTemperature) (n : ℕ)
    (B : PinnedPath) (V Vhat : Fin (n + 1) → PinnedPath)
    (C : Fin (n + 2) → PinnedPath) (η : PinnedPath)
    (hY : Fin.cons B V ∈ ySpaceReal (n + 2))
    (hη : is_d_iterate β (n + 1) (Fin.cons B V) η)
    (hupdate : is_multiline_update β B V C Vhat) :
    is_d_iterate β n Vhat η := by
  -- The multiline slope lemma supplies the guarded output iterate.
  obtain ⟨a, ha, hmono⟩ := hY
  have hV : V ∈ ySpaceAbove (n + 1) (a 0) :=
    ⟨fun j => a j.succ, fun j => ⟨hmono (Fin.succ_pos j), (ha j.succ).2⟩,
      hmono.comp Fin.strictMono_succ⟩
  obtain ⟨_, b, hb, hbmono⟩ := multiline_update_left_slopes β (a 0) B V
    (ha 0).2 hV C Vhat hupdate
  obtain ⟨⟨rhs, hrhs, _⟩, _⟩ := d_iterate_exists_unique_of_left_slopes_provider
    β n Vhat b (fun j => (hb j).2) hbmono
  cases n with
  | zero =>
      -- The shortest suffix is a single departure, directly from its graph.
      obtain ⟨Z, hZ, hd⟩ := hη
      have heZ : Z = V 0 := hZ
      subst Z
      have hd' : is_d β (C 0) (V 0) (Vhat 0) := (hupdate.2 0).2
      rw [hupdate.1] at hd'
      have he := is_d_unique β B (V 0) η (Vhat 0) hd hd'
      exact he
  | succ n =>
      -- Restrict the residual chain, then apply H's full intertwining identity.
      let R : Fin (n + 2) → PinnedPath := fun j => C j.castSucc
      have hR : is_residual_chain β R V := by
        intro j k hjk
        have he : j.succ = k.castSucc := Fin.ext hjk
        simpa only [R, he] using (hupdate.2 j).1
      have hfirst : R ⟨0, by omega⟩ = B := hupdate.1
      have hleft : is_d_iterate β (n + 2)
          (Fin.cons (R ⟨0, by omega⟩) V) η := by
        rw [hfirst]
        exact hη
      have hright : is_d_iterate β (n + 2 - 1)
          (Vhat ∘ Fin.cast (Nat.sub_add_cancel (by omega : 1 ≤ n + 2))) rhs :=
        (is_d_iterate_cast_iff β (by omega : n + 2 - 1 = n + 1) Vhat rhs).mpr hrhs
      have he := d_iterate_intertwining_provider (n + 2) (by omega) R V Vhat β
        hR (fun j => (hupdate.2 j).2) η rhs hleft hright
      exact he.symm ▸ hrhs

/-- H, `queue_iter_2`: every suffix prefix has the same output after removing
its first line and updating the remaining lines with that line as driver.
For a two-line suffix this is the definition of D_β, without invoking A.3. -/
-- ERRATUM KH-E61: use right nesting, R_β, and the definitional shortest suffix.
theorem queue_iter_2_provider (β : PositiveTemperature) (q : ℕ)
    (B : PinnedPath) (V Vhat : Fin (q + 1) → PinnedPath)
    (C η : Fin (q + 2) → PinnedPath)
    (hY : Fin.cons B V ∈ ySpaceReal (q + 2))
    (hη : is_script_d β (Fin.cons B V) η)
    (hupdate : is_multiline_update β B V C Vhat) :
    is_script_d β Vhat (deleteCoordinate 0 η) := by
  intro j
  -- Apply the full identity to precisely the prefix ending at this coordinate.
  let Cj : Fin (j.1 + 2) → PinnedPath := fun k => C ⟨k.1, by omega⟩
  have hprefix : Fin.cons B (pathPrefix V j) =
      pathPrefix (Fin.cons B V) j.succ := by
    funext k
    exact Fin.cases rfl (fun _ => rfl) k
  have hYj : Fin.cons B (pathPrefix V j) ∈ ySpaceReal (j.1 + 2) := by
    rw [hprefix]
    obtain ⟨a, ha, hmono⟩ := hY
    exact ⟨fun k => a ⟨k.1, by omega⟩, fun k => ha _, fun _ _ h => hmono h⟩
  have hupdatej : is_multiline_update β B (pathPrefix V j) Cj (pathPrefix Vhat j) :=
    ⟨hupdate.1, fun k => hupdate.2 ⟨k.1, by omega⟩⟩
  have hηj : is_d_iterate β (j.1 + 1) (Fin.cons B (pathPrefix V j)) (η j.succ) := by
    rw [hprefix]
    exact hη j.succ
  exact multiline_iterate_intertwining β j.1 B (pathPrefix V j) (pathPrefix Vhat j)
    Cj (η j.succ) hYj hηj hupdatej

/-- H, `queue_iter`: evaluation of a concatenation uses the prefix before
the split and the appropriately reindexed suffix thereafter. -/
theorem joinQueuePaths_apply {p q : ℕ} (U : Fin p → PinnedPath)
    (V : Fin (q + 1) → PinnedPath) (k : Fin (p + q + 1)) :
    joinQueuePaths U V k = if h : k.1 < p then U ⟨k.1, h⟩
      else V ⟨k.1 - p, by omega⟩ := by
  unfold joinQueuePaths
  change Fin.append U V (Fin.cast (Nat.add_assoc p q 1) k) = _
  split_ifs with hk
  · have he : Fin.cast (Nat.add_assoc p q 1) k =
        Fin.castAdd (q + 1) ⟨k.1, hk⟩ := Fin.ext rfl
    rw [he, Fin.append_left]
  · have he : Fin.cast (Nat.add_assoc p q 1) k =
        Fin.natAdd p ⟨k.1 - p, by omega⟩ := Fin.ext (by change k.1 = p + (k.1 - p); omega)
    rw [he, Fin.append_right]

/-- H, `eqn:marg`: deleting an output coordinate gives the full queue image
of the untouched input prefix followed by the updated suffix. -/
-- ERRATUM KH-E61: the replacement uses the corrected right-nested suffix identity.
theorem script_d_delete_coordinate_provider (β : PositiveTemperature) {n : ℕ}
    (i : Fin (n + 1)) (Y η : Fin (n + 1) → PinnedPath) (Z : Fin n → PinnedPath)
    (hY : Y ∈ ySpaceReal (n + 1)) (hη : is_script_d β Y η)
    (hZ : is_deletion_update β i Y Z) :
    is_script_d β Z (deleteCoordinate i η) := by
  obtain ⟨C, Yhat, hupdate, hZ⟩ := hZ
  intro j
  by_cases hji : j.1 < i.1
  · -- An output before the deletion has exactly its original input prefix.
    have hskip : i.succAbove j = j.castSucc :=
      Fin.succAbove_of_castSucc_lt i j hji
    have hprefix : pathPrefix Z j = pathPrefix Y j.castSucc := by
      funext k
      have hk : k.1 < i.1 := by omega
      have hlt : (⟨k.1, by omega⟩ : Fin n).castSucc < i := hk
      rw [pathPrefix, hZ, dite_eq_left hk,
        Fin.succAbove_of_castSucc_lt i _ hlt]
      rfl
    change is_d_iterate β j.1 (pathPrefix Z j) (η (i.succAbove j))
    rw [hprefix, hskip]
    exact hη j.castSucc
  · -- Split the retained output into an untouched prefix and a nonempty suffix.
    let q := j.1 - i.1
    let U : Fin i.1 → PinnedPath := fun k => Y ⟨k.1, by omega⟩
    let V : Fin (q + 1) → PinnedPath := fun k => Y ⟨i.1 + 1 + k.1, by dsimp [q]; omega⟩
    let W : Fin (q + 2) → PinnedPath := fun k => Y ⟨i.1 + k.1, by dsimp [q]; omega⟩
    let Vhat : Fin (q + 1) → PinnedPath := fun k => Yhat ⟨k.1, by dsimp [q]; omega⟩
    let Cj : Fin (q + 2) → PinnedPath := fun k => C ⟨k.1, by dsimp [q]; omega⟩
    have hW : W = Fin.cons (Y i) V := by
      funext k
      refine Fin.cases ?_ (fun l => ?_) k
      · rfl
      · change Y ⟨i.1 + (l.1 + 1), _⟩ = Y ⟨i.1 + 1 + l.1, _⟩
        exact congrArg Y (Fin.ext (by dsimp only; omega))
    have hWY : W ∈ ySpaceReal (q + 2) := by
      obtain ⟨a, ha, hmono⟩ := hY
      exact ⟨fun k => a ⟨i.1 + k.1, by dsimp [q]; omega⟩,
        fun k => ha _, fun _ _ h => hmono (by change i.1 + _ < i.1 + _; omega)⟩
    -- The ordered-slope domain gives the inner output and every queue guard.
    obtain ⟨a, ha, hmono⟩ := hWY
    obtain ⟨⟨P, hP, _⟩, _⟩ := d_iterate_exists_unique_of_left_slopes_provider
      β (q + 1) W a (fun k => (ha k).2) hmono
    -- First collapse the original suffix, as in `queue_iter`.
    have hlen : i.1 + (q + 1) = j.1 + 1 := by dsimp [q]; omega
    have hvec : joinQueuePaths U W = pathPrefix Y j.succ ∘
        Fin.cast (congrArg (fun k => k + 1) hlen) := by
      funext k
      rw [joinQueuePaths_apply]
      split_ifs with hk
      · rfl
      · change Y ⟨i.1 + (k.1 - i.1), _⟩ = Y ⟨k.1, _⟩
        exact congrArg Y (Fin.ext (by dsimp only; omega))
    have hleft : is_d_iterate β (i.1 + (q + 1)) (joinQueuePaths U W) (η j.succ) := by
      rw [hvec]
      exact (is_d_iterate_cast_iff β hlen _ _).mpr (hη j.succ)
    have hcollapsed : is_d_iterate β i.1 (Fin.snoc U P) (η j.succ) :=
      (queue_iter_provider β i.1 (q + 1) U W P (η j.succ) hP).mp hleft
    -- Then intertwine that suffix using its multiline update.
    have hupdatej : is_multiline_update β (Y i) V Cj Vhat := by
      refine ⟨hupdate.1, ?_⟩
      intro k
      exact hupdate.2 ⟨k.1, by dsimp [q]; omega⟩
    have hPY : Fin.cons (Y i) V ∈ ySpaceReal (q + 2) := by
      rw [← hW]
      exact ⟨a, ha, hmono⟩
    have hP' : is_d_iterate β q Vhat P :=
      multiline_iterate_intertwining β q (Y i) V Vhat Cj P hPY (hW ▸ hP) hupdatej
    -- Replace it by the updated suffix with the same output, then reassemble.
    have hright : is_d_iterate β (i.1 + q) (joinQueuePaths U Vhat) (η j.succ) :=
      (queue_iter_provider β i.1 q U Vhat P (η j.succ) hP').mpr hcollapsed
    have hlen' : i.1 + q = j.1 := by dsimp [q]; omega
    have hvec' : joinQueuePaths U Vhat = pathPrefix Z j ∘
        Fin.cast (congrArg (fun k => k + 1) hlen') := by
      funext k
      rw [joinQueuePaths_apply]
      change (if h : k.1 < i.1 then U ⟨k.1, h⟩ else Vhat ⟨k.1 - i.1, _⟩) =
        Z ⟨k.1, _⟩
      rw [hZ]
      split_ifs with hk
      · have hlt : (⟨k.1, by omega⟩ : Fin n).castSucc < i := hk
        rw [Fin.succAbove_of_castSucc_lt i _ hlt]
        rfl
      · rfl
    rw [hvec'] at hright
    have hskip : i.succAbove j = j.succ :=
      Fin.succAbove_of_le_castSucc i j (by change i.1 ≤ j.1; omega)
    change is_d_iterate β j.1 (pathPrefix Z j) (η (i.succAbove j))
    rw [hskip]
    exact (is_d_iterate_cast_iff β hlen' _ _).mp hright

/-- H, proof of `lem:OCY_consis`: any measurable realization of the queue
graph on ordered-slope inputs with product Brownian law has the output law μ. -/
theorem is_mu_of_measurable_realization {Ω : Type*} [MeasurableSpace Ω]
    (β : PositiveTemperature) {n : ℕ} (lam : OrderedDrifts n) (ν : Measure Ω)
    (Y η : Ω → (Fin n → PinnedPath)) (mY : Measurable Y)
    (hY : ∀ ω, Y ω ∈ ySpaceReal n) (hη : ∀ ω, is_script_d β (Y ω) (η ω))
    (hν : is_nu lam (Measure.map Y ν)) : is_mu β lam (Measure.map η ν) := by
  -- Transport the supplied input law on the actual state-space subtype.
  let T : Ω → ySpaceReal n := fun ω => ⟨Y ω, hY ω⟩
  have mT : Measurable T := mY.subtype_mk
  have hmap : (ν.map T).map Subtype.val = ν.map Y := by
    rw [Measure.map_map measurable_subtype_coe mT]
    rfl
  obtain ⟨G, hG, mG⟩ := script_d_map_measurable_provider β n Set.univ MeasurableSet.univ
  refine ⟨ν.map T, hmap.symm ▸ hν, G, hG, mG, ?_⟩
  -- Uniqueness compares this realization with the accepted measurable queue map.
  have he (ω : Ω) : η ω = (G (T ω)).1 :=
    (script_d_exists_unique_provider β n Set.univ (Y ω) (hY ω)).unique
      (hη ω) (hG (T ω))
  calc
    ν.map η = ν.map (fun ω => (G (T ω)).1) := congrArg (fun f => ν.map f) (funext he)
    _ = (ν.map T).map (fun Y => (G Y).1) :=
      (Measure.map_map (measurable_subtype_coe.comp mG) mT).symm

/-- H, `eqn:marg` and Lemma A.4: the replacement input remains in the
ordered finite-slope state space, with all suffix slopes above the deleted driver. -/
theorem deletion_update_mem_ySpace (β : PositiveTemperature) {n : ℕ} (i : Fin (n + 1))
    (Y : Fin (n + 1) → PinnedPath) (Z : Fin n → PinnedPath)
    (hY : Y ∈ ySpaceReal (n + 1)) (hZ : is_deletion_update β i Y Z) :
    Z ∈ ySpaceReal n := by
  obtain ⟨a, ha, hmono⟩ := hY
  obtain ⟨C, V, hupdate, hZ⟩ := hZ
  have htail : deletionTail i Y ∈ ySpaceAbove (n - i.1) (a i) := by
    refine ⟨fun k => a ⟨i.1 + 1 + k.1, by omega⟩, ?_, ?_⟩
    · intro k
      exact ⟨hmono (by change i.1 < i.1 + 1 + k.1; omega), (ha _).2⟩
    · intro j k hjk
      exact hmono (by change i.1 + 1 + j.1 < i.1 + 1 + k.1; omega)
  obtain ⟨_, b, hb, hbmono⟩ := multiline_update_left_slopes β (a i) (Y i)
    (deletionTail i Y) (ha i).2 htail C V hupdate
  -- Prefix slopes lie below the driver, and updated suffix slopes lie above it.
  refine ⟨fun j => if h : j.1 < i.1 then a (i.succAbove j)
    else b ⟨j.1 - i.1, by omega⟩, ?_, ?_⟩
  · intro j
    refine ⟨Set.mem_univ _, ?_⟩
    rw [hZ j]
    dsimp only
    split_ifs with hj
    · exact (ha _).2
    · exact (hb _).2
  · intro j k hjk
    dsimp only
    split_ifs with hj hk
    · exact hmono (i.succAboveOrderEmb.strictMono hjk)
    · have hai : a (i.succAbove j) < a i := by
        rw [Fin.succAbove_of_castSucc_lt i j hj]
        exact hmono hj
      exact hai.trans (hb _).1
    · change j.1 < k.1 at hjk
      omega
    · apply hbmono
      change j.1 - i.1 < k.1 - i.1
      change j.1 < k.1 at hjk
      omega

end KPZHorizon
