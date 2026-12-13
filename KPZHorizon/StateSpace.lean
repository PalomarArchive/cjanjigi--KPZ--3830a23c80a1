module

public import KPZHorizon.Frozen.StateSpace.ASpace
public import KPZHorizon.Frozen.StateSpace.YSpace
public import KPZHorizon.Frozen.StateSpace.XSpace
public import KPZHorizon.Frozen.StateSpace.ASpaceReal
public import KPZHorizon.Frozen.StateSpace.YSpaceReal
public import KPZHorizon.Frozen.StateSpace.XSpaceReal
public import KPZHorizon.Frozen.StateSpace.ASpacePositive
public import KPZHorizon.Frozen.StateSpace.YSpacePositive
public import KPZHorizon.Frozen.StateSpace.XSpacePositive
public import KPZHorizon.Frozen.StateSpace.YSpaceAbove
public import KPZHorizon.Frozen.StateSpace.IsScriptD
public import PathLaws.Queues.Basic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.UniformSpace.CompactConvergence

@[expose] public section

/-!
# The KPZ horizon's finite-path state spaces

Providers for the panel-approved state-space statements.
Source: H, arXiv:2309.17276v3, `Andef`, `Yndef`, `Xndef`,
`definition of script hat D`, and Lemma 2.4 `sDppres`.
Errata: inherited KH-E15 (minimal positive-liminf queue domain), KH-E16
(Borel state spaces and queue maps). KH-E17 and KH-E18 concern proofs only.

The graph `is_script_d` spells out each right-nested prefix queue. Existence,
uniqueness, measurability and membership in the image space are proved below;
there is no map selected using an unproved existence statement.
Finite vectors use `Fin n`, with source coordinate i+1 represented by i.
There are no additional erratum candidates or unresolved source readings here.
-/

open MeasureTheory
open PathLaws.Queues

namespace KPZHorizon

/-- H, `Andef`: the pinned continuous-path carrier is standard Borel. -/
instance pinnedPathStandardBorelSpace : StandardBorelSpace PinnedPath := by
  apply MeasurableSet.standardBorel
  exact (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet

/-- H, `Andef`: finite left slopes, when they exist, are unique. -/
theorem left_slope_unique (f : PinnedPath) (a b : ℝ)
    (ha : has_left_slope f a) (hb : has_left_slope f b) : a = b :=
  tendsto_nhds_unique ha hb

/-- H `Andef` and `Yndef`, KH-E16: the finite graph of allowed left slopes
is Borel, including for an empty path vector. -/
theorem measurableSet_finite_left_slope_graph (n : ℕ) (A : Set ℝ)
    (hA : MeasurableSet A) :
    MeasurableSet {p : (Fin n → PinnedPath) × (Fin n → ℝ) |
      ∀ i, p.2 i ∈ A ∧ has_left_slope (p.1 i) (p.2 i)} := by
  rw [Set.ofPred_forall]
  refine .iInter fun i => ?_
  exact (((measurable_pi_apply i).comp measurable_snd) hA).inter
    (measurableSet_has_left_slope_provider.preimage
      (f := fun p : (Fin n → PinnedPath) × (Fin n → ℝ) => (p.1 i, p.2 i))
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)))

/-- H, `Andef`: a Borel set of allowed slopes gives a Borel state space. -/
-- ERRATUM KH-E16: record the Borel property needed for the path laws.
theorem measurableSet_aSpace_provider (n : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    MeasurableSet (aSpace n A) := by
  -- The Borel slope graph has a unique witness, so its projection is Borel.
  let S : Set ((Fin n → PinnedPath) × (Fin n → ℝ)) :=
    {p | ∀ i, p.2 i ∈ A ∧ has_left_slope (p.1 i) (p.2 i)}
  have hS : MeasurableSet S := measurableSet_finite_left_slope_graph n A hA
  have hinj : Set.InjOn Prod.fst S := by
    intro p hp q hq heq
    apply Prod.ext heq
    funext i
    exact left_slope_unique (p.1 i) _ _ (hp i).2 (heq ▸ (hq i).2)
  have himage : Prod.fst '' S = aSpace n A := by
    ext Y
    constructor
    · rintro ⟨⟨Y, a⟩, ha, rfl⟩
      exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨(Y, a), ha, rfl⟩
  rw [← himage]
  exact hS.image_of_measurable_injOn measurable_fst hinj

/-- H, `Yndef`: the ordered-left-slope state space is Borel. -/
-- ERRATUM KH-E16: slope limits and strict slope gaps admit countable Borel tests.
theorem measurableSet_ySpace_provider (n : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    MeasurableSet (ySpace n A) := by
  let S : Set ((Fin n → PinnedPath) × (Fin n → ℝ)) :=
    {p | (∀ i, p.2 i ∈ A ∧ has_left_slope (p.1 i) (p.2 i)) ∧ StrictMono p.2}
  have hS : MeasurableSet S := by
    change MeasurableSet ({p : (Fin n → PinnedPath) × (Fin n → ℝ) |
      ∀ i, p.2 i ∈ A ∧ has_left_slope (p.1 i) (p.2 i)} ∩ {p | StrictMono p.2})
    apply MeasurableSet.inter
    · exact measurableSet_finite_left_slope_graph n A hA
    · change MeasurableSet {p : (Fin n → PinnedPath) × (Fin n → ℝ) |
        ∀ i j, i < j → p.2 i < p.2 j}
      simp only [Set.ofPred_forall]
      refine .iInter fun i => .iInter fun j => .iInter fun _ => ?_
      exact measurableSet_lt ((measurable_pi_apply i).comp measurable_snd)
        ((measurable_pi_apply j).comp measurable_snd)
  have hinj : Set.InjOn Prod.fst S := by
    intro p hp q hq heq
    apply Prod.ext heq
    funext i
    exact left_slope_unique (p.1 i) _ _ (hp.1 i).2 (heq ▸ (hq.1 i).2)
  have himage : Prod.fst '' S = ySpace n A := by
    ext Y
    constructor
    · rintro ⟨⟨Y, a⟩, ha, rfl⟩
      exact ⟨a, ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨(Y, a), ha, rfl⟩
  rw [← himage]
  exact hS.image_of_measurable_injOn measurable_fst hinj

/-- H, `Xndef`: the strictly increment-ordered state space is Borel. -/
-- ERRATUM KH-E16: rational interior intervals detect strict increment order.
theorem measurableSet_xSpace_provider (n : ℕ) (A : Set ℝ) (hA : MeasurableSet A) :
    MeasurableSet (xSpace n A) := by
  change MeasurableSet (ySpace n A ∩ {η : Fin n → PinnedPath |
    ∀ i j : Fin n, i.1 + 1 = j.1 → increment_lt (η i) (η j)})
  refine (measurableSet_ySpace_provider n A hA).inter ?_
  rw [Set.ofPred_forall]
  refine .iInter fun i => ?_
  rw [Set.ofPred_forall]
  refine .iInter fun j => ?_
  rw [Set.ofPred_forall]
  refine .iInter fun _ => ?_
  exact measurableSet_increment_lt_provider.preimage
    (f := fun η : Fin n → PinnedPath => (η i, η j))
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j))

/-- H, `definition of script hat D` and `sDppres`: every ordered-slope input
has a unique vector of right-nested queue outputs, with all inner domains satisfied. -/
theorem script_d_exists_unique_provider (β : PositiveTemperature) (n : ℕ) (A : Set ℝ)
    (Y : Fin n → PinnedPath) (hY : Y ∈ ySpace n A) :
    ∃! η : Fin n → PinnedPath, is_script_d β Y η := by
  obtain ⟨a, ha, hmono⟩ := hY
  have hex (i : Fin n) : ∃! η, is_d_iterate β i.1 (pathPrefix Y i) η := by
    exact (d_iterate_exists_unique_of_left_slopes_provider β i.1 (pathPrefix Y i)
      (fun j => a ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩)
      (fun j => (ha _).2) (fun _ _ h => hmono h)).1
  classical
  refine ⟨fun i => (hex i).choose, fun i => (hex i).choose_spec.1, ?_⟩
  intro η hη
  funext i
  exact (hex i).choose_spec.2 (η i) (hη i)

/-- H, `QPDpRp`: any guarded departure has the scalar queue formula. -/
theorem is_d_apply_eq (β : PositiveTemperature) (B Y D : PinnedPath)
    (hD : is_d β B Y D) (p : QueueInput β) (hp : p.1 = (B, Y)) (x : ℝ) :
    D x = d β p x := by
  obtain ⟨q, hq, hd⟩ := hD
  have heq : q = p := Subtype.ext (hq.trans hp.symm)
  subst q
  exact hd x

/-- H, `sDppres`: adjacent right-nested prefixes are strictly increment ordered. -/
theorem d_iterate_prefix_lt (β : PositiveTemperature) (n : ℕ)
    (Y : Fin (n + 2) → PinnedPath) (a : Fin (n + 2) → ℝ)
    (ha : ∀ i, has_left_slope (Y i) (a i)) (hmono : StrictMono a)
    (D E : PinnedPath)
    (hD : is_d_iterate β n (fun i => Y i.castSucc) D)
    (hE : is_d_iterate β (n + 1) Y E) : increment_lt D E := by
  induction n generalizing D E with
  | zero =>
      change D = Y 0 at hD
      subst D
      obtain ⟨Z, hZ, hE⟩ := hE
      change Z = Y (Fin.succ 0) at hZ
      subst Z
      -- The first departure is strictly above its driver.
      obtain ⟨p, p', hp, _, hlt, _, _⟩ :=
        d_preserves_increment_order_provider β (Y 0) (Y (Fin.succ 0)) (Y (Fin.succ 0))
          (a 0) (a (Fin.succ 0)) (a (Fin.succ 0)) (ha 0) (ha _) (ha _)
          (hmono (by decide)) (hmono (by decide)) (fun _ _ _ => le_rfl)
      intro x y hxy
      unfold increment
      rw [is_d_apply_eq β _ _ _ hE p hp, is_d_apply_eq β _ _ _ hE p hp]
      exact hlt x y hxy
  | succ n ih =>
      obtain ⟨Z, hZ, hD⟩ := hD
      obtain ⟨Z', hZ', hE⟩ := hE
      -- Apply the induction to the shifted inputs, as in the source.
      have hZZ' : increment_lt Z Z' :=
        ih (fun i => Y i.succ) (fun i => a i.succ) (fun i => ha i.succ)
          (hmono.comp Fin.strictMono_succ) Z Z' hZ hZ'
      have hZs := (d_iterate_exists_unique_of_left_slopes_provider β n
        (fun i => Y i.castSucc.succ) (fun i => a i.castSucc.succ)
        (fun i => ha _) (fun _ _ h => hmono (by simpa only [Fin.lt_def, Fin.val_succ, Fin.val_castSucc] using Nat.succ_lt_succ h))).2 Z hZ
      have hZ's := (d_iterate_exists_unique_of_left_slopes_provider β (n + 1)
        (fun i => Y i.succ) (fun i => a i.succ) (fun i => ha _)
        (hmono.comp Fin.strictMono_succ)).2 Z' hZ'
      -- Strict order is preserved through the common outer driver.
      obtain ⟨p, p', hp, hp', _, _, hstrict⟩ :=
        d_preserves_increment_order_provider β (Y 0) Z Z'
          (a 0) (a (Fin.last n).castSucc.succ) (a (Fin.last (n + 1)).succ)
          (ha 0) hZs hZ's (hmono (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last]; omega))
          (hmono (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.val_last]; omega))
          (fun x y hxy => (hZZ' x y hxy).le)
      intro x y hxy
      unfold increment
      rw [is_d_apply_eq β _ _ _ hD p hp, is_d_apply_eq β _ _ _ hD p hp,
        is_d_apply_eq β _ _ _ hE p' hp', is_d_apply_eq β _ _ _ hE p' hp']
      exact hstrict hZZ' x y hxy

/-- H, Lemma 2.4 `sDppres`: the queue image belongs to `X_n^A`.
No Borel assumption on `A` is needed for this deterministic image theorem. -/
theorem script_d_mem_xSpace_provider (β : PositiveTemperature) (n : ℕ) (A : Set ℝ)
    (Y η : Fin n → PinnedPath) (hY : Y ∈ ySpace n A) (hη : is_script_d β Y η) :
    η ∈ xSpace n A := by
  obtain ⟨a, ha, hmono⟩ := hY
  -- Prefix outputs retain the final input's slope by the queue slope lemma.
  have hs (i : Fin n) : has_left_slope (η i) (a i) := by
    have h := (d_iterate_exists_unique_of_left_slopes_provider β i.1 (pathPrefix Y i)
      (fun j => a ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩)
      (fun j => (ha _).2) (fun _ _ h => hmono h)).2 (η i) (hη i)
    exact h
  refine ⟨⟨a, fun i => ⟨(ha i).1, hs i⟩, hmono⟩, ?_⟩
  intro i j hij
  rcases j with ⟨j, hj⟩
  dsimp only at hij
  subst j
  let P : Fin (i.1 + 2) → PinnedPath := pathPrefix Y ⟨i.1 + 1, hj⟩
  have hEi : is_d_iterate β (i.1 + 1) P (η ⟨i.1 + 1, hj⟩) := hη ⟨i.1 + 1, hj⟩
  have hDi : is_d_iterate β i.1 (fun k => P k.castSucc) (η i) := hη i
  exact d_iterate_prefix_lt β i.1 P
    (fun k => a ⟨k.1, Nat.lt_of_lt_of_le k.2 (Nat.succ_le_of_lt hj)⟩)
    (fun k => (ha _).2) (fun _ _ h => hmono h) (η i) (η ⟨i.1 + 1, hj⟩) hDi hEi

/-- H, `hat D iterated`: right-nested queues have Borel realizations on ordered slopes. -/
theorem d_iterate_map_measurable (β : PositiveTemperature) (n : ℕ) :
    ∃ F : {Y : Fin (n + 1) → PinnedPath // Y ∈ ySpaceReal (n + 1)} → PinnedPath,
      (∀ Y, is_d_iterate β n Y.1 (F Y)) ∧ Measurable F := by
  induction n with
  | zero =>
      exact ⟨fun Y => Y.1 0, fun _ => rfl,
        (measurable_pi_apply 0).comp measurable_subtype_coe⟩
  | succ n ih =>
      obtain ⟨G, hG, mG⟩ := ih
      -- The inner queue is the same recursion on the shifted ordered vector.
      have htail (Y : {Y : Fin (n + 2) → PinnedPath // Y ∈ ySpaceReal (n + 2)}) :
          (fun i : Fin (n + 1) => Y.1 i.succ) ∈ ySpaceReal (n + 1) := by
        obtain ⟨a, ha, hmono⟩ := Y.2
        exact ⟨fun i => a i.succ, fun i => ha i.succ, hmono.comp Fin.strictMono_succ⟩
      let tail : {Y : Fin (n + 2) → PinnedPath // Y ∈ ySpaceReal (n + 2)} →
          {Y : Fin (n + 1) → PinnedPath // Y ∈ ySpaceReal (n + 1)} :=
        fun Y => ⟨fun i => Y.1 i.succ, htail Y⟩
      have mtail : Measurable tail :=
        (Measurable.of_eval (fun i =>
          (measurable_pi_apply i.succ).comp measurable_subtype_coe)).subtype_mk
      have hdomain (Y : {Y : Fin (n + 2) → PinnedPath // Y ∈ ySpaceReal (n + 2)}) :
          queue_domain (Y.1 0) (G (tail Y)) := by
        obtain ⟨a, ha, hmono⟩ := Y.2
        have hs := (d_iterate_exists_unique_of_left_slopes_provider β n
          (tail Y).1 (fun i => a i.succ) (fun i => (ha i.succ).2)
          (hmono.comp Fin.strictMono_succ)).2 (G (tail Y)) (hG (tail Y))
        exact (queue_preserves_left_slopes_provider β (Y.1 0) (G (tail Y))
          (a 0) (a (Fin.last n).succ) (ha 0).2 hs
          (hmono (by simp only [Fin.lt_def, Fin.val_zero, Fin.val_succ, Fin.val_last]; omega))).1
      let input : {Y : Fin (n + 2) → PinnedPath // Y ∈ ySpaceReal (n + 2)} →
          QueueDomain := fun Y => ⟨(Y.1 0, G (tail Y)), hdomain Y⟩
      have minput : Measurable input :=
        (((measurable_pi_apply 0).comp measurable_subtype_coe).prodMk
          (mG.comp mtail)).subtype_mk
      obtain ⟨Q, D, R, hmap, _, mD, _⟩ := queue_maps_measurable_provider β
      refine ⟨fun Y => D (input Y), ?_, mD.comp minput⟩
      intro Y
      exact ⟨G (tail Y), hG (tail Y), (hmap (input Y)).2.1⟩

/-- H, `definition of script hat D` and `mubeta`: the finite-vector queue has a
Borel realization between its source and image subspaces. -/
-- ERRATUM KH-E16: state the measurability required for the subsequent pushforward law.
theorem script_d_map_measurable_provider (β : PositiveTemperature) (n : ℕ) (A : Set ℝ)
    (hA : MeasurableSet A) :
    ∃ F : {Y : Fin n → PinnedPath // Y ∈ ySpace n A} →
        {η : Fin n → PinnedPath // η ∈ xSpace n A},
      (∀ Y, is_script_d β Y.1 (F Y).1) ∧ Measurable F := by
  classical
  have msource : Measurable
      (Subtype.val : {Y : Fin n → PinnedPath // Y ∈ ySpace n A} → Fin n → PinnedPath) :=
    (MeasurableEmbedding.subtype_coe (measurableSet_ySpace_provider n A hA)).measurable
  -- Restrict each Borel prefix queue to the given allowed-slope state space.
  have hprefix (Y : {Y : Fin n → PinnedPath // Y ∈ ySpace n A}) (i : Fin n) :
      pathPrefix Y.1 i ∈ ySpaceReal (i.1 + 1) := by
    obtain ⟨a, ha, hmono⟩ := Y.2
    exact ⟨fun j => a ⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩,
      fun j => ⟨Set.mem_univ _, (ha _).2⟩, fun _ _ h => hmono h⟩
  let prefixInput (i : Fin n) : {Y : Fin n → PinnedPath // Y ∈ ySpace n A} →
      {Y : Fin (i.1 + 1) → PinnedPath // Y ∈ ySpaceReal (i.1 + 1)} :=
    fun Y => ⟨pathPrefix Y.1 i, hprefix Y i⟩
  have mprefix (i : Fin n) : Measurable (prefixInput i) :=
    (Measurable.of_eval (fun j : Fin (i.1 + 1) =>
      (measurable_pi_apply (⟨j.1, Nat.lt_of_lt_of_le j.2 (Nat.succ_le_of_lt i.2)⟩ : Fin n)).comp
        msource)).subtype_mk
  choose G hG mG using fun i : Fin n => d_iterate_map_measurable β i.1
  let output : {Y : Fin n → PinnedPath // Y ∈ ySpace n A} → Fin n → PinnedPath :=
    fun Y i => G i (prefixInput i Y)
  have hout (Y : {Y : Fin n → PinnedPath // Y ∈ ySpace n A}) :
      is_script_d β Y.1 (output Y) := fun i => hG i (prefixInput i Y)
  let F : {Y : Fin n → PinnedPath // Y ∈ ySpace n A} →
      {η : Fin n → PinnedPath // η ∈ xSpace n A} := fun Y =>
    ⟨output Y, script_d_mem_xSpace_provider β n A Y.1 (output Y) Y.2 (hout Y)⟩
  refine ⟨F, hout, ?_⟩
  exact (Measurable.of_eval (fun i => (mG i).comp (mprefix i))).subtype_mk

end KPZHorizon
