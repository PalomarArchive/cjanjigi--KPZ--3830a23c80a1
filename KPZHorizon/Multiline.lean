module

public import KPZHorizon.StateSpace
public import KPZHorizon.FiniteLaw
public import KPZHorizon.Frozen.Multiline.IsMultilineUpdate

@[expose] public section

/-!
# Multiline update

H, Appendix A, `multiline process` and Lemma A.4
`multiline process well-defined`. The ordered-slope Borel recursion supplies
the fixed-driver realization. Theorem A.5 is proved in `MultilineInvariant`.
Errata KH-E16 and KH-E58: Borel realization on the exact slope domain,
corrected departure order, and slope limits at minus infinity.
The graph includes the final residual, as required by KH-E59.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws PathLaws.Queues

namespace KPZHorizon

/-- H, `multiline process`: after the first line, the same update graph
runs on the remaining inputs with the first residual as driver. -/
theorem multiline_update_tail (β : PositiveTemperature) {n : ℕ}
    (B : PinnedPath) (Y : Fin (n + 1) → PinnedPath)
    (C : Fin (n + 2) → PinnedPath) (Ybar : Fin (n + 1) → PinnedPath)
    (h : is_multiline_update β B Y C Ybar) :
    is_multiline_update β (C (Fin.succ 0)) (fun i => Y i.succ)
      (fun i => C i.succ) (fun i => Ybar i.succ) := by
  exact ⟨rfl, fun i => h.2 i.succ⟩

/-- H, `multiline process` and Theorem A.5: prepend one queue to an update
of the remaining lines, retaining every residual including the terminal one. -/
theorem multiline_update_cons (β : PositiveTemperature) {n : ℕ}
    (B Y₀ R D : PinnedPath) (Y Ybar : Fin n → PinnedPath)
    (C : Fin (n + 1) → PinnedPath)
    (hR : is_r β B Y₀ R) (hD : is_d β B Y₀ D)
    (h : is_multiline_update β R Y C Ybar) :
    is_multiline_update β B (Fin.cons Y₀ Y) (Fin.cons B C) (Fin.cons D Ybar) := by
  refine ⟨rfl, ?_⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change is_r β B Y₀ (C 0) ∧ is_d β B Y₀ D
    rw [h.1]
    exact ⟨hR, hD⟩
  · simpa only [Fin.castSucc_succ, Fin.cons_succ] using h.2 j

/-- H, `lem:OCYlim`: the slope conclusions apply to any realizations of the
residual and departure graphs, independently of their integral witnesses. -/
theorem queue_graph_left_slopes (β : PositiveTemperature) (B Y R D : PinnedPath)
    (a b : ℝ) (hB : has_left_slope B a) (hY : has_left_slope Y b) (hab : a < b)
    (hR : is_r β B Y R) (hD : is_d β B Y D) :
    has_left_slope R a ∧ has_left_slope D b := by
  obtain ⟨_, p, hp, hr, hd⟩ :=
    queue_preserves_left_slopes_provider β B Y a b hB hY hab
  obtain ⟨pR, hpR, hR⟩ := hR
  obtain ⟨pD, hpD, hD⟩ := hD
  have heR : pR = p := Subtype.ext (hpR.trans hp.symm)
  have heD : pD = p := Subtype.ext (hpD.trans hp.symm)
  subst pR
  subst pD
  -- The graph equalities identify the functions occurring in the slope limits.
  constructor
  · simpa only [has_left_slope, hR] using hr
  · simpa only [has_left_slope, hD] using hd

/-- H, `QPDpRp`: the guarded residual graph is single-valued. -/
theorem queue_residual_unique (β : PositiveTemperature) (B Y R R' : PinnedPath)
    (hR : is_r β B Y R) (hR' : is_r β B Y R') : R = R' := by
  obtain ⟨p, hp, hr⟩ := hR
  obtain ⟨p', hp', hr'⟩ := hR'
  have heq : p = p' := Subtype.ext (hp.trans hp'.symm)
  subst p'
  exact Subtype.ext (ContinuousMap.ext (fun y => (hr y).trans (hr' y).symm))

/-- H, `multiline process`: each guarded queue is single-valued, hence so is
the entire finite update, including its last residual. -/
theorem multiline_update_unique (β : PositiveTemperature) {n : ℕ}
    (B : PinnedPath) (Y : Fin n → PinnedPath)
    (C C' : Fin (n + 1) → PinnedPath) (Ybar Ybar' : Fin n → PinnedPath)
    (h : is_multiline_update β B Y C Ybar)
    (h' : is_multiline_update β B Y C' Ybar') :
    (C, Ybar) = (C', Ybar') := by
  have hC : C = C' := by
    funext i
    induction i using Fin.induction with
    | zero => exact h.1.trans h'.1.symm
    | succ i ih =>
        apply queue_residual_unique β (C i.castSucc) (Y i) _ _ (h.2 i).1
        rw [ih]
        exact (h'.2 i).1
  apply Prod.ext hC
  funext i
  apply is_d_unique β (C i.castSucc) (Y i) _ _ (h.2 i).2
  rw [hC]
  exact (h'.2 i).2

/-- H, Lemma A.4 `multiline process well-defined`: induction retains the
driver's slope in every residual and the original slopes in every departure. -/
theorem multiline_update_left_slopes (β : PositiveTemperature) {n : ℕ} (a : ℝ)
    (B : PinnedPath) (Y : Fin n → PinnedPath)
    (hB : has_left_slope B a) (hY : Y ∈ ySpaceAbove n a)
    (C : Fin (n + 1) → PinnedPath) (Ybar : Fin n → PinnedPath)
    (h : is_multiline_update β B Y C Ybar) :
    (∀ i, has_left_slope (C i) a) ∧ Ybar ∈ ySpaceAbove n a := by
  obtain ⟨b, hb, hmono⟩ := hY
  -- At the next line the same positive slope gap is available.
  have hC : ∀ i, has_left_slope (C i) a := by
    intro i
    induction i using Fin.induction with
    | zero => rw [h.1]; exact hB
    | succ i ih =>
        exact (queue_graph_left_slopes β _ _ _ _ a (b i) ih (hb i).2
          (hb i).1 (h.2 i).1 (h.2 i).2).1
  refine ⟨hC, b, fun i => ⟨(hb i).1, ?_⟩, hmono⟩
  exact (queue_graph_left_slopes β _ _ _ _ a (b i) (hC i.castSucc)
    (hb i).2 (hb i).1 (h.2 i).1 (h.2 i).2).2

/-- H, `multiline process` and `eqn:marg`: the Borel queue recursion also
allows the driver slope to vary over the ordered-slope input space. -/
theorem multiline_update_measurable_ordered (β : PositiveTemperature) (n : ℕ) :
    ∃ F : ySpaceReal (n + 1) →
        (Fin (n + 1) → PinnedPath) × (Fin n → PinnedPath),
      Measurable F ∧ ∀ Y, is_multiline_update β (Y.1 0)
        (fun i => Y.1 i.succ) (F Y).1 (F Y).2 := by
  induction n with
  | zero =>
      refine ⟨fun Y => (fun _ => Y.1 0, Fin.elim0), ?_, ?_⟩
      · exact (Measurable.of_eval fun _ =>
          (measurable_pi_apply 0).comp measurable_subtype_coe).prodMk
          (Measurable.of_eval fun i => Fin.elim0 i)
      · intro Y
        exact ⟨rfl, fun i => Fin.elim0 i⟩
  | succ n ih =>
      obtain ⟨G, mG, hG⟩ := ih
      obtain ⟨Q, D, R, hmap, _, mD, mR⟩ := queue_maps_measurable_provider β
      -- The first pair has a positive limiting slope gap on this entire subtype.
      have hfirst (Y : ySpaceReal (n + 2)) : queue_domain (Y.1 0) (Y.1 1) := by
        obtain ⟨a, ha, hmono⟩ := Y.2
        exact (queue_preserves_left_slopes_provider β _ _ (a 0) (a 1)
          (ha 0).2 (ha 1).2 (hmono (by change (0 : ℕ) < 1; omega))).1
      let input : ySpaceReal (n + 2) → QueueDomain :=
        fun Y => ⟨(Y.1 0, Y.1 1), hfirst Y⟩
      have minput : Measurable input :=
        (((measurable_pi_apply 0).comp measurable_subtype_coe).prodMk
          ((measurable_pi_apply 1).comp measurable_subtype_coe)).subtype_mk
      have htail (Y : ySpaceReal (n + 2)) :
          Fin.cons (R (input Y)) (fun i : Fin n => Y.1 i.succ.succ) ∈
            ySpaceReal (n + 1) := by
        obtain ⟨a, ha, hmono⟩ := Y.2
        have hR : has_left_slope (R (input Y)) (a 0) :=
          (queue_graph_left_slopes β _ _ _ _ (a 0) (a 1) (ha 0).2 (ha 1).2
            (hmono (by change (0 : ℕ) < 1; omega)) (hmap (input Y)).2.2 (hmap (input Y)).2.1).1
        refine ⟨Fin.cons (a 0) (fun i : Fin n => a i.succ.succ), ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact ⟨Set.mem_univ _, hR⟩
          · exact ha j.succ.succ
        · exact Fin.strictMono_cons.mpr
            ⟨fun j => hmono (by change 0 < j.1 + 1 + 1; omega),
              (hmono.comp Fin.strictMono_succ).comp Fin.strictMono_succ⟩
      let T : ySpaceReal (n + 2) → ySpaceReal (n + 1) :=
        fun Y => ⟨Fin.cons (R (input Y)) (fun i => Y.1 i.succ.succ), htail Y⟩
      have mT : Measurable T := by
        apply Measurable.subtype_mk
        apply Measurable.of_eval
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact mR.comp minput
        · exact (measurable_pi_apply j.succ.succ).comp measurable_subtype_coe
      let F : ySpaceReal (n + 2) →
          (Fin (n + 2) → PinnedPath) × (Fin (n + 1) → PinnedPath) := fun Y =>
        (Fin.cons (Y.1 0) (G (T Y)).1, Fin.cons (D (input Y)) (G (T Y)).2)
      refine ⟨F, ?_, ?_⟩
      · apply Measurable.prodMk
        · apply Measurable.of_eval
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · change Measurable (fun Y : ySpaceReal (n + 2) => Y.1 0)
            exact (measurable_pi_apply 0).comp measurable_subtype_coe
          · exact (measurable_pi_apply j).comp (measurable_fst.comp (mG.comp mT))
        · apply Measurable.of_eval
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact mD.comp minput
          · exact (measurable_pi_apply j).comp (measurable_snd.comp (mG.comp mT))
      · intro Y
        -- Prepend the first departure and driver to the residual-tail update.
        refine ⟨rfl, ?_⟩
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · change is_r β (Y.1 0) (Y.1 1) ((G (T Y)).1 0) ∧
            is_d β (Y.1 0) (Y.1 1) (D (input Y))
          rw [(hG (T Y)).1]
          exact ⟨(hmap (input Y)).2.2, (hmap (input Y)).2.1⟩
        · simpa only [F, T, ← Fin.succ_castSucc, Fin.cons_succ] using (hG (T Y)).2 j

/-- H, `multiline process` and Lemma A.4: finite recursion of the Borel
single-queue maps realizes the update on its slope domain, also for no lines. -/
theorem multiline_update_measurable_all (β : PositiveTemperature) (n : ℕ) (a : ℝ) :
    ∃ F : {p : PinnedPath × (Fin n → PinnedPath) //
        has_left_slope p.1 a ∧ p.2 ∈ ySpaceAbove n a} →
        (Fin (n + 1) → PinnedPath) × (Fin n → PinnedPath),
      Measurable F ∧
        ∀ p, is_multiline_update β p.1.1 p.1.2 (F p).1 (F p).2 := by
  obtain ⟨F, mF, hF⟩ := multiline_update_measurable_ordered β n
  -- Prepend the fixed-slope driver to view the same inputs as an ordered tuple.
  have hordered (p : {p : PinnedPath × (Fin n → PinnedPath) //
      has_left_slope p.1 a ∧ p.2 ∈ ySpaceAbove n a}) :
      Fin.cons p.1.1 p.1.2 ∈ ySpaceReal (n + 1) := by
    obtain ⟨b, hb, hmono⟩ := p.2.2
    refine ⟨Fin.cons a b, ?_, Fin.strictMono_cons.mpr ⟨fun j => (hb j).1, hmono⟩⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨Set.mem_univ _, p.2.1⟩
    · exact ⟨Set.mem_univ _, (hb j).2⟩
  let T : {p : PinnedPath × (Fin n → PinnedPath) //
      has_left_slope p.1 a ∧ p.2 ∈ ySpaceAbove n a} → ySpaceReal (n + 1) :=
    fun p => ⟨Fin.cons p.1.1 p.1.2, hordered p⟩
  have mT : Measurable T := by
    apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_fst.comp measurable_subtype_coe
    · exact (measurable_pi_apply j).comp (measurable_snd.comp measurable_subtype_coe)
  -- Restriction preserves every residual and departure, also for no input lines.
  exact ⟨F ∘ T, mF.comp mT, fun p => hF (T p)⟩

/-- H, Lemma A.4 `multiline process well-defined`: a driver of left slope
`a` and a state in `Y_n^((a,∞))` give a unique update. Every residual
has slope `a`, and the output remains in the same state space. The slope
argument is at minus infinity, so each queue has a positive limiting gap. -/
-- ERRATUM KH-E58: use the corrected argument order and the limit at minus infinity.
theorem multiline_update_well_defined_provider
    (β : PositiveTemperature) (n : ℕ) (hn : 0 < n) (a : ℝ)
    (B : PinnedPath) (Y : Fin n → PinnedPath)
    (hB : has_left_slope B a) (hY : Y ∈ ySpaceAbove n a) :
    (∃! out : (Fin (n + 1) → PinnedPath) × (Fin n → PinnedPath),
      is_multiline_update β B Y out.1 out.2) ∧
    ∀ (C : Fin (n + 1) → PinnedPath) (Ybar : Fin n → PinnedPath),
      is_multiline_update β B Y C Ybar →
        (∀ i, has_left_slope (C i) a) ∧ Ybar ∈ ySpaceAbove n a := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
      obtain ⟨F, _, hF⟩ := multiline_update_measurable_all β (n + 1) a
      let p : {p : PinnedPath × (Fin (n + 1) → PinnedPath) //
          has_left_slope p.1 a ∧ p.2 ∈ ySpaceAbove (n + 1) a} := ⟨(B, Y), hB, hY⟩
      refine ⟨⟨F p, hF p, ?_⟩, ?_⟩
      · intro out hout
        exact multiline_update_unique β B Y out.1 (F p).1 out.2 (F p).2 hout (hF p)
      · intro C Ybar h
        exact multiline_update_left_slopes β a B Y hB hY C Ybar h

/-- The measurable update implicit in H's `multiline process` Markov-chain
definition: on exactly the supplied slope and state-space domain there is
a Borel realization of the full update graph. No default values are assigned
to input paths outside that domain. -/
-- ERRATUM KH-E16: record the Borel map required by the multiline Markov chain.
-- ERRATUM KH-E58: use the corrected first departure in the update graph.
theorem multiline_update_measurable_provider
    (β : PositiveTemperature) (n : ℕ) (hn : 0 < n) (a : ℝ) :
    ∃ F : {p : PinnedPath × (Fin n → PinnedPath) //
        has_left_slope p.1 a ∧ p.2 ∈ ySpaceAbove n a} →
        (Fin (n + 1) → PinnedPath) × (Fin n → PinnedPath),
      Measurable F ∧
        ∀ p, is_multiline_update β p.1.1 p.1.2 (F p).1 (F p).2 := by
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n => exact multiline_update_measurable_all β (n + 1) a

end KPZHorizon
