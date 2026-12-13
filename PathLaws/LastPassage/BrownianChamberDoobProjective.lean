module

public import PathLaws.LastPassage.BrownianChamberDoobFiniteLaws
public import PathLaws.Extension.Provider.KolmogorovExtension

/-! # Projectivity of the coalesced Brownian chamber entrance -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PathLaws

/-- Histories depend only on their observed times, by
`brownianChamberEntranceHistoryLaw` and `brownianChamberEntranceHistoryKernel`. -/
theorem brownianChamberEntranceHistoryLaw_congr (n k : ℕ) (t u : ℕ → ℝ≥0)
    (h : ∀ i, i < k → t i = u i) :
    brownianChamberEntranceHistoryLaw n t k = brownianChamberEntranceHistoryLaw n u k := by
  -- The initial transition and every elapsed time agree before the cutoff.
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [brownianChamberEntranceHistoryLaw, brownianChamberEntranceHistoryLaw,
      ih (fun i hi => h i (by omega))]
    have hk : brownianChamberEntranceHistoryKernel n t k =
        brownianChamberEntranceHistoryKernel n u k := by
      cases k with
      | zero => simp only [brownianChamberEntranceHistoryKernel, h 0 (by omega)]
      | succ k => simp only [brownianChamberEntranceHistoryKernel,
          h (k + 1) (by omega), h k (by omega)]
    rw [hk]

private theorem history_lintegral_succ (n k : ℕ) (t : ℕ → ℝ≥0) (ht : 0 < t 0)
    {f : (Fin (k + 1) → BrownianChamber n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂brownianChamberEntranceHistoryLaw n t (k + 1) =
      ∫⁻ x, ∫⁻ y, f (Fin.snoc x y) ∂brownianChamberEntranceHistoryKernel n t k x
        ∂brownianChamberEntranceHistoryLaw n t k := by
  -- Unpack the append map, then integrate the kernel product.
  let : IsProbabilityMeasure (brownianChamberEntranceHistoryLaw n t k) :=
    brownianChamberEntranceHistoryLaw_isProbabilityMeasure n t ht k
  let : IsMarkovKernel (brownianChamberEntranceHistoryKernel n t k) :=
    brownianChamberEntranceHistoryKernel_isMarkov n t ht k
  rw [brownianChamberEntranceHistoryLaw, lintegral_map hf (measurable_snoc_history n k)]
  exact Measure.lintegral_compProd (hf.comp (measurable_snoc_history n k))

/-- Deleting the penultimate observation combines its two adjacent transitions,
by `brownianChamberDoobKernel_semigroup`. -/
theorem brownianChamberEntranceHistoryLaw_dropPenultimate (n k : ℕ)
    (t u : ℕ → ℝ≥0) (ht : 0 < t 0) (hu : 0 < u 0)
    (hprefix : ∀ i, i < k + 1 → u i = t i) (hlast : u (k + 1) = t (k + 2))
    (h01 : t k ≤ t (k + 1)) (h12 : t (k + 1) ≤ t (k + 2)) :
    (brownianChamberEntranceHistoryLaw n t (k + 3)).map
      (fun x => Fin.snoc (fun i : Fin (k + 1) => x i.castSucc.castSucc)
        (x (Fin.last (k + 2)))) = brownianChamberEntranceHistoryLaw n u (k + 2) := by
  -- Test the deletion against a measurable set of retained histories.
  let r : (Fin (k + 3) → BrownianChamber n) → (Fin (k + 2) → BrownianChamber n) :=
    fun x => Fin.snoc (fun i => x i.castSucc.castSucc) (x (Fin.last (k + 2)))
  have hr : Measurable r := by
    apply Measurable.of_eval
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [r, Fin.snoc_last] using
        (measurable_pi_apply (Fin.last (k + 2)) : Measurable
          (fun x : Fin (k + 3) → BrownianChamber n => x (Fin.last (k + 2))))
    · simpa only [r, Fin.snoc_castSucc] using
        (measurable_pi_apply j.castSucc.castSucc : Measurable
          (fun x : Fin (k + 3) → BrownianChamber n => x j.castSucc.castSucc))
  let : ∀ q, IsMarkovKernel (brownianChamberDoobKernel (n := n) q) :=
    brownianChamberDoobKernel_isMarkov
  let : IsMarkovKernel (brownianChamberEntranceHistoryKernel n t (k + 2)) :=
    brownianChamberEntranceHistoryKernel_isMarkov n t ht (k + 2)
  ext A hA
  rw [Measure.map_apply hr hA, brownianChamberEntranceHistoryLaw_succ_apply n t ht _
    (hA.preimage hr), brownianChamberEntranceHistoryLaw_succ_apply n u hu _ hA]
  -- With the prior history fixed, expose the two successive Doob integrations.
  let G : (Fin (k + 2) → BrownianChamber n) → ℝ≥0∞ := fun x =>
    brownianChamberEntranceHistoryKernel n t (k + 2) x
      {z | Fin.snoc (fun i : Fin (k + 1) => x i.castSucc) z ∈ A}
  have hG : Measurable G := by
    have hm : Measurable (fun p : (Fin (k + 2) → BrownianChamber n) × BrownianChamber n =>
        (Fin.snoc (fun i : Fin (k + 1) => p.1 i.castSucc) p.2 :
          Fin (k + 2) → BrownianChamber n)) := by
      apply Measurable.of_eval
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using
          (measurable_snd : Measurable (fun p :
            (Fin (k + 2) → BrownianChamber n) × BrownianChamber n => p.2))
      · simpa only [Fin.snoc_castSucc, Function.comp_def] using
          ((measurable_pi_apply j.castSucc).comp
            (measurable_fst : Measurable (fun p :
              (Fin (k + 2) → BrownianChamber n) × BrownianChamber n => p.1)))
    exact Kernel.measurable_kernel_prodMk_left (κ := brownianChamberEntranceHistoryKernel n t
      (k + 2)) (hA.preimage hm)
  simp only [Set.mem_preimage, r, Fin.snoc_last, Fin.snoc_castSucc]
  change ∫⁻ x, G x ∂brownianChamberEntranceHistoryLaw n t (k + 2) = _
  rw [history_lintegral_succ n (k + 1) t ht hG,
    ← brownianChamberEntranceHistoryLaw_congr n (k + 1) u t hprefix]
  apply lintegral_congr
  intro x
  have hsection : MeasurableSet {z : BrownianChamber n | Fin.snoc x z ∈ A} :=
    hA.preimage ((measurable_snoc_history n (k + 1)).comp
      (measurable_const.prodMk measurable_id))
  -- Chapman–Kolmogorov removes the middle state without changing the prefix.
  have hgap : (t (k + 1) - t k) + (t (k + 2) - t (k + 1)) = t (k + 2) - t k := by
    rw [add_comm]
    exact tsub_add_tsub_cancel h12 h01
  simp only [G, brownianChamberEntranceHistoryKernel, Kernel.comap_apply, Fin.snoc_last,
    Fin.snoc_castSucc, hlast, hprefix k (by omega)]
  rw [← Kernel.comp_apply' _ _ _ hsection,
    ← brownianChamberDoobKernel_semigroup n, hgap]

/-- Deleting any one observation preserves the retained history law, using
`brownianChamberEntranceHistoryLaw_dropFirst`,
`brownianChamberEntranceHistoryLaw_dropLast`, and
`brownianChamberEntranceHistoryLaw_dropPenultimate`. -/
theorem brownianChamberEntranceHistoryLaw_delete (n k : ℕ) (t u : ℕ → ℝ≥0)
    (ht : 0 < t 0) (hu : 0 < u 0)
    (hmono : ∀ a b, a ≤ b → b < k + 1 → t a ≤ t b)
    (d : Fin (k + 1)) (h : ∀ i : Fin k, u i = t (d.succAbove i)) :
    (brownianChamberEntranceHistoryLaw n t (k + 1)).map
      (fun x i => x (d.succAbove i)) = brownianChamberEntranceHistoryLaw n u k := by
  -- Induct on the full history, treating the final two deletion positions separately.
  induction k generalizing t u with
  | zero =>
    have hd : d = Fin.last 0 := Fin.ext (by omega)
    subst d
    rw [Fin.succAbove_last, brownianChamberEntranceHistoryLaw_dropLast n t ht]
    rfl
  | succ k ih =>
    revert h
    refine Fin.lastCases ?_ (fun e => ?_) d <;> intro h
    · -- A final deletion is normalization of the last transition.
      rw [Fin.succAbove_last, brownianChamberEntranceHistoryLaw_dropLast n t ht]
      exact brownianChamberEntranceHistoryLaw_congr n (k + 1) t u
        (fun i hi => by simpa only [Fin.succAbove_last_apply, Fin.val_castSucc] using
          (h ⟨i, hi⟩).symm)
    · by_cases he : e = Fin.last k
      · subst e
        cases k with
        | zero =>
          -- With two observations, removing the first uses entrance composition.
          have hmap : (fun x : Fin 2 → BrownianChamber n =>
              fun i : Fin 1 => x ((Fin.last 0).castSucc.succAbove i)) =
              (fun x i => x i.succ) := by
            funext x i
            have hi : i = 0 := Subsingleton.elim _ _
            subst i
            rfl
          rw [hmap, brownianChamberEntranceHistoryLaw_dropFirst n t ht
            (hmono 0 1 (by omega) (by omega)) 0]
          exact brownianChamberEntranceHistoryLaw_congr n 1 _ u (fun i hi => by
            have hi0 : i = 0 := by omega
            subst i
            exact (h 0).symm)
        | succ k =>
          -- The penultimate deletion combines adjacent kernels with the prefix fixed.
          have hm : (fun x : Fin (k + 3) → BrownianChamber n =>
              fun i => x ((Fin.last (k + 1)).castSucc.succAbove i)) =
              (fun x => Fin.snoc (fun i : Fin (k + 1) => x i.castSucc.castSucc)
                (x (Fin.last (k + 2)))) := by
            funext x i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simp only [Fin.succAbove_castSucc_self, Fin.succ_last, Fin.snoc_last]
            · rw [Fin.castSucc_succAbove_castSucc, Fin.succAbove_last_apply,
                Fin.snoc_castSucc]
          rw [hm]
          apply brownianChamberEntranceHistoryLaw_dropPenultimate n k t u ht hu
          · intro i hi
            simpa only [Fin.castSucc_succAbove_castSucc, Fin.succAbove_last_apply,
              Fin.val_castSucc] using
              h (⟨i, hi⟩ : Fin (k + 1)).castSucc
          · simpa only [Fin.succAbove_castSucc_self, Fin.succ_last, Fin.val_last] using
              h (Fin.last (k + 1))
          · exact hmono k (k + 1) (by omega) (by omega)
          · exact hmono (k + 1) (k + 2) (by omega) (by omega)
      · -- Earlier deletion commutes with the final append: its input state survives.
        let f : (Fin (k + 1) → BrownianChamber n) → (Fin k → BrownianChamber n) :=
          fun x i => x (e.succAbove i)
        have hf : Measurable f := Measurable.of_eval (fun i => measurable_pi_apply _)
        have hpre : (brownianChamberEntranceHistoryLaw n t (k + 1)).map f =
            brownianChamberEntranceHistoryLaw n u k :=
          ih t u ht hu (fun a b hab hb => hmono a b hab (by omega)) e
            (fun i => by simpa only [Fin.castSucc_succAbove_castSucc, Fin.val_castSucc] using h i.castSucc)
        have hkpos : 0 < k := by
          by_contra hn
          have hk0 : k = 0 := by omega
          subst k
          exact he (Fin.ext (by omega))
        obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
        let κ := brownianChamberEntranceHistoryKernel n u (j + 1)
        let : IsProbabilityMeasure (brownianChamberEntranceHistoryLaw n t (j + 2)) :=
          brownianChamberEntranceHistoryLaw_isProbabilityMeasure n t ht _
        let : IsMarkovKernel κ := brownianChamberEntranceHistoryKernel_isMarkov n u hu _
        have hlast : u j = t (j + 1) := by
          simpa only [Fin.castSucc_succAbove_castSucc, Fin.succAbove_ne_last_last he,
            Fin.val_castSucc, Fin.val_last] using
            h (Fin.last j).castSucc
        have hend : u (j + 1) = t (j + 2) := by
          simpa only [Fin.succAbove_ne_last_last (Fin.castSucc_ne_last _), Fin.val_last] using
            h (Fin.last (j + 1))
        have hk : brownianChamberEntranceHistoryKernel n t (j + 2) = κ.comap f hf := by
          ext x : 1
          simp only [brownianChamberEntranceHistoryKernel, κ, Kernel.comap_apply, hlast, hend]
          congr 1
          exact congrArg x (Fin.succAbove_ne_last_last he).symm
        rw [brownianChamberEntranceHistoryLaw, hk,
          Measure.map_map (Measurable.of_eval (fun _ => measurable_pi_apply _))
            (measurable_snoc_history n (j + 2))]
        have hm : (fun x : Fin (j + 3) → BrownianChamber n =>
            fun i => x (e.castSucc.succAbove i)) ∘
              (fun p : (Fin (j + 2) → BrownianChamber n) × BrownianChamber n =>
                Fin.snoc p.1 p.2) =
            (fun p : (Fin (j + 1) → BrownianChamber n) × BrownianChamber n =>
              Fin.snoc p.1 p.2) ∘ Prod.map f id := by
          funext p i
          refine Fin.lastCases ?_ (fun a => ?_) i
          · simp only [Function.comp_apply, Fin.succAbove_ne_last_last
                (Fin.castSucc_ne_last _), Fin.snoc_last, Prod.map_snd, id_eq]
          · simp only [Function.comp_apply, Fin.castSucc_succAbove_castSucc,
              Fin.snoc_castSucc, Prod.map_fst, f]
        rw [hm, ← Measure.map_map (measurable_snoc_history n (j + 1))
          (hf.prodMap measurable_id), map_compProd_history _ κ hf, hpre]
        rfl

/-- Restriction along an increasing selection of observations preserves its law,
by successive applications of `brownianChamberEntranceHistoryLaw_delete`. -/
theorem brownianChamberEntranceHistoryLaw_restrict (n j k : ℕ) (t u : ℕ → ℝ≥0)
    (ht : 0 < t 0) (hu : 0 < u 0)
    (hmono : ∀ a b, a ≤ b → b < k → t a ≤ t b)
    (f : Fin j ↪o Fin k) (h : ∀ i : Fin j, u i = t (f i)) :
    (brownianChamberEntranceHistoryLaw n t k).map (fun x i => x (f i)) =
      brownianChamberEntranceHistoryLaw n u j := by
  classical
  -- A selection of every index is the identity increasing enumeration.
  have full (length : ℕ) (f : Fin length ↪o Fin length) :
      (f : Fin length → Fin length) = id := by
    -- Both maps enumerate the same finite linear order increasingly.
    have hf := Finset.orderEmbOfFin_unique (s := Finset.univ)
      (by simp only [Finset.card_univ, Fintype.card_fin])
      (fun i : Fin length => Finset.mem_univ (f i)) f.strictMono
    have hi := Finset.orderEmbOfFin_unique (s := Finset.univ)
      (by simp only [Finset.card_univ, Fintype.card_fin])
      (fun i : Fin length => Finset.mem_univ i) strictMono_id
    exact hf.trans hi.symm
  induction k generalizing j t u with
  | zero =>
    have hj : j = 0 := by
      have hc := Fintype.card_le_of_injective f f.injective
      simp only [Fintype.card_fin] at hc
      omega
    subst j
    have hm : (fun x : Fin 0 → BrownianChamber n => fun i => x (f i)) = id := by
      funext x i
      exact Fin.elim0 i
    rw [hm, Measure.map_id]
    rfl
  | succ k ih =>
    by_cases hs : Function.Surjective f
    · have hj : j = k + 1 := by
        simpa only [Fintype.card_fin] using Fintype.card_of_bijective ⟨f.injective, hs⟩
      subst j
      have hf := full (k + 1) f
      have hm : (fun x : Fin (k + 1) → BrownianChamber n => fun i => x (f i)) = id := by
        funext x i
        rw [hf]
        rfl
      rw [hm, Measure.map_id]
      exact brownianChamberEntranceHistoryLaw_congr n (k + 1) t u (fun i hi => by
        simpa only [hf, id_eq] using (h ⟨i, hi⟩).symm)
    · -- Choose an omitted index and enumerate the remaining observations increasingly.
      obtain ⟨d, hd⟩ : ∃ d : Fin (k + 1), ∀ i, f i ≠ d := by
        simpa only [Function.Surjective, not_forall, not_exists] using hs
      have hg (i : Fin j) : ∃ a : Fin k, d.succAbove a = f i :=
        Fin.exists_succAbove_eq (hd i)
      let g : Fin j → Fin k := fun i => (hg i).choose
      have hgf (i : Fin j) : d.succAbove (g i) = f i := (hg i).choose_spec
      have hgm : StrictMono g := by
        intro a b hab
        exact (Fin.strictMono_succAbove d).lt_iff_lt.mp
          (by simpa only [hgf] using f.strictMono hab)
      let v : ℕ → ℝ≥0 := fun a =>
        if ha : a < k then t (d.succAbove ⟨a, ha⟩) else 1
      have hv (i : Fin k) : v i = t (d.succAbove i) := dite_eq_left i.isLt
      have hvpos : 0 < v 0 := by
        dsimp only [v]
        split
        · rename_i hzero
          exact lt_of_lt_of_le ht (hmono 0 _ (Nat.zero_le _)
            (d.succAbove ⟨0, hzero⟩).isLt)
        · exact zero_lt_one
      have hvm : ∀ a b, a ≤ b → b < k → v a ≤ v b := by
        intro a b hab hb
        rw [hv ⟨a, lt_of_le_of_lt hab hb⟩, hv ⟨b, hb⟩]
        exact hmono _ _ ((Fin.strictMono_succAbove d).monotone hab)
          (d.succAbove ⟨b, hb⟩).isLt
      have hdel := brownianChamberEntranceHistoryLaw_delete n k t v ht hvpos hmono d hv
      have hind := ih j v u hvpos hu hvm (OrderEmbedding.ofStrictMono g hgm)
        (fun i => by simpa only [OrderEmbedding.coe_ofStrictMono, hv, hgf] using h i)
      have hm : Measurable (fun x : Fin k → BrownianChamber n => fun i => x (g i)) :=
        Measurable.of_eval (fun _ => measurable_pi_apply _)
      have hdmeas : Measurable (fun x : Fin (k + 1) → BrownianChamber n =>
          fun i => x (d.succAbove i)) := Measurable.of_eval (fun _ => measurable_pi_apply _)
      -- Compose the single deletion with the inductive restriction.
      simp only [OrderEmbedding.coe_ofStrictMono] at hind
      rw [← hdel, Measure.map_map hm hdmeas] at hind
      simpa only [Function.comp_def, hgf] using hind

/-- Nested finite sets of positive times have consistent entrance laws, by
`brownianChamberEntranceHistoryLaw_restrict` applied to their sorted enumerations. -/
theorem brownianChamberEntranceFinsetLaw_restrict (n : ℕ)
    (F G : Finset {t : ℝ≥0 // 0 < t}) (hGF : G ⊆ F) :
    (brownianChamberEntranceFinsetLaw n F).map
      (Finset.restrict₂ (π := fun _ : {t : ℝ≥0 // 0 < t} => BrownianChamber n) hGF) =
      brownianChamberEntranceFinsetLaw n G := by
  classical
  -- Compare the two sorted enumerations by their increasing inclusion.
  let inc : G ↪o F :=
    { toFun := fun i => ⟨i.1, hGF i.2⟩
      inj' := fun _ _ hab => Subtype.ext (congrArg (fun z : F => z.val) hab)
      map_rel_iff' := Iff.rfl }
  let f : Fin G.card ↪o Fin F.card := (G.orderIsoOfFin rfl).toOrderEmbedding.trans
    (inc.trans (F.orderIsoOfFin rfl).symm.toOrderEmbedding)
  let t : ℕ → ℝ≥0 := fun a =>
    if ha : a < F.card then ((F.orderIsoOfFin rfl ⟨a, ha⟩).1).1 else 1
  let u : ℕ → ℝ≥0 := fun a =>
    if ha : a < G.card then ((G.orderIsoOfFin rfl ⟨a, ha⟩).1).1 else 1
  have ht (i : Fin F.card) : t i = ((F.orderIsoOfFin rfl i).1).1 := dite_eq_left i.isLt
  have hu (i : Fin G.card) : u i = ((G.orderIsoOfFin rfl i).1).1 := dite_eq_left i.isLt
  have htpos : 0 < t 0 := by
    dsimp only [t]
    split
    · exact ((F.orderIsoOfFin rfl _).1).2
    · exact zero_lt_one
  have hupos : 0 < u 0 := by
    dsimp only [u]
    split
    · exact ((G.orderIsoOfFin rfl _).1).2
    · exact zero_lt_one
  have htm : ∀ a b, a ≤ b → b < F.card → t a ≤ t b := by
    intro a b hab hb
    rw [ht ⟨a, lt_of_le_of_lt hab hb⟩, ht ⟨b, hb⟩]
    exact (F.orderIsoOfFin rfl).monotone hab
  have hf (i : Fin G.card) : F.orderIsoOfFin rfl (f i) = inc (G.orderIsoOfFin rfl i) := by
    simp only [f, RelEmbedding.coe_trans, OrderIso.coe_toOrderEmbedding, Function.comp_apply,
      OrderIso.apply_symm_apply]
  have htimes (i : Fin G.card) : u i = t (f i) := by
    rw [hu, ht, hf]
    rfl
  -- Delete the omitted indices of the full enumeration.
  have hhist := brownianChamberEntranceHistoryLaw_restrict n G.card F.card t u
    htpos hupos htm f htimes
  let eF : (Fin F.card → BrownianChamber n) → (F → BrownianChamber n) :=
    fun x i => x ((F.orderIsoOfFin rfl).symm i)
  let eG : (Fin G.card → BrownianChamber n) → (G → BrownianChamber n) :=
    fun x i => x ((G.orderIsoOfFin rfl).symm i)
  have heF : Measurable eF := Measurable.of_eval (fun _ => measurable_pi_apply _)
  have heG : Measurable eG := Measurable.of_eval (fun _ => measurable_pi_apply _)
  have hsel : Measurable (fun x : Fin F.card → BrownianChamber n => fun i => x (f i)) :=
    Measurable.of_eval (fun _ => measurable_pi_apply _)
  have hres : Measurable (Finset.restrict₂
      (π := fun _ : {t : ℝ≥0 // 0 < t} => BrownianChamber n) hGF : (F → BrownianChamber n) →
      (G → BrownianChamber n)) := by
    apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply (inc i) : Measurable
      (fun x : F → BrownianChamber n => x (inc i)))
  -- Transport the history equality back to the original finite-set labels.
  change ((brownianChamberEntranceHistoryLaw n t F.card).map eF).map
    (Finset.restrict₂ (π := fun _ : {t : ℝ≥0 // 0 < t} => BrownianChamber n) hGF) =
      (brownianChamberEntranceHistoryLaw n u G.card).map eG
  rw [Measure.map_map hres heF, ← hhist, Measure.map_map heG hsel]
  congr 1
  funext x i
  change x ((F.orderIsoOfFin rfl).symm (inc i)) =
    x (f ((G.orderIsoOfFin rfl).symm i))
  apply congrArg x
  apply (F.orderIsoOfFin rfl).injective
  simpa only [OrderIso.apply_symm_apply] using (hf ((G.orderIsoOfFin rfl).symm i)).symm

/-- The concrete coalesced entrance laws form a projective probability family,
by `brownianChamberEntranceFinsetLaw_restrict`. -/
theorem brownianChamberEntranceFinsetLaw_isProjective (n : ℕ) :
    IsProjectiveMeasureFamily (α := fun _ : {t : ℝ≥0 // 0 < t} => BrownianChamber n)
      (brownianChamberEntranceFinsetLaw n) := by
  -- Restriction consistency applies to every nested pair, including the empty set.
  intro F G hGF
  exact (brownianChamberEntranceFinsetLaw_restrict n F G hGF).symm

/-- The positive-time coordinate space has a unique entrance probability law,
by `existsUnique_projective_limit_probability_measure_provider` and
`brownianChamberEntranceFinsetLaw_isProjective`. -/
theorem existsUnique_brownianChamberEntranceCoordinateLaw (n : ℕ) :
    ∃! μ : Measure ({t : ℝ≥0 // 0 < t} → BrownianChamber n),
      IsProbabilityMeasure μ ∧ IsProjectiveLimit μ (brownianChamberEntranceFinsetLaw n) := by
  -- Extend the concrete finite laws on the standard Borel chamber.
  let : StandardBorelSpace (BrownianChamber n) :=
    (measurableSet_brownian_chamber n).standardBorel
  let : ∀ F, IsProbabilityMeasure (brownianChamberEntranceFinsetLaw n F) :=
    brownianChamberEntranceFinsetLaw_isProbabilityMeasure n
  exact existsUnique_projective_limit_probability_measure_provider
    {t : ℝ≥0 // 0 < t} (fun _ => BrownianChamber n)
    (brownianChamberEntranceFinsetLaw n) (brownianChamberEntranceFinsetLaw_isProjective n)

end PathLaws
