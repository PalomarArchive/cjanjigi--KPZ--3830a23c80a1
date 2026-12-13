module

public import GreensCDRP.Chaos.Positivity.PolymerKernelCells
import RandomWalk.Counting
import Mathlib.Tactic

/-! # Removing a point with a unit gap

Discrete approximation used for the moment input in `lem:mombd`; the limiting kernel is
the kernel of `eq:SHEchaos`.
-/

@[expose] public section

open MeasureTheory Filter Topology RandomWalk Classical
open scoped BigOperators ENNReal

namespace GreensCDRP.PolymerKernelLimit

private theorem IsChronologicalTuple_removeNth {n K : ℕ} (r : Fin (K + 1))
    {a : Fin (K + 1) → ↥(polymerIndices n)} (h : IsChronologicalTuple n (K + 1) a) :
    IsChronologicalTuple n K (Fin.removeNth r a) :=
  ⟨fun _ => h.1 _, h.2.comp (Fin.strictMono_succAbove r)⟩

private theorem siteVisitProbability_eq_card {n K : ℕ} {a : Fin K → ↥(polymerIndices n)}
    (h : IsChronologicalTuple n K a) :
    siteVisitProbability n K a = (((walkBridges (polymerLength n)).filter
      (fun e => ∀ j, walkPosition e (a j).val.1 = (a j).val.2)).card : ℝ) /
        ((walkBridges (polymerLength n)).card : ℝ) :=
  walkVisitProbability_eq_card_div _ _ _ _ h.2.monotone (fun j => (h.1 j).le)

/-- Visiting one more site is less likely. -/
private theorem siteVisitProbability_le_removeNth {n K : ℕ} (r : Fin (K + 1))
    {a : Fin (K + 1) → ↥(polymerIndices n)} (h : IsChronologicalTuple n (K + 1) a) :
    siteVisitProbability n (K + 1) a ≤ siteVisitProbability n K (Fin.removeNth r a) := by
  rw [siteVisitProbability_eq_card h, siteVisitProbability_eq_card (IsChronologicalTuple_removeNth r h)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun e he => by
    simp only [Finset.mem_filter] at he ⊢
    exact ⟨he.1, fun j => he.2 _⟩)

/-- Summing over the site of an inserted point at a fixed time gives at most the visit
probability without it. -/
private theorem kernelPart_insert_siteVisitProbability_le {n K : ℕ} (r : Fin (K + 1))
    {a' : Fin K → ↥(polymerIndices n)} (hg : IsChronologicalTuple n K a') (i₀ : ℕ) :
    ∑ p : ↥(polymerIndices n), (if IsChronologicalTuple n (K + 1) (Fin.insertNth r p a') ∧ p.val.1 = i₀ then
      siteVisitProbability n (K + 1) (Fin.insertNth r p a') else 0) ≤ siteVisitProbability n K a' := by
  set B := walkBridges (polymerLength n) with hB
  set F := B.filter (fun e => ∀ j, walkPosition e (a' j).val.1 = (a' j).val.2) with hF
  have hterm : ∀ p : ↥(polymerIndices n),
      (if IsChronologicalTuple n (K + 1) (Fin.insertNth r p a') ∧ p.val.1 = i₀ then
        siteVisitProbability n (K + 1) (Fin.insertNth r p a') else 0) ≤
      (if p.val.1 = i₀ then ((F.filter (fun e => walkPosition e i₀ = p.val.2)).card : ℝ)
        else 0) / (B.card : ℝ) := by
    intro p
    by_cases hp : IsChronologicalTuple n (K + 1) (Fin.insertNth r p a') ∧ p.val.1 = i₀
    · rw [ite_eq_left hp, ite_eq_left hp.2, siteVisitProbability_eq_card hp.1]
      have hfeq : B.filter (fun e => ∀ j, walkPosition e
          ((Fin.insertNth r p a' : Fin (K + 1) → ↥(polymerIndices n)) j).val.1 =
          ((Fin.insertNth r p a' : Fin (K + 1) → ↥(polymerIndices n)) j).val.2) =
          F.filter (fun e => walkPosition e i₀ = p.val.2) := by
        ext e
        simp only [hF, Finset.mem_filter]
        rw [Fin.forall_iff_succAbove r]
        simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, ← hp.2]
        tauto
      rw [hfeq]
    · rw [ite_eq_right hp]
      split_ifs <;> positivity
  refine (Finset.sum_le_sum (fun p _ => hterm p)).trans ?_
  rw [← Finset.sum_div, siteVisitProbability_eq_card hg]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hcount : ∑ p : ↥(polymerIndices n),
      (if p.val.1 = i₀ then (F.filter (fun e => walkPosition e i₀ = p.val.2)).card else 0) ≤
        F.card := by
    have h1 : ∀ p : ↥(polymerIndices n),
        (if p.val.1 = i₀ then (F.filter (fun e => walkPosition e i₀ = p.val.2)).card else 0) =
          ∑ e ∈ F, if p.val = (i₀, walkPosition e i₀) then 1 else 0 := by
      intro p
      rw [Finset.card_filter]
      split_ifs with h
      · refine Finset.sum_congr rfl (fun e _ => ?_)
        by_cases he : walkPosition e i₀ = p.val.2
        · rw [ite_eq_left he, ite_eq_left (Prod.ext h he.symm)]
        · rw [ite_eq_right he, ite_eq_right (fun h' => he (congrArg Prod.snd h').symm)]
      · symm
        refine Finset.sum_eq_zero (fun e _ => ?_)
        rw [ite_eq_right (fun h' => h (congrArg Prod.fst h'))]
    rw [Finset.sum_congr rfl (fun p _ => h1 p), Finset.sum_comm, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum (fun e _ => ?_)
    rw [Finset.sum_boole]
    apply Finset.card_le_one.2
    intro p hp p' hp'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hp'
    exact Subtype.ext (hp.trans hp'.symm)
  have hcast : (∑ p : ↥(polymerIndices n),
      (if p.val.1 = i₀ then ((F.filter (fun e => walkPosition e i₀ = p.val.2)).card : ℝ)
        else 0)) =
      ((∑ p : ↥(polymerIndices n),
        (if p.val.1 = i₀ then (F.filter (fun e => walkPosition e i₀ = p.val.2)).card else 0) :
          ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl (fun p _ => ?_)
    split_ifs <;> simp
  rw [hcast]
  exact_mod_cast hcount

/-- The removal estimate for one position. -/
private theorem kernelPart_removeNth_le {n K : ℕ} (r : Fin (K + 1))
    (φ : (Fin K → ↥(polymerIndices n)) → ℕ) :
    ∑ a : Fin (K + 1) → ↥(polymerIndices n),
      (if IsChronologicalTuple n (K + 1) a ∧ (a r).val.1 = φ (Fin.removeNth r a) then
        siteVisitProbability n (K + 1) a ^ 2 else 0) ≤
      ∑ a' : Fin K → ↥(polymerIndices n), (if IsChronologicalTuple n K a' then siteVisitProbability n K a' ^ 2 else 0) := by
  have key : ∀ f : (Fin (K + 1) → ↥(polymerIndices n)) → ℝ,
      ∑ a, f a = ∑ a' : Fin K → ↥(polymerIndices n), ∑ p, f (Fin.insertNth r p a') := by
    intro f
    rw [← (Fin.insertNthEquiv (fun _ => ↥(polymerIndices n)) r).sum_comp,
      Fintype.sum_prod_type_right]
    rfl
  rw [key]
  refine Finset.sum_le_sum (fun a' _ => ?_)
  simp only [Fin.insertNth_apply_same, Fin.removeNth_insertNth]
  by_cases hg : IsChronologicalTuple n K a'
  · rw [ite_eq_left hg]
    calc ∑ p : ↥(polymerIndices n),
          (if IsChronologicalTuple n (K + 1) (Fin.insertNth r p a') ∧ p.val.1 = φ a' then
            siteVisitProbability n (K + 1) (Fin.insertNth r p a') ^ 2 else 0)
        ≤ ∑ p : ↥(polymerIndices n),
          (if IsChronologicalTuple n (K + 1) (Fin.insertNth r p a') ∧ p.val.1 = φ a' then
            siteVisitProbability n (K + 1) (Fin.insertNth r p a') else 0) * siteVisitProbability n K a' := by
          refine Finset.sum_le_sum (fun p _ => ?_)
          split_ifs with hp
          · have h1 := siteVisitProbability_le_removeNth r hp.1
            rw [Fin.removeNth_insertNth] at h1
            rw [sq]
            exact mul_le_mul_of_nonneg_left h1 (siteVisitProbability_nonneg _ _ _)
          · simp
      _ = (∑ p : ↥(polymerIndices n),
          (if IsChronologicalTuple n (K + 1) (Fin.insertNth r p a') ∧ p.val.1 = φ a' then
            siteVisitProbability n (K + 1) (Fin.insertNth r p a') else 0)) * siteVisitProbability n K a' := by
          rw [Finset.sum_mul]
      _ ≤ siteVisitProbability n K a' * siteVisitProbability n K a' :=
          mul_le_mul_of_nonneg_right (kernelPart_insert_siteVisitProbability_le r hg _) (siteVisitProbability_nonneg _ _ _)
      _ = siteVisitProbability n K a' ^ 2 := by ring
  · rw [ite_eq_right hg]
    apply le_of_eq
    refine Finset.sum_eq_zero (fun p _ => ?_)
    rw [ite_eq_right]
    rintro ⟨h, -⟩
    have h2 := IsChronologicalTuple_removeNth r h
    rw [Fin.removeNth_insertNth] at h2
    exact hg h2

/-- The time of a removed point with a unit gap before it. Auxiliary to `lem:mombd`. -/
def insertedTimeAfterPrevious (n k' : ℕ) (r : Fin (k' + 1)) (a' : Fin k' → ↥(polymerIndices n)) : ℕ :=
  Fin.cases (motive := fun _ => ℕ) 1 (fun s => (a' s).val.1 + 1) r

/-- A guarded tuple with a gap of one step has a point whose time is fixed by its neighbours. -/
private theorem bad_cases {n k' : ℕ} {a : Fin (k' + 1) → ↥(polymerIndices n)}
    (hg : IsChronologicalTuple n (k' + 1) a) (hb : ¬ HasNoUnitGap n (k' + 1) a) :
    (∃ r, (a r).val.1 = insertedTimeAfterPrevious n k' r (Fin.removeNth r a)) ∨
      (a (Fin.last k')).val.1 = polymerLength n - 1 := by
  unfold HasNoUnitGap at hb
  simp only [not_forall, not_le] at hb
  obtain ⟨j, hj⟩ := hb
  cases j using Fin.lastCases with
  | last =>
    right
    have h1 : (Fin.last (k' + 1)).succ = Fin.last (k' + 2) := Fin.succ_last _
    have h2 : (Fin.last (k' + 1)).castSucc = (Fin.last k').castSucc.succ := Fin.ext (by simp)
    rw [h1, h2, paddedTimes_last, paddedTimes_inner] at hj
    have := hg.1 (Fin.last k')
    omega
  | cast r =>
    left
    refine ⟨r, ?_⟩
    have h1 : (Fin.castSucc r).succ = r.castSucc.succ := rfl
    rw [h1, paddedTimes_inner] at hj
    cases r using Fin.cases with
    | zero =>
      have h0 : (Fin.castSucc (0 : Fin (k' + 1))).castSucc = 0 := rfl
      rw [h0, paddedTimes_zero] at hj
      have := one_le_of_mem (a 0).property
      simp only [insertedTimeAfterPrevious, Fin.cases_zero]
      omega
    | succ s =>
      have h0 : (Fin.castSucc (Fin.succ s)).castSucc = s.castSucc.castSucc.succ :=
        Fin.ext (by simp)
      rw [h0, paddedTimes_inner] at hj
      have hlt := hg.2 (Fin.castSucc_lt_succ (i := s))
      simp only [insertedTimeAfterPrevious, Fin.cases_succ, Fin.removeNth, Fin.succAbove_succ_self]
      simp only at hlt
      omega

/-- The removal estimate: the guarded tuples with a unit gap carry at most `k' + 2` times the
squared visit probabilities of order `k'`. -/
private theorem bad_kernelPart_le (n k' : ℕ) :
    ∑ a : Fin (k' + 1) → ↥(polymerIndices n),
      (if IsChronologicalTuple n (k' + 1) a ∧ ¬ HasNoUnitGap n (k' + 1) a then siteVisitProbability n (k' + 1) a ^ 2 else 0) ≤
      ((k' : ℝ) + 2) * ∑ a' : Fin k' → ↥(polymerIndices n),
        (if IsChronologicalTuple n k' a' then siteVisitProbability n k' a' ^ 2 else 0) := by
  set S0 := ∑ a' : Fin k' → ↥(polymerIndices n),
    (if IsChronologicalTuple n k' a' then siteVisitProbability n k' a' ^ 2 else 0)
  have hpt : ∀ a : Fin (k' + 1) → ↥(polymerIndices n),
      (if IsChronologicalTuple n (k' + 1) a ∧ ¬ HasNoUnitGap n (k' + 1) a then siteVisitProbability n (k' + 1) a ^ 2 else 0) ≤
        (∑ r, (if IsChronologicalTuple n (k' + 1) a ∧ (a r).val.1 = insertedTimeAfterPrevious n k' r (Fin.removeNth r a)
          then siteVisitProbability n (k' + 1) a ^ 2 else 0)) +
        (if IsChronologicalTuple n (k' + 1) a ∧ (a (Fin.last k')).val.1 =
            (fun _ => polymerLength n - 1) (Fin.removeNth (Fin.last k') a)
          then siteVisitProbability n (k' + 1) a ^ 2 else 0) := by
    intro a
    have hnn : ∀ r : Fin (k' + 1), 0 ≤ (if IsChronologicalTuple n (k' + 1) a ∧
        (a r).val.1 = insertedTimeAfterPrevious n k' r (Fin.removeNth r a) then siteVisitProbability n (k' + 1) a ^ 2 else 0) :=
      fun r => by split_ifs <;> positivity
    have h2 : 0 ≤ (if IsChronologicalTuple n (k' + 1) a ∧ (a (Fin.last k')).val.1 =
        (fun _ => polymerLength n - 1) (Fin.removeNth (Fin.last k') a)
        then siteVisitProbability n (k' + 1) a ^ 2 else 0) := by split_ifs <;> positivity
    have hsum := Finset.sum_nonneg (fun r (_ : r ∈ Finset.univ) => hnn r)
    by_cases h : IsChronologicalTuple n (k' + 1) a ∧ ¬ HasNoUnitGap n (k' + 1) a
    · rw [ite_eq_left h]
      rcases bad_cases h.1 h.2 with ⟨r, hr⟩ | hl
      · have := Finset.single_le_sum (fun r _ => hnn r) (Finset.mem_univ r)
        rw [ite_eq_left ⟨h.1, hr⟩] at this
        linarith
      · rw [ite_eq_left ⟨h.1, hl⟩]
        linarith
    · rw [ite_eq_right h]
      linarith
  refine (Finset.sum_le_sum (fun a _ => hpt a)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  have h1 : ∑ r : Fin (k' + 1), ∑ a : Fin (k' + 1) → ↥(polymerIndices n),
      (if IsChronologicalTuple n (k' + 1) a ∧ (a r).val.1 = insertedTimeAfterPrevious n k' r (Fin.removeNth r a)
        then siteVisitProbability n (k' + 1) a ^ 2 else 0) ≤ ∑ _r : Fin (k' + 1), S0 :=
    Finset.sum_le_sum (fun r _ => kernelPart_removeNth_le r (insertedTimeAfterPrevious n k' r))
  have h2 := kernelPart_removeNth_le (n := n) (Fin.last k')
    (fun _ : Fin k' → ↥(polymerIndices n) => polymerLength n - 1)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1
  linarith

/-- The bad part of the kernel is small in norm against the kernel of one order less. Auxiliary to `lem:mombd`. -/
theorem bad_le {n : ℕ} {τ : ℝ} (hτ : 0 < τ) (k' : ℕ) :
    eLpNorm (kernelPart n (k' + 1) τ (fun a => IsChronologicalTuple n (k' + 1) a ∧ ¬ HasNoUnitGap n (k' + 1) a)) 2
        volume ≤
      ENNReal.ofReal (Real.sqrt (((k' : ℝ) + 2) * Real.sqrt (polymerMesh n τ) / 2)) *
        eLpNorm (polymerKernel n k' τ) 2 volume := by
  have hs := Real.sqrt_nonneg (polymerMesh n τ)
  have hX : 0 ≤ ((k' : ℝ) + 2) * Real.sqrt (polymerMesh n τ) / 2 := by positivity
  rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, mul_pow,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hX, eLpNorm_kernelPart_sq hτ,
    norm_formula hτ k', ← ENNReal.ofReal_mul hX]
  apply ENNReal.ofReal_le_ofReal
  calc _ = (Real.sqrt (polymerMesh n τ) / 2) ^ (k' + 1) *
        ∑ a : Fin (k' + 1) → ↥(polymerIndices n),
          (if IsChronologicalTuple n (k' + 1) a ∧ ¬ HasNoUnitGap n (k' + 1) a then
            siteVisitProbability n (k' + 1) a ^ 2 else 0) := by
        congr 1
        exact Finset.sum_congr rfl (fun a _ => by split_ifs <;> rfl)
    _ ≤ (Real.sqrt (polymerMesh n τ) / 2) ^ (k' + 1) * (((k' : ℝ) + 2) *
          ∑ a' : Fin k' → ↥(polymerIndices n),
            (if IsChronologicalTuple n k' a' then siteVisitProbability n k' a' ^ 2 else 0)) :=
        mul_le_mul_of_nonneg_left (bad_kernelPart_le n k') (by positivity)
    _ = _ := by ring

end GreensCDRP.PolymerKernelLimit

end
