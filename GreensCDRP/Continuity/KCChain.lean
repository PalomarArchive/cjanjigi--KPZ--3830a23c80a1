module

public import GreensCDRP.Continuity.KCRoundNest
public import GreensCDRP.Continuity.KCGridPath
public import PathLaws.KolmogorovChentsov.Chaining
import Mathlib.Tactic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Parent chains and selection of the pair scale

The construction for `thm:KC` rounds both endpoints to a common grid, joins their parents
inside the ordered domain, and sums links back to each endpoint. Nested levels `L` satisfy
`n ≤ L n i`; scale selection also uses `L 0 i = 0`.

This is the corrected parent-chain construction, rather than the coordinatewise interval
partition in the commented argument at `kolm-c-11`. The interpretation of E7 concerning
that change of route remains unresolved.
-/

@[expose] public section

namespace GreensCDRP

open PathLaws

open scoped ENNReal

/-- Bound the distance between dyadic points by common-grid edges and two parent-link tails
when each coordinate separation is at most one grid step (`thm:KC`, `kolm-c-11`). -/
theorem kc_edist_le_chain {m : ℕ} {δ : ℝ} {L : ℕ → Fin (m + 2) → ℕ}
    (hLmono : ∀ n i, L n i ≤ L (n + 1) i) (hLge : ∀ n i, n ≤ L n i)
    {E : Type*} [PseudoEMetricSpace E] (f : (Fin (m + 2) → ℝ) → E)
    {r s : Fin (m + 2) → ℝ} (hr : r ∈ kolmogorovChentsovDyadicSet m δ) (hs : s ∈ kolmogorovChentsovDyadicSet m δ) (n : ℕ)
    (hclose : ∀ i, |r i - s i| ≤ 1 / 2 ^ L n i) :
    edist (f r) (f s) ≤
      ∑ i, kcEdgeSup m δ (L n) f i + 2 * ∑' k, kcLinkSup m δ L f (n + k) := by
  classical
  have hrI := kcDyadicSet_subset_kcIndexSet m δ hr
  have hsI := kcDyadicSet_subset_kcIndexSet m δ hs
  -- Each dyadic point eventually equals its rounded approximant, so its link chain terminates.
  have hchain (x : Fin (m + 2) → ℝ) (hx : x ∈ kolmogorovChentsovDyadicSet m δ) :
      edist (f x) (f (kcRound m (L n) x)) ≤ ∑' k, kcLinkSup m δ L f (n + k) := by
    apply edist_le_tsum_of_chain f (fun j => kcRound m (L j)) x
    · intro j
      have hxI := kcDyadicSet_subset_kcIndexSet m δ hx
      have hb := kcRoundIdx_mem_kcBox (L (j + 1)) hxI
      have hm := kcRound_mem_kcIndexSet (L (j + 1)) hxI
      have hh : edist (f (kcRound m (L (j + 1)) x))
          (f (kcRound m (L j) (kcRound m (L (j + 1)) x))) ≤ kcLinkSup m δ L f j := le_iSup₂_of_le (kcRoundIdx m (L (j + 1)) x) hb
        (le_iSup_of_le hm (le_refl (edist (f (kcRound m (L (j + 1)) x))
          (f (kcRound m (L j) (kcRound m (L (j + 1)) x))))))
      simpa only [kcRound_kcRound (hLmono j)] using hh
    · exact kcRound_eventually_eq hLge hx
  -- Join the rounded parents inside the ordered domain; each coordinate needs at most one edge.
  have hgrid := edist_le_sum_natDist_mul (L n) f (kcEdgeSup m δ (L n) f)
    (fun i k h h' => le_iSup₂_of_le k (mem_kcEdgeBox_of_kcPt_mem h')
      (le_iSup_of_le ⟨h, h'⟩ le_rfl))
    (kcRound_mem_kcIndexSet (L n) hrI) (kcRound_mem_kcIndexSet (L n) hsI)
  have hmiddle : edist (f (kcRound m (L n) r)) (f (kcRound m (L n) s)) ≤
      ∑ i, kcEdgeSup m δ (L n) f i := by
    apply hgrid.trans
    apply Finset.sum_le_sum
    intro i _
    have hdist := natDist_kcRoundIdx_le_one (L n)
      (fun j => (mem_Icc_of_mem_kcIndexSet hrI j).1)
      (fun j => (mem_Icc_of_mem_kcIndexSet hsI j).1) hclose i
    have hd : (Nat.dist (kcRoundIdx m (L n) r i) (kcRoundIdx m (L n) s i) : ℝ≥0∞) ≤ 1 := by
      exact_mod_cast hdist
    simpa only [one_mul] using mul_le_mul_left hd (kcEdgeSup m δ (L n) f i)
  -- The two endpoint tails and the middle grid path give the complete chain.
  calc
    edist (f r) (f s) ≤ edist (f r) (f (kcRound m (L n) r)) +
        edist (f (kcRound m (L n) r)) (f (kcRound m (L n) s)) +
        edist (f (kcRound m (L n) s)) (f s) := edist_triangle4 _ _ _ _
    _ ≤ (∑' k, kcLinkSup m δ L f (n + k)) + (∑ i, kcEdgeSup m δ (L n) f i) +
        (∑' k, kcLinkSup m δ L f (n + k)) := by
      rw [edist_comm (f (kcRound m (L n) s))]
      exact add_le_add (add_le_add (hchain r hr) hmiddle) (hchain s hs)
    _ = _ := by rw [two_mul]; ac_rfl

/-- Choose a scale at which all coordinate separations fit, with one separation exceeding
the next grid size (`thm:KC`, parent-chain scale selection for `kolm-c-11`). -/
theorem kc_exists_scale {m : ℕ} {L : ℕ → Fin (m + 2) → ℕ} (hL0 : ∀ i, L 0 i = 0)
    (hLge : ∀ n i, n ≤ L n i) {r s : Fin (m + 2) → ℝ} (hrs : r ≠ s)
    (h1 : ∀ i, |r i - s i| ≤ 1) :
    ∃ n : ℕ, (∀ i, |r i - s i| ≤ 1 / 2 ^ L n i) ∧ ∃ i, 1 / 2 ^ L (n + 1) i < |r i - s i| :=
by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hrs
  have hp : 0 < |r i - s i| := abs_pos.mpr (sub_ne_zero.mpr hi)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hp (by norm_num : (1 / 2 : ℝ) < 1)
  -- Find the first failed scale and take its predecessor; distinctness makes failure inevitable.
  have hex : ∃ n, ∃ i, 1 / (2 : ℝ) ^ L n i < |r i - s i| := by
    refine ⟨k, i, lt_of_le_of_lt ?_ (by simpa only [div_pow, one_pow] using hk)⟩
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (hLge k i)
  have hz : ¬ (∃ i, 1 / (2 : ℝ) ^ L 0 i < |r i - s i|) := by
    rintro ⟨j, hj⟩
    rw [hL0, pow_zero, div_one] at hj
    exact not_lt.mpr (h1 j) hj
  have hn : 0 < Nat.find hex := Nat.pos_of_ne_zero (by
    intro h
    have hh := Nat.find_spec hex
    rw [h] at hh
    exact hz hh)
  refine ⟨Nat.find hex - 1, ?_, ?_⟩
  · intro j
    exact le_of_not_gt (fun hj => Nat.find_min hex (by omega) ⟨j, hj⟩)
  · simpa only [Nat.sub_add_cancel hn] using Nat.find_spec hex

/-- The parent-link supremum is measurable when all pairwise distances are measurable
(`thm:KC`, preparation for the scale moment sum). -/
theorem measurable_kcLinkSup {m : ℕ} {δ : ℝ} (L : ℕ → Fin (m + 2) → ℕ) {E Ω : Type*}
    [PseudoEMetricSpace E] [MeasurableSpace Ω] (F : (Fin (m + 2) → ℝ) → Ω → E)
    (hF : ∀ x y, Measurable fun ω => edist (F x ω) (F y ω)) (n : ℕ) :
    Measurable fun ω => kcLinkSup m δ L (fun x => F x ω) n := by
  exact Measurable.iSup (fun _ => Measurable.iSup (fun _ => Measurable.iSup (fun _ => hF _ _)))

/-- The coordinate-edge supremum is measurable when all pairwise distances are measurable
(`thm:KC`, preparation for the grid moment bound `kolm-c-9`). -/
theorem measurable_kcEdgeSup {m : ℕ} {δ : ℝ} (l : Fin (m + 2) → ℕ) {E Ω : Type*}
    [PseudoEMetricSpace E] [MeasurableSpace Ω] (F : (Fin (m + 2) → ℝ) → Ω → E)
    (hF : ∀ x y, Measurable fun ω => edist (F x ω) (F y ω)) (i : Fin (m + 2)) :
    Measurable fun ω => kcEdgeSup m δ l (fun x => F x ω) i := by
  exact Measurable.iSup (fun _ => Measurable.iSup (fun _ => Measurable.iSup (fun _ => hF _ _)))

end GreensCDRP

end
