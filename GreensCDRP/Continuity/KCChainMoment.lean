module

public import GreensCDRP.Continuity.KCRoundBasic
public import PathLaws.KolmogorovChentsov.RpowBasic
import Mathlib.Tactic

/-!
# Moments of grid edges and parent links

For `thm:KC`, bound each finite supremum by the sum of its increment moments. The given
increment estimate then controls parent links and coordinate edges; on an edge, only one
coordinate difference survives (`kolm-c-9`).
-/

@[expose] public section

namespace GreensCDRP

open PathLaws

open MeasureTheory
open scoped ENNReal

/-- Sum the increment moment bounds over the finer grid to bound the parent-link supremum
(`thm:KC`, moment preparation for the corrected parent chain). -/
theorem lintegral_kcLinkSup_rpow_le {m : ℕ} {δ : ℝ} {S Ω : Type*} [MetricSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ↥(kolmogorovChentsovDyadicSet m δ) → Ω → S) (hX : ∀ r, Measurable (X r))
    (x₀ : ↥(kolmogorovChentsovDyadicSet m δ)) {A ν : ℝ} (hA : 0 ≤ A) (hν : 0 < ν) (τ : Fin (m + 2) → ℝ)
    (hmom : ∀ r s : ↥(kolmogorovChentsovDyadicSet m δ),
      ∫⁻ ω, ENNReal.ofReal (dist (X s ω) (X r ω) ^ ν) ∂μ ≤
        ENNReal.ofReal (A * ∑ i, |s.1 i - r.1 i| ^ τ i))
    (L : ℕ → Fin (m + 2) → ℕ) (n : ℕ) :
    ∫⁻ ω, kcLinkSup m δ L (fun x => kcExtend X x₀ x ω) n ^ ν ∂μ ≤
      ENNReal.ofReal (A * ∑ k ∈ kcBox m (L (n + 1)), ∑ i,
        |kcPt m (L (n + 1)) k i - kcRound m (L n) (kcPt m (L (n + 1)) k) i| ^ τ i) := by
  classical
  -- Replace the finite supremum by a sum, then apply the increment hypothesis at valid points.
  unfold kcLinkSup
  refine (lintegral_iSup_finset_rpow_le _ (fun k _ => ?_) hν).trans ?_
  · exact (Measurable.iSup fun _ => measurable_edist_kcExtend hX x₀ _ _).aemeasurable
  · rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun k _ =>
      mul_nonneg hA (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _))]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : kcPt m (L (n + 1)) k ∈ kolmogorovChentsovIndexSet m δ
    · simp only [iSup_pos hk]
      rw [kcExtend_of_mem X x₀ (kcPt_mem_kcDyadicSet hk),
        kcExtend_of_mem X x₀ (kcRound_mem_kcDyadicSet (L n) hk)]
      simpa only [ofReal_dist_rpow _ _ hν.le] using
        hmom ⟨_, kcRound_mem_kcDyadicSet (L n) hk⟩ ⟨_, kcPt_mem_kcDyadicSet hk⟩
    · simp only [iSup_neg hk, bot_eq_zero, ENNReal.zero_rpow_of_pos hν, lintegral_zero]
      exact zero_le

/-- Bound a coordinate-edge supremum by its edge count times the single-edge moment
(`thm:KC`, `kolm-c-9`). -/
theorem lintegral_kcEdgeSup_rpow_le {m : ℕ} {δ : ℝ} {S Ω : Type*} [MetricSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ↥(kolmogorovChentsovDyadicSet m δ) → Ω → S) (hX : ∀ r, Measurable (X r))
    (x₀ : ↥(kolmogorovChentsovDyadicSet m δ)) {A ν : ℝ} (hA : 0 ≤ A) (hν : 0 < ν) (τ : Fin (m + 2) → ℝ)
    (hτ : ∀ i, 0 < τ i)
    (hmom : ∀ r s : ↥(kolmogorovChentsovDyadicSet m δ),
      ∫⁻ ω, ENNReal.ofReal (dist (X s ω) (X r ω) ^ ν) ∂μ ≤
        ENNReal.ofReal (A * ∑ i, |s.1 i - r.1 i| ^ τ i))
    (l : Fin (m + 2) → ℕ) (i : Fin (m + 2)) :
    ∫⁻ ω, kcEdgeSup m δ l (fun x => kcExtend X x₀ x ω) i ^ ν ∂μ ≤
      ENNReal.ofReal (A * (kcEdgeBox m l i).card * (1 / 2 ^ l i) ^ τ i) := by
  classical
  -- Along an axis edge all other coordinate increments vanish.
  have hinc (k : Fin (m + 2) → ℕ) :
      (∑ j, |kcPt m l k j - kcPt m l (Function.update k i (k i + 1)) j| ^ τ j) =
        (1 / 2 ^ l i) ^ τ i := by
    rw [Finset.sum_eq_single i]
    · congr 1
      simp only [kcPt, Function.update_self, Nat.cast_add, Nat.cast_one]
      rw [← sub_div]
      have : (k i : ℝ) - (k i + 1) = -1 := by ring
      rw [this, abs_div, abs_neg, abs_one, abs_of_pos (by positivity)]
    · intro j _ hj
      simp [kcPt, Function.update_of_ne hj, Real.zero_rpow (hτ j).ne']
    · simp
  -- Sum over the enclosing edge box; edges outside the ordered domain contribute zero.
  unfold kcEdgeSup
  refine (lintegral_iSup_finset_rpow_le _ (fun k _ => ?_) hν).trans ?_
  · exact (Measurable.iSup fun _ => measurable_edist_kcExtend hX x₀ _ _).aemeasurable
  · have hsum : ENNReal.ofReal (A * ∑ k ∈ kcEdgeBox m l i,
          ∑ j, |kcPt m l k j - kcPt m l (Function.update k i (k i + 1)) j| ^ τ j) =
        ENNReal.ofReal (A * (kcEdgeBox m l i).card * (1 / 2 ^ l i) ^ τ i) := by
      simp only [hinc, Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [← hsum, Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun k _ =>
      mul_nonneg hA (Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _))]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : kcPt m l k ∈ kolmogorovChentsovIndexSet m δ ∧
        kcPt m l (Function.update k i (k i + 1)) ∈ kolmogorovChentsovIndexSet m δ
    · simp only [iSup_pos hk]
      rw [kcExtend_of_mem X x₀ (kcPt_mem_kcDyadicSet hk.1),
        kcExtend_of_mem X x₀ (kcPt_mem_kcDyadicSet hk.2)]
      simpa only [ofReal_dist_rpow _ _ hν.le] using
        hmom ⟨_, kcPt_mem_kcDyadicSet hk.2⟩ ⟨_, kcPt_mem_kcDyadicSet hk.1⟩
    · simp only [iSup_neg hk, bot_eq_zero, ENNReal.zero_rpow_of_pos hν, lintegral_zero]
      exact zero_le

end GreensCDRP

end
