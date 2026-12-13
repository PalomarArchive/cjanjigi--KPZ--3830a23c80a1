module

public import GreensCDRP.Continuity.KCChain
public import PathLaws.KolmogorovChentsov.RpowBasic

/-!
# KC-10b: the supremum over `D_δ` bounded by a sum over scales (C5, pointwise)

Interface of helper item KC-10b.
-/

public section

namespace GreensCDRP

open PathLaws

open scoped ENNReal

/-- C5. `w n` is a lower bound on the denominator of any pair separated at stage `n + 1`. -/
theorem kc_dyadic_sup_le_tsum {m : ℕ} {δ : ℝ} {S Ω : Type*} [MetricSpace S]
    (X : ↥(kolmogorovChentsovDyadicSet m δ) → Ω → S) (x₀ : ↥(kolmogorovChentsovDyadicSet m δ)) {ν : ℝ} (hν : 0 < ν)
    {L : ℕ → Fin (m + 2) → ℕ} (hL0 : ∀ i, L 0 i = 0) (hLmono : ∀ n i, L n i ≤ L (n + 1) i)
    (hLge : ∀ n i, n ≤ L n i) (σ : Fin (m + 2) → ℝ) (w : ℕ → ℝ) (hw : ∀ n, 0 < w n)
    (hden : ∀ r ∈ kolmogorovChentsovIndexSet m δ, ∀ s ∈ kolmogorovChentsovIndexSet m δ, ∀ (n : ℕ) (i : Fin (m + 2)),
      1 / 2 ^ L (n + 1) i < |r i - s i| → w n ≤ ∑ j, |s j - r j| ^ σ j)
    (ω : Ω) :
    (⨆ (r : ↥(kolmogorovChentsovDyadicSet m δ)) (s : ↥(kolmogorovChentsovDyadicSet m δ)) (_ : r ≠ s),
        ENNReal.ofReal (|dist (X s ω) (X r ω) / ∑ i, |s.1 i - r.1 i| ^ σ i| ^ ν)) ≤
      ∑' n, ENNReal.ofReal ((w n)⁻¹ ^ ν) *
        (∑ i, kcEdgeSup m δ (L n) (fun x => kcExtend X x₀ x ω) i +
          2 * ∑' k, kcLinkSup m δ L (fun x => kcExtend X x₀ x ω) (n + k)) ^ ν := by
  classical
  refine iSup_le fun r => iSup_le fun s => iSup_le fun hrs => ?_
  have hrI := kcDyadicSet_subset_kcIndexSet m δ r.property
  have hsI := kcDyadicSet_subset_kcIndexSet m δ s.property
  obtain ⟨n, hclose, i, hsep⟩ := kc_exists_scale hL0 hLge
    (fun h => hrs (Subtype.ext h)) (abs_sub_le_one_of_mem_kcIndexSet hrI hsI)
  have hd := hden r.val hrI s.val hsI n i hsep
  have hpos : 0 < ∑ j, |s.val j - r.val j| ^ σ j := lt_of_lt_of_le (hw n) hd
  have hc := kc_edist_le_chain hLmono hLge
    (fun x => kcExtend X x₀ x ω) r.property s.property n hclose
  rw [kcExtend_of_mem X x₀ r.property, kcExtend_of_mem X x₀ s.property,
    edist_comm] at hc
  rw [ofReal_abs_div_rpow dist_nonneg hpos hν.le, ← edist_dist]
  calc
    _ ≤ ((∑ i, kcEdgeSup m δ (L n) (fun x => kcExtend X x₀ x ω) i +
        2 * ∑' k, kcLinkSup m δ L (fun x => kcExtend X x₀ x ω) (n + k)) /
        ENNReal.ofReal (w n)) ^ ν :=
      ENNReal.rpow_le_rpow (ENNReal.div_le_div hc (ENNReal.ofReal_le_ofReal hd)) hν.le
    _ = ENNReal.ofReal ((w n)⁻¹ ^ ν) *
        (∑ i, kcEdgeSup m δ (L n) (fun x => kcExtend X x₀ x ω) i +
          2 * ∑' k, kcLinkSup m δ L (fun x => kcExtend X x₀ x ω) (n + k)) ^ ν := by
      rw [div_eq_mul_inv, ENNReal.mul_rpow_of_nonneg _ _ hν.le,
        ← ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (hw n).le) hν.le,
        ENNReal.ofReal_inv_of_pos (hw n), mul_comm]
    _ ≤ _ := ENNReal.le_tsum (f := fun n => ENNReal.ofReal ((w n)⁻¹ ^ ν) *
      (∑ i, kcEdgeSup m δ (L n) (fun x => kcExtend X x₀ x ω) i +
        2 * ∑' k, kcLinkSup m δ L (fun x => kcExtend X x₀ x ω) (n + k)) ^ ν) n

end GreensCDRP

end
