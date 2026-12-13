module

public import GreensCDRP.Continuity.KCRoundNest
public import PathLaws.KolmogorovChentsov.Modification
import GreensCDRP.Continuity.KCDenominator
import Mathlib.Tactic

/-!
# Transfer of the ratio supremum from `D_δ` to the index set

The density step in `thm:KC`, applied to one continuous path at a time.
-/

@[expose] public section

namespace GreensCDRP

open PathLaws

/-- The off-diagonal ratio supremum in `kolm-c-4` is bounded by its dyadic restriction. -/
theorem kc_iSup_ratio_le_of_dense {m : ℕ} {δ : ℝ} {S : Type*} [MetricSpace S]
    (x : ↥(kolmogorovChentsovDyadicSet m δ) → S) (y : ↥(kolmogorovChentsovIndexSet m δ) → S) (hy : Continuous y)
    (hxy : ∀ s : ↥(kolmogorovChentsovIndexSet m δ), ∀ hs : s.1 ∈ kolmogorovChentsovDyadicSet m δ, y s = x ⟨s.1, hs⟩)
    {ν : ℝ} (hν : 0 < ν) (σ : Fin (m + 2) → ℝ) (hσ : ∀ i, 0 < σ i) :
    (⨆ (r : ↥(kolmogorovChentsovIndexSet m δ)) (s : ↥(kolmogorovChentsovIndexSet m δ)) (_ : r ≠ s),
        ENNReal.ofReal (|dist (y s) (y r) / (∑ i, |s.1 i - r.1 i| ^ σ i)| ^ ν)) ≤
      ⨆ (r : ↥(kolmogorovChentsovDyadicSet m δ)) (s : ↥(kolmogorovChentsovDyadicSet m δ)) (_ : r ≠ s),
        ENNReal.ofReal (|dist (x s) (x r) / ∑ i, |s.1 i - r.1 i| ^ σ i| ^ ν) := by
  classical
  let I := ↥(kolmogorovChentsovIndexSet m δ)
  let D : Set I := {s | s.1 ∈ kolmogorovChentsovDyadicSet m δ}
  let U : Set (I × I) := {p | p.1 ≠ p.2}
  let den : I × I → ℝ := fun p => ∑ i, |p.2.1 i - p.1.1 i| ^ σ i
  let F : I × I → ENNReal := fun p =>
    ENNReal.ofReal (|dist (y p.2) (y p.1) / den p| ^ ν)
  -- The denominator is continuous, and positive away from the diagonal.
  have hden : Continuous den := by
    apply continuous_finsetSum
    intro i _
    exact (((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).sub
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))).abs.rpow_const
        (fun _ => Or.inr (hσ i).le)
  have hpos : ∀ p ∈ U, 0 < den p := by
    intro p hp
    have hne : p.1.1 ≠ p.2.1 := by
      intro he
      exact hp (Subtype.ext he)
    exact kc_denominator_pos hne σ
  -- The ratio is therefore continuous on the open off-diagonal set.
  have hF : ContinuousOn F U := by
    apply ENNReal.continuous_ofReal.comp_continuousOn
    apply ContinuousOn.rpow_const _ (fun _ _ => Or.inr hν.le)
    apply ContinuousOn.abs
    exact ((hy.comp continuous_snd).dist (hy.comp continuous_fst)).continuousOn.div
      hden.continuousOn (fun p hp => (hpos p hp).ne')
  -- Density passes the dyadic bound to each pair of distinct points.
  refine iSup_le fun r => iSup_le fun s => iSup_le fun hrs => ?_
  apply le_of_continuousOn_of_dense (X := I × I) (x := (r, s)) (U := U) (D := D ×ˢ D)
    (isOpen_ne_fun continuous_fst continuous_snd)
    ((dense_kcDyadicSet m δ).prod (dense_kcDyadicSet m δ)) hF ?_ hrs
  rintro ⟨r, s⟩ ⟨hrs, hr, hs⟩
  let r' : ↥(kolmogorovChentsovDyadicSet m δ) := ⟨r.1, hr⟩
  let s' : ↥(kolmogorovChentsovDyadicSet m δ) := ⟨s.1, hs⟩
  have hne : r' ≠ s' := by
    intro he
    have hv : r.1 = s.1 := congrArg (fun t : ↥(kolmogorovChentsovDyadicSet m δ) => t.1) he
    exact hrs (Subtype.ext hv)
  change ENNReal.ofReal (|dist (y s) (y r) / den (r, s)| ^ ν) ≤ _
  rw [hxy s hs, hxy r hr]
  exact le_iSup_of_le r' (le_iSup_of_le s' (le_iSup_of_le hne le_rfl))

end GreensCDRP

end
