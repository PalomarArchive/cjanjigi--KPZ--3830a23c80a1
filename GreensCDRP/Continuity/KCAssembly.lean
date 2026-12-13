module

public import GreensCDRP.Continuity.KCExtensionY
public import GreensCDRP.Continuity.KCTransfer
public import GreensCDRP.Continuity.KCDegenerate

/-!
# Continuous extension and transfer of dyadic bounds

For `thm:KC(a)`, one finite dyadic seminorm moment gives a measurable continuous extension.
Density then transfers every admissible seminorm bound to that same extension.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

/-- Extend a dyadic process using one admissible constant order, and transfer all admissible
seminorm moment bounds to the same continuous process (`thm:KC(a)`, `kolm-c-4`). -/
theorem kc_exists_modification_of_dyadic_bound {m : ℕ} {δ : ℝ} (hδ : δ ∈ Set.Ico (0 : ℝ) 1)
    {S Ω : Type*} [MetricSpace S] [CompleteSpace S] [TopologicalSpace.SeparableSpace S]
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω] {μ : Measure Ω}
    (X : ↥(kolmogorovChentsovDyadicSet m δ) → Ω → S) (hX : ∀ r, Measurable (X r)) {ν : ℝ} (hν : 0 < ν)
    (Adm : (Fin (m + 2) → ℝ) → Prop) (hAdm : ∀ σ, Adm σ → ∀ i, 0 < σ i)
    (c₀ : ℝ) (hc₀ : Adm fun _ => c₀) (B : (Fin (m + 2) → ℝ) → ℝ≥0∞)
    (hB₀ : B (fun _ => c₀) ≠ ⊤)
    (hZ : ∀ σ, Adm σ →
      ∫⁻ ω, (⨆ (r : ↥(kolmogorovChentsovDyadicSet m δ)) (s : ↥(kolmogorovChentsovDyadicSet m δ)) (_ : r ≠ s),
        ENNReal.ofReal (|dist (X s ω) (X r ω) / ∑ i, |s.1 i - r.1 i| ^ σ i| ^ ν)) ∂μ ≤ B σ) :
    ∃ Y : ↥(kolmogorovChentsovIndexSet m δ) → Ω → S,
      (∀ ω, Continuous fun s => Y s ω) ∧ (∀ s, Measurable (Y s)) ∧
      (∀ s : ↥(kolmogorovChentsovIndexSet m δ), ∀ hs : s.1 ∈ kolmogorovChentsovDyadicSet m δ, ∀ᵐ ω ∂μ, Y s ω = X ⟨s.1, hs⟩ ω) ∧
      ∀ σ, Adm σ →
        ∫⁻ ω, (⨆ (r : ↥(kolmogorovChentsovIndexSet m δ)) (s : ↥(kolmogorovChentsovIndexSet m δ)) (_ : r ≠ s),
          ENNReal.ofReal (|dist (Y s ω) (Y r ω) / (∑ i, |s.1 i - r.1 i| ^ σ i)| ^ ν)) ∂μ ≤ B σ :=
  by
  -- A finite moment at the single order `c₀` gives the extension on a common good event.
  obtain ⟨Y, hYc, hYm, hYeq, hYcases⟩ := kc_exists_extension hδ X hX hν
    (hAdm _ hc₀ 0) (ne_top_of_le_ne_top hB₀ (hZ _ hc₀))
  refine ⟨Y, hYc, hYm, hYeq, ?_⟩
  -- On good paths use density off the diagonal; exceptional paths are constant.
  intro σ hσ
  refine le_trans (lintegral_mono fun ω => ?_) (hZ σ hσ)
  rcases hYcases ω with hconst | hmatch
  · rw [kc_iSup_ratio_eq_zero_of_const (fun s => Y s ω) hconst hν σ]
    exact zero_le
  · exact kc_iSup_ratio_le_of_dense (fun r => X r ω) (fun s => Y s ω)
      (hYc ω) hmatch hν σ (hAdm σ hσ)

end GreensCDRP

end
