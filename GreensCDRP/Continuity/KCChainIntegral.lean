module

public import GreensCDRP.Continuity.KCChainSup
public import PathLaws.KolmogorovChentsov.MinkowskiReal
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# KC-10c: the integrated supremum bound over `D_δ` (C6)

Interface of helper item KC-10c.
-/

public section

namespace GreensCDRP

open PathLaws

open MeasureTheory
open scoped ENNReal

/-- C6: from moment bounds `e n` (edges) and `w n` (links) and denominator bounds `w' n`. -/
theorem kc_lintegral_dyadic_sup_le {m : ℕ} {δ : ℝ} {S Ω : Type*} [MetricSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ↥(kolmogorovChentsovDyadicSet m δ) → Ω → S) (hX : ∀ r, Measurable (X r))
    (x₀ : ↥(kolmogorovChentsovDyadicSet m δ)) {ν : ℝ} (hν : 0 < ν) {L : ℕ → Fin (m + 2) → ℕ}
    (hL0 : ∀ i, L 0 i = 0) (hLmono : ∀ n i, L n i ≤ L (n + 1) i) (hLge : ∀ n i, n ≤ L n i)
    (e w : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (hw : ∀ n, 0 ≤ w n) (hws : Summable w)
    (hE : ∀ n i, ∫⁻ ω, kcEdgeSup m δ (L n) (fun x => kcExtend X x₀ x ω) i ^ ν ∂μ ≤
      ENNReal.ofReal (e n ^ max ν 1))
    (hW : ∀ n, ∫⁻ ω, kcLinkSup m δ L (fun x => kcExtend X x₀ x ω) n ^ ν ∂μ ≤
      ENNReal.ofReal (w n ^ max ν 1))
    (σ : Fin (m + 2) → ℝ) (w' : ℕ → ℝ) (hw' : ∀ n, 0 < w' n)
    (hden : ∀ r ∈ kolmogorovChentsovIndexSet m δ, ∀ s ∈ kolmogorovChentsovIndexSet m δ, ∀ (n : ℕ) (i : Fin (m + 2)),
      1 / 2 ^ L (n + 1) i < |r i - s i| → w' n ≤ ∑ j, |s j - r j| ^ σ j) :
    ∫⁻ ω, (⨆ (r : ↥(kolmogorovChentsovDyadicSet m δ)) (s : ↥(kolmogorovChentsovDyadicSet m δ)) (_ : r ≠ s),
        ENNReal.ofReal (|dist (X s ω) (X r ω) / ∑ i, |s.1 i - r.1 i| ^ σ i| ^ ν)) ∂μ ≤
      ∑' n, ENNReal.ofReal ((w' n)⁻¹ ^ ν) *
        ENNReal.ofReal ((((m + 2 : ℕ) : ℝ) * e n + 2 * ∑' k, w (n + k)) ^ max ν 1) := by
  classical
  have hEdge (n : ℕ) (i : Fin (m + 2)) :=
    measurable_kcEdgeSup (δ := δ) (L n) (fun x ω => kcExtend X x₀ x ω)
      (measurable_edist_kcExtend hX x₀) i
  have hLink (n : ℕ) :=
    measurable_kcLinkSup (δ := δ) L (fun x ω => kcExtend X x₀ x ω)
      (measurable_edist_kcExtend hX x₀) n
  have hChain (n : ℕ) : Measurable fun ω =>
      (∑ i, kcEdgeSup m δ (L n) (fun x => kcExtend X x₀ x ω) i +
        2 * ∑' k, kcLinkSup m δ L (fun x => kcExtend X x₀ x ω) (n + k)) ^ ν :=
    ((Finset.measurable_fun_sum _ (fun i _ => hEdge n i)).add
      (measurable_const.mul (Measurable.tsum (fun k => hLink (n + k))))).pow_const ν
  calc
    _ ≤ ∫⁻ ω, ∑' n, ENNReal.ofReal ((w' n)⁻¹ ^ ν) *
        (∑ i, kcEdgeSup m δ (L n) (fun x => kcExtend X x₀ x ω) i +
          2 * ∑' k, kcLinkSup m δ L (fun x => kcExtend X x₀ x ω) (n + k)) ^ ν ∂μ :=
      lintegral_mono (kc_dyadic_sup_le_tsum X x₀ hν hL0 hLmono hLge σ w' hw' hden)
    _ = ∑' n, ENNReal.ofReal ((w' n)⁻¹ ^ ν) *
        ∫⁻ ω, (∑ i, kcEdgeSup m δ (L n) (fun x => kcExtend X x₀ x ω) i +
          2 * ∑' k, kcLinkSup m δ L (fun x => kcExtend X x₀ x ω) (n + k)) ^ ν ∂μ := by
      rw [lintegral_tsum (fun n => ((hChain n).const_mul (ENNReal.ofReal ((w' n)⁻¹ ^ ν))).aemeasurable)]
      congr 1
      funext n
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := ENNReal.tsum_le_tsum fun n => mul_le_mul' le_rfl (by
      simpa only [Fintype.card_fin] using
        (lintegral_rpow_sum_add_two_tsum_le
          (fun i => (hEdge n i).aemeasurable)
          (fun k => (hLink (n + k)).aemeasurable) hν (he n)
          (fun k => hw (n + k))
          (by simpa only [Nat.add_comm] using (summable_nat_add_iff n).mpr hws)
          (hE n) (fun k => hW (n + k))))


end GreensCDRP

end
