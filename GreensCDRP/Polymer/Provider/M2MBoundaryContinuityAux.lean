module

public import GreensCDRP.Polymer.BoundaryGreenTest
public import GreensCDRP.Polymer.Provider.M2MInteriorContinuityAux
public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
import Mathlib.Tactic

import GreensCDRP.WalshChaos.RnFieldCommonEvent

/-! Diagonal agreement and outer domination for `thm:polyreg(iv)`. -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped ENNReal NNReal
universe u v

/-- The normalized CDRP field equals one simultaneously on the time diagonal,
as required by the boundary argument in `thm:polyreg(iv)`. -/
theorem isRnField_ae_normalizedGreen_diagonal
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ s y x β : ℝ, normalizedGreen (Z ω) β s y s x le_rfl = 1 := by
  exact isRnField_ae_diagonal_eq_one P W Z hZ

private theorem exists_boundary_green_envelope
    (z : NormalizedGreenFunction) (T B K δ : ℝ)
    (hT : 0 < T) (hK : 0 ≤ K) (hδ : 0 < δ)
    (hgr : ∃ C : ℝ, 0 < C ∧ ∀ (s y t x β : ℝ) (h : s ≤ t),
      s ∈ Icc (-T) T → t ∈ Icc (-T) T → β ∈ Icc (-B) B →
      |normalizedGreen z β s y t x h| ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))) :
    ∃ b D : ℝ, 0 < b ∧ 0 < D ∧ ∀ (s t β y a : ℝ) (h : s < t),
      s ∈ Icc (-T) T → t ∈ Icc (-T) T → β ∈ Icc (-B) B →
      |y| ≤ K → δ ≤ t - s →
      |greenFunction z β s y t a h| + |greenFunction z β s a t y h| ≤
        D * Real.exp (-(b * a ^ 2)) := by
  -- Enlarge the box so the shared estimate also applies when K = 0.
  obtain ⟨D, hD, henv⟩ := exists_green_gap_envelope z T B (K + 1) δ
    hT (by linarith only [hK]) hδ hgr
  refine ⟨1 / (16 * T), 2 * D, by positivity, by positivity, ?_⟩
  intro s t β y a h hs ht hβ hy hgap
  have hy' : y ∈ Icc (-(K + 1)) (K + 1) :=
    abs_le.mp (hy.trans (le_add_of_nonneg_right zero_le_one))
  -- Add the two endpoint orientations with the same Gaussian exponent.
  obtain ⟨hleft, hright⟩ := henv s t β y a h hs ht hβ hy' hgap
  calc
    _ ≤ D * Real.exp (-(a ^ 2 / (16 * T))) +
        D * Real.exp (-(a ^ 2 / (16 * T))) := add_le_add hleft hright
    _ = (2 * D) * Real.exp (-((1 / (16 * T)) * a ^ 2)) := by
      rw [show a ^ 2 / (16 * T) = (1 / (16 * T)) * a ^ 2 by ring]
      ring

/-- Integrating a continuous CDRP numerator dominated by a bounded test times
the full Green kernel preserves continuity against fixed ICM data
(`thm:polyreg(iii–iv)`, outer dominated convergence step). -/
theorem continuous_icm_integral_of_boundary_green_bound
    (z : NormalizedGreenFunction) (μ : ↥icm)
    (hgr : ∀ (T B : ℝ), 1 < T → 1 < B → ∃ C : ℝ, 0 < C ∧
      ∀ (s y t x β : ℝ) (h : s ≤ t), s ∈ Icc (-T) T → t ∈ Icc (-T) T →
        β ∈ Icc (-B) B → |normalizedGreen z β s y t x h| ≤
          C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)))
    {E : Type v} [TopologicalSpace E] [FirstCountableTopology E]
    (β s t y : E → ℝ) (hβ : Continuous β) (hs : Continuous s)
    (ht : Continuous t) (hy : Continuous y) (hgap : ∀ p, s p < t p)
    (F : E → ℝ → ℝ) (hFm : ∀ p, Measurable (F p))
    (hFc : ∀ a, Continuous (fun p => F p a))
    (M : ℝ) (hM : 0 ≤ M)
    (hbound : ∀ p a, |F p a| ≤ M *
      (|greenFunction z (β p) (s p) (y p) (t p) a (hgap p)| +
        |greenFunction z (β p) (s p) a (t p) (y p) (hgap p)|)) :
    (∀ p, Integrable (F p) μ.1) ∧ Continuous (fun p => ∫ a, F p a ∂μ.1) := by
  -- Choose one full-gap Gaussian envelope on a neighborhood of each point.
  have hlocal (p : E) : ∃ b C : ℝ, 0 < b ∧ 0 ≤ C ∧
      ∀ᶠ q in 𝓝 p, ∀ a, |F q a| ≤
        C * ((1 + |a| ^ (4 : ℝ)) * Real.exp (-(b * a ^ 2))) := by
    let T := |s p| + |t p| + 2
    let B := |β p| + 2
    let K := |y p| + 2
    let δ := (t p - s p) / 2
    have hT : 1 < T := by dsimp [T]; linarith only [abs_nonneg (s p), abs_nonneg (t p)]
    have hB : 1 < B := by dsimp [B]; linarith only [abs_nonneg (β p)]
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hδ : 0 < δ := half_pos (sub_pos.mpr (hgap p))
    have hsT : |s p| < T := by dsimp [T]; linarith only [abs_nonneg (t p)]
    have htT : |t p| < T := by dsimp [T]; linarith only [abs_nonneg (s p)]
    have hβB : |β p| < B := by dsimp [B]; linarith
    have hyK : |y p| < K := by dsimp [K]; linarith
    have hgδ : δ < t p - s p := half_lt_self (sub_pos.mpr (hgap p))
    obtain ⟨b, D, hb, hD, henv⟩ := exists_boundary_green_envelope z T B K δ
      (lt_trans zero_lt_one hT) hK hδ (hgr T B hT hB)
    refine ⟨b, M * D, hb, mul_nonneg hM hD.le, ?_⟩
    filter_upwards [hs.abs.continuousAt.eventually (gt_mem_nhds hsT),
      ht.abs.continuousAt.eventually (gt_mem_nhds htT),
      hβ.abs.continuousAt.eventually (gt_mem_nhds hβB),
      hy.abs.continuousAt.eventually (gt_mem_nhds hyK),
      (ht.sub hs).continuousAt.eventually (lt_mem_nhds hgδ)] with q hsq htq hβq hyq hgq
    intro a
    have hfull : |F q a| ≤ M * D * Real.exp (-(b * a ^ 2)) :=
      (hbound q a).trans (by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
          (henv (s q) (t q) (β q) (y q) a (hgap q) (abs_le.mp hsq.le)
            (abs_le.mp htq.le) (abs_le.mp hβq.le) hyq.le hgq.le) hM)
    have hpoly : (1 : ℝ) ≤ 1 + |a| ^ (4 : ℝ) :=
      le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg a) (4 : ℝ))
    apply hfull.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM hD.le)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      hpoly (Real.exp_pos (-(b * a ^ 2))).le
  exact continuous_icm_integral_of_local_gaussian_envelope μ F hFm hFc hlocal

end GreensCDRP
end
