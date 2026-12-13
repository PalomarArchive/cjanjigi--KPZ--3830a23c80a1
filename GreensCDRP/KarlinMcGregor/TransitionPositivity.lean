module

public import GreensCDRP.Frozen.KMG.KmgForwardDeterminant
public import GreensCDRP.Frozen.KMG.KmgBackwardDeterminant
public import GreensCDRP.Frozen.KMG.HasStrictlyTotallyPositiveGreenFunction
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
import GreensCDRP.KarlinMcGregor.BoundaryDomains
import GreensCDRP.KarlinMcGregor.DeterminantFactors
import GreensCDRP.KarlinMcGregor.StrictGreen

/-! Strict transition determinant positivity in `prop:KMG`(ii). -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal
universe u

/-- The positive boundary factors in `eq:detid` transfer strict Green positivity
to both transition determinants of `prop:KMG`(ii). -/
theorem kmg_transition_pos_ae
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ), 0 < n → ∀ (s t : ℝ), s < t →
      ∀ (r : ℝ) (hr : r ∈ Ioo s t) (β : ℝ)
        (x y w : Fin n → ℝ),
      x ∈ weylChamber n → y ∈ weylChamber n → w ∈ weylChamber n →
      ∀ μ ζ : ↥icm,
      ∃ (hf : HasFinitePositiveForwardBoundaryValues (Z ω) β s r t hr.1 hr.2 ζ)
        (hb : HasFinitePositiveBackwardBoundaryValues (Z ω) β s r t hr.1 hr.2 μ),
        0 < kmgForwardDeterminant (Z ω) β s r t hr.1 hr.2 ζ hf y w ∧
        0 < kmgBackwardDeterminant (Z ω) β s r t hr.1 hr.2 μ hb x w := by
  -- Intersect the domain and strict Green positivity events before choosing parameters.
  filter_upwards [kmg_domains_ae Ω P W hW Z hZ,
    strict_total_positivity_of_kmg_halves_ae Ω P W hW Z hZ] with ω hdom hgreen
  intro n hn s t _hst r hr β x y w hx hy hw μ ζ
  obtain ⟨hf, hb⟩ := hdom β s r t hr.1 hr.2 μ ζ
  refine ⟨hf, hb, ?_, ?_⟩
  · -- The forward numerator and denominator are finite positive boundary values.
    rw [kmg_forward_det_factor (Z ω) β s r t hr.1 hr.2 ζ hf y w]
    have hnum : 0 < ∏ j, (terminalSuperposition (Z ω) β r t (w j) hr.2 ζ.1).toReal :=
      Finset.prod_pos fun j _ => ENNReal.toReal_pos (ne_of_gt (hf.1 (w j)).1)
        (ne_of_lt (hf.1 (w j)).2)
    have hden : 0 < ∏ i, (terminalSuperposition (Z ω) β s t (y i)
        (hr.1.trans hr.2) ζ.1).toReal :=
      Finset.prod_pos fun i _ => ENNReal.toReal_pos (ne_of_gt (hf.2 (y i)).1)
        (ne_of_lt (hf.2 (y i)).2)
    exact mul_pos (div_pos hnum hden) (hgreen n hn s r hr.1 β w y hw hy)
  · -- The backward factors use the row orientation of the Green determinant.
    rw [kmg_backward_det_factor (Z ω) β s r t hr.1 hr.2 μ hb x w]
    have hnum : 0 < ∏ j, (superposition (Z ω) β s r (w j) hr.1 μ.1).toReal :=
      Finset.prod_pos fun j _ => ENNReal.toReal_pos (ne_of_gt (hb.1 (w j)).1)
        (ne_of_lt (hb.1 (w j)).2)
    have hden : 0 < ∏ i, (superposition (Z ω) β s t (x i)
        (hr.1.trans hr.2) μ.1).toReal :=
      Finset.prod_pos fun i _ => ENNReal.toReal_pos (ne_of_gt (hb.2 (x i)).1)
        (ne_of_lt (hb.2 (x i)).2)
    exact mul_pos (div_pos hnum hden) (hgreen n hn r t hr.2 β x w hx hw)

end GreensCDRP

end
