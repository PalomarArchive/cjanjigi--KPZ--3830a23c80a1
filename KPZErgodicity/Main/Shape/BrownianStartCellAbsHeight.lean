module

public import KPZErgodicity.Main.Shape.BrownianStartCellInverse
public import KPZErgodicity.Main.Shape.BrownianStartCellPositive

/-! The absolute logarithmic height bound on the Brownian-start unit cell (KE39). -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace KPZErgodicity

/-- The positive and negative Brownian-start cell bounds combine into one
measurable fourth-moment envelope for the absolute logarithmic height (KE39).
The two inputs are `brownian_start_cell_positive` and
`brownianStartCell_negative_height_memLp`. -/
theorem brownianStartCell_abs_height_memLp
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (lam : ℝ) (U : Ω × C(ℝ, ℝ) → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam 0 (U p)) :
    ∃ G : Ω × C(ℝ, ℝ) → ℝ, Measurable G ∧ (∀ p, 0 ≤ G p) ∧
      MemLp G 4 (P.prod BM) ∧
      ∀ᵐ p ∂P.prod BM, ∀ (t x : ℝ) (ht : 0 ≤ t), t ≤ 1 → |x| ≤ 1 →
        |Real.log (brownianStartValue 0 (U p) t ht x)| ≤ G p := by
  -- Convert the stated drifted Brownian law to the standard two-sided law.
  have hstd := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider BM id).2 hBM
  -- Apply both accepted cell estimates with precisely the same solution and inputs.
  obtain ⟨Gpos, hGposm, hGposp, hGposn, hGpos⟩ :=
    brownian_start_cell_positive P W hW Z hZ BM hstd lam U hU
  obtain ⟨Gneg, hGnegm, hGnegn, hGnegp, hGneg⟩ :=
    brownianStartCell_negative_height_memLp P W hW Z hZ BM hBM lam U hU
  let G : Ω × C(ℝ, ℝ) → ℝ := fun p => Gpos p + Gneg p
  have hGm : Measurable G := hGposm.add hGnegm
  have hGn (p : Ω × C(ℝ, ℝ)) : 0 ≤ G p := add_nonneg (hGposn p) (hGnegn p)
  -- The sum remains in fourth-moment space by closure of MemLp under addition.
  have hGp : MemLp G 4 (P.prod BM) := hGposp.add hGnegp
  refine ⟨G, hGm, hGn, hGp, ?_⟩
  -- Intersect the two uniform conull events, retaining all cell parameters.
  filter_upwards [hGpos, hGneg] with p hppos hpneg
  intro t x ht ht1 hx
  have hpos : max 0 (Real.log (brownianStartValue 0 (U p) t ht x)) ≤ Gpos p :=
    hppos t ht ht1 x hx
  have hneg : max 0 (-Real.log (brownianStartValue 0 (U p) t ht x)) ≤ Gneg p :=
    hpneg t x ht ht1 hx
  -- Rewrite the absolute value as the sum of its positive and negative parts.
  rw [← max_zero_add_max_neg_zero_eq_abs_self]
  exact add_le_add (by simpa [max_comm] using hpos) (by simpa [max_comm] using hneg)

end KPZErgodicity
