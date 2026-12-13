module

public import GreensCDRP.Polymer.OneSidedConditioningAux
public import GreensCDRP.Polymer.GridDeletionAux

/-! Endpoint-family Borel measurability from `eq:p2pdef`, used before the
continuity argument in `prop:polyexist(iv)`. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

/-- In `prop:polyexist(iii)`, the supplied pinned endpoint laws form a Borel
kernel: their finite-dimensional densities in `eq:p2pdef` give measurability
on coordinate cylinders, which generate the Borel path σ-algebra. -/
theorem measurable_p2pPolymer_endpoint_family
    (z : NormalizedGreenFunction) (β s t : ℝ) (h : s < t)
    (Q : ℝ → ℝ → PathLaw s t)
    (hQ : ∀ y x, IsP2PPolymer z β s y t x h (Q y x))
    (hpins : ∀ y x,
      (Q y x).toMeasure {X | X ⟨s, le_rfl, h.le⟩ = y} = 1 ∧
      (Q y x).toMeasure {X | X ⟨t, h.le, le_rfl⟩ = x} = 1) :
    ∀ A : Set (Path s t), MeasurableSet A →
      Measurable (fun p : ℝ × ℝ => (Q p.1 p.2).toMeasure A) := by
  -- Sort each cylinder's times, adjoin the endpoints, and use the generating π-system.
  have hfamily : Measurable (fun p : ℝ × ℝ => (Q p.1 p.2).toMeasure) := by
    apply measurable_path_law_of_sorted_grids h
    intro k τ hτ hs ht B hB
    have hleft : τ 0 = ⟨s, le_rfl, h.le⟩ := Subtype.ext hs
    have hright : τ (Fin.last (k + 1)) = ⟨t, h.le, le_rfl⟩ := Subtype.ext ht
    let pad (a : (ℝ × ℝ) × (Fin k → ℝ)) : Fin (k + 2) → ℝ :=
      pinnedCoordinates a.1.1 a.1.2 a.2
    let density (a : (ℝ × ℝ) × (Fin k → ℝ)) : ℝ≥0∞ :=
      ENNReal.ofReal ((∏ i : Fin (k + 1), greenFunction z β
        (τ i.castSucc).1 (pad a i.castSucc) (τ i.succ).1 (pad a i.succ)
        (hτ Fin.castSucc_lt_succ)) /
        greenFunction z β (τ 0).1 a.1.1 (τ (Fin.last (k + 1))).1 a.1.2
          (hτ Fin.last_pos))
    -- Padding and all Green factors are jointly measurable in endpoints and interior sites.
    have hpad : Continuous pad :=
      (continuous_fst.fst).finCons (A := fun _ : Fin (k + 2) => ℝ)
        (continuous_snd.finSnoc (A := fun _ => ℝ) continuous_fst.snd)
    have hnum : Continuous (fun a : (ℝ × ℝ) × (Fin k → ℝ) =>
        ∏ i : Fin (k + 1), greenFunction z β
          (τ i.castSucc).1 (pad a i.castSucc) (τ i.succ).1 (pad a i.succ)
          (hτ Fin.castSucc_lt_succ)) := by
      apply continuous_finsetProd
      intro i _
      exact continuous_grid_green z β _ _ _ _ _
        ((continuous_apply _).comp hpad) ((continuous_apply _).comp hpad)
    have hden : Continuous (fun a : (ℝ × ℝ) × (Fin k → ℝ) =>
        greenFunction z β (τ 0).1 a.1.1 (τ (Fin.last (k + 1))).1 a.1.2
          (hτ Fin.last_pos)) :=
      continuous_grid_green z β _ _ _ _ _ continuous_fst.fst continuous_fst.snd
    have hdensity : Measurable density := hnum.measurable.div hden.measurable |>.ennreal_ofReal
    have hindicator : Measurable (fun a => B.indicator (fun _ => (1 : ℝ≥0∞)) (pad a)) :=
      (measurable_const.indicator hB).comp hpad.measurable
    -- Tonelli gives measurable cylinder probabilities, with the moving endpoints in the test.
    have hprob := (hdensity.mul hindicator).lintegral_prod_right'
      (ν := (volume : Measure (Fin k → ℝ)))
    have hformula (p : ℝ × ℝ) :
        (Q p.1 p.2).toMeasure ((pathGrid τ) ⁻¹' B) =
          ∫⁻ w : Fin k → ℝ, density (p, w) *
            B.indicator (fun _ => (1 : ℝ≥0∞)) (pad (p, w)) := by
      obtain ⟨hden, hstep, hfull⟩ := pathMarginal_eq_fullGrid_local z β s p.1 t p.2 h
        (Q p.1 p.2) (hQ p.1 p.2) (hpins p.1 p.2) τ hτ hleft hright
      have hpadp : Measurable (fun w : Fin k → ℝ =>
          (Fin.cons p.1 (Fin.snoc w p.2) : Fin (k + 2) → ℝ)) :=
        measurable_pinnedCoordinates p.1 p.2
      have hgrid : Measurable (pathGrid τ) :=
        Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
      rw [← Measure.map_apply hgrid hB]
      change pathMarginal (Q p.1 p.2) τ B = _
      rw [hfull, Measure.map_apply hpadp hB, p2pFiniteDimLaw,
        withDensity_apply _ (hB.preimage hpadp)]
      rw [← lintegral_indicator (hB.preimage hpadp)]
      apply lintegral_congr
      intro w
      change ((fun w => pad (p, w)) ⁻¹' B).indicator (fun w => density (p, w)) w = _
      by_cases hw : pad (p, w) ∈ B
      · rw [indicator_of_mem (show w ∈ (fun w => pad (p, w)) ⁻¹' B from hw),
          indicator_of_mem hw, mul_one]
      · rw [indicator_of_notMem (show w ∉ (fun w => pad (p, w)) ⁻¹' B from hw),
          indicator_of_notMem hw, mul_zero]
    simpa only [hformula, Pi.mul_apply] using hprob
  intro A hA
  exact (Measure.measurable_coe hA).comp hfamily

end GreensCDRP

end
