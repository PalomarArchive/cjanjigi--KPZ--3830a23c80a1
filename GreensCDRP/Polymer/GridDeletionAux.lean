module

public import GreensCDRP.Frozen.Polymer.P2PFiniteDimLaw
public import Mathlib.Order.Hom.Set
public import Mathlib.Order.Fin.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.WithDensity
import GreensCDRP.Convergence.PartitionKernel

/-! Coordinate and product-measure adapters for `eq:p2pdef`. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set
open scoped ENNReal

/-- An endpoint-preserving grid embedding omits exactly one interior coordinate,
as used when integrating `eq:p2pdef`. -/
theorem grid_embedding_eq_succAbove {k : ℕ}
    (ι : Fin (k + 2) ↪o Fin (k + 3)) (h0 : ι 0 = 0)
    (hlast : ι (Fin.last (k + 1)) = Fin.last (k + 2)) :
    ∃ p : Fin (k + 1), ι = (p.castSucc.succ).succAboveOrderEmb := by
  classical
  -- The complement of the image consists of one index.
  have hcard : (Finset.univ.image ι)ᶜ.card = 1 := by
    rw [Finset.card_compl, Finset.card_image_of_injective _ ι.injective]
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard
  have hrange : range ι = {r}ᶜ := by
    ext a
    have ha := congrArg (fun s : Finset (Fin (k + 3)) => a ∈ s) hr
    simpa only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton, mem_range, mem_compl_iff, mem_singleton_iff, not_not] using
        not_congr (Iff.of_eq ha)
  have hr0 : r ≠ 0 := by
    intro h
    have : 0 ∈ range ι := ⟨0, h0⟩
    simp only [hrange, h, mem_compl_iff, mem_singleton_iff, not_true_eq_false] at this
  have hrlast : r ≠ Fin.last (k + 2) := by
    intro h
    have : Fin.last (k + 2) ∈ range ι := ⟨Fin.last (k + 1), hlast⟩
    simp only [hrange, h, mem_compl_iff, mem_singleton_iff, not_true_eq_false] at this
  -- Removing an endpoint is excluded by the two pin conditions.
  have hrpos : 0 < r.val := Fin.pos_iff_ne_zero.mpr hr0
  have hrlt : r.val < k + 2 := Fin.lt_last_iff_ne_last.mpr hrlast
  let p : Fin (k + 1) := ⟨r.val - 1, by omega⟩
  have hp : p.castSucc.succ = r := by
    apply Fin.ext
    dsimp [p]
    omega
  refine ⟨p, OrderEmbedding.eq_of_range_eq ?_⟩
  rw [Fin.range_succAboveOrderEmb, hp, hrange]

/-- Deleting an interior coordinate commutes with the deterministic endpoint
padding in `eq:p2pdef`. -/
theorem grid_pad_removeNth {k : ℕ} (p : Fin (k + 1)) (y x : ℝ)
    (w : Fin (k + 1) → ℝ) :
    (Fin.cons y (Fin.snoc w x)) ∘ (p.castSucc.succ).succAbove =
      Fin.cons y (Fin.snoc (p.removeNth w) x) := by
  rw [Fin.cons_comp_succ_succAbove]
  congr 1
  ext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.removeNth_apply, Fin.succAbove_ne_last_last (Fin.castSucc_ne_last p),
      Fin.snoc_last]
  · simp only [Fin.removeNth_apply, Fin.castSucc_succAbove_castSucc, Fin.snoc_castSucc]

/-- Endpoint padding in `eq:p2pdef` is continuous. -/
theorem continuous_grid_pad {k : ℕ} (y x : ℝ) :
    Continuous (fun w : Fin k → ℝ => (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ)) := by
  exact Continuous.finCons (A := fun _ : Fin (k + 2) => ℝ) continuous_const
    (Continuous.finSnoc (A := fun _ : Fin (k + 1) => ℝ) continuous_id continuous_const)

/-- Green factors at fixed strictly ordered times are continuous in their
spatial coordinates, as required for the density in `eq:p2pdef`. -/
theorem continuous_grid_green {T : Type*} [TopologicalSpace T]
    (z : NormalizedGreenFunction) (β s t : ℝ) (h : s < t)
    (f g : T → ℝ) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => greenFunction z β s (f a) t (g a) h) := by
  simpa only [greenFunction, normalizedGreen, Function.comp_def] using
    (continuous_heat_mul_rnField_space z s t β h).comp (hg.prodMk hf)

/-- Split off one Lebesgue coordinate before integrating the two neighbouring
factors of `eq:p2pdef`. -/
theorem grid_lintegral_split {k : ℕ} (p : Fin (k + 1))
    (f : (Fin (k + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ w, f w) = ∫⁻ w : Fin k → ℝ, ∫⁻ a : ℝ, f (p.insertNth a w) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) p
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => ℝ) p).symm
  calc
    (∫⁻ w, f w) = ∫⁻ q : ℝ × (Fin k → ℝ), f (e.symm q) :=
      he.lintegral_map_equiv f e.symm
    _ = ∫⁻ w : Fin k → ℝ, ∫⁻ a : ℝ, f (p.insertNth a w) :=
      lintegral_prod_symm _ (hf.comp e.symm.measurable).aemeasurable

/-- The density of a coordinate marginal is the integral over the omitted
coordinate; this is the Tonelli step for `eq:p2pdef`. -/
theorem grid_map_withDensity_removeNth {k : ℕ} (p : Fin (k + 1))
    (f : (Fin (k + 1) → ℝ) → ℝ≥0∞) (g : (Fin k → ℝ) → ℝ≥0∞)
    (hf : Measurable f) (hfg : ∀ w, (∫⁻ a : ℝ, f (p.insertNth a w)) = g w) :
    ((volume : Measure (Fin (k + 1) → ℝ)).withDensity f).map p.removeNth =
      volume.withDensity g := by
  have hm : Measurable (p.removeNth : (Fin (k + 1) → ℝ) → (Fin k → ℝ)) :=
    measurable_pi_iff.mpr (fun _ => measurable_pi_apply _)
  ext s hs
  rw [Measure.map_apply hm hs, withDensity_apply _ (hs.preimage hm),
    withDensity_apply _ hs, ← lintegral_indicator (hs.preimage hm),
    grid_lintegral_split p _ (hf.indicator (hs.preimage hm)), ← lintegral_indicator hs]
  apply lintegral_congr
  intro w
  by_cases hw : w ∈ s
  · have hmem (a : ℝ) : (p.insertNth a w : Fin (k + 1) → ℝ) ∈
        (p.removeNth : (Fin (k + 1) → ℝ) → (Fin k → ℝ)) ⁻¹' s := by
      simpa only [mem_preimage, Fin.removeNth_insertNth] using hw
    simpa only [indicator_of_mem (hmem _), indicator_of_mem hw] using hfg w
  · have hmem (a : ℝ) : (p.insertNth a w : Fin (k + 1) → ℝ) ∉
        (p.removeNth : (Fin (k + 1) → ℝ) → (Fin k → ℝ)) ⁻¹' s := by
      simpa only [mem_preimage, Fin.removeNth_insertNth] using hw
    simp only [indicator_of_notMem (hmem _), indicator_of_notMem hw, lintegral_zero]

/-- Away from the removed coordinate, adjacent grid points remain adjacent
after the reindexing in `eq:p2pdef`. -/
theorem grid_succAbove_adjacent {k : ℕ} (p j : Fin (k + 1)) (hjp : j ≠ p) :
    (p.castSucc.succ).succAbove j.castSucc = (p.succ.succAbove j).castSucc ∧
    (p.castSucc.succ).succAbove j.succ = (p.succ.succAbove j).succ := by
  have h : p.castSucc.succAbove j = p.succ.succAbove j := by
    rcases lt_or_gt_of_ne hjp with hj | hj
    · rw [Fin.succAbove_castSucc_of_lt _ _ hj, Fin.succAbove_succ_of_le _ _ hj.le]
    · rw [Fin.succAbove_castSucc_of_le _ _ hj.le, Fin.succAbove_succ_of_lt _ _ hj]
  exact ⟨Fin.castSucc_succAbove_castSucc (i := p.succ) (j := j),
    (Fin.succ_succAbove_succ p.castSucc j).trans (congrArg Fin.succ h)⟩

/-- Isolate the two adjacent factors around the omitted point of
`eq:p2pdef`, leaving all other edge factors unchanged. -/
theorem grid_prod_split {k : ℕ} (p : Fin (k + 1))
    (f : Fin (k + 2) → ℝ≥0∞) (g : Fin (k + 1) → ℝ≥0∞)
    (hfg : ∀ j, j ≠ p → f (p.succ.succAbove j) = g j) :
    (∏ i, f i) = f p.castSucc * f p.succ * ∏ i : Fin k, g (p.succAbove i) := by
  rw [Fin.prod_univ_succAbove f p.succ, Fin.prod_univ_succAbove _ p,
    Fin.succAbove_succ_self]
  have hrest : (∏ i : Fin k, f (p.succ.succAbove (p.succAbove i))) =
      ∏ i : Fin k, g (p.succAbove i) :=
    Finset.prod_congr rfl (fun i _ => hfg _ (p.succAbove_ne i))
  rw [hrest]
  ac_rfl

end GreensCDRP

end
