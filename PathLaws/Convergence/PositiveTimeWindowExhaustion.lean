module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace

@[expose] public section

open Filter Set
open scoped Topology

namespace PathLaws

/-- Clamp-removal step for `ocy_first_curve_dominates_free_bridge` (CH exterior,
`NeilGibbsprop`): continuous maps agreeing on expanding positive-time windows
converge uniformly on compact sets. -/
theorem tendsto_continuousMap_of_eqOn_positive_windows
    {X : Type*} [TopologicalSpace X] (time : X → ℝ) (htime : Continuous time)
    (hpos : ∀ x, 0 < time x) (δ H : ℕ → ℝ)
    (hδ : Tendsto δ atTop (𝓝 0)) (hH : Tendsto H atTop atTop)
    (f : ℕ → C(X, ℝ)) (g : C(X, ℝ))
    (hfg : ∀ n x, time x ∈ Icc (δ n) (H n) → f n x = g x) :
    Tendsto f atTop (𝓝 g) := by
  -- The continuous-map criterion reduces convergence to each compact set.
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_cases hempty : K = ∅
  · subst K
    -- Uniform convergence is vacuous because the compact set has no points.
    exact Filter.Eventually.of_forall fun _ x hx => hx.elim
  · have himage : IsCompact (time '' K) := hK.image htime
    have hKi : (time '' K).Nonempty := by
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hempty
      exact ⟨time x, x, hx, rfl⟩
    -- Compactness of the time image supplies a positive minimum and a finite upper bound.
    obtain ⟨a, ha, hleast⟩ := himage.exists_isLeast hKi
    obtain ⟨b, hb⟩ := himage.bddAbove
    have ha_pos : 0 < a := by
      obtain ⟨x, hx, hxa⟩ := ha
      rw [← hxa]
      exact hpos x
    -- Eventually the window endpoints lie beyond these compact time bounds.
    have hδev : ∀ᶠ n in atTop, δ n < a := hδ.eventually (Iio_mem_nhds ha_pos)
    have hHev : ∀ᶠ n in atTop, b < H n := hH.eventually (eventually_gt_atTop b)
    filter_upwards [hδev, hHev] with n hnδ hnH
    intro x hx
    have htimeK : time x ∈ time '' K := ⟨x, hx, rfl⟩
    have hlow : a ≤ time x := hleast htimeK
    have hhigh : time x ≤ b := hb htimeK
    have hwindow : time x ∈ Icc (δ n) (H n) := ⟨hnδ.le.trans hlow, hhigh.trans hnH.le⟩
    -- Agreement on the window makes the uniform distance exactly zero.
    simpa [hfg n x hwindow] using hε

end PathLaws
