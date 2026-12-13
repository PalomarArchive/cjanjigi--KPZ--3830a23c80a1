module

public import PathLaws.LastPassage.BrownianBridgeEdgeScaling
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.Topology.Metrizable.Urysohn

import Mathlib.Tactic

/-! The compact-open bridge edge change of variables in DOV `T:airy-line`. -/

@[expose] public section

open Filter MeasureTheory
open scoped Topology

namespace PathLaws.DL

/-- Auxiliary continuous extension of the DOV `T:airy-line` clock. -/
noncomputable def bridgeEdgeExtended (δ : ℝ) (f : C(ℝ, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun y => (1 + y * δ) * f (y / max (1 / 2) (1 + y * δ)), by
    have hd : ∀ y : ℝ, max (1 / 2 : ℝ) (1 + y * δ) ≠ 0 := by
      intro y
      have := le_max_left (1 / 2 : ℝ) (1 + y * δ)
      linarith
    exact (continuous_const.add (continuous_id.mul continuous_const)).mul
      (f.continuous.comp (continuous_id.div
        (continuous_const.max (continuous_const.add (continuous_id.mul continuous_const))) hd))⟩

/-- Joint continuity of the auxiliary DOV `T:airy-line` clock map. -/
theorem continuous_bridgeEdgeExtended :
    Continuous (fun p : C(ℝ, ℝ) × ℝ => bridgeEdgeExtended p.2 p.1) := by
  -- Joint evaluation and the positive cutoff give continuity before currying.
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (C(ℝ, ℝ) × ℝ) × ℝ =>
    (1 + p.2 * p.1.2) * p.1.1 (p.2 / max (1 / 2) (1 + p.2 * p.1.2)))
  have hd : ∀ p : (C(ℝ, ℝ) × ℝ) × ℝ,
      max (1 / 2 : ℝ) (1 + p.2 * p.1.2) ≠ 0 := by
    intro p
    have := le_max_left (1 / 2 : ℝ) (1 + p.2 * p.1.2)
    linarith
  have hc : Continuous (fun p : (C(ℝ, ℝ) × ℝ) × ℝ =>
      p.2 / max (1 / 2) (1 + p.2 * p.1.2)) := by
    fun_prop (disch := assumption)
  have he := continuous_eval.comp ((continuous_fst.fst).prodMk hc)
  fun_prop

/-- At zero the auxiliary DOV `T:airy-line` clock is the identity. -/
theorem bridgeEdgeExtended_zero (f : C(ℝ, ℝ)) : bridgeEdgeExtended 0 f = f := by
  -- The cutoff equals one at zero parameter.
  ext y
  norm_num [bridgeEdgeExtended, max_eq_right (show (2⁻¹ : ℝ) ≤ 1 by norm_num)]

/-- Coordinatewise auxiliary clock on a fixed finite block, from `continuous_bridgeEdgeExtended`. -/
noncomputable def bridgeEdgeExtendedBlock (k : ℕ)
    (p : (Fin k → C(ℝ, ℝ)) × ℝ) : Fin k → C(ℝ, ℝ) :=
  fun i => bridgeEdgeExtended p.2 (p.1 i)

/-- The finite-block auxiliary clock is jointly continuous, by `continuous_bridgeEdgeExtended`. -/
theorem continuous_bridgeEdgeExtendedBlock (k : ℕ) :
    Continuous (bridgeEdgeExtendedBlock k) := by
  -- Continuity in the product topology is coordinatewise.
  apply continuous_pi
  intro i
  change Continuous (fun p : (Fin k → C(ℝ, ℝ)) × ℝ => bridgeEdgeExtended p.2 (p.1 i))
  have hp : Continuous (fun p : (Fin k → C(ℝ, ℝ)) × ℝ => (p.1 i, p.2)) :=
    ((continuous_apply i).comp continuous_fst).prodMk continuous_snd
  exact continuous_bridgeEdgeExtended.comp hp


/-- On compact sets the auxiliary clock agrees eventually with the literal
DOV `T:airy-line` clock, by `bridge_edge_locally_uniform`. -/
theorem bridgeEdgeExtended_agrees_on_compact (K : Set ℝ) (hK : IsCompact K) :
    ∀ᶠ m : ℕ in atTop, ∀ (y : ℝ), y ∈ K → ∀ f : C(ℝ, ℝ),
      bridgeEdgeExtended ((m + 1 : ℝ) ^ (-(1 / 3 : ℝ))) f y =
        (1 + y * (m + 1 : ℝ) ^ (-(1 / 3 : ℝ))) *
          f (y / (1 + y * (m + 1 : ℝ) ^ (-(1 / 3 : ℝ)))) := by
  -- Local uniform convergence puts the denominator above the cutoff.
  have hu := (tendstoLocallyUniformly_iff_forall_isCompact.mp
    bridge_edge_locally_uniform.1) K hK
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu (1 / 2) (by norm_num)] with m hm y hy f
  have hd := hm y hy
  have hden : (1 / 2 : ℝ) ≤ 1 + y * (m + 1 : ℝ) ^ (-(1 / 3 : ℝ)) := by
    rw [Real.dist_eq] at hd
    have := abs_lt.mp hd
    linarith
  simp only [bridgeEdgeExtended, ContinuousMap.coe_mk, max_eq_right hden]

/-- The auxiliary DOV `T:airy-line` finite-block clock preserves weak convergence,
by continuous products of laws and the continuous mapping theorem. -/
theorem bridgeEdgeExtendedBlock_tendsto (k : ℕ)
    (μ : ℕ → ProbabilityMeasure (Fin k → C(ℝ, ℝ)))
    (ν : ProbabilityMeasure (Fin k → C(ℝ, ℝ)))
    (δ : ℕ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hμ : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun n => ((μ n).prod (diracProba (δ n))).map
      (bridgeEdgeExtendedBlock k)) atTop (𝓝 ν) := by
  -- The profile laws and deterministic clocks converge jointly.
  have hpair : Tendsto (fun n => (μ n, diracProba (δ n))) atTop
      (𝓝 (ν, diracProba (0 : ℝ))) := by
    rw [nhds_prod_eq]
    exact hμ.prodMk (continuous_diracProba.continuousAt.tendsto.comp hδ)
  have hp : Tendsto (fun n => (μ n).prod (diracProba (δ n))) atTop
      (𝓝 (ν.prod (diracProba 0))) := by
    exact (show Continuous (fun p : ProbabilityMeasure (Fin k → C(ℝ, ℝ)) ×
      ProbabilityMeasure ℝ => p.1.prod p.2) from ProbabilityMeasure.continuous_prod).tendsto _ |>.comp hpair
  -- Mapping by the common continuous clock gives the same limit at zero.
  have hm := (ProbabilityMeasure.continuous_map (continuous_bridgeEdgeExtendedBlock k)).continuousAt.tendsto.comp hp
  convert hm using 1
  · rfl
  apply congrArg nhds
  apply Subtype.ext
  change (ν : Measure (Fin k → C(ℝ, ℝ))) = Measure.map _ ((ν : Measure (Fin k → C(ℝ, ℝ))).prod (Measure.dirac 0))
  rw [Measure.prod_dirac, Measure.map_map (continuous_bridgeEdgeExtendedBlock k).measurable measurable_prodMk_right]
  have hid : (fun x => bridgeEdgeExtendedBlock k (x, 0)) = id := by
    funext x i
    exact bridgeEdgeExtended_zero (x i)
  change (ν : Measure (Fin k → C(ℝ, ℝ))) = Measure.map (fun x => bridgeEdgeExtendedBlock k (x, 0)) ν
  rw [hid, Measure.map_id]

/-- The DOV `T:airy-line` edge powers give the deterministic clock limit. -/
theorem bridgeEdgeExtendedBlock_edge_tendsto (k : ℕ)
    (μ : ℕ → ProbabilityMeasure (Fin k → C(ℝ, ℝ)))
    (ν : ProbabilityMeasure (Fin k → C(ℝ, ℝ)))
    (hμ : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun m => ((μ m).prod
      (diracProba ((m + 1 : ℝ) ^ (-(1 / 3 : ℝ))))).map
      (bridgeEdgeExtendedBlock k)) atTop (𝓝 ν) := by
  -- The negative power of the row count vanishes.
  have hn : Tendsto (fun m : ℕ => (m + 1 : ℝ)) atTop atTop :=
    Filter.tendsto_atTop_mono (fun m => by norm_num) tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun m : ℕ => (m + 1 : ℝ) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp hn
  -- Apply the joint product law transfer at this clock.
  exact bridgeEdgeExtendedBlock_tendsto k μ ν _ hp hμ

/-- The auxiliary map agrees on every compact window with the literal bridge
to motion rescaling, by `bridge_edge_scaling_explicit` and the compact cutoff agreement. -/
theorem bridgeEdgeExtended_matches_bridge_on_compact (K : Set ℝ) (hK : IsCompact K) :
    ∀ᶠ m : ℕ in atTop, ∀ y ∈ K,
      ∀ (p : C(Set.Icc (0 : ℝ) 1, ℝ)) (f : C(ℝ, ℝ))
        (hy : 0 ≤ rescaledMelonTime ⟨m + 1, by omega⟩ y),
      f (y / (1 + y * (m + 1 : ℝ) ^ (-(1 / 3 : ℝ)))) =
        2 * rescaledMelonScale ⟨m + 1, by omega⟩ *
          (p (bridgeMotionTime (show (0 : ℝ) < 1 by norm_num)
            ⟨rescaledMelonTime ⟨m + 1, by omega⟩ y, hy⟩) - Real.sqrt (m + 1 : ℝ)) →
      bridgeEdgeExtended ((m + 1 : ℝ) ^ (-(1 / 3 : ℝ))) f y =
        rescaledMelonScale ⟨m + 1, by omega⟩ *
          (bridgeToMotion (show (0 : ℝ) < 1 by norm_num) p
            ⟨rescaledMelonTime ⟨m + 1, by omega⟩ y, hy⟩ -
              2 * Real.sqrt (m + 1 : ℝ) -
              2 * y * rescaledMelonScale ⟨m + 1, by omega⟩) := by
  -- The cutoff agrees with the literal clock on this window.
  filter_upwards [bridgeEdgeExtended_agrees_on_compact K hK] with m hm y hyK p f hy hf
  have hscale := bridge_edge_scaling_explicit ⟨m + 1, by omega⟩ y hy p
  simp only [← bridge_edge_clock ⟨m + 1, by omega⟩ y hy] at hscale
  have hcut := hm y hyK f
  simpa only [Nat.cast_add, Nat.cast_one] using hcut.trans (by
    rw [hf]
    simpa only [PNat.mk_coe, Nat.cast_add, Nat.cast_one] using hscale.symm)

/-- The transformed profile laws converge under the DOV `T:airy-line` edge
clock, by `bridgeEdgeExtendedBlock_edge_tendsto`. -/
theorem bridgeEdgeExtendedBlock_mapped_edge_tendsto (k : ℕ)
    (μ : ℕ → ProbabilityMeasure (Fin k → C(ℝ, ℝ)))
    (ν : ProbabilityMeasure (Fin k → C(ℝ, ℝ)))
    (hμ : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun m => (μ m).map (fun x => bridgeEdgeExtendedBlock k
      (x, (m + 1 : ℝ) ^ (-(1 / 3 : ℝ))))) atTop (𝓝 ν) := by
  -- A product with a Dirac law is the law of pairing with a constant.
  have heq : ∀ m : ℕ, ((μ m).prod
      (diracProba ((m + 1 : ℝ) ^ (-(1 / 3 : ℝ))))).map
      (bridgeEdgeExtendedBlock k) = (μ m).map (fun x => bridgeEdgeExtendedBlock k
        (x, (m + 1 : ℝ) ^ (-(1 / 3 : ℝ)))) := by
    intro m
    apply Subtype.ext
    change Measure.map (bridgeEdgeExtendedBlock k)
      ((μ m : Measure (Fin k → C(ℝ, ℝ))).prod (Measure.dirac _)) = _
    rw [Measure.prod_dirac, Measure.map_map (continuous_bridgeEdgeExtendedBlock k).measurable
      measurable_prodMk_right]
    rfl
  -- Replace the product-law expression in the established convergence.
  simpa only [heq] using bridgeEdgeExtendedBlock_edge_tendsto k μ ν hμ

/-- The common DOV `T:airy-line` clock identifies all lines of a finite block
on each compact window, using `bridgeEdgeExtended_matches_bridge_on_compact`
and `bridge_edge_guard_on_compact`. -/
theorem bridgeEdgeExtendedBlock_matches_bridge_on_compact (k : ℕ)
    (K : Set ℝ) (hK : IsCompact K) :
    ∀ᶠ m : ℕ in atTop, ∀ y ∈ K,
      0 ≤ rescaledMelonTime ⟨m + 1, by omega⟩ y ∧
      ∀ (p : Fin k → C(Set.Icc (0 : ℝ) 1, ℝ)) (f : Fin k → C(ℝ, ℝ))
        (hy : 0 ≤ rescaledMelonTime ⟨m + 1, by omega⟩ y),
      (∀ i, f i (y / (1 + y * (m + 1 : ℝ) ^ (-(1 / 3 : ℝ)))) =
        2 * rescaledMelonScale ⟨m + 1, by omega⟩ *
          (p i (bridgeMotionTime (show (0 : ℝ) < 1 by norm_num)
            ⟨rescaledMelonTime ⟨m + 1, by omega⟩ y, hy⟩) - Real.sqrt (m + 1 : ℝ))) →
      ∀ i, bridgeEdgeExtendedBlock k (f, (m + 1 : ℝ) ^ (-(1 / 3 : ℝ))) i y =
        rescaledMelonScale ⟨m + 1, by omega⟩ *
          (bridgeToMotion (show (0 : ℝ) < 1 by norm_num) (p i)
            ⟨rescaledMelonTime ⟨m + 1, by omega⟩ y, hy⟩ -
              2 * Real.sqrt (m + 1 : ℝ) -
              2 * y * rescaledMelonScale ⟨m + 1, by omega⟩) := by
  -- The same compact guard and scalar identity apply to every coordinate.
  filter_upwards [bridge_edge_guard_on_compact K hK,
    bridgeEdgeExtended_matches_bridge_on_compact K hK] with m hg hs y hyK
  refine ⟨(hg y hyK).1, ?_⟩
  intro p f hy hf i
  exact hs y hyK (p i) (f i) hy (hf i)

end PathLaws.DL
