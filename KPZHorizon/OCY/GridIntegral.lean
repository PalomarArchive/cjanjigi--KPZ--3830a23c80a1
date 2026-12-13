module

public import Mathlib.Topology.Instances.PNat
public import KPZHorizon.Frozen.OCY.GridIntegral.GridEndpointOffsetDef
public import KPZHorizon.Frozen.OCY.GridIntegral.GridDensity
public import PathLaws.Integration.FlooredSimplexLimit

@[expose] public section

namespace KPZHorizon

/-- H `lem:int_conv`: the level gap is nonnegative and its error from the
real endpoint gap lies strictly between minus one and one. -/
theorem grid_endpoint_offset_impl (s t : ℝ) (hst : s < t) (N : ℕ+) :
    0 ≤ gridLevelGap N s t ∧ -1 < gridEndpointOffset N s t ∧
      gridEndpointOffset N s t < 1 := by
  have hN : (0 : ℝ) < N := by positivity
  -- Monotonicity of the floor preserves the ordered endpoints.
  have hgap : 0 ≤ gridLevelGap N s t :=
    sub_nonneg.mpr (Int.floor_mono (mul_le_mul_of_nonneg_left hst.le hN.le))
  -- The two floor errors each belong to the unit interval.
  have hs := Int.floor_le ((N : ℝ) * s)
  have hs' := Int.lt_floor_add_one ((N : ℝ) * s)
  have ht := Int.floor_le ((N : ℝ) * t)
  have ht' := Int.lt_floor_add_one ((N : ℝ) * t)
  refine ⟨hgap, ?_, ?_⟩
  · unfold gridEndpointOffset PathLaws.FlooredSimplex.endpointOffset gridLevelGap
    push_cast
    linarith only [hs, ht']
  · unfold gridEndpointOffset PathLaws.FlooredSimplex.endpointOffset gridLevelGap
    push_cast
    linarith only [hs', ht]

/-- H `lem:int_conv`: the exact endpoint floor difference satisfies the
floored-simplex mass limit. -/
theorem grid_integral_tendsto_impl (k : ℕ) (_hk : 0 < k) (s t : ℝ) (hst : s < t) :
    (∀ N : ℕ+, MeasureTheory.Integrable (gridDensity k N s t) MeasureTheory.volume) ∧
      MeasureTheory.Integrable (PathLaws.FlooredSimplex.limitDensity k (t - s)) MeasureTheory.volume ∧
      Filter.Tendsto (fun N : ℕ+ => ∫ v, gridDensity k N s t v) Filter.atTop
        (nhds (∫ v, PathLaws.FlooredSimplex.limitDensity k (t - s) v)) := by
  have hm (N : ℕ+) : |PathLaws.FlooredSimplex.endpointOffset (t - s) N (gridLevelGap N s t)| ≤ 1 := by
    change |gridEndpointOffset N s t| ≤ 1
    obtain ⟨_, hlo, hhi⟩ := grid_endpoint_offset_impl s t hst N
    exact abs_le.mpr ⟨hlo.le, hhi.le⟩
  exact PathLaws.FlooredSimplex.floored_simplex_integral_tendsto_impl k (t - s)
    (sub_pos.mpr hst) (fun N => gridLevelGap N s t) hm

end KPZHorizon

end
