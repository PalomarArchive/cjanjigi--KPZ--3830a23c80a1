module

public import GreensCDRP.Frozen.Assumptions.CICMDistance
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib
import GreensCDRP.Analysis.WeightedSeries
import GreensCDRP.Topology.MetricOfDist
import GreensCDRP.Topology.CICM.Basic

/-!
# The CICM distance

Helper item Q15b of the Run 028 ICM/CICM blueprint (revision 2, module H, second part). Metric
axioms for `cicmDistance`, the term bounds, separation, the metric structure, and convergence in
the distance from coordinate convergence.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology

private noncomputable abbrev rho (f g : ↥cicm) (m : ℕ) : ℝ :=
  sSup ((fun x : ℝ => |f.1 x - g.1 x| + |1 / f.1 x - 1 / g.1 x|) ''
    Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ))

private noncomputable abbrev integralCoord (f : ↥cicm) (m : ℕ) : ℝ :=
  ∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) * f.1 y

private noncomputable abbrev series (t : ℕ → ℝ) : ℝ :=
  ∑' m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ)) * min 1 (t m)

/-- `eq:CICMm`: the CICM distance is nonnegative. -/
theorem cicmDistance_nonneg (f g : ↥cicm) : 0 ≤ cicmDistance f g := by
  exact add_nonneg (tsum_two_zpow_mul_min_one_nonneg (cicmSup_nonneg f g))
    (tsum_two_zpow_mul_min_one_nonneg (fun m => abs_nonneg (integralCoord f m - integralCoord g m)))

/-- `eq:CICMm`: the CICM distance vanishes on the diagonal. -/
theorem cicmDistance_self (f : ↥cicm) : cicmDistance f f = 0 := by
  unfold cicmDistance
  simp_rw [cicmSup_self]
  simp only [sub_self, abs_zero, min_eq_right zero_le_one, mul_zero, tsum_zero, add_zero]

/-- `eq:CICMm`: the CICM distance is symmetric. -/
theorem cicmDistance_comm (f g : ↥cicm) : cicmDistance f g = cicmDistance g f := by
  unfold cicmDistance
  congr 1
  · apply tsum_congr
    intro m
    rw [cicmSup_comm f g m]
  · apply tsum_congr
    intro m
    rw [abs_sub_comm]

/-- `eq:CICMm`: the CICM distance satisfies the triangle inequality. -/
theorem cicmDistance_triangle (f g h : ↥cicm) :
    cicmDistance f h ≤ cicmDistance f g + cicmDistance g h := by
  -- Combine the window and Gaussian coordinate triangle bounds.
  have hρ := tsum_two_zpow_mul_min_one_triangle (cicmSup_nonneg f h) (cicmSup_nonneg f g)
    (cicmSup_nonneg g h) (cicmSup_triangle f g h)
  have hI := tsum_two_zpow_mul_min_one_triangle
    (fun m => abs_nonneg (integralCoord f m - integralCoord h m))
    (fun m => abs_nonneg (integralCoord f m - integralCoord g m))
    (fun m => abs_nonneg (integralCoord g m - integralCoord h m))
    (fun m => abs_sub_le (integralCoord f m) (integralCoord g m) (integralCoord h m))
  change series (rho f h) + series (fun m => |integralCoord f m - integralCoord h m|) ≤
    (series (rho f g) + series (fun m => |integralCoord f m - integralCoord g m|)) +
    (series (rho g h) + series (fun m => |integralCoord g m - integralCoord h m|))
  linarith only [hρ, hI]

/-- `eq:CICMm`: each window term is bounded by the distance. -/
theorem cicm_sup_term_le (f g : ↥cicm) (m : ℕ) :
    (2 : ℝ) ^ (-(m + 1 : ℤ)) *
        min 1 (sSup ((fun x : ℝ => |f.1 x - g.1 x| + |1 / f.1 x - 1 / g.1 x|) ''
          Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ))) ≤ cicmDistance f g := by
  exact (term_le_tsum_two_zpow_mul_min_one (cicmSup_nonneg f g) m).trans
    (le_add_of_nonneg_right (tsum_two_zpow_mul_min_one_nonneg
      (fun j => abs_nonneg (integralCoord f j - integralCoord g j))))

/-- `eq:CICMm`: each Gaussian term is bounded by the distance. -/
theorem cicm_gauss_term_le (f g : ↥cicm) (m : ℕ) :
    (2 : ℝ) ^ (-(m + 1 : ℤ)) *
        min 1 |(∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) * f.1 y) -
          (∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) * g.1 y)| ≤
      cicmDistance f g := by
  exact (term_le_tsum_two_zpow_mul_min_one
    (fun j => abs_nonneg (integralCoord f j - integralCoord g j)) m).trans
    (le_add_of_nonneg_left (tsum_two_zpow_mul_min_one_nonneg (cicmSup_nonneg f g)))

/-- `eq:CICMm`: the CICM distance separates points of `cicm`. -/
theorem eq_of_cicmDistance_eq_zero {f g : ↥cicm} (h : cicmDistance f g = 0) : f = g := by
  apply Subtype.ext
  funext x
  let m := ⌈|x|⌉₊
  have hx : x ∈ Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ) := by
    have hc : |x| ≤ (m : ℝ) := Nat.le_ceil _
    constructor <;> linarith [neg_abs_le x, le_abs_self x]
  have ht := cicm_sup_term_le f g m
  rw [h] at ht
  have hzero : min 1 (rho f g m) = 0 := by
    have hn := le_min zero_le_one (cicmSup_nonneg f g m)
    have hp := two_zpow_neg_succ_pos m
    change (2 : ℝ) ^ (-(m + 1 : ℤ)) * min 1 (rho f g m) ≤ 0 at ht
    nlinarith only [ht, hn, hp]
  have hr : rho f g m = 0 := by
    rcases le_total 1 (rho f g m) with hh | hh
    · rw [min_eq_left hh] at hzero
      norm_num at hzero
    · rwa [min_eq_right hh] at hzero
  have hv := abs_sub_add_abs_one_div_sub_le_cicmSup f g m hx
  change |f.1 x - g.1 x| + |1 / f.1 x - 1 / g.1 x| ≤ rho f g m at hv
  rw [hr] at hv
  have hz : |f.1 x - g.1 x| = 0 := by
    linarith only [hv, abs_nonneg (f.1 x - g.1 x), abs_nonneg (1 / f.1 x - 1 / g.1 x)]
  exact sub_eq_zero.mp (abs_eq_zero.mp hz)

/-- `eq:CICMm`: the CICM distance is the distance of a metric structure on `cicm`. -/
theorem exists_cicmMetric :
    ∃ M : MetricSpace ↥cicm, ∀ f g, @dist _ M.toDist f g = cicmDistance f g := by
  exact exists_metricSpace_of_dist cicmDistance cicmDistance_self cicmDistance_comm
    cicmDistance_triangle (fun _ _ h => eq_of_cicmDistance_eq_zero h)

/-- `eq:CICMm`: coordinate convergence gives convergence in the CICM distance. -/
theorem tendsto_cicmDistance_of_coord {f : ℕ → ↥cicm} {f₀ : ↥cicm}
    (hρ : ∀ m : ℕ, Tendsto (fun n =>
      sSup ((fun x : ℝ => |(f n).1 x - f₀.1 x| + |1 / (f n).1 x - 1 / f₀.1 x|) ''
        Set.Icc (-(m + 1 : ℝ)) (m + 1 : ℝ))) atTop (𝓝 0))
    (hI : ∀ m : ℕ, Tendsto (fun n => ∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) * (f n).1 y)
      atTop (𝓝 (∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) * f₀.1 y))) :
    Tendsto (fun n => cicmDistance (f n) f₀) atTop (𝓝 0) := by
  have h₁ := tendsto_tsum_two_zpow_mul_min_one
    (fun n m => cicmSup_nonneg (f n) f₀ m) hρ
  have h₂ := tendsto_tsum_two_zpow_mul_min_one
    (fun n m => abs_nonneg (integralCoord (f n) m - integralCoord f₀ m))
    (fun m => by
      have hi : Tendsto (fun n => integralCoord (f n) m - integralCoord f₀ m) atTop
          (𝓝 (integralCoord f₀ m - integralCoord f₀ m)) := (hI m).sub tendsto_const_nhds
      simpa only [sub_self, abs_zero] using hi.abs)
  unfold cicmDistance
  simpa only [add_zero] using h₁.add h₂

end GreensCDRP

end
