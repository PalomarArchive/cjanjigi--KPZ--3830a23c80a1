module

public import GreensCDRP.Frozen.Assumptions.ICMDistanceFamily
public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib
import GreensCDRP.Analysis.WeightedSeries
import GreensCDRP.Topology.MetricOfDist
import GreensCDRP.MeasureTheory.GaussianWeight
import GreensCDRP.Topology.ICM.Basic
import GreensCDRP.Topology.ICM.TestFamily

/-!
# The ICM distance

Helper item Q09 of the Run 028 ICM/CICM blueprint (revision 2, module F). Metric axioms for
`icmDistanceFamily φ` (separation uses D10 through `IsICMTestFamily.measure_eq`), the metric
structure, the passage between the distance and its coordinates, continuity of `d(ζ, ·)` in the
coordinate topology, the comparison `icmTopology ≤` coordinate topology, and the local mass bound.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology

/-- `eq:ICMm`, `lem:ICM`: the ICM distance is nonnegative. -/
theorem icmDistanceFamily_nonneg (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ})
    (ζ η : ↥(icm ∪ {0})) : 0 ≤ icmDistanceFamily φ ζ η := by
  exact add_nonneg (tsum_two_zpow_mul_min_one_nonneg (fun _ => abs_nonneg _)) (tsum_two_zpow_mul_min_one_nonneg (fun _ => abs_nonneg _))

/-- `eq:ICMm`, `lem:ICM`: the ICM distance vanishes on the diagonal. -/
theorem icmDistanceFamily_self (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ})
    (ζ : ↥(icm ∪ {0})) : icmDistanceFamily φ ζ ζ = 0 := by
  simp [icmDistanceFamily]

/-- `eq:ICMm`, `lem:ICM`: the ICM distance is symmetric. -/
theorem icmDistanceFamily_comm (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ})
    (ζ η : ↥(icm ∪ {0})) : icmDistanceFamily φ ζ η = icmDistanceFamily φ η ζ := by
  simp only [icmDistanceFamily, abs_sub_comm]

/-- `eq:ICMm`, `lem:ICM`: the ICM distance satisfies the triangle inequality. -/
theorem icmDistanceFamily_triangle (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ})
    (ζ η ξ : ↥(icm ∪ {0})) :
    icmDistanceFamily φ ζ ξ ≤ icmDistanceFamily φ ζ η + icmDistanceFamily φ η ξ := by
  unfold icmDistanceFamily
  -- Apply the shared series estimate to the test and Gaussian coordinates.
  have ht (u v w : ℕ → ℝ) := tsum_two_zpow_mul_min_one_triangle
    (fun j => abs_nonneg (u j - w j)) (fun j => abs_nonneg (u j - v j))
    (fun j => abs_nonneg (v j - w j)) (fun j => abs_sub_le (u j) (v j) (w j))
  have h1 := ht (fun j => ∫ x, φ.1 j x ∂ζ.1) (fun j => ∫ x, φ.1 j x ∂η.1) (fun j => ∫ x, φ.1 j x ∂ξ.1)
  have h2 := ht (fun m => ∫ y, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂ζ.1)
    (fun m => ∫ y, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂η.1)
    (fun m => ∫ y, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂ξ.1)
  linarith

/-- `eq:ICMm`, `lem:ICM`: each test-family term is bounded by the distance. -/
theorem icm_test_term_le (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ})
    (ζ η : ↥(icm ∪ {0})) (j : ℕ) :
    (2 : ℝ) ^ (-(j + 1 : ℤ)) * min 1 |(∫ x, φ.1 j x ∂ζ.1) - ∫ x, φ.1 j x ∂η.1| ≤
      icmDistanceFamily φ ζ η := by
  unfold icmDistanceFamily
  exact (term_le_tsum_two_zpow_mul_min_one (t := fun i => |(∫ x, φ.1 i x ∂ζ.1) - ∫ x, φ.1 i x ∂η.1|) (fun _ => abs_nonneg _) j).trans
    (le_add_of_nonneg_right (tsum_two_zpow_mul_min_one_nonneg (fun _ => abs_nonneg _)))

/-- `eq:ICMm`, `lem:ICM`: each Gaussian term is bounded by the distance. -/
theorem icm_gauss_term_le (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ})
    (ζ η : ↥(icm ∪ {0})) (m : ℕ) :
    (2 : ℝ) ^ (-(m + 1 : ℤ)) *
        min 1 |(∫ y, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂ζ.1) -
          ∫ y, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂η.1| ≤
      icmDistanceFamily φ ζ η := by
  unfold icmDistanceFamily
  exact (term_le_tsum_two_zpow_mul_min_one (t := fun i => |(∫ y, Real.exp (-((1 / (i + 1 : ℝ)) * y ^ 2)) ∂ζ.1) - ∫ y, Real.exp (-((1 / (i + 1 : ℝ)) * y ^ 2)) ∂η.1|) (fun _ => abs_nonneg _) m).trans
    (le_add_of_nonneg_left (tsum_two_zpow_mul_min_one_nonneg (fun _ => abs_nonneg _)))

/-- `eq:ICMm`, `lem:ICM` (D10): the ICM distance separates points of `icm ∪ {0}`. -/
theorem eq_of_icmDistanceFamily_eq_zero (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ})
    {ζ η : ↥(icm ∪ {0})} (h : icmDistanceFamily φ ζ η = 0) : ζ = η := by
  apply Subtype.ext
  apply φ.2.measure_eq (isFiniteMeasureOnCompacts_of_mem_icm_union_zero ζ.2)
    (isFiniteMeasureOnCompacts_of_mem_icm_union_zero η.2)
  intro j
  have ht := icm_test_term_le φ ζ η j
  rw [h] at ht
  have hm : min 1 |(∫ x, φ.1 j x ∂ζ.1) - ∫ x, φ.1 j x ∂η.1| ≤ 0 :=
    by nlinarith [two_zpow_neg_succ_pos j]
  have hz : |(∫ x, φ.1 j x ∂ζ.1) - ∫ x, φ.1 j x ∂η.1| = 0 := by
    rcases le_total 1 |(∫ x, φ.1 j x ∂ζ.1) - ∫ x, φ.1 j x ∂η.1| with hh | hh
    · rw [min_eq_left hh] at hm; linarith
    · rw [min_eq_right hh] at hm; exact le_antisymm hm (abs_nonneg _)
  exact sub_eq_zero.1 (abs_eq_zero.1 hz)

/-- `eq:ICMm`, `lem:ICM`: the ICM distance is the distance of a metric structure on `icm ∪ {0}`. -/
theorem exists_icmMetric (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ}) :
    ∃ M : MetricSpace ↥(icm ∪ {0}),
      ∀ ζ η, @dist _ M.toDist ζ η = icmDistanceFamily φ ζ η := by
  exact exists_metricSpace_of_dist (icmDistanceFamily φ) (icmDistanceFamily_self φ)
    (icmDistanceFamily_comm φ) (icmDistanceFamily_triangle φ)
    (fun _ _ h => eq_of_icmDistanceFamily_eq_zero φ h)

/-- `eq:ICMm`, `lem:ICM`: convergence of every coordinate gives convergence in the ICM distance. -/
theorem tendsto_icmDistanceFamily_of_coord (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ})
    {ζ : ℕ → ↥(icm ∪ {0})} {ζ₀ : ↥(icm ∪ {0})}
    (hC : ∀ j, Tendsto (fun n => ∫ x, φ.1 j x ∂(ζ n).1) atTop (𝓝 (∫ x, φ.1 j x ∂ζ₀.1)))
    (hG : ∀ m : ℕ, Tendsto (fun n => ∫ y, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂(ζ n).1)
      atTop (𝓝 (∫ y, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂ζ₀.1))) :
    Tendsto (fun n => icmDistanceFamily φ (ζ n) ζ₀) atTop (𝓝 0) := by
  have hz (u : ℕ → ℝ) (L : ℝ) (hu : Tendsto u atTop (𝓝 L)) :
      Tendsto (fun n => |u n - L|) atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hu.sub (tendsto_const_nhds (x := L))).abs
  have hct := tendsto_tsum_two_zpow_mul_min_one
    (fun n j => abs_nonneg ((∫ x, φ.1 j x ∂(ζ n).1) - ∫ x, φ.1 j x ∂ζ₀.1))
    (fun j => hz _ _ (hC j))
  have hgt := tendsto_tsum_two_zpow_mul_min_one
    (fun n (m : ℕ) => abs_nonneg
      ((∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂(ζ n).1) -
        ∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂ζ₀.1))
    (fun m => hz _ _ (hG m))
  simpa only [icmDistanceFamily, add_zero] using hct.add hgt


/-- `eq:ICMm`, `lem:ICM`: convergence in the ICM distance gives convergence of every coordinate. -/
theorem icm_coord_tendsto_of_dist (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ})
    {ζ : ℕ → ↥(icm ∪ {0})} {ζ₀ : ↥(icm ∪ {0})}
    (hd : Tendsto (fun n => icmDistanceFamily φ (ζ n) ζ₀) atTop (𝓝 0)) :
    (∀ j, Tendsto (fun n => ∫ x, φ.1 j x ∂(ζ n).1) atTop (𝓝 (∫ x, φ.1 j x ∂ζ₀.1))) ∧
      ∀ m : ℕ, Tendsto (fun n => ∫ y, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂(ζ n).1)
        atTop (𝓝 (∫ y, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂ζ₀.1)) := by
  constructor
  · intro j
    apply tendsto_iff_dist_tendsto_zero.2
    simp only [Real.dist_eq]
    exact tendsto_zero_of_mul_min_one_le (two_zpow_neg_succ_pos j) (fun _ => abs_nonneg _)
      hd (fun n => icm_test_term_le φ (ζ n) ζ₀ j)
  · intro m
    apply tendsto_iff_dist_tendsto_zero.2
    simp only [Real.dist_eq]
    exact tendsto_zero_of_mul_min_one_le (two_zpow_neg_succ_pos m) (fun _ => abs_nonneg _)
      hd (fun n => icm_gauss_term_le φ (ζ n) ζ₀ m)

/-- `eq:ICMm`, `lem:ICM`: a Cauchy sequence for the ICM distance has Cauchy coordinates. -/
theorem icm_coord_cauchySeq (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ})
    {ζ : ℕ → ↥(icm ∪ {0})}
    (hd : ∀ ε > 0, ∃ N, ∀ p ≥ N, ∀ q ≥ N, icmDistanceFamily φ (ζ p) (ζ q) < ε) :
    (∀ j, CauchySeq fun n => ∫ x, φ.1 j x ∂(ζ n).1) ∧
      ∀ m : ℕ, CauchySeq fun n => ∫ y, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂(ζ n).1 :=
  by
  exact ⟨fun j => cauchySeq_of_mul_min_one_abs_le (two_zpow_neg_succ_pos j) hd
    (fun p q => icm_test_term_le φ (ζ p) (ζ q) j),
    fun m => cauchySeq_of_mul_min_one_abs_le (two_zpow_neg_succ_pos m) hd
    (fun p q => icm_gauss_term_le φ (ζ p) (ζ q) m)⟩

/-- `eq:ICMm`, `lem:ICM`: `d(ζ, ·)` is continuous for the topology induced by the countable coordinates. -/
theorem continuous_icmDistanceFamily_induced (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ})
    (ζ : ↥(icm ∪ {0})) :
    Continuous[TopologicalSpace.induced
        (fun η : ↥(icm ∪ {0}) => ((fun j : ℕ => ∫ x, φ.1 j x ∂η.1),
          (fun m : ℕ => ∫ y, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂η.1)))
        inferInstance, _]
      fun η => icmDistanceFamily φ ζ η := by
  have hF : Continuous fun p : (ℕ → ℝ) × (ℕ → ℝ) =>
      (∑' j : ℕ, (2 : ℝ) ^ (-(j + 1 : ℤ)) * min 1 |(∫ x : ℝ, φ.1 j x ∂ζ.1) - p.1 j|) +
      ∑' m : ℕ, (2 : ℝ) ^ (-(m + 1 : ℤ)) *
        min 1 |(∫ y : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂ζ.1) - p.2 m| :=
    (continuous_tsum_two_zpow_mul_min_one
        (fun j => (continuous_const.sub ((continuous_apply j).comp continuous_fst)).abs)
        (fun _ _ => abs_nonneg _)).add
      (continuous_tsum_two_zpow_mul_min_one
        (fun m => (continuous_const.sub ((continuous_apply m).comp continuous_snd)).abs)
        (fun _ _ => abs_nonneg _))
  let _ : TopologicalSpace ↥(icm ∪ {0}) := TopologicalSpace.induced
    (fun η : ↥(icm ∪ {0}) => ((fun j : ℕ => ∫ x, φ.1 j x ∂η.1),
      (fun m : ℕ => ∫ y, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂η.1))) inferInstance
  exact hF.comp (continuous_induced_dom (f := fun η : ↥(icm ∪ {0}) =>
    ((fun j : ℕ => ∫ x, φ.1 j x ∂η.1),
      (fun m : ℕ => ∫ y, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂η.1))))

/-- `eq:ICMm`, `lem:ICM`: `icmTopology` is finer than the topology induced by the countable coordinates. -/
theorem icmTopology_le_induced (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ}) :
    icmTopology ≤ TopologicalSpace.induced
        (fun η : ↥(icm ∪ {0}) => ((fun j : ℕ => ∫ x, φ.1 j x ∂η.1),
          (fun m : ℕ => ∫ y, Real.exp (-((1 / (m + 1 : ℝ)) * y ^ 2)) ∂η.1)))
        inferInstance := by
  let _ := icmTopology
  rw [← continuous_iff_le_induced]
  exact Continuous.prodMk
    (continuous_pi fun j => continuous_icm_test ⟨φ.1 j, (φ.2.1 j).1, (φ.2.1 j).2.2⟩)
    (continuous_pi fun m => continuous_icm_gauss ⟨1 / (m + 1 : ℝ), by positivity⟩)

/-- `eq:ICMm`, `lem:ICM`: a uniform bound on one positive-parameter Gaussian coordinate bounds all local masses.
(`0 < b` is necessary: at `b = 0` the integrand `1` need not be integrable.) -/
theorem icm_mass_bound {ζ : ℕ → ↥(icm ∪ {0})} {b A : ℝ} (hb : 0 < b)
    (hA : ∀ n, ∫ y, Real.exp (-(b * y ^ 2)) ∂(ζ n).1 ≤ A) (k : ℕ) :
    ∃ C : ℝ, ∀ n, (ζ n).1.real (Set.Icc (-(k : ℝ)) k) ≤ C := by
  refine ⟨Real.exp (b * (k : ℝ) ^ 2) * A, fun n => ?_⟩
  have := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (ζ n).2
  exact (measureReal_Icc_le_exp_mul_integral hb.le
    (integrable_exp_of_mem_icm_union_zero (ζ n).2 hb) k).trans
    (mul_le_mul_of_nonneg_left (hA n) (Real.exp_pos _).le)

end GreensCDRP

end
