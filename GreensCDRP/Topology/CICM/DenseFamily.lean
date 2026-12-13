module

public import GreensCDRP.Frozen.Assumptions.CICMDistance
public import GreensCDRP.Frozen.Assumptions.ICMTestFamily
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib
import GreensCDRP.MeasureTheory.GaussianWeight
import GreensCDRP.Topology.CICM.Basic
import GreensCDRP.Topology.CICM.Complete
import GreensCDRP.Topology.CICM.Distance

/-!
# A countable dense family in CICM

For the CICM lemma following `lem:ICM`, add a positive rational multiple of `exp(-x²)`
to each member of the admissible compact-test family. Cut off a target function and
approximate it uniformly; positivity controls the reciprocals on each window, while
Gaussian integrability controls the tails.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology

/-- The CICM lemma following `lem:ICM`: adding a positive Gaussian to a nonnegative
compact test gives a strictly positive admissible density. -/
theorem add_gaussian_mem_cicm
    (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ}) (j : ℕ) (q : {q : ℚ // 0 < q}) :
    (fun x : ℝ => φ.1 j x + (q.1 : ℝ) * Real.exp (-(x ^ 2))) ∈ cicm := by
  have hq : 0 < (q.1 : ℝ) := by exact_mod_cast q.2
  have hc : Continuous fun x : ℝ => φ.1 j x + (q.1 : ℝ) * Real.exp (-(x ^ 2)) :=
    (φ.2.1 j).1.add (continuous_const.mul (Real.continuous_exp.comp (continuous_id.pow 2).neg))
  have hp (x : ℝ) : 0 < φ.1 j x + (q.1 : ℝ) * Real.exp (-(x ^ 2)) :=
    add_pos_of_nonneg_of_pos ((φ.2.1 j).2.1 x) (mul_pos hq (Real.exp_pos _))
  refine ⟨hc, hp, fun a ha => ?_⟩
  have hcompact : Integrable fun x : ℝ => Real.exp (-(a * x ^ 2)) * φ.1 j x :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)).neg).mul
      (φ.2.1 j).1).integrable_of_hasCompactSupport (φ.2.1 j).2.2.mul_left
  have hgauss : Integrable fun x : ℝ =>
      Real.exp (-(a * x ^ 2)) * Real.exp (-(x ^ 2)) := by
    convert integrable_exp_neg_mul_sq (show 0 < a + 1 by linarith) using 1
    funext x
    rw [← Real.exp_add]
    congr 1
    ring
  have hi : Integrable fun x : ℝ =>
      Real.exp (-(a * x ^ 2)) * (φ.1 j x + (q.1 : ℝ) * Real.exp (-(x ^ 2))) := by
    refine (hcompact.add (hgauss.const_mul (q.1 : ℝ))).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply]
    ring
  exact (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun x => mul_nonneg (Real.exp_pos _).le (hp x).le)).1 hi.2

/-- The CICM lemma following `lem:ICM`: the countable family `φ_j + q exp(-x²)`,
where `φ` is the supplied admissible compact-test family and `q` is positive rational. -/
noncomputable def cicmDenseFamily
    (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ}) (p : ℕ × {q : ℚ // 0 < q}) : ↥cicm :=
  ⟨fun x => φ.1 p.1 x + (p.2.1 : ℝ) * Real.exp (-(x ^ 2)), add_gaussian_mem_cicm φ p.1 p.2⟩

private theorem tendstoUniformlyOn_one_div_of_pos
    {g : ℕ → ↥cicm} {f : ↥cicm} {m : ℕ}
    (hu : TendstoUniformlyOn (fun n => (g n).1) f.1 atTop
      (Set.Icc (-(m + 1 : ℝ)) (m + 1))) :
    TendstoUniformlyOn (fun n x => 1 / (g n).1 x) (fun x => 1 / f.1 x) atTop
      (Set.Icc (-(m + 1 : ℝ)) (m + 1)) := by
  -- The target has a positive minimum on each compact window.
  obtain ⟨x₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.2 (neg_le_self (show 0 ≤ (m + 1 : ℝ) by positivity))) f.2.1.continuousOn
  let c := f.1 x₀
  have hc : 0 < c := f.2.2.1 x₀
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  have hδ : 0 < min (c / 2) (ε * (c / 2 * c)) := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hu _ hδ] with n hn
  intro x hx
  have hfx : c ≤ f.1 x := hmin hx
  have herr : |(g n).1 x - f.1 x| < min (c / 2) (ε * (c / 2 * c)) := by
    simpa only [Real.dist_eq, abs_sub_comm] using hn x hx
  have hgx : c / 2 ≤ (g n).1 x := by
    have := neg_le_abs ((g n).1 x - f.1 x)
    linarith only [herr.trans_le (min_le_left _ _), hfx, this]
  have hprod : c / 2 * c ≤ (g n).1 x * f.1 x :=
    mul_le_mul hgx hfx hc.le ((g n).2.2.1 x).le
  rw [Real.dist_eq, one_div, one_div,
    inv_sub_inv (f.2.2.1 x).ne' ((g n).2.2.1 x).ne',
    abs_div, abs_mul, abs_of_pos (f.2.2.1 x),
    abs_of_pos ((g n).2.2.1 x)]
  apply (div_lt_iff₀ (mul_pos (f.2.2.1 x) ((g n).2.2.1 x))).2
  exact (herr.trans_le (min_le_right _ _)).trans_le
    (mul_le_mul_of_nonneg_left (by simpa only [mul_comm] using hprod) hε.le)

private theorem exists_cicmDenseFamily_tendsto
    (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ}) (f : ↥cicm) :
    ∃ p : ℕ → ℕ × {q : ℚ // 0 < q},
      Tendsto (fun n => cicmDistance (cicmDenseFamily φ (p n)) f) atTop (𝓝 0) := by
  classical
  let χ : ℕ → ℝ → ℝ := fun n x => max 0 (min 1 ((n : ℝ) + 1 - |x|)) * f.1 x
  have hχc (n : ℕ) : Continuous (χ n) := (continuous_cutoff n).mul f.2.1
  have hχs (n : ℕ) : HasCompactSupport (χ n) := (hasCompactSupport_cutoff n).mul_right
  have hχ0 (n : ℕ) (x : ℝ) : 0 ≤ χ n x :=
    mul_nonneg (cutoff_nonneg _ _) (f.2.2.1 x).le
  -- Truncate the target, then use the supplied compact-test family in the uniform norm.
  have happ (n : ℕ) : ∃ j : ℕ, ∀ x, |φ.1 j x - χ n x| < 1 / (n + 1 : ℝ) := by
    obtain ⟨k, hk, hs⟩ := exists_nat_tsupport_subset_Icc (hχs n)
    obtain ⟨j, _, hj⟩ := φ.2.2 k hk (χ n) (hχc n) (hχ0 n) hs
      (1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨j, hj⟩
  choose j hj using happ
  let q : ℕ → {q : ℚ // 0 < q} := fun n => ⟨1 / (n + 1 : ℚ), by positivity⟩
  have hq (n : ℕ) : ((q n).1 : ℝ) = 1 / (n + 1 : ℝ) := by
    simp only [q, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast]
  let g : ℕ → ↥cicm := fun n => cicmDenseFamily φ (j n, q n)
  have hg (n : ℕ) (x : ℝ) : (g n).1 x = φ.1 (j n) x +
      (1 / (n + 1 : ℝ)) * Real.exp (-(x ^ 2)) := by
    simp only [g, cicmDenseFamily, hq]
  have herror (n : ℕ) (x : ℝ) : |(g n).1 x - χ n x| ≤ 2 / (n + 1 : ℝ) := by
    rw [hg, add_sub_right_comm]
    calc
      |φ.1 (j n) x - χ n x + (1 / (n + 1 : ℝ)) * Real.exp (-(x ^ 2))|
          ≤ |φ.1 (j n) x - χ n x| +
            |(1 / (n + 1 : ℝ)) * Real.exp (-(x ^ 2))| := abs_add_le _ _
      _ ≤ 1 / (n + 1 : ℝ) + 1 / (n + 1 : ℝ) := by
        gcongr
        · exact (hj n x).le
        · rw [abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.2 (neg_nonpos.2 (sq_nonneg x)))
      _ = 2 / (n + 1 : ℝ) := by ring
  have hzero : Tendsto (fun n : ℕ => 2 / (n + 1 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
  -- On a fixed window the cutoff is eventually one, giving locally uniform convergence.
  have hu (m : ℕ) : TendstoUniformlyOn (fun n => (g n).1) f.1 atTop
      (Set.Icc (-(m + 1 : ℝ)) (m + 1)) := by
    apply Metric.tendstoUniformlyOn_iff.2
    intro ε hε
    filter_upwards [eventually_ge_atTop (m + 1), hzero.eventually (gt_mem_nhds hε)] with n hn he
    intro x hx
    have hxn : |x| ≤ (n : ℝ) :=
      (abs_le.2 hx).trans (by exact_mod_cast hn)
    have hχ : χ n x = f.1 x := by
      change max 0 (min 1 ((n : ℝ) + 1 - |x|)) * f.1 x = f.1 x
      rw [cutoff_eq_one hxn, one_mul]
    simpa only [Real.dist_eq, abs_sub_comm, hχ] using (herror n x).trans_lt he
  have hv (m : ℕ) := tendstoUniformlyOn_one_div_of_pos (hu m)
  -- Gaussian tails are dominated by the target plus an integrable Gaussian error.
  have hpoint (x : ℝ) : Tendsto (fun n => (g n).1 x) atTop (𝓝 (f.1 x)) := by
    obtain ⟨m, hm⟩ := exists_nat_ge |x|
    exact (hu m).tendsto_at (abs_le.1 (by linarith : |x| ≤ (m + 1 : ℝ)))
  have hbound (n : ℕ) (x : ℝ) : (g n).1 x ≤ f.1 x + 2 := by
    have hχ : χ n x ≤ f.1 x :=
      mul_le_of_le_one_left (f.2.2.1 x).le (cutoff_le_one _ _)
    have he := le_abs_self ((g n).1 x - χ n x)
    have hn : 2 / (n + 1 : ℝ) ≤ 2 := by
      apply (div_le_iff₀ (show 0 < (n + 1 : ℝ) by positivity)).2
      nlinarith only [Nat.cast_nonneg (α := ℝ) n]
    linarith only [hχ, he, herror n x, hn]
  have hI (m : ℕ) : Tendsto
      (fun n => ∫ x : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * x ^ 2)) * (g n).1 x)
      atTop (𝓝 (∫ x : ℝ, Real.exp (-((1 / (m + 1 : ℝ)) * x ^ 2)) * f.1 x)) := by
    let a : ℝ := 1 / (m + 1 : ℝ)
    have ha : 0 < a := by positivity
    apply tendsto_integral_of_dominated_convergence
      (fun x : ℝ => Real.exp (-(a * x ^ 2)) * f.1 x + 2 * Real.exp (-(a * x ^ 2)))
    · intro n
      exact ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)).neg).mul
        (g n).2.1).aestronglyMeasurable
    · have hgauss : Integrable fun x : ℝ => Real.exp (-(a * x ^ 2)) := by
        simpa only [neg_mul] using integrable_exp_neg_mul_sq ha
      exact (integrable_cicm f ha).add (hgauss.const_mul 2)
    · intro n
      exact ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) ((g n).2.2.1 x))]
        nlinarith only [mul_le_mul_of_nonneg_left (hbound n x) (Real.exp_pos (-(a * x ^ 2))).le]
    · exact ae_of_all _ fun x => tendsto_const_nhds.mul (hpoint x)
  exact ⟨fun n => (j n, q n),
    tendsto_cicmDistance_of_coord (tendsto_cicmSup_of_tendstoUniformlyOn hu hv) hI⟩

/-- The CICM lemma following `lem:ICM`: `φ_j + q exp(-x²)` is dense for the existing
CICM distance, including its reciprocal-window and Gaussian coordinates. -/
theorem denseRange_cicmDenseFamily
    (φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ}) (M : MetricSpace ↥cicm)
    (hM : ∀ f g, @dist _ M.toDist f g = cicmDistance f g) :
    @DenseRange ↥cicm M.toUniformSpace.toTopologicalSpace
      (ℕ × {q : ℚ // 0 < q}) (cicmDenseFamily φ) := by
  let _ : MetricSpace ↥cicm := M
  let _ : TopologicalSpace ↥cicm := M.toUniformSpace.toTopologicalSpace
  intro f
  obtain ⟨p, hp⟩ := exists_cicmDenseFamily_tendsto φ f
  have ht : Tendsto (fun n => cicmDenseFamily φ (p n)) atTop (𝓝 f) := by
    apply tendsto_iff_dist_tendsto_zero.2
    simpa only [hM] using hp
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun n => Set.mem_range_self (p n))

end GreensCDRP

end
