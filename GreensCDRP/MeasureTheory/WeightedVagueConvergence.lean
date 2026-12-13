module

public import Mathlib.Topology.ContinuousMap.CompactlySupported
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Linarith

/-!
# Vague convergence after continuous weighting

Compactly supported tests can be integrated against continuously weighted measures with
locally uniformly varying weights. The local bound on the masses of the original measures
comes from testing against a nonnegative continuous function equal to one on the compact set.
Used in the weak-limit identification at arXiv:2208.11255v3, lines 1493–1504.
-/

public section

namespace GreensCDRP

open MeasureTheory Filter Set Topology
open scoped CompactlySupported ENNReal

theorem tendsto_integral_withDensity_of_locally_uniform {E : Type*}
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E] [LocallyCompactSpace E]
    {μn : ℕ → Measure E} {μ : Measure E} [∀ n, IsLocallyFiniteMeasure (μn n)]
    [IsLocallyFiniteMeasure μ] {wn : ℕ → E → ℝ} {w : E → ℝ}
    (hv : ∀ f : C_c(E, ℝ), Tendsto (fun n => ∫ x, f x ∂μn n) atTop (𝓝 (∫ x, f x ∂μ)))
    (hwn : ∀ n, Continuous (wn n)) (hw : Continuous w)
    (hlim : ∀ K : Set E, IsCompact K → TendstoUniformlyOn wn w atTop K) (f : C_c(E, ℝ)) :
    Tendsto (fun n => ∫ x, f x ∂((μn n).withDensity (fun y => ENNReal.ofReal (wn n y)))) atTop
      (𝓝 (∫ x, f x ∂μ.withDensity (fun y => ENNReal.ofReal (w y)))) := by
  let g : E → ℝ := fun x => max (w x) 0 * f x
  let gn : ℕ → E → ℝ := fun n x => max (wn n x) 0 * f x
  have hg : Continuous g := (hw.max continuous_const).mul f.continuous
  have hgc : HasCompactSupport g := f.hasCompactSupport.mul_left
  have hgn (n : ℕ) : Continuous (gn n) := ((hwn n).max continuous_const).mul f.continuous
  have hgnc (n : ℕ) : HasCompactSupport (gn n) := f.hasCompactSupport.mul_left
  have hdensity (m : Measure E) (a : E → ℝ) (ha : Continuous a) :
      (∫ x, f x ∂m.withDensity (fun y => ENNReal.ofReal (a y))) =
        ∫ x, max (a x) 0 * f x ∂m := by
    rw [integral_withDensity_eq_integral_toReal_smul ha.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [smul_eq_mul, ENNReal.toReal_ofReal']
  simp only [hdensity _ _ hw, hdensity _ _ (hwn _)]
  have h0 : Tendsto (fun n => ∫ x, g x ∂μn n) atTop (𝓝 (∫ x, g x ∂μ)) := hv ⟨⟨g, hg⟩, hgc⟩
  let K := tsupport f
  obtain ⟨a, ha, hac, -, ha01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    f.hasCompactSupport isOpen_univ (subset_univ K)
  have hmass (n : ℕ) : (μn n).real K ≤ ∫ x, a x ∂μn n := by
    have haint := a.continuous.integrable_of_hasCompactSupport (μ := μn n) hac
    have haux := haint.measure_le_integral
      (ae_of_all _ fun x => (ha01 x).1) (fun x hx => (show a x = 1 from ha hx).ge)
    have hnonneg : 0 ≤ ∫ x, a x ∂μn n := integral_nonneg fun x => (ha01 x).1
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top haux).trans_eq (ENNReal.toReal_ofReal hnonneg)
  let C := |∫ x, a x ∂μ| + 1
  have hC : 0 < C := by dsimp [C]; positivity
  have hmass_ev : ∀ᶠ n in atTop, (μn n).real K ≤ C := by
    have ht := hv ⟨a, hac⟩
    have hlt : (∫ x, a x ∂μ) < C := by dsimp [C]; linarith [le_abs_self (∫ x, a x ∂μ)]
    filter_upwards [ht.eventually_lt_const hlt] with n hn
    exact (hmass n).trans (le_of_lt hn)
  let M := ‖f.toBoundedContinuousFunction‖ + 1
  have hM : 0 < M := by dsimp [M]; positivity
  have hfB (x : E) : ‖f x‖ ≤ M := (f.toBoundedContinuousFunction.norm_coe_le_norm x).trans
    (le_add_of_nonneg_right zero_le_one)
  have hdiff : Tendsto (fun n => (∫ x, gn n x ∂μn n) - ∫ x, g x ∂μn n) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hε' : 0 < ε / (2 * M * C) := by positivity
    have hclose := (Metric.tendstoUniformlyOn_iff.1 (hlim K f.hasCompactSupport)) _ hε'
    filter_upwards [hmass_ev, hclose] with n hn hclose
    rw [Real.dist_eq, sub_zero, ← integral_sub (hgn n |>.integrable_of_hasCompactSupport (hgnc n))
      (hg.integrable_of_hasCompactSupport hgc)]
    have heq : (∫ x in K, (gn n x - g x) ∂μn n) = ∫ x, (gn n x - g x) ∂μn n :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [gn, g, image_eq_zero_of_notMem_tsupport hx]
    rw [← heq, ← Real.norm_eq_abs]
    calc
      _ ≤ (ε / (2 * M * C) * M) * (μn n).real K := by
        apply norm_setIntegral_le_of_norm_le_const (f.hasCompactSupport.measure_lt_top (μ := μn n))
        intro x hx
        have hmax : dist (max (wn n x) 0) (max (w x) 0) ≤ dist (wn n x) (w x) := by
          rw [Real.dist_eq, Real.dist_eq]
          by_cases hn0 : 0 ≤ wn n x <;> by_cases hw0 : 0 ≤ w x
          · rw [max_eq_left hn0, max_eq_left hw0]
          · rw [max_eq_left hn0, max_eq_right (le_of_not_ge hw0)]
            rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
            linarith
          · rw [max_eq_right (le_of_not_ge hn0), max_eq_left hw0]
            rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
            linarith
          · rw [max_eq_right (le_of_not_ge hn0), max_eq_right (le_of_not_ge hw0), sub_self, abs_zero]
            exact abs_nonneg _
        rw [show gn n x - g x = (max (wn n x) 0 - max (w x) 0) * f x by
          simp only [gn, g, sub_mul], norm_mul, Real.norm_eq_abs, ← Real.dist_eq]
        have hW : dist (max (wn n x) 0) (max (w x) 0) ≤ ε / (2 * M * C) := by
          exact hmax.trans (by simpa only [dist_comm] using (hclose x hx).le)
        gcongr
        exact hfB x
      _ ≤ ε / (2 * M * C) * M * C := by gcongr
      _ < ε := by
        have he : ε / (2 * M * C) * M * C = ε / 2 := by field_simp
        rw [he]
        linarith
  have ht := hdiff.add h0
  simpa only [sub_add_cancel, zero_add] using ht

end GreensCDRP
end
