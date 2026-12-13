module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Integrals against concentrating probability measures -/

@[expose] public section

open MeasureTheory Filter Set Topology

namespace PathLaws

/-- Bounded measurable sections converge in integral when their joint limit is `c` and
the probability measures concentrate at `z`. The estimate uses
`MeasureTheory.norm_setIntegral_le_of_norm_le_const` on a ball and its complement. -/
theorem tendsto_integral_of_prod_tendsto_of_ball_compl
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (z : X) (μ : ℕ → Measure X) (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (F : ℕ × X → ℝ) (c B : ℝ)
    (hF : ∀ n, Measurable (fun x => F (n, x)))
    (hB : ∀ n x, ‖F (n, x)‖ ≤ B)
    (hlim : Tendsto F (atTop ×ˢ 𝓝 z) (𝓝 c))
    (hconc : ∀ r > 0, Tendsto (fun n => μ n (Metric.ball z r)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, F (n, x) ∂(μ n)) atTop (𝓝 c) := by
  classical
  -- Joint convergence gives a time set and a fixed ball with small error.
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hs : {p : ℕ × X | dist (F p) c < ε / 2} ∈ atTop ×ˢ 𝓝 z :=
    hlim (Metric.ball_mem_nhds c (half_pos hε))
  obtain ⟨T, hT, U, hU, hTU⟩ := Filter.mem_prod_iff.mp hs
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  have hmass : Tendsto (fun n => (μ n (Metric.ball z r)ᶜ).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hconc r hr)
  have hsmall : ∀ᶠ n in atTop, (B + ‖c‖) * (μ n (Metric.ball z r)ᶜ).toReal < ε / 2 := by
    have ht : Tendsto (fun n => (B + ‖c‖) * (μ n (Metric.ball z r)ᶜ).toReal)
        atTop (𝓝 0) := by simpa using tendsto_const_nhds.mul hmass
    exact ht.eventually (Iio_mem_nhds (half_pos hε))
  filter_upwards [hT, hsmall] with n hn hnsmall
  let : IsProbabilityMeasure (μ n) := hμ n
  have hFi : Integrable (fun x => F (n, x)) (μ n) :=
    (integrable_const B).mono' (hF n).aestronglyMeasurable (Eventually.of_forall (hB n))
  have hgi : Integrable (fun x => F (n, x) - c) (μ n) := hFi.sub (integrable_const c)
  have hlocal : ∀ x ∈ Metric.ball z r, ‖F (n, x) - c‖ ≤ ε / 2 := by
    intro x hx
    have hx' := hTU (show (n, x) ∈ T ×ˢ U from ⟨hn, hrU hx⟩)
    exact le_of_lt (by simpa only [mem_ofPred_eq, Real.dist_eq, Real.norm_eq_abs] using hx')
  have hglobal : ∀ x ∈ (Metric.ball z r)ᶜ, ‖F (n, x) - c‖ ≤ B + ‖c‖ := by
    intro x _
    exact (norm_sub_le _ _).trans (add_le_add (hB n x) le_rfl)
  -- Integrate the error on the ball and its complement, then use their masses.
  have hball := norm_setIntegral_le_of_norm_le_const (μ := μ n) (f := fun x => F (n, x) - c)
    (s := Metric.ball z r) (measure_lt_top (μ n) _) hlocal
  have hcompl := norm_setIntegral_le_of_norm_le_const (μ := μ n) (f := fun x => F (n, x) - c)
    (s := (Metric.ball z r)ᶜ) (measure_lt_top (μ n) _) hglobal
  have hball' : ‖∫ x in Metric.ball z r, (F (n, x) - c) ∂(μ n)‖ ≤ ε / 2 := by
    calc
      _ ≤ ε / 2 * (μ n).real (Metric.ball z r) := hball
      _ ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left measureReal_le_one (le_of_lt (half_pos hε))
      _ = ε / 2 := mul_one _
  have herr : ‖∫ x, (F (n, x) - c) ∂(μ n)‖ < ε := by
    rw [← integral_add_compl measurableSet_ball hgi]
    exact lt_of_le_of_lt (norm_add_le _ _ |>.trans (add_le_add hball' hcompl)) (by
      change ε / 2 + (B + ‖c‖) * (μ n (Metric.ball z r)ᶜ).toReal < ε
      linarith)
  simpa only [integral_sub hFi (integrable_const c), integral_const, measureReal_def,
    measure_univ, ENNReal.toReal_one, one_smul, Real.dist_eq, Real.norm_eq_abs] using herr

end PathLaws
