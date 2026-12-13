module

public import PathLaws.Measure.IncreasingBorelTestsAux
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Ordered
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.RegularityCompacts
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic

@[expose] public section

namespace PathLaws

open Set Filter MeasureTheory Metric
open scoped Topology

private instance pathOrderClosed {s t : ℝ} : OrderClosedTopology C(Icc s t, ℝ) where
  isClosed_le' := by
    change IsClosed {p : C(Icc s t, ℝ) × C(Icc s t, ℝ) | ∀ u, p.1 u ≤ p.2 u}
    simp only [ofPred_forall]
    exact isClosed_iInter fun u => isClosed_le
      ((continuous_eval_const u).comp continuous_fst)
      ((continuous_eval_const u).comp continuous_snd)

/-- Distance to an upper set of paths decreases when the path increases.
Source: KM-GEN-STOCHEXT, step 1 of the supplied helper argument for the
`prop:stochmon`/D8 callsite, rather than the paper's printed proof. -/
theorem infDist_path_upper_antitone {s t : ℝ} {K : Set C(Icc s t, ℝ)}
    (hK : IsUpperSet K) : Antitone (fun X => infDist X K) := by
  intro X Y hXY
  by_cases hne : K.Nonempty
  · apply (le_infDist hne).mpr
    intro Z hZ
    have hshift : Z + (Y - X) ∈ K := hK (by
      intro u
      change Z u ≤ Z u + (Y u - X u)
      have hu : X u ≤ Y u := hXY u
      linarith only [hu]) hZ
    have heq : dist Y (Z + (Y - X)) = dist X Z := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      abel
    exact heq ▸ infDist_le_dist_of_mem hshift
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp only [infDist_empty, le_refl]

/-- Comparison of bounded continuous increasing path tests compares the measures
of every closed upper set, by bounded distance approximations.
Source: KM-GEN-STOCHEXT, step 1 of the supplied helper argument for the
`prop:stochmon`/D8 callsite, rather than the paper's printed proof. -/
theorem measure_closed_upper_le_of_continuous_path_tests {s t : ℝ}
    (Q R : ProbabilityMeasure C(Icc s t, ℝ))
    (hcont : ∀ F : C(C(Icc s t, ℝ), ℝ), (∃ C : ℝ, ∀ X, |F X| ≤ C) →
      (∀ X Y, (∀ u, X u ≤ Y u) → F X ≤ F Y) →
      Integrable F (Q : Measure C(Icc s t, ℝ)) ∧
      Integrable F (R : Measure C(Icc s t, ℝ)) ∧
      (∫ X, F X ∂Q) ≤ ∫ X, F X ∂R)
    {K : Set C(Icc s t, ℝ)} (hK : IsClosed K) (hupper : IsUpperSet K) :
    (Q : Measure C(Icc s t, ℝ)) K ≤ (R : Measure C(Icc s t, ℝ)) K := by
  classical
  by_cases hne : K.Nonempty
  · -- Continuous distance ramps are increasing and uniformly bounded by one.
    let F (n : ℕ) : C(C(Icc s t, ℝ), ℝ) :=
      ⟨fun X => max 0 (1 - (n : ℝ) * infDist X K),
        continuous_const.max (continuous_const.sub (continuous_const.mul (continuous_infDist_pt K)))⟩
    have hbound : ∀ n X, |F n X| ≤ 1 := by
      intro n X
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le (by norm_num) (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) infDist_nonneg))
    have hmono : ∀ n X Y, (∀ u, X u ≤ Y u) → F n X ≤ F n Y := by
      intro n X Y hXY
      exact max_le_max le_rfl (sub_le_sub_left
        (mul_le_mul_of_nonneg_left (infDist_path_upper_antitone hupper hXY)
          (Nat.cast_nonneg n)) 1)
    have htest := fun n => hcont (F n) ⟨1, hbound n⟩ (hmono n)
    -- Off the closed set the positive distance eventually makes the ramp zero.
    have hlimit : ∀ X, Tendsto (fun n => F n X) atTop
        (𝓝 (K.indicator (fun _ => (1 : ℝ)) X)) := by
      intro X
      by_cases hX : X ∈ K
      · simp only [F, ContinuousMap.coe_mk, infDist_zero_of_mem hX, mul_zero,
          sub_zero, max_eq_right (show (0 : ℝ) ≤ 1 by norm_num), indicator_of_mem hX]
        exact tendsto_const_nhds
      · have hd : 0 < infDist X K := (hK.notMem_iff_infDist_pos hne).mp hX
        have hevent : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * infDist X K :=
          ((tendsto_natCast_atTop_atTop.atTop_mul_const hd).eventually_ge_atTop 1)
        apply tendsto_const_nhds.congr'
        filter_upwards [hevent] with n hn
        simp only [indicator_of_notMem hX, F, ContinuousMap.coe_mk]
        exact (max_eq_left (sub_nonpos.mpr hn)).symm
    have hconv (μ : Measure C(Icc s t, ℝ)) [IsFiniteMeasure μ] :
        Tendsto (fun n => ∫ X, F n X ∂μ) atTop
          (𝓝 (∫ X, K.indicator (fun _ => (1 : ℝ)) X ∂μ)) :=
      tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun n => (F n).continuous.measurable.aestronglyMeasurable) (integrable_const 1)
        (fun n => ae_of_all _ (fun X => (Real.norm_eq_abs _).symm ▸ hbound n X))
        (ae_of_all _ hlimit)
    have hreal := le_of_tendsto_of_tendsto (hconv Q) (hconv R)
      (Eventually.of_forall fun n => (htest n).2.2)
    simp only [integral_indicator_const (1 : ℝ) hK.measurableSet, smul_eq_mul, mul_one] at hreal
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
  · rw [not_nonempty_iff_eq_empty.mp hne]
    simp only [measure_empty, le_refl]

/-- Bounded continuous increasing tests determine comparison for all bounded
Borel measurable increasing tests on continuous real path space. The proof uses
closed upper sets, compact inner approximation, and the layer-cake formula.
Source: KM-GEN-STOCHEXT, steps 1–4 of the supplied helper argument for the
`prop:stochmon`/D8 callsite. This fills the omitted measurable-test extension;
it is not an argument printed in the paper. -/
theorem integral_increasing_borel_path_test_le_of_continuous {s t : ℝ}
    (Q R : ProbabilityMeasure C(Icc s t, ℝ))
    (hcont : ∀ F : C(C(Icc s t, ℝ), ℝ), (∃ C : ℝ, ∀ X, |F X| ≤ C) →
      (∀ X Y, (∀ u, X u ≤ Y u) → F X ≤ F Y) →
      Integrable F (Q : Measure C(Icc s t, ℝ)) ∧
      Integrable F (R : Measure C(Icc s t, ℝ)) ∧
      (∫ X, F X ∂Q) ≤ ∫ X, F X ∂R) :
    ∀ G : C(Icc s t, ℝ) → ℝ, Measurable G →
      (∃ C : ℝ, ∀ X, |G X| ≤ C) →
      (∀ X Y, (∀ u, X u ≤ Y u) → G X ≤ G Y) →
      Integrable G (Q : Measure C(Icc s t, ℝ)) ∧
      Integrable G (R : Measure C(Icc s t, ℝ)) ∧
      (∫ X, G X ∂Q) ≤ ∫ X, G X ∂R := by
  intro G hG hbound hmono
  obtain ⟨C, hC⟩ := hbound
  have hint (μ : Measure C(Icc s t, ℝ)) [IsFiniteMeasure μ] : Integrable G μ :=
    (integrable_const C).mono' hG.aestronglyMeasurable
      (ae_of_all μ fun X => (Real.norm_eq_abs _).symm ▸ hC X)
  refine ⟨hint Q, hint R, ?_⟩
  -- Compact inner approximation extends the closed upper-set comparison.
  have hupper : ∀ A : Set C(Icc s t, ℝ), MeasurableSet A → IsUpperSet A →
      (Q : Measure C(Icc s t, ℝ)) A ≤ (R : Measure C(Icc s t, ℝ)) A := by
    intro A hA hAu
    exact measure_upper_le_of_closed_upper Q R
      (fun K hK hKu => measure_closed_upper_le_of_continuous_path_tests Q R hcont hK hKu)
      hA hAu
  -- Shift the bounded test to be nonnegative, preserving all superlevel orders.
  let H := fun X => G X + C
  have hH : Measurable H := hG.add_const C
  have hHnonneg : ∀ X, 0 ≤ H X := by
    intro X
    have hl := (abs_le.mp (hC X)).1
    dsimp [H]
    linarith only [hl]
  have hHint (μ : Measure C(Icc s t, ℝ)) [IsFiniteMeasure μ] : Integrable H μ :=
    (hint μ).add (integrable_const C)
  have hlevel (c : ℝ) : (Q : Measure C(Icc s t, ℝ)) {X | c < H X} ≤
      (R : Measure C(Icc s t, ℝ)) {X | c < H X} := by
    apply hupper _ (measurableSet_lt measurable_const hH)
    intro X Y hXY hX
    have hle : H X ≤ H Y := by
      dsimp [H]
      linarith only [hmono X Y hXY]
    exact hX.trans_le hle
  -- Layer cake integrates the inequalities of all superlevel measures.
  have hlin : (∫⁻ X, ENNReal.ofReal (H X) ∂Q) ≤ ∫⁻ X, ENNReal.ofReal (H X) ∂R := by
    rw [lintegral_eq_lintegral_meas_lt Q (ae_of_all _ hHnonneg) hH.aemeasurable,
      lintegral_eq_lintegral_meas_lt R (ae_of_all _ hHnonneg) hH.aemeasurable]
    exact lintegral_mono fun c => hlevel c
  rw [← ofReal_integral_eq_lintegral_ofReal (hHint Q) (ae_of_all _ hHnonneg),
    ← ofReal_integral_eq_lintegral_ofReal (hHint R) (ae_of_all _ hHnonneg)] at hlin
  have hreal : (∫ X, H X ∂Q) ≤ ∫ X, H X ∂R :=
    (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hHnonneg)).mp hlin
  dsimp [H] at hreal
  simpa only [integral_add (hint Q) (integrable_const C),
    integral_add (hint R) (integrable_const C), integral_const,
    probReal_univ, one_smul, add_le_add_iff_right] using hreal

end PathLaws
