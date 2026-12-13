module

public import PathLaws.Brownian.LinearBoundaryAux
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Brownian crossing bounds for linear boundaries

The exponential martingale, finite-mesh Doob inequality and path continuity
bound crossings on the whole nonnegative half-line. These are the general
Brownian estimates used in `lm:bb535`.
-/

@[expose] public section

namespace PathLaws
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A standard Brownian motion crosses strictly above a positive-slope line
with probability at most the exponential of minus twice slope times intercept.
This is the strict crossing estimate used in `lm:bb535`. -/
theorem IsBrownianReal.measure_exists_lt_linear_boundary
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (hm : ∀ t, StronglyMeasurable (B t)) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    μ {ω | ∃ t : ℝ≥0, b + a * (t : ℝ) < B t ω} ≤
      ENNReal.ofReal (Real.exp (-2 * a * b)) := by
  -- The exponential with parameter twice the slope is a positive mean-one martingale.
  let M : ℝ≥0 → Ω → ℝ := fun t ω =>
    Real.exp ((2 * a) * B t ω - (2 * a) ^ 2 * (t : ℝ) / 2)
  have hM := IsBrownianReal.martingale_exp hB hm (2 * a)
  have hi (t : ℝ≥0) :=
    HasLaw.integrable_compensated_exp (hB.toIsPreBrownianReal.hasLaw_eval t) (2 * a)
  have hc : ∀ᵐ ω ∂μ, Continuous (fun t => M t ω) := by
    filter_upwards [hB.cont] with ω hω
    dsimp [M]
    fun_prop
  let ε : ℝ≥0 := ⟨Real.exp (2 * a * b), (Real.exp_pos _).le⟩
  have hmax := martingale_continuous_maximal_bound hM
    (fun t ω => Real.exp_nonneg _) (fun t => (hi t).1) (fun t => (hi t).2) hc ε
  -- Crossing the line forces the compensated exponential above the chosen level.
  have hsub : {ω | ∃ t : ℝ≥0, b + a * (t : ℝ) < B t ω} ⊆
      {ω | ∃ t : ℝ≥0, (ε : ℝ) < M t ω} := by
    rintro ω ⟨t, ht⟩
    refine ⟨t, Real.exp_lt_exp.mpr ?_⟩
    nlinarith only [mul_lt_mul_of_pos_left ht (show 0 < 2 * a by positivity)]
  have hscaled : (ε : ℝ≥0∞) *
      μ {ω | ∃ t : ℝ≥0, b + a * (t : ℝ) < B t ω} ≤ 1 :=
    (mul_le_mul' le_rfl (measure_mono hsub)).trans hmax
  -- Cancel the positive exponential level to obtain the crossing probability.
  have hinv : ENNReal.ofReal (Real.exp (-2 * a * b)) * (ε : ℝ≥0∞) = 1 := by
    rw [← ENNReal.ofReal_coe_nnreal (p := ε)]
    change ENNReal.ofReal (Real.exp (-2 * a * b)) *
      ENNReal.ofReal (Real.exp (2 * a * b)) = 1
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    have hz : -2 * a * b + 2 * a * b = 0 := by ring
    rw [hz, Real.exp_zero, ENNReal.ofReal_one]
  calc
    _ = ENNReal.ofReal (Real.exp (-2 * a * b)) *
        ((ε : ℝ≥0∞) * μ {ω | ∃ t : ℝ≥0, b + a * (t : ℝ) < B t ω}) := by
      rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-2 * a * b)) * 1 := mul_le_mul' le_rfl hscaled
    _ = _ := mul_one _

/-- A standard Brownian motion reaches a positive-slope line with probability
at most the exponential of minus twice slope times intercept, including equality.
This is the closed boundary estimate used in `lm:bb535`. -/
theorem IsBrownianReal.measure_exists_le_linear_boundary
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (hm : ∀ t, StronglyMeasurable (B t)) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    μ {ω | ∃ t : ℝ≥0, b + a * (t : ℝ) ≤ B t ω} ≤
      ENNReal.ofReal (Real.exp (-2 * a * b)) := by
  -- Approach the intercept from below, so every non-strict crossing becomes strict.
  have hb (n : ℕ) : b - 1 / ((n : ℝ) + 1) < b := by
    have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
    linarith only [hp]
  have hbound (n : ℕ) :
      μ {ω | ∃ t : ℝ≥0, b + a * (t : ℝ) ≤ B t ω} ≤
        ENNReal.ofReal (Real.exp (-2 * a * (b - 1 / ((n : ℝ) + 1)))) := by
    apply (measure_mono ?_).trans (IsBrownianReal.measure_exists_lt_linear_boundary hB hm ha _)
    rintro ω ⟨t, ht⟩
    exact ⟨t, lt_of_lt_of_le (add_lt_add_left (hb n) _) ht⟩
  have ht : Tendsto (fun n : ℕ => b - 1 / ((n : ℝ) + 1)) atTop (𝓝 b) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have he := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((Real.continuous_exp.continuousAt.tendsto).comp (ht.const_mul (-2 * a)))
  exact ge_of_tendsto he (Eventually.of_forall hbound)

/-- A standard Brownian motion reaches either of the boundaries of the expanding
strip of intercept `b` and slope `a` with probability at most `2 * exp (-2*a*b)`.
This is the general linear-boundary estimate used in `lm:bb535`. -/
theorem IsBrownianReal.measure_exists_abs_ge_linear_boundary
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B μ)
    (hm : ∀ t, StronglyMeasurable (B t)) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    μ {ω | ∃ t : ℝ≥0, b + a * (t : ℝ) ≤ |B t ω|} ≤
      ENNReal.ofReal (2 * Real.exp (-2 * a * b)) := by
  -- Each absolute-value crossing is an upper crossing by one of the two signs.
  have heq : {ω | ∃ t : ℝ≥0, b + a * (t : ℝ) ≤ |B t ω|} =
      {ω | ∃ t : ℝ≥0, b + a * (t : ℝ) ≤ B t ω} ∪
      {ω | ∃ t : ℝ≥0, b + a * (t : ℝ) ≤ -B t ω} := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, le_abs, exists_or]
  rw [heq]
  calc
    _ ≤ μ {ω | ∃ t : ℝ≥0, b + a * (t : ℝ) ≤ B t ω} +
        μ {ω | ∃ t : ℝ≥0, b + a * (t : ℝ) ≤ -B t ω} := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-2 * a * b)) +
        ENNReal.ofReal (Real.exp (-2 * a * b)) :=
      add_le_add (IsBrownianReal.measure_exists_le_linear_boundary hB hm ha b)
        (IsBrownianReal.measure_exists_le_linear_boundary hB.neg (fun t => (hm t).neg) ha b)
    _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]; congr 1; ring

end PathLaws
