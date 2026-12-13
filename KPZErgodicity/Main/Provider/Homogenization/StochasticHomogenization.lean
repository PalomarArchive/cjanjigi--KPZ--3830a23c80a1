module

public import KPZErgodicity.Frozen.Main.HeightEvolution.HeightEvolutionExistsUnique
public import KPZErgodicity.Frozen.Main.Homogenization.HomogenizationInitialHeight
public import KPZErgodicity.Main.Shape.HomogenizationLaplace
public import KPZErgodicity.Main.Shape.TiltedVelocityFromGreenShape
public import GreensCDRP.SHE.SolutionFromDataAux
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import KPZErgodicity.Frozen.Main.GreenShape.GreenShape
public import KPZErgodicity.Frozen.Main.Homogenization.HomogenizationCompactError

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology ENNReal

/-- The initial height in `cor:StHom` has admissible exponential initial data. -/
theorem homogenization_initial_data (U : HomogenizationPotential)
    (ε : Set.Ioi (0 : ℝ)) :
    GreensCDRP.she_initial_data (fun x => Real.exp ((homogenizationInitialHeight U ε).val x)) := by
  -- Boundedness of the potential gives a constant exponential envelope.
  obtain ⟨B, _, hB⟩ := homogenizationPotential_exists_abs_le U
  have he : 0 ≤ ε.1⁻¹ := (inv_pos.mpr ε.2).le
  have hc : Continuous (fun x => Real.exp ((homogenizationInitialHeight U ε).val x)) := by
    change Continuous (fun x => Real.exp (-(scaledPotential U ε) x))
    exact Real.continuous_exp.comp (scaledPotential U ε).continuous.neg
  refine ⟨hc.measurable.aemeasurable, fun _ => Real.exp_pos _, ?_⟩
  intro a ha
  -- The constant envelope times a positive Gaussian is integrable.
  have hi := (integrable_exp_neg_mul_sq ha).mul_const (Real.exp (ε.1⁻¹ * B))
  apply hi.mono' ((Real.continuous_exp.comp (by fun_prop)).mul hc).aestronglyMeasurable
  filter_upwards with x
  change |Real.exp (-(a * x ^ 2)) *
    Real.exp ((homogenizationInitialHeight U ε).val x)| ≤ _
  rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
  rw [neg_mul]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply Real.exp_le_exp.mpr
  change -(ε.1⁻¹ * U.1 (ε.1 * x)) ≤ ε.1⁻¹ * B
  have hu := (abs_le.mp (hB (ε.1 * x))).1
  nlinarith

/-- On the existence event, all positive scales admit the height evolutions
used in `cor:StHom`. -/
theorem homogenization_height_family
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (U : HomogenizationPotential) (t : Set.Ioi (0 : ℝ)),
      ∃ H : Set.Ioi (0 : ℝ) → ℝ → ℝ,
        ∀ ε : Set.Ioi (0 : ℝ),
          is_height_evolution (Z ω) (ε.1⁻¹ * t.1) 0
            (le_of_lt (mul_pos (inv_pos.mpr ε.2) t.2))
            (homogenizationInitialHeight U ε) (H ε) := by
  -- Choose one evolution at each scale from the common existence event.
  filter_upwards [height_evolution_existsUnique P W hW Z hZ] with ω hω
  intro U t
  have hex : ∀ ε : Set.Ioi (0 : ℝ), ∃ g : ℝ → ℝ,
      is_height_evolution (Z ω) (ε.1⁻¹ * t.1) 0
        (le_of_lt (mul_pos (inv_pos.mpr ε.2) t.2))
        (homogenizationInitialHeight U ε) g := by
    intro ε
    exact ((hω (homogenizationInitialHeight U ε) (homogenization_initial_data U ε)
      0 (ε.1⁻¹ * t.1) (le_of_lt (mul_pos (inv_pos.mpr ε.2) t.2))).1).exists
  exact Classical.axiomOfChoice hex

/-- At positive duration the height graph is the logarithm of the positive
integrable density superposition, as in `cor:StHom`. -/
theorem homogenization_height_integral (g : PositiveGreenFunction)
    (U : HomogenizationPotential) (ε : Set.Ioi (0 : ℝ))
    (s y : ℝ) (hs : 0 < s) (h : ℝ → ℝ)
    (hh : is_height_evolution g.1 s 0 hs.le (homogenizationInitialHeight U ε) h) :
    Integrable (fun x => GreensCDRP.sheGreen g.1 1 ⟨(0, x, s, y), hs⟩ *
      Real.exp ((homogenizationInitialHeight U ε).val x)) ∧
    0 < (∫ x : ℝ, GreensCDRP.sheGreen g.1 1 ⟨(0, x, s, y), hs⟩ *
      Real.exp ((homogenizationInitialHeight U ε).val x)) ∧
    h y = Real.log (∫ x : ℝ, GreensCDRP.sheGreen g.1 1 ⟨(0, x, s, y), hs⟩ *
      Real.exp ((homogenizationInitialHeight U ε).val x)) := by
  -- The positive-time branch provides integrability and a finite superposition.
  have hv := hh y
  unfold is_height_evolution_at at hv
  rw [dite_eq_right (ne_of_lt hs)] at hv
  let f : ℝ → ℝ := fun x => Real.exp ((homogenizationInitialHeight U ε).val x)
  have hfin : GreensCDRP.superposition g.1 1 0 s y hs
      (volume.withDensity (fun x => ENNReal.ofReal (f x))) < ⊤ := by
    simpa only [heightInitialMeasure, sheDensityMeasure, f] using hv.2.2.1
  -- Convert the finite superposition to the real integral using positivity.
  have hsol := GreensCDRP.she_solution_value_of_pos_finite g.1 1 0 s y hs f
    (homogenization_initial_data U ε) (fun x => g.2 ⟨(0, x, s, y), hs.le⟩) hfin
  have hreal : (GreensCDRP.superposition g.1 1 0 s y hs
      (heightInitialMeasure (homogenizationInitialHeight U ε))).toReal =
      ∫ x : ℝ, GreensCDRP.sheGreen g.1 1 ⟨(0, x, s, y), hs⟩ * f x := by
    change (GreensCDRP.superposition g.1 1 0 s y hs
      (volume.withDensity (fun x => ENNReal.ofReal (f x)))).toReal =
      ∫ x : ℝ, GreensCDRP.greenFunction g.1 1 0 x s y hs * f x
    exact hsol.2.2.2.2.2.2
  refine ⟨hv.1, ?_, ?_⟩
  · rw [← hreal]
    exact ENNReal.toReal_pos hv.2.1.ne' hv.2.2.1.ne
  · rw [← hreal]
    exact hv.2.2.2

/-- Under inverse scaling, the literal initial height at `a * z` is
`-a * U z` (`cor:StHom`). -/
theorem homogenization_initial_height_scale (U : HomogenizationPotential)
    (a z : ℝ) (ha : 0 < a) :
    (homogenizationInitialHeight U ⟨a⁻¹, inv_pos.mpr ha⟩).val (a * z) =
      -(a * U.1 z) := by
  -- Cancel the positive inverse scale in both the amplitude and argument.
  change -(a⁻¹⁻¹ * U.1 (a⁻¹ * (a * z))) = _
  rw [inv_inv, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

/-- Changing the source variable in the positive-time height integral gives
the Jacobian and the literal scaled initial height (`cor:StHom`). -/
theorem homogenization_height_scaled_integral (g : PositiveGreenFunction)
    (U : HomogenizationPotential) (t : Set.Ioi (0 : ℝ))
    (a x : ℝ) (ha : 0 < a) (h : ℝ → ℝ)
    (hh : is_height_evolution g.1 (a * t.1) 0 (mul_pos ha t.2).le
      (homogenizationInitialHeight U ⟨a⁻¹, inv_pos.mpr ha⟩) h) :
    Integrable (fun z : ℝ => GreensCDRP.sheGreen g.1 1
      ⟨(0, a * z, a * t.1, a * x), mul_pos ha t.2⟩ * Real.exp (-(a * U.1 z))) ∧
    0 < a * (∫ z : ℝ, GreensCDRP.sheGreen g.1 1
      ⟨(0, a * z, a * t.1, a * x), mul_pos ha t.2⟩ * Real.exp (-(a * U.1 z))) ∧
    h (a * x) = Real.log (a * (∫ z : ℝ, GreensCDRP.sheGreen g.1 1
      ⟨(0, a * z, a * t.1, a * x), mul_pos ha t.2⟩ * Real.exp (-(a * U.1 z)))) := by
  -- First extract positivity and the graph formula at the terminal point.
  have hi := homogenization_height_integral g U ⟨a⁻¹, inv_pos.mpr ha⟩
    (a * t.1) (a * x) (mul_pos ha t.2) h hh
  -- Then substitute the source variable and cancel the inverse scale in the data.
  have hscale := Measure.integral_comp_mul_left (fun y : ℝ =>
    GreensCDRP.sheGreen g.1 1 ⟨(0, y, a * t.1, a * x), mul_pos ha t.2⟩ *
      Real.exp ((homogenizationInitialHeight U ⟨a⁻¹, inv_pos.mpr ha⟩).val y)) a
  rw [abs_of_pos (inv_pos.mpr ha), smul_eq_mul] at hscale
  have hscale' :
      (∫ y : ℝ, GreensCDRP.sheGreen g.1 1
        ⟨(0, y, a * t.1, a * x), mul_pos ha t.2⟩ *
          Real.exp ((homogenizationInitialHeight U ⟨a⁻¹, inv_pos.mpr ha⟩).val y)) =
        a * ∫ z : ℝ, GreensCDRP.sheGreen g.1 1
          ⟨(0, a * z, a * t.1, a * x), mul_pos ha t.2⟩ *
            Real.exp ((homogenizationInitialHeight U ⟨a⁻¹, inv_pos.mpr ha⟩).val (a * z)) := by
    calc
      _ = a * (a⁻¹ * (∫ y : ℝ, GreensCDRP.sheGreen g.1 1
        ⟨(0, y, a * t.1, a * x), mul_pos ha t.2⟩ *
          Real.exp ((homogenizationInitialHeight U ⟨a⁻¹, inv_pos.mpr ha⟩).val y))) := by
        field_simp
      _ = _ := by rw [← hscale]
  simp_rw [homogenization_initial_height_scale U a _ ha] at hscale'
  have hint := hi.1.comp_mul_left' ha.ne'
  simp_rw [homogenization_initial_height_scale U a _ ha] at hint
  exact ⟨hint, hscale' ▸ hi.2.1, hi.2.2.trans (congrArg Real.log hscale')⟩

/-- The logarithm of the scaled Green kernel separates the heat prefactor,
quadratic cost and Green error in `cor:StHom`. -/
theorem homogenization_scaled_green_log (g : PositiveGreenFunction)
    (t : Set.Ioi (0 : ℝ)) (a x z : ℝ) (ha : 0 < a) :
    Real.log (GreensCDRP.sheGreen g.1 1
      ⟨(0, a * z, a * t.1, a * x), mul_pos ha t.2⟩) =
      -Real.log (Real.sqrt (2 * Real.pi * (a * t.1))) -
      a * ((x - z) ^ 2 / (2 * t.1)) - (a * t.1) / 24 +
      greenShapeLogError g ⟨(0, a * z, a * t.1, a * x), (mul_pos ha t.2).le⟩ := by
  -- The accepted Green logarithm identity expands the heat kernel.
  have h := log_tiltedVelocityIntegrand g 0 0 (a * t.1) (a * x) (a * z)
    (mul_pos ha t.2)
  have hgreen : tiltedVelocityIntegrand g.1 0 0 (a * t.1) (a * x)
      (mul_pos ha t.2) (a * z) = GreensCDRP.sheGreen g.1 1
        ⟨(0, a * z, a * t.1, a * x), mul_pos ha t.2⟩ := by
    simp [tiltedVelocityIntegrand, greenSlab]
  rw [hgreen] at h
  simp only [sub_zero, zero_mul, add_zero] at h
  -- Cancel one factor of the positive scale in the Gaussian displacement.
  have hquad : (a * x - a * z) ^ 2 / (2 * (a * t.1)) =
      a * ((x - z) ^ 2 / (2 * t.1)) := by
    field_simp
  rw [hquad] at h
  exact h

/-- The scaled Green error has the uniform quadratic envelope needed for
`cor:StHom` and the KE11 tail repair. -/
theorem homogenization_green_error_uniform (g : PositiveGreenFunction)
    (hshape : Tendsto (greenExpandingBoxError g 1) atTop (𝓝 0))
    (t : Set.Ioi (0 : ℝ)) (C η : ℝ) (hC : 0 ≤ C) (hη : 0 < η) :
    ∀ᶠ a : ℝ in atTop, ∀ (ha : 0 < a) (x : ℝ), |x| ≤ C → ∀ z : ℝ,
      |greenShapeLogError g ⟨(0, a * z, a * t.1, a * x),
        (mul_nonneg ha.le t.2.le)⟩| / a ≤ η * (1 + z ^ 2) := by
  -- Fix the coordinate-error tolerance before selecting the scale threshold.
  let D : ℝ := 2 + t.1 + C
  have ht : 0 < t.1 := t.2
  have hD : 0 < D := by dsimp [D]; linarith
  obtain ⟨K, hK, hbound⟩ :=
    greenShapeLogError_le_coordinate_sum g hshape (η / D) (div_pos hη hD)
  filter_upwards [eventually_ge_atTop (max 1 K)] with a ha
  intro _ x hx z
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have haK : K ≤ a := (le_max_right _ _).trans ha
  have ha0 : 0 < a := by linarith
  have hz : |z| ≤ 1 + z ^ 2 := by nlinarith [sq_nonneg (|z| - 1 / 2), sq_abs z]
  have hq : 0 ≤ z ^ 2 := sq_nonneg z
  -- The coordinate sum is bounded by one quadratic weight uniformly in x.
  have hbase := hbound 0 (a * z) (a * t.1) (a * x) (mul_nonneg ha0.le t.2.le)
  rw [abs_zero, abs_mul, abs_mul, abs_mul, abs_of_pos ha0,
    abs_of_pos t.2] at hbase
  have hsum : K + 0 + a * |z| + a * t.1 + a * |x| ≤
      a * (D * (1 + z ^ 2)) := by
    have h1 := mul_le_mul_of_nonneg_left hz ha0.le
    have h2 := mul_le_mul_of_nonneg_left hx ha0.le
    have h3 := mul_nonneg (mul_nonneg ha0.le (show 0 ≤ 1 + t.1 + C by linarith)) hq
    dsimp [D]
    nlinarith
  have hm := mul_le_mul_of_nonneg_left hsum (div_nonneg hη.le hD.le)
  have heq : (η / D) * (a * (D * (1 + z ^ 2))) = a * (η * (1 + z ^ 2)) := by
    field_simp
  rw [heq] at hm
  apply (div_le_iff₀ ha0).2
  nlinarith

/-- The scaled Laplace exponent satisfies the uniform Laplace estimate of
`cor:StHom` with the KE11 tail repair. -/
theorem homogenization_scaled_laplace (g : PositiveGreenFunction)
    (hshape : Tendsto (greenExpandingBoxError g 1) atTop (𝓝 0))
    (U : HomogenizationPotential) (t : Set.Ioi (0 : ℝ))
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ a : ℝ in atTop, ∀ (ha : 0 < a) (x : ℝ), |x| ≤ C →
      Integrable (fun z : ℝ => Real.exp (a * (-((x - z) ^ 2 / (2 * t.1) + U.1 z) +
        greenShapeLogError g ⟨(0, a * z, a * t.1, a * x), (mul_pos ha t.2).le⟩ / a))) ∧
      0 < (∫ z : ℝ, Real.exp (a * (-((x - z) ^ 2 / (2 * t.1) + U.1 z) +
        greenShapeLogError g ⟨(0, a * z, a * t.1, a * x), (mul_pos ha t.2).le⟩ / a))) ∧
      |Real.log (∫ z : ℝ, Real.exp (a * (-((x - z) ^ 2 / (2 * t.1) + U.1 z) +
        greenShapeLogError g ⟨(0, a * z, a * t.1, a * x), (mul_pos ha t.2).le⟩ / a))) / a -
        (t.1 / 24 - hopfLaxReadout U t x)| ≤ δ := by
  classical
  -- At nonpositive scales use the measurable unperturbed exponent.
  let F : ℝ → ℝ → ℝ → ℝ := fun a x z =>
    if ha : 0 < a then -((x - z) ^ 2 / (2 * t.1) + U.1 z) +
      greenShapeLogError g ⟨(0, a * z, a * t.1, a * x), (mul_pos ha t.2).le⟩ / a
    else -((x - z) ^ 2 / (2 * t.1) + U.1 z)
  have hF : ∀ a x : ℝ, Measurable (F a x) := by
    intro a x
    by_cases ha : 0 < a
    · -- Continuity of the positive Green readout makes its logarithm measurable.
      have hg : Continuous (fun z : ℝ => g.1
          (⟨(0, a * z, a * t.1, a * x), (mul_pos ha t.2).le⟩, 1)) := by
        exact g.1.continuous.comp (((continuous_const.prodMk
          ((continuous_const.mul continuous_id).prodMk
            (continuous_const.prodMk continuous_const))).subtype_mk
              (fun _ => (mul_pos ha t.2).le)).prodMk continuous_const)
      have hlog : Continuous (fun z : ℝ => Real.log (g.1
          (⟨(0, a * z, a * t.1, a * x), (mul_pos ha t.2).le⟩, 1))) :=
        hg.log (fun z => (g.2 ⟨(0, a * z, a * t.1, a * x), (mul_pos ha t.2).le⟩).ne')
      have hc : Continuous (fun z : ℝ => -((x - z) ^ 2 / (2 * t.1) + U.1 z) +
          (Real.log (g.1 (⟨(0, a * z, a * t.1, a * x), (mul_pos ha t.2).le⟩, 1)) +
            (a * t.1 - 0) / 24) / a) := by fun_prop
      simpa only [F, dite_eq_left ha, greenShapeLogError, GreensCDRP.normalizedGreen] using hc.measurable
    · simpa only [F, dite_eq_right ha] using
        (show Continuous (fun z : ℝ => -((x - z) ^ 2 / (2 * t.1) + U.1 z)) by fun_prop).measurable
  -- The Green estimate supplies the perturbation bound for all sufficiently large scales.
  have herr : ∀ η : ℝ, 0 < η → ∀ᶠ a : ℝ in atTop,
      ∀ x : ℝ, |x| ≤ C → ∀ z : ℝ,
        |F a x z - (-((x - z) ^ 2 / (2 * t.1) + U.1 z))| ≤ η * (1 + z ^ 2) := by
    intro η hη
    filter_upwards [homogenization_green_error_uniform g hshape t C η hC hη,
      eventually_gt_atTop (0 : ℝ)] with a hbound ha
    intro x hx z
    simpa only [F, dite_eq_left ha, add_sub_cancel_left, abs_div, abs_of_pos ha] using hbound ha x hx z
  intro δ hδ
  filter_upwards [homogenization_uniform_laplace U t C F hF herr δ hδ] with a h a0 x hx
  simpa only [F, dite_eq_left a0] using h x hx

/-- The scaled kernel and initial data factor into the Gaussian prefactor and
Laplace exponent of `cor:StHom`. -/
theorem homogenization_scaled_integrand (g : PositiveGreenFunction)
    (U : HomogenizationPotential) (t : Set.Ioi (0 : ℝ))
    (a x z : ℝ) (ha : 0 < a) :
    GreensCDRP.sheGreen g.1 1 ⟨(0, a * z, a * t.1, a * x), mul_pos ha t.2⟩ *
      Real.exp (-(a * U.1 z)) =
    (Real.sqrt (2 * Real.pi * (a * t.1)))⁻¹ * Real.exp (-(a * t.1) / 24) *
      Real.exp (a * (-((x - z) ^ 2 / (2 * t.1) + U.1 z) +
        greenShapeLogError g ⟨(0, a * z, a * t.1, a * x), (mul_pos ha t.2).le⟩ / a)) := by
  -- Positivity allows the Green logarithm identity to be exponentiated.
  have hg : 0 < GreensCDRP.sheGreen g.1 1
      ⟨(0, a * z, a * t.1, a * x), mul_pos ha t.2⟩ := by
    change 0 < GreensCDRP.heat (a * t.1 - 0) (a * x - a * z) *
      g.1 (⟨(0, a * z, a * t.1, a * x), (mul_pos ha t.2).le⟩, 1)
    exact mul_pos (GreensCDRP.HeatKernel.heat_pos (by simpa using mul_pos ha t.2) _)
      (g.2 ⟨(0, a * z, a * t.1, a * x), (mul_pos ha t.2).le⟩)
  have hs : 0 < Real.sqrt (2 * Real.pi * (a * t.1)) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) (mul_pos ha t.2))
  have hlog := homogenization_scaled_green_log g t a x z ha
  have hexp : Real.exp (-Real.log (Real.sqrt (2 * Real.pi * (a * t.1)))) =
      (Real.sqrt (2 * Real.pi * (a * t.1)))⁻¹ := by
    rw [Real.exp_neg, Real.exp_log hs]
  -- Rearrange the exponent after cancelling the positive scale.
  have hid : (-Real.log (Real.sqrt (2 * Real.pi * (a * t.1))) -
      a * ((x - z) ^ 2 / (2 * t.1)) - (a * t.1) / 24 +
      greenShapeLogError g ⟨(0, a * z, a * t.1, a * x), (mul_pos ha t.2).le⟩) +
        (-(a * U.1 z)) =
      -Real.log (Real.sqrt (2 * Real.pi * (a * t.1))) + (-(a * t.1) / 24) +
        a * (-((x - z) ^ 2 / (2 * t.1) + U.1 z) +
          greenShapeLogError g ⟨(0, a * z, a * t.1, a * x), (mul_pos ha t.2).le⟩ / a) := by
    field_simp
    ring
  rw [← Real.exp_log hg, hlog, ← Real.exp_add, hid, Real.exp_add, Real.exp_add, hexp]

/-- The selected height has the scaled logarithmic Laplace representation
used in `cor:StHom`. -/
theorem homogenization_height_laplace (g : PositiveGreenFunction)
    (U : HomogenizationPotential) (t : Set.Ioi (0 : ℝ))
    (a x : ℝ) (ha : 0 < a) (h : ℝ → ℝ)
    (hh : is_height_evolution g.1 (a * t.1) 0 (mul_pos ha t.2).le
      (homogenizationInitialHeight U ⟨a⁻¹, inv_pos.mpr ha⟩) h) :
    Integrable (fun z : ℝ => Real.exp (a * (-((x - z) ^ 2 / (2 * t.1) + U.1 z) +
      greenShapeLogError g ⟨(0, a * z, a * t.1, a * x), (mul_pos ha t.2).le⟩ / a))) ∧
    0 < (∫ z : ℝ, Real.exp (a * (-((x - z) ^ 2 / (2 * t.1) + U.1 z) +
      greenShapeLogError g ⟨(0, a * z, a * t.1, a * x), (mul_pos ha t.2).le⟩ / a))) ∧
    h (a * x) = Real.log a - Real.log (Real.sqrt (2 * Real.pi * (a * t.1))) -
      (a * t.1) / 24 + Real.log (∫ z : ℝ, Real.exp (a *
        (-((x - z) ^ 2 / (2 * t.1) + U.1 z) +
          greenShapeLogError g ⟨(0, a * z, a * t.1, a * x), (mul_pos ha t.2).le⟩ / a))) := by
  -- Factor the integrand and transfer integrability through its positive constant.
  have hh' := homogenization_height_scaled_integral g U t a x ha h hh
  let c : ℝ := (Real.sqrt (2 * Real.pi * (a * t.1)))⁻¹ * Real.exp (-(a * t.1) / 24)
  let f : ℝ → ℝ := fun z => Real.exp (a * (-((x - z) ^ 2 / (2 * t.1) + U.1 z) +
    greenShapeLogError g ⟨(0, a * z, a * t.1, a * x), (mul_pos ha t.2).le⟩ / a))
  have hs : 0 < Real.sqrt (2 * Real.pi * (a * t.1)) :=
    Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) Real.pi_pos) (mul_pos ha t.2))
  have hc : 0 < c := mul_pos (inv_pos.mpr hs) (Real.exp_pos _)
  have heq : (fun z : ℝ => GreensCDRP.sheGreen g.1 1
      ⟨(0, a * z, a * t.1, a * x), mul_pos ha t.2⟩ * Real.exp (-(a * U.1 z))) =
      fun z => c * f z := by
    funext z
    exact homogenization_scaled_integrand g U t a x z ha
  rw [heq] at hh'
  have hfi : Integrable f := by
    have h := hh'.1.const_mul c⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h
  rw [integral_const_mul] at hh'
  have hfpos : 0 < ∫ z, f z := by
    have hp : 0 < c * ∫ z, f z := (mul_pos_iff_of_pos_left ha).mp hh'.2.1
    exact (mul_pos_iff_of_pos_left hc).mp hp
  refine ⟨hfi, hfpos, ?_⟩
  -- Take logarithms of the positive Jacobian, Gaussian factor and integral.
  rw [hh'.2.2, Real.log_mul ha.ne' (mul_ne_zero hc.ne' hfpos.ne'),
    Real.log_mul hc.ne' hfpos.ne']
  have hlogc : Real.log c = -Real.log (Real.sqrt (2 * Real.pi * (a * t.1))) -
      (a * t.1) / 24 := by
    dsimp [c]
    rw [Real.log_mul (inv_ne_zero hs.ne') (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
    ring
  rw [hlogc]
  ring

/-- The Gaussian and Jacobian logarithms are uniformly negligible at the
scale used in `cor:StHom`. -/
theorem homogenization_prefactor_uniform (t : Set.Ioi (0 : ℝ)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ a : ℝ in atTop, 0 < a ∧
      |Real.log a / a| ≤ δ ∧
      |Real.log (Real.sqrt (2 * Real.pi * (a * t.1))) / a| ≤ δ := by
  -- The logarithm of the Jacobian is sublinear.
  have hlim : Tendsto (fun a : ℝ => Real.log a / a) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlog : ∀ᶠ a : ℝ in atTop, |Real.log a / a| < δ := by
    have h := (hlim.abs).eventually (Iio_mem_nhds (by simpa using hδ))
    simpa only [abs_zero] using h
  -- Apply the Gaussian estimate at duration and scale both equal to a * t.
  obtain ⟨A, _, hgauss⟩ := gaussian_log_prefactor_uniform (δ / t.1) (div_pos hδ t.2)
  filter_upwards [hlog, eventually_ge_atTop (max 1 (A / t.1))] with a hl ha
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha
  have ha0 : 0 < a := by linarith
  have hAt : A ≤ a * t.1 := by
    have h := (div_le_iff₀ t.2).mp ((le_max_right _ _).trans ha)
    linarith
  have hat : 0 ≤ a * t.1 := (mul_pos ha0 t.2).le
  have hg := hgauss (a * t.1) (a * t.1) hAt (by linarith) (by linarith)
  refine ⟨ha0, hl.le, ?_⟩
  rw [abs_div, abs_of_pos ha0]
  apply (div_le_iff₀ ha0).2
  have hid : δ / t.1 * (a * t.1) = δ * a := by field_simp [ne_of_gt t.2]
  rw [hid] at hg
  linarith

/-- The chosen height converges uniformly on each bounded terminal interval,
as in `cor:StHom` and the KE11 tail repair. -/
theorem homogenization_height_uniform (g : PositiveGreenFunction)
    (hshape : Tendsto (greenExpandingBoxError g 1) atTop (𝓝 0))
    (U : HomogenizationPotential) (t : Set.Ioi (0 : ℝ))
    (H : Set.Ioi (0 : ℝ) → ℝ → ℝ)
    (hH : ∀ ε : Set.Ioi (0 : ℝ),
      is_height_evolution g.1 (ε.1⁻¹ * t.1) 0
        (le_of_lt (mul_pos (inv_pos.mpr ε.2) t.2))
        (homogenizationInitialHeight U ε) (H ε))
    (C : ℝ) (hC : 0 ≤ C) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ a : ℝ in atTop, ∀ (ha : 0 < a) (x : ℝ), |x| ≤ C →
      |a⁻¹ * H ⟨a⁻¹, inv_pos.mpr ha⟩ (a * x) + hopfLaxReadout U t x| ≤ δ := by
  -- Split the error among the two prefactors and the Laplace integral.
  filter_upwards [homogenization_prefactor_uniform t (δ / 3) (by positivity),
    homogenization_scaled_laplace g hshape U t C hC (δ / 3) (by positivity)] with a hp hl
  intro ha x hx
  have hevol : is_height_evolution g.1 (a * t.1) 0 (mul_pos ha t.2).le
      (homogenizationInitialHeight U ⟨a⁻¹, inv_pos.mpr ha⟩)
      (H ⟨a⁻¹, inv_pos.mpr ha⟩) := by
    simpa only [inv_inv] using hH ⟨a⁻¹, inv_pos.mpr ha⟩
  have hval := (homogenization_height_laplace g U t a x ha _ hevol).2.2
  have hlap := (hl ha x hx).2.2
  have hlog := hp.2.1
  have hgauss := hp.2.2
  -- The time offset in the Laplace target cancels the Green offset.
  rw [hval]
  have hid : a⁻¹ * (Real.log a - Real.log (Real.sqrt (2 * Real.pi * (a * t.1))) -
      a * t.1 / 24 + Real.log (∫ z : ℝ, Real.exp (a *
        (-((x - z) ^ 2 / (2 * t.1) + U.1 z) +
          greenShapeLogError g ⟨(0, a * z, a * t.1, a * x), (mul_pos ha t.2).le⟩ / a)))) +
        hopfLaxReadout U t x =
      Real.log a / a - Real.log (Real.sqrt (2 * Real.pi * (a * t.1))) / a +
      (Real.log (∫ z : ℝ, Real.exp (a *
        (-((x - z) ^ 2 / (2 * t.1) + U.1 z) +
          greenShapeLogError g ⟨(0, a * z, a * t.1, a * x), (mul_pos ha t.2).le⟩ / a))) / a -
        (t.1 / 24 - hopfLaxReadout U t x)) := by
    field_simp
    ring
  rw [hid]
  have hh1 := abs_le.mp hlog
  have hh2 := abs_le.mp hgauss
  have hh3 := abs_le.mp hlap
  apply abs_le.mpr
  constructor <;> linarith

/-- Stochastic homogenization of the height evolution (`cor:StHom`, with
the KE11 Gaussian tail repair). -/
theorem stochastic_homogenization_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (U : HomogenizationPotential) (t : Set.Ioi (0 : ℝ)),
      ∃ H : Set.Ioi (0 : ℝ) → ℝ → ℝ,
        (∀ ε : Set.Ioi (0 : ℝ),
          is_height_evolution (Z ω) (ε.1⁻¹ * t.1) 0
            (le_of_lt (mul_pos (inv_pos.mpr ε.2) t.2))
            (homogenizationInitialHeight U ε) (H ε)) ∧
        ∀ K : Set ℝ, IsCompact K →
          Tendsto (homogenizationCompactError U t H K)
            (Filter.comap (fun ε : Set.Ioi (0 : ℝ) => ε.1) (𝓝[>] 0)) (𝓝 0) := by
  -- Intersect the shape and height-existence events before choosing U and t.
  filter_upwards [green_shape P W hW Z hZ, homogenization_height_family P W hW Z hZ] with ω hs hh
  obtain ⟨hg, hshape⟩ := hs
  intro U t
  obtain ⟨H, hH⟩ := hh U t
  refine ⟨H, hH, ?_⟩
  intro K hK
  -- A single bounded interval contains K, including when K is empty.
  obtain ⟨C, hC, hbound⟩ := hK.isBounded.exists_pos_norm_le
  have hinv : Tendsto (fun ε : Set.Ioi (0 : ℝ) => ε.1⁻¹)
      (Filter.comap (fun ε : Set.Ioi (0 : ℝ) => ε.1) (𝓝[>] 0)) atTop :=
    tendsto_inv_nhdsGT_zero.comp tendsto_comap
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  let r : ℝ≥0∞ := min η 1
  have hrpos : 0 < r := lt_min hη zero_lt_one
  have hrfinite : r ≠ ⊤ := ne_of_lt (lt_of_le_of_lt (min_le_right η 1) ENNReal.one_lt_top)
  have hr : 0 < r.toReal := ENNReal.toReal_pos hrpos.ne' hrfinite
  have he := (hinv.eventually (homogenization_height_uniform ⟨Z ω, hg⟩
    (hshape 1 (by norm_num)) U t H hH C hC.le r.toReal hr))
  filter_upwards [he] with ε hε
  -- Bound the indexed supremum pointwise; iSup_le also covers the empty set.
  unfold homogenizationCompactError
  apply iSup_le
  intro x
  have hx : |x.1| ≤ C := by simpa only [Real.norm_eq_abs] using hbound x.1 x.2
  have hpoint := hε (inv_pos.mpr ε.2) x.1 hx
  have hpoint' : |ε.1 * H ε (ε.1⁻¹ * x.1) + hopfLaxReadout U t x.1| ≤ r.toReal := by
    simpa only [inv_inv] using hpoint
  calc
    ENNReal.ofReal |ε.1 * H ε (ε.1⁻¹ * x.1) + hopfLaxReadout U t x.1| ≤
        ENNReal.ofReal r.toReal := ENNReal.ofReal_le_ofReal hpoint'
    _ = r := ENNReal.ofReal_toReal hrfinite
    _ ≤ η := min_le_left _ _

end KPZErgodicity
