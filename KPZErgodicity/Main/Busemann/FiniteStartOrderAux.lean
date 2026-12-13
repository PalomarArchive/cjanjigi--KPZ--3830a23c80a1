module

public import KPZErgodicity.Main.Busemann.BrownianStart
public import Mathlib.Tactic.Ring
public import KPZInvariance.SettingAux
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import KPZErgodicity.Main.Polymer.FiniteBoundaryStochMono
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped Topology

/-- `lm:mono`: a common linear envelope for the Brownian path makes every
absolute-tilt exponential Gaussian admissible. -/
theorem finite_start_order_envelope_initial_data (B : C(ℝ, ℝ))
    (A D : ℝ) (hB : ∀ z, B z ≤ A + D * |z|) (c : ℝ) :
    GreensCDRP.she_initial_data (fun z => Real.exp (B z + c * |z|)) := by
  refine ⟨(by fun_prop), (fun _ => Real.exp_pos _), ?_⟩
  intro a ha
  -- Complete the square using the accepted Gaussian envelope estimate.
  exact KPZInvariance.integrable_gaussian_exp_of_linear_envelope
    ⟨fun z => B z + c * |z|, by fun_prop⟩ A (D + c)
    (fun z => by dsimp; nlinarith only [hB z]) a ha

/-- `lm:mono`: the absolute-tilt exponential with one unit of slack dominates
the derivative uniformly over a unit neighborhood of the tilt. -/
theorem finite_start_order_derivative_bound (g : ℝ → ℝ) (B : ℝ → ℝ)
    (hg : ∀ z, 0 ≤ g z) (a b z : ℝ) (hb : b ∈ Metric.ball a 1) :
    ‖g z * (z * Real.exp (B z + b * z))‖ ≤
      g z * Real.exp (B z + (|a| + 2) * |z|) := by
  have hba : |b - a| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hb
  have hab : |b| ≤ |a| + 1 := by
    have ht := abs_add_le (b - a) a
    rw [sub_add_cancel] at ht
    linarith
  have hbz : b * z ≤ (|a| + 1) * |z| :=
    (le_abs_self _).trans ((abs_mul b z).le.trans
      (mul_le_mul_of_nonneg_right hab (abs_nonneg z)))
  have hzexp : |z| ≤ Real.exp |z| := by
    have ht := Real.add_one_le_exp |z|
    linarith
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hg z), Real.abs_exp]
  apply mul_le_mul_of_nonneg_left _ (hg z)
  calc
    |z| * Real.exp (B z + b * z) ≤
        Real.exp |z| * Real.exp (B z + b * z) :=
      mul_le_mul_of_nonneg_right hzexp (Real.exp_pos _).le
    _ = Real.exp (|z| + (B z + b * z)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (B z + (|a| + 2) * |z|) := Real.exp_le_exp.mpr (by linarith)

/-- `lm:mono`: domination by absolute-tilt superpositions justifies
differentiation of the partition integral and gives its first moment. -/
theorem finite_start_order_partition_hasDerivAt (g : ℝ → ℝ) (B : C(ℝ, ℝ))
    (hg : Continuous g) (hpos : ∀ z, 0 ≤ g z)
    (hint : ∀ c : ℝ, Integrable (fun z => g z * Real.exp (B z + c * |z|)))
    (a : ℝ) :
    Integrable (fun z => g z * (z * Real.exp (B z + a * z))) ∧
    HasDerivAt (fun b => ∫ z : ℝ, g z * Real.exp (B z + b * z))
      (∫ z : ℝ, g z * (z * Real.exp (B z + a * z))) a := by
  -- The partition itself is dominated by its absolute-tilt envelope.
  have hi : Integrable (fun z => g z * Real.exp (B z + a * z)) := by
    apply (hint |a|).mono' (by fun_prop)
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hpos z) (Real.exp_pos _).le)]
    apply mul_le_mul_of_nonneg_left _ (hpos z)
    apply Real.exp_le_exp.mpr
    exact add_le_add_right ((le_abs_self (a * z)).trans_eq (abs_mul a z)) _
  -- Pointwise exponential derivatives obey a single integrable bound.
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds a zero_lt_one)
    (Eventually.of_forall (fun _ => by fun_prop)) hi (by fun_prop)
    (ae_of_all _ (fun z b hb => finite_start_order_derivative_bound g B hpos a b z hb))
    (hint (|a| + 2))
  filter_upwards [] with z
  intro b _
  simpa only [id_eq, one_mul, zero_add, mul_comm, mul_left_comm, mul_assoc] using
    ((((hasDerivAt_id b).mul_const z).const_add (B z)).exp).const_mul (g z)

/-- `lm:mono`: the derivative of the positive log partition is the normalized
first boundary moment. -/
theorem finite_start_order_log_partition_hasDerivAt (g : ℝ → ℝ) (B : C(ℝ, ℝ))
    (hg : Continuous g) (hpos : ∀ z, 0 ≤ g z)
    (hint : ∀ c : ℝ, Integrable (fun z => g z * Real.exp (B z + c * |z|)))
    (a : ℝ) (hmass : 0 < ∫ z : ℝ, g z * Real.exp (B z + a * z)) :
    HasDerivAt (fun b => Real.log (∫ z : ℝ, g z * Real.exp (B z + b * z)))
      ((∫ z : ℝ, g z * (z * Real.exp (B z + a * z))) /
        (∫ z : ℝ, g z * Real.exp (B z + a * z))) a := by
  -- Positivity permits the chain rule for the logarithm.
  exact (finite_start_order_partition_hasDerivAt g B hg hpos hint a).2.log hmass.ne'

/-- `lm:mono`: the boundary marginal density identifies the integrable path
coordinate expectation with the normalized first moment. -/
theorem finite_start_order_boundary_moment {α : Type*} [MeasurableSpace α]
    (Q : Measure α) (q : α → ℝ) (hq : Measurable q)
    (B : C(ℝ, ℝ)) (a : ℝ) (g : ℝ → ℝ) (hg : Continuous g)
    (hgp : ∀ z, 0 ≤ g z) (d : ℝ) (hd : 0 < d)
    (hmap : Q.map q = (brownianInitialMeasure B a).withDensity
      (fun z => ENNReal.ofReal (g z / d)))
    (hi : Integrable (fun z => g z * (z * Real.exp (B z + a * z)))) :
    Integrable q Q ∧
      (∫ X, q X ∂Q) = (∫ z : ℝ, g z * (z * Real.exp (B z + a * z))) / d := by
  -- Combine the initial density and the normalized Green boundary density.
  have hρ : Q.map q = volume.withDensity (fun z =>
      ENNReal.ofReal (Real.exp (B z + a * z) * (g z / d))) := by
    rw [hmap, brownianInitialMeasure, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
    apply withDensity_congr_ae
    filter_upwards [] with z
    change ENNReal.ofReal (Real.exp (B z + a * z)) * ENNReal.ofReal (g z / d) = _
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hp (z : ℝ) : 0 ≤ Real.exp (B z + a * z) * (g z / d) :=
    mul_nonneg (Real.exp_pos _).le (div_nonneg (hgp z) hd.le)
  have heq : (fun z => (Real.exp (B z + a * z) * (g z / d)) • z) =
      (fun z => (g z * (z * Real.exp (B z + a * z))) / d) := by
    funext z
    simp only [smul_eq_mul]
    ring
  have hid : Integrable (fun z : ℝ => z) (Q.map q) := by
    rw [hρ, integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (hp _)]
    rw [heq]
    exact hi.div_const d
  refine ⟨(integrable_map_measure (by fun_prop) hq.aemeasurable).mp hid, ?_⟩
  -- Change variables to the boundary coordinate, then integrate its density.
  rw [← integral_map hq.aemeasurable (by fun_prop :
    AEStronglyMeasurable (fun z : ℝ => z) (Q.map q)), hρ,
    integral_withDensity_eq_integral_toReal_smul₀ (by fun_prop)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (hp _)]
  rw [heq, integral_div]

/-- `lm:mono`: symmetric clipping preserves order and is dominated by the
absolute value of the original coordinate. -/
theorem finite_start_order_clip_bounds (n : ℕ) (z : ℝ) :
    |max (-(n : ℝ)) (min (n : ℝ) z)| ≤ |z| ∧
    |max (-(n : ℝ)) (min (n : ℝ) z)| ≤ (n : ℝ) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  constructor
  · rw [abs_le]
    constructor
    · exact le_max_of_le_right (le_min (by linarith [abs_nonneg z]) (neg_abs_le z))
    · exact max_le (by linarith [abs_nonneg z]) ((min_le_right _ _).trans (le_abs_self z))
  · rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- `lm:mono`: integrable coordinates are limits in expectation of their
symmetric bounded clippings. -/
theorem finite_start_order_integral_clip_tendsto {α : Type*} [MeasurableSpace α]
    (Q : Measure α) (q : α → ℝ) (hq : Measurable q) (hi : Integrable q Q) :
    Tendsto (fun n : ℕ => ∫ X, max (-(n : ℝ)) (min (n : ℝ) (q X)) ∂Q)
      atTop (𝓝 (∫ X, q X ∂Q)) := by
  -- Dominated convergence removes clipping using the integrable coordinate.
  apply tendsto_integral_of_dominated_convergence (fun X => |q X|)
    (fun n => ((measurable_const.max (measurable_const.min hq))).aestronglyMeasurable)
    hi.abs
    (fun n => ae_of_all _ (fun X => by
      simpa only [Real.norm_eq_abs] using (finite_start_order_clip_bounds n (q X)).1))
  filter_upwards [] with X
  apply tendsto_const_nhds.congr'
  obtain ⟨N, hN⟩ := exists_nat_gt |q X|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnn : |q X| ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
  rw [min_eq_right ((le_abs_self _).trans hnn), max_eq_right]
  linarith only [neg_abs_le (q X), hnn]

/-- `lm:mono`: bounded increasing test order extends to the integrable
initial coordinate by clipping and dominated convergence. -/
theorem finite_start_order_boundary_expectation_le
    (r t : ℝ) (hrt : r < t) (M N : GreensCDRP.PathLaw r t)
    (horder : ∀ F : GreensCDRP.Path r t → ℝ, Measurable F →
      (∃ C : ℝ, ∀ X, |F X| ≤ C) →
      (∀ X Y, (∀ u, X u ≤ Y u) → F X ≤ F Y) →
      Integrable F M.toMeasure ∧ Integrable F N.toMeasure ∧
        (∫ X, F X ∂M.toMeasure) ≤ ∫ X, F X ∂N.toMeasure)
    (hM : Integrable (fun X => X ⟨r, le_rfl, hrt.le⟩) M.toMeasure)
    (hN : Integrable (fun X => X ⟨r, le_rfl, hrt.le⟩) N.toMeasure) :
    (∫ X, X ⟨r, le_rfl, hrt.le⟩ ∂M.toMeasure) ≤
      ∫ X, X ⟨r, le_rfl, hrt.le⟩ ∂N.toMeasure := by
  have hq : Measurable (fun X : GreensCDRP.Path r t => X ⟨r, le_rfl, hrt.le⟩) :=
    ContinuousMap.measurable_eval _
  -- Apply the accepted stochastic order to each bounded increasing clipping.
  have hn (n : ℕ) := horder
    (fun X => max (-(n : ℝ)) (min (n : ℝ) (X ⟨r, le_rfl, hrt.le⟩)))
    (measurable_const.max (measurable_const.min hq))
    ⟨n, fun X => (finite_start_order_clip_bounds n _).2⟩
    (fun X Y hXY => max_le_max_left _ (min_le_min_left _ (hXY _)))
  -- The two expectations converge under their respective coordinate moments.
  exact le_of_tendsto_of_tendsto
    (finite_start_order_integral_clip_tendsto M.toMeasure _ hq hM)
    (finite_start_order_integral_clip_tendsto N.toMeasure _ hq hN)
    (Eventually.of_forall (fun n => (hn n).2.2))

/-- `lm:mono`: at the initial time the spatial increment is the Brownian
increment plus the tilt times the spatial displacement. -/
theorem finiteStartIncrements_initial_eq
    (z : GreensCDRP.NormalizedGreenFunction) (B : C(ℝ, ℝ))
    (S lam : ℝ) (u : BrownianStartSolution)
    (hu : is_brownian_start_solution z B lam S u) (x y : ℝ) :
    finiteStartIncrements S S le_rfl u
      ((⟨S, le_rfl⟩, x), (⟨S, le_rfl⟩, y)) =
        B y - B x + lam * (y - x) := by
  -- The solution relation fixes both initial values before taking logarithms.
  have hvalue (a : ℝ) : brownianStartValue S u S le_rfl a =
      Real.exp (B a + lam * a) := by
    have h := hu.1 a
    change u.1 (⟨0, le_rfl⟩, a) = Real.exp (B a + lam * a) at h
    simpa only [brownianStartValue, sub_self] using h
  change Real.log (brownianStartValue S u S le_rfl y) -
    Real.log (brownianStartValue S u S le_rfl x) = _
  rw [hvalue y, hvalue x, Real.log_exp, Real.log_exp]
  ring

/-- `lm:mono`: increasing the tilt increases every initial spatial increment
whose endpoints are ordered. -/
theorem finiteStartIncrements_initial_mono
    (z : GreensCDRP.NormalizedGreenFunction) (B : C(ℝ, ℝ))
    (S lam mu : ℝ) (hmu : mu < lam) (u v : BrownianStartSolution)
    (hu : is_brownian_start_solution z B lam S u)
    (hv : is_brownian_start_solution z B mu S v)
    (x y : ℝ) (hxy : x < y) :
    finiteStartIncrements S S le_rfl v
      ((⟨S, le_rfl⟩, x), (⟨S, le_rfl⟩, y)) ≤
    finiteStartIncrements S S le_rfl u
      ((⟨S, le_rfl⟩, x), (⟨S, le_rfl⟩, y)) := by
  -- The shared Brownian increment cancels, leaving the ordered linear tilts.
  rw [finiteStartIncrements_initial_eq z B S mu v hv,
    finiteStartIncrements_initial_eq z B S lam u hu]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hmu.le (sub_pos.mpr hxy).le) _

end KPZErgodicity
