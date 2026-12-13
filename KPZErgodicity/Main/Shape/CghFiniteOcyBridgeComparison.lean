module

public import KPZErgodicity.Main.Shape.CghOcyFiniteDimensionalCoupling
public import KPZErgodicity.Main.Shape.CghOcyTopCurveTransport
public import KPZErgodicity.Main.Shape.CghFiniteOcyInputLaw
public import PathLaws.BrownianBridgeGibbs.AffineRescaling
public import PathLaws.Polymer.OCY.Ensemble
public import PathLaws.Frozen.KM.OCYGibbs.ConditionalTopLaw
public import PathLaws.Frozen.KM.OCYGibbs.FreeTopBridge
public import PathLaws.Frozen.KM.OCYGibbs.IsStochasticallyDominated
public import PathLaws.BrownianBridgeGibbs.Update
public import Mathlib.Probability.Kernel.Disintegration.Integral

@[expose] public section

open KPZHorizon MeasureTheory ProbabilityTheory
open PathLaws.Polymer.OCY
open PathLaws PathLaws.Polymer.SemiDiscrete
open PathLaws.BrownianBridgeGibbs
open scoped NNReal ENNReal BoundedContinuousFunction

namespace KPZErgodicity

/-- Finite evaluations after `affineBridgeRescale` form a bounded continuous
monotone segment test whenever the finite-dimensional test is monotone. -/
theorem affine_bridge_finite_test {a b : ℝ} (c : ℝ≥0) (e u v : ℝ)
    (m : ℕ) (t : Fin m → Set.Icc a b) (f : (Fin m → ℝ) →ᵇ ℝ)
    (hf : Monotone f) :
    ∃ F : C(Set.Icc (e + c * a) (e + c * b), ℝ) →ᵇ ℝ,
      Monotone F ∧ ∀ p, F p = f (fun i => affineBridgeRescale c e u v p (t i)) := by
  -- Restrict the rescaled path to the prescribed finite list of points.
  let F := f.compContinuous ⟨fun p i => affineBridgeRescale c e u v p (t i), by
    apply continuous_pi
    intro i
    exact (continuous_eval_const (t i)).comp (continuous_affineBridgeRescale c e u v)⟩
  refine ⟨F, ?_, fun _ => rfl⟩
  -- Positive spatial rescaling preserves the pointwise path order.
  intro p q hp
  exact hf (fun i => monotone_affineBridgeRescale c e u v hp (t i))

/-- `map_affineBridgeRescale_brownianBridgeLaw` transports each bounded finite
segment test and its integrability to the bridge with transformed endpoints. -/
theorem affine_bridge_finite_integral {a b : ℝ} (hab : a < b)
    (c : ℝ≥0) (hc : 0 < c) (e u v y x : ℝ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (m : ℕ) (t : Fin m → Set.Icc a b) (f : (Fin m → ℝ) →ᵇ ℝ)
    (F : C(Set.Icc (e + c * a) (e + c * b), ℝ) →ᵇ ℝ)
    (hF : ∀ p, F p = f (fun i => affineBridgeRescale c e u v p (t i))) :
    let H : e + (c : ℝ) * a < e + (c : ℝ) * b :=
      add_lt_add_right (mul_lt_mul_of_pos_left hab (by exact_mod_cast hc)) e
    Integrable F (brownianBridgeLaw H y x W : Measure _) ∧
    Integrable (fun p : C(Set.Icc a b, ℝ) => f (fun i => p (t i)))
      (brownianBridgeLaw hab ((Real.sqrt c)⁻¹ * y + u + v * a)
        ((Real.sqrt c)⁻¹ * x + u + v * b) W : Measure _) ∧
    (∫ p, F p ∂(brownianBridgeLaw H y x W : Measure _)) =
      ∫ p : C(Set.Icc a b, ℝ), f (fun i => p (t i)) ∂(brownianBridgeLaw hab
        ((Real.sqrt c)⁻¹ * y + u + v * a)
        ((Real.sqrt c)⁻¹ * x + u + v * b) W : Measure _) := by
  dsimp only
  let Q : C(Set.Icc a b, ℝ) →ᵇ ℝ := f.compContinuous ⟨fun p i => p (t i), by
    apply continuous_pi
    intro i
    exact continuous_eval_const (t i)⟩
  -- The affine map sends the original bridge law to the transformed bridge.
  have hmap := map_affineBridgeRescale_brownianBridgeLaw hab c hc e u v y x W W hW hW
  have hQ : (fun p : C(Set.Icc a b, ℝ) => f (fun i => p (t i))) = Q := by
    funext p
    rfl
  rw [hQ]
  refine ⟨F.integrable _, Q.integrable _, ?_⟩
  -- Change variables in the bridge integral and identify the finite test.
  rw [← hmap, integral_map (continuous_affineBridgeRescale c e u v).measurable.aemeasurable
    Q.continuous.measurable.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with p
  exact hF p

/-- Finite exterior evaluations, including the two endpoints, define a bounded
nonnegative test of `exteriorRestriction` after an affine height change. -/
theorem affine_ocy_exterior_test (N : ℕ) (a b : ℝ) (j k : ℕ)
    (x : Fin j → {t : PositiveTime // t.1 ≤ a})
    (y : Fin k → {t : PositiveTime // b ≤ t.1})
    (x' : Fin j → ℝ) (y' : Fin k → ℝ) (s u v : ℝ)
    (g : ((Fin j → ℝ) × (Fin k → ℝ)) →ᵇ ℝ) (hg : ∀ z, 0 ≤ g z) :
    ∃ G : ExteriorPaths N a b →ᵇ ℝ, (∀ z, 0 ≤ G z) ∧ ∀ z,
      G z = g (fun i => s * z.2.1 (x i) + u + v * x' i,
        fun i => s * z.2.2 (y i) + u + v * y' i) := by
  -- Each entry is an evaluation of the appropriate exterior path.
  let H : C(ExteriorPaths N a b, (Fin j → ℝ) × (Fin k → ℝ)) :=
    ⟨fun z => (fun i => s * z.2.1 (x i) + u + v * x' i,
      fun i => s * z.2.2 (y i) + u + v * y' i), by
        apply Continuous.prodMk
        · apply continuous_pi
          intro i
          exact ((continuous_eval_const (x i)).comp (continuous_fst.comp continuous_snd)).const_mul s |>.add_const u |>.add_const (v * x' i)
        · apply continuous_pi
          intro i
          exact ((continuous_eval_const (y i)).comp (continuous_snd.comp continuous_snd)).const_mul s |>.add_const u |>.add_const (v * y' i)⟩
  -- Composition preserves boundedness and the nonnegative range.
  refine ⟨g.compContinuous H, fun z => hg (H z), fun _ => rfl⟩

/-- The finite dilated rows are pinned at zero almost surely, by
`IsTwoSidedBrownianReal.aemeasurable_and_zero_provider`. -/
theorem ae_unit_temperature_rows_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℤ → Ω → C(ℝ, ℝ))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P)
    (γ : InverseTemperature) (m : ℕ) :
    ∀ᵐ ω ∂P, ∀ i : Fin (m + 1),
      unitTemperatureRows (fun r => B r ω) γ ((i.1 : ℤ) + 1) 0 = 0 := by
  -- Intersect the finitely many zero-pinning events and evaluate the scaling.
  have hzero : ∀ᵐ ω ∂P, ∀ i : Fin (m + 1), B (i.1 : ℤ) ω 0 = 0 := by
    exact ae_all_iff.mpr (fun i => (hB (i.1 : ℤ)).aemeasurable_and_zero_provider.2)
  filter_upwards [hzero] with ω hω i
  simp only [unitTemperatureRows, ContinuousMap.coe_mk, zero_div, add_sub_cancel_right,
    hω i, mul_zero]

/-- The top segment and exterior restriction used in `conditionalTopLaw` are
measurable functions of the OCY Brownian input. -/
theorem measurable_ocy_segment_exterior (N : ℕ) (T : OCYTransform N)
    (a b : ℝ) (ha : 0 < a) :
    Measurable (fun w => topSegment N a b ha (T.1 w)) ∧
    Measurable (fun w => exteriorRestriction N a b (T.1 w)) := by
  let : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
  let : LocallyCompactSpace {t : PositiveTime // t.1 ≤ a} :=
    (isClosed_le continuous_subtype_val continuous_const).locallyCompactSpace
  let : LocallyCompactSpace {t : PositiveTime // b ≤ t.1} :=
    (isClosed_le continuous_const continuous_subtype_val).locallyCompactSpace
  have hT := measurable_ocy_transform_provider N T
  -- Each restricted curve is measurable by its point evaluations.
  have hsegment : Measurable (fun η : EnsemblePaths N => topSegment N a b ha η) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (ContinuousMap.measurable_eval (⟨t.1, ha.trans_le t.2.1⟩ : PositiveTime)).comp
      (measurable_pi_apply (0 : Fin (N + 1)))
  have hleft : Measurable (fun η : EnsemblePaths N =>
      (exteriorRestriction N a b η).2.1) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (ContinuousMap.measurable_eval t.1).comp (measurable_pi_apply 0)
  have hright : Measurable (fun η : EnsemblePaths N =>
      (exteriorRestriction N a b η).2.2) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    exact (ContinuousMap.measurable_eval t.1).comp (measurable_pi_apply 0)
  have hlower : Measurable (fun η : EnsemblePaths N =>
      (exteriorRestriction N a b η).1) := by
    apply Measurable.of_eval
    intro i
    exact measurable_pi_apply i.succ
  exact ⟨hsegment.comp hT, (hlower.prodMk (hleft.prodMk hright)).comp hT⟩

/-- Weighted disintegration of `conditionalTopLaw` for the Brownian input law.
The bounded tests can have either sign. -/
theorem ocy_weighted_conditional_integral (N : ℕ) (T : OCYTransform N)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (a b : ℝ) (ha : 0 < a)
    (g : ExteriorPaths N a b →ᵇ ℝ) (f : SegmentPaths a b →ᵇ ℝ) :
    (∀ w, Integrable f (conditionalTopLaw N a b ha T W w)) ∧
    Integrable (fun w => g (exteriorRestriction N a b (T.1 w)) *
      (∫ v, f v ∂conditionalTopLaw N a b ha T W w)) (brownianInputLaw N W) ∧
    Integrable (fun w => g (exteriorRestriction N a b (T.1 w)) *
      f (topSegment N a b ha (T.1 w))) (brownianInputLaw N W) ∧
    (∫ w, g (exteriorRestriction N a b (T.1 w)) *
      (∫ v, f v ∂conditionalTopLaw N a b ha T W w) ∂brownianInputLaw N W) =
    ∫ w, g (exteriorRestriction N a b (T.1 w)) *
      f (topSegment N a b ha (T.1 w)) ∂brownianInputLaw N W := by
  let : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
  let : LocallyCompactSpace {t : PositiveTime // t.1 ≤ a} :=
    (isClosed_le continuous_subtype_val continuous_const).locallyCompactSpace
  let : LocallyCompactSpace {t : PositiveTime // b ≤ t.1} :=
    (isClosed_le continuous_const continuous_subtype_val).locallyCompactSpace
  let O := fun w => exteriorRestriction N a b (T.1 w)
  let V := fun w => topSegment N a b ha (T.1 w)
  let μ := brownianInputLaw N W
  let κ := condDistrib V O μ
  have hV : Measurable V := (measurable_ocy_segment_exterior N T a b ha).1
  have hO : Measurable O := (measurable_ocy_segment_exterior N T a b ha).2
  -- Boundedness of the tests controls both weighted integrands.
  have hA : StronglyMeasurable (fun q => ∫ v, f v ∂κ q) := by
    have hf : StronglyMeasurable (fun p : ExteriorPaths N a b × SegmentPaths a b => f p.2) :=
      f.continuous.measurable.stronglyMeasurable.comp_measurable measurable_snd
    exact hf.integral_condDistrib
  have hleft : Integrable (fun w => g (O w) * (∫ v, f v ∂κ (O w))) μ := by
    apply Integrable.mono' (integrable_const (‖g‖ * ‖f‖))
      ((g.continuous.measurable.comp hO).aestronglyMeasurable.mul
        ((hA.comp_measurable hO).aestronglyMeasurable))
    filter_upwards [] with w
    change ‖g (O w) * (∫ v, f v ∂κ (O w))‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (g.norm_coe_le_norm _) (f.norm_integral_le_norm _) (norm_nonneg _) (norm_nonneg _)
  have hright : Integrable (fun w => g (O w) * f (V w)) μ := by
    apply Integrable.mono' (integrable_const (‖g‖ * ‖f‖))
      ((g.continuous.measurable.comp hO).aestronglyMeasurable.mul
        ((f.continuous.measurable.comp hV).aestronglyMeasurable))
    filter_upwards [] with w
    change ‖g (O w) * f (V w)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (g.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  have hpoint (w : InputPaths N) : Integrable f (conditionalTopLaw N a b ha T W w) := by
    change Integrable f (κ (O w))
    exact f.integrable (μ := κ (O w))
  refine ⟨hpoint, hleft, hright, ?_⟩
  let G := (g.compContinuous ⟨Prod.fst, continuous_fst⟩) *
    (f.compContinuous ⟨Prod.snd, continuous_snd⟩)
  -- Disintegrate the joint distribution of exterior and segment.
  change (∫ w, g (O w) * (∫ v, f v ∂κ (O w)) ∂μ) = _
  calc
    _ = ∫ q, g q * (∫ v, f v ∂κ q) ∂μ.map O := by
      rw [integral_map hO.aemeasurable]
      exact ((g.continuous.measurable.stronglyMeasurable).mul
        (f.continuous.measurable.stronglyMeasurable.comp_measurable measurable_snd |> StronglyMeasurable.integral_condDistrib)).aestronglyMeasurable
    _ = ∫ q, ∫ v, G (q, v) ∂κ q ∂μ.map O := by
      apply integral_congr_ae
      filter_upwards [] with q
      simp only [G, BoundedContinuousFunction.coe_mul, Pi.mul_apply,
        BoundedContinuousFunction.coe_compContinuous, Function.comp_apply,
        ContinuousMap.coe_mk, integral_const_mul]
    _ = ∫ z, G z ∂(μ.map O ⊗ₘ κ) :=
      (Measure.integral_compProd (G.integrable (μ := μ.map O ⊗ₘ κ))).symm
    _ = _ := by
      rw [compProd_map_condDistrib hO.aemeasurable hV.aemeasurable]
      rw [integral_map (hO.prodMk hV).aemeasurable G.continuous.measurable.aestronglyMeasurable]
      rfl

/-- An exterior-weighted form of the conditional OCY order, using
`conditionalTopLaw` and `freeTopBridge`. The segment test may be signed. -/
theorem ocy_weighted_bridge_comparison (N : ℕ) (T : OCYTransform N)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hcomp : ∀ᵐ w ∂brownianInputLaw N W,
      PathLaws.is_stochastically_dominated
        (freeTopBridge N a b ha hab W (T.1 w) : Measure (SegmentPaths a b))
        (conditionalTopLaw N a b ha T W w))
    (g : ExteriorPaths N a b →ᵇ ℝ) (hg : ∀ q, 0 ≤ g q)
    (f : SegmentPaths a b →ᵇ ℝ) (hf : Monotone f) :
    (∀ w, Integrable f (freeTopBridge N a b ha hab W (T.1 w) : Measure (SegmentPaths a b))) ∧
    Integrable (fun w => g (exteriorRestriction N a b (T.1 w)) *
      (∫ v, f v ∂(freeTopBridge N a b ha hab W (T.1 w) : Measure (SegmentPaths a b))))
      (brownianInputLaw N W) ∧
    Integrable (fun w => g (exteriorRestriction N a b (T.1 w)) *
      f (topSegment N a b ha (T.1 w))) (brownianInputLaw N W) ∧
    (∫ w, g (exteriorRestriction N a b (T.1 w)) *
      (∫ v, f v ∂(freeTopBridge N a b ha hab W (T.1 w) : Measure (SegmentPaths a b)))
        ∂brownianInputLaw N W) ≤
    ∫ w, g (exteriorRestriction N a b (T.1 w)) *
      f (topSegment N a b ha (T.1 w)) ∂brownianInputLaw N W := by
  let : LocallyCompactSpace PositiveTime := isOpen_Ioi.locallyCompactSpace
  let : LocallyCompactSpace {t : PositiveTime // t.1 ≤ a} :=
    (isClosed_le continuous_subtype_val continuous_const).locallyCompactSpace
  let : LocallyCompactSpace {t : PositiveTime // b ≤ t.1} :=
    (isClosed_le continuous_const continuous_subtype_val).locallyCompactSpace
  let O := fun w => exteriorRestriction N a b (T.1 w)
  let μ := brownianInputLaw N W
  let A := fun w => ∫ v, f v ∂(freeTopBridge N a b ha hab W (T.1 w) : Measure (SegmentPaths a b))
  let D := fun w => ∫ v, f v ∂conditionalTopLaw N a b ha T W w
  have hO : Measurable O := (measurable_ocy_segment_exterior N T a b ha).2
  -- The endpoints are measurable evaluations of the transformed top curve.
  have hT := measurable_ocy_transform_provider N T
  have hstart : Measurable (fun w => T.1 w 0 ⟨a, ha⟩) :=
    (ContinuousMap.measurable_eval (⟨a, ha⟩ : PositiveTime)).comp
      ((measurable_pi_apply (0 : Fin (N + 1))).comp hT)
  have hend : Measurable (fun w => T.1 w 0 ⟨b, ha.trans hab⟩) :=
    (ContinuousMap.measurable_eval (⟨b, ha.trans hab⟩ : PositiveTime)).comp
      ((measurable_pi_apply (0 : Fin (N + 1))).comp hT)
  have hA : Measurable A := by
    exact ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).comp
      (PathLaws.BrownianBridgeGibbs.continuous_brownianBridgeLaw hab W)).measurable.comp
        (hstart.prodMk hend)
  -- The free-bridge expectation is bounded uniformly by the test norm.
  have hfree : Integrable (fun w => g (O w) * A w) μ := by
    apply Integrable.mono' (integrable_const (‖g‖ * ‖f‖))
      ((g.continuous.measurable.comp hO).aestronglyMeasurable.mul hA.aestronglyMeasurable)
    filter_upwards [] with w
    change ‖g (O w) * A w‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (g.norm_coe_le_norm _) (f.norm_integral_le_norm _) (norm_nonneg _) (norm_nonneg _)
  have hdis := ocy_weighted_conditional_integral N T W a b ha g f
  refine ⟨fun w => f.integrable (μ := (freeTopBridge N a b ha hab W (T.1 w) : Measure _)),
    hfree, hdis.2.2.1, ?_⟩
  -- Multiply the conditional comparison by the nonnegative exterior weight.
  have hle : ∀ᵐ w ∂μ, g (O w) * A w ≤ g (O w) * D w := by
    filter_upwards [hcomp] with w hw
    have hfbound : ∃ C : ℝ, ∀ p, |f p| ≤ C :=
      ⟨‖f‖, fun p => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm p⟩
    exact mul_le_mul_of_nonneg_left (hw f f.continuous.measurable hfbound hf).2.2 (hg _)
  have hint := integral_mono_ae hfree hdis.2.1 hle
  exact hint.trans_eq hdis.2.2.2

/-- The clock in `rescaled_ocy_top_curve_eq_ensemble` has slope `d^(2/3)`
at the weak temperature of H `thm:OCYtoSHE`. -/
theorem cgh_weak_temperature_clock (N : ℕ+) (d : Set.Ioi (0 : ℝ)) (x : ℝ) :
    (ocyWeakTemperature N).1 ^ 2 *
      ocyBrownianCoordinate N d ((d : ℝ) ^ (2 / 3 : ℝ) * x) =
    Real.sqrt (N : ℝ) * d + (d : ℝ) ^ (2 / 3 : ℝ) * x := by
  -- The square of the weak temperature is the inverse square root of N.
  have hn : (0 : ℝ) < N := by exact_mod_cast N.2
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.2 hn
  have hsq : (ocyWeakTemperature N).1 ^ 2 = (Real.sqrt (N : ℝ))⁻¹ := by
    change ((N : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, Real.sqrt_eq_rpow,
      ← Real.rpow_neg hn.le]
    congr 1
    norm_num
  -- Expand the clock and cancel the positive square root.
  rw [hsq]
  unfold ocyBrownianCoordinate
  have hroot := Real.sq_sqrt hn.le
  field_simp
  nlinarith [congrArg (fun z : ℝ => (d : ℝ) * z) hroot]

/-- The height factor in `rescaled_ocy_top_curve_eq_ensemble` is the inverse
square root of the clock slope, as in CGH `eq:Upsilon`. -/
theorem cgh_clock_inverse_sqrt (d : Set.Ioi (0 : ℝ)) :
    (Real.sqrt ((d : ℝ) ^ (2 / 3 : ℝ)))⁻¹ =
      (d : ℝ) ^ (-(1 / 3 : ℝ)) := by
  -- Multiply the two exponents, then invert the resulting real power.
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul d.2.le, ← Real.rpow_neg d.2.le]
  congr 1
  norm_num

/-- At weak temperature, `rescaled_ocy_top_curve_eq_ensemble` uses the affine
clock and height correction of CGH `eq:Upsilon`. -/
theorem cgh_weak_temperature_top_curve (N : ℕ+) (d : Set.Ioi (0 : ℝ))
    (B : Environment) (f : C(ocyTopDomain N d, ℝ))
    (hf : is_rescaled_ocy_top_curve N d B (ocyWeakTemperature N) f)
    (T : OCYTransform (ocyJumpCount N d))
    (hB : ∀ i : Fin (ocyJumpCount N d + 1),
      unitTemperatureRows B (ocyWeakTemperature N) ((i.1 : ℤ) + 1) 0 = 0)
    (x : ocyTopDomain N d) :
    f x = (d : ℝ) ^ (-(1 / 3 : ℝ)) *
      T.1 (reversedRows (ocyJumpCount N d)
        (fun r => unitTemperatureRows B (ocyWeakTemperature N) (r + 1))) 0
        ⟨Real.sqrt (N : ℝ) * d + (d : ℝ) ^ (2 / 3 : ℝ) * x.1, by
          rw [← cgh_weak_temperature_clock N d x.1]
          exact mul_pos (sq_pos_of_pos (ocyWeakTemperature N).2) x.2⟩ +
      (d : ℝ) ^ (-(1 / 3 : ℝ)) *
        (Real.log (Real.sqrt (N : ℝ)) -
          (N : ℝ) * (1 + (ocyWeakTemperature N).1 ^ 2 / 2) * (d : ℝ) -
          (ocyJumpCount N d : ℝ) * Real.log ((ocyWeakTemperature N).1 ^ 2) + (d : ℝ) / 24) +
      (-(d : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt (N : ℝ) *
        (1 + (ocyWeakTemperature N).1 ^ 2 / 2) * (d : ℝ) ^ (2 / 3 : ℝ)) * x.1 := by
  -- Substitute the weak-temperature clock into the established curve identity.
  simpa only [cgh_weak_temperature_clock] using
    rescaled_ocy_top_curve_eq_ensemble N d B (ocyWeakTemperature N) f hf T hB x

/-- The identity `cgh_weak_temperature_top_curve` holds simultaneously at all
valid points of the actual prelimit profile, by Brownian row pinning. -/
theorem ae_cgh_weak_temperature_top_curve {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (N : ℕ+) (d : Set.Ioi (0 : ℝ))
    (B : ℤ → Ω → C(ℝ, ℝ)) (hB : ∀ r, IsTwoSidedBrownianReal (B r) P)
    (H : Ω → C(ocyTopDomain N d, ℝ))
    (hH : ∀ᵐ ω ∂P, is_rescaled_ocy_top_curve N d (fun r => B r ω)
      (ocyWeakTemperature N) (H ω)) (T : OCYTransform (ocyJumpCount N d)) :
    ∀ᵐ ω ∂P, ∀ x : ocyTopDomain N d,
    H ω x = (d : ℝ) ^ (-(1 / 3 : ℝ)) *
      T.1 (reversedRows (ocyJumpCount N d)
        (fun r => unitTemperatureRows (fun j => B j ω) (ocyWeakTemperature N) (r + 1))) 0
        ⟨Real.sqrt (N : ℝ) * d + (d : ℝ) ^ (2 / 3 : ℝ) * x.1, by
          rw [← cgh_weak_temperature_clock N d x.1]
          exact mul_pos (sq_pos_of_pos (ocyWeakTemperature N).2) x.2⟩ +
      (d : ℝ) ^ (-(1 / 3 : ℝ)) *
        (Real.log (Real.sqrt (N : ℝ)) -
          (N : ℝ) * (1 + (ocyWeakTemperature N).1 ^ 2 / 2) * (d : ℝ) -
          (ocyJumpCount N d : ℝ) * Real.log ((ocyWeakTemperature N).1 ^ 2) + (d : ℝ) / 24) +
      (-(d : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt (N : ℝ) *
        (1 + (ocyWeakTemperature N).1 ^ 2 / 2) * (d : ℝ) ^ (2 / 3 : ℝ)) * x.1 := by
  -- Intersect the profile identity with simultaneous pinning of the finite rows.
  filter_upwards [hH, ae_unit_temperature_rows_zero P B hB (ocyWeakTemperature N)
    (ocyJumpCount N d)] with ω hω hzero x
  exact cgh_weak_temperature_top_curve N d (fun r => B r ω) (H ω) hω T hzero x

/-- The finite tests and literal bridge used in `cgh_weak_temperature_top_curve`
are integrable for every measurable prelimit profile. -/
theorem cgh_finite_test_integrable {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (N : ℕ+) (d : Set.Ioi (0 : ℝ))
    (H : Ω → C(ocyTopDomain N d, ℝ)) (hH : Measurable H)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (a b : ℝ) (hab : a < b)
    (j k m : ℕ) (x : Fin j → Set.Iic a) (y : Fin k → Set.Ici b)
    (t : Fin m → Set.Icc a b)
    (hx : ∀ i, (x i).1 ∈ ocyTopDomain N d)
    (hy : ∀ i, (y i).1 ∈ ocyTopDomain N d)
    (ht : ∀ i, (t i).1 ∈ ocyTopDomain N d)
    (ha : a ∈ ocyTopDomain N d) (hb : b ∈ ocyTopDomain N d)
    (g : ((Fin j → ℝ) × (Fin k → ℝ)) →ᵇ ℝ) (f : (Fin m → ℝ) →ᵇ ℝ) :
    (∀ ω, Integrable (fun p : C(Set.Icc a b, ℝ) => f (fun i => p (t i)))
      (brownianBridgeLaw hab (H ω ⟨a, ha⟩) (H ω ⟨b, hb⟩) W : Measure _)) ∧
    Integrable (fun ω => g (fun i => H ω ⟨(x i).1, hx i⟩,
        fun i => H ω ⟨(y i).1, hy i⟩) *
      (∫ p, f (fun i => p (t i)) ∂(brownianBridgeLaw hab
        (H ω ⟨a, ha⟩) (H ω ⟨b, hb⟩) W : Measure C(Set.Icc a b, ℝ)))) P ∧
    Integrable (fun ω => g (fun i => H ω ⟨(x i).1, hx i⟩,
        fun i => H ω ⟨(y i).1, hy i⟩) *
      f (fun i => H ω ⟨(t i).1, ht i⟩)) P := by
  -- The finite evaluation map makes the segment test bounded and continuous.
  let F : C(Set.Icc a b, ℝ) →ᵇ ℝ := f.compContinuous ⟨fun p i => p (t i), by
    apply continuous_pi
    intro i
    exact continuous_eval_const (t i)⟩
  let G : C(ocyTopDomain N d, ℝ) →ᵇ ℝ := g.compContinuous
    ⟨fun p => (fun i => p ⟨(x i).1, hx i⟩, fun i => p ⟨(y i).1, hy i⟩), by
      apply Continuous.prodMk
      · apply continuous_pi
        intro i
        exact continuous_eval_const _
      · apply continuous_pi
        intro i
        exact continuous_eval_const _⟩
  let I : C(ocyTopDomain N d, ℝ) →ᵇ ℝ := f.compContinuous
    ⟨fun p i => p ⟨(t i).1, ht i⟩, by
      apply continuous_pi
      intro i
      exact continuous_eval_const _⟩
  let A : C(ocyTopDomain N d, ℝ) → ℝ := fun p =>
    ∫ q, F q ∂(brownianBridgeLaw hab (p ⟨a, ha⟩) (p ⟨b, hb⟩) W : Measure _)
  -- The literal free bridge depends continuously on its two endpoints.
  have hA : Continuous A :=
    (ProbabilityMeasure.continuous_integral_boundedContinuousFunction F).comp
      ((continuous_brownianBridgeLaw hab W).comp
        ((continuous_eval_const (⟨a, ha⟩ : ocyTopDomain N d)).prodMk
          (continuous_eval_const (⟨b, hb⟩ : ocyTopDomain N d))))
  have hleft : Integrable (fun ω => G (H ω) * A (H ω)) P := by
    apply Integrable.mono' (integrable_const (‖G‖ * ‖F‖))
      ((G.continuous.measurable.comp hH).aestronglyMeasurable.mul
        (hA.measurable.comp hH).aestronglyMeasurable)
    filter_upwards [] with ω
    change ‖G (H ω) * A (H ω)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (G.norm_coe_le_norm _) (F.norm_integral_le_norm _)
      (norm_nonneg _) (norm_nonneg _)
  -- The observed interior evaluation is a bounded measurable product.
  have hright : Integrable (fun ω => G (H ω) * I (H ω)) P := by
    apply Integrable.mono' (integrable_const (‖G‖ * ‖I‖))
      ((G.continuous.measurable.comp hH).aestronglyMeasurable.mul
        (I.continuous.measurable.comp hH).aestronglyMeasurable)
    filter_upwards [] with ω
    change ‖G (H ω) * I (H ω)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (G.norm_coe_le_norm _) (I.norm_coe_le_norm _)
      (norm_nonneg _) (norm_nonneg _)
  refine ⟨?_, hleft, hright⟩
  intro ω
  convert F.integrable (μ := (brownianBridgeLaw hab
    (H ω ⟨a, ha⟩) (H ω ⟨b, hb⟩) W : Measure C(Set.Icc a b, ℝ))) using 1
  funext p
  rfl

/-- Finite CGH `eq:Upsilon` bridge order from the OCY conditional comparison,
with integrability for the actual prelimit tests. -/
theorem cgh_finite_ocy_bridge_comparison
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : ℕ+) (d : Set.Ioi (0 : ℝ)) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (hcomp : ∀ (n : ℕ) (T : OCYTransform n) (V : ProbabilityMeasure C(ℝ≥0, ℝ)),
      IsBrownianReal (fun t w => w t) (V : Measure C(ℝ≥0, ℝ)) →
      ∀ (A B : ℝ) (hA : 0 < A) (hAB : A < B), ∀ᵐ w ∂brownianInputLaw n V,
        PathLaws.is_stochastically_dominated
          (freeTopBridge n A B hA hAB V (T.1 w) : Measure (SegmentPaths A B))
          (conditionalTopLaw n A B hA T V w))
    (rows : ℤ → Ω → C(ℝ, ℝ)) (H : Ω → C(ocyTopDomain N d, ℝ))
    (hrows : ∀ r, Measurable (rows r)) (hB : ∀ r, IsTwoSidedBrownianReal (rows r) P)
    (hind : iIndepFun rows P) (hH : Measurable H)
    (hcurve : ∀ᵐ ω ∂P, is_rescaled_ocy_top_curve N d (fun r => rows r ω)
      (ocyWeakTemperature N) (H ω))
    (a b : ℝ) (hab : a < b) (j k m : ℕ)
    (x : Fin j → Set.Iic a) (y : Fin k → Set.Ici b) (t : Fin m → Set.Icc a b)
    (hx : ∀ i, (x i).1 ∈ ocyTopDomain N d) (hy : ∀ i, (y i).1 ∈ ocyTopDomain N d)
    (ht : ∀ i, (t i).1 ∈ ocyTopDomain N d)
    (ha : a ∈ ocyTopDomain N d) (hb : b ∈ ocyTopDomain N d)
    (g : ((Fin j → ℝ) × (Fin k → ℝ)) →ᵇ ℝ) (hg : ∀ z, 0 ≤ g z)
    (f : (Fin m → ℝ) →ᵇ ℝ) (hf : Monotone f) :
    let G := fun ω => g (fun i => H ω ⟨(x i).1, hx i⟩, fun i => H ω ⟨(y i).1, hy i⟩)
    let F := fun p : C(Set.Icc a b, ℝ) => f (fun i => p (t i))
    let bridge := fun ω => (brownianBridgeLaw hab (H ω ⟨a, ha⟩) (H ω ⟨b, hb⟩) W :
      Measure C(Set.Icc a b, ℝ))
    (∀ ω, Integrable F (bridge ω)) ∧
    Integrable (fun ω => G ω * (∫ p, F p ∂bridge ω)) P ∧
    Integrable (fun ω => G ω * f (fun i => H ω ⟨(t i).1, ht i⟩)) P ∧
    (∫ ω, G ω * (∫ p, F p ∂bridge ω) ∂P) ≤
      ∫ ω, G ω * f (fun i => H ω ⟨(t i).1, ht i⟩) ∂P := by
  dsimp only
  -- The measurable profile gives integrability on the whole probability space.
  obtain ⟨hpoint, hleft, hright⟩ :=
    cgh_finite_test_integrable P N d H hH W a b hab j k m x y t hx hy ht ha hb g f
  refine ⟨hpoint, hleft, hright, ?_⟩
  -- Choose the proved OCY transform and use the affine clock on the valid domain.
  let n := ocyJumpCount N d
  obtain ⟨S, hS, _⟩ := existsUnique_ocy_transform_provider n
  let T : OCYTransform n := ⟨S, hS⟩
  let c : ℝ≥0 := ⟨(d : ℝ) ^ (2 / 3 : ℝ), (Real.rpow_pos_of_pos d.2 _).le⟩
  have hc : 0 < c := by exact_mod_cast Real.rpow_pos_of_pos d.2 (2 / 3 : ℝ)
  let e := Real.sqrt (N : ℝ) * (d : ℝ)
  let γ := ocyWeakTemperature N
  let u := (d : ℝ) ^ (-(1 / 3 : ℝ)) * (Real.log (Real.sqrt (N : ℝ)) -
    (N : ℝ) * (1 + γ.1 ^ 2 / 2) * (d : ℝ) -
    (n : ℝ) * Real.log (γ.1 ^ 2) + (d : ℝ) / 24)
  let v := -(d : ℝ) ^ (-(1 / 3 : ℝ)) * Real.sqrt (N : ℝ) * (1 + γ.1 ^ 2 / 2) * c
  let R := fun ω => reversedRows n (fun r => unitTemperatureRows (fun j => rows j ω) γ (r + 1))
  have hpos (z : ocyTopDomain N d) : 0 < e + (c : ℝ) * z.1 := by
    change 0 < Real.sqrt (N : ℝ) * d + (d : ℝ) ^ (2 / 3 : ℝ) * z.1
    rw [← cgh_weak_temperature_clock]
    exact mul_pos (sq_pos_of_pos γ.2) z.2
  have hA := hpos ⟨a, ha⟩
  have hAB := add_lt_add_right (mul_lt_mul_of_pos_left hab (show 0 < (c : ℝ) by exact_mod_cast hc)) e
  -- Turn the exterior and interior samples into tests of the original OCY paths.
  let X (i : Fin j) : {z : PositiveTime // z.1 ≤ e + c * a} :=
    ⟨⟨e + c * (x i).1, hpos ⟨_, hx i⟩⟩,
      add_le_add_right (mul_le_mul_of_nonneg_left (x i).2 c.coe_nonneg) e⟩
  let Y (i : Fin k) : {z : PositiveTime // e + c * b ≤ z.1} :=
    ⟨⟨e + c * (y i).1, hpos ⟨_, hy i⟩⟩,
      add_le_add_right (mul_le_mul_of_nonneg_left (y i).2 c.coe_nonneg) e⟩
  obtain ⟨G, hG, hGval⟩ := affine_ocy_exterior_test n _ _ j k X Y
    (fun i => (x i).1) (fun i => (y i).1) (Real.sqrt c)⁻¹ u v g hg
  obtain ⟨F, hF, hFval⟩ := affine_bridge_finite_test c e u v m t f hf
  -- Apply conditional domination and disintegration under the reversed input law.
  have ⟨_, hL, hI, hle⟩ := ocy_weighted_bridge_comparison n T W _ _ hA hAB
    (hcomp n T W hW _ _ hA hAB) G hG F hF
  have ⟨hR, hmap⟩ := cgh_finite_ocy_input_law P rows hrows hB hind γ n W hW
  -- Identify all actual samples, including the random bridge endpoints, on one event.
  have hvals : ∀ᵐ ω ∂P, ∀ z : ocyTopDomain N d,
      H ω z = (Real.sqrt c)⁻¹ * T.1 (R ω) 0 ⟨_, hpos z⟩ + u + v * z.1 := by
    filter_upwards [ae_cgh_weak_temperature_top_curve P N d rows hB H hcurve T] with ω hω z
    rw [show (Real.sqrt c)⁻¹ = (d : ℝ) ^ (-(1 / 3 : ℝ)) from cgh_clock_inverse_sqrt d]
    exact hω z
  have hweight : ∀ᵐ ω ∂P, G (exteriorRestriction n _ _ (T.1 (R ω))) =
      g (fun i => H ω ⟨(x i).1, hx i⟩, fun i => H ω ⟨(y i).1, hy i⟩) := by
    filter_upwards [hvals] with ω hω
    rw [hGval]
    apply congrArg g
    exact Prod.ext (funext fun i => (hω ⟨_, hx i⟩).symm) (funext fun i => (hω ⟨_, hy i⟩).symm)
  -- Pull back both integrals along the reversed rows and identify their integrands.
  rw [← hmap] at hle hL hI
  rw [integral_map hR.aemeasurable hL.aestronglyMeasurable,
    integral_map hR.aemeasurable hI.aestronglyMeasurable] at hle
  refine le_trans (le_of_eq ?_) (hle.trans_eq ?_)
  · apply integral_congr_ae
    filter_upwards [hvals, hweight] with ω hω hw
    -- Rescale the free bridge with the two actual profile endpoints.
    have hbridge := (affine_bridge_finite_integral hab c hc e u v
      (T.1 (R ω) 0 ⟨_, hA⟩) (T.1 (R ω) 0 ⟨_, hA.trans hAB⟩) W hW m t f F hFval).2.2
    rw [hω ⟨a, ha⟩, hω ⟨b, hb⟩, hw]
    exact congrArg (_ * ·) hbridge.symm
  · apply integral_congr_ae
    filter_upwards [hvals, hweight] with ω hω hw
    -- The observed top segment uses the same affine clock at each sample.
    rw [hw, hFval]
    exact congrArg (fun z => _ * f z) (funext fun i => (hω ⟨_, ht i⟩).symm)

/-- The finite CGH `eq:Upsilon` comparison supplies the eventual weighted
inequality for any tail on which the endpoints and samples are defined. -/
theorem eventually_cgh_finite_ocy_bridge_comparison
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (d : Set.Ioi (0 : ℝ)) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (hcomp : ∀ (n : ℕ) (T : OCYTransform n) (V : ProbabilityMeasure C(ℝ≥0, ℝ)),
      IsBrownianReal (fun t w => w t) (V : Measure C(ℝ≥0, ℝ)) →
      ∀ (A B : ℝ) (hA : 0 < A) (hAB : A < B), ∀ᵐ w ∂brownianInputLaw n V,
        PathLaws.is_stochastically_dominated
          (freeTopBridge n A B hA hAB V (T.1 w) : Measure (SegmentPaths A B))
          (conditionalTopLaw n A B hA T V w))
    (rows : ℕ+ → ℤ → Ω → C(ℝ, ℝ)) (HN : (N : ℕ+) → Ω → C(ocyTopDomain N d, ℝ))
    (hrows : ∀ N r, Measurable (rows N r))
    (hB : ∀ N r, IsTwoSidedBrownianReal (rows N r) P)
    (hind : ∀ N, iIndepFun (rows N) P) (hH : ∀ N, Measurable (HN N))
    (hcurve : ∀ N, ∀ᵐ ω ∂P, is_rescaled_ocy_top_curve N d (fun r => rows N r ω)
      (ocyWeakTemperature N) (HN N ω))
    (a b : ℝ) (hab : a < b) (j k m : ℕ)
    (x : Fin j → Set.Iic a) (y : Fin k → Set.Ici b) (t : Fin m → Set.Icc a b)
    (N₀ : ℕ+) (hx : ∀ N : {N : ℕ+ // N₀ ≤ N}, ∀ i, (x i).1 ∈ ocyTopDomain N.1 d)
    (hy : ∀ N : {N : ℕ+ // N₀ ≤ N}, ∀ i, (y i).1 ∈ ocyTopDomain N.1 d)
    (ht : ∀ N : {N : ℕ+ // N₀ ≤ N}, ∀ i, (t i).1 ∈ ocyTopDomain N.1 d)
    (ha : ∀ N : {N : ℕ+ // N₀ ≤ N}, a ∈ ocyTopDomain N.1 d)
    (hb : ∀ N : {N : ℕ+ // N₀ ≤ N}, b ∈ ocyTopDomain N.1 d)
    (g : ((Fin j → ℝ) × (Fin k → ℝ)) →ᵇ ℝ) (hg : ∀ z, 0 ≤ g z)
    (f : (Fin m → ℝ) →ᵇ ℝ) (hf : Monotone f) :
    ∀ᶠ N : {N : ℕ+ // N₀ ≤ N} in Filter.atTop,
      let G := fun ω => g (fun i => HN N.1 ω ⟨(x i).1, hx N i⟩,
        fun i => HN N.1 ω ⟨(y i).1, hy N i⟩)
      let F := fun p : C(Set.Icc a b, ℝ) => f (fun i => p (t i))
      let I := fun ω => f (fun i => HN N.1 ω ⟨(t i).1, ht N i⟩)
      let bridge := fun ω => (brownianBridgeLaw hab (HN N.1 ω ⟨a, ha N⟩)
        (HN N.1 ω ⟨b, hb N⟩) W : Measure C(Set.Icc a b, ℝ))
      (∀ ω, Integrable F (bridge ω)) →
      Integrable (fun ω => G ω * (∫ p, F p ∂bridge ω)) P →
      Integrable (fun ω => G ω * I ω) P →
      (∫ ω, G ω * (∫ p, F p ∂bridge ω) ∂P) ≤ ∫ ω, G ω * I ω ∂P := by
  -- Every index in the tail satisfies the same finite comparison.
  apply Filter.Eventually.of_forall
  intro N
  dsimp only
  intro _ _ _
  exact (cgh_finite_ocy_bridge_comparison P N.1 d W hW hcomp (rows N.1) (HN N.1)
    (hrows N.1) (hB N.1) (hind N.1) (hH N.1) (hcurve N.1)
    a b hab j k m x y t (hx N) (hy N) (ht N) (ha N) (hb N) g hg f hf).2.2.2

end KPZErgodicity

end
