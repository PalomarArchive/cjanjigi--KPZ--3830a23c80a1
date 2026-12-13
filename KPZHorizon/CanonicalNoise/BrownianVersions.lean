module

public import KPZHorizon.QueueChain
public import PathLaws.Brownian.MeasureTransport

@[expose] public section

/-! # Measurable versions of auxiliary Brownian coordinates

G9 H8: each prescribed coordinate admits Borel versions on the pinned-path
and zero-left-slope driver domains. The versions depend only on that coordinate.
-/

open MeasureTheory ProbabilityTheory PathLaws PathLaws.Queues

namespace KPZHorizon

/-- G9 H8: a prescribed Brownian coordinate has measurable pinned and zero-slope
versions, with the original affine and standard paths as a.e. characterizations. -/
theorem exists_auxiliary_brownian_versions
    (Q : Measure (ℕ → C(ℝ, ℝ))) [IsProbabilityMeasure Q]
    (hBrownian : ∀ n : ℕ, PathLaws.IsTwoSidedBrownianReal
      (fun b : ℕ → C(ℝ, ℝ) => b n) Q)
    (j : ℕ) (a : ℝ) :
    ∃ (B : C(ℝ, ℝ) → PathLaws.Queues.PinnedPath)
      (D : C(ℝ, ℝ) → KPZHorizon.ZeroSlopeDriver),
      Measurable B ∧ Measurable D ∧
      ((fun b : ℕ → C(ℝ, ℝ) => (B (b j)).1) =ᵐ[Q]
        fun b => PathLaws.affineBrownianPath 1 a (b j)) ∧
      ((fun b : ℕ → C(ℝ, ℝ) => (D (b j)).1.1) =ᵐ[Q]
        fun b => b j) := by
  -- Transport the coordinate Brownian law to its Borel marginal.
  let μ : Measure C(ℝ, ℝ) := Q.map (fun b => b j)
  have mj : Measurable (fun b : ℕ → C(ℝ, ℝ) => b j) := measurable_pi_apply j
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff mj.aemeasurable).mpr inferInstance
  have hid : IdentDistrib (fun b : ℕ → C(ℝ, ℝ) => b j) id Q μ := by
    refine ⟨mj.aemeasurable, measurable_id.aemeasurable, ?_⟩
    simp only [Measure.map_id, μ]
  have hb : IsTwoSidedBrownianReal (id : C(ℝ, ℝ) → C(ℝ, ℝ)) μ :=
    (hBrownian j).of_identDistrib hid
  have hz : ∀ᵐ w ∂μ, w 0 = 0 := hb.aemeasurable_and_zero_provider.2
  have hs := brownian_left_slope μ id 0
    ((isTwoSidedBrownianReal_iff_drift_one_zero_provider μ id).mp hb)
  -- Retract to the measurable pinned domain, then apply it to the affine path.
  have mp : MeasurableSet {w : C(ℝ, ℝ) | w 0 = 0} :=
    (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet
  obtain ⟨pin, mPin, hPin⟩ := mp.exists_measurable_proj ⟨0, by simp⟩
  have mf : Measurable (affineBrownianPath 1 a) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    simpa only [affineBrownianPath, ContinuousMap.add_apply,
      ContinuousMap.smul_apply, smul_eq_mul, linearDriftPath, ContinuousMap.coe_mk] using
      (ContinuousMap.measurable_eval t).const_mul 1 |>.add_const (a * t)
  let B : C(ℝ, ℝ) → PinnedPath := fun w => pin (affineBrownianPath 1 a w)
  have hB : ∀ᵐ w ∂μ, (B w).1 = affineBrownianPath 1 a w := by
    filter_upwards [hz] with w hw
    have hp : (affineBrownianPath 1 a w) 0 = 0 := by
      simp only [affineBrownianPath, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, smul_eq_mul, linearDriftPath, ContinuousMap.coe_mk, hw, mul_zero, add_zero]
    exact congrArg Subtype.val (hPin ⟨affineBrownianPath 1 a w, hp⟩)
  -- The standard path lies in the measurable driver range almost surely.
  let e : ZeroSlopeDriver → C(ℝ, ℝ) := fun d => d.1.1
  have me : MeasurableEmbedding e := zeroSlopeDriver_measurableEmbedding
  have he : ∀ᵐ w ∂μ, w ∈ Set.range e := by
    filter_upwards [hz, hs] with w hw hsw
    exact ⟨⟨⟨w, hw⟩, hsw⟩, rfl⟩
  obtain ⟨w, hw⟩ := he.exists
  obtain ⟨d, _⟩ := hw
  obtain ⟨D, mD, hD⟩ := me.exists_measurable_extend
    (measurable_id : Measurable (id : ZeroSlopeDriver → ZeroSlopeDriver))
    (fun _ => ⟨d⟩)
  have hDval : ∀ᵐ w ∂μ, (D w).1.1 = w := by
    filter_upwards [he] with w hw
    obtain ⟨d', rfl⟩ := hw
    exact congrArg e (congr_fun hD d')
  -- Pull both marginal characterizations back to the original coordinate law.
  exact ⟨B, D, mPin.comp mf, mD,
    ae_of_ae_map mj.aemeasurable hB, ae_of_ae_map mj.aemeasurable hDval⟩

end KPZHorizon
