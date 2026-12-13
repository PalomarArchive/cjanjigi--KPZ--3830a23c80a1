module

public import KPZHorizon.SHE.InvarianceInverseRescaling
public import KPZHorizon.SemiDiscrete
public import KPZHorizon.Frozen.OCY.ScalingLimit.OcyBrownianCoordinate

/-! The finite vector scaling and translation laws in H `872`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws.Queues

namespace KPZHorizon

/-- H `872`: the transformed drifts retain their strict order. -/
theorem strictMono_sheInvarDrift (β : PositiveTemperature) (N : ℕ+) :
    StrictMono (sheInvarDrift β N) := by
  intro x y hxy
  unfold sheInvarDrift
  have h : (x + β.1 / 2) * (N : ℝ) ^ (-1 / 4 : ℝ) <
      (y + β.1 / 2) * (N : ℝ) ^ (-1 / 4 : ℝ) :=
    mul_lt_mul_of_pos_right (by linarith only [hxy])
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr N.pos) _)
  linarith only [h]

/-- H `872`: the centered exponential projection is measurable jointly in
all coordinates of the finite vector. -/
theorem measurable_sheInvarRescaledProjection (β : PositiveTemperature) (N : ℕ+)
    {k : ℕ} (lam : Fin k → ℝ) :
    Measurable (sheInvarRescaledProjection β N lam) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro y
  apply Measurable.of_eval
  intro i
  exact ((measurable_const.mul
    ((measurable_pi_apply i).comp ((ContinuousMap.measurable_eval
      (y * Real.sqrt (N : ℝ))).comp
        (PathLaws.Cadlag.measurable_profileProjection_provider
          (fun i => sheInvarDrift β N (lam i)))))).sub measurable_const).exp

/-- H `872`: scaling the complete horizon family and then taking the finite
exponential bundle gives the centered initial path law. -/
theorem sheInvarRescaledProjection_identDistrib (β : PositiveTemperature) (N : ℕ+)
    {k : ℕ} (lam : Fin k → ℝ) (μ μN : Measure HorizonPath)
    (hμ : is_kpz_horizon_law β μ)
    (hμN : is_kpz_horizon_law (sheInvarTemperature β N) μN) :
    IdentDistrib (sheInvarRescaledProjection β N lam)
      (horizonExpProjection β lam) μN μ := by
  let γ : PositiveTemperature := ⟨(N : ℝ) ^ (1 / 4 : ℝ),
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr N.pos) _⟩
  let a := -sheInvarCenter β N / β.1
  have htemp : temperatureProduct (sheInvarTemperature β N) γ = β := by
    apply Subtype.ext
    change (sheInvarTemperature β N).1 * γ.1 = β.1
    rw [mul_comm]
    exact sheInvarTemperature_scaling β N
  -- Compose the full family law with one measurable finite exponential bundle.
  let E : (ℝ → C(ℝ, ℝ)) → C(ℝ, Fin k → ℝ) := fun F =>
    PathLaws.WholeLine.bundleProfiles (fun i => expProfile β
      (F (sheInvarDrift β N (lam i))))
  have mE : Measurable E := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro y
    exact Measurable.of_eval fun i => (measurable_const.mul
      ((ContinuousMap.measurable_eval y).comp
        (measurable_pi_apply (sheInvarDrift β N (lam i))))).exp
  have hs := (horizon_scaling_invariance_provider (sheInvarTemperature β N) γ a
    μN μ hμN (htemp.symm ▸ hμ)).comp mE
  -- The drift change is exactly λ, and γ² is the square-root spatial scale.
  have hd (l : ℝ) : γ.1 * sheInvarDrift β N l + a = l := by
    simpa only [γ, a, neg_div, sub_eq_add_neg] using sheInvar_inverse_drift β N l
  have hb : β.1 * γ.1⁻¹ = (sheInvarTemperature β N).1 := by
    have h := sheInvarTemperature_scaling β N
    change γ.1 * (sheInvarTemperature β N).1 = β.1 at h
    rw [← h]
    field_simp [ne_of_gt γ.2]
  have ha : β.1 * a = -sheInvarCenter β N := by
    dsimp [a]
    field_simp [ne_of_gt β.2]
  have hleft : E ∘ horizonScaledFamily γ a = sheInvarRescaledProjection β N lam := by
    funext F
    ext y i
    change Real.exp (β.1 * (γ.1⁻¹ * F.1 (sheInvarDrift β N (lam i))
      (γ.1 ^ 2 * y) + a * y)) = _
    rw [show γ.1 ^ 2 = Real.sqrt (N : ℝ) from sheInvar_quarter_sq N]
    change _ = Real.exp ((sheInvarTemperature β N).1 *
      F.1 (sheInvarDrift β N (lam i)) (y * Real.sqrt (N : ℝ)) -
        sheInvarCenter β N * y)
    rw [mul_add, ← mul_assoc, hb, ← mul_assoc, ha, mul_comm (Real.sqrt _) y]
    congr 1
    ring
  have hright : E ∘ horizonReindexedFamily γ a = horizonExpProjection β lam := by
    funext F
    ext y i
    change Real.exp (β.1 * F.1 (γ.1 * sheInvarDrift β N (lam i) + a) y) = _
    rw [hd]
    rfl
  rw [hleft, hright] at hs
  exact hs

/-- H `872`: the normalized shift and spatial rescaling of a continuous vector
path. Real division makes this map total before positivity is used. -/
noncomputable def rescaledBoundaryPath (β : PositiveTemperature) (N : ℕ+)
    (t : ℝ) {k : ℕ} (Q : C(ℝ, Fin k → ℝ)) : C(ℝ, Fin k → ℝ) :=
  ⟨fun y i => Real.exp (-(sheInvarCenter β N * y)) *
    Q (ocyBrownianCoordinate N t y) i / Q (t * (N : ℝ)) i,
    continuous_pi fun i => by
      apply Continuous.div_const
      exact (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
        ((continuous_apply i).comp (Q.continuous.comp
          (continuous_const.add (continuous_id.mul continuous_const))))⟩

/-- H `872`: the realized rescaled path is measurable, including at paths
whose normalizing value vanishes. -/
theorem measurable_rescaledBoundaryPath (β : PositiveTemperature) (N : ℕ+)
    (t : ℝ) {k : ℕ} : Measurable (rescaledBoundaryPath β N t (k := k)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro y
  apply Measurable.of_eval
  intro i
  exact (measurable_const.mul ((measurable_pi_apply i).comp
    (ContinuousMap.measurable_eval (ocyBrownianCoordinate N t y)))).div
      ((measurable_pi_apply i).comp (ContinuousMap.measurable_eval (t * (N : ℝ))))

/-- H `872`: translation invariance followed by scaling identifies the full
rescaled vector path law at a fixed N. -/
theorem rescaledBoundaryPath_horizon_identDistrib (β : PositiveTemperature) (N : ℕ+)
    (t : ℝ) {k : ℕ} (lam : Fin k → ℝ) (μ μN : Measure HorizonPath)
    (hμ : is_kpz_horizon_law β μ)
    (hμN : is_kpz_horizon_law (sheInvarTemperature β N) μN) :
    IdentDistrib
      (rescaledBoundaryPath β N t ∘ horizonExpProjection (sheInvarTemperature β N)
        (fun i => sheInvarDrift β N (lam i)))
      (horizonExpProjection β lam) μN μ := by
  -- Apply one centered exponential bundle to the translated whole family.
  let E : (ℝ → C(ℝ, ℝ)) → C(ℝ, Fin k → ℝ) := fun F =>
    PathLaws.WholeLine.bundleProfiles (fun i =>
      ⟨fun y => Real.exp ((sheInvarTemperature β N).1 *
        F (sheInvarDrift β N (lam i)) (y * Real.sqrt (N : ℝ)) -
          sheInvarCenter β N * y), by fun_prop⟩)
  have mE : Measurable E := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro y
    exact Measurable.of_eval fun i => ((measurable_const.mul
      ((ContinuousMap.measurable_eval (y * Real.sqrt (N : ℝ))).comp
        (measurable_pi_apply (sheInvarDrift β N (lam i))))).sub measurable_const).exp
  have ht := (horizon_translation_invariance_provider (sheInvarTemperature β N)
    (t * (N : ℝ)) μN hμN).comp mE
  have he : E ∘ horizonReanchorFamily (t * (N : ℝ)) =
      rescaledBoundaryPath β N t ∘ horizonExpProjection (sheInvarTemperature β N)
        (fun i => sheInvarDrift β N (lam i)) := by
    funext F
    ext y i
    change Real.exp ((sheInvarTemperature β N).1 *
      (F.1 (sheInvarDrift β N (lam i)) (y * Real.sqrt (N : ℝ) + t * (N : ℝ)) -
        F.1 (sheInvarDrift β N (lam i)) (t * (N : ℝ))) -
          sheInvarCenter β N * y) =
      Real.exp (-(sheInvarCenter β N * y)) * Real.exp
        ((sheInvarTemperature β N).1 * F.1 (sheInvarDrift β N (lam i))
          (ocyBrownianCoordinate N t y)) /
      Real.exp ((sheInvarTemperature β N).1 *
        F.1 (sheInvarDrift β N (lam i)) (t * (N : ℝ)))
    rw [← Real.exp_add, ← Real.exp_sub]
    rw [add_comm (y * Real.sqrt (N : ℝ)) (t * (N : ℝ))]
    congr 1
    unfold ocyBrownianCoordinate
    ring
  rw [he] at ht
  exact ht.trans (sheInvarRescaledProjection_identDistrib β N lam μ μN hμ hμN)

end KPZHorizon
