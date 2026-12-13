module

public import KPZHorizon.Horizon
public import KPZHorizon.HorizonExistence
public import KPZHorizon.Frozen.SHE.HorizonInvariant.SheInvarRescaledProjection
public import KPZHorizon.Frozen.SemiDiscrete.HorizonExpProjection

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues

namespace KPZHorizon

/-- H (872)–(873): inverse positive affine reindexing of the scaled horizon. -/
noncomputable def horizonInverseScaling (γ : PositiveTemperature) (a : ℝ)
    (H : HorizonPath) : HorizonPath :=
  ⟨horizonReindexedFamily γ a
      ⟨horizonScaledFamily ⟨γ.1⁻¹, inv_pos.mpr γ.2⟩ (-a / γ.1) H,
        isCadlag_horizonScaledFamily _ _ H⟩,
    isCadlag_horizonReindexedFamily _ _ _⟩

/-- H (873): inverse rescaling is measurable on the independent horizon factor. -/
theorem measurable_horizonInverseScaling (γ : PositiveTemperature) (a : ℝ) :
    Measurable (horizonInverseScaling γ a) := by
  exact (Measurable.of_eval fun d =>
    (tTransform_measurable_provider ⟨γ.1⁻¹, inv_pos.mpr γ.2⟩ (-a / γ.1) 0).1.comp
      (PathLaws.Cadlag.measurable_eval_provider (γ.1 * d + a))).subtype_mk

/-- H (872)–(873): inverse rescaling sends the original horizon law to the
lower-temperature horizon law, using the existing scaling invariance. -/
theorem horizonInverseScaling_map (β γ : PositiveTemperature) (a : ℝ)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    is_kpz_horizon_law (temperatureProduct β ⟨γ.1⁻¹, inv_pos.mpr γ.2⟩)
      (μ.map (horizonInverseScaling γ a)) := by
  let δ : PositiveTemperature := ⟨γ.1⁻¹, inv_pos.mpr γ.2⟩
  obtain ⟨ν, hν, _⟩ := kpz_horizon_law_exists_unique_provider (temperatureProduct β δ)
  -- Scale first, then precompose both families with the inverse drift change.
  have hs := horizon_scaling_invariance_path_provider β δ (-a / γ.1) μ ν hμ hν
  have mr : Measurable (fun F : HorizonPath =>
      (⟨horizonReindexedFamily γ a F,
        isCadlag_horizonReindexedFamily γ a F⟩ : HorizonPath)) :=
    (Measurable.of_eval fun d =>
      PathLaws.Cadlag.measurable_eval_provider (γ.1 * d + a)).subtype_mk
  have hi := hs.comp mr
  have he : (fun F : HorizonPath => (⟨horizonReindexedFamily γ a
      ⟨horizonReindexedFamily δ (-a / γ.1) F,
        isCadlag_horizonReindexedFamily δ (-a / γ.1) F⟩,
      isCadlag_horizonReindexedFamily γ a _⟩ : HorizonPath)) = id := by
    funext F
    apply Subtype.ext
    funext d
    change F.1 (γ.1⁻¹ * (γ.1 * d + a) + -a / γ.1) = F.1 d
    have hd : γ.1⁻¹ * (γ.1 * d + a) + -a / γ.1 = d := by
      field_simp [ne_of_gt γ.2]
      ring
    rw [hd]
  dsimp only [Function.comp_def] at hi
  change IdentDistrib (horizonInverseScaling γ a) _ μ (ν : Measure HorizonPath) at hi
  rw [he] at hi
  have hm := hi.map_eq
  rw [Measure.map_id] at hm
  rw [hm]
  exact hν

/-- H (872): the quarter power and its inverse multiply to one. -/
theorem sheInvar_quarter_mul_neg_quarter (N : ℕ+) :
    (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-1 / 4 : ℝ) = 1 := by
  rw [← Real.rpow_add (Nat.cast_pos.mpr N.pos)]
  norm_num

/-- H (872): the frozen temperatures satisfy the OCY scaling input exactly. -/
theorem sheInvarTemperature_scaling (β : PositiveTemperature) (N : ℕ+) :
    (N : ℝ) ^ (1 / 4 : ℝ) * (sheInvarTemperature β N).1 = β.1 := by
  change _ * (_ * β.1) = _
  rw [← mul_assoc, sheInvar_quarter_mul_neg_quarter, one_mul]

/-- H (873): the frozen temperature satisfies the OCY limiting temperature condition. -/
theorem tendsto_sheInvarTemperature_scaling (β : PositiveTemperature) :
    Tendsto (fun N : ℕ+ => (N : ℝ) ^ (1 / 4 : ℝ) *
      (sheInvarTemperature β N).1) atTop (𝓝 β.1) := by
  simp_rw [sheInvarTemperature_scaling]
  exact tendsto_const_nhds

/-- H (872): the square of the quarter power is the horizontal square-root scale. -/
theorem sheInvar_quarter_sq (N : ℕ+) :
    ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (N : ℝ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N.val),
    Real.sqrt_eq_rpow]
  norm_num

/-- H (872)–(873): the inverse scaling map on the independent horizon factor. -/
noncomputable def sheInvarInverseRescaling (β : PositiveTemperature) (N : ℕ+) :
    HorizonPath → HorizonPath :=
  horizonInverseScaling ⟨(N : ℝ) ^ (1 / 4 : ℝ),
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr N.pos) _⟩ (-sheInvarCenter β N / β.1)

/-- H (873): the inverse map is measurable before choosing any finite tuple. -/
theorem measurable_sheInvarInverseRescaling (β : PositiveTemperature) (N : ℕ+) :
    Measurable (sheInvarInverseRescaling β N) :=
  measurable_horizonInverseScaling _ _

/-- H (872): the drift change cancels the transformed finite drift. -/
theorem sheInvar_inverse_drift (β : PositiveTemperature) (N : ℕ+) (l : ℝ) :
    (N : ℝ) ^ (1 / 4 : ℝ) * sheInvarDrift β N l -
      sheInvarCenter β N / β.1 = l := by
  have hq := sheInvar_quarter_mul_neg_quarter N
  have hs := sheInvar_quarter_sq N
  unfold sheInvarDrift sheInvarCenter
  rw [mul_add, ← mul_assoc, mul_comm ((N : ℝ) ^ (1 / 4 : ℝ)) (l + β.1 / 2),
    mul_assoc, hq, mul_one]
  rw [show (N : ℝ) ^ (1 / 4 : ℝ) * (β.1⁻¹ * (N : ℝ) ^ (1 / 4 : ℝ)) =
    β.1⁻¹ * Real.sqrt (N : ℝ) by rw [← hs]; ring]
  field_simp [ne_of_gt β.2]
  ring

/-- H (872): inverse rescaling has exactly the frozen temperature. -/
theorem sheInvarInverseRescaling_map (β : PositiveTemperature) (N : ℕ+)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    is_kpz_horizon_law (sheInvarTemperature β N)
      (μ.map (sheInvarInverseRescaling β N)) := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr N.pos
  have he : (N : ℝ) ^ (-1 / 4 : ℝ) = ((N : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
    rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num, Real.rpow_neg hn.le]
  have ht : temperatureProduct β
      ⟨((N : ℝ) ^ (1 / 4 : ℝ))⁻¹, inv_pos.mpr (Real.rpow_pos_of_pos hn _)⟩ =
      sheInvarTemperature β N := by
    apply Subtype.ext
    change β.1 * _ = (N : ℝ) ^ (-1 / 4 : ℝ) * β.1
    rw [he, mul_comm]
  rw [← ht]
  exact horizonInverseScaling_map _ _ _ _ hμ

/-- H (872)–(873): every finite projection agrees pointwise with the same
original boundary data, before any subsequence or exceptional event is chosen. -/
theorem sheInvarInverseRescaling_projection (β : PositiveTemperature) (N : ℕ+)
    {k : ℕ} (lam : Fin k → ℝ) (H : HorizonPath) :
    sheInvarRescaledProjection β N lam (sheInvarInverseRescaling β N H) =
      horizonExpProjection β lam H := by
  let g := (N : ℝ) ^ (1 / 4 : ℝ)
  have hg : g ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (Nat.cast_pos.mpr N.pos) _)
  have hb : β.1 ≠ 0 := ne_of_gt β.2
  have htemp : (sheInvarTemperature β N).1 = g⁻¹ * β.1 := by
    change (N : ℝ) ^ (-1 / 4 : ℝ) * β.1 = _
    rw [show (-1 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num,
      Real.rpow_neg (Nat.cast_nonneg N.val)]
  have hs : Real.sqrt (N : ℝ) = g ^ 2 := (sheInvar_quarter_sq N).symm
  apply ContinuousMap.ext
  intro x
  funext i
  change Real.exp ((sheInvarTemperature β N).1 *
    ((g⁻¹)⁻¹ * H.1 (g * sheInvarDrift β N (lam i) +
      (-sheInvarCenter β N / β.1))
        ((g⁻¹) ^ 2 * (x * Real.sqrt (N : ℝ))) +
      (-(-sheInvarCenter β N / β.1) / g) * (x * Real.sqrt (N : ℝ))) -
        sheInvarCenter β N * x) = Real.exp (β.1 * H.1 (lam i) x)
  have hd : g * sheInvarDrift β N (lam i) + (-sheInvarCenter β N / β.1) = lam i :=
    by simpa only [sub_eq_add_neg, neg_div] using sheInvar_inverse_drift β N (lam i)
  have hx : (g⁻¹) ^ 2 * (x * Real.sqrt (N : ℝ)) = x := by
    rw [hs]
    field_simp
  rw [hd, hx, htemp, hs]
  congr 1
  field_simp
  ring

/-- H (873), KH-E54: one measurable inverse map works for every finite tuple
on the independent factor carrying the original horizon. -/
theorem exists_sheInvar_inverse_rescaling (β : PositiveTemperature) (N : ℕ+)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    ∃ T : HorizonPath → HorizonPath, Measurable T ∧
      is_kpz_horizon_law (sheInvarTemperature β N) (μ.map T) ∧
      ∀ (k : ℕ) (lam : Fin k → ℝ) (H : HorizonPath),
        sheInvarRescaledProjection β N lam (T H) = horizonExpProjection β lam H := by
  exact ⟨sheInvarInverseRescaling β N, measurable_sheInvarInverseRescaling β N,
    sheInvarInverseRescaling_map β N μ hμ,
    fun _ lam H => sheInvarInverseRescaling_projection β N lam H⟩

/-- H (872), KH-E53: a common eventual threshold gives a positive discrete
level and positive transformed drifts for the entire finite tuple. -/
theorem eventually_sheInvar_level_and_drifts (β : PositiveTemperature)
    (t : ℝ) (ht : 0 < t) {k : ℕ} (lam : OrderedDrifts k) :
    ∀ᶠ N : ℕ+ in atTop, 1 ≤ ⌊t * (N : ℝ)⌋ ∧
      ∀ i : Fin k, 0 < sheInvarDrift β N (lam.1 i) := by
  have hN : Tendsto (fun N : ℕ+ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  -- The horizontal center stays real; only the level is floored.
  have hl : ∀ᶠ N : ℕ+ in atTop, 1 ≤ ⌊t * (N : ℝ)⌋ := by
    have h := (hN.const_mul_atTop ht).eventually_ge_atTop 1
    filter_upwards [h] with N h
    exact Int.le_floor.mpr (by simpa only [Int.cast_one] using h)
  -- Multiplication by the positive quarter power reduces each drift to
  -- a constant plus a positive multiple of the diverging square root.
  have hd : ∀ i : Fin k, ∀ᶠ N : ℕ+ in atTop,
      0 < sheInvarDrift β N (lam.1 i) := by
    intro i
    have hs := (Real.tendsto_sqrt_atTop.comp hN).const_mul_atTop (inv_pos.mpr β.2)
    have he := hs.eventually_gt_atTop (-(lam.1 i + β.1 / 2))
    filter_upwards [he] with N h
    have hq : 0 < (N : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr N.pos) _
    apply (mul_pos_iff_of_pos_left hq).mp
    have hc := sheInvar_inverse_drift β N (lam.1 i)
    have ha : sheInvarCenter β N / β.1 =
        β.1⁻¹ * Real.sqrt (N : ℝ) + β.1 / 2 := by
      unfold sheInvarCenter
      field_simp [ne_of_gt β.2]
    rw [ha] at hc
    dsimp only [Function.comp_def] at h
    linarith only [hc, h]
  exact hl.and (Filter.eventually_all.mpr hd)

end KPZHorizon
