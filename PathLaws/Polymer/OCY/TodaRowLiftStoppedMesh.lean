module

public import PathLaws.Polymer.OCY.TodaRowLiftStoppedMeshTransport

@[expose] public section

open scoped NNReal

namespace PathLaws.Polymer.OCY

/-- The uniform grid used by `toda_row_lift_sum_step_errors` stays within the
horizon, advances by one step, and reaches the horizon at its final index.
See `exists_finite_start_toda_row_lift_localized_step`. -/
theorem toda_row_lift_stopped_mesh_grid (T : ℝ≥0) (m : ℕ) (hm : 0 < m) :
    let h : ℝ≥0 := T / m
    (∀ i ≤ m, (i : ℝ≥0) * h ≤ T) ∧
    (∀ i, ((i + 1 : ℕ) : ℝ≥0) * h = (i : ℝ≥0) * h + h) ∧
    (m : ℝ≥0) * h = T := by
  intro h
  -- The positive number of mesh intervals cancels the denominator.
  have hm0 : (m : ℝ≥0) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hm)
  have ht : (m : ℝ≥0) * h = T := by
    dsimp only [h]
    exact mul_div_cancel₀ T hm0
  refine ⟨?_, ?_, ht⟩
  · -- Earlier grid points are bounded by the final one.
    intro i hi
    calc
      (i : ℝ≥0) * h ≤ (m : ℝ≥0) * h := by gcongr
      _ = T := ht
  · -- Successive indices differ by exactly one mesh interval.
    intro i
    push_cast
    rw [add_mul, one_mul]

/-- Clamping the observation indices to the current grid index gives valid
past times and agrees with the original observations up to that index, as
needed by `toda_row_lift_past_membership_localized_step`.
See `exists_finite_start_toda_row_lift_localized_step`. -/
theorem toda_row_lift_stopped_mesh_clamp (T : ℝ≥0) (m i j : ℕ) :
    ((min j i : ℕ) : ℝ≥0) * (T / m) ≤ (i : ℝ≥0) * (T / m) ∧
    (j ≤ i → ((min j i : ℕ) : ℝ≥0) * (T / m) = (j : ℝ≥0) * (T / m)) := by
  constructor
  · -- The clamped index cannot exceed the current index.
    gcongr
    exact Nat.min_le_right _ _
  · -- On the actual past, clamping changes nothing.
    intro hj
    rw [Nat.min_eq_left hj]


open MeasureTheory ProbabilityTheory Set Filter
open RowLiftAux

open Classical in
/-- Transport the generator test to an explicitly equal horizon, using
`toda_row_lift_past_membership_generator_prefix`.
See `exists_finite_start_toda_row_lift_localized_step`. -/
theorem toda_row_lift_generator_horizon_wrapper
    (n : ℕ) (s q H : ℝ≥0) (eqH : s + q = H) (hsH : s ≤ H) (z : TodaState (n + 1) × TodaState n)
    (μ ν : Measure (InputPaths n × C(ℝ≥0, ℝ)))
    (K : Set (TodaState (n + 1) × TodaState n)) (hK : MeasurableSet K)
    (i : ℕ) (r : ℕ → Iic s) (G : TodaState (n + 1) × TodaState n → ℝ)
    (hG : Measurable G) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let A := C(Iic s, EuclideanSpace ℝ (Fin (n + 1)))
    let B := C(Iic s, ℝ)
    let S := fun (t : ℝ≥0) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun k => z.2 k + v k (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun k => continuous_const.add
            ((v k).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let F := Classical.choose (exists_toda_row_lift_path n)
    let O := fun input : InputPaths n × C(ℝ≥0, ℝ) =>
      (S s input.1, scalarArc 0 s input.2)
    let Z := fun o : A × B => (F s z.1 o.1 o.2 ⟨s, (show s ≤ s from le_rfl)⟩, fun k => o.1 ⟨s, (show s ≤ s from le_rfl)⟩ k)
    let x := fun j (o : A × B) => (F s z.1 o.1 o.2 (r j), fun k => o.1 (r j) k)
    let a := fun o : A × B => if ∀ j ≤ i, x j o ∈ K then (1 : ℝ) else 0
    let X := fun (t : ℝ≥0) (input : InputPaths n × C(ℝ≥0, ℝ)) =>
      (⟨fun u => (F t z.1 (S t input.1) (scalarArc 0 t input.2) u,
          fun k => S t input.1 u k),
        (toda_row_lift_joint_path_continuous n t).comp
          ((continuous_const : Continuous (fun _ : Iic t => (z, input))).prodMk continuous_id)⟩ :
        C(Iic t, U × V))
    let pre : C(Iic s, Iic H) :=
      ⟨fun u => ⟨u.1, u.2.trans hsH⟩,
        continuous_subtype_val.subtype_mk _⟩
    let J := fun p : C(Iic s, U × V) =>
      (if ∀ j ≤ i, p (r j) ∈ K then (1 : ℝ) else 0) * G (p ⟨s, (show s ≤ s from le_rfl)⟩)
    μ.map O = ν.map O →
    Integrable (fun o => a o * G (Z o)) (ν.map O) →
    Integrable (fun input => J ((X H input).comp pre)) μ ∧
    (∫ input, J ((X H input).comp pre) ∂μ) =
      ∫ o, a o * G (Z o) ∂(ν.map O) := by
  -- Substitute the horizon before applying the corresponding prefix result.
  subst H
  exact toda_row_lift_past_membership_generator_prefix n s q z μ ν K hK i r G hG
open Classical in
/-- The localized one-step estimate transports to a longer joint path under
both old-arc equalities, using `toda_row_lift_past_membership_localized_step`,
`toda_row_lift_past_membership_generator_prefix`, and
`toda_row_lift_past_membership_increment_prefix`.
See `exists_finite_start_toda_row_lift_localized_step`. -/
theorem toda_row_lift_past_membership_full_step
    (n : ℕ) (s q v : ℝ≥0) (z : TodaState (n + 1) × TodaState n)
    (μ ν₀ ν₁ : Measure (InputPaths n × C(ℝ≥0, ℝ)))
    (K : Set (TodaState (n + 1) × TodaState n)) (hK : MeasurableSet K)
    (i : ℕ) (r : ℕ → Iic s) (hr : r i = ⟨s, le_rfl⟩)
    (f G : TodaState (n + 1) × TodaState n → ℝ) (hf : Measurable f)
    (hG : Measurable G) (ε δ : ℝ) (hq : 0 < q) (hqδ : (q : ℝ) < δ) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let A := C(Iic s, EuclideanSpace ℝ (Fin (n + 1)))
    let B := C(Iic s, ℝ)
    let S := fun (t : ℝ≥0) (w : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun k => z.2 k + w k (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun k => continuous_const.add
            ((w k).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let F := Classical.choose (exists_toda_row_lift_path n)
    let O := fun input : InputPaths n × C(ℝ≥0, ℝ) =>
      (S s input.1, scalarArc 0 s input.2)
    let Ostep := fun input : InputPaths n × C(ℝ≥0, ℝ) =>
      (S (s + q) input.1, scalarArc 0 (s + q) input.2)
    let Z := fun o : A × B => (F s z.1 o.1 o.2 ⟨s, le_rfl⟩, fun k => o.1 ⟨s, le_rfl⟩ k)
    let T := fun input : InputPaths n × C(ℝ≥0, ℝ) =>
      (F (s + q) z.1 (S (s + q) input.1) (scalarArc 0 (s + q) input.2)
        ⟨s + q, le_rfl⟩, fun k => S (s + q) input.1 ⟨s + q, le_rfl⟩ k)
    let X := fun (t : ℝ≥0) (input : InputPaths n × C(ℝ≥0, ℝ)) =>
      (⟨fun u => (F t z.1 (S t input.1) (scalarArc 0 t input.2) u,
          fun k => S t input.1 u k),
        (toda_row_lift_joint_path_continuous n t).comp
          ((continuous_const : Continuous (fun _ : Iic t => (z, input))).prodMk continuous_id)⟩ :
        C(Iic t, U × V))
    let incl := fun u : Iic s =>
      (⟨u.1, u.2.trans (show s ≤ s + q + v from le_trans (show s ≤ s + q from le_self_add) (show s + q ≤ s + q + v from le_self_add))⟩ : Iic (s + q + v))
    let stop : Iic (s + q + v) := ⟨s + q, (show s + q ≤ s + q + v from le_self_add)⟩
    let a := fun input => if ∀ j ≤ i, X (s + q + v) input (incl (r j)) ∈ K then (1 : ℝ) else 0
    μ.map O = ν₀.map O → μ.map Ostep = ν₁.map Ostep →
    (∀ a : A × B → ℝ, Measurable a → (∀ o, |a o| ≤ 1) →
      Integrable (fun input => a (O input) * (f (T input) - f (Z (O input)))) ν₁) →
    (0 < q → (q : ℝ) < δ → ∀ a : A × B → ℝ, Measurable a →
      (∀ o, |a o| ≤ 1) → (∀ o, Z o ∉ K → a o = 0) →
      Integrable (fun o => a o * G (Z o)) (ν₀.map O) ∧
      |(∫ input, a (O input) * (f (T input) - f (Z (O input))) ∂ν₁) -
        (q : ℝ) * (∫ o, a o * G (Z o) ∂(ν₀.map O))| ≤ ε * (q : ℝ)) →
    Integrable (fun input => a input * (f (X (s + q + v) input stop) -
      f (X (s + q + v) input (incl ⟨s, le_rfl⟩)))) μ ∧
    Integrable (fun input => a input * G (X (s + q + v) input (incl ⟨s, le_rfl⟩))) μ ∧
    |(∫ input, a input * (f (X (s + q + v) input stop) -
      f (X (s + q + v) input (incl ⟨s, le_rfl⟩))) ∂μ) -
      (q : ℝ) * (∫ input, a input * G (X (s + q + v) input (incl ⟨s, le_rfl⟩)) ∂μ)| ≤ ε * (q : ℝ) := by
  intro U V A B S F O Ostep Z T X incl stop a hold₀ hold₁ hstep hlocal
  -- The same past-membership test supplies the short-law certificates.
  obtain ⟨hi, hg, he⟩ := toda_row_lift_past_membership_localized_step n s q z ν₀ ν₁
    K hK i r hr f G ε δ hq hqδ hstep hlocal
  -- Transport the increment at the step endpoint and the generator at its start.
  have hinc := toda_row_lift_past_membership_increment_prefix n s q v z μ ν₁ K hK i r f hf hold₁ hi
  have hgen := toda_row_lift_generator_horizon_wrapper n s (q + v) (s + q + v)
    (add_assoc s q v).symm (le_trans (show s ≤ s + q from le_self_add)
      (show s + q ≤ s + q + v from le_self_add)) z μ ν₀ K hK i r G hG hold₀ hg
  -- Both transported tests use the same full-path mask and observations.
  dsimp only at hinc hgen he
  simp only [ContinuousMap.coe_mk, ContinuousMap.comp_apply] at hinc hgen he
  rw [← hinc.2, ← hgen.2] at he
  simpa only [a, incl, stop, X, S, F, ContinuousMap.coe_mk, ContinuousMap.comp_apply] using
    And.intro hinc.1 (And.intro hgen.1 he)


open Classical in
/-- The estimate of `toda_row_lift_past_membership_full_step` at an explicitly
equal horizon, for specialization to a fixed mesh horizon.
See `exists_finite_start_toda_row_lift_localized_step`. -/
theorem toda_row_lift_full_step_horizon
    (n : ℕ) (s q v H : ℝ≥0) (eqH : s + q + v = H) (hsH : s ≤ H) (hsqH : s + q ≤ H) (z : TodaState (n + 1) × TodaState n)
    (μ ν₀ ν₁ : Measure (InputPaths n × C(ℝ≥0, ℝ)))
    (K : Set (TodaState (n + 1) × TodaState n)) (hK : MeasurableSet K)
    (i : ℕ) (r : ℕ → Iic s) (hr : r i = ⟨s, (show s ≤ s from le_rfl)⟩)
    (f G : TodaState (n + 1) × TodaState n → ℝ) (hf : Measurable f)
    (hG : Measurable G) (ε δ : ℝ) (hq : 0 < q) (hqδ : (q : ℝ) < δ) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let A := C(Iic s, EuclideanSpace ℝ (Fin (n + 1)))
    let B := C(Iic s, ℝ)
    let S := fun (t : ℝ≥0) (w : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun k => z.2 k + w k (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun k => continuous_const.add
            ((w k).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let F := Classical.choose (exists_toda_row_lift_path n)
    let O := fun input : InputPaths n × C(ℝ≥0, ℝ) =>
      (S s input.1, scalarArc 0 s input.2)
    let Ostep := fun input : InputPaths n × C(ℝ≥0, ℝ) =>
      (S (s + q) input.1, scalarArc 0 (s + q) input.2)
    let Z := fun o : A × B => (F s z.1 o.1 o.2 ⟨s, (show s ≤ s from le_rfl)⟩, fun k => o.1 ⟨s, (show s ≤ s from le_rfl)⟩ k)
    let T := fun input : InputPaths n × C(ℝ≥0, ℝ) =>
      (F (s + q) z.1 (S (s + q) input.1) (scalarArc 0 (s + q) input.2)
        ⟨s + q, (show s + q ≤ s + q from le_rfl)⟩, fun k => S (s + q) input.1 ⟨s + q, (show s + q ≤ s + q from le_rfl)⟩ k)
    let X := fun (t : ℝ≥0) (input : InputPaths n × C(ℝ≥0, ℝ)) =>
      (⟨fun u => (F t z.1 (S t input.1) (scalarArc 0 t input.2) u,
          fun k => S t input.1 u k),
        (toda_row_lift_joint_path_continuous n t).comp
          ((continuous_const : Continuous (fun _ : Iic t => (z, input))).prodMk continuous_id)⟩ :
        C(Iic t, U × V))
    let incl := fun u : Iic s =>
      (⟨u.1, u.2.trans hsH⟩ : Iic H)
    let stop : Iic H := ⟨s + q, hsqH⟩
    let a := fun input => if ∀ j ≤ i, X H input (incl (r j)) ∈ K then (1 : ℝ) else 0
    μ.map O = ν₀.map O → μ.map Ostep = ν₁.map Ostep →
    (∀ a : A × B → ℝ, Measurable a → (∀ o, |a o| ≤ 1) →
      Integrable (fun input => a (O input) * (f (T input) - f (Z (O input)))) ν₁) →
    (0 < q → (q : ℝ) < δ → ∀ a : A × B → ℝ, Measurable a →
      (∀ o, |a o| ≤ 1) → (∀ o, Z o ∉ K → a o = 0) →
      Integrable (fun o => a o * G (Z o)) (ν₀.map O) ∧
      |(∫ input, a (O input) * (f (T input) - f (Z (O input))) ∂ν₁) -
        (q : ℝ) * (∫ o, a o * G (Z o) ∂(ν₀.map O))| ≤ ε * (q : ℝ)) →
    Integrable (fun input => a input * (f (X H input stop) -
      f (X H input (incl ⟨s, (show s ≤ s from le_rfl)⟩)))) μ ∧
    Integrable (fun input => a input * G (X H input (incl ⟨s, (show s ≤ s from le_rfl)⟩))) μ ∧
    |(∫ input, a input * (f (X H input stop) -
      f (X H input (incl ⟨s, (show s ≤ s from le_rfl)⟩))) ∂μ) -
      (q : ℝ) * (∫ input, a input * G (X H input (incl ⟨s, (show s ≤ s from le_rfl)⟩)) ∂μ)| ≤ ε * (q : ℝ) := by
  -- Substitute the horizon before applying the corresponding prefix result.
  subst H
  exact toda_row_lift_past_membership_full_step n s q v z μ ν₀ ν₁ K hK i r hr f G hf hG ε δ hq hqδ


open Classical in
/-- Integrating the first-exit identity `toda_row_lift_first_exit_sum` and
summing the estimates from `toda_row_lift_sum_step_errors` gives the finite
stopped estimate for a family of integrable masked steps.
See `exists_finite_start_toda_row_lift_localized_step`. -/
theorem toda_row_lift_integrated_first_exit
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (m : ℕ)
    (p : Ω → ℕ → Prop) (v g : Ω → ℕ → ℝ) (h ε : ℝ) :
    let a := fun ω i => if ∀ j ≤ i, p ω j then (1 : ℝ) else 0
    let τ := fun ω => Classical.choose (toda_row_lift_exists_first_exit m (p ω))
    (∀ i < m, Integrable (fun ω => a ω i * (v ω (i + 1) - v ω i)) μ) →
    (∀ i < m, Integrable (fun ω => a ω i * g ω i) μ) →
    (∀ i < m, |(∫ ω, a ω i * (v ω (i + 1) - v ω i) ∂μ) -
      h * (∫ ω, a ω i * g ω i ∂μ)| ≤ ε * h) →
    Integrable (fun ω => v ω (τ ω) - v ω 0) μ ∧
    Integrable (fun ω => ∑ i ∈ Finset.range m, a ω i * g ω i) μ ∧
    |(∫ ω, (v ω (τ ω) - v ω 0) ∂μ) -
      h * (∫ ω, ∑ i ∈ Finset.range m, a ω i * g ω i ∂μ)| ≤ (m : ℝ) * (ε * h) := by
  intro a τ hi hg he
  -- The chosen first exit makes the masked increment sum telescope pointwise.
  have ht (ω : Ω) : (∑ i ∈ Finset.range m, a ω i * (v ω (i + 1) - v ω i)) =
      v ω (τ ω) - v ω 0 := by
    obtain ⟨ht, hb, hx⟩ := Classical.choose_spec (toda_row_lift_exists_first_exit m (p ω))
    exact toda_row_lift_first_exit_sum m (τ ω) (p ω) ht hb hx (v ω)
  -- Finite sums preserve both integrability certificates.
  have hsi : Integrable (fun ω => ∑ i ∈ Finset.range m, a ω i * (v ω (i + 1) - v ω i)) μ := by
    apply integrable_finsetSum
    intro i hi'
    exact hi i (Finset.mem_range.mp hi')
  have hsg : Integrable (fun ω => ∑ i ∈ Finset.range m, a ω i * g ω i) μ := by
    apply integrable_finsetSum
    intro i hi'
    exact hg i (Finset.mem_range.mp hi')
  have hstop : Integrable (fun ω => v ω (τ ω) - v ω 0) μ := by
    convert hsi using 1
    funext ω
    exact (ht ω).symm
  refine ⟨hstop, hsg, ?_⟩
  -- Move both finite sums through the integral and sum the one-step errors.
  have hsum := toda_row_lift_sum_step_errors m h ε
    (fun i => ∫ ω, a ω i * (v ω (i + 1) - v ω i) ∂μ)
    (fun i => ∫ ω, a ω i * g ω i ∂μ) he
  have htint : (∫ ω, (v ω (τ ω) - v ω 0) ∂μ) =
      ∑ i ∈ Finset.range m, ∫ ω, a ω i * (v ω (i + 1) - v ω i) ∂μ := by
    rw [← integral_finsetSum (Finset.range m) (fun i hi' => hi i (Finset.mem_range.mp hi'))]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω => (ht ω).symm
  have hgint : (∫ ω, ∑ i ∈ Finset.range m, a ω i * g ω i ∂μ) =
      ∑ i ∈ Finset.range m, ∫ ω, a ω i * g ω i ∂μ :=
    integral_finsetSum (Finset.range m) (fun i hi' => hg i (Finset.mem_range.mp hi'))
  rw [htint, hgint]
  exact hsum

open scoped ContDiff Topology MeasureTheory

open Classical in
/-- The finite stopped mesh estimate on the witnesses of
`exists_finite_start_toda_row_lift_localized_step`, using
`toda_row_lift_full_step_horizon` and `toda_row_lift_integrated_first_exit`. -/
theorem exists_finite_start_toda_row_lift_stopped_mesh (n : ℕ) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let A := fun t : ℝ≥0 => C(Iic t, EuclideanSpace ℝ (Fin (n + 1)))
    let B := fun t : ℝ≥0 => C(Iic t, ℝ)
    let F := Classical.choose (exists_toda_row_lift_path n)
    ∃ ψ : V → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ y, whittaker_value n y (ψ y)) ∧
      ∀ W : ProbabilityMeasure C(ℝ≥0, ℝ),
        IsBrownianReal (fun u w => w u) W.toMeasure →
        let R := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
          Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
            Real.exp ((y i.succ + v i.succ r.toNNReal) -
              (y i.castSucc + v i.castSucc r.toNNReal)))) *
            ψ (fun i => y i + v i t) / ψ y
        (∀ (y : V) (t : ℝ≥0),
          (∀ v : InputPaths n,
            Integrable (fun u : Iic t => ∑ i : Fin n,
              Real.exp ((y i.succ + v i.succ u.1) -
                (y i.castSucc + v i.castSucc u.1))) (occupationTimeMeasure t) ∧
            IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
              Real.exp ((y i.succ + v i.succ r.toNNReal) -
                (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
          (∀ v, 0 < R t y v) ∧ Integrable (R t y) (brownianInputLaw n W) ∧
          (∫ v, R t y v ∂brownianInputLaw n W) = 1) ∧
        ∃ K : ℝ≥0 → Kernel V V, is_conservative_transition_semigroup n K ∧
          (∀ t y, K t y = ((brownianInputLaw n W).withDensity
            (fun v => ENNReal.ofReal (R t y v))).map (fun v => fun i => y i + v i t)) ∧
          let Q := fun t y => (brownianInputLaw n W).withDensity
            (fun v => ENNReal.ofReal (R t y v))
          let S := fun (s t : ℝ≥0) (y : V) (v : InputPaths n) =>
            (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (s + u.1)),
              (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
                (continuous_pi fun i => continuous_const.add
                  ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ : A t)
          let e := fun (t : ℝ≥0) (p : A t) => fun i => p ⟨t, le_rfl⟩ i
          let μ := fun t => W.toMeasure.map (scalarArc 0 t)
          let M := fun (t : ℝ≥0) (z : U × V) => (Q t z.2).prod W.toMeasure
          let T := fun (t : ℝ≥0) (z : U × V) (input : InputPaths n × C(ℝ≥0, ℝ)) =>
            (F t z.1 (S 0 t z.2 input.1) (scalarArc 0 t input.2) ⟨t, le_rfl⟩,
              e t (S 0 t z.2 input.1))
          ∃ L : (t : ℝ≥0) → Kernel V (A t),
            (∀ t, IsMarkovKernel (L t)) ∧
            (∀ t y, L t y = (Q t y).map (S 0 t y)) ∧
            (∀ t y, (L t y).map (e t) = K t y) ∧
            ∃ P : ℝ≥0 → Kernel (U × V) (U × V),
              (∀ t, IsMarkovKernel (P t)) ∧ P 0 = Kernel.id ∧
              (∀ s q, P (s + q) = Kernel.comp (P q) (P s)) ∧
              (∀ t z, P t z = ((L t z.2).prod (μ t)).map
                (fun pw => (F t z.1 pw.1 pw.2 ⟨t, le_rfl⟩, e t pw.1))) ∧
              (∀ t z, (M t z).map (T t z) = P t z ∧ (P t z).map Prod.snd = K t z.2) ∧
              (∀ (s q : ℝ≥0) (z : U × V),
                let O := fun input : InputPaths n × C(ℝ≥0, ℝ) =>
                  (S 0 s z.2 input.1, scalarArc 0 s input.2)
                let I := fun input : InputPaths n × C(ℝ≥0, ℝ) =>
                  (S s q z.2 input.1, scalarArc s q input.2)
                let Z := fun o : A s × B s => (F s z.1 o.1 o.2 ⟨s, le_rfl⟩, e s o.1)
                ∃ D : Kernel (A s × B s) (A q × B q), IsMarkovKernel D ∧
                  (∀ o, D o = (L q (e s o.1)).prod (μ q)) ∧
                  (M (s + q) z).map (fun input => (O input, I input)) = ((M s z).map O) ⊗ₘ D ∧
                  (M (s + q) z).map O = (M s z).map O ∧
                  (∀ input : InputPaths n × C(ℝ≥0, ℝ),
                    (F (s + q) z.1 (S 0 (s + q) z.2 input.1) (scalarArc 0 (s + q) input.2)
                      ⟨s, (show s ≤ s + q from le_self_add)⟩,
                    fun i => S 0 (s + q) z.2 input.1
                      ⟨s, (show s ≤ s + q from le_self_add)⟩ i) = Z (O input)) ∧
                  ∃ hZ : Measurable Z,
                    (M (s + q) z).map (fun input => (O input, T (s + q) z input)) =
                      ((M s z).map O) ⊗ₘ ((P q).comap Z hZ)) ∧
              let b := fun (z : U × V) (i : Fin (n + 1)) =>
                Real.exp (z.1 i.succ - z.2 i)
              let d : U × V → U := fun z => (Fin.snoc (b z) 0 : U) - Fin.cons 0 (b z)
              let H := fun (t : ℝ≥0) (z : U × V) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
                (z.1 + (Fin.snoc (fun i => a.1 i t) (a.2 t) : U),
                  ((fun i => z.2 i + a.1 i t) : V))
              let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
              let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
              let γ := fun (y : V) (i : Fin (n + 1)) =>
                fderiv ℝ ψ y (Pi.single i 1) / ψ y
              (∀ (z : U × V) (f : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
                (∀ t, Integrable f (P t z) ∧ Integrable (fun a => f (H t z a)) (M t z)) ∧
                Tendsto (fun t : ℝ => ((∫ p, f p ∂P t.toNNReal z) - f z) / t)
                  (𝓝[>] (0 : ℝ))
                  (𝓝 ((1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
                    fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
                    ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
                    (∑ i : Fin (n + 1),
                      fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
                    (∑ j : Fin (n + 2), d z j * fderiv ℝ f z (X j)) +
                    ∑ i : Fin (n + 1), γ z.2 i *
                      (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc))))) ∧
              (∀ (f : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
                ∀ (D : Set (U × V)), IsCompact D →
                ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
                  ∀ t : ℝ, 0 < t → t < η → ∀ z ∈ D,
                    |((∫ p, f p ∂P t.toNNReal z) - f z) / t -
                      ((1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
                        fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
                        ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
                        (∑ i : Fin (n + 1),
                          fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
                        (∑ j : Fin (n + 2), d z j * fderiv ℝ f z (X j)) +
                        ∑ i : Fin (n + 1), γ z.2 i *
                          (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc)))| < ε) ∧
              ∀ (f : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
                let G := fun z : U × V =>
                  (1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
                    fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
                    ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
                  (∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
                  (∑ j : Fin (n + 2), d z j * fderiv ℝ f z (X j)) +
                  ∑ i : Fin (n + 1), γ z.2 i *
                    (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc))
                let Xpath := fun (t : ℝ≥0) (z : U × V) (input : InputPaths n × C(ℝ≥0, ℝ)) =>
                  (⟨fun u => (F t z.1 (S 0 t z.2 input.1) (scalarArc 0 t input.2) u,
                    fun k => S 0 t z.2 input.1 u k),
                    (toda_row_lift_joint_path_continuous n t).comp
                      ((continuous_const : Continuous (fun _ : Iic t => (z, input))).prodMk continuous_id)⟩ : C(Iic t, U × V))
                ∀ D : Set (U × V), IsCompact D → ∀ ε : ℝ, 0 < ε →
                  ∃ δ : ℝ, 0 < δ ∧ ∀ (z : U × V) (T : ℝ≥0), 0 < T →
                    ∀ (m : ℕ) (hm : 0 < m),
                    let h : ℝ≥0 := T / m
                    (h : ℝ) < δ →
                    let time := fun j : ℕ => (⟨(min j m : ℕ) * h,
                      (toda_row_lift_stopped_mesh_grid T m hm).1 _ (Nat.min_le_right _ _)⟩ : Iic T)
                    let stateAt := fun input j => Xpath T z input (time j)
                    let a := fun input i => if ∀ j ≤ i, stateAt input j ∈ D then (1 : ℝ) else 0
                    let τ := fun input => Classical.choose
                      (toda_row_lift_exists_first_exit m (fun j => stateAt input j ∈ D))
                    Integrable (fun input => f (stateAt input (τ input)) - f (stateAt input 0)) (M T z) ∧
                    Integrable (fun input => ∑ i ∈ Finset.range m, a input i * G (stateAt input i)) (M T z) ∧
                    |(∫ input, (f (stateAt input (τ input)) - f (stateAt input 0)) ∂M T z) -
                      (h : ℝ) * (∫ input, ∑ i ∈ Finset.range m, a input i * G (stateAt input i) ∂M T z)| ≤ ε * (T : ℝ) := by
  classical
  intro U V A B F
  -- Keep every witness of the accepted localized-step provider.
  obtain ⟨ψ, hs, hψ, htrans⟩ := exists_finite_start_toda_row_lift_localized_step n
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW R
  obtain ⟨hcert, K, hsem, hK, hrest⟩ := htrans W hW
  refine ⟨hcert, K, hsem, hK, ?_⟩
  intro Q S e μ M Tendpoint
  obtain ⟨L, hL, hLS, hLe, P, hP, hP₀, hPcomp, hPf, hterm, hpast, hgen⟩ := hrest
  refine ⟨L, hL, hLS, hLe, P, hP, hP₀, hPcomp, hPf, hterm, hpast, ?_⟩
  intro b d H X Y γ
  refine ⟨hgen.1, hgen.2.1, ?_⟩
  intro f hf hfc G Xpath D hD ε hε
  obtain ⟨hweighted, hlocal⟩ := hgen.2.2 f hf hfc
  obtain ⟨δ, hδ, hbound⟩ := hlocal D hD ε hε
  refine ⟨δ, hδ, ?_⟩
  intro z T hT m hm h hh time stateAt a τ
  have grid := toda_row_lift_stopped_mesh_grid T m hm
  have hpos : 0 < h := div_pos hT (by exact_mod_cast hm)
  have hGc : Measurable G :=
    (toda_row_lift_generator_expression_continuous n ψ hs (fun y => (hψ y).2.1) f hf).measurable
  -- Specialize the two old-arc marginals to this actual full experiment.
  have step (i : ℕ) (hi : i < m) :
      Integrable (fun input => a input i * (f (stateAt input (i + 1)) - f (stateAt input i))) (M T z) ∧
      Integrable (fun input => a input i * G (stateAt input i)) (M T z) ∧
      |(∫ input, a input i * (f (stateAt input (i + 1)) - f (stateAt input i)) ∂M T z) -
        (h : ℝ) * (∫ input, a input i * G (stateAt input i) ∂M T z)| ≤ ε * (h : ℝ) := by
    let s : ℝ≥0 := i * h
    have hsT : s ≤ T := grid.1 i (Nat.le_of_lt hi)
    have hsqT : s + h ≤ T := by rw [← grid.2.1 i]; exact grid.1 (i + 1) hi
    let v := T - (s + h)
    have heq : s + h + v = T := add_tsub_cancel_of_le hsqT
    let r : ℕ → Iic s := fun j => ⟨(min j i : ℕ) * h,
      (toda_row_lift_stopped_mesh_clamp T m i j).1⟩
    have hr : r i = ⟨s, le_rfl⟩ := by apply Subtype.ext; simp only [r, Nat.min_self]; rfl
    obtain ⟨_, _, _, _, hold₀, _, _⟩ := hpast s (T - s) z
    rw [add_tsub_cancel_of_le hsT] at hold₀
    obtain ⟨_, _, _, _, hold₁, _, _⟩ := hpast (s + h) v z
    rw [heq] at hold₁
    have hstep := toda_row_lift_full_step_horizon n s h v T heq hsT hsqT z
      (M T z) (M s z) (M (s + h) z) D hD.measurableSet i r hr f G
      hf.continuous.measurable hGc ε δ hpos hh hold₀ hold₁
      (fun w hw hwb => (hweighted s h z w hw hwb).1) (hbound s h z)
    -- Clamping is the identity at every observation used by the mask.
    have htime (j : ℕ) (hj : j ≤ i) :
        (⟨(r j).1, (r j).2.trans hsT⟩ : Iic T) = time j := by
      apply Subtype.ext
      dsimp only [r, time]
      rw [Nat.min_eq_left hj, Nat.min_eq_left (hj.trans (Nat.le_of_lt hi))]
    have hstart : (⟨s, hsT⟩ : Iic T) = time i := by
      apply Subtype.ext
      dsimp only [time, s]
      rw [Nat.min_eq_left (Nat.le_of_lt hi)]
    have hstop : (⟨s + h, hsqT⟩ : Iic T) = time (i + 1) := by
      apply Subtype.ext
      dsimp only [time]
      rw [Nat.min_eq_left hi, grid.2.1 i]
    -- Identify both full-path tests pointwise before transporting their integrals.
    have hmask (input : InputPaths n × C(ℝ≥0, ℝ)) :
        (if ∀ j ≤ i, Xpath T z input ⟨(r j).1, (r j).2.trans hsT⟩ ∈ D then (1 : ℝ) else 0) = a input i := by
      apply if_congr
      · exact forall_congr' fun j => forall_congr' fun hj => by rw [htime j hj]
      · rfl
      · rfl
    have hinc : (fun input =>
        (if ∀ j ≤ i, Xpath T z input ⟨(r j).1, (r j).2.trans hsT⟩ ∈ D then (1 : ℝ) else 0) *
          (f (Xpath T z input ⟨s + h, hsqT⟩) - f (Xpath T z input ⟨s, hsT⟩))) =
        (fun input => a input i * (f (stateAt input (i + 1)) - f (stateAt input i))) := by
      funext input
      rw [hmask, hstop, hstart]
    have hgenerator : (fun input =>
        (if ∀ j ≤ i, Xpath T z input ⟨(r j).1, (r j).2.trans hsT⟩ ∈ D then (1 : ℝ) else 0) *
          G (Xpath T z input ⟨s, hsT⟩)) =
        (fun input => a input i * G (stateAt input i)) := by
      funext input
      rw [hmask, hstart]
    change Integrable _ _ ∧ Integrable _ _ ∧ _ at hstep
    rw [hinc, hgenerator] at hstep
    exact hstep
  -- Integrate the capped first-exit identity, including exit at the initial time.
  have result := toda_row_lift_integrated_first_exit (M T z) m
    (fun input j => stateAt input j ∈ D) (fun input j => f (stateAt input j))
    (fun input j => G (stateAt input j)) (h : ℝ) ε
    (fun i hi => (step i hi).1) (fun i hi => (step i hi).2.1) (fun i hi => (step i hi).2.2)
  have htotal : (m : ℝ) * (ε * (h : ℝ)) = ε * (T : ℝ) := by
    have ht : (m : ℝ) * (h : ℝ) = (T : ℝ) := congrArg (fun x : ℝ≥0 => (x : ℝ)) grid.2.2
    calc
      _ = ε * ((m : ℝ) * (h : ℝ)) := by ring
      _ = ε * (T : ℝ) := by rw [ht]
  rw [htotal] at result
  exact result

end PathLaws.Polymer.OCY
