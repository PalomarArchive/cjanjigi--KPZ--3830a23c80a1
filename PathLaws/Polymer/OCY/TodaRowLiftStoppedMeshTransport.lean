module

public import PathLaws.Polymer.OCY.TodaRowLiftLocalizedStep
public import PathLaws.Polymer.OCY.TodaRowLiftPathPrefix

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff Topology

namespace PathLaws.Polymer.OCY
open RowLiftAux

/-- Finite stopping telescoping for the grid argument accompanying
`exists_finite_start_toda_row_lift_localized_step`. -/
theorem toda_row_lift_stopped_sum_telescope (m τ : ℕ) (hτ : τ ≤ m) (v : ℕ → ℝ) :
    (∑ i ∈ Finset.range m, (if i < τ then (1 : ℝ) else 0) * (v (i + 1) - v i)) =
      v τ - v 0 := by
  classical
  -- Terms at and after the stopping index vanish.
  have htruncate :
      (∑ i ∈ Finset.range m, (if i < τ then (1 : ℝ) else 0) * (v (i + 1) - v i)) =
        ∑ i ∈ Finset.range τ, (v (i + 1) - v i) := by
    rw [← Finset.sum_subset (Finset.range_mono hτ)]
    · apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      simp only [hi, ite_true, one_mul]
    · intro i hi hiτ
      have hn : ¬ i < τ := by simpa only [Finset.mem_range] using hiτ
      simp only [hn, ite_false, zero_mul]
  -- Adjacent values cancel in the finite sum.
  have htelescope (k : ℕ) :
      (∑ i ∈ Finset.range k, (v (i + 1) - v i)) = v k - v 0 := by
    induction k with
    | zero => simp only [Finset.range_zero, Finset.sum_empty, sub_self]
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  exact htruncate.trans (htelescope τ)

/-- The first-exit mask telescopes the grid increments, using the stopping identity
`toda_row_lift_stopped_sum_telescope` and the localized-step grid convention.
See `exists_finite_start_toda_row_lift_localized_step`. -/
theorem toda_row_lift_first_exit_sum (m τ : ℕ) (p : ℕ → Prop) [DecidablePred p]
    (hτ : τ ≤ m) (hbefore : ∀ j < τ, p j) (hexit : τ < m → ¬ p τ) (v : ℕ → ℝ) :
    (∑ i ∈ Finset.range m, (if ∀ j ≤ i, p j then (1 : ℝ) else 0) *
      (v (i + 1) - v i)) = v τ - v 0 := by
  classical
  -- Before the first exit all observations are in the set; afterwards the exit persists in the mask.
  have hmask (i : ℕ) (hi : i < m) : (∀ j ≤ i, p j) ↔ i < τ := by
    constructor
    · intro hall
      by_contra hn
      have hle : τ ≤ i := Nat.le_of_not_gt hn
      exact hexit (lt_of_le_of_lt hle hi) (hall τ hle)
    · intro hlt j hj
      exact hbefore j (lt_of_le_of_lt hj hlt)
  -- Apply the finite telescoping identity to the equal masks.
  calc
    _ = ∑ i ∈ Finset.range m, (if i < τ then (1 : ℝ) else 0) *
        (v (i + 1) - v i) := by
          apply Finset.sum_congr rfl
          intro i hi
          simp only [hmask i (Finset.mem_range.mp hi)]
    _ = v τ - v 0 := toda_row_lift_stopped_sum_telescope m τ hτ v

/-- The old-arc equality in `exists_finite_start_toda_row_lift_localized_step`
transports the joint path under the same full-driver measures. -/
theorem toda_row_lift_joint_path_prefix_of_old_arcs (n : ℕ) (s q : ℝ≥0)
    (z : TodaState (n + 1) × TodaState n)
    (μ ν : Measure (InputPaths n × C(ℝ≥0, ℝ))) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let A := fun t : ℝ≥0 => C(Iic t, EuclideanSpace ℝ (Fin (n + 1)))
    let S := fun (t : ℝ≥0) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => z.2 i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ : A t)
    let F := Classical.choose (exists_toda_row_lift_path n)
    let O := fun a : InputPaths n × C(ℝ≥0, ℝ) =>
      (S s a.1, scalarArc 0 s a.2)
    let X := fun (t : ℝ≥0) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      (⟨fun u => (F t z.1 (S t a.1) (scalarArc 0 t a.2) u,
          fun i => S t a.1 u i),
        (toda_row_lift_joint_path_continuous n t).comp
          ((continuous_const : Continuous (fun _ : Iic t => (z, a))).prodMk continuous_id)⟩ :
        C(Iic t, U × V))
    let pre : C(Iic s, Iic (s + q)) :=
      ⟨fun u => ⟨u.1, u.2.trans (show s ≤ s + q from le_self_add)⟩,
        continuous_subtype_val.subtype_mk _⟩
    μ.map O = ν.map O →
      μ.map (fun a => (X (s + q) a).comp pre) = ν.map (X s) := by
  classical
  intro U V A S F O X pre hold
  let G := fun o : A s × C(Iic s, ℝ) =>
    (⟨fun u => (F s z.1 o.1 o.2 u, fun i => o.1 u i),
      (F s z.1 o.1 o.2).continuous.prodMk
        (continuous_pi fun i =>
          (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).comp o.1.continuous)⟩ :
      C(Iic s, U × V))
  -- Measurability of the old arcs and their lifted path permits map composition.
  have hO : Measurable O := by
    apply Measurable.prodMk
    · apply ContinuousMap.measurable_iff_eval.2
      intro u
      apply (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp
      exact Measurable.of_eval fun i => measurable_const.add
        ((ContinuousMap.measurable_eval (0 + u.1)).comp
          (measurable_pi_apply i |>.comp measurable_fst))
    · exact (measurable_scalarArc 0 s).comp measurable_snd
  have hG : Measurable G := by
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    apply Measurable.prodMk
    · exact (continuous_eval_const u).measurable.comp
        (((Classical.choose_spec (exists_toda_row_lift_path n)).1 s).measurable.comp
          (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
    · apply Measurable.of_eval
      intro i
      exact (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).measurable.comp
        ((ContinuousMap.measurable_eval u).comp measurable_fst)
  -- Prefix coherence identifies the long restriction and the short path as the same lift.
  have hlong : (fun a => (X (s + q) a).comp pre) = G ∘ O := by
    funext a
    apply ContinuousMap.ext
    intro u
    exact toda_row_lift_joint_path_prefix_apply n s q z a u
  have hshort : X s = G ∘ O := by
    funext a
    rfl
  -- Map the supplied old-arc equality through that lift.
  rw [hlong, hshort, ← Measure.map_map hG hO, ← Measure.map_map hG hO, hold]

open Classical in
/-- A finite past-membership test is a measurable, bounded weight supported at
its last observation, as required by `exists_finite_start_toda_row_lift_localized_step`. -/
theorem toda_row_lift_past_membership_weight
    {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]
    (K : Set E) (hK : MeasurableSet K) (i : ℕ) (x : ℕ → A → E)
    (hx : ∀ j, Measurable (x j)) :
    let a : A → ℝ := fun o => if ∀ j ≤ i, x j o ∈ K then 1 else 0
    Measurable a ∧ (∀ o, |a o| ≤ 1) ∧ (∀ o, x i o ∉ K → a o = 0) := by
  intro a
  -- A finite conjunction of measurable observations is measurable.
  have hset : MeasurableSet {o : A | ∀ j ≤ i, x j o ∈ K} := by
    have heq : {o : A | ∀ j ≤ i, x j o ∈ K} =
        ⋂ j ∈ Set.Iic i, (x j) ⁻¹' K := by
      ext o
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
    rw [heq]
    exact MeasurableSet.biInter (Set.to_countable _) (fun j _ => hK.preimage (hx j))
  refine ⟨Measurable.ite hset measurable_const measurable_const, ?_, ?_⟩
  · -- The weight takes only the values zero and one.
    intro o
    dsimp only [a]
    split <;> norm_num
  · -- Failure of the last observation forces the whole past-membership test to fail.
    intro o ho
    have hn : ¬ (∀ j ≤ i, x j o ∈ K) := fun h => ho (h i le_rfl)
    simp only [a, hn, ite_false]

/-- Every finite observation sequence has a first exit capped at the horizon,
including the initial observation, for the grid in
`exists_finite_start_toda_row_lift_localized_step`. -/
theorem toda_row_lift_exists_first_exit (m : ℕ) (p : ℕ → Prop) :
    ∃ τ, τ ≤ m ∧ (∀ j < τ, p j) ∧ (τ < m → ¬ p τ) := by
  classical
  induction m with
  | zero =>
    -- At a zero horizon the cap is zero, regardless of the initial observation.
    exact ⟨0, le_rfl, by intro j hj; exact (Nat.not_lt_zero j hj).elim, by simp only [lt_self_iff_false, IsEmpty.forall_iff]⟩
  | succ m ih =>
    obtain ⟨τ, hτ, hbefore, hexit⟩ := ih
    by_cases hlt : τ < m
    · -- An earlier exit remains the first exit when the horizon grows.
      refine ⟨τ, Nat.le_trans hτ (Nat.le_succ m), hbefore, ?_⟩
      intro _
      exact hexit hlt
    · have heq : τ = m := Nat.le_antisymm hτ (Nat.le_of_not_gt hlt)
      subst τ
      by_cases hm : p m
      · -- The old endpoint is inside, so extend the cap by one.
        refine ⟨m + 1, le_rfl, ?_, by simp only [lt_self_iff_false, IsEmpty.forall_iff]⟩
        intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hbefore j hj
        · exact hm
      · -- The old endpoint is outside, so it is the first exit.
        exact ⟨m, Nat.le_succ m, hbefore, fun _ => hm⟩

/-- Summing the one-step errors from
`exists_finite_start_toda_row_lift_localized_step` gives a finite mesh error. -/
theorem toda_row_lift_sum_step_errors (m : ℕ) (h ε : ℝ) (u g : ℕ → ℝ)
    (herr : ∀ i < m, |u i - h * g i| ≤ ε * h) :
    |(∑ i ∈ Finset.range m, u i) - h * (∑ i ∈ Finset.range m, g i)| ≤
      (m : ℝ) * (ε * h) := by
  -- Put the difference inside the finite sum, then use the triangle inequality.
  have hdiff : (∑ i ∈ Finset.range m, u i) - h * (∑ i ∈ Finset.range m, g i) =
      ∑ i ∈ Finset.range m, (u i - h * g i) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hdiff]
  calc
    |∑ i ∈ Finset.range m, (u i - h * g i)| ≤
        ∑ i ∈ Finset.range m, |u i - h * g i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range m, ε * h := by
      apply Finset.sum_le_sum
      intro i hi
      exact herr i (Finset.mem_range.mp hi)
    _ = (m : ℝ) * (ε * h) := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Measurable tests of a restricted joint path have the same integrability and
expectation under the old-arc equality from
`exists_finite_start_toda_row_lift_localized_step`, via
`toda_row_lift_joint_path_prefix_of_old_arcs`. -/
theorem toda_row_lift_joint_path_prefix_test (n : ℕ) (s q : ℝ≥0)
    (z : TodaState (n + 1) × TodaState n)
    (μ ν : Measure (InputPaths n × C(ℝ≥0, ℝ))) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let A := fun t : ℝ≥0 => C(Iic t, EuclideanSpace ℝ (Fin (n + 1)))
    let S := fun (t : ℝ≥0) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => z.2 i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ : A t)
    let F := Classical.choose (exists_toda_row_lift_path n)
    let O := fun a : InputPaths n × C(ℝ≥0, ℝ) =>
      (S s a.1, scalarArc 0 s a.2)
    let X := fun (t : ℝ≥0) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      (⟨fun u => (F t z.1 (S t a.1) (scalarArc 0 t a.2) u,
          fun i => S t a.1 u i),
        (toda_row_lift_joint_path_continuous n t).comp
          ((continuous_const : Continuous (fun _ : Iic t => (z, a))).prodMk continuous_id)⟩ :
        C(Iic t, U × V))
    let pre : C(Iic s, Iic (s + q)) :=
      ⟨fun u => ⟨u.1, u.2.trans (show s ≤ s + q from le_self_add)⟩,
        continuous_subtype_val.subtype_mk _⟩
    μ.map O = ν.map O →
    ∀ J : C(Iic s, U × V) → ℝ, Measurable J →
      Integrable (fun a => J (X s a)) ν →
      Integrable (fun a => J ((X (s + q) a).comp pre)) μ ∧
      (∫ a, J ((X (s + q) a).comp pre) ∂μ) = ∫ a, J (X s a) ∂ν := by
  classical
  intro U V A S F O X pre hold J hJ hshort
  -- Evaluation measurability of the literal joint paths permits transport of tests.
  have hX (t : ℝ≥0) : Measurable (X t) := by
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    exact ((toda_row_lift_joint_path_continuous n t).comp
      (((continuous_const : Continuous (fun _ : InputPaths n × C(ℝ≥0, ℝ) => z))).prodMk
        continuous_id |>.prodMk continuous_const)).measurable
  have hpre : Measurable (fun a => (X (s + q) a).comp pre) := by
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    exact (ContinuousMap.measurable_eval (pre u)).comp (hX (s + q))
  -- Use the same supplied measures; no existential family of path laws is selected.
  have hlaw := toda_row_lift_joint_path_prefix_of_old_arcs n s q z μ ν hold
  constructor
  · -- Pull integrability back from the equal pushforward laws.
    have hleft := integrable_map_measure (μ := μ) hJ.aestronglyMeasurable hpre.aemeasurable
    have hright := integrable_map_measure (μ := ν) hJ.aestronglyMeasurable (hX s).aemeasurable
    have hmap : Integrable J (μ.map (fun a => (X (s + q) a).comp pre)) ↔
        Integrable J (ν.map (X s)) := by rw [hlaw]
    exact hleft.mp (hmap.mpr (hright.mpr hshort))
  · -- The Bochner map identity transports the expectation of the integrable test.
    rw [← integral_map hpre.aemeasurable hJ.aestronglyMeasurable,
      hlaw, integral_map (hX s).aemeasurable hJ.aestronglyMeasurable]

open Classical in
/-- The past-membership weight can be inserted into the two certificates at a
fixed step from `exists_finite_start_toda_row_lift_localized_step`. -/
theorem toda_row_lift_past_membership_localized_step
    (n : ℕ) (s q : ℝ≥0) (z : TodaState (n + 1) × TodaState n)
    (ν μ : Measure (InputPaths n × C(ℝ≥0, ℝ)))
    (K : Set (TodaState (n + 1) × TodaState n)) (hK : MeasurableSet K)
    (i : ℕ) (r : ℕ → Iic s) (hr : r i = ⟨s, le_rfl⟩)
    (f G : TodaState (n + 1) × TodaState n → ℝ) (ε δ : ℝ)
    (hq : 0 < q) (hqδ : (q : ℝ) < δ) :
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
    let Z := fun o : A × B => (F s z.1 o.1 o.2 ⟨s, le_rfl⟩, fun k => o.1 ⟨s, le_rfl⟩ k)
    let T := fun input : InputPaths n × C(ℝ≥0, ℝ) =>
      (F (s + q) z.1 (S (s + q) input.1) (scalarArc 0 (s + q) input.2)
        ⟨s + q, le_rfl⟩, fun k => S (s + q) input.1 ⟨s + q, le_rfl⟩ k)
    let x := fun j (o : A × B) => (F s z.1 o.1 o.2 (r j), fun k => o.1 (r j) k)
    (∀ a : A × B → ℝ, Measurable a → (∀ o, |a o| ≤ 1) →
      Integrable (fun input => a (O input) * (f (T input) - f (Z (O input)))) μ) →
    (0 < q → (q : ℝ) < δ → ∀ a : A × B → ℝ, Measurable a →
      (∀ o, |a o| ≤ 1) → (∀ o, Z o ∉ K → a o = 0) →
      Integrable (fun o => a o * G (Z o)) (ν.map O) ∧
      |(∫ input, a (O input) * (f (T input) - f (Z (O input))) ∂μ) -
        (q : ℝ) * (∫ o, a o * G (Z o) ∂(ν.map O))| ≤ ε * (q : ℝ)) →
    let a : A × B → ℝ := fun o => if ∀ j ≤ i, x j o ∈ K then 1 else 0
    Integrable (fun input => a (O input) * (f (T input) - f (Z (O input)))) μ ∧
    Integrable (fun o => a o * G (Z o)) (ν.map O) ∧
    |(∫ input, a (O input) * (f (T input) - f (Z (O input))) ∂μ) -
      (q : ℝ) * (∫ o, a o * G (Z o) ∂(ν.map O))| ≤ ε * (q : ℝ) := by
  classical
  intro A B S F O Z T x hstep hlocal a
  -- Evaluating the continuous lift and lower arc makes each observation measurable.
  have hx (j : ℕ) : Measurable (x j) := by
    apply Measurable.prodMk
    · exact (continuous_eval_const (r j)).measurable.comp
        (((Classical.choose_spec (exists_toda_row_lift_path n)).1 s).measurable.comp
          (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
    · apply Measurable.of_eval
      intro k
      exact (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) k).measurable.comp
        ((ContinuousMap.measurable_eval (r j)).comp measurable_fst)
  -- The last observation is the endpoint, so the mask has the required support.
  obtain ⟨ha, hab, has⟩ := toda_row_lift_past_membership_weight K hK i x hx
  have hsupp (o : A × B) (ho : Z o ∉ K) : a o = 0 := by
    apply has o
    simpa only [x, Z, hr] using ho
  -- Apply both certificates to this same past weight.
  exact ⟨hstep a ha hab, hlocal hq hqδ a ha hab hsupp⟩

open Classical in
/-- The path tests used with `toda_row_lift_joint_path_prefix_test` are
measurable for a finite past-membership mask.
See `toda_row_lift_joint_path_prefix_apply`. -/
theorem toda_row_lift_past_membership_path_tests_measurable
    (n : ℕ) (s : ℝ≥0) (K : Set (TodaState (n + 1) × TodaState n))
    (hK : MeasurableSet K) (i : ℕ) (r : ℕ → Iic s)
    (f G : TodaState (n + 1) × TodaState n → ℝ)
    (hf : Measurable f) (hG : Measurable G) (u v : Iic s) :
    let a := fun p : C(Iic s, TodaState (n + 1) × TodaState n) =>
      if ∀ j ≤ i, p (r j) ∈ K then (1 : ℝ) else 0
    Measurable (fun p => a p * G (p u)) ∧
    Measurable (fun p => a p * (f (p u) - f (p v))) := by
  intro a
  -- Each observation is measurable, and their finite membership mask is measurable.
  have ha : Measurable a :=
    (toda_row_lift_past_membership_weight K hK i
      (fun j (p : C(Iic s, TodaState (n + 1) × TodaState n)) => p (r j))
      (fun j => ContinuousMap.measurable_eval (r j))).1
  -- Compose endpoint evaluations with the generator and test function.
  exact ⟨ha.mul (hG.comp (ContinuousMap.measurable_eval u)),
    ha.mul ((hf.comp (ContinuousMap.measurable_eval u)).sub
      (hf.comp (ContinuousMap.measurable_eval v)))⟩

open Classical in
/-- Transport the masked generator test along the old-arc equality in
`toda_row_lift_joint_path_prefix_test`.
See `toda_row_lift_joint_path_prefix_apply`. -/
theorem toda_row_lift_past_membership_generator_prefix
    (n : ℕ) (s q : ℝ≥0) (z : TodaState (n + 1) × TodaState n)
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
    let Z := fun o : A × B => (F s z.1 o.1 o.2 ⟨s, le_rfl⟩, fun k => o.1 ⟨s, le_rfl⟩ k)
    let x := fun j (o : A × B) => (F s z.1 o.1 o.2 (r j), fun k => o.1 (r j) k)
    let a := fun o : A × B => if ∀ j ≤ i, x j o ∈ K then (1 : ℝ) else 0
    let X := fun (t : ℝ≥0) (input : InputPaths n × C(ℝ≥0, ℝ)) =>
      (⟨fun u => (F t z.1 (S t input.1) (scalarArc 0 t input.2) u,
          fun k => S t input.1 u k),
        (toda_row_lift_joint_path_continuous n t).comp
          ((continuous_const : Continuous (fun _ : Iic t => (z, input))).prodMk continuous_id)⟩ :
        C(Iic t, U × V))
    let pre : C(Iic s, Iic (s + q)) :=
      ⟨fun u => ⟨u.1, u.2.trans (show s ≤ s + q from le_self_add)⟩,
        continuous_subtype_val.subtype_mk _⟩
    let J := fun p : C(Iic s, U × V) =>
      (if ∀ j ≤ i, p (r j) ∈ K then (1 : ℝ) else 0) * G (p ⟨s, le_rfl⟩)
    μ.map O = ν.map O →
    Integrable (fun o => a o * G (Z o)) (ν.map O) →
    Integrable (fun input => J ((X (s + q) input).comp pre)) μ ∧
    (∫ input, J ((X (s + q) input).comp pre) ∂μ) =
      ∫ o, a o * G (Z o) ∂(ν.map O) := by
  classical
  intro U V A B S F O Z x a X pre J hold hi
  -- The old pair of arcs is a measurable function of the original drivers.
  have hO : Measurable O := by
    apply Measurable.prodMk
    · apply ContinuousMap.measurable_iff_eval.2
      intro u
      apply (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp
      exact Measurable.of_eval fun k => measurable_const.add
        ((ContinuousMap.measurable_eval (0 + u.1)).comp
          (measurable_pi_apply k |>.comp measurable_fst))
    · exact (measurable_scalarArc 0 s).comp measurable_snd
  -- Lifted old arcs and their endpoint give a measurable generator integrand.
  have hx (j : ℕ) : Measurable (x j) := by
    apply Measurable.prodMk
    · exact (continuous_eval_const (r j)).measurable.comp
        (((Classical.choose_spec (exists_toda_row_lift_path n)).1 s).measurable.comp
          (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
    · apply Measurable.of_eval
      intro k
      exact (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) k).measurable.comp
        ((ContinuousMap.measurable_eval (r j)).comp measurable_fst)
  have hZ : Measurable Z := by
    apply Measurable.prodMk
    · exact (continuous_eval_const (⟨s, le_rfl⟩ : Iic s)).measurable.comp
        (((Classical.choose_spec (exists_toda_row_lift_path n)).1 s).measurable.comp
          (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
    · apply Measurable.of_eval
      intro k
      exact (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) k).measurable.comp
        ((ContinuousMap.measurable_eval (⟨s, le_rfl⟩ : Iic s)).comp measurable_fst)
  have ha : Measurable a := (toda_row_lift_past_membership_weight K hK i x hx).1
  have hg : Measurable (fun o => a o * G (Z o)) := ha.mul (hG.comp hZ)
  have hJ : Measurable J :=
    (toda_row_lift_past_membership_path_tests_measurable n s K hK i r
      G G hG hG ⟨s, le_rfl⟩ ⟨s, le_rfl⟩).1
  -- Pull the old-arc integral back to the short full-driver law.
  have hshort : (fun input => J (X s input)) = (fun input => a (O input) * G (Z (O input))) := rfl
  have hshorti : Integrable (fun input => J (X s input)) ν := by
    rw [hshort]
    exact (integrable_map_measure hg.aestronglyMeasurable hO.aemeasurable).1 hi
  have hshortint : (∫ input, J (X s input) ∂ν) = ∫ o, a o * G (Z o) ∂(ν.map O) := by
    rw [hshort, integral_map hO.aemeasurable hg.aestronglyMeasurable]
  -- The accepted old-arc equality transports the same path test to the long law.
  obtain ⟨htransport, hint⟩ :=
    toda_row_lift_joint_path_prefix_test n s q z μ ν hold J hJ hshorti
  exact ⟨htransport, hint.trans hshortint⟩

open Classical in
/-- Transport a masked increment using `toda_row_lift_joint_path_prefix_test`
and the pointwise identity `toda_row_lift_joint_path_prefix_apply`. -/
theorem toda_row_lift_past_membership_increment_prefix
    (n : ℕ) (s q v : ℝ≥0) (z : TodaState (n + 1) × TodaState n)
    (μ ν : Measure (InputPaths n × C(ℝ≥0, ℝ)))
    (K : Set (TodaState (n + 1) × TodaState n)) (hK : MeasurableSet K)
    (i : ℕ) (r : ℕ → Iic s) (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : Measurable f) :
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
    let x := fun j (o : A × B) => (F s z.1 o.1 o.2 (r j), fun k => o.1 (r j) k)
    let a := fun o : A × B => if ∀ j ≤ i, x j o ∈ K then (1 : ℝ) else 0
    let X := fun (t : ℝ≥0) (input : InputPaths n × C(ℝ≥0, ℝ)) =>
      (⟨fun u => (F t z.1 (S t input.1) (scalarArc 0 t input.2) u,
          fun k => S t input.1 u k),
        (toda_row_lift_joint_path_continuous n t).comp
          ((continuous_const : Continuous (fun _ : Iic t => (z, input))).prodMk continuous_id)⟩ :
        C(Iic t, U × V))
    let incl := fun u : Iic s => (⟨u.1, u.2.trans (show s ≤ s + q from le_self_add)⟩ : Iic (s + q))
    let pre : C(Iic (s + q), Iic (s + q + v)) :=
      ⟨fun u => ⟨u.1, u.2.trans (show s + q ≤ s + q + v from le_self_add)⟩,
        continuous_subtype_val.subtype_mk _⟩
    let J := fun p : C(Iic (s + q), U × V) =>
      (if ∀ j ≤ i, p (incl (r j)) ∈ K then (1 : ℝ) else 0) *
        (f (p ⟨s + q, le_rfl⟩) - f (p (incl ⟨s, le_rfl⟩)))
    μ.map Ostep = ν.map Ostep →
    Integrable (fun input => a (O input) *
      (f (X (s + q) input ⟨s + q, le_rfl⟩) - f (Z (O input)))) ν →
    Integrable (fun input => J ((X (s + q + v) input).comp pre)) μ ∧
    (∫ input, J ((X (s + q + v) input).comp pre) ∂μ) =
      ∫ input, a (O input) *
        (f (X (s + q) input ⟨s + q, le_rfl⟩) - f (Z (O input))) ∂ν := by
  classical
  intro U V A B S F O Ostep Z x a X incl pre J hold hi
  -- The finite mask and both evaluations define a measurable path test.
  have hJ : Measurable J :=
    (toda_row_lift_past_membership_path_tests_measurable n (s + q) K hK i
      (fun j => incl (r j)) f f hf hf ⟨s + q, le_rfl⟩ (incl ⟨s, le_rfl⟩)).2
  -- Prefix coherence identifies every earlier evaluation with its old-arc lift.
  have hp (input : InputPaths n × C(ℝ≥0, ℝ)) (u : Iic s) :
      X (s + q) input (incl u) =
        (F s z.1 (S s input.1) (scalarArc 0 s input.2) u, fun k => S s input.1 u k) :=
    toda_row_lift_joint_path_prefix_apply n s q z input u
  have hshort : (fun input => J (X (s + q) input)) =
      (fun input => a (O input) *
        (f (X (s + q) input ⟨s + q, le_rfl⟩) - f (Z (O input)))) := by
    funext input
    dsimp only [J, a, x, O, Z]
    simp only [hp]
  -- Apply the old-arc projection at the end of the step to transport the test.
  obtain ⟨htransport, hint⟩ :=
    toda_row_lift_joint_path_prefix_test n (s + q) v z μ ν hold J hJ (hshort ▸ hi)
  exact ⟨htransport, hint.trans (by rw [hshort])⟩

end PathLaws.Polymer.OCY
