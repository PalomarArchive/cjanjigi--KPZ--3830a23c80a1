module

public import PathLaws.Polymer.OCY.TodaRowLinkKernelEquality
public import PathLaws.Polymer.OCY.TodaRowLinkMarkovProjection
public import PathLaws.Polymer.OCY.TodaRowLiftDrift
public import PathLaws.Polymer.OCY.TodaRowLiftPathPrefix

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
open Set

namespace PathLaws.Polymer.OCY

open RowLiftAux

/-- The scalar weights in `exists_finite_start_toda_row_lift_drift_restart`
and `exists_finite_start_toda_row_lift_stopped_mesh` use the same Whittaker
function, by the uniqueness in `existsUnique_whittaker_value`. -/
theorem toda_row_lift_restart_whittaker_eq (n : ℕ) :
    Classical.choose (exists_finite_start_toda_row_lift_drift_restart n) =
      Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n) := by
  classical
  -- Both witnesses have the same pointwise Whittaker characterization.
  funext y
  exact (existsUnique_whittaker_value n y).unique
    ((Classical.choose_spec (exists_finite_start_toda_row_lift_drift_restart n)).2.1 y)
    ((Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh n)).2.1 y)

/-- An endpoint-map representation using the literal driver weight determines
the joint kernel of `exists_finite_start_toda_row_lift_joint_dynkin`; its
potential is interval integrable by `row_lift_killing_factor_le_one`. -/
theorem toda_row_lift_endpoint_kernel_eq (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (ψ : TodaState n → ℝ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (P : ℝ≥0 → Kernel (TodaState (n + 1) × TodaState n)
      (TodaState (n + 1) × TodaState n)) :
    let F := Classical.choose (exists_toda_row_lift_path n)
    let S := fun (t : ℝ≥0) (y : TodaState n) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let R := fun (t : ℝ≥0) (y : TodaState n) (v : InputPaths n) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)))) *
        ψ (fun i => y i + v i t) / ψ y
    let M := fun t (z : TodaState (n + 1) × TodaState n) =>
      ((brownianInputLaw n W).withDensity (fun v => ENNReal.ofReal (R t z.2 v))).prod W.toMeasure
    (∀ t z, P t z = (M t z).map (fun a : InputPaths n × C(ℝ≥0, ℝ) =>
      (F t z.1 (S t z.2 a.1) (scalarArc 0 t a.2) ⟨t, le_rfl⟩,
        fun i => S t z.2 a.1 ⟨t, le_rfl⟩ i))) →
    (∀ (t : ℝ≥0) (y : TodaState n) (v : InputPaths n),
      IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    P = Classical.choose (exists_finite_start_toda_row_lift_joint_dynkin n W hW) := by
  classical
  intro F S R M hP
  refine ⟨?_, ?_⟩
  · -- The accepted killing-factor bound includes integrability of the potential.
    intro t y v
    exact (row_lift_killing_factor_le_one n t y v).1
  -- The two literal weights agree by the Whittaker characterization.
  have heq : ψ = Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n) :=
    funext fun y => (existsUnique_whittaker_value n y).unique (hψ y)
      ((Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh n)).2.1 y)
  subst ψ
  -- The accepted Dynkin marginal is the same endpoint pushforward.
  funext t
  ext z A hA
  have hmarg := (Classical.choose_spec
    (exists_finite_start_toda_row_lift_joint_dynkin n W hW)).2.2.2.1 t z ⟨t, le_rfl⟩
  exact congrArg (fun μ : Measure _ => μ A) ((hP t z).trans hmarg)

/-- The driver-past consistency and next-endpoint identity in
`exists_finite_start_toda_row_lift_drift_restart` holds for the particular
joint kernel selected by `exists_finite_start_toda_row_lift_joint_dynkin`. -/
theorem toda_row_lift_chosen_kernel_restart (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (s q : ℝ≥0) (z : TodaState (n + 1) × TodaState n) :
    let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let A := fun t : ℝ≥0 => C(Iic t, EuclideanSpace ℝ (Fin (n + 1)))
    let B := fun t : ℝ≥0 => C(Iic t, ℝ)
    let F := Classical.choose (exists_toda_row_lift_path n)
    let S := fun (a t : ℝ≥0) (y : TodaState n) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (a + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ : A t)
    let e := fun (t : ℝ≥0) (p : A t) => fun i => p ⟨t, le_rfl⟩ i
    let R := fun (t : ℝ≥0) (y : TodaState n) (v : InputPaths n) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)))) *
        ψ (fun i => y i + v i t) / ψ y
    let M := fun t (p : TodaState (n + 1) × TodaState n) =>
      ((brownianInputLaw n W).withDensity (fun v => ENNReal.ofReal (R t p.2 v))).prod W.toMeasure
    let T := fun (t : ℝ≥0) (input : InputPaths n × C(ℝ≥0, ℝ)) =>
      (F t z.1 (S 0 t z.2 input.1) (scalarArc 0 t input.2) ⟨t, le_rfl⟩,
        e t (S 0 t z.2 input.1))
    let O := fun input : InputPaths n × C(ℝ≥0, ℝ) =>
      (S 0 s z.2 input.1, scalarArc 0 s input.2)
    let Z := fun o : A s × B s => (F s z.1 o.1 o.2 ⟨s, le_rfl⟩, e s o.1)
    (∀ (t : ℝ≥0) (y : TodaState n) (v : InputPaths n),
      IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    ((M (s + q) z).map O = (M s z).map O ∧
    ∃ hZ : Measurable Z,
      (M (s + q) z).map (fun input => (O input, T (s + q) input)) =
        ((M s z).map O) ⊗ₘ
          (((Classical.choose (exists_finite_start_toda_row_lift_joint_dynkin n W hW)) q).comap Z hZ)) := by
  classical
  intro ψ A B F S e R M T O Z
  refine ⟨?_, ?_⟩
  · -- The accepted killing-factor bound includes integrability of the potential.
    intro t y v
    exact (row_lift_killing_factor_le_one n t y v).1
  -- Obtain the literal restart certificate and match its scalar weight.
  have hspec := Classical.choose_spec (exists_finite_start_toda_row_lift_drift_restart n)
  rw [toda_row_lift_restart_whittaker_eq n] at hspec
  obtain ⟨_, _, hrestart⟩ := hspec
  obtain ⟨_, K, _, _, L, _, _, _, P, _, _, _, _, hterminal, hpast, _⟩ := hrestart W hW
  -- Its endpoint law identifies its kernel with the chosen Dynkin kernel.
  have hP : P = Classical.choose (exists_finite_start_toda_row_lift_joint_dynkin n W hW) := by
    exact (toda_row_lift_endpoint_kernel_eq n W hW ψ
      ((Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh n)).2.1) P
      (by
        intro t p
        exact (hterminal t p).1.symm)).2
  -- Transfer the full driver past and next endpoint to that same kernel.
  obtain ⟨D, hD, hDlaw, hpair, hprefix, hpath, hZ, hjoint⟩ := hpast s q z
  rw [hP] at hjoint
  exact ⟨hprefix, hZ, hjoint⟩

/-- Each earlier state is a measurable function of the driver past, using the
joint row lift from `exists_toda_row_lift_path`. -/
theorem toda_row_lift_past_state_measurable (n : ℕ) (s : ℝ≥0)
    (z : TodaState (n + 1) × TodaState n) (u : Iic s) :
    Measurable (fun o : C(Iic s, EuclideanSpace ℝ (Fin (n + 1))) × C(Iic s, ℝ) =>
      ((Classical.choose (exists_toda_row_lift_path n)) s z.1 o.1 o.2 u,
        fun i => o.1 u i)) := by
  -- The upper lift is continuous in its two past arcs, then evaluated at u.
  apply Measurable.prodMk
  · exact (continuous_eval_const u).measurable.comp
      (((Classical.choose_spec (exists_toda_row_lift_path n)).1 s).measurable.comp
        (measurable_const.prodMk (measurable_fst.prodMk measurable_snd)))
  -- The lower row is the coordinatewise evaluation of the lower arc.
  · apply Measurable.of_eval
    intro i
    exact (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).measurable.comp
      ((ContinuousMap.measurable_eval u).comp measurable_fst)

/-- A measurable past weight can be integrated through the joint restart
identity of `toda_row_lift_chosen_kernel_restart`. -/
theorem row_lift_restart_lintegral {Ω A E : Type*}
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace E]
    (μ ν : Measure Ω) [SFinite ν] (O : Ω → A) (T : Ω → E) (Z : A → E)
    (hO : Measurable O) (hT : Measurable T) (hZ : Measurable Z)
    (P : Kernel E E) [IsMarkovKernel P]
    (hjoint : μ.map (fun ω => (O ω, T ω)) = (ν.map O) ⊗ₘ (P.comap Z hZ))
    (f : A → ℝ≥0∞) (g : E → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ ω, f (O ω) * g (T ω) ∂μ) =
      ∫⁻ ω, f (O ω) * (∫⁻ y, g y ∂P (Z (O ω))) ∂ν := by
  -- Push the product of past and endpoint tests to their joint law.
  have hfg : Measurable (fun p : A × E => f p.1 * g p.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  rw [← lintegral_map hfg (hO.prodMk hT), hjoint, Measure.lintegral_compProd hfg]
  -- Integrate the next endpoint conditionally on the past, then pull back O.
  have hinner : Measurable (fun a => f a * ∫⁻ y, g y ∂P (Z a)) :=
    hf.mul ((hg.lintegral_kernel (κ := P)).comp hZ)
  simp_rw [Kernel.comap_apply, lintegral_const_mul _ hg]
  rw [lintegral_map hinner hO]

/-- Appending a final transition to the hidden tower of
`row_link_finite_tower` makes its last test the new terminal function. -/
theorem row_link_hidden_tower_append {U V : Type*}
    [MeasurableSpace U] [MeasurableSpace V]
    (P : ℝ≥0 → Kernel (U × V) (U × V))
    (g : U × V → ℝ≥0∞) (l : List (ℝ≥0 × (U → ℝ≥0∞)))
    (t : ℝ≥0) (f : U → ℝ≥0∞) (z : U × V) :
    rowLinkHiddenTower P g (l ++ [(t, f)]) z =
      rowLinkHiddenTower P (fun w => f w.1 * ∫⁻ y, g y ∂P t w) l z := by
  induction l generalizing z with
  | nil => rfl
  | cons p rest ih =>
    -- The first factor is unchanged; apply the induction to the tail.
    change p.2 z.1 * (∫⁻ y, rowLinkHiddenTower P g (rest ++ [(t, f)]) y ∂P p.1 z) =
      p.2 z.1 * ∫⁻ y, rowLinkHiddenTower P
        (fun w => f w.1 * ∫⁻ v, g v ∂P t w) rest y ∂P p.1 z
    congr 1
    exact lintegral_congr (fun y => ih y)

/-- The tests before the terminal time in the finite tower of
`row_link_observed_tower`. Each test precedes its corresponding duration. -/
noncomputable def rowLinkPastProduct {U : Type*} (path : ℝ≥0 → U) :
    ℝ≥0 → List (ℝ≥0 × (U → ℝ≥0∞)) → ℝ≥0∞
  | _, [] => 1
  | r, (q, f) :: rest => f (path r) * rowLinkPastProduct path (r + q) rest

private theorem rowLinkPastProduct_append {U : Type*} (path : ℝ≥0 → U)
    (r : ℝ≥0) (l : List (ℝ≥0 × (U → ℝ≥0∞))) (q : ℝ≥0) (f : U → ℝ≥0∞) :
    rowLinkPastProduct path r (l ++ [(q, f)]) =
      rowLinkPastProduct path r l * f (path (r + (l.map Prod.fst).sum)) := by
  induction l generalizing r with
  | nil => simp [rowLinkPastProduct]
  | cons p l ih =>
    -- Advance the clock and reassociate the product of tests.
    rcases p with ⟨d, g⟩
    simp only [List.cons_append, rowLinkPastProduct, ih, List.map_cons, List.sum_cons,
      mul_assoc, add_assoc]

private theorem rowLinkPastProduct_congr {U : Type*} (a b : ℝ≥0 → U)
    (l : List (ℝ≥0 × (U → ℝ≥0∞))) (r s : ℝ≥0)
    (hr : r + (l.map Prod.fst).sum ≤ s) (hab : ∀ t ≤ s, a t = b t) :
    rowLinkPastProduct a r l = rowLinkPastProduct b r l := by
  induction l generalizing r with
  | nil => rfl
  | cons p l ih =>
    -- Both the first test and the remaining schedule lie within the prefix.
    rcases p with ⟨d, f⟩
    have htail : r + d + (l.map Prod.fst).sum ≤ s := by
      simpa only [List.map_cons, List.sum_cons, Prod.fst, add_assoc] using hr
    have hfirst : r ≤ s := le_trans
      (le_self_add.trans (le_self_add : r + d ≤ r + d + (l.map Prod.fst).sum)) htail
    simp only [rowLinkPastProduct, hab r hfirst, ih (r + d) htail]

private theorem measurable_rowLinkPastProduct {Ω U : Type*}
    [MeasurableSpace Ω] [MeasurableSpace U] (a : Ω → ℝ≥0 → U)
    (ha : ∀ t, Measurable (fun ω => a ω t))
    (l : List (ℝ≥0 × (U → ℝ≥0∞))) (hl : ∀ p ∈ l, Measurable p.2) (r : ℝ≥0) :
    Measurable (fun ω => rowLinkPastProduct (a ω) r l) := by
  induction l generalizing r with
  | nil => exact measurable_const
  | cons p l ih =>
    -- Multiply the measurable first evaluation by the measurable tail.
    rcases p with ⟨q, f⟩
    exact ((hl (q, f) List.mem_cons_self).comp (ha r)).mul
      (ih (fun p hp => hl p (List.mem_cons_of_mem _ hp)) (r + q))

/-- Proposition 8.1, before integrating the Whittaker fiber: the actual
weighted row-lift arc has the hidden tower of the chosen joint Dynkin kernel. -/
theorem toda_finite_start_hidden_history (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let U := TodaState (n + 1)
    let V := TodaState n
    let F := Classical.choose (exists_toda_row_lift_path n)
    let S := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let M := fun (t : ℝ≥0) (z : U × V) =>
      ((brownianInputLaw n W).withDensity (fun v => ENNReal.ofReal
        (Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
          Real.exp ((z.2 i.succ + v i.succ r.toNNReal) -
            (z.2 i.castSucc + v i.castSucc r.toNNReal)))) *
          ψ (fun i => z.2 i + v i t) / ψ z.2))).prod W.toMeasure
    let X := fun (t : ℝ≥0) (z : U × V) (a : InputPaths n × C(ℝ≥0, ℝ)) (u : Iic t) =>
      (F t z.1 (S t z.2 a.1) (scalarArc 0 t a.2) u, fun i => S t z.2 a.1 u i)
    let P := Classical.choose (exists_finite_start_toda_row_lift_joint_dynkin n W hW)
    (∀ (t : ℝ≥0) (y : V) (v : InputPaths n), IntervalIntegrable (fun r : ℝ =>
      ∑ i : Fin n, Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    ∀ (z : U × V) (l : List (ℝ≥0 × (U → ℝ≥0∞))), (∀ p ∈ l, Measurable p.2) →
      ∀ (g : U × V → ℝ≥0∞), Measurable g →
      let t := (l.map Prod.fst).sum
      (∫⁻ a, rowLinkPastProduct (fun r => (X t z a ⟨min r t, min_le_right _ _⟩).1) 0 l *
        g (X t z a ⟨t, le_rfl⟩) ∂M t z) = rowLinkHiddenTower P g l z := by
  classical
  intro ψ U V F S M X P
  constructor
  · -- Reuse the accepted interval-integrability certificate for the potential.
    intro t y v
    exact (row_lift_killing_factor_le_one n t y v).1
  intro z
  let O := fun (t : ℝ≥0) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
    (S t z.2 a.1, scalarArc 0 t a.2)
  let Y := fun (t : ℝ≥0) (o : C(Iic t, EuclideanSpace ℝ (Fin (n + 1))) × C(Iic t, ℝ))
      (u : Iic t) => (F t z.1 o.1 o.2 u, fun i => o.1 u i)
  -- Evaluations of the lifted driver past are measurable.
  have hO (t : ℝ≥0) : Measurable (O t) := by
    apply Measurable.prodMk
    · apply ContinuousMap.measurable_iff_eval.2
      intro u
      apply (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp
      exact Measurable.of_eval fun i => measurable_const.add
        ((ContinuousMap.measurable_eval (0 + u.1)).comp
          ((measurable_pi_apply i).comp measurable_fst))
    · exact (measurable_scalarArc 0 t).comp measurable_snd
  have hY (t : ℝ≥0) (u : Iic t) : Measurable (fun o => Y t o u) :=
    toda_row_lift_past_state_measurable n t z u
  have hT (t : ℝ≥0) : Measurable (fun a => X t z a ⟨t, le_rfl⟩) :=
    (hY t ⟨t, le_rfl⟩).comp (hO t)
  have hP (t : ℝ≥0) : IsMarkovKernel (P t) :=
    (Classical.choose_spec (exists_finite_start_toda_row_lift_joint_dynkin n W hW)).1 t
  have hmarg (t : ℝ≥0) : (M t z).map (fun a => X t z a ⟨t, le_rfl⟩) = P t z :=
    (Classical.choose_spec (exists_finite_start_toda_row_lift_joint_dynkin n W hW)).2.2.2.1
      t z ⟨t, le_rfl⟩
  have hprob (t : ℝ≥0) : IsProbabilityMeasure (M t z) := by
    -- The endpoint pushforward has mass one.
    let := hP t
    have : IsProbabilityMeasure ((M t z).map (fun a => X t z a ⟨t, le_rfl⟩)) := by
      rw [hmarg t]
      infer_instance
    exact Measure.isProbabilityMeasure_of_map (hT t).aemeasurable
  intro l
  induction l using List.reverseRecOn with
  | nil =>
    -- The terminal time is zero, where the Dynkin kernel is the identity.
    intro _ g hg
    have hzero : P 0 = Kernel.id :=
      (Classical.choose_spec (exists_finite_start_toda_row_lift_joint_dynkin n W hW)).2.1
    change (∫⁻ a, 1 * g (X 0 z a ⟨0, le_rfl⟩) ∂M 0 z) = g z
    simp only [one_mul]
    rw [← lintegral_map hg (hT 0), hmarg 0, hzero, Kernel.id_apply, lintegral_dirac]
  | append_singleton l p ih =>
    rcases p with ⟨q, f⟩
    intro hl g hg
    let s := (l.map Prod.fst).sum
    have hsum : ((l ++ [(q, f)]).map Prod.fst).sum = s + q := by
      simp [s]
    dsimp only
    rw [hsum, row_link_hidden_tower_append]
    have hf : Measurable f := hl (q, f) (List.mem_append_right _ (by simp))
    have htests : ∀ p ∈ l, Measurable p.2 :=
      fun p hp => hl p (List.mem_append_left _ hp)
    let Z := fun o => Y s o ⟨s, le_rfl⟩
    let aPast := fun o r => (Y s o ⟨min r s, min_le_right _ _⟩).1
    let weight := fun o => rowLinkPastProduct (aPast o) 0 l * f (Z o).1
    have hw : Measurable weight :=
      (measurable_rowLinkPastProduct aPast
        (fun r => measurable_fst.comp (hY s ⟨min r s, min_le_right _ _⟩)) l htests 0).mul
        (hf.comp (measurable_fst.comp (hY s ⟨s, le_rfl⟩)))
    -- Every preterminal evaluation in the long arc uses the driver past.
    have hprefix (a : InputPaths n × C(ℝ≥0, ℝ)) (r : ℝ≥0) (hr : r ≤ s) :
        X (s + q) z a ⟨min r (s + q), min_le_right _ _⟩ =
          Y s (O s a) ⟨min r s, min_le_right _ _⟩ := by
      have hr' : r ≤ s + q := hr.trans le_self_add
      simp only [min_eq_left hr, min_eq_left hr']
      exact toda_row_lift_joint_path_prefix_apply n s q z a ⟨r, hr⟩
    have hweight (a : InputPaths n × C(ℝ≥0, ℝ)) :
        rowLinkPastProduct (fun r => (X (s + q) z a ⟨min r (s + q), min_le_right _ _⟩).1)
          0 (l ++ [(q, f)]) = weight (O s a) := by
      rw [rowLinkPastProduct_append, zero_add]
      change _ * f (X (s + q) z a ⟨min s (s + q), _⟩).1 = _
      rw [hprefix a s le_rfl]
      have hpast := rowLinkPastProduct_congr
        (fun r => (X (s + q) z a ⟨min r (s + q), min_le_right _ _⟩).1)
        (aPast (O s a)) l 0 s (by rw [zero_add])
        (fun r hr => congrArg Prod.fst (hprefix a r hr))
      simpa only [weight, Z, min_self] using
        congrArg (fun b => b * f (Y s (O s a) ⟨min s s, min_le_right _ _⟩).1) hpast
    simp_rw [hweight]
    -- Integrate the final transition against the joint restart law.
    obtain ⟨_, _, hZ, hjoint⟩ := toda_row_lift_chosen_kernel_restart n W hW s q z
    let := hprob s
    let := hP q
    rw [row_lift_restart_lintegral (M (s + q) z) (M s z) (O s)
      (fun a => X (s + q) z a ⟨s + q, le_rfl⟩) Z (hO s) (hT _) hZ
      (P q) hjoint weight g hw hg]
    -- The shorter schedule now ends in the final test times the kernel integral.
    have hg' : Measurable (fun w : U × V => f w.1 * ∫⁻ y, g y ∂P q w) :=
      (hf.comp measurable_fst).mul (hg.lintegral_kernel (κ := P q))
    rw [← ih htests _ hg']
    exact lintegral_congr (fun _ => mul_assoc _ _ _)

open scoped ContDiff in
/-- O'Connell, Proposition 8.1. Starting the finite row lift in the Whittaker
fiber over `x` gives the upper Toda cylinder integral, including the terminal
test. All the evaluation times are cumulative sums of the durations and lie
in the driver interval, including when a duration is zero. -/
theorem exists_toda_finite_start_observed_history (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let U := TodaState (n + 1)
    let V := TodaState n
    let F := Classical.choose (exists_toda_row_lift_path n)
    let S := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let M := fun (t : ℝ≥0) (z : U × V) =>
      ((brownianInputLaw n W).withDensity (fun v => ENNReal.ofReal
        (Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
          Real.exp ((z.2 i.succ + v i.succ r.toNNReal) -
            (z.2 i.castSucc + v i.castSucc r.toNNReal)))) *
          ψ (fun i => z.2 i + v i t) / ψ z.2))).prod W.toMeasure
    let X := fun (t : ℝ≥0) (z : U × V) (a : InputPaths n × C(ℝ≥0, ℝ)) (u : Iic t) =>
      (F t z.1 (S t z.2 a.1) (scalarArc 0 t a.2) u, fun i => S t z.2 a.1 u i)
    let P := Classical.choose (exists_finite_start_toda_row_lift_joint_dynkin n W hW)
    (∀ (t : ℝ≥0) (y : V) (v : InputPaths n), IntervalIntegrable (fun r : ℝ =>
      ∑ i : Fin n, Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    ∃ ψU : U → ℝ, ContDiff ℝ ∞ ψU ∧ (∀ x, whittaker_value (n + 1) x (ψU x)) ∧
      ∃ K : ℝ≥0 → Kernel U U, is_conservative_transition_semigroup (n + 1) K ∧
        (∀ (t : ℝ≥0) (x : U),
          (∀ w : InputPaths (n + 1), IntervalIntegrable (fun s : ℝ =>
            ∑ i : Fin (n + 1), Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
          K t x = Measure.map (fun w : InputPaths (n + 1) => fun i => x i + w i t)
            ((brownianInputLaw (n + 1) W).withDensity (fun w => ENNReal.ofReal
              (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin (n + 1),
                Real.exp ((x i.succ + w i.succ s.toNNReal) -
                  (x i.castSucc + w i.castSucc s.toNNReal)))) *
                ψU (fun i => x i + w i t) / ψU x)))) ∧
      ∃ Λ : Kernel U (U × V), IsMarkovKernel Λ ∧
        (∀ x, Λ x = ((volume : Measure V).withDensity (fun y => ENNReal.ofReal
          (Real.exp (-∑ i : Fin (n + 1),
            (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψ y / ψU x))).map
              (fun y => (x, y))) ∧
        (∀ t, Kernel.comp (P t) Λ = Kernel.comp Λ (K t)) ∧
        ∀ (x : U) (l : List (ℝ≥0 × (U → ℝ≥0∞))), (∀ p ∈ l, Measurable p.2) →
          ∀ (h : U → ℝ≥0∞), Measurable h →
          let t := (l.map Prod.fst).sum
          (∫⁻ z, ∫⁻ a, rowLinkPastProduct (fun r => (X t z a ⟨min r t, min_le_right _ _⟩).1) 0 l *
            h (X t z a ⟨t, le_rfl⟩).1 ∂M t z ∂Λ x) = rowLinkObservableTower K h l x := by
  classical
  intro ψ U V F S M X P
  -- Keep the witnesses and literal laws of the composed-kernel equality.
  obtain ⟨ψU, hsmooth, hψU, K, hsem, hK, Λ, hΛ, hlink, hinter⟩ :=
    exists_toda_row_link_kernel_equality n W hW
  obtain ⟨hinterval, hhistory⟩ := toda_finite_start_hidden_history n W hW
  refine ⟨hinterval, ψU, hsmooth, hψU, K, hsem, hK, Λ, hΛ, hlink, hinter, ?_⟩
  let := hΛ
  -- Mapping the literal fiber to its first coordinate gives a unit point mass.
  have hfst (x : U) : (Λ x).map Prod.fst = Measure.dirac x := by
    let μ : Measure V := (volume : Measure V).withDensity (fun y => ENNReal.ofReal
      (Real.exp (-∑ i : Fin (n + 1),
        (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψ y / ψU x))
    have hmap : Λ x = μ.map (fun y => (x, y)) := hlink x
    have hmeas : Measurable (fun y : V => (x, y)) := measurable_const.prodMk measurable_id
    have : IsProbabilityMeasure (μ.map (fun y => (x, y))) := by
      rw [← hmap]
      infer_instance
    have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_of_map hmeas.aemeasurable
    rw [hmap, Measure.map_map measurable_fst hmeas]
    change μ.map (fun _ => x) = _
    simp
  intro x l hl h hh t
  -- Identify the actual conditional cylinder, then integrate the hidden tower.
  calc
    _ = ∫⁻ z, rowLinkHiddenTower P (fun w => h w.1) l z ∂Λ x :=
      lintegral_congr fun z => hhistory z l hl _ (hh.comp measurable_fst)
    _ = rowLinkObservableTower K h l x :=
      row_link_observed_tower Λ P K hfst hinter l hl h hh x

end PathLaws.Polymer.OCY
