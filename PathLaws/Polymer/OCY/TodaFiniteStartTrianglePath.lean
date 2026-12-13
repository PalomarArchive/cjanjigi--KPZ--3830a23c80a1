module

public import PathLaws.Polymer.OCY.TodaEntranceTriangleDisintegration
public import PathLaws.Polymer.OCY.TodaFiniteStartCompactEquality
public import PathLaws.Polymer.OCY.TodaRowLiftIdentification

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws.Polymer.OCY

open RowLiftAux

/-- The recursively driven finite-start top row on a compact horizon,
as in O'Connell, Section 8. -/
noncomputable def finiteStartTrianglePath : (N : ℕ) → (t : ℝ≥0) →
    TodaState N → TriangleCoordinates N → InputPaths N →
      C(Iic t, EuclideanSpace ℝ (Fin (N + 1)))
  | 0, t, x, _, w =>
    ⟨fun u => WithLp.toLp 2 (fun _ => x 0 + scalarArc 0 t (w 0) u),
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
        (continuous_pi fun _ => continuous_const.add (scalarArc 0 t (w 0)).continuous)⟩
  | N + 1, t, x, z, w =>
    let lower := (triangleCoordinatesEquiv N).symm z
    let p := finiteStartTrianglePath N t lower.2 lower.1 (fun i => w i.castSucc)
    let q := rowLift (N + 1) t x p (scalarArc 0 t (w (Fin.last (N + 1))))
    ⟨fun u => WithLp.toLp 2 (q u),
      (PiLp.continuous_toLp 2 (fun _ : Fin (N + 2) => ℝ)).comp q.continuous⟩

/-- The Section 8 scalar row starts at its prescribed coordinate and follows
the centered first driver, by `finiteStartTrianglePath`. -/
theorem finiteStartTrianglePath_zero (t : ℝ≥0) (x : TodaState 0)
    (z : TriangleCoordinates 0) (w : InputPaths 0) (u : Iic t) :
    finiteStartTrianglePath 0 t x z w u =
      WithLp.toLp 2 (fun _ : Fin 1 => x 0 + scalarArc 0 t (w 0) u) := by
  -- Unfold the initial scalar row of the construction.
  rfl

/-- The Section 8 successor row is the actual `rowLift` of the lower
recursive row, using the last scalar driver. -/
theorem finiteStartTrianglePath_succ (N : ℕ) (t : ℝ≥0) (x : TodaState (N + 1))
    (z : TriangleCoordinates (N + 1)) (w : InputPaths (N + 1)) (u : Iic t) :
    finiteStartTrianglePath (N + 1) t x z w u =
      WithLp.toLp 2 (rowLift (N + 1) t x
        (finiteStartTrianglePath N t ((triangleCoordinatesEquiv N).symm z).2
          ((triangleCoordinatesEquiv N).symm z).1 (fun i => w i.castSucc))
        (scalarArc 0 t (w (Fin.last (N + 1)))) u) := by
  -- Unfold the split, the recursive call, and the upper lift.
  rfl

/-- The recursively driven Section 8 row is jointly measurable in the initial
row, free triangle and drivers, using `chosen_toda_row_lift_eq`. -/
theorem measurable_finiteStartTrianglePath (N : ℕ) (t : ℝ≥0) :
    Measurable (fun a : TodaState N × TriangleCoordinates N × InputPaths N =>
      finiteStartTrianglePath N t a.1 a.2.1 a.2.2) := by
  induction N with
  | zero =>
    -- The single row is a shifted centered scalar path.
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    apply (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp
    apply Measurable.of_eval
    intro i
    exact ((measurable_pi_apply 0).comp measurable_fst).add
      ((ContinuousMap.measurable_eval u).comp
        ((measurable_scalarArc 0 t).comp ((measurable_pi_apply 0).comp measurable_snd.snd)))
  | succ N ih =>
    -- Split the triangle and restrict the drivers to the lower rows.
    let lower := fun a : TodaState (N + 1) × TriangleCoordinates (N + 1) ×
        InputPaths (N + 1) => (triangleCoordinatesEquiv N).symm a.2.1
    have hlower : Measurable lower := (triangleCoordinatesEquiv N).symm.measurable.comp
      measurable_snd.fst
    have hdrivers : Measurable (fun a : TodaState (N + 1) ×
        TriangleCoordinates (N + 1) × InputPaths (N + 1) =>
          fun i : Fin (N + 1) => a.2.2 i.castSucc) :=
      Measurable.of_eval fun i => (measurable_pi_apply i.castSucc).comp measurable_snd.snd
    have hp : Measurable (fun a : TodaState (N + 1) × TriangleCoordinates (N + 1) ×
        InputPaths (N + 1) => finiteStartTrianglePath N t (lower a).2 (lower a).1
          (fun i => a.2.2 i.castSucc)) :=
      ih.comp ((measurable_snd.comp hlower).prodMk
        ((measurable_fst.comp hlower).prodMk hdrivers))
    have hw : Measurable (fun a : TodaState (N + 1) × TriangleCoordinates (N + 1) ×
        InputPaths (N + 1) => scalarArc 0 t (a.2.2 (Fin.last (N + 1)))) :=
      (measurable_scalarArc 0 t).comp
        ((measurable_pi_apply (Fin.last (N + 1))).comp measurable_snd.snd)
    -- The accepted continuous lift is the explicit row lift pointwise.
    let F := Classical.choose (exists_toda_row_lift_path N)
    have hF := (Classical.choose_spec (exists_toda_row_lift_path N)).1 t
    have hq : Measurable (fun a : TodaState (N + 1) × TriangleCoordinates (N + 1) ×
        InputPaths (N + 1) => F t a.1
          (finiteStartTrianglePath N t (lower a).2 (lower a).1
            (fun i => a.2.2 i.castSucc))
          (scalarArc 0 t (a.2.2 (Fin.last (N + 1))))) :=
      hF.measurable.comp (measurable_fst.prodMk (hp.prodMk hw))
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    have heq : (fun a : TodaState (N + 1) × TriangleCoordinates (N + 1) ×
        InputPaths (N + 1) => finiteStartTrianglePath (N + 1) t a.1 a.2.1 a.2.2 u) =
        (fun a => WithLp.toLp 2 (F t a.1
          (finiteStartTrianglePath N t (lower a).2 (lower a).1
            (fun i => a.2.2 i.castSucc))
          (scalarArc 0 t (a.2.2 (Fin.last (N + 1)))) u)) := by
      funext a
      exact congrArg (WithLp.toLp 2) (chosen_toda_row_lift_eq N t _ _ _ u).symm
    -- Evaluate the measurable lifted compact path and pack its coordinates.
    rw [heq]
    exact (WithLp.measurable_toLp 2 (Fin (N + 2) → ℝ)).comp
      ((ContinuousMap.measurable_eval u).comp hq)

/-- The Section 8 Brownian drivers split into the earlier family and the
independent last driver, by `measurePreserving_piFinSuccAbove`. -/
theorem brownianInputLaw_split_last (N : ℕ) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    (brownianInputLaw (N + 1) W).map
      (fun w => ((fun i : Fin (N + 1) => w i.castSucc), w (Fin.last (N + 1)))) =
      (brownianInputLaw N W).prod W.toMeasure := by
  -- Split at the last coordinate, then swap the two independent factors.
  let ν : Fin (N + 2) → Measure C(ℝ≥0, ℝ) := fun _ => W.toMeasure
  have h := (measurePreserving_piFinSuccAbove ν (Fin.last (N + 1))).map_eq
  have hswap := (Measure.measurePreserving_swap (μ := ν (Fin.last (N + 1)))
    (ν := Measure.pi (fun j : Fin (N + 1) => ν ((Fin.last (N + 1)).succAbove j)))).map_eq
  rw [← h, Measure.map_map measurable_swap (MeasurableEquiv.piFinSuccAbove
    (fun _ : Fin (N + 2) => C(ℝ≥0, ℝ)) (Fin.last (N + 1))).measurable] at hswap
  simp only [Fin.succAbove_last] at hswap
  change (Measure.pi ν).map _ = (Measure.pi (fun _ : Fin (N + 1) => W.toMeasure)).prod
    W.toMeasure
  convert hswap using 2
  funext w
  change (fun i => w i.castSucc, w (Fin.last (N + 1))) =
    (Fin.removeNth (Fin.last (N + 1)) w, w (Fin.last (N + 1)))
  apply Prod.ext
  · funext i
    exact congrArg w (Fin.succAbove_last_apply i).symm
  · rfl

/-- The Section 8 scalar base row has the shifted Brownian compact law,
using `IsBrownianReal.eval_zero_ae_eq_zero`. -/
theorem finiteStartTrianglePath_zero_law (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) (t : ℝ≥0) (x : TodaState 0) :
    ((entranceLaw 0 x 1).prod (brownianInputLaw 0 W)).map
      (fun a => finiteStartTrianglePath 0 t x a.1 a.2) =
    (brownianInputLaw 0 W).map (fun w =>
      (⟨fun u => WithLp.toLp 2 (fun i : Fin 1 => x i + w i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((w i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin 1)))) := by
  let μ := entranceLaw 0 x 1
  let P := brownianInputLaw 0 W
  let S : InputPaths 0 → C(Iic t, EuclideanSpace ℝ (Fin 1)) := fun w =>
    ⟨fun u => WithLp.toLp 2 (fun i : Fin 1 => x i + w i (0 + u.1)),
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
        (continuous_pi fun i => continuous_const.add
          ((w i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩
  have hS : Measurable S := by
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    apply (WithLp.measurable_toLp 2 (Fin 1 → ℝ)).comp
    exact Measurable.of_eval fun i => measurable_const.add
      ((ContinuousMap.measurable_eval (0 + u.1)).comp (measurable_pi_apply i))
  let : IsProbabilityMeasure μ := entranceLaw_probability 0 x 1 zero_lt_one
  have hz : ∀ᵐ w ∂P, w 0 0 = 0 :=
    (measurePreserving_eval (fun _ : Fin 1 => W.toMeasure) 0).quasiMeasurePreserving.ae
      hW.eval_zero_ae_eq_zero
  -- Brownian pinning identifies the centered scalar path with the shifted path.
  have ha : ∀ᵐ a ∂μ.prod P, finiteStartTrianglePath 0 t x a.1 a.2 = S a.2 := by
    filter_upwards [(measurePreserving_snd (μ := μ) (ν := P)).quasiMeasurePreserving.ae hz]
      with a ha
    apply ContinuousMap.ext
    intro u
    change WithLp.toLp 2 (fun _ : Fin 1 => x 0 + scalarArc 0 t (a.2 0) u) =
      WithLp.toLp 2 (fun i : Fin 1 => x i + a.2 i (0 + u.1))
    congr 1
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp only [scalarArc, ContinuousMap.coe_mk, zero_add, ha, sub_zero]
  -- Integrating out the independent initial triangle leaves the Brownian law.
  rw [Measure.map_congr ha]
  change Measure.map (S ∘ Prod.snd) (μ.prod P) = Measure.map S P
  rw [← Measure.map_map hS measurable_snd,
    (measurePreserving_snd (μ := μ) (ν := P)).map_eq]

/-- At rank zero the literal Section 8 Whittaker–Doob density is one, and
the scalar triangle has its compact path law, by `whittaker_value_zero_iff`
and `finiteStartTrianglePath_zero_law`. -/
theorem finiteStartTrianglePath_zero_weighted_law
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (ψ : TodaState 0 → ℝ) (hψ : ∀ x, whittaker_value 0 x (ψ x))
    (t : ℝ≥0) (x : TodaState 0) :
    (∀ w : InputPaths 0, IntervalIntegrable (fun s : ℝ => ∑ i : Fin 0,
      Real.exp ((x i.succ + w i.succ s.toNNReal) -
        (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
    ((entranceLaw 0 x 1).prod (brownianInputLaw 0 W)).map
      (fun a => finiteStartTrianglePath 0 t x a.1 a.2) =
    ((brownianInputLaw 0 W).withDensity (fun w => ENNReal.ofReal
      (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin 0,
        Real.exp ((x i.succ + w i.succ s.toNNReal) -
          (x i.castSucc + w i.castSucc s.toNNReal)))) *
          ψ (fun i => x i + w i t) / ψ x))).map (fun w =>
      (⟨fun u => WithLp.toLp 2 (fun i : Fin 1 => x i + w i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((w i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin 1)))) := by
  -- The empty killing sum is integrable, also at zero horizon.
  have hcert := (toda_doob_weighted_initial_and_zero_cylinder 0 W hW ψ hψ t x).1
  refine ⟨hcert, ?_⟩
  -- The rank-zero Whittaker value and exponential killing are both one.
  have hψone (y : TodaState 0) : ψ y = 1 := (whittaker_value_zero_iff y _).mp (hψ y)
  have hdensity : (fun w : InputPaths 0 => ENNReal.ofReal
      (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin 0,
        Real.exp ((x i.succ + w i.succ s.toNNReal) -
          (x i.castSucc + w i.castSucc s.toNNReal)))) *
          ψ (fun i => x i + w i t) / ψ x)) = 1 := by
    funext w
    simp only [Finset.univ_eq_empty, Finset.sum_empty, intervalIntegral.integral_zero,
      neg_zero, Real.exp_zero, hψone, mul_one, div_one, ENNReal.ofReal_one, Pi.one_apply]
  rw [hdensity, withDensity_one]
  exact finiteStartTrianglePath_zero_law W hW t x

/-- The Section 8 triangle and its independent Brownian drivers split into
the last-row disintegration and the lower and last driver laws, by
`entrance_triangle_disintegration` and `brownianInputLaw_split_last`. -/
theorem entrance_triangle_drivers_disintegration (N : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) (x : TodaState (N + 1))
    (ψ : TodaState N → ℝ) (hψ : ∀ y, whittaker_value N y (ψ y))
    (r : ℝ) (hr : whittaker_value (N + 1) x r) :
    let ν := (volume : Measure (TodaState N)).withDensity (fun y => ENNReal.ofReal
      (Real.exp (-∑ i : Fin (N + 1),
        (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψ y / r))
    ∃ κ : Kernel (TodaState N) (TriangleCoordinates N), IsMarkovKernel κ ∧
      (∀ y, κ y = entranceLaw N y 1) ∧
      (((entranceLaw (N + 1) x 1).prod (brownianInputLaw (N + 1) W)).map
        (fun a => (((triangleCoordinatesEquiv N).symm a.1).swap,
          ((fun i : Fin (N + 1) => a.2 i.castSucc), a.2 (Fin.last (N + 1)))))) =
        (ν.compProd κ).prod ((brownianInputLaw N W).prod W.toMeasure) := by
  intro ν
  obtain ⟨κ, hκ, hκlaw, hsplit, _⟩ := entrance_triangle_disintegration N x ψ hψ r hr
  refine ⟨κ, hκ, hκlaw, ?_⟩
  -- Push the two independent blocks through their respective measurable splits.
  let f := fun z : TriangleCoordinates (N + 1) => ((triangleCoordinatesEquiv N).symm z).swap
  let g := fun w : InputPaths (N + 1) =>
    ((fun i : Fin (N + 1) => w i.castSucc), w (Fin.last (N + 1)))
  have hf : Measurable f := measurable_swap.comp (triangleCoordinatesEquiv N).symm.measurable
  have hg : Measurable g := (Measurable.of_eval fun i =>
    (measurable_pi_apply i.castSucc)).prodMk (measurable_pi_apply (Fin.last (N + 1)))
  let : IsProbabilityMeasure (entranceLaw (N + 1) x 1) :=
    entranceLaw_probability (N + 1) x 1 zero_lt_one
  change Measure.map (Prod.map f g)
    ((entranceLaw (N + 1) x 1).prod (brownianInputLaw (N + 1) W)) = _
  rw [← Measure.map_prod_map _ _ hf hg, hsplit, brownianInputLaw_split_last]

/-- The top row of the recursively driven finite-start triangle has the literal
Whittaker–Doob law on each compact horizon, the zero-drift compact top-row
identity from O'Connell, Section 8, Propositions 8.2 and 8.3. Its one-step
input is `exists_toda_finite_start_compact_equality`. -/
theorem finiteStartTrianglePath_weighted_law (N : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (ψ : TodaState N → ℝ) (hψ : ∀ x, whittaker_value N x (ψ x))
    (t : ℝ≥0) (x : TodaState N) :
    (∀ w : InputPaths N, IntervalIntegrable (fun s : ℝ => ∑ i : Fin N,
      Real.exp ((x i.succ + w i.succ s.toNNReal) -
        (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
    ((entranceLaw N x 1).prod (brownianInputLaw N W)).map
      (fun a => finiteStartTrianglePath N t x a.1 a.2) =
    ((brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal
      (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
        Real.exp ((x i.succ + w i.succ s.toNNReal) -
          (x i.castSucc + w i.castSucc s.toNNReal)))) *
          ψ (fun i => x i + w i t) / ψ x))).map (fun w =>
      (⟨fun u => WithLp.toLp 2 (fun i : Fin (N + 1) => x i + w i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (N + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((w i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (N + 1))))) := by
  induction N with
  | zero =>
    -- The empty killing sum and the scalar Whittaker value give the base law.
    exact finiteStartTrianglePath_zero_weighted_law W hW ψ hψ t x
  | succ N ih =>
    -- Take the one-step witnesses and identify the upper Whittaker function.
    obtain ⟨_, Ψ, _, hΨ, K, _, hK, Λ, hΛmarkov, hΛ, hmix⟩ :=
      exists_toda_finite_start_compact_equality N W hW
    obtain ⟨D, hDmarkov, hD, hH, hmixed⟩ := hmix t
    let : IsMarkovKernel Λ := hΛmarkov
    let : IsMarkovKernel D := hDmarkov
    have heq : ψ = Ψ := funext fun y =>
      (existsUnique_whittaker_value (N + 1) y).unique (hψ y) (hΨ y)
    subst ψ
    refine ⟨(hK t x).1, ?_⟩
    rw [← hmixed x]
    let φ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh N)
    have hφ : ∀ y, whittaker_value N y (φ y) :=
      (Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh N)).2.1
    let ν := (volume : Measure (TodaState N)).withDensity (fun y => ENNReal.ofReal
      (Real.exp (-∑ i : Fin (N + 1),
        (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * φ y / Ψ x))
    let : IsProbabilityMeasure ν := entrance_last_row_probability N x φ hφ _ (hΨ x)
    -- Split the initial triangle and the independent driver family at the last row.
    obtain ⟨κ, hκ, hκlaw, hsplit⟩ :=
      entrance_triangle_drivers_disintegration N W x φ hφ _ (hΨ x)
    let : IsMarkovKernel κ := hκ
    -- Pack the accepted continuous lift and identify it with the recursive lift.
    let F := Classical.choose (exists_toda_row_lift_path N)
    let G := fun b : C(Iic t, EuclideanSpace ℝ (Fin (N + 1))) × C(ℝ≥0, ℝ) =>
      (⟨fun u => WithLp.toLp 2 (F t x b.1 (scalarArc 0 t b.2) u),
        (PiLp.continuous_toLp 2 (fun _ : Fin (N + 2) => ℝ)).comp
          (F t x b.1 (scalarArc 0 t b.2)).continuous⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (N + 2))))
    have hG : Measurable G := by
      apply ContinuousMap.measurable_iff_eval.2
      intro u
      exact (WithLp.measurable_toLp 2 _).comp
        ((ContinuousMap.measurable_eval u).comp
          (((Classical.choose_spec (exists_toda_row_lift_path N)).1 t).measurable.comp
            (measurable_const.prodMk
              (measurable_fst.prodMk ((measurable_scalarArc 0 t).comp measurable_snd)))))
    let Q := fun b : (TodaState N × TriangleCoordinates N) ×
        (InputPaths N × C(ℝ≥0, ℝ)) =>
      G (finiteStartTrianglePath N t b.1.1 b.1.2 b.2.1, b.2.2)
    have hQ : Measurable Q := hG.comp
      (((measurable_finiteStartTrianglePath N t).comp
        (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd.fst))).prodMk
        measurable_snd.snd)
    have hrec : (fun a : TriangleCoordinates (N + 1) × InputPaths (N + 1) =>
        finiteStartTrianglePath (N + 1) t x a.1 a.2) = Q ∘
        (fun a => (((triangleCoordinatesEquiv N).symm a.1).swap,
          ((fun i : Fin (N + 1) => a.2 i.castSucc), a.2 (Fin.last (N + 1))))) := by
      funext a
      apply ContinuousMap.ext
      intro u
      rw [finiteStartTrianglePath_succ]
      exact congrArg (WithLp.toLp 2) (chosen_toda_row_lift_eq N t _ _ _ u).symm
    rw [hrec, ← Measure.map_map hQ (by fun_prop), hsplit]
    -- Expand both laws against a measurable nonnegative test and fix the lower row.
    apply Measure.ext_of_lintegral
    intro f hf
    rw [lintegral_map hf hQ, lintegral_map hf hH]
    change (∫⁻ b, (f ∘ Q) b ∂(ν.compProd κ).prod
      ((brownianInputLaw N W).prod W.toMeasure)) = _
    rw [lintegral_prod (f ∘ Q) (hf.comp hQ).aemeasurable]
    simp only [Function.comp_apply]
    have hleft : Measurable (fun a => ∫⁻ b, f (Q (a, b)) ∂
        (brownianInputLaw N W).prod W.toMeasure) := (hf.comp hQ).lintegral_prod_right'
    rw [Measure.lintegral_compProd hleft]
    -- The link fixes the upper row at x and integrates the lower row against ν.
    have hright := hf.comp hH
    have hright' := Measure.lintegral_compProd (μ := Λ x) (κ := D) hright
    simp only [Function.comp_apply] at hright'
    rw [hright', show Λ x = ν.map (fun y => (x, y)) from hΛ x]
    have hr := lintegral_map (μ := ν) (hright.lintegral_kernel_prod_right' (κ := D))
      ((measurable_const (a := x)).prodMk measurable_id)
    simp only [Function.comp_apply, id_eq] at hr
    rw [hr]
    apply lintegral_congr
    intro y
    -- Under this conditional entrance law the last driver is independent.
    let R := fun a : TriangleCoordinates N × InputPaths N =>
      finiteStartTrianglePath N t y a.1 a.2
    have hR : Measurable R :=
      (measurable_finiteStartTrianglePath N t).comp (measurable_const.prodMk measurable_id)
    let S := fun v : InputPaths N =>
      (⟨fun u => WithLp.toLp 2 (fun i : Fin (N + 1) => y i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (N + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (N + 1))))
    have hS : Measurable S := by
      apply ContinuousMap.measurable_iff_eval.2
      intro u
      exact (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i =>
        measurable_const.add
          ((ContinuousMap.measurable_eval (0 + u.1)).comp (measurable_pi_apply i)))
    let P := (brownianInputLaw N W).withDensity (fun v => ENNReal.ofReal
      (Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin N,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)))) *
        φ (fun i => y i + v i t) / φ y))
    have hP := (toda_doob_weighted_initial_and_zero_cylinder N W hW φ hφ t y).2.1
    let : IsProbabilityMeasure P := hP
    -- The lower path under κ y is the weighted Brownian path by induction.
    have hlower : ((κ y).prod (brownianInputLaw N W)).map R = P.map S := by
      rw [hκlaw y]
      exact (ih φ hφ y).2
    let A := MeasurableEquiv.prodAssoc (α := TriangleCoordinates N)
      (β := InputPaths N) (γ := C(ℝ≥0, ℝ))
    have htest : Measurable (fun b : TriangleCoordinates N ×
        (InputPaths N × C(ℝ≥0, ℝ)) => f (Q ((y, b.1), b.2))) :=
      (hf.comp hQ).comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hmapR : (((κ y).prod (brownianInputLaw N W)).prod W.toMeasure).map
        (Prod.map R id) = (P.map S).prod W.toMeasure := by
      simpa only [hlower, Measure.map_id] using
        (Measure.map_prod_map ((κ y).prod (brownianInputLaw N W)) W.toMeasure
          hR measurable_id).symm
    have hmapS : (P.prod W.toMeasure).map (Prod.map S id) =
        (P.map S).prod W.toMeasure := by
      simpa only [Measure.map_id] using
        (Measure.map_prod_map P W.toMeasure hS measurable_id).symm
    -- Apply the lower path law inside the independent product and lift.
    calc
      _ = ∫⁻ b, f (G (Prod.map R id b)) ∂(((κ y).prod (brownianInputLaw N W)).prod
          W.toMeasure) := by
        rw [← lintegral_prod _ htest.aemeasurable]
        rw [← (measurePreserving_prodAssoc (κ y) (brownianInputLaw N W) W.toMeasure).map_eq]
        exact lintegral_map htest A.measurable
      _ = ∫⁻ b, f (G b) ∂((P.map S).prod W.toMeasure) := by
        rw [← hmapR]
        exact (lintegral_map (hf.comp hG) (hR.prodMap measurable_id)).symm
      _ = _ := by
        -- The one-step kernel uses the same weighted lower drivers and scalar law.
        change (∫⁻ b, f (G b) ∂((P.map S).prod W.toMeasure)) =
          ∫⁻ b, f (G (Prod.map S id b)) ∂D (x, y)
        rw [hD (x, y)]
        change _ = ∫⁻ b, f (G (Prod.map S id b)) ∂(P.prod W.toMeasure)
        rw [← hmapS]
        exact lintegral_map (hf.comp hG) (hS.prodMap measurable_id)

end PathLaws.Polymer.OCY
