module

public import PathLaws.Polymer.OCY.TodaRowLiftBackward

@[expose] public section

/-! # Joint regularity of finite-start Toda transition values -/

open MeasureTheory ProbabilityTheory
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY
open RowLiftAux

/-- The transition values are jointly continuous, including at zero time, and
all spatial slices are C², by `toda_row_lift_semigroup_continuous` and
`toda_row_lift_spatial_semigroup`. -/
theorem toda_row_lift_transition_value_joint_continuous (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    let P := Classical.choose (toda_row_lift_joint_semigroup_dynkin n W hW)
    (∀ t z, Integrable f (P t z)) ∧
    Continuous (fun p : ℝ≥0 × (TodaState (n + 1) × TodaState n) =>
      ∫ x, f x ∂P p.1 p.2) ∧
    ∀ t, ContDiff ℝ 2 (fun z => ∫ x, f x ∂P t z) := by
  classical
  intro P
  -- Compactness supplies the bound required for the common-driver continuity result.
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hc := toda_row_lift_semigroup_continuous n W hW f hf.continuous C hC
  refine ⟨hc.1, hc.2, ?_⟩
  -- The accepted spatial result applies separately at every nonnegative time.
  intro t
  exact (toda_row_lift_spatial_semigroup n W hW f (hf.of_le (by simp)) hfc t).1

/-- The backward test has the literal generator as its within-interval time
 derivative, including both endpoints, by `toda_row_lift_generator_semigroup`
 and `toda_row_lift_semigroup_time_derivative`. -/
theorem toda_row_lift_backward_within_derivative (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let P := Classical.choose (toda_row_lift_joint_semigroup_dynkin n W hW)
    let U := TodaState (n + 1)
    let V := TodaState n
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (p : U × V) (i : Fin (n + 1)) => Real.exp (p.1 i.succ - p.2 i)
    let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    let G := fun (g : U × V → ℝ) (p : U × V) =>
      (1 / 2 : ℝ) * ((∑ j, fderiv ℝ (fun q => fderiv ℝ g q (X j)) p (X j)) +
        ∑ i, fderiv ℝ (fun q => fderiv ℝ g q (Y i)) p (Y i)) +
      (∑ i, fderiv ℝ (fun q => fderiv ℝ g q (X i.castSucc)) p (Y i)) +
      (∑ j, d p j * fderiv ℝ g p (X j)) +
      ∑ i, γ p.2 i * (fderiv ℝ g p (Y i) + fderiv ℝ g p (X i.castSucc))
    ∀ (T : ℝ≥0),
      let u := fun (s : ℝ) (z : U × V) => ∫ y, f y ∂P ((T : ℝ) - s).toNNReal z
      ∀ (s : ℝ), s ∈ Set.Icc 0 (T : ℝ) → ∀ z,
        Integrable f (P ((T : ℝ) - s).toNNReal z) ∧
        Integrable (G f) (P ((T : ℝ) - s).toNNReal z) ∧
        HasDerivWithinAt (fun r => u r z) (- G (u s) z) (Set.Icc 0 (T : ℝ)) s := by
  classical
  intro ψ P U V X Y b d γ G T u s hs z
  -- Commutation identifies the exact generator and supplies its integrability.
  let t : ℝ≥0 := ((T : ℝ) - s).toNNReal
  have hg := toda_row_lift_generator_semigroup n W hW f hf hfc t z
  refine ⟨hg.1 z, hg.2.1, ?_⟩
  have he : G (u s) z = ∫ y, G f y ∂P t z := hg.2.2
  rw [he]
  have ha : HasDerivAt (fun r : ℝ => (T : ℝ) - r) (-1) s :=
    (hasDerivAt_id s).const_sub (T : ℝ)
  have hd := (toda_row_lift_semigroup_time_derivative n W hW f hf hfc).2 t z
  -- Positive remaining time gives an ordinary derivative, including the initial endpoint.
  by_cases hpos : s < (T : ℝ)
  · have ht : 0 < (T : ℝ) - s := sub_pos.mpr hpos
    have h := (hd.2.2.2.2.1 ((T : ℝ) - s) ht).comp s ha
    simpa only [u, t, Function.comp_def, mul_neg_one] using h.hasDerivWithinAt
  · -- At zero remaining time, reverse the accepted right derivative on the interval.
    have hsT : s = (T : ℝ) := le_antisymm hs.2 (le_of_not_gt hpos)
    subst s
    have hz := hd.2.2.2.2.2
    have hm : Set.MapsTo (fun r : ℝ => (T : ℝ) - r) (Set.Icc 0 (T : ℝ)) (Set.Ici 0) := by
      intro r hr
      exact sub_nonneg.mpr hr.2
    have hz' := hz.comp_of_eq (T : ℝ) ha.hasDerivWithinAt hm (by simp only [sub_self])
    simpa only [u, t, sub_self, Real.toNNReal_zero, Function.comp_def, mul_neg_one] using hz'

/-- On a common horizon, the first two directional derivatives of the chosen
upper row path are continuous in its initial state and evaluation time, by
`contDiff_chosen_toda_row_lift`. -/
theorem toda_row_lift_common_horizon_path_directional_continuous
    (n : ℕ) (H : ℝ≥0)
    (p : C(Set.Iic H, EuclideanSpace ℝ (Fin (n + 1)))) (w : C(Set.Iic H, ℝ))
    (h k : TodaState (n + 1) × TodaState n) :
    let F := fun z : TodaState (n + 1) × TodaState n =>
      Classical.choose (exists_toda_row_lift_path n) H z.1
        (p + ContinuousMap.const (Set.Iic H) (WithLp.toLp 2 z.2)) w
    Continuous (fun q : (TodaState (n + 1) × TodaState n) × Set.Iic H =>
      (fderiv ℝ F q.1 h) q.2) ∧
    Continuous (fun q : (TodaState (n + 1) × TodaState n) × Set.Iic H =>
      (fderiv ℝ (fun z => fderiv ℝ F z h) q.1 k) q.2) := by
  intro F
  -- The translated lower path is smooth in the two starting rows.
  have hp : ContDiff ℝ 2 (fun z : TodaState (n + 1) × TodaState n =>
      p + ContinuousMap.const (Set.Iic H) (WithLp.toLp 2 z.2)) :=
    contDiff_const.add ((ContinuousLinearMap.const ℝ (Set.Iic H)).contDiff.comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).symm.contDiff.comp
        contDiff_snd))
  have hF : ContDiff ℝ 2 F :=
    (contDiff_chosen_toda_row_lift n H 2).comp
      (contDiff_fst.prodMk (hp.prodMk contDiff_const))
  -- Differentiate in fixed spatial directions before continuous path evaluation.
  have h1 : ContDiff ℝ 1 (fun z => fderiv ℝ F z h) :=
    (hF.contDiff_fderiv_apply (m := 1) (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have h2 : Continuous (fun z => fderiv ℝ (fun x => fderiv ℝ F x h) z k) :=
    (h1.continuous_fderiv_apply (by norm_num)).comp (continuous_id.prodMk continuous_const)
  exact ⟨continuous_eval.comp (h1.continuous.comp continuous_fst |>.prodMk continuous_snd),
    continuous_eval.comp (h2.comp continuous_fst |>.prodMk continuous_snd)⟩

/-- The derivatives of the evaluated common-horizon row, rather than just
 the evaluated derivatives of the path, are jointly continuous by
`contDiff_chosen_toda_row_lift`. -/
theorem toda_row_lift_common_horizon_evaluation_directional_continuous
    (n : ℕ) (H : ℝ≥0)
    (p : C(Set.Iic H, EuclideanSpace ℝ (Fin (n + 1)))) (w : C(Set.Iic H, ℝ))
    (h k : TodaState (n + 1) × TodaState n) :
    let F := fun z : TodaState (n + 1) × TodaState n =>
      Classical.choose (exists_toda_row_lift_path n) H z.1
        (p + ContinuousMap.const (Set.Iic H) (WithLp.toLp 2 z.2)) w
    Continuous (fun q : (TodaState (n + 1) × TodaState n) × Set.Iic H =>
      fderiv ℝ (fun z => F z q.2) q.1 h) ∧
    Continuous (fun q : (TodaState (n + 1) × TodaState n) × Set.Iic H =>
      fderiv ℝ (fun z => fderiv ℝ (fun x => F x q.2) z h) q.1 k) := by
  intro F
  -- Smoothness of the full path permits differentiation through evaluation.
  have hp : ContDiff ℝ 2 (fun z : TodaState (n + 1) × TodaState n =>
      p + ContinuousMap.const (Set.Iic H) (WithLp.toLp 2 z.2)) :=
    contDiff_const.add ((ContinuousLinearMap.const ℝ (Set.Iic H)).contDiff.comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).symm.contDiff.comp
        contDiff_snd))
  have hF : ContDiff ℝ 2 F :=
    (contDiff_chosen_toda_row_lift n H 2).comp
      (contDiff_fst.prodMk (hp.prodMk contDiff_const))
  have h1 : ContDiff ℝ 1 (fun z => fderiv ℝ F z h) :=
    (hF.contDiff_fderiv_apply (m := 1) (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
  have heval (u : Set.Iic H) (z : TodaState (n + 1) × TodaState n) :
      fderiv ℝ (fun x => F x u) z h = (fderiv ℝ F z h) u := by
    let L := (ContinuousMap.evalCLM ℝ u : C(Set.Iic H, TodaState (n + 1)) →L[ℝ] TodaState (n + 1))
    have hd := L.hasFDerivAt.comp z ((hF.differentiable (by norm_num) z).hasFDerivAt)
    have hd' := hd.fderiv
    exact congrArg (fun l => l h) hd'
  have heval2 (u : Set.Iic H) (z : TodaState (n + 1) × TodaState n) :
      fderiv ℝ (fun x => fderiv ℝ (fun y => F y u) x h) z k =
        (fderiv ℝ (fun x => fderiv ℝ F x h) z k) u := by
    have he : (fun x => fderiv ℝ (fun y => F y u) x h) =
        (fun x => (fderiv ℝ F x h) u) := funext (heval u)
    rw [he]
    let L := (ContinuousMap.evalCLM ℝ u : C(Set.Iic H, TodaState (n + 1)) →L[ℝ] TodaState (n + 1))
    have hd := L.hasFDerivAt.comp z ((h1.differentiable (by norm_num) z).hasFDerivAt)
    have hd' := hd.fderiv
    exact congrArg (fun l => l k) hd'
  -- Replace the evaluated path derivatives by derivatives of evaluated paths.
  have hc := toda_row_lift_common_horizon_path_directional_continuous n H p w h k
  constructor
  · convert hc.1 using 1
    funext q
    exact (heval q.2 q.1)
  · convert hc.2 using 1
    funext q
    exact (heval2 q.2 q.1)

/-- The weighted potential fields in `hasDerivAt_row_lift_killing_potential`
are jointly continuous in the moving time and initial lower row. Each literal
interval integral is integrable, also at time zero. -/
theorem row_lift_moving_weighted_potential_continuous (n : ℕ)
    (v : InputPaths n) (c : Fin n → ℝ) :
    (∀ (t : ℝ≥0) (y : TodaState n), IntervalIntegrable (fun r : ℝ =>
      ∑ i : Fin n, Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal)) * c i) volume 0 (t : ℝ)) ∧
    Continuous (fun q : ℝ≥0 × TodaState n => ∫ r : ℝ in 0..(q.1 : ℝ),
      ∑ i : Fin n, Real.exp ((q.2 i.succ + v i.succ r.toNNReal) -
        (q.2 i.castSucc + v i.castSucc r.toNNReal)) * c i) := by
  -- Every weighted exponential is continuous in the integration variable.
  refine ⟨fun t y => ?_, ?_⟩
  · exact (show Continuous (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal)) * c i) from by
        fun_prop).intervalIntegrable _ _
  -- The continuous parametric primitive permits the upper endpoint to move.
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
  · change Continuous (fun q : (ℝ≥0 × TodaState n) × ℝ =>
      ∑ i : Fin n, Real.exp ((q.1.2 i.succ + v i.succ q.2.toNNReal) -
        (q.1.2 i.castSucc + v i.castSucc q.2.toNNReal)) * c i)
    fun_prop
  · exact continuous_subtype_val.comp continuous_fst

/-- The literal killing factor and the first directional derivative field
displayed in `hasDerivAt_row_lift_killing_factor_bounds` are jointly continuous
through time zero. The potential and its weighted integral are integrable
on every moving interval. -/
theorem row_lift_moving_killing_fields_continuous (n : ℕ)
    (v : InputPaths n) (h : TodaState n) :
    let A := fun q : ℝ≥0 × TodaState n => ∫ r : ℝ in 0..(q.1 : ℝ),
      ∑ i : Fin n, Real.exp ((q.2 i.succ + v i.succ r.toNNReal) -
        (q.2 i.castSucc + v i.castSucc r.toNNReal))
    let D := fun q : ℝ≥0 × TodaState n => ∫ r : ℝ in 0..(q.1 : ℝ),
      ∑ i : Fin n, Real.exp ((q.2 i.succ + v i.succ r.toNNReal) -
        (q.2 i.castSucc + v i.castSucc r.toNNReal)) * (h i.succ - h i.castSucc)
    (∀ (t : ℝ≥0) (y : TodaState n),
      IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ) ∧
      IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)) *
            (h i.succ - h i.castSucc)) volume 0 (t : ℝ)) ∧
    Continuous (fun q => Real.exp (-A q)) ∧
    Continuous (fun q => -Real.exp (-A q) * D q) := by
  intro A D
  -- Apply the moving primitive theorem with the two fixed gap weights.
  have hA : Continuous A := by
    simpa only [mul_one] using
      (row_lift_moving_weighted_potential_continuous n v (fun _ => 1)).2
  have hD : Continuous D :=
    (row_lift_moving_weighted_potential_continuous n v
      (fun i => h i.succ - h i.castSucc)).2
  -- The accepted integrability certificates cover both literal fields.
  refine ⟨fun t y => ?_, hA.neg.rexp, hA.neg.rexp.neg.mul hD⟩
  exact ⟨(row_lift_killing_direction_integrable n t y h v).1,
    (row_lift_killing_direction_integrable n t y h v).2.1⟩

/-- The literal generator expectation is jointly continuous through time zero,
by `toda_row_lift_semigroup_time_derivative`. -/
theorem toda_row_lift_generator_expectation_joint_continuous (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let P := Classical.choose (toda_row_lift_joint_semigroup_dynkin n W hW)
    let U := TodaState (n + 1)
    let V := TodaState n
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (p : U × V) (i : Fin (n + 1)) => Real.exp (p.1 i.succ - p.2 i)
    let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    let G := fun (g : U × V → ℝ) (p : U × V) =>
      (1 / 2 : ℝ) * ((∑ j, fderiv ℝ (fun q => fderiv ℝ g q (X j)) p (X j)) +
        ∑ i, fderiv ℝ (fun q => fderiv ℝ g q (Y i)) p (Y i)) +
      (∑ i, fderiv ℝ (fun q => fderiv ℝ g q (X i.castSucc)) p (Y i)) +
      (∑ j, d p j * fderiv ℝ g p (X j)) +
      ∑ i, γ p.2 i * (fderiv ℝ g p (Y i) + fderiv ℝ g p (X i.castSucc))
    (∀ t z, Integrable (G f) (P t z)) ∧
    Continuous (fun q : ℝ≥0 × (U × V) => ∫ x, G f x ∂P q.1 q.2) := by
  -- The generator identity gives integrability, and the semigroup theorem gives continuity.
  exact ⟨fun t z => (toda_row_lift_generator_semigroup n W hW f hf hfc t z).2.1,
    (toda_row_lift_semigroup_time_derivative n W hW f hf hfc).1⟩

/-- The chain-rule expressions for the compact Whittaker terminal test have
continuous first and second directional fields on a common horizon, using
`contDiff_chosen_toda_row_lift`. -/
theorem toda_row_lift_common_horizon_terminal_chain_continuous
    (n : ℕ) (T : ℝ≥0)
    (p : C(Set.Iic T, EuclideanSpace ℝ (Fin (n + 1)))) (w : C(Set.Iic T, ℝ))
    (ψ : TodaState n → ℝ) (hψ : ContDiff ℝ 2 ψ)
    (f : TodaState (n + 1) × TodaState n → ℝ) (hf : ContDiff ℝ 2 f)
    (h k : TodaState (n + 1) × TodaState n) :
    let E := TodaState (n + 1) × TodaState n
    let A := fun z : E => Classical.choose (exists_toda_row_lift_path n) T z.1
      (p + ContinuousMap.const (Set.Iic T) (WithLp.toLp 2 z.2)) w
    let H := fun q : E × Set.Iic T =>
      (A q.1 q.2, fun i => q.1.2 i + p q.2 i)
    let J := fun q : E × Set.Iic T =>
      (fderiv ℝ (fun z => A z q.2) q.1 h, h.2)
    let K := fun q : E × Set.Iic T =>
      (fderiv ℝ (fun z => A z q.2) q.1 k, k.2)
    let L := fun q : E × Set.Iic T =>
      (fderiv ℝ (fun z => fderiv ℝ (fun x => A x q.2) z h) q.1 k, (0 : TodaState n))
    let G := fun z : E => ψ z.2 * f z
    Continuous (fun q => fderiv ℝ G (H q) (J q)) ∧
    Continuous (fun q => fderiv ℝ (fderiv ℝ G) (H q) (K q) (J q) +
      fderiv ℝ G (H q) (L q)) := by
  intro E A H J K L G
  -- Smooth dependence on the starting rows gives a continuous path-valued map.
  have hp : ContDiff ℝ 2 (fun z : E =>
      p + ContinuousMap.const (Set.Iic T) (WithLp.toLp 2 z.2)) :=
    contDiff_const.add ((ContinuousLinearMap.const ℝ (Set.Iic T)).contDiff.comp
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => ℝ)).symm.contDiff.comp
        contDiff_snd))
  have hA : ContDiff ℝ 2 A :=
    (contDiff_chosen_toda_row_lift n T 2).comp
      (contDiff_fst.prodMk (hp.prodMk contDiff_const))
  -- Evaluation and the already checked endpoint jets vary continuously in time.
  have hH : Continuous H := by
    apply Continuous.prodMk
    · exact continuous_eval.comp ((hA.continuous.comp continuous_fst).prodMk continuous_snd)
    · apply continuous_pi
      intro i
      exact ((continuous_apply i).comp continuous_fst.snd).add
        ((PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).comp
          (p.continuous.comp continuous_snd))
  have hjets := toda_row_lift_common_horizon_evaluation_directional_continuous n T p w h k
  have hJ : Continuous J := hjets.1.prodMk continuous_const
  have hK : Continuous K :=
    (toda_row_lift_common_horizon_evaluation_directional_continuous n T p w k k).1.prodMk
      continuous_const
  have hL : Continuous L := hjets.2.prodMk continuous_const
  -- Apply the continuous gradient and Hessian to the endpoint jets.
  have hG : ContDiff ℝ 2 G := (hψ.comp contDiff_snd).mul hf
  have hdG : Continuous (fderiv ℝ G) := hG.continuous_fderiv (by norm_num)
  have hd2G : Continuous (fderiv ℝ (fderiv ℝ G)) :=
    (hG.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)
  exact ⟨((hdG.comp hH).clm_apply hJ),
    (((hd2G.comp hH).clm_apply hK).clm_apply hJ).add ((hdG.comp hH).clm_apply hL)⟩

/-- The mixed killing-field expression is jointly continuous through zero, by
`row_lift_killing_potential_affine`; all its interval integrals
are integrable. -/
theorem row_lift_moving_killing_mixed_field_continuous (n : ℕ)
    (v : InputPaths n) (h k : TodaState n) :
    let A := fun q : ℝ≥0 × TodaState n => ∫ r : ℝ in 0..(q.1 : ℝ),
      ∑ i : Fin n, Real.exp ((q.2 i.succ + v i.succ r.toNNReal) -
        (q.2 i.castSucc + v i.castSucc r.toNNReal))
    let D := fun (l : TodaState n) (q : ℝ≥0 × TodaState n) => ∫ r : ℝ in 0..(q.1 : ℝ),
      ∑ i : Fin n, Real.exp ((q.2 i.succ + v i.succ r.toNNReal) -
        (q.2 i.castSucc + v i.castSucc r.toNNReal)) * (l i.succ - l i.castSucc)
    let E := fun q : ℝ≥0 × TodaState n => ∫ r : ℝ in 0..(q.1 : ℝ),
      ∑ i : Fin n, Real.exp ((q.2 i.succ + v i.succ r.toNNReal) -
        (q.2 i.castSucc + v i.castSucc r.toNNReal)) *
          ((h i.succ - h i.castSucc) * (k i.succ - k i.castSucc))
    (∀ (t : ℝ≥0) (y : TodaState n), IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ) ∧
      (∀ l : TodaState n, IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)) * (l i.succ - l i.castSucc))
            volume 0 (t : ℝ)) ∧
      IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
      Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal)) *
          ((h i.succ - h i.castSucc) * (k i.succ - k i.castSucc))) volume 0 (t : ℝ)) ∧
    Continuous (fun q => Real.exp (-A q) * (D h q * D k q - E q)) := by
  intro A D E
  -- The four moving primitives use fixed gap weights.
  have hA : Continuous A := by
    simpa only [mul_one] using
      (row_lift_moving_weighted_potential_continuous n v (fun _ => 1)).2
  have hD (l : TodaState n) : Continuous (D l) :=
    (row_lift_moving_weighted_potential_continuous n v
      (fun i => l i.succ - l i.castSucc)).2
  have hE := row_lift_moving_weighted_potential_continuous n v
    (fun i => (h i.succ - h i.castSucc) * (k i.succ - k i.castSucc))
  -- The exponential and products preserve joint continuity at the zero endpoint.
  refine ⟨fun t y => ⟨(row_lift_killing_direction_integrable n t y h v).1, ?_,
    hE.1 t y⟩, hA.neg.rexp.mul (((hD h).mul (hD k)).sub hE.2)⟩
  intro l
  exact (row_lift_moving_weighted_potential_continuous n v
    (fun i => l i.succ - l i.castSucc)).1 t y

private theorem fderiv_product_apply {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : E → ℝ} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (h : E) :
    fderiv ℝ (fun z => u z * v z) x h =
      fderiv ℝ u x h * v x + u x * fderiv ℝ v x h := by
  -- Evaluate the ordinary Fréchet product rule in the fixed direction.
  rw [fderiv_fun_mul hu hv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private theorem contDiff_directional {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : E → F} (hu : ContDiff ℝ 2 u) (h : E) :
    ContDiff ℝ 1 (fun z => fderiv ℝ u z h) :=
  (hu.contDiff_fderiv_apply (m := 1) (by norm_num)).comp
    (contDiff_id.prodMk contDiff_const)

private theorem fderiv_product_mixed {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u v : E → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (x h k : E) :
    fderiv ℝ (fun z => fderiv ℝ (fun y => u y * v y) z h) x k =
      fderiv ℝ (fun z => fderiv ℝ u z h) x k * v x +
      fderiv ℝ u x h * fderiv ℝ v x k +
      fderiv ℝ u x k * fderiv ℝ v x h +
      u x * fderiv ℝ (fun z => fderiv ℝ v z h) x k := by
  -- Rewrite the first field globally before differentiating its two terms.
  have du := hu.differentiable (by norm_num)
  have dv := hv.differentiable (by norm_num)
  have duh := (contDiff_directional hu h).differentiable (by norm_num)
  have dvh := (contDiff_directional hv h).differentiable (by norm_num)
  simp_rw [fderiv_product_apply (du _) (dv _) h]
  rw [fderiv_fun_add (f := fun z => fderiv ℝ u z h * v z)
    (g := fun z => u z * fderiv ℝ v z h) ((duh x).mul (dv x)) ((du x).mul (dvh x))]
  rw [add_apply, fderiv_product_apply (duh x) (dv x),
    fderiv_product_apply (du x) (dvh x)]
  ring

/-- The reciprocal, killing and terminal factors of
`toda_normalized_integrand_bounds` combine by the ordinary product rule.
The mixed field differentiates first in direction `h`, then in direction `k`. -/
theorem toda_normalized_product_directional_fields {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {R K G : E → ℝ}
    (hR : ContDiff ℝ 2 R) (hK : ContDiff ℝ 2 K) (hG : ContDiff ℝ 2 G)
    (x h k : E) :
    fderiv ℝ (fun z => R z * K z * G z) x h =
      fderiv ℝ R x h * K x * G x + R x * fderiv ℝ K x h * G x +
        R x * K x * fderiv ℝ G x h ∧
    fderiv ℝ (fun z => fderiv ℝ (fun y => R y * K y * G y) z h) x k =
      fderiv ℝ (fun z => fderiv ℝ R z h) x k * K x * G x +
      R x * fderiv ℝ (fun z => fderiv ℝ K z h) x k * G x +
      R x * K x * fderiv ℝ (fun z => fderiv ℝ G z h) x k +
      fderiv ℝ R x h * fderiv ℝ K x k * G x +
      fderiv ℝ R x k * fderiv ℝ K x h * G x +
      fderiv ℝ R x h * K x * fderiv ℝ G x k +
      fderiv ℝ R x k * K x * fderiv ℝ G x h +
      R x * fderiv ℝ K x h * fderiv ℝ G x k +
      R x * fderiv ℝ K x k * fderiv ℝ G x h := by
  have dR := hR.differentiable (by norm_num) x
  have dK := hK.differentiable (by norm_num) x
  have dG := hG.differentiable (by norm_num) x
  constructor
  · -- Expand the two nested products for the first field.
    rw [fderiv_product_apply (u := fun z => R z * K z) (dR.mul dK) dG, fderiv_product_apply dR dK]
    ring
  · -- Expand the mixed derivative and both first derivatives of the inner product.
    rw [fderiv_product_mixed (u := fun z => R z * K z) (hR.mul hK) hG, fderiv_product_mixed hR hK]
    simp only [fderiv_product_apply dR dK]
    ring

/-- The directional derivatives of the terminal test composed with the endpoint
follow from the chain rule for `contDiff_chosen_toda_row_lift`. -/
theorem toda_terminal_chain_directional_fields {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : E → E} {G : E → ℝ}
    (hH : ContDiff ℝ 2 H) (hG : ContDiff ℝ 2 G) (x h k : E) :
    fderiv ℝ (G ∘ H) x h = fderiv ℝ G (H x) (fderiv ℝ H x h) ∧
    fderiv ℝ (fun z => fderiv ℝ (G ∘ H) z h) x k =
      fderiv ℝ (fderiv ℝ G) (H x) (fderiv ℝ H x k) (fderiv ℝ H x h) +
      fderiv ℝ G (H x) (fderiv ℝ (fun z => fderiv ℝ H z h) x k) := by
  -- The first derivative is the derivative of the test applied to the endpoint jet.
  have dH := hH.differentiable (by norm_num)
  have dG := hG.differentiable (by norm_num)
  have first (z : E) : fderiv ℝ (G ∘ H) z h =
      fderiv ℝ G (H z) (fderiv ℝ H z h) := by
    rw [fderiv_comp z (dG (H z)) (dH z)]
    rfl
  -- Differentiate the application of the moving derivative to the moving jet.
  have dG' := (hG.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have dHh := (contDiff_directional hH h).differentiable (by norm_num)
  refine ⟨first x, ?_⟩
  simp_rw [first]
  rw [fderiv_clm_apply (c := fun z => fderiv ℝ G (H z)) ((dG' (H x)).comp x (dH x))
    (dHh x), fderiv_fun_comp x (dG' (H x)) (dH x)]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  exact add_comm _ _

end PathLaws.Polymer.OCY
