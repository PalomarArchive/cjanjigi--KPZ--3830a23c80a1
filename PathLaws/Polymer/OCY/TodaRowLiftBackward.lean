module

public import PathLaws.Polymer.OCY.TodaRowLiftTransitionC2
public import PathLaws.Polymer.OCY.TodaRowLiftTimeDerivative
public import PathLaws.Polymer.OCY.TodaRowLiftBoundedC2Generator

@[expose] public section

/-! # The finite-start Toda backward equation -/

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal ContDiff Topology

namespace PathLaws.Polymer.OCY

open RowLiftAux

/-- The spatial C² kernel and the time-derivative kernel describe the same
finite-start transition, by the endpoint laws of
`exists_finite_start_toda_row_lift_transition_c2` and
`toda_row_lift_joint_semigroup_dynkin`. -/
theorem toda_row_lift_spatial_time_kernel_eq (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    let P := Classical.choose ((Classical.choose_spec
      (exists_finite_start_toda_row_lift_transition_c2 n)).2.2 W hW)
    let Q := Classical.choose (toda_row_lift_joint_semigroup_dynkin n W hW)
    P = Q := by
  classical
  intro P Q
  let ψ := Classical.choose (exists_finite_start_toda_row_lift_transition_c2 n)
  -- Identify the normalizations at every lower row using their unique values.
  let Ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
  have hψ : ψ = Ψ := funext fun y =>
    (existsUnique_whittaker_value n y).unique
      ((Classical.choose_spec (exists_finite_start_toda_row_lift_transition_c2 n)).2.1 y)
      ((Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh n)).2.1 y)
  -- Both endpoint laws are pushforwards of the same weighted Brownian drivers.
  funext t
  ext z s
  have hp := (Classical.choose_spec ((Classical.choose_spec
    (exists_finite_start_toda_row_lift_transition_c2 n)).2.2 W hW)).2.2.2.1 t z
  have hq := (Classical.choose_spec (toda_row_lift_joint_semigroup_dynkin n W hW)).2.2.2.1 t z ⟨t, le_rfl⟩
  dsimp only [ψ, Ψ] at hψ
  conv at hp =>
    rhs
    rw [hψ]
  rw [hp, ← hq]
  congr 2
  funext a
  apply Prod.ext
  · rfl
  · funext i
    change z.2 i + a.1 i t = z.2 i + a.1 i (0 + t)
    rw [zero_add]

/-- The actual transition from `toda_row_lift_joint_semigroup_dynkin` maps a
compact C² test to a bounded C² function, and its exact semigroup composition
is integrable at both stages; O'Connell, Section 8. -/
theorem toda_row_lift_spatial_semigroup (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    let P := Classical.choose (toda_row_lift_joint_semigroup_dynkin n W hW)
    ∀ t : ℝ≥0,
      ContDiff ℝ 2 (fun z => ∫ y, f y ∂P t z) ∧
      (∃ C : ℝ, ∀ z, ‖∫ y, f y ∂P t z‖ ≤ C) ∧
      ∀ (h : ℝ≥0) z,
        Integrable f (P (h + t) z) ∧
        Integrable (fun x => ∫ y, f y ∂P t x) (P h z) ∧
        (∫ x, (∫ y, f y ∂P t x) ∂P h z) = ∫ y, f y ∂P (h + t) z := by
  classical
  intro P t
  -- Transfer spatial differentiability through the identified actual kernel.
  have heq := toda_row_lift_spatial_time_kernel_eq n W hW
  have hc := (Classical.choose_spec ((Classical.choose_spec
    (exists_finite_start_toda_row_lift_transition_c2 n)).2.2 W hW)).2.2.2.2 t f hf hfc
  rw [heq] at hc
  have hs : ContDiff ℝ 2 (fun z => ∫ y, f y ∂P t z) := hc.2.2.2.1
  -- Probability measures preserve a global bound for the compact terminal test.
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuous hf.continuous
  have hm := (Classical.choose_spec (toda_row_lift_joint_semigroup_dynkin n W hW)).1
  have hb : ∀ z, ‖∫ y, f y ∂P t z‖ ≤ C := by
    intro z
    let : IsMarkovKernel (P t) := hm t
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := P t z) (Filter.Eventually.of_forall hC))
  refine ⟨hs, ⟨C, hb⟩, ?_⟩
  intro h z
  let := hm h
  let := hm t
  -- Chapman–Kolmogorov and kernel Fubini provide both the composition and integrability.
  have hi : Integrable f (P (h + t) z) :=
    toda_row_lift_bounded_test_integrable n P hm f hf.continuous C hC (h + t) z
  have hv : Integrable (fun x => ∫ y, f y ∂P t x) (P h z) :=
    toda_row_lift_bounded_test_integrable n P hm _ hs.continuous C hb h z
  have hcomp := (Classical.choose_spec (toda_row_lift_joint_semigroup_dynkin n W hW)).2.2.1 h t
  change P (h + t) = Kernel.comp (P t) (P h) at hcomp
  refine ⟨hi, hv, ?_⟩
  rw [hcomp] at hi ⊢
  exact (Kernel.integral_comp hi).symm

/-- The bounded C² right generator from
`exists_finite_start_toda_row_lift_bounded_c2_generator` acts on the actual
kernel of `toda_row_lift_joint_semigroup_dynkin`; O'Connell, Section 8. -/
theorem toda_row_lift_actual_bounded_c2_generator (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (z : TodaState (n + 1) × TodaState n)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ 2 f) (hfb : ∃ C : ℝ, ∀ p, ‖f p‖ ≤ C) :
    let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let P := Classical.choose (toda_row_lift_joint_semigroup_dynkin n W hW)
    let U := TodaState (n + 1)
    let V := TodaState n
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (p : U × V) (i : Fin (n + 1)) => Real.exp (p.1 i.succ - p.2 i)
    let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    (∀ t, Integrable f (P t z)) ∧
    Tendsto (fun t : ℝ => ((∫ p, f p ∂P t.toNNReal z) - f z) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 / 2 : ℝ) * ((∑ j : Fin (n + 2),
        fderiv ℝ (fun p => fderiv ℝ f p (X j)) z (X j)) +
        ∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (Y i)) z (Y i)) +
        (∑ i : Fin (n + 1), fderiv ℝ (fun p => fderiv ℝ f p (X i.castSucc)) z (Y i)) +
        (∑ j : Fin (n + 2), d z j * fderiv ℝ f z (X j)) +
        ∑ i : Fin (n + 1), γ z.2 i *
          (fderiv ℝ f z (Y i) + fderiv ℝ f z (X i.castSucc)))) := by
  classical
  intro ψ P U V X Y b d γ
  -- Retain the bounded generator's Whittaker and endpoint witnesses.
  obtain ⟨Ψ, hΨs, hΨ, htrans⟩ := exists_finite_start_toda_row_lift_bounded_c2_generator n
  obtain ⟨hcert, K, hK, hKmap, L, hL, hLmap, hLe, Q, hQ, hQzero,
    hQcomp, hQmap, hterm, hpast, hgen⟩ := htrans W hW
  -- Unique guarded Whittaker values identify the two normalizations.
  have hψ : Ψ = ψ := funext fun y =>
    (existsUnique_whittaker_value n y).unique (hΨ y)
      ((Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh n)).2.1 y)
  -- Both kernels are pushforwards under the same product Brownian drivers.
  have hPQ : Q = P := by
    funext t
    ext x s
    have hq := (hterm t x).1
    have hp := (Classical.choose_spec (toda_row_lift_joint_semigroup_dynkin n W hW)).2.2.2.1 t x ⟨t, le_rfl⟩
    conv at hq =>
      lhs
      rw [hψ]
    rw [← hq, ← hp]
    congr 2
  -- Transport the full diagonal, mixed and drift expression unchanged.
  have hg := hgen z f hf hfb
  constructor
  · intro t
    rw [← hPQ]
    exact (hg.1 t).1
  · rw [← hPQ]
    simpa only [hψ] using hg.2
private theorem right_increment_limit (F : ℝ → ℝ) (a d : ℝ) (ha : 0 ≤ a)
    (hpos : 0 < a → HasDerivAt F d a)
    (hzero : a = 0 → HasDerivWithinAt F d (Ici 0) 0) :
    Tendsto (fun h : ℝ => (F (a + h) - F a) / h) (𝓝[>] 0) (𝓝 d) := by
  -- At zero use the right derivative; at positive times use the ordinary derivative.
  rcases eq_or_lt_of_le ha with hz | hp
  · subst a
    have hd := (hzero rfl).mono (show Ioi (0 : ℝ) ⊆ Ici 0 from Ioi_subset_Ici_self)
    have ht := (hasDerivWithinAt_iff_tendsto_slope'
      (show (0 : ℝ) ∉ Ioi 0 from by simp only [mem_Ioi, lt_self_iff_false, not_false_eq_true])).1 hd
    change Tendsto (fun h => slope F 0 h) (𝓝[>] 0) (𝓝 d) at ht
    simpa only [slope_def_field, zero_add, sub_zero] using ht
  · have ht := (hpos hp).tendsto_slope_zero_right
    simpa only [smul_eq_mul, div_eq_mul_inv, mul_comm] using ht

private theorem terminal_test_integrable (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (f : TodaState (n + 1) × TodaState n → ℝ)
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) (t : ℝ≥0) :
    let P := Classical.choose (toda_row_lift_joint_semigroup_dynkin n W hW)
    ∀ x, Integrable f (P t x) := by
  -- The zero-time composition supplies the terminal-test certificate.
  intro P x
  have hs := toda_row_lift_spatial_semigroup n W hW f hf hfc t
  simpa only [zero_add] using (hs.2.2 0 x).1

private theorem generator_semigroup_core (n : ℕ)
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
    ∀ (t : ℝ≥0) z,
      (∀ x, Integrable f (P t x)) ∧
      Integrable (G f) (P t z) ∧
      G (fun x => ∫ y, f y ∂P t x) z = ∫ y, G f y ∂P t z := by
  classical
  intro ψ P U V X Y b d γ G t z
  -- The compact test evolves to a bounded C² test for the actual generator.
  have hs := toda_row_lift_spatial_semigroup n W hW f (hf.of_le (by simp)) hfc t
  have hfint : ∀ x, Integrable f (P t x) :=
    terminal_test_integrable n W hW f (hf.of_le (by simp)) hfc t
  let v := fun x => ∫ y, f y ∂P t x
  have hg := (toda_row_lift_actual_bounded_c2_generator n W hW z v hs.1 hs.2.1).2
  change Tendsto (fun h : ℝ => ((∫ p, v p ∂P h.toNNReal z) - v z) / h)
    (𝓝[>] (0 : ℝ)) (𝓝 (G v z)) at hg
  -- The time derivative supplies the second limit, including the right derivative at zero.
  have hd := toda_row_lift_semigroup_time_derivative n W hW f hf hfc
  have hdata := hd.2 t z
  have hi : Integrable (G f) (P t z) := hdata.2.1 ⟨t, le_rfl⟩
  let F : ℝ → ℝ := fun s => ∫ y, f y ∂P s.toNNReal z
  have hF : Tendsto (fun h : ℝ => (F ((t : ℝ) + h) - F (t : ℝ)) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ y, G f y ∂P t z)) := by
    apply right_increment_limit F t _ t.coe_nonneg
    · intro ht
      simpa only [Real.toNNReal_coe] using hdata.2.2.2.2.1 t ht
    · intro ht
      have ht0 : t = 0 := by exact_mod_cast ht
      subst t
      simpa only [Real.toNNReal_zero] using hdata.2.2.2.2.2
  -- Semigroup composition makes the two difference quotients equal for h > 0.
  have heq : (fun h : ℝ => ((∫ p, v p ∂P h.toNNReal z) - v z) / h) =ᶠ[𝓝[>] 0]
      (fun h : ℝ => (F ((t : ℝ) + h) - F (t : ℝ)) / h) := by
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh0 : 0 ≤ h := (show 0 < h from hh).le
    have hc := (hs.2.2 h.toNNReal z).2.2
    have ht : ((t : ℝ) + h).toNNReal = h.toNNReal + t := by
      rw [Real.toNNReal_add t.coe_nonneg hh0, Real.toNNReal_coe, add_comm]
    dsimp only [F, v]
    rw [hc, ht, Real.toNNReal_coe]
  exact ⟨hfint, hi, tendsto_nhds_unique hg (hF.congr' heq.symm)⟩


/-- The transition in `toda_row_lift_joint_semigroup_dynkin` commutes with its
literal mixed generator on smooth compact tests, including at time zero;
O'Connell, Section 8. -/
theorem toda_row_lift_generator_semigroup (n : ℕ)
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
    ∀ (t : ℝ≥0) z,
      (∀ x, Integrable f (P t x)) ∧
      Integrable (G f) (P t z) ∧
      G (fun x => ∫ y, f y ∂P t x) z = ∫ y, G f y ∂P t z := by
  classical
  intro ψ P U V X Y b d γ G t z
  -- The generator calculation includes integrability at every starting point.
  exact generator_semigroup_core n W hW f hf hfc t z

/-- The actual finite-start joint Toda transition solves the backward equation
on smooth compact terminal tests, with the mixed generator from
`toda_row_lift_semigroup_time_derivative`; O'Connell, Section 8. -/
theorem toda_row_lift_backward_equation (n : ℕ)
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
      (∀ z, u T z = f z) ∧
      (∀ (s : ℝ), 0 ≤ s → s ≤ T → ∀ z,
        Integrable f (P ((T : ℝ) - s).toNNReal z)) ∧
      ∀ (s : ℝ), 0 < s → s < T → ∀ z,
        ContDiff ℝ 2 (u s) ∧
        (∃ C : ℝ, ∀ x, ‖u s x‖ ≤ C) ∧
        Integrable (G f) (P ((T : ℝ) - s).toNNReal z) ∧
        HasDerivAt (fun r => u r z) (- G (u s) z) s := by
  classical
  intro ψ P U V X Y b d γ G T u
  -- At the terminal time the transition is the identity kernel.
  have hzero := (Classical.choose_spec (toda_row_lift_joint_semigroup_dynkin n W hW)).2.1
  change P 0 = Kernel.id at hzero
  constructor
  · intro z
    dsimp only [u]
    rw [sub_self, Real.toNNReal_zero, hzero, Kernel.id_apply, integral_dirac]
  · constructor
    · intro s _ _ z
      -- The spatial semigroup gives integrability throughout the backward interval.
      have hs := toda_row_lift_spatial_semigroup n W hW f (hf.of_le (by simp)) hfc
        ((T : ℝ) - s).toNNReal
      simpa only [zero_add] using (hs.2.2 0 z).1
    · intro s hs hsT z
      -- The evolved slice is bounded C², and its generator equals the generator expectation.
      let t : ℝ≥0 := ((T : ℝ) - s).toNNReal
      have hst := toda_row_lift_spatial_semigroup n W hW f (hf.of_le (by simp)) hfc t
      have hgen := toda_row_lift_generator_semigroup n W hW f hf hfc t z
      refine ⟨hst.1, hst.2.1, hgen.2.1, ?_⟩
      -- Compose the positive-time derivative with the map r ↦ T - r.
      have ht : 0 < (T : ℝ) - s := sub_pos.mpr hsT
      have hd := (toda_row_lift_semigroup_time_derivative n W hW f hf hfc).2 t z
      have hd' := hd.2.2.2.2.1 ((T : ℝ) - s) ht
      have hr : HasDerivAt (fun r : ℝ => (T : ℝ) - r) (-1) s := by
        exact (hasDerivAt_id s).const_sub (T : ℝ)
      have hc := hd'.comp s hr
      have he : G (u s) z = ∫ y, G f y ∂P t z := hgen.2.2
      rw [he]
      simpa only [u, Function.comp_def, mul_neg_one] using hc

end PathLaws.Polymer.OCY
