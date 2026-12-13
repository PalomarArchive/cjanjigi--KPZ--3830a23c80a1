module

public import PathLaws.Polymer.OCY.TodaRowLinkC12Forward

@[expose] public section

/-! # Compact moving-test forward identities -/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology NNReal

namespace PathLaws.Polymer.OCY

/-- The limiting test vanishes outside the common spatial support in
`exists_smooth_time_spatial_approximation_with_spatial_support`. -/
theorem moving_test_zero_outside_spatial_support
    {E : Type*} (F : ℕ → ℝ × E → ℝ) (f : ℝ × E → ℝ) (B : Set E)
    (hz : ∀ k t x, x ∉ B → F k (t, x) = 0)
    (hconv : TendstoUniformly F f atTop) :
    ∀ t x, x ∉ B → f (t, x) = 0 := by
  intro t x hx
  -- The approximants are identically zero at this point, so their limit is zero.
  have hzero : (fun k => F k (t, x)) = fun _ => 0 :=
    funext (fun k => hz k t x hx)
  have hlim := hconv.tendsto_at (t, x)
  rw [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds


/-- The smooth moving identity transfers to jointly continuous first time and
second spatial derivative fields, using the literal mixed generator of
`exists_toda_row_link_two_moving_forward_identities`. -/
theorem toda_c12_moving_forward_of_smooth
    (n : ℕ) (ψ : TodaState n → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hpos : ∀ y, 0 < ψ y)
    (μ : ℝ≥0 → MeasureTheory.Measure (TodaState (n + 1) × TodaState n))
    (hp : ∀ t, MeasureTheory.IsProbabilityMeasure (μ t)) (T : ℝ≥0)
    (f a : ℝ × (TodaState (n + 1) × TodaState n) → ℝ)
    (D : (Fin (n + 2) ⊕ Fin (n + 1)) →
      ℝ × (TodaState (n + 1) × TodaState n) → ℝ)
    (DD : (Fin (n + 2) ⊕ Fin (n + 1)) → (Fin (n + 2) ⊕ Fin (n + 1)) →
      ℝ × (TodaState (n + 1) × TodaState n) → ℝ)
    (hf : Continuous f) (hfc : HasCompactSupport f) (ha : Continuous a)
    (hD : ∀ i, Continuous (D i)) (hDD : ∀ i j, Continuous (DD i j)) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let v := Sum.elim X Y
    let b := fun (p : U × V) (i : Fin (n + 1)) => Real.exp (p.1 i.succ - p.2 i)
    let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
    let G := fun (g : U × V → ℝ) (p : U × V) =>
      (1 / 2 : ℝ) * ((∑ j, fderiv ℝ (fun q => fderiv ℝ g q (X j)) p (X j)) +
        ∑ i, fderiv ℝ (fun q => fderiv ℝ g q (Y i)) p (Y i)) +
      (∑ i, fderiv ℝ (fun q => fderiv ℝ g q (X i.castSucc)) p (Y i)) +
      (∑ j, d p j * fderiv ℝ g p (X j)) +
      ∑ i, γ p.2 i * (fderiv ℝ g p (Y i) + fderiv ℝ g p (X i.castSucc))
    let R := fun (p : ℝ × (U × V)) => a p +
      ((1 / 2 : ℝ) * ((∑ j, DD (.inl j) (.inl j) p) +
        ∑ i, DD (.inr i) (.inr i) p) +
      (∑ i, DD (.inl i.castSucc) (.inr i) p) +
      (∑ j, d p.2 j * D (.inl j) p) +
      ∑ i, γ p.2.2 i * (D (.inr i) p + D (.inl i.castSucc) p))
    (∀ t x, HasDerivAt (fun s : ℝ => f (s, x)) (a (t, x)) t) →
    (∀ i t x q, HasDerivAt (fun s : ℝ => f (t, x + s • v i))
      (D i (t, x + q • v i)) q) →
    (∀ i j t x q, HasDerivAt (fun s : ℝ => D i (t, x + s • v j))
      (DD i j (t, x + q • v j)) q) →
    (∀ (H : ℝ × (U × V) → ℝ), ContDiff ℝ ∞ H →
      ∀ (B : Set (U × V)), IsCompact B → (∀ t z, z ∉ B → H (t, z) = 0) →
      Integrable (fun z => H (T, z)) (μ T) ∧ Integrable (fun z => H (0, z)) (μ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) T, Integrable
        (fun z => fderiv ℝ H (t, z) (1, 0) + G (fun y => H (t, y)) z)
        (μ t.toNNReal)) ∧
      IntervalIntegrable (fun t : ℝ => ∫ z,
        (fderiv ℝ H (t, z) (1, 0) + G (fun y => H (t, y)) z) ∂μ t.toNNReal)
        volume 0 T ∧
      (∫ z, H (T, z) ∂μ T) - (∫ z, H (0, z) ∂μ 0) =
        ∫ t : ℝ in 0..T, ∫ z,
          (fderiv ℝ H (t, z) (1, 0) + G (fun y => H (t, y)) z) ∂μ t.toNNReal) →
    Integrable (fun z => f (T, z)) (μ T) ∧ Integrable (fun z => f (0, z)) (μ 0) ∧
    (∀ t ∈ Icc (0 : ℝ) T, Integrable (fun z => R (t, z)) (μ t.toNNReal)) ∧
    IntervalIntegrable (fun t : ℝ => ∫ z, R (t, z) ∂μ t.toNNReal) volume 0 T ∧
    (∫ z, f (T, z) ∂μ T) - (∫ z, f (0, z) ∂μ 0) =
      ∫ t : ℝ in 0..T, ∫ z, R (t, z) ∂μ t.toNNReal := by
  classical
  intro U V X Y v b d γ G R ht hd hdd hsmooth
  -- Approximate all fields with a single sequence and common spatial support.
  obtain ⟨F, B, hB, hF, hfconv, haconv, hDconv, hDDconv⟩ :=
    exists_smooth_time_spatial_approximation_with_spatial_support v f a D DD
      hf hfc ha hD hDD ht hd hdd
  have hfzero := moving_test_zero_outside_spatial_support F f B
    (fun k => (hF k).2) hfconv
  have htarget := moving_fields_zero_outside_spatial_support v f a D DD B hB.isClosed
    hfzero ht hd hdd
  let A : ℕ → ℝ × (U × V) → ℝ := fun k p => deriv (fun t => F k (t, p.2)) p.1
  let D₁ : ℕ → (Fin (n + 2) ⊕ Fin (n + 1)) → ℝ × (U × V) → ℝ :=
    fun k i p => deriv (fun s : ℝ => F k (p.1, p.2 + s • v i)) 0
  let D₂ : ℕ → (Fin (n + 2) ⊕ Fin (n + 1)) →
      (Fin (n + 2) ⊕ Fin (n + 1)) → ℝ × (U × V) → ℝ :=
    fun k i j p => deriv (fun q : ℝ => deriv (fun s : ℝ =>
      F k (p.1, (p.2 + q • v j) + s • v i)) 0) 0
  -- Smoothness converts scalar derivatives to the differential fields of the generator.
  have hfirst (k i t z) : D₁ k i (t, z) =
      fderiv ℝ (fun y => F k (t, y)) z (v i) :=
    (smooth_spatial_line_derivatives_eq_fderiv (F k) (hF k).1 t z (v i) (v i)).1
  have hsecond (k i j t z) : D₂ k i j (t, z) =
      fderiv ℝ (fun y => fderiv ℝ (fun w => F k (t, w)) y (v i)) z (v j) :=
    (smooth_spatial_line_derivatives_eq_fderiv (F k) (hF k).1 t z (v i) (v j)).2
  have htime (k t z) : A k (t, z) = fderiv ℝ (F k) (t, z) (1, 0) :=
    smooth_time_derivative_eq_fderiv (F k) (hF k).1 t z
  -- Derivatives of each smooth approximant vanish outside the closed support.
  have hsupp (k t z) (hz : z ∉ B) : (∀ i, D₁ k i (t, z) = 0) ∧
      (∀ i j, D₂ k i j (t, z) = 0) := by
    have hline (i t' z' q) : HasDerivAt (fun s : ℝ => F k (t', z' + s • v i))
        (D₁ k i (t', z' + q • v i)) q := by
      have hslice : ContDiff ℝ ∞ (fun y => F k (t', y)) :=
        (hF k).1.comp (contDiff_const.prodMk contDiff_id)
      rw [hfirst]
      simpa only [one_smul, Function.comp_def, id_eq] using ((hslice.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt q
        ((hasDerivAt_id q).smul_const (v i) |>.const_add z'))
    have hline2 (i j t' z' q) : HasDerivAt
        (fun s : ℝ => D₁ k i (t', z' + s • v j))
        (D₂ k i j (t', z' + q • v j)) q := by
      have hslice : ContDiff ℝ ∞ (fun y => F k (t', y)) :=
        (hF k).1.comp (contDiff_const.prodMk contDiff_id)
      have hs : ContDiff ℝ ∞ (fun y => fderiv ℝ (fun w => F k (t', w)) y (v i)) :=
        (hslice.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
      simp_rw [hfirst, hsecond]
      simpa only [one_smul, Function.comp_def, id_eq] using ((hs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt q
        ((hasDerivAt_id q).smul_const (v j) |>.const_add z'))
    have hlineTime (t' z') : HasDerivAt (fun s : ℝ => F k (s, z'))
        (A k (t', z')) t' := by
      rw [htime]
      exact (toda_moving_test_time_derivative (F k) (hF k).1 B hB (hF k).2).2.2.2 t' z'
    have h := moving_fields_zero_outside_spatial_support v (F k) (A k) (D₁ k) (D₂ k)
      B hB.isClosed (hF k).2 hlineTime hline hline2 t z hz
    exact ⟨h.2.1, h.2.2⟩
  have hR := toda_mixed_residual_tendstoUniformly n ψ hψ hpos B hB A a D₁ D D₂ DD
    haconv hDconv hDDconv
    (fun k i t z hz => (hsupp k t z hz).1 i |>.trans ((htarget t z hz).2.1 i).symm)
    (fun k i j t z hz => (hsupp k t z hz).2 i j |>.trans ((htarget t z hz).2.2 i j).symm)
  -- The approximating residual is exactly the smooth theorem's residual.
  apply moving_forward_of_uniform_limits μ hp T F _ f R hfconv hR
  intro k
  have h := hsmooth (F k) (hF k).1 B hB (hF k).2
  simp only [htime, hfirst, hsecond, v, Sum.elim_inl, Sum.elim_inr]
  exact h


open Classical in
/-- Extend `exists_toda_row_link_two_moving_forward_identities` for the O'Connell §8
row link to compact moving tests with jointly continuous first time and second spatial
derivative fields. -/
theorem exists_toda_row_link_two_c12_moving_forward_identities (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    let ψL := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let P := Classical.choose (exists_finite_start_toda_row_lift_joint_dynkin n W hW)
    let U := TodaState (n + 1)
    let V := TodaState n
    let X := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
    let Y := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
    let b := fun (p : U × V) (i : Fin (n + 1)) => Real.exp (p.1 i.succ - p.2 i)
    let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
    let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψL y (Pi.single i 1) / ψL y
    let G := fun (f : U × V → ℝ) (p : U × V) =>
      (1 / 2 : ℝ) * ((∑ j, fderiv ℝ (fun q => fderiv ℝ f q (X j)) p (X j)) +
        ∑ i, fderiv ℝ (fun q => fderiv ℝ f q (Y i)) p (Y i)) +
      (∑ i, fderiv ℝ (fun q => fderiv ℝ f q (X i.castSucc)) p (Y i)) +
      (∑ j, d p j * fderiv ℝ f p (X j)) +
      ∑ i, γ p.2 i * (fderiv ℝ f p (Y i) + fderiv ℝ f p (X i.castSucc))
    let F := Classical.choose (exists_toda_row_lift_path n)
    let S := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let R := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)))) *
        ψL (fun i => y i + v i t) / ψL y
    let M := fun t (z : U × V) =>
      ((brownianInputLaw n W).withDensity (fun v => ENNReal.ofReal (R t z.2 v))).prod W.toMeasure
    let J := fun (t : ℝ≥0) (z : U × V) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      (⟨fun u => (F t z.1 (S t z.2 a.1) (RowLiftAux.scalarArc 0 t a.2) u,
          fun i => S t z.2 a.1 u i),
        (toda_row_lift_joint_path_continuous n t).comp
          ((continuous_const : Continuous (fun _ : Iic t => (z, a))).prodMk continuous_id)⟩ :
        C(Iic t, U × V))
    ∃ ψU : U → ℝ, ContDiff ℝ ∞ ψU ∧ (∀ x, whittaker_value (n + 1) x (ψU x)) ∧
      ContDiff ℝ ∞ ψL ∧ (∀ y, whittaker_value n y (ψL y)) ∧
      ∃ K : ℝ≥0 → Kernel U U, is_conservative_transition_semigroup (n + 1) K ∧
        (∀ (t : ℝ≥0) (x : U), K t x =
      Measure.map (fun w : InputPaths (n + 1) => fun i => x i + w i t)
        ((brownianInputLaw (n + 1) W).withDensity (fun w => ENNReal.ofReal
          (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin (n + 1),
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal)))) *
            ψU (fun i => x i + w i t) / ψU x)))) ∧
      ∃ Λ : Kernel U (U × V), IsMarkovKernel Λ ∧
      (∀ x, Λ x = ((volume : Measure V).withDensity (fun y => ENNReal.ofReal
        (Real.exp (-∑ i : Fin (n + 1),
          (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψL y / ψU x))).map
            (fun y => (x, y))) ∧
      (∀ x, (Λ x).map Prod.fst = Measure.dirac x) ∧
      (∀ (f : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        ContDiff ℝ ∞ (fun z => ∫ p, f p ∂Λ z) ∧
        HasCompactSupport (fun z => ∫ p, f p ∂Λ z) ∧ ∀ z,
          Integrable f (Λ z) ∧ Integrable (G f) (Λ z) ∧
          toda_generator_value (n + 1) ψU (fun z => ∫ p, f p ∂Λ z) z
            (∫ p, G f p ∂Λ z)) ∧
      (∀ t, IsMarkovKernel (P t)) ∧ P 0 = Kernel.id ∧
      (∀ s q, P (s + q) = Kernel.comp (P q) (P s)) ∧
      (∀ (T : ℝ≥0) (z : U × V) (u : Iic T),
        (M T z).map (fun a => J T z a u) = P u.1 z) ∧
      (∀ x, (Kernel.comp (P 0) Λ) x = Λ x ∧ (Kernel.comp Λ (K 0)) x = Λ x) ∧
      (∀ (f : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ (T : ℝ≥0) (x : U),
          Integrable f ((Kernel.comp (P T) Λ) x) ∧ Integrable f (Λ x) ∧
          (∀ u : Iic T, Integrable (G f) ((Kernel.comp (P u.1) Λ) x)) ∧
          Integrable (fun u : Iic T => ∫ y, G f y ∂(Kernel.comp (P u.1) Λ) x)
            (occupationTimeMeasure T) ∧
          (∫ y, f y ∂(Kernel.comp (P T) Λ) x) - (∫ y, f y ∂Λ x) =
            ∫ u : Iic T, ∫ y, G f y ∂(Kernel.comp (P u.1) Λ) x ∂occupationTimeMeasure T) ∧
      (∀ (f : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ (T : ℝ≥0) (x : U),
          Integrable f ((Kernel.comp Λ (K T)) x) ∧ Integrable f (Λ x) ∧
          (∀ u : Iic T, Integrable (G f) ((Kernel.comp Λ (K u.1)) x)) ∧
          Integrable (fun u : Iic T => ∫ y, G f y ∂(Kernel.comp Λ (K u.1)) x)
            (occupationTimeMeasure T) ∧
          (∫ y, f y ∂(Kernel.comp Λ (K T)) x) - (∫ y, f y ∂Λ x) =
            ∫ u : Iic T, ∫ y, G f y ∂(Kernel.comp Λ (K u.1)) x ∂occupationTimeMeasure T) ∧
      (∀ (H : ℝ × (U × V) → ℝ), ContDiff ℝ ∞ H →
        ∀ (B : Set (U × V)), IsCompact B → (∀ t z, z ∉ B → H (t, z) = 0) →
        ∀ (T : ℝ≥0) (x : U),
          let D := fun t z => fderiv ℝ H (t, z) (1, 0)
          let Q := fun (μ : ℝ≥0 → Measure (U × V)) =>
            Integrable (fun z => H (T, z)) (μ T) ∧ Integrable (fun z => H (0, z)) (μ 0) ∧
            (∀ t ∈ Icc (0 : ℝ) T, Integrable
              (fun z => D t z + G (fun y => H (t, y)) z) (μ t.toNNReal)) ∧
            IntervalIntegrable (fun s : ℝ => ∫ z,
              (D s z + G (fun y => H (s, y)) z) ∂μ s.toNNReal) volume 0 T ∧
            (∫ z, H (T, z) ∂μ T) - (∫ z, H (0, z) ∂μ 0) =
              ∫ s : ℝ in 0..T, ∫ z,
                (D s z + G (fun y => H (s, y)) z) ∂μ s.toNNReal
          Q (fun t => (Kernel.comp (P t) Λ) x) ∧
          Q (fun t => (Kernel.comp Λ (K t)) x)) ∧
      (∀ (f a : ℝ × (U × V) → ℝ)
        (D : (Fin (n + 2) ⊕ Fin (n + 1)) → ℝ × (U × V) → ℝ)
        (DD : (Fin (n + 2) ⊕ Fin (n + 1)) → (Fin (n + 2) ⊕ Fin (n + 1)) →
          ℝ × (U × V) → ℝ),
        Continuous f → HasCompactSupport f → Continuous a →
        (∀ i, Continuous (D i)) → (∀ i j, Continuous (DD i j)) →
        (∀ t z, HasDerivAt (fun s : ℝ => f (s, z)) (a (t, z)) t) →
        (∀ i t z q, HasDerivAt (fun s : ℝ => f (t, z + s • Sum.elim X Y i))
          (D i (t, z + q • Sum.elim X Y i)) q) →
        (∀ i j t z q, HasDerivAt (fun s : ℝ => D i (t, z + s • Sum.elim X Y j))
          (DD i j (t, z + q • Sum.elim X Y j)) q) →
        ∀ (T : ℝ≥0) (x : U),
          let R₀ := fun (p : ℝ × (U × V)) => a p +
            ((1 / 2 : ℝ) * ((∑ j, DD (.inl j) (.inl j) p) +
              ∑ i, DD (.inr i) (.inr i) p) +
            (∑ i, DD (.inl i.castSucc) (.inr i) p) +
            (∑ j, d p.2 j * D (.inl j) p) +
            ∑ i, γ p.2.2 i * (D (.inr i) p + D (.inl i.castSucc) p))
          let Q := fun (μ : ℝ≥0 → Measure (U × V)) =>
            Integrable (fun z => f (T, z)) (μ T) ∧ Integrable (fun z => f (0, z)) (μ 0) ∧
            (∀ t ∈ Icc (0 : ℝ) T, Integrable (fun z => R₀ (t, z)) (μ t.toNNReal)) ∧
            IntervalIntegrable (fun t : ℝ => ∫ z, R₀ (t, z) ∂μ t.toNNReal) volume 0 T ∧
            (∫ z, f (T, z) ∂μ T) - (∫ z, f (0, z) ∂μ 0) =
              ∫ t : ℝ in 0..T, ∫ z, R₀ (t, z) ∂μ t.toNNReal
          Q (fun t => (Kernel.comp (P t) Λ) x) ∧
          Q (fun t => (Kernel.comp Λ (K t)) x)) := by
  classical
  intro ψL P U V X Y b d γ G F S R M J
  -- Preserve the witnesses and all existing identities from the smooth theorem.
  obtain ⟨ψU, hs, hψU, hψL, hval, K, hsem, hK, Λ, hΛ, hfiber, hfst,
    hlink, hP, hPzero, hPcomp, hmarg, hzero, hfirst, hsecond, hmoving⟩ :=
    exists_toda_row_link_two_moving_forward_identities n W hW
  refine ⟨ψU, hs, hψU, hψL, hval, K, hsem, hK, Λ, hΛ, hfiber, hfst,
    hlink, hP, hPzero, hPcomp, hmarg, hzero, hfirst, hsecond, hmoving, ?_⟩
  intro f a D DD hf hfc ha hD hDD ht hd hdd T x R₀ Q
  let := hΛ
  have hp1 (t : ℝ≥0) : IsProbabilityMeasure ((Kernel.comp (P t) Λ) x) := by
    let := hP t
    infer_instance
  have hp2 (t : ℝ≥0) : IsProbabilityMeasure ((Kernel.comp Λ (K t)) x) := by
    let := hsem.1 t
    infer_instance
  -- Transfer the same smooth identities along each of the two probability curves.
  constructor
  · apply toda_c12_moving_forward_of_smooth n ψL hψL (fun y => (hval y).2.1)
      (fun t => (Kernel.comp (P t) Λ) x) hp1 T f a D DD hf hfc ha hD hDD ht hd hdd
    intro H hH B hB hz
    exact (hmoving H hH B hB hz T x).1
  · apply toda_c12_moving_forward_of_smooth n ψL hψL (fun y => (hval y).2.1)
      (fun t => (Kernel.comp Λ (K t)) x) hp2 T f a D DD hf hfc ha hD hDD ht hd hdd
    intro H hH B hB hz
    exact (hmoving H hH B hB hz T x).2

end PathLaws.Polymer.OCY
