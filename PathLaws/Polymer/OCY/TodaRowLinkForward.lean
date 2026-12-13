module

public import PathLaws.Polymer.OCY.TodaRowLiftJointDynkin
public import PathLaws.Polymer.OCY.TodaRowLinkCompactTest
public import PathLaws.Polymer.OCY.TodaDoobGenerator

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace PathLaws.Polymer.OCY

/-- Integrate the pointwise forward identity in `toda_row_lift_joint_semigroup_dynkin`
against a probability link, using its jointly measurable generator expectation. -/
theorem toda_row_link_integrate_forward {A E : Type*} [MeasurableSpace A]
    [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]
    (Λ : Kernel A E) [IsMarkovKernel Λ]
    (P : ℝ≥0 → Kernel E E) (hP : ∀ t, IsMarkovKernel (P t))
    (f G : E → ℝ) (hf : Continuous f) (hG : Continuous G)
    (B C : ℝ) (hB : ∀ z, ‖f z‖ ≤ B) (hC : ∀ z, ‖G z‖ ≤ C)
    (hm : Measurable (fun p : ℝ≥0 × E => ∫ y, G y ∂P p.1 p.2))
    (T : ℝ≥0) (x : A)
    (hd : ∀ z, (∫ y, f y ∂P T z) - f z =
      ∫ u : Iic T, ∫ y, G y ∂P u.1 z ∂occupationTimeMeasure T) :
    Integrable f ((Kernel.comp (P T) Λ) x) ∧ Integrable f (Λ x) ∧
    (∀ u : Iic T, Integrable G ((Kernel.comp (P u.1) Λ) x)) ∧
    Integrable (fun u : Iic T => ∫ y, G y ∂(Kernel.comp (P u.1) Λ) x)
      (occupationTimeMeasure T) ∧
    (∫ y, f y ∂(Kernel.comp (P T) Λ) x) - (∫ y, f y ∂Λ x) =
      ∫ u : Iic T, ∫ y, G y ∂(Kernel.comp (P u.1) Λ) x ∂occupationTimeMeasure T := by
  classical
  -- Probability bounds give integrability for each composed law.
  have hiF : Integrable f (Λ x) :=
    (integrable_const B).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hB)
  have hiP (t : ℝ≥0) : Integrable f ((Kernel.comp (P t) Λ) x) := by
    let := hP t
    exact (integrable_const B).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hB)
  have hiG (t : ℝ≥0) : Integrable G ((Kernel.comp (P t) Λ) x) := by
    let := hP t
    exact (integrable_const C).mono' hG.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  have hbound (u : Iic T) (z : E) : ‖∫ y, G y ∂P u.1 z‖ ≤ C := by
    let := hP u.1
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := P u.1 z) (Filter.Eventually.of_forall hC))
  have hmeas : Measurable (fun p : Iic T × E => ∫ y, G y ∂P p.1.1 p.2) :=
    hm.comp (measurable_subtype_coe.comp measurable_fst |>.prodMk measurable_snd)
  -- Fubini applies to the bounded jointly measurable generator expectations.
  have hprod : Integrable (fun p : Iic T × E => ∫ y, G y ∂P p.1.1 p.2)
      ((occupationTimeMeasure T).prod (Λ x)) :=
    (integrable_const C).mono' hmeas.stronglyMeasurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hbound p.1 p.2)
  have htime := hprod.integral_prod_left
  have hswap := (integral_integral_swap
    (f := fun (u : Iic T) (z : E) => ∫ y, G y ∂P u.1 z) hprod).symm
  have heG (u : Iic T) : (∫ y, G y ∂(Kernel.comp (P u.1) Λ) x) =
      ∫ z, ∫ y, G y ∂P u.1 z ∂Λ x := by
    let := hP u.1
    exact ProbabilityTheory.Kernel.integral_comp (hiG u.1)
  have heF : (∫ y, f y ∂(Kernel.comp (P T) Λ) x) =
      ∫ z, ∫ y, f y ∂P T z ∂Λ x := by
    let := hP T
    exact ProbabilityTheory.Kernel.integral_comp (hiP T)
  have houter : Integrable (fun z => ∫ y, f y ∂P T z) (Λ x) := by
    let := hP T
    exact (hiP T).integral_comp
  refine ⟨hiP T, hiF, fun u => hiG u.1, ?_, ?_⟩
  · simpa only [heG] using htime
  · rw [heF, ← integral_sub houter hiF]
    calc
      _ = ∫ z, ∫ u : Iic T, ∫ y, G y ∂P u.1 z ∂occupationTimeMeasure T ∂Λ x :=
        integral_congr_ae (Filter.Eventually.of_forall hd)
      _ = ∫ u : Iic T, ∫ z, ∫ y, G y ∂P u.1 z ∂Λ x ∂occupationTimeMeasure T := hswap
      _ = _ := by simp only [heG]

open Classical in
/-- The first composition satisfies the forward identity for the actual kernel from
`exists_finite_start_toda_row_lift_joint_dynkin` and the normalized link from
`toda_normalized_row_link_compact_test`. -/
theorem toda_row_link_joint_first_forward (n : ℕ)
    (ψU : TodaState (n + 1) → ℝ)
    (hψU : ∀ x, whittaker_value (n + 1) x (ψU x))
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
    ∃ Λ : Kernel U (U × V), IsMarkovKernel Λ ∧
      (∀ x, Λ x = ((volume : Measure V).withDensity (fun y => ENNReal.ofReal
        (Real.exp (-∑ i : Fin (n + 1),
          (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψL y / ψU x))).map
            (fun y => (x, y))) ∧
      ∀ (f : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ (T : ℝ≥0) (x : U),
          Integrable f ((Kernel.comp (P T) Λ) x) ∧ Integrable f (Λ x) ∧
          (∀ u : Iic T, Integrable (G f) ((Kernel.comp (P u.1) Λ) x)) ∧
          Integrable (fun u : Iic T => ∫ y, G f y ∂(Kernel.comp (P u.1) Λ) x)
            (occupationTimeMeasure T) ∧
          (∫ y, f y ∂(Kernel.comp (P T) Λ) x) - (∫ y, f y ∂Λ x) =
            ∫ u : Iic T, ∫ y, G f y ∂(Kernel.comp (P u.1) Λ) x ∂occupationTimeMeasure T := by
  classical
  intro ψL P U V X Y b d γ G
  -- Select the lower Whittaker function and the actual normalized link.
  obtain ⟨hψL, hval, _⟩ := Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh n)
  obtain ⟨Λ, hΛ, hfiber, _, _⟩ := toda_normalized_row_link_compact_test n ψU ψL hψU hval
  refine ⟨Λ, hΛ, hfiber, ?_⟩
  intro f hf hfc T x
  let := hΛ
  -- The accepted joint theorem provides the same kernel, its laws and pointwise Dynkin identity.
  obtain ⟨hP, _, _, _, hforward⟩ := Classical.choose_spec
    (exists_finite_start_toda_row_lift_joint_dynkin n W hW)
  obtain ⟨hmeas, hd⟩ := hforward f hf hfc
  -- Compact derivative support bounds both the test and the full mixed generator.
  have hGc : Continuous (G f) :=
    toda_row_lift_generator_expression_continuous n ψL hψL (fun y => (hval y).2.1) f hf
  obtain ⟨B, C, hB, hC⟩ :=
    toda_row_lift_generator_expression_bounds n ψL hψL (fun y => (hval y).2.1) f hf hfc
  -- Integrate the pointwise identity against the normalized probability link.
  exact toda_row_link_integrate_forward Λ P hP f (G f) hf.continuous hGc B C hB hC
    hmeas T x (fun z => (hd T z).2.2.2)

/-- The upper Dynkin formula transfers through a probability link when its
compact test has the generator value from `toda_normalized_row_link_compact_test`.
The upper endpoint law is the one used by `toda_doob_dynkin_of_endpoint_law`. -/
theorem toda_row_link_upper_forward {E : Type*} [TopologicalSpace E]
    [MeasurableSpace E] [BorelSpace E] (N : ℕ) (ψ : TodaState N → ℝ)
    (hs : ContDiff ℝ ∞ ψ) (hψ : ∀ x, whittaker_value N x (ψ x))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (K : ℝ≥0 → Kernel (TodaState N) (TodaState N))
    (hsem : is_conservative_transition_semigroup N K)
    (hK : ∀ (t : ℝ≥0) (x : TodaState N), K t x =
      Measure.map (fun w : InputPaths N => fun i => x i + w i t)
        ((brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal
          (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal)))) *
            ψ (fun i => x i + w i t) / ψ x))))
    (Λ : Kernel (TodaState N) E) [IsMarkovKernel Λ]
    (f G : E → ℝ) (hf : Continuous f) (hG : Continuous G)
    (B C : ℝ) (hB : ∀ z, ‖f z‖ ≤ B) (hC : ∀ z, ‖G z‖ ≤ C)
    (hF : ContDiff ℝ ∞ (fun x => ∫ p, f p ∂Λ x))
    (hFc : HasCompactSupport (fun x => ∫ p, f p ∂Λ x))
    (hgen : ∀ x, toda_generator_value N ψ (fun x => ∫ p, f p ∂Λ x) x
      (∫ p, G p ∂Λ x)) (T : ℝ≥0) (x : TodaState N) :
    Integrable f ((Kernel.comp Λ (K T)) x) ∧ Integrable f (Λ x) ∧
    (∀ u : Iic T, Integrable G ((Kernel.comp Λ (K u.1)) x)) ∧
    Integrable (fun u : Iic T => ∫ p, G p ∂(Kernel.comp Λ (K u.1)) x)
      (occupationTimeMeasure T) ∧
    (∫ p, f p ∂(Kernel.comp Λ (K T)) x) - (∫ p, f p ∂Λ x) =
      ∫ u : Iic T, ∫ p, G p ∂(Kernel.comp Λ (K u.1)) x ∂occupationTimeMeasure T := by
  classical
  let F := fun x => ∫ p, f p ∂Λ x
  let D := fun z : TodaState N => (1 / 2 : ℝ) * (∑ i : Fin (N + 1),
    fderiv ℝ (fun y => fderiv ℝ (fun y => ψ y * F y) y (Pi.single i 1))
      z (Pi.single i 1)) -
    (∑ i : Fin N, Real.exp (z i.succ - z i.castSucc)) * (ψ z * F z)
  -- The upper theorem provides the killed-numerator form of the Dynkin equation.
  obtain ⟨_, hval, _, hcont, _, hd, _⟩ :=
    toda_doob_dynkin_of_endpoint_law N ψ hs hψ W hW K hsem hK x F hF hFc
  have hpoint (z : TodaState N) : D z / ψ z = ∫ p, G p ∂Λ z :=
    ((hval z).2.2.2).trans ((hgen z).2.2.2).symm
  have hiF : Integrable f (Λ x) :=
    (integrable_const B).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hB)
  have hif (t : ℝ≥0) : Integrable f ((Kernel.comp Λ (K t)) x) := by
    let := hsem.1 t
    exact (integrable_const B).mono' hf.aestronglyMeasurable (Filter.Eventually.of_forall hB)
  have hiG (t : ℝ≥0) : Integrable G ((Kernel.comp Λ (K t)) x) := by
    let := hsem.1 t
    exact (integrable_const C).mono' hG.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  have heF : (∫ p, f p ∂(Kernel.comp Λ (K T)) x) = ∫ z, F z ∂K T x := by
    let := hsem.1 T
    exact Kernel.integral_comp (hif T)
  have heG (t : ℝ≥0) : (∫ p, G p ∂(Kernel.comp Λ (K t)) x) =
      ∫ z, D z / ψ z ∂K t x := by
    let := hsem.1 t
    rw [Kernel.integral_comp (hiG t)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hpoint z).symm)
  -- Transport the continuous upper time integrand to the occupation measure.
  let H : ℝ → ℝ := fun s => ∫ z, D z / ψ z ∂K s.toNNReal x
  have hH : Continuous H := hcont
  let X : C(ℝ≥0, ℝ) := ⟨fun t => (t : ℝ), NNReal.continuous_coe⟩
  obtain ⟨hti, _, htransport⟩ :=
    FeynmanKacRegularityAux.time_integral_real_formula H hH X T
  have ht (u : Iic T) : H (u.1 : ℝ) =
      ∫ p, G p ∂(Kernel.comp Λ (K u.1)) x := by
    simpa only [H, Real.toNNReal_coe] using (heG u.1).symm
  refine ⟨hif T, hiF, fun u => hiG u.1, ?_, ?_⟩
  · simpa only [X, ContinuousMap.coe_mk, ht] using hti
  · rw [heF]
    change (∫ z, F z ∂K T x) - F x = _
    rw [hd T]
    change (∫ s : ℝ in 0..(T : ℝ), H s) = _
    have htransport' : (∫ u : Iic T, H (u.1 : ℝ) ∂occupationTimeMeasure T) =
        ∫ s : ℝ in 0..(T : ℝ), H s := by
      simpa only [X, ContinuousMap.coe_mk, H, Real.toNNReal_coe] using htransport
    rw [← htransport']
    exact integral_congr_ae (Filter.Eventually.of_forall ht)

open Classical in
/-- The upper composition for the normalized link from `toda_normalized_row_link_compact_test` satisfies `toda_doob_dynkin_of_endpoint_law`. -/
theorem toda_row_link_actual_upper_forward (n : ℕ)
    (ψU : TodaState (n + 1) → ℝ)
    (hs : ContDiff ℝ ∞ ψU) (hψU : ∀ x, whittaker_value (n + 1) x (ψU x))
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (K : ℝ≥0 → Kernel (TodaState (n + 1)) (TodaState (n + 1)))
    (hsem : is_conservative_transition_semigroup (n + 1) K)
    (hK : ∀ (t : ℝ≥0) (x : TodaState (n + 1)), K t x =
      Measure.map (fun w : InputPaths (n + 1) => fun i => x i + w i t)
        ((brownianInputLaw (n + 1) W).withDensity (fun w => ENNReal.ofReal
          (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin (n + 1),
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal)))) *
            ψU (fun i => x i + w i t) / ψU x)))) :
    let ψL := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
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
    ∃ Λ : Kernel U (U × V), IsMarkovKernel Λ ∧
      (∀ x, Λ x = ((volume : Measure V).withDensity (fun y => ENNReal.ofReal
        (Real.exp (-∑ i : Fin (n + 1),
          (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψL y / ψU x))).map
            (fun y => (x, y))) ∧
      ∀ (f : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        ∀ (T : ℝ≥0) (x : U),
          Integrable f ((Kernel.comp Λ (K T)) x) ∧ Integrable f (Λ x) ∧
          (∀ u : Iic T, Integrable (G f) ((Kernel.comp Λ (K u.1)) x)) ∧
          Integrable (fun u : Iic T => ∫ y, G f y ∂(Kernel.comp Λ (K u.1)) x)
            (occupationTimeMeasure T) ∧
          (∫ y, f y ∂(Kernel.comp Λ (K T)) x) - (∫ y, f y ∂Λ x) =
            ∫ u : Iic T, ∫ y, G f y ∂(Kernel.comp Λ (K u.1)) x ∂occupationTimeMeasure T := by
  classical
  intro ψL U V X Y b d γ G
  -- Use the accepted lower ground state and normalized link at these witnesses.
  obtain ⟨hψL, hval, _⟩ := Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh n)
  obtain ⟨Λ, hΛ, hfiber, _, hlink⟩ := toda_normalized_row_link_compact_test n ψU ψL hψU hval
  refine ⟨Λ, hΛ, hfiber, ?_⟩
  intro f hf hfc T x
  let := hΛ
  -- The linked test is compact smooth, and its generator is the linked joint generator.
  obtain ⟨hF, hFc, hgen⟩ := hlink f hf hfc
  have hGc : Continuous (G f) :=
    toda_row_lift_generator_expression_continuous n ψL hψL (fun y => (hval y).2.1) f hf
  obtain ⟨B, C, hB, hC⟩ :=
    toda_row_lift_generator_expression_bounds n ψL hψL (fun y => (hval y).2.1) f hf hfc
  -- Transfer the upper Dynkin identity through this literal link.
  exact toda_row_link_upper_forward (n + 1) ψU hs hψU W hW K hsem hK Λ
    f (G f) hf.continuous hGc B C hB hC hF hFc (fun z => (hgen z).2.2.2.2.2.2) T x

open Classical in
/-- The two forward identities for the joint kernel of
`exists_finite_start_toda_row_lift_joint_dynkin`, the Doob kernel of
`exists_smooth_whittaker_doob_semigroup`, and the normalized link of
`toda_normalized_row_link_compact_test`. -/
theorem exists_toda_row_link_two_forward_identities (n : ℕ)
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
            ∫ u : Iic T, ∫ y, G f y ∂(Kernel.comp Λ (K u.1)) x ∂occupationTimeMeasure T) := by
  classical
  intro ψL P U V X Y b d γ G F S R M J
  -- Choose the actual upper Whittaker function and its conservative Doob semigroup.
  obtain ⟨ψU, hs, hψU, hu⟩ := exists_smooth_whittaker_doob_semigroup (n + 1)
  obtain ⟨_, K, hsem, hK⟩ := hu W hW
  -- The two existence statements select the same link because their densities coincide.
  obtain ⟨Λ, hΛ, hfiber, hfirst⟩ := toda_row_link_joint_first_forward n ψU hψU W hW
  obtain ⟨Λ', _, hfiber', hsecond⟩ := toda_row_link_actual_upper_forward n ψU hs hψU W hW K hsem hK
  have heq : Λ' = Λ := by
    ext x s
    rw [hfiber' x, hfiber x]
  subst Λ'
  obtain ⟨hψL, hval, _⟩ := Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh n)
  obtain ⟨Λ', _, hfiber', hfst, hlink⟩ := toda_normalized_row_link_compact_test n ψU ψL hψU hval
  have heq : Λ' = Λ := by
    ext x s
    rw [hfiber' x, hfiber x]
  subst Λ'
  have hlinkcert (f : U × V → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
      ContDiff ℝ ∞ (fun z => ∫ p, f p ∂Λ z) ∧
        HasCompactSupport (fun z => ∫ p, f p ∂Λ z) ∧ ∀ z,
          Integrable f (Λ z) ∧ Integrable (G f) (Λ z) ∧
          toda_generator_value (n + 1) ψU (fun z => ∫ p, f p ∂Λ z) z
            (∫ p, G f p ∂Λ z) := by
    obtain ⟨hF, hFc, hc⟩ := hlink f hf hfc
    exact ⟨hF, hFc, fun z => ⟨(hc z).1, (hc z).2.1, (hc z).2.2.2.2.2.2⟩⟩
  -- Retain the actual joint kernel's endpoint law and probability certificates.
  obtain ⟨hP, hzero, hcomp, hmarg, _⟩ := Classical.choose_spec
    (exists_finite_start_toda_row_lift_joint_dynkin n W hW)
  refine ⟨ψU, hs, hψU, hψL, hval, K, hsem, hK, Λ, hΛ, hfiber, hfst, hlinkcert, hP, hzero, hcomp, hmarg, ?_, hfirst, hsecond⟩
  -- Both compositions begin with the normalized link.
  intro x
  change P 0 = Kernel.id at hzero
  rw [hzero, hsem.2.1, Kernel.id_comp, Kernel.comp_id]
  exact ⟨rfl, rfl⟩

end PathLaws.Polymer.OCY
