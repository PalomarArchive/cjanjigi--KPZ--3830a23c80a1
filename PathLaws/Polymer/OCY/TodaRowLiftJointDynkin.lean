module

public import PathLaws.Polymer.OCY.TodaRowLiftJointDynkinPath

@[expose] public section

open MeasureTheory

namespace PathLaws.Polymer.OCY

/-- Bounded Fubini transfer for the fixed-horizon marginal in
`toda_row_lift_fixed_horizon_marginal`. -/
theorem toda_row_lift_marginal_fubini {A Ω E : Type*}
    [MeasurableSpace A] [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] (ν : Measure A) (μ : Measure Ω)
    [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (X : A × Ω → E) (hX : Measurable X) (g : E → ℝ) (hg : Continuous g)
    (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) :
    (∀ a, Integrable (fun ω => g (X (a, ω))) μ) ∧
    Integrable (fun a => ∫ ω, g (X (a, ω)) ∂μ) ν ∧
    (∫ ω, ∫ a, g (X (a, ω)) ∂ν ∂μ) =
      ∫ a, ∫ ω, g (X (a, ω)) ∂μ ∂ν := by
  -- The global bound supplies integrability on the product and its sections.
  have hmeas : StronglyMeasurable (fun p => g (X p)) :=
    (hg.measurable.comp hX).stronglyMeasurable
  have hi : Integrable (fun p => g (X p)) (ν.prod μ) :=
    Integrable.mono' (integrable_const C) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => hC (X p))
  have hsection (a : A) : Integrable (fun ω => g (X (a, ω))) μ :=
    Integrable.mono' (integrable_const C)
      ((hg.measurable.comp (hX.comp (measurable_const.prodMk measurable_id))).stronglyMeasurable.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => hC (X (a, ω)))
  -- Fubini gives both integrability of the time marginal and the exchanged integral.
  exact ⟨hsection, hi.integral_prod_left, (integral_integral_swap hi).symm⟩

/-- Transfer the bounded fixed-horizon path integral to the marginal measures
from `toda_row_lift_fixed_horizon_marginal`. -/
theorem toda_row_lift_marginal_integral {A Ω E : Type*}
    [MeasurableSpace A] [MeasurableSpace Ω] [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] (ν : Measure A) (μ : Measure Ω)
    [IsFiniteMeasure ν] [IsFiniteMeasure μ]
    (X : A × Ω → E) (hX : Measurable X) (g : E → ℝ) (hg : Continuous g)
    (C : ℝ) (hC : ∀ x, ‖g x‖ ≤ C) (P : A → Measure E)
    (hP : ∀ a, Measure.map (fun ω => X (a, ω)) μ = P a) :
    (∀ a, Integrable g (P a)) ∧
    Integrable (fun a => ∫ x, g x ∂P a) ν ∧
    (∫ ω, ∫ a, g (X (a, ω)) ∂ν ∂μ) =
      ∫ a, ∫ x, g x ∂P a ∂ν := by
  -- The path-space sections and their integral are bounded and integrable.
  obtain ⟨hs, ht, hf⟩ := toda_row_lift_marginal_fubini ν μ X hX g hg C hC
  have hx (a : A) : Measurable (fun ω => X (a, ω)) :=
    hX.comp (measurable_const.prodMk measurable_id)
  have hm (a : A) : Integrable g (P a) := by
    rw [← hP a]
    exact (integrable_map_measure hg.measurable.stronglyMeasurable.aestronglyMeasurable
      (hx a).aemeasurable).2 (hs a)
  -- Push each section forward, then apply the product-measure Fubini identity.
  have he (a : A) : (∫ x, g x ∂P a) = ∫ ω, g (X (a, ω)) ∂μ := by
    rw [← hP a]
    exact integral_map_of_stronglyMeasurable (hx a) hg.measurable.stronglyMeasurable
  refine ⟨hm, ?_, ?_⟩
  · simpa only [he] using ht
  · simpa only [he] using hf


open ProbabilityTheory Set
open scoped NNReal ContDiff
open RowLiftAux

open Classical in
/-- The weak joint forward identity for the transition witness in
`toda_row_lift_fixed_horizon_marginal`, with the full mixed generator from
`toda_row_lift_fixed_horizon_path_identity`. -/
theorem toda_row_lift_joint_semigroup_dynkin (n : ℕ)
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
    let R := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)))) *
        ψ (fun i => y i + v i t) / ψ y
    let M := fun t (z : U × V) =>
      ((brownianInputLaw n W).withDensity (fun v => ENNReal.ofReal (R t z.2 v))).prod W.toMeasure
    let X := fun (t : ℝ≥0) (z : U × V) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      (⟨fun u => (F t z.1 (S t z.2 a.1) (scalarArc 0 t a.2) u,
          fun i => S t z.2 a.1 u i),
        (toda_row_lift_joint_path_continuous n t).comp
          ((continuous_const : Continuous (fun _ : Iic t => (z, a))).prodMk continuous_id)⟩ :
        C(Iic t, U × V))
    ∃ P : ℝ≥0 → Kernel (U × V) (U × V),
      (∀ t, IsMarkovKernel (P t)) ∧ P 0 = Kernel.id ∧
      (∀ s q, P (s + q) = Kernel.comp (P q) (P s)) ∧
      (∀ (T : ℝ≥0) (z : U × V) (u : Iic T),
        (M T z).map (fun a => X T z a u) = P u.1 z) ∧
      ∀ (f : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        let Dx := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
        let Dy := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
        let b := fun (p : U × V) (i : Fin (n + 1)) => Real.exp (p.1 i.succ - p.2 i)
        let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
        let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
        let G := fun p : U × V =>
          (1 / 2 : ℝ) * ((∑ j, fderiv ℝ (fun q => fderiv ℝ f q (Dx j)) p (Dx j)) +
            ∑ i, fderiv ℝ (fun q => fderiv ℝ f q (Dy i)) p (Dy i)) +
          (∑ i, fderiv ℝ (fun q => fderiv ℝ f q (Dx i.castSucc)) p (Dy i)) +
          (∑ j, d p j * fderiv ℝ f p (Dx j)) +
          ∑ i, γ p.2 i * (fderiv ℝ f p (Dy i) + fderiv ℝ f p (Dx i.castSucc))
        ∀ (T : ℝ≥0) (z : U × V),
          Integrable f (P T z) ∧
          (∀ u : Iic T, Integrable G (P u.1 z)) ∧
          Integrable (fun u : Iic T => ∫ x, G x ∂P u.1 z) (occupationTimeMeasure T) ∧
          (∫ x, f x ∂P T z) - f z =
            ∫ u : Iic T, ∫ x, G x ∂P u.1 z ∂occupationTimeMeasure T := by
  classical
  intro ψ U V F S R M X
  -- Use the very transition and endpoint law furnished by the accepted marginal.
  obtain ⟨P, hP, hzero, hcomp, hmarg⟩ := toda_row_lift_fixed_horizon_marginal n W hW
  refine ⟨P, hP, hzero, hcomp, hmarg, ?_⟩
  intro f hf hfc Dx Dy b d γ G T z
  -- At time zero the identity kernel and zero occupation measure settle the formula.
  by_cases hT : T = 0
  · subst T
    have hu (u : Iic (0 : ℝ≥0)) : u.1 = 0 := le_antisymm u.2 zero_le
    simp only [hu, hzero, Kernel.id_apply, OccupationExponential.occupationTimeMeasure_zero,
      integrable_zero_measure, integral_zero_measure, integral_dirac, sub_self, true_and]
    exact ⟨integrable_dirac (by simp), fun _ => integrable_dirac (by simp), trivial⟩
  -- Continuity and global bounds hold for the full generator and compact test.
  obtain ⟨hψ, hval, _⟩ := Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh n)
  have hGc : Continuous G :=
    toda_row_lift_generator_expression_continuous n ψ hψ (fun y => (hval y).2.1) f hf
  obtain ⟨B, C, hB, hC⟩ :=
    toda_row_lift_generator_expression_bounds n ψ hψ (fun y => (hval y).2.1) f hf hfc
  have hX : Continuous (fun p : Iic T × (InputPaths n × C(ℝ≥0, ℝ)) => X T z p.2 p.1) := by
    exact (toda_row_lift_joint_path_continuous n T).comp
      ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)
  have hx (u : Iic T) : Measurable (fun a => X T z a u) :=
    (hX.comp (continuous_const.prodMk continuous_id)).measurable
  -- The endpoint law makes the fixed-horizon driver measure a probability.
  have hprob : IsProbabilityMeasure (M T z) := by
    have hp : IsProbabilityMeasure ((M T z).map (fun a => X T z a ⟨T, le_rfl⟩)) := by
      rw [hmarg T z ⟨T, le_rfl⟩]
      infer_instance
    exact Measure.isProbabilityMeasure_of_map (hx ⟨T, le_rfl⟩).aemeasurable
  let _ := hprob
  -- Push the time sections to the same transition kernels and apply Fubini.
  obtain ⟨hGi, hGt, hFub⟩ := toda_row_lift_marginal_integral
    (occupationTimeMeasure T) (M T z) (fun p => X T z p.2 p.1) hX.measurable G hGc C hC
    (fun u => P u.1 z) (hmarg T z)
  have hfpath (u : Iic T) : Integrable (fun a => f (X T z a u)) (M T z) :=
    Integrable.mono' (integrable_const B) ((hf.continuous.measurable.comp (hx u)).stronglyMeasurable.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun a => hB (X T z a u))
  have hfi : Integrable f (P T z) := by
    rw [← hmarg T z ⟨T, le_rfl⟩]
    exact (integrable_map_measure hf.continuous.measurable.stronglyMeasurable.aestronglyMeasurable
      (hx ⟨T, le_rfl⟩).aemeasurable).2 (hfpath ⟨T, le_rfl⟩)
  have hmap (u : Iic T) : (∫ a, f (X T z a u) ∂M T z) = ∫ x, f x ∂P u.1 z := by
    rw [← hmarg T z u]
    exact (integral_map_of_stronglyMeasurable (hx u) hf.continuous.measurable.stronglyMeasurable).symm
  have hstart : (∫ a, f (X T z a ⟨0, (show (0 : ℝ≥0) ≤ T from zero_le)⟩) ∂M T z) = f z := by
    rw [hmap, hzero, Kernel.id_apply, integral_dirac]
  -- The path residual identity becomes the desired weak forward equation.
  have hpath := toda_row_lift_fixed_horizon_path_identity n W hW T z f hf hfc
  have htime : Integrable (fun a => ∫ u, G (X T z a u) ∂occupationTimeMeasure T) (M T z) := by
    have hi : Integrable (fun p : Iic T × (InputPaths n × C(ℝ≥0, ℝ)) => G (X T z p.2 p.1))
        ((occupationTimeMeasure T).prod (M T z)) :=
      Integrable.mono' (integrable_const C) ((hGc.measurable.comp hX.measurable).stronglyMeasurable.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun p => hC (X T z p.2 p.1))
    exact hi.integral_prod_right
  have he : (∫ a, (f (X T z a ⟨T, le_rfl⟩) - f (X T z a ⟨0, (show (0 : ℝ≥0) ≤ T from zero_le)⟩) -
      ∫ u, G (X T z a u) ∂occupationTimeMeasure T) ∂M T z) = 0 := hpath.2.2
  have he1 := integral_sub' ((hfpath ⟨T, le_rfl⟩).sub (hfpath ⟨0, (show (0 : ℝ≥0) ≤ T from zero_le)⟩)) htime
  have he2 := integral_sub' (hfpath ⟨T, le_rfl⟩) (hfpath ⟨0, (show (0 : ℝ≥0) ≤ T from zero_le)⟩)
  simp only [Pi.sub_apply] at he1 he2
  rw [he1, he2, hmap, hstart, hFub] at he
  exact ⟨hfi, hGi, hGt, sub_eq_zero.mp he⟩


open Classical in
/-- On a bounded time slab, the moving endpoint in
`toda_row_lift_joint_path_prefix_apply` is jointly continuous in time, start,
and driver. -/
theorem toda_row_lift_endpoint_slab_continuous (n : ℕ) (H : ℝ≥0) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let S := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let F := Classical.choose (exists_toda_row_lift_path n)
    Continuous (fun p : {q : ℝ≥0 × ((U × V) × Ω) // q.1 ≤ H} =>
      (F p.1.1 p.1.2.1.1 (S p.1.1 p.1.2.1.2 p.1.2.2.1)
          (scalarArc 0 p.1.1 p.1.2.2.2) ⟨p.1.1, le_rfl⟩,
        fun i => S p.1.1 p.1.2.1.2 p.1.2.2.1 ⟨p.1.1, le_rfl⟩ i)) := by
  classical
  intro U V Ω S F
  -- Evaluate the fixed-horizon lift at the time coordinate of the slab.
  let E := fun p : {q : ℝ≥0 × ((U × V) × Ω) // q.1 ≤ H} =>
    (F H p.1.2.1.1 (S H p.1.2.1.2 p.1.2.2.1)
        (scalarArc 0 H p.1.2.2.2) ⟨p.1.1, p.2⟩,
      fun i => S H p.1.2.1.2 p.1.2.2.1 ⟨p.1.1, p.2⟩ i)
  have hE : Continuous E := by
    exact (toda_row_lift_joint_path_continuous n H).comp
      ((continuous_subtype_val.snd).prodMk (continuous_subtype_val.fst.subtype_mk _))
  -- Prefix consistency identifies it with the moving-horizon endpoint.
  have heq : E = (fun p : {q : ℝ≥0 × ((U × V) × Ω) // q.1 ≤ H} =>
      (F p.1.1 p.1.2.1.1 (S p.1.1 p.1.2.1.2 p.1.2.2.1)
          (scalarArc 0 p.1.1 p.1.2.2.2) ⟨p.1.1, le_rfl⟩,
        fun i => S p.1.1 p.1.2.1.2 p.1.2.2.1 ⟨p.1.1, le_rfl⟩ i)) := by
    funext p
    rcases p with ⟨⟨t, z, a⟩, ht⟩
    obtain ⟨q, rfl⟩ : ∃ q : ℝ≥0, H = t + q :=
      ⟨H - t, (add_tsub_cancel_of_le ht).symm⟩
    exact toda_row_lift_joint_path_prefix_apply n t q z a ⟨t, le_rfl⟩
  rw [← heq]
  exact hE


open Classical in
/-- The moving endpoint of `toda_row_lift_joint_path_prefix_apply` is jointly
measurable in time, start and the fixed driver. -/
theorem toda_row_lift_endpoint_joint_measurable (n : ℕ) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let S := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let F := Classical.choose (exists_toda_row_lift_path n)
    Measurable (fun p : ℝ≥0 × ((U × V) × Ω) =>
      (F p.1 p.2.1.1 (S p.1 p.2.1.2 p.2.2.1)
          (scalarArc 0 p.1 p.2.2.2) ⟨p.1, le_rfl⟩,
        fun i => S p.1 p.2.1.2 p.2.2.1 ⟨p.1, le_rfl⟩ i)) := by
  classical
  intro U V Ω S F
  let E := fun p : ℝ≥0 × ((U × V) × Ω) =>
    (F p.1 p.2.1.1 (S p.1 p.2.1.2 p.2.2.1)
        (scalarArc 0 p.1 p.2.2.2) ⟨p.1, le_rfl⟩,
      fun i => S p.1 p.2.1.2 p.2.2.1 ⟨p.1, le_rfl⟩ i)
  let A : ℕ → Set (ℝ≥0 × ((U × V) × Ω)) := fun k => {p | p.1 ≤ k}
  -- Each slab is measurable and the endpoint is continuous on that slab.
  have hA (k : ℕ) : MeasurableSet (A k) := measurableSet_le measurable_fst measurable_const
  have hE (k : ℕ) : Measurable (fun p : A k => E p.1) :=
    (toda_row_lift_endpoint_slab_continuous n k).measurable
  -- The integer slabs cover all finite nonnegative times.
  have hcover : ⋃ k, A k = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨k, hk⟩ := exists_nat_ge p.1
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  have hagree : ∀ (i j : ℕ) (p : ℝ≥0 × ((U × V) × Ω))
      (hi : p ∈ A i) (hj : p ∈ A j), E (⟨p, hi⟩ : A i).1 = E (⟨p, hj⟩ : A j).1 := by
    intros
    rfl
  have hm := measurable_liftCover A hA (fun k p => E (p : ℝ≥0 × ((U × V) × Ω))) hE hagree hcover
  have heq : Set.liftCover A (fun k p => E (p : ℝ≥0 × ((U × V) × Ω))) hagree hcover = E := by
    funext p
    obtain ⟨k, hk⟩ := exists_nat_ge p.1
    exact Set.liftCover_of_mem (S := A) (i := k) hk
  rw [heq] at hm
  exact hm


open Classical in
/-- Integrating the endpoint of `toda_row_lift_endpoint_joint_measurable`
against the normalized density of `exists_finite_start_toda_row_lift_stopped_mesh`
preserves joint measurability in time and start. -/
theorem toda_row_lift_endpoint_expectation_joint_measurable (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (g : TodaState (n + 1) × TodaState n → ℝ) (hg : Continuous g) :
    let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let U := TodaState (n + 1)
    let V := TodaState n
    let Ω := InputPaths n × C(ℝ≥0, ℝ)
    let S := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let F := Classical.choose (exists_toda_row_lift_path n)
    let R := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)))) *
        ψ (fun i => y i + v i t) / ψ y
    let M := fun t (z : U × V) =>
      ((brownianInputLaw n W).withDensity (fun v => ENNReal.ofReal (R t z.2 v))).prod W.toMeasure
    let E := fun (t : ℝ≥0) (z : U × V) (a : Ω) =>
      (F t z.1 (S t z.2 a.1) (scalarArc 0 t a.2) ⟨t, le_rfl⟩,
        fun i => S t z.2 a.1 ⟨t, le_rfl⟩ i)
    Measurable (fun p : ℝ≥0 × (U × V) => ∫ a, g (E p.1 p.2 a) ∂M p.1 p.2) := by
  classical
  intro ψ U V Ω S F R M E
  obtain ⟨_, hψ, hdata⟩ := Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh n)
  have hcert := (hdata W hW).1
  let ν : Measure Ω := (brownianInputLaw n W).prod W.toMeasure
  -- The endpoint and normalized density are jointly measurable on one driver space.
  have hE : Measurable (fun q : (ℝ≥0 × (U × V)) × Ω => E q.1.1 q.1.2 q.2) := by
    exact (toda_row_lift_endpoint_joint_measurable n).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hR : Measurable (fun q : (ℝ≥0 × (U × V)) × Ω => R q.1.1 q.1.2.2 q.2.1) := by
    exact ((toda_row_lift_density_joint_continuous n ψ hψ).comp
      ((continuous_fst.snd.snd).prodMk (continuous_fst.fst.prodMk continuous_snd.fst))).measurable
  have hweighted : StronglyMeasurable (fun q : (ℝ≥0 × (U × V)) × Ω =>
      R q.1.1 q.1.2.2 q.2.1 * g (E q.1.1 q.1.2 q.2)) :=
    (hR.mul (hg.measurable.comp hE)).stronglyMeasurable
  have hint : Measurable (fun p : ℝ≥0 × (U × V) =>
      ∫ a, R p.1 p.2.2 a.1 * g (E p.1 p.2 a) ∂ν) :=
    hweighted.integral_prod_right'.measurable
  -- Rewrite each density-weighted integral as the integral under the actual law.
  have heq (p : ℝ≥0 × (U × V)) :
      (∫ a, g (E p.1 p.2 a) ∂M p.1 p.2) =
        ∫ a, R p.1 p.2.2 a.1 * g (E p.1 p.2 a) ∂ν := by
    have hR₀ : Measurable (R p.1 p.2.2) := by
      exact ((toda_row_lift_density_joint_continuous n ψ hψ).comp
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))).measurable
    have hM : M p.1 p.2 = ν.withDensity (fun a => ENNReal.ofReal (R p.1 p.2.2 a.1)) :=
      prod_withDensity_left hR₀.ennreal_ofReal
    have hpos (a : Ω) : 0 ≤ R p.1 p.2.2 a.1 := (hcert p.2.2 p.1).2.1 a.1 |>.le
    have hm : Measurable (fun a : Ω => R p.1 p.2.2 a.1) := hR₀.comp measurable_fst
    rw [hM, integral_withDensity_eq_integral_toReal_smul
      hm.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [] with a
    rw [ENNReal.toReal_ofReal (hpos a), smul_eq_mul]
  simpa only [heq] using hint


open Classical in
/-- The jointly measurable weak forward identity for the transition witness in
`toda_row_lift_fixed_horizon_marginal`, with the full mixed generator from
`toda_row_lift_fixed_horizon_path_identity`. -/
theorem exists_finite_start_toda_row_lift_joint_dynkin (n : ℕ)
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
    let R := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
      Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
        Real.exp ((y i.succ + v i.succ r.toNNReal) -
          (y i.castSucc + v i.castSucc r.toNNReal)))) *
        ψ (fun i => y i + v i t) / ψ y
    let M := fun t (z : U × V) =>
      ((brownianInputLaw n W).withDensity (fun v => ENNReal.ofReal (R t z.2 v))).prod W.toMeasure
    let X := fun (t : ℝ≥0) (z : U × V) (a : InputPaths n × C(ℝ≥0, ℝ)) =>
      (⟨fun u => (F t z.1 (S t z.2 a.1) (scalarArc 0 t a.2) u,
          fun i => S t z.2 a.1 u i),
        (toda_row_lift_joint_path_continuous n t).comp
          ((continuous_const : Continuous (fun _ : Iic t => (z, a))).prodMk continuous_id)⟩ :
        C(Iic t, U × V))
    ∃ P : ℝ≥0 → Kernel (U × V) (U × V),
      (∀ t, IsMarkovKernel (P t)) ∧ P 0 = Kernel.id ∧
      (∀ s q, P (s + q) = Kernel.comp (P q) (P s)) ∧
      (∀ (T : ℝ≥0) (z : U × V) (u : Iic T),
        (M T z).map (fun a => X T z a u) = P u.1 z) ∧
      ∀ (f : U × V → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
        let Dx := fun j : Fin (n + 2) => ((Pi.single j 1 : U), (0 : V))
        let Dy := fun i : Fin (n + 1) => ((0 : U), (Pi.single i 1 : V))
        let b := fun (p : U × V) (i : Fin (n + 1)) => Real.exp (p.1 i.succ - p.2 i)
        let d : U × V → U := fun p => (Fin.snoc (b p) 0 : U) - Fin.cons 0 (b p)
        let γ := fun (y : V) (i : Fin (n + 1)) => fderiv ℝ ψ y (Pi.single i 1) / ψ y
        let G := fun p : U × V =>
          (1 / 2 : ℝ) * ((∑ j, fderiv ℝ (fun q => fderiv ℝ f q (Dx j)) p (Dx j)) +
            ∑ i, fderiv ℝ (fun q => fderiv ℝ f q (Dy i)) p (Dy i)) +
          (∑ i, fderiv ℝ (fun q => fderiv ℝ f q (Dx i.castSucc)) p (Dy i)) +
          (∑ j, d p j * fderiv ℝ f p (Dx j)) +
          ∑ i, γ p.2 i * (fderiv ℝ f p (Dy i) + fderiv ℝ f p (Dx i.castSucc))
        Measurable (fun p : ℝ≥0 × (U × V) => ∫ x, G x ∂P p.1 p.2) ∧
        ∀ (T : ℝ≥0) (z : U × V),
          Integrable f (P T z) ∧
          (∀ u : Iic T, Integrable G (P u.1 z)) ∧
          Integrable (fun u : Iic T => ∫ x, G x ∂P u.1 z) (occupationTimeMeasure T) ∧
          (∫ x, f x ∂P T z) - f z =
            ∫ u : Iic T, ∫ x, G x ∂P u.1 z ∂occupationTimeMeasure T := by
  classical
  intro ψ U V F S R M X
  -- Retain the same semigroup, marginal law, and forward identity.
  obtain ⟨P, hP, hzero, hcomp, hmarg, hforward⟩ :=
    toda_row_lift_joint_semigroup_dynkin n W hW
  refine ⟨P, hP, hzero, hcomp, hmarg, ?_⟩
  intro f hf hfc Dx Dy b d γ G
  refine ⟨?_, hforward f hf hfc⟩
  -- The generator is continuous, so its density-weighted endpoint expectation
  -- is jointly measurable on the fixed driver space.
  obtain ⟨hψ, hval, _⟩ := Classical.choose_spec (exists_finite_start_toda_row_lift_stopped_mesh n)
  have hGc : Continuous G :=
    toda_row_lift_generator_expression_continuous n ψ hψ (fun y => (hval y).2.1) f hf
  have hjoint := toda_row_lift_endpoint_expectation_joint_measurable n W hW G hGc
  -- Push the endpoint law to the same transition kernel at every time and start.
  have heq (p : ℝ≥0 × (U × V)) :
      (∫ a, G (X p.1 p.2 a ⟨p.1, le_rfl⟩) ∂M p.1 p.2) = ∫ x, G x ∂P p.1 p.2 := by
    have hx : Measurable (fun a => X p.1 p.2 a ⟨p.1, le_rfl⟩) := by
      apply Continuous.measurable
      exact (toda_row_lift_joint_path_continuous n p.1).comp
        ((continuous_const.prodMk continuous_id).prodMk continuous_const)
    rw [← hmarg p.1 p.2 ⟨p.1, le_rfl⟩]
    exact (integral_map_of_stronglyMeasurable hx hGc.measurable.stronglyMeasurable).symm
  change Measurable (fun p : ℝ≥0 × (U × V) =>
    ∫ a, G (X p.1 p.2 a ⟨p.1, le_rfl⟩) ∂M p.1 p.2) at hjoint
  simpa only [heq] using hjoint

end PathLaws.Polymer.OCY
