module

public import PathLaws.Brownian.TwoSided
public import PathLaws.Brownian.VectorFiltration
public import PathLaws.Independence.MeasurePreserving
public import PathLaws.Frozen.KH.StochasticForwardWindow.ForwardBrownianFiltration
public import PathLaws.Frozen.KH.StochasticForwardWindow.BrownianExponential
public import PathLaws.StochasticIntegral.Ito
public import PathLaws.StochasticIntegral.ExplicitDensityAux

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology

namespace PathLaws.StochasticIntegral

/-- Independent two-sided Brownian paths, reanchored at a deterministic starting
point, give a standard vector Brownian motion in their forward natural
filtration. This is the forward-window construction in H, Lemma Yrep, KH-E37. -/
theorem forwardWindow_brownian
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : ι → Ω → C(ℝ, ℝ)) (hBmeas : ∀ i, Measurable (B i))
    (hB : ∀ i, IsTwoSidedBrownianReal (B i) P)
    (hindep : iIndepFun B P) (x : ℝ) (T : ℝ≥0) :
    IsBrownianVectorOn (forwardBrownianFiltration B x hBmeas) 1 T
      (fun u ω => forwardBrownianVector B x u.1 ω) P := by
  -- Reanchor and retain only nonnegative times before constructing any filtration.
  let e : C(ℝ≥0, ℝ) := ⟨fun u => (u : ℝ), continuous_subtype_val⟩
  let R : C(ℝ, ℝ) → C(ℝ≥0, ℝ) := fun w => (reanchorPath x w).comp e
  have hR : Measurable R :=
    ((ContinuousMap.continuous_precomp (Z := ℝ) e).comp
      (continuous_reanchorPath_provider x)).measurable
  let X : ι → Ω → C(ℝ≥0, ℝ) := fun i ω => R (B i ω)
  have hmX i : Measurable (X i) := hR.comp (hBmeas i)
  have hX i : IsBrownianReal (fun u ω => X i ω u) P :=
    ((hB i).reanchor_provider x).1.1
  let W : ι → ProbabilityMeasure C(ℝ≥0, ℝ) := fun i => ⟨P.map (X i), inferInstance⟩
  have hW i : IsBrownianReal (fun u w => w u) (W i).toMeasure := by
    refine ⟨⟨fun I => ?_⟩, Eventually.of_forall fun w => w.continuous⟩
    have hm : Measurable (fun w : C(ℝ≥0, ℝ) => I.restrict (fun u => w u)) :=
      Measurable.of_eval fun u => ContinuousMap.measurable_eval (u : ℝ≥0)
    refine ⟨hm.aemeasurable, ?_⟩
    change (P.map (X i)).map _ = _
    rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable (hmX i).aemeasurable]
    exact ((hX i).toIsPreBrownianReal.hasLaw I).map_eq
  -- Independence identifies the joint path law with the canonical product law.
  have hjoint : MeasurePreserving (fun ω i => X i ω) P
      (Measure.pi fun i => (W i).toMeasure) :=
    ⟨Measurable.of_eval hmX,
      (hindep.comp (fun _ => R) (fun _ => hR)).map_fun_eq_pi_map
        (fun i => (hmX i).aemeasurable)⟩
  have hcanonical := isBrownianVectorOn_pi_provider W hW T
  have hfiltration u :
      (brownianVectorNaturalFiltration (ι := ι) u).comap (fun ω i => X i ω) =
        forwardBrownianFiltration B x hBmeas u := by
    change (⨆ (v : ℝ≥0) (_ : v ≤ u),
      MeasurableSpace.comap (brownianVectorEval (ι := ι) v) _).comap _ = _
    simp only [MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    rfl
  -- Pull back all Brownian fields, including independence from the entire past.
  refine ⟨inferInstance, hcanonical.posSemidef,
    hjoint.quasiMeasurePreserving.ae hcanonical.zero, ?_,
    hjoint.quasiMeasurePreserving.ae hcanonical.continuous, ?_, ?_⟩
  · intro u
    rw [← hfiltration u.1]
    exact (hcanonical.adapted u).comp (Measurable.of_comap_le le_rfl)
  · intro s t hst
    exact (hcanonical.hasLaw_sub s t hst).comp hjoint.hasLaw
  · intro s t hst
    have hm : Measurable (fun w : ι → C(ℝ≥0, ℝ) =>
        brownianVectorEval t.1 w - brownianVectorEval s.1 w) :=
      ((hcanonical.adapted t).mono (brownianVectorNaturalFiltration.le _) le_rfl).sub
        ((hcanonical.adapted s).mono (brownianVectorNaturalFiltration.le _) le_rfl)
    have hi := indep_comap_measurePreserving hm.comap_le
      (brownianVectorNaturalFiltration.le s.1) hjoint (hcanonical.indep_past s t hst)
    rw [MeasurableSpace.comap_comp, hfiltration s.1] at hi
    exact hi

/-- The Gaussian moment calculation for the exponential factor in H, Lemma
Yrep. The variance rate is one and the time belongs to the actual horizon. -/
theorem brownianExponential_second_moment
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ 1 T B P) (i : ι) (c γ : ℝ) (u : Iic T) :
    Integrable (fun ω => (brownianExponential B i c γ u ω) ^ 2) P ∧
      (∫ ω, (brownianExponential B i c γ u ω) ^ 2 ∂P) =
        Real.exp ((2 * c + 2 * γ ^ 2) * (u.1 : ℝ)) := by
  have hlaw := hB.hasLaw_coordinate u i
  have hi := hlaw.integrable_comp (integrable_exp_mul_gaussianReal (2 * γ))
  have he (ω : Ω) : (brownianExponential B i c γ u ω) ^ 2 =
      Real.exp (2 * c * (u.1 : ℝ)) * Real.exp ((2 * γ) * B u ω i) := by
    rw [brownianExponential, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  simp_rw [he]
  refine ⟨hi.const_mul _, ?_⟩
  have hmgf := mgf_gaussianReal hlaw (2 * γ)
  change (∫ ω, Real.exp ((2 * γ) * B u ω i) ∂P) =
    Real.exp (0 * (2 * γ) + (u.1 : ℝ) * (2 * γ) ^ 2 / 2) at hmgf
  rw [integral_const_mul, hmgf, ← Real.exp_add]
  congr 1
  ring

private theorem exponential_adapted
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ 1 T B P) (i : ι) (c γ : ℝ) (u : Iic T) :
    Measurable[ℱ u.1] (brownianExponential B i c γ u) :=
  (measurable_const.add (measurable_const.mul
    ((EuclideanSpace.proj (𝕜 := ℝ) i).measurable.comp (hB.adapted u)))).exp

private theorem exponential_continuous
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ 1 T B P) (i : ι) (c γ : ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun u : Iic T => brownianExponential B i c γ u ω) := by
  filter_upwards [hB.continuous] with ω hω
  exact Real.continuous_exp.comp
    ((continuous_const.mul (NNReal.continuous_coe.comp continuous_subtype_val)).add
      (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hω)))

/-- Gaussian moments give the product-time L² bound needed for the exponential
Itô integral in H, Lemma Yrep, including zero-length horizons. -/
theorem brownianExponential_integrable_sq
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ 1 T B P) (i : ι) (c γ : ℝ) :
    Integrable (fun z : ℝ≥0 × Ω => if hz : z.1 ≤ T then
      (brownianExponential B i c γ ⟨z.1, hz⟩ z.2) ^ 2 else 0)
      (timeProbabilityMeasure T P) := by
  have : IsProbabilityMeasure P := hB.probability
  let H := brownianExponential B i c γ
  let K : ℝ≥0 → Ω → ℝ := fun u ω => if hu : u ≤ T then H ⟨u, hu⟩ ω else 0
  have hKu (u : Iic T) : K u.1 = H u := by
    funext ω
    exact dite_eq_left u.2
  have hK : IsContinuousAdaptedOn ℱ T P K := by
    constructor
    · intro u
      rw [hKu]
      exact exponential_adapted hB i c γ u
    · simpa only [hKu] using exponential_continuous hB i c γ
  have hm : AEStronglyMeasurable (fun z : ℝ≥0 × Ω => (K z.1 z.2) ^ 2)
      (timeProbabilityMeasure T P) :=
    ((aestronglyMeasurable_predictable_of_continuous_adapted hK).mono
      (predictable_le_product ℱ)).pow 2
  let ν := Measure.map Real.toNNReal (volume.restrict (Icc (0 : ℝ) (T : ℝ)))
  have hsq : Integrable (fun z : ℝ≥0 × Ω => (K z.1 z.2) ^ 2) (ν.prod P) := by
    apply (integrable_prod_iff hm).mpr
    constructor
    · exact Eventually.of_forall fun u => by
        by_cases hu : u ≤ T
        · simpa only [K, dite_eq_left hu] using
            (brownianExponential_second_moment hB i c γ ⟨u, hu⟩).1
        · simp only [K, dite_eq_right hu, zero_pow (by decide : (2 : ℕ) ≠ 0)]
          exact integrable_zero _ _ _
    · apply Integrable.of_bound hm.norm.integral_prod_right'
        (Real.exp (|2 * c + 2 * γ ^ 2| * (T : ℝ)))
      exact Eventually.of_forall fun u => by
        by_cases hu : u ≤ T
        · simp only [K, H, dite_eq_left hu, Real.norm_eq_abs, abs_sq,
            (brownianExponential_second_moment hB i c γ ⟨u, hu⟩).2,
            abs_of_pos (Real.exp_pos _)]
          apply Real.exp_le_exp.mpr
          exact (mul_le_mul_of_nonneg_right (le_abs_self _) u.2).trans
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (abs_nonneg _))
        · simp only [K, dite_eq_right hu, zero_pow (by decide : (2 : ℕ) ≠ 0), norm_zero,
            integral_zero]
          exact (Real.exp_pos _).le
  change Integrable _ (ν.prod P)
  convert hsq using 1
  funext z
  dsimp only [K, H]
  split <;> simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)]

private theorem exponential_test {ι : Type*} [Fintype ι] [DecidableEq ι] (T : ℝ≥0) (i : ι) (c γ : ℝ)
    (u : Iic T) (z : EuclideanSpace ℝ ι) :
    let l := Complex.ofRealCLM.comp (γ • EuclideanSpace.proj (𝕜 := ℝ) i)
    let F := expLinearC12 T Complex.reCLM c l
    F.toFun (u.1 : ℝ) z = Real.exp (c * (u.1 : ℝ) + γ * z i) ∧
    (∀ k, F.gradient u z (EuclideanSpace.single k 1) =
      if k = i then γ * Real.exp (c * (u.1 : ℝ) + γ * z i) else 0) ∧
    F.generator 1 u z = (c + γ ^ 2 / 2) * Real.exp (c * (u.1 : ℝ) + γ * z i) := by
  dsimp only
  let l := Complex.ofRealCLM.comp (γ • EuclideanSpace.proj (𝕜 := ℝ) i)
  let F := expLinearC12 T Complex.reCLM c l
  have he : Complex.exp ((c * (u.1 : ℝ) : ℝ) + l z) =
      (Real.exp (c * (u.1 : ℝ) + γ * z i) : ℂ) := by
    simp only [l, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      smul_apply, PiLp.proj_apply, smul_eq_mul, ← Complex.ofReal_add,
      Complex.ofReal_exp]
  refine ⟨?_, ?_, ?_⟩
  · change (Complex.exp _).re = _
    rw [he, Complex.ofReal_re]
  · intro k
    rw [expLinearC12_gradient, he]
    simp [PiLp.single_apply, eq_comm, mul_comm, ← Complex.ofReal_mul,
      -Complex.ofReal_add, Complex.exp_ofReal_re]
  · have hh := congrArg Complex.re (complexExpLinearC12_generator c l
      (1 : Matrix ι ι ℝ) u z)
    simp only [ComplexC12Function.generator, complexExpLinearC12,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_zero,
      add_zero] at hh
    rw [hh, he]
    simp [l, Matrix.one_apply, PiLp.single_apply, eq_comm, mul_comm, ← Complex.ofReal_mul,
      -Complex.ofReal_add, Complex.exp_ofReal_re]
    ring

/-- The exponential factor in H, Lemma Yrep and equation Ydif satisfies its
Itô equation on one event for all ordered endpoints. Its Brownian integral
belongs to the closed L² domain and is also the local integral. -/
theorem exponential_integral
    {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι]
    {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {P : Measure Ω}
    {B : Iic T → Ω → EuclideanSpace ℝ ι}
    (hB : IsBrownianVectorOn ℱ 1 T B P) (i : ι) (c γ : ℝ) :
    ∃ (f : elementaryIntegralDomain ℱ T P) (I : Iic T → Ω → ℝ),
      (∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
        f.1 z = brownianExponential B i c γ ⟨z.1, hz⟩ z.2) ∧
      IsContinuousBrownianIntegral hB i f I ∧
      IsLocalBrownianIntegral hB i (brownianExponential B i c γ) I ∧
      ∀ᵐ ω ∂P,
        Integrable (fun v => brownianExponential B i c γ v ω) (occupationTimeMeasure T) ∧
        ∀ s u : Iic T, s ≤ u →
          Integrable (fun v => brownianExponential B i c γ v ω)
            ((occupationTimeMeasure T).restrict (Ioc s u)) ∧
          brownianExponential B i c γ u ω - brownianExponential B i c γ s ω =
            (c + γ ^ 2 / 2) *
              (∫ v in Ioc s u, brownianExponential B i c γ v ω ∂occupationTimeMeasure T) +
                γ * (I u ω - I s ω) := by
  classical
  have : IsProbabilityMeasure P := hB.probability
  let H := brownianExponential B i c γ
  have ha := exponential_adapted hB i c γ
  have hc := exponential_continuous hB i c γ
  -- The Gaussian moment bound constructs the global continuous L² integral.
  obtain ⟨f, hf⟩ := exists_elementaryIntegralDomain_of_continuous_adapted H ha hc
    (brownianExponential_integrable_sq hB i c γ)
  obtain ⟨I, hI⟩ := exists_continuousBrownianIntegral_provider hB i f
  have hIlocal := hI.isLocal hf
  let l := Complex.ofRealCLM.comp (γ • EuclideanSpace.proj (𝕜 := ℝ) i)
  let F := expLinearC12 T Complex.reCLM c l
  have hval (u : Iic T) (z : EuclideanSpace ℝ ι) :
      F.toFun (u.1 : ℝ) z = Real.exp (c * (u.1 : ℝ) + γ * z i) :=
    (exponential_test T i c γ u z).1
  have hgrad u ω k : F.gradient u (B u ω + 0) (EuclideanSpace.single k 1) =
      if k = i then γ * H u ω else 0 := by
    simpa only [F, l, H, brownianExponential, add_zero] using
      (exponential_test T i c γ u (B u ω)).2.1 k
  have hgen u ω : F.generator 1 u (B u ω + 0) = (c + γ ^ 2 / 2) * H u ω := by
    simpa only [F, l, H, brownianExponential, add_zero] using
      (exponential_test T i c γ u (B u ω)).2.2
  -- Apply the accepted Itô formula to the exponential with zero finite variation.
  have hvzero : eVariationOn (fun _ : Iic T => (0 : EuclideanSpace ℝ ι)) univ = 0 :=
    eVariationOn.constant_on (by rintro _ ⟨_, _, rfl⟩ _ ⟨_, _, rfl⟩; rfl)
  have hvar : BoundedVariationOn (fun _ : Iic T => (0 : EuclideanSpace ℝ ι)) univ := by
    change eVariationOn _ _ ≠ ∞
    rw [hvzero]
    exact ENNReal.zero_ne_top
  have hA : IsContinuousFiniteVariationProcess
      (fun (_ : Iic T) (_ : Ω) => (0 : EuclideanSpace ℝ ι)) P :=
    ⟨fun _ => measurable_const, Eventually.of_forall fun _ => continuous_const,
      Eventually.of_forall fun _ => hvar⟩
  obtain ⟨J, hJ, hformula⟩ := ito_formula_provider hB (fun _ _ => 0) hA
    (fun _ => measurable_const) F
  -- Linearity and local uniqueness identify every coordinate integral.
  have hzero k : IsContinuousBrownianIntegral hB k 0 (fun _ _ => 0) := by
    refine ⟨fun _ => measurable_const, Eventually.of_forall fun _ => continuous_const, ?_⟩
    intro u
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)] with ω hω using hω.symm
  have hfzero : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ _ : z.1 ≤ T,
      (0 : elementaryIntegralDomain ℱ T P).1 z = 0 := by
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := timeProbabilityMeasure T P)]
      with z hz using fun _ => hz
  have hγ : IsContinuousBrownianIntegral hB i (γ • f) (fun u ω => γ * I u ω) := by
    simpa only [zero_smul, add_zero, zero_mul] using hI.linear_provider hI γ 0
  have hfγ : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
      (γ • f).1 z = γ * H ⟨z.1, hz⟩ z.2 := by
    filter_upwards [hf, Lp.coeFn_smul γ f.1] with z hz hs hzt
    change (γ • f.1) z = _
    rw [hs, Pi.smul_apply, smul_eq_mul, hz hzt]
  have hmatch k : ∀ᵐ ω ∂P, ∀ u : Iic T,
      J k u ω = if k = i then γ * I u ω else 0 := by
    by_cases hk : k = i
    · subst k
      have hj : IsLocalBrownianIntegral hB i (fun u ω => γ * H u ω) (J i) := by
        simpa only [hgrad, ite_true] using hJ i
      simpa only [ite_true] using hj.indistinguishable_provider (hγ.isLocal hfγ)
    · have hj : IsLocalBrownianIntegral hB k (fun _ _ => 0) (J k) := by
        simpa only [hgrad, ite_eq_right hk] using hJ k
      simpa only [ite_eq_right hk] using hj.indistinguishable_provider ((hzero k).isLocal hfzero)
  refine ⟨f, I, hf, hI, hIlocal, ?_⟩
  -- Continuity supplies time integrability and a common event for all endpoints.
  filter_upwards [hformula, hc, ae_all_iff.2 hmatch] with ω hω hcω hm
  have hint : Integrable (fun u => H u ω) (occupationTimeMeasure T) :=
    hcω.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hint, fun s u hsu => ⟨hint.integrableOn, ?_⟩⟩
  obtain ⟨hv, _, _, he⟩ := hω
  have hν : hv.vectorMeasure.variation univ = 0 :=
    le_antisymm (hv.variation_vectorMeasure_univ_le.trans_eq hvzero) bot_le
  have hz := VectorMeasure.setIntegral_of_variation_apply_eq_zero
    (B := (ContinuousLinearMap.apply ℝ ℝ).flip) (s := Ioc s u)
    (fun v => F.gradient v (B v ω + 0)) (measure_mono_null (subset_univ _) hν)
  have hsum : (∑ k, (J k u ω - J k s ω)) = γ * (I u ω - I s ω) := by
    rw [Finset.sum_eq_single i]
    · rw [hm i u, hm i s]
      simp only [ite_true]
      ring
    · intro k _ hk
      simp only [hm k u, hm k s, ite_eq_right hk, sub_self]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have heq := he s u hsu
  rw [hz, hsum] at heq
  simp_rw [hgen] at heq
  rw [integral_const_mul] at heq
  simpa only [add_zero, hval, H, brownianExponential, add_comm] using heq

end PathLaws.StochasticIntegral

end
