module

public import KPZHorizon.OCY.MildAux

@[expose] public section

open MeasureTheory ProbabilityTheory PathLaws
open PathLaws.Polymer.SemiDiscrete
open PathLaws.StochasticIntegral Filter
open scoped NNReal

namespace KPZHorizon

/-- The initial value in the remark after H, Lemma Yrep is the single-level
indicator, including zero horizontal length. -/
theorem ySd_initial_impl (B : Environment) (γ : InverseTemperature)
    (mn : LevelInterval) (x : ℝ) :
    ySd B γ mn ⟨(x, x), le_rfl⟩ = if mn.1.2 = mn.1.1 then 1 else 0 := by
  exact MildAux.initial B γ mn x

/-- The local second-moment bound used in H, Lemma Yrep, KH-E37. Gaussian
path moments and Minkowski on the finite simplex give the Poisson envelope. -/
theorem ySd_l2_bound_impl {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    (γ : InverseTemperature) (mn : LevelInterval) (xy : OrderedEndpoints) :
    MemLp (fun ω => ySd (fun r => B r ω) γ mn xy) 2 P ∧
    Integrable (fun ω => ySd (fun r => B r ω) γ mn xy ^ 2) P ∧
    Real.sqrt (∫ ω, ySd (fun r => B r ω) γ mn xy ^ 2 ∂P) ≤
      Real.exp (γ.1 ^ 2 * (xy.1.2 - xy.1.1) / 2) *
        PathLaws.Poisson.q (mn.1.2 - mn.1.1) (xy.1.2 - xy.1.1) := by
  let L := xy.1.2 - xy.1.1
  let d := (mn.1.2 - mn.1.1).toNat
  let C := Real.exp (-L - γ.1 ^ 2 / 2 * L)
  have hL : 0 ≤ L := sub_nonneg.mpr xy.2
  have hd : 0 ≤ mn.1.2 - mn.1.1 := sub_nonneg.mpr mn.2
  -- First use the Gaussian moment and finite-simplex estimate before normalization.
  obtain ⟨hZ, hZ2, hbound⟩ := MildAux.partition_second_moment P B hBmeas hB hindep γ mn xy
  have hY : MemLp (fun ω => ySd (fun r => B r ω) γ mn xy) 2 P := hZ.const_mul C
  have hY2 := hY.integrable_sq
  refine ⟨hY, hY2, Real.sqrt_le_iff.mpr ⟨?_, ?_⟩⟩
  · rw [PathLaws.Poisson.q_formula _ _ hd hL]
    positivity
  -- Restore the exponential normalization and the exact simplex volume.
  have hscale : (∫ ω, ySd (fun r => B r ω) γ mn xy ^ 2 ∂P) =
      C ^ 2 * ∫ ω, (zSd (fun r => B r ω) γ mn xy).1 ^ 2 ∂P := by
    simp only [ySd, mul_pow, integral_const_mul]
    rfl
  rw [hscale]
  calc
    _ ≤ C ^ 2 *
        (volume.real (simplex d xy.1.1 xy.1.2) ^ 2 * Real.exp (2 * γ.1 ^ 2 * L)) :=
      mul_le_mul_of_nonneg_left hbound (sq_nonneg C)
    _ = (Real.exp (γ.1 ^ 2 * L / 2) *
        PathLaws.Poisson.q (mn.1.2 - mn.1.1) L) ^ 2 := by
      rw [MildAux.simplex_volume d _ _ xy.2]
      have hq : PathLaws.Poisson.q (mn.1.2 - mn.1.1) L =
          Real.exp (-L) * (L ^ d / (d.factorial : ℝ)) := by
        rw [PathLaws.Poisson.q_formula _ _ hd hL]
        ring
      rw [hq]
      change Real.exp (-L - γ.1 ^ 2 / 2 * L) ^ 2 *
          ((L ^ d / (d.factorial : ℝ)) ^ 2 * Real.exp (2 * γ.1 ^ 2 * L)) = _
      simp only [mul_pow, ← Real.exp_nat_mul]
      have he : Real.exp (2 * (-L - γ.1 ^ 2 / 2 * L)) *
          Real.exp (2 * γ.1 ^ 2 * L) =
          Real.exp (2 * (γ.1 ^ 2 * L / 2)) * Real.exp (2 * -L) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc
        _ = (Real.exp (2 * (-L - γ.1 ^ 2 / 2 * L)) *
            Real.exp (2 * γ.1 ^ 2 * L)) *
            (L ^ d / (d.factorial : ℝ)) ^ 2 := by ring_nf
        _ = _ := by rw [he]; ring_nf

/-- The forward kernel has finite time-probability energy on every bounded
strip. This verifies the stochastic-integral domain in H, Lemma Yrep, KH-E37. -/
theorem ySdForward_integrable_sq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    (γ : InverseTemperature) (mn : LevelInterval) (j : Set.Icc mn.1.1 mn.1.2)
    (x : ℝ) (T : ℝ≥0) :
    Integrable (fun z : ℝ≥0 × Ω => if z.1 ≤ T then
      ySdForward B γ mn j x z.1 z.2 ^ 2 else 0) (timeProbabilityMeasure T P) := by
  let ℱ := forwardBrownianFiltration (sdRows B mn) x (fun k => hBmeas k.1)
  let H : Set.Iic T → Ω → ℝ := fun u => ySdForward B γ mn j x u.1
  let K (u : ℝ≥0) (ω : Ω) := if hu : u ≤ T then H ⟨u, hu⟩ ω else 0
  have hKu (u : Set.Iic T) : K u.1 = H u := by
    funext ω
    exact dite_eq_left u.2
  have hF := MildAux.rows_brownian P B hBmeas hB hindep mn x T
  have hK : IsContinuousAdaptedOn ℱ T P K := by
    constructor
    · intro u
      rw [hKu]
      exact MildAux.adapted_forward P B hBmeas γ mn x T hF j u
    · apply Eventually.of_forall
      intro ω
      simpa only [hKu, H, ySdForward, Function.comp_def] using
        (MildAux.continuous_forward (fun r => B r ω) γ mn j x).comp
        continuous_subtype_val
  -- The Poisson mass is at most one; the local L² envelope is uniformly exponential.
  have hsection (u : Set.Iic T) :
      Integrable (fun ω => H u ω ^ 2) P ∧
      (∫ ω, H u ω ^ 2 ∂P) ≤ Real.exp (γ.1 ^ 2 * (T : ℝ)) := by
    let nj : LevelInterval := ⟨(mn.1.1, j.1), j.2.1⟩
    let xy : OrderedEndpoints := ⟨(x, x + (u.1 : ℝ)), le_add_of_nonneg_right u.1.2⟩
    have h := ySd_l2_bound_impl P B hBmeas hB hindep γ nj xy
    have hq : PathLaws.Poisson.q (j.1 - mn.1.1) (u.1 : ℝ) ≤ 1 := by
      have hform := PathLaws.Poisson.q_formula (j.1 - mn.1.1) (u.1 : ℝ)
        (sub_nonneg.mpr j.2.1) u.1.2
      rw [hform, mul_div_assoc]
      calc
        _ ≤ Real.exp (-(u.1 : ℝ)) * Real.exp (u.1 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ u.1.2 _)
            (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hnorm : Real.sqrt (∫ ω, H u ω ^ 2 ∂P) ≤
        Real.exp (γ.1 ^ 2 * (T : ℝ) / 2) := by
      have hh := h.2.2
      change Real.sqrt (∫ ω, H u ω ^ 2 ∂P) ≤
        Real.exp (γ.1 ^ 2 * (x + (u.1 : ℝ) - x) / 2) *
          PathLaws.Poisson.q (j.1 - mn.1.1) (x + (u.1 : ℝ) - x) at hh
      simp only [add_sub_cancel_left] at hh
      refine hh.trans ((mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le).trans ?_)
      rw [mul_one]
      apply Real.exp_le_exp.mpr
      gcongr
      exact_mod_cast u.2
    refine ⟨h.2.1, ?_⟩
    have hs := Real.sqrt_le_iff.mp hnorm |>.2
    refine hs.trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hm : AEStronglyMeasurable (fun z : ℝ≥0 × Ω => K z.1 z.2 ^ 2)
      (timeProbabilityMeasure T P) :=
    ((aestronglyMeasurable_predictable_of_continuous_adapted hK).mono
      (predictable_le_product ℱ)).pow 2
  let ν := Measure.map Real.toNNReal (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ)))
  have hi : Integrable (fun z : ℝ≥0 × Ω => K z.1 z.2 ^ 2) (ν.prod P) := by
    apply (integrable_prod_iff hm).mpr
    constructor
    · apply Eventually.of_forall
      intro u
      by_cases hu : u ≤ T
      · simpa only [K, dite_eq_left hu] using (hsection ⟨u, hu⟩).1
      · simp only [K, dite_eq_right hu, zero_pow (by decide : (2 : ℕ) ≠ 0)]
        exact integrable_zero _ _ _
    · apply Integrable.of_bound hm.norm.integral_prod_right' (Real.exp (γ.1 ^ 2 * (T : ℝ)))
      apply Eventually.of_forall
      intro u
      by_cases hu : u ≤ T
      · simp only [K, dite_eq_left hu, Real.norm_eq_abs, abs_sq]
        rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
        exact (hsection ⟨u, hu⟩).2
      · simp only [K, dite_eq_right hu, zero_pow (by decide : (2 : ℕ) ≠ 0), norm_zero,
          integral_zero]
        exact (Real.exp_pos _).le
  change Integrable _ (ν.prod P)
  convert hi using 1
  funext z
  dsimp only [K, H]
  split <;> simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)]

namespace MildAux

/-- Itô's product calculation for the exponential integrating factor and
an ordinary adapted primitive in H, Ydif. -/
theorem ito_exponential_primitive {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0}
    {P : Measure Ω} {W : Set.Iic T → Ω → EuclideanSpace ℝ ι}
    (hW : IsBrownianVectorOn ℱ 1 T W P) (i : ι) (c γ : ℝ)
    (R : Ω → C(Set.Iic T, ℝ))
    (hR : ∀ u, Measurable[ℱ u.1] (fun ω => R ω u)) :
    let A := fun u ω => ∫ v in Set.Iic u, R ω v ∂occupationTimeMeasure T
    let E := fun u ω => Real.exp (c * (u.1 : ℝ) + γ * W u ω i)
    ∃ I : Set.Iic T → Ω → ℝ,
      IsLocalBrownianIntegral hW i (fun u ω => γ * (E u ω * A u ω)) I ∧
      ∀ᵐ ω ∂P,
        Integrable (fun u => E u ω * R ω u + (c + γ ^ 2 / 2) * (E u ω * A u ω))
          (occupationTimeMeasure T) ∧
        ∀ s t : Set.Iic T, s ≤ t →
          E t ω * A t ω - E s ω * A s ω = I t ω - I s ω +
            ∫ u in Set.Ioc s t,
              E u ω * R ω u + (c + γ ^ 2 / 2) * (E u ω * A u ω) ∂occupationTimeMeasure T := by
  classical
  have : IsProbabilityMeasure P := hW.probability
  dsimp only
  let A := fun u ω => ∫ v in Set.Iic u, R ω v ∂occupationTimeMeasure T
  let e := EuclideanSpace.single (none : Option ι) (1 : ℝ)
  let V : Ω → C(Set.Iic T, EuclideanSpace ℝ (Option ι)) :=
    fun ω => ⟨fun u => R ω u • e, (R ω).continuous.smul continuous_const⟩
  have hV u : Measurable[ℱ u.1] (fun ω => V ω u) := (hR u).smul_const e
  let D := fun u ω => ∫ v in Set.Iic u, V ω v ∂occupationTimeMeasure T
  let W' := fun u ω => WithLp.toLp 2 (fun k : Option ι => k.elim 0 (fun j => W u ω j))
  let X := fun u ω => W' u ω + D u ω
  let a : Matrix (Option ι) (Option ι) ℝ :=
    brownianPotentialEmbeddingMatrix * (1 : Matrix ι ι ℝ) * brownianPotentialEmbeddingMatrix.transpose
  let l := Complex.ofRealCLM.comp (γ • EuclideanSpace.proj (𝕜 := ℝ) (some i))
  let F := expLinearC12 T Complex.reCLM c l
  let G := C12Function.ofSpatial T
    (EuclideanSpace.proj (𝕜 := ℝ) (none : Option ι)) (by fun_prop)
  let E := fun u ω => Real.exp (c * (u.1 : ℝ) + γ * W u ω i)
  have hW' := hW.withPotentialCoordinate
  have hD := integratedPotential_finiteVariation (P := P) V hV
  have hDa u : Measurable[ℱ u.1] (D u) := measurable_time_integral_of_continuous_adapted V hV u
  have hDval u ω : D u ω = A u ω • e := integral_smul_const _ e
  have hXsome u ω k : X u ω (some k) = W u ω k := by
    rw [show X u ω = W' u ω + D u ω from rfl, hDval]
    simp only [W', e, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      reduceCtorEq, ite_false, smul_eq_mul, mul_zero, add_zero]
    rfl
  have hXnone u ω : X u ω none = A u ω := by
    rw [show X u ω = W' u ω + D u ω from rfl, hDval]
    simp only [W', e, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, ite_true,
      smul_eq_mul, mul_one]
    exact zero_add _
  have hval u ω : F.toFun (u.1 : ℝ) (X u ω) * G.toFun (u.1 : ℝ) (X u ω) =
      E u ω * A u ω := by
    rw [(exponential_product_test T i c γ u (X u ω)).1, hXsome, hXnone]
  have hgrad u ω k : F.productGradient G u (X u ω) (EuclideanSpace.single (some k) 1) =
      if k = i then γ * (E u ω * A u ω) else 0 := by
    rw [(exponential_product_test T i c γ u (X u ω)).2.1, hXsome, hXnone]
    simp [E, PiLp.single_apply, eq_comm, mul_comm, mul_left_comm]
  have hfv u ω : F.productGradient G u (X u ω) (V ω u) = E u ω * R ω u := by
    rw [(exponential_product_test T i c γ u (X u ω)).2.1, hXsome, hXnone]
    simp only [V, e, ContinuousMap.coe_mk, PiLp.smul_apply, PiLp.single_apply,
      ite_true, reduceCtorEq, ite_false, smul_eq_mul, mul_one, mul_zero, add_zero]
    rfl
  have hgen u ω : F.productGenerator G a u (X u ω) =
      (c + γ ^ 2 / 2) * (E u ω * A u ω) := by
    rw [(exponential_product_test T i c γ u (X u ω)).2.2, hXsome, hXnone]
    exact mul_assoc _ _ _
  -- The dummy coordinate carries the primitive; only row i has a stochastic term.
  obtain ⟨J, hJ, hformula⟩ := ito_product_provider hW' D hD hDa F G
  have hJnone := (hJ none).eq_zero_of_covariance_zero
    (brownianPotentialEmbeddingMatrix_covariance (1 : Matrix ι ι ℝ) none none)
  have hzero k : IsContinuousBrownianIntegral hW k 0 (fun _ _ => 0) := by
    refine ⟨fun _ => measurable_const, Eventually.of_forall fun _ => continuous_const, ?_⟩
    intro u
    rw [map_zero]
    exact (Lp.coeFn_zero (E := ℝ) (p := 2) (μ := P)).symm
  have hfzero : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ _ : z.1 ≤ T,
      (0 : elementaryIntegralDomain ℱ T P).1 z = 0 := by
    filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := timeProbabilityMeasure T P)]
      with z hz using fun _ => hz
  have hlocal k : IsLocalBrownianIntegral hW k
      (fun u ω => if k = i then γ * (E u ω * A u ω) else 0) (J (some k)) := by
    have h := IsLocalBrownianIntegral.coordinate_congr (hB := hW') (i := some k)
      hW k (fun _ _ => rfl) (hJ (some k))
    change IsLocalBrownianIntegral hW k
      (fun u ω => F.productGradient G u (X u ω) (EuclideanSpace.single (some k) 1)) (J (some k)) at h
    simpa only [hgrad] using h
  have hmatch k : ∀ᵐ ω ∂P, ∀ u,
      J (some k) u ω = if k = i then J (some i) u ω else 0 := by
    by_cases hk : k = i
    · subst k
      exact Eventually.of_forall fun _ _ => (ite_eq_left rfl).symm
    · have h := (hlocal k).indistinguishable_provider (by
        simpa only [ite_eq_right hk] using (hzero k).isLocal hfzero)
      simpa only [ite_eq_right hk] using h
  refine ⟨J (some i), by simpa only [ite_true] using hlocal i, ?_⟩
  filter_upwards [hformula, hJnone, ae_all_iff.mpr hmatch, hW'.continuous, hD.2.1]
    with ω hω hz hm hWω hDω
  obtain ⟨hv, _, hGint, he⟩ := hω
  have hcX : Continuous (fun u => X u ω) := hWω.add hDω
  have hcL : Continuous (fun u => F.productGradient G u (X u ω)) := by
    simp_rw [← C12Function.mul_gradient]
    exact (F.mul G).continuous_gradient.comp (continuous_id.prodMk hcX)
  have hifv : Integrable (fun u => F.productGradient G u (X u ω) (V ω u))
      (occupationTimeMeasure T) := (hcL.clm_apply (V ω).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have higen : Integrable (fun u => F.productGenerator G a u (X u ω))
      (occupationTimeMeasure T) := hGint
  have hsum u : F.productGradient G u (X u ω) (V ω u) + F.productGenerator G a u (X u ω) =
      E u ω * R ω u + (c + γ ^ 2 / 2) * (E u ω * A u ω) := by rw [hfv, hgen]
  refine ⟨(hifv.add higen).congr (Eventually.of_forall hsum), fun s t hst => ?_⟩
  have hs := stieltjes_time_cumulative_on (V ω)
    ((V ω).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hv (fun u => F.productGradient G u (X u ω)) hcL (Set.Ioc s t) measurableSet_Ioc
  have hh := he s t hst
  have hsumJ : (∑ k, (J k t ω - J k s ω)) = J (some i) t ω - J (some i) s ω := by
    rw [Fintype.sum_option, hz, hz, sub_self, zero_add]
    apply Finset.sum_eq_single i
    · intro k _ hki
      rw [hm k t, hm k s, ite_eq_right hki, ite_eq_right hki, sub_self]
    · intro h
      exact (h (Finset.mem_univ i)).elim
  change F.toFun (t.1 : ℝ) (X t ω) * G.toFun (t.1 : ℝ) (X t ω) -
      F.toFun (s.1 : ℝ) (X s ω) * G.toFun (s.1 : ℝ) (X s ω) =
      (∑ k, (J k t ω - J k s ω)) +
      (∫ᵛ v in Set.Ioc s t, F.productGradient G v (X v ω)
        ∂[(ContinuousLinearMap.apply ℝ ℝ).flip; hv.vectorMeasure]) +
      ∫ v in Set.Ioc s t, F.productGenerator G a v (X v ω) ∂occupationTimeMeasure T at hh
  rw [hs, hsumJ, add_assoc, ← integral_add hifv.integrableOn higen.integrableOn] at hh
  simpa only [hval, hsum] using hh

/-- The one-level exponential satisfies the initial case of H, Ydif,
in the same full-row filtration used for the induction; KH-E37. -/
theorem first_level_differential {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (γ : InverseTemperature) (mn : LevelInterval) (x : ℝ) (T : ℝ≥0)
    (hF : IsBrownianVectorOn
      (forwardBrownianFiltration (sdRows B mn) x (fun k => hBmeas k.1))
      1 T (fun u ω => forwardBrownianVector (sdRows B mn) x u.1 ω) P) :
    let j : Set.Icc mn.1.1 mn.1.2 := ⟨mn.1.1, ⟨le_rfl, mn.2⟩⟩
    ∃ I : Set.Iic T → Ω → ℝ,
      IsLocalBrownianIntegral hF j (fun u ω => γ.1 * ySdForward B γ mn j x u.1 ω) I ∧
      ∀ᵐ ω ∂P,
        Integrable (fun u : Set.Iic T => -ySdForward B γ mn j x u.1 ω) (occupationTimeMeasure T) ∧
        ∀ s t : Set.Iic T, s ≤ t →
          ySdForward B γ mn j x t.1 ω - ySdForward B γ mn j x s.1 ω =
            I t ω - I s ω + ∫ u in Set.Ioc s t, -ySdForward B γ mn j x u.1 ω
              ∂occupationTimeMeasure T := by
  let j : Set.Icc mn.1.1 mn.1.2 := ⟨mn.1.1, ⟨le_rfl, mn.2⟩⟩
  let c := -(1 + γ.1 ^ 2 / 2)
  let W := fun (u : Set.Iic T) (ω : Ω) => forwardBrownianVector (sdRows B mn) x u.1 ω
  have hE (u : Set.Iic T) (ω : Ω) : brownianExponential W j c γ.1 u ω =
      ySdForward B γ mn j x u.1 ω := by
    simp only [ySdForward, j, ySd, zSd_same_level_provider, add_sub_cancel_left]
    change Real.exp (c * (u.1 : ℝ) + γ.1 * (B mn.1.1 ω ((u.1 : ℝ) + x) - B mn.1.1 ω x)) = _
    rw [← Real.exp_add]
    congr 1
    dsimp only [c]
    rw [add_comm (u.1 : ℝ) x]
    ring
  obtain ⟨f, I, hf, hI, _, he⟩ := exponential_integral hF j c γ.1
  have hN : IsContinuousBrownianIntegral hF j (γ.1 • f) (fun u ω => γ.1 * I u ω) := by
    simpa only [zero_smul, add_zero, zero_mul] using hI.linear_provider hI γ.1 0
  have hfN : ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ hz : z.1 ≤ T,
      (γ.1 • f).1 z = γ.1 * ySdForward B γ mn j x z.1 z.2 := by
    filter_upwards [hf, Lp.coeFn_smul γ.1 f.1] with z hz hs hzt
    change (γ.1 • f.1) z = _
    rw [hs, Pi.smul_apply, smul_eq_mul, hz hzt]
    rw [hE]
  refine ⟨fun u ω => γ.1 * I u ω, hN.isLocal hfN, ?_⟩
  filter_upwards [he] with ω hω
  obtain ⟨hi, hinc⟩ := hω
  have hiY : Integrable (fun u : Set.Iic T => ySdForward B γ mn j x u.1 ω)
      (occupationTimeMeasure T) := hi.congr (Eventually.of_forall fun u => hE u ω)
  refine ⟨hiY.neg, fun s t hst => ?_⟩
  have hh := (hinc s t hst).2
  have hc : c + γ.1 ^ 2 / 2 = -1 := by dsimp only [c]; ring
  change brownianExponential W j c γ.1 t ω - brownianExponential W j c γ.1 s ω =
    (c + γ.1 ^ 2 / 2) * (∫ u in Set.Ioc s t, brownianExponential W j c γ.1 u ω ∂occupationTimeMeasure T) +
      γ.1 * (I t ω - I s ω) at hh
  simp only [hE, hc, neg_one_mul] at hh
  rw [integral_neg]
  calc
    _ = -(∫ u in Set.Ioc s t, ySdForward B γ mn j x u.1 ω ∂occupationTimeMeasure T) +
        γ.1 * (I t ω - I s ω) := hh
    _ = _ := by ring

/-- The integrating-factor calculation gives the differential equation at
every level strictly above the starting level; H, Ydif, with KH-E37. -/
theorem last_level_differential {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (γ : InverseTemperature) (mn : LevelInterval) (j : Set.Icc mn.1.1 mn.1.2)
    (hstrict : mn.1.1 < j.1) (x : ℝ) (T : ℝ≥0)
    (hF : IsBrownianVectorOn
      (forwardBrownianFiltration (sdRows B mn) x (fun k => hBmeas k.1))
      1 T (fun u ω => forwardBrownianVector (sdRows B mn) x u.1 ω) P) :
    let jp : Set.Icc mn.1.1 mn.1.2 := ⟨j.1 - 1, by
      have hj := j.2.2
      constructor <;> omega⟩
    ∃ I : Set.Iic T → Ω → ℝ,
      IsLocalBrownianIntegral hF j (fun u ω => γ.1 * ySdForward B γ mn j x u.1 ω) I ∧
      ∀ᵐ ω ∂P,
        Integrable (fun u : Set.Iic T =>
          ySdForward B γ mn jp x u.1 ω - ySdForward B γ mn j x u.1 ω)
          (occupationTimeMeasure T) ∧
        ∀ s t : Set.Iic T, s ≤ t →
          ySdForward B γ mn j x t.1 ω - ySdForward B γ mn j x s.1 ω =
            I t ω - I s ω + ∫ u in Set.Ioc s t,
              ySdForward B γ mn jp x u.1 ω - ySdForward B γ mn j x u.1 ω
                ∂occupationTimeMeasure T := by
  let m := mn.1.1
  let n := j.1
  have hmn : m < n := hstrict
  let jn : Set.Icc mn.1.1 mn.1.2 := j
  let jp : Set.Icc mn.1.1 mn.1.2 := ⟨n - 1, by
    have hj := j.2.2
    change mn.1.1 ≤ j.1 - 1 ∧ j.1 - 1 ≤ mn.1.2
    constructor <;> omega⟩
  let ℱ := forwardBrownianFiltration (sdRows B mn) x (fun j => hBmeas j.1)
  let W := fun (u : Set.Iic T) (ω : Ω) => forwardBrownianVector (sdRows B mn) x u.1 ω
  let R : Ω → C(Set.Iic T, ℝ) := fun ω =>
    ⟨fun u => Real.exp ((1 + γ.1 ^ 2 / 2) * (u.1 : ℝ) -
        γ.1 * (B n ω (x + (u.1 : ℝ)) - B n ω x)) * ySdForward B γ mn jp x u.1 ω, by
      apply Continuous.mul
      · fun_prop
      · simpa only [ySdForward, Function.comp_def] using
          (continuous_forward (fun r => B r ω) γ mn jp x).comp continuous_subtype_val⟩
  have hcoord u ω : W u ω jn = B n ω (x + (u.1 : ℝ)) - B n ω x := by
    change B n ω ((u.1 : ℝ) + x) - B n ω x = _
    rw [add_comm]
  have hR (u : Set.Iic T) : Measurable[ℱ u.1] (fun ω => R ω u) := by
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) jn).measurable.comp (hF.adapted u)
    change Measurable[ℱ u.1] (fun ω => W u ω jn) at hc
    simp_rw [hcoord] at hc
    exact (measurable_const.sub (measurable_const.mul hc)).exp.mul
      (adapted_forward P B hBmeas γ mn x T hF jp u)
  have hprod (u : Set.Iic T) (ω : Ω) :
      Real.exp (-(1 + γ.1 ^ 2 / 2) * (u.1 : ℝ) + γ.1 * W u ω jn) *
        (∫ v in Set.Iic u, R ω v ∂occupationTimeMeasure T) = ySdForward B γ mn jn x u.1 ω := by
    rw [hcoord]
    exact ((last_integrating_factor (fun r => B r ω) γ m n hmn x T).2 u).symm
  have hcancel (u : Set.Iic T) (ω : Ω) :
      Real.exp (-(1 + γ.1 ^ 2 / 2) * (u.1 : ℝ) + γ.1 * W u ω jn) * R ω u =
        ySdForward B γ mn jp x u.1 ω := by
    rw [hcoord]
    change Real.exp _ * (Real.exp _ * ySdForward B γ mn jp x u.1 ω) = _
    rw [← mul_assoc, ← Real.exp_add]
    have hz : -(1 + γ.1 ^ 2 / 2) * (u.1 : ℝ) + γ.1 * (B n ω (x + (u.1 : ℝ)) - B n ω x) +
        ((1 + γ.1 ^ 2 / 2) * (u.1 : ℝ) - γ.1 * (B n ω (x + (u.1 : ℝ)) - B n ω x)) = 0 := by ring
    rw [hz, Real.exp_zero, one_mul]
  obtain ⟨I, hI, he⟩ := ito_exponential_primitive hF jn (-(1 + γ.1 ^ 2 / 2)) γ.1 R hR
  have hcoeff : -(1 + γ.1 ^ 2 / 2) + γ.1 ^ 2 / 2 = -1 := by ring
  have hlocal : IsLocalBrownianIntegral hF jn
      (fun u ω => γ.1 * ySdForward B γ mn jn x u.1 ω) I := by
    change IsLocalBrownianIntegral hF jn (fun u ω => γ.1 *
      (Real.exp (-(1 + γ.1 ^ 2 / 2) * (u.1 : ℝ) + γ.1 * W u ω jn) *
        ∫ v in Set.Iic u, R ω v ∂occupationTimeMeasure T)) I at hI
    simpa only [hprod] using hI
  refine ⟨I, hlocal, ?_⟩
  filter_upwards [he] with ω hω
  obtain ⟨hi, hinc⟩ := hω
  have hsum (u : Set.Iic T) :
      Real.exp (-(1 + γ.1 ^ 2 / 2) * (u.1 : ℝ) + γ.1 * W u ω jn) * R ω u +
        (-(1 + γ.1 ^ 2 / 2) + γ.1 ^ 2 / 2) *
          (Real.exp (-(1 + γ.1 ^ 2 / 2) * (u.1 : ℝ) + γ.1 * W u ω jn) *
            ∫ v in Set.Iic u, R ω v ∂occupationTimeMeasure T) =
      ySdForward B γ mn jp x u.1 ω - ySdForward B γ mn jn x u.1 ω := by
    rw [hcancel, hcoeff, hprod, neg_one_mul, sub_eq_add_neg]
  refine ⟨hi.congr (Eventually.of_forall hsum), fun s t hst => ?_⟩
  have ht := hinc s t hst
  change Real.exp (-(1 + γ.1 ^ 2 / 2) * (t.1 : ℝ) + γ.1 * W t ω jn) *
      (∫ v in Set.Iic t, R ω v ∂occupationTimeMeasure T) -
      Real.exp (-(1 + γ.1 ^ 2 / 2) * (s.1 : ℝ) + γ.1 * W s ω jn) *
      (∫ v in Set.Iic s, R ω v ∂occupationTimeMeasure T) = I t ω - I s ω +
      ∫ u in Set.Ioc s t,
        Real.exp (-(1 + γ.1 ^ 2 / 2) * (u.1 : ℝ) + γ.1 * W u ω jn) * R ω u +
          (-(1 + γ.1 ^ 2 / 2) + γ.1 ^ 2 / 2) *
            (Real.exp (-(1 + γ.1 ^ 2 / 2) * (u.1 : ℝ) + γ.1 * W u ω jn) *
              ∫ v in Set.Iic u, R ω v ∂occupationTimeMeasure T) ∂occupationTimeMeasure T at ht
  simp_rw [hsum] at ht
  simpa only [hprod] using ht

/-- H, Ydif holds simultaneously at all inclusive levels, with integrals
in the original full-row predictable L² domain; KH-E37. -/
theorem forward_differential {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℤ → Ω → C(ℝ, ℝ)) (hBmeas : ∀ r, Measurable (B r))
    (hB : ∀ r, IsTwoSidedBrownianReal (B r) P) (hindep : iIndepFun B P)
    (γ : InverseTemperature) (mn : LevelInterval) (x : ℝ) (T : ℝ≥0) :
    let ℱ := forwardBrownianFiltration (sdRows B mn) x (fun k => hBmeas k.1)
    let hF := rows_brownian P B hBmeas hB hindep mn x T
    let D := fun (j : Set.Icc mn.1.1 mn.1.2) (u : Set.Iic T) (ω : Ω) =>
      (if h : mn.1.1 < j.1 then
        ySdForward B γ mn ⟨j.1 - 1, by have hj := j.2.2; constructor <;> omega⟩ x u.1 ω
      else 0) - ySdForward B γ mn j x u.1 ω
    ∃ (f : Set.Icc mn.1.1 mn.1.2 → elementaryIntegralDomain ℱ T P)
      (J : Set.Icc mn.1.1 mn.1.2 → Set.Iic T → Ω → ℝ),
      (∀ j, ∀ᵐ z ∂timeProbabilityMeasure T P, ∀ _ : z.1 ≤ T,
        (f j).1 z = ySdForward B γ mn j x z.1 z.2) ∧
      (∀ j, IsContinuousBrownianIntegral hF j (f j) (J j)) ∧
      ∀ᵐ ω ∂P, ∀ j,
        Integrable (fun u => D j u ω) (occupationTimeMeasure T) ∧
        ∀ s t : Set.Iic T, s ≤ t →
          ySdForward B γ mn j x t.1 ω - ySdForward B γ mn j x s.1 ω =
            γ.1 * (J j t ω - J j s ω) +
              ∫ u in Set.Ioc s t, D j u ω ∂occupationTimeMeasure T := by
  classical
  let ℱ := forwardBrownianFiltration (sdRows B mn) x (fun k => hBmeas k.1)
  let hF := rows_brownian P B hBmeas hB hindep mn x T
  let D := fun (j : Set.Icc mn.1.1 mn.1.2) (u : Set.Iic T) (ω : Ω) =>
    (if h : mn.1.1 < j.1 then
      ySdForward B γ mn ⟨j.1 - 1, by have hj := j.2.2; constructor <;> omega⟩ x u.1 ω
    else 0) - ySdForward B γ mn j x u.1 ω
  have hdomain (j : Set.Icc mn.1.1 mn.1.2) :
      ∃ (f : elementaryIntegralDomain ℱ T P) (J : Set.Iic T → Ω → ℝ),
        (∀ᵐ z ∂timeProbabilityMeasure T P, ∀ _ : z.1 ≤ T,
          f.1 z = ySdForward B γ mn j x z.1 z.2) ∧ IsContinuousBrownianIntegral hF j f J := by
    have hc : ∀ᵐ ω ∂P, Continuous (fun u : Set.Iic T => ySdForward B γ mn j x u.1 ω) :=
      Eventually.of_forall fun ω => by
        simpa only [ySdForward, Function.comp_def] using
          (continuous_forward (fun r => B r ω) γ mn j x).comp continuous_subtype_val
    have hsq : Integrable (fun z : ℝ≥0 × Ω => if hz : z.1 ≤ T then
        (ySdForward B γ mn j x (⟨z.1, hz⟩ : Set.Iic T).1 z.2) ^ 2 else 0)
          (timeProbabilityMeasure T P) := by
      convert ySdForward_integrable_sq P B hBmeas hB hindep γ mn j x T using 1
      funext z
      split <;> rfl
    obtain ⟨f, hf⟩ := exists_elementaryIntegralDomain_of_continuous_adapted
      (fun u : Set.Iic T => ySdForward B γ mn j x u.1)
      (adapted_forward P B hBmeas γ mn x T hF j) hc hsq
    obtain ⟨J, hJ⟩ := exists_continuousBrownianIntegral_provider hF j f
    exact ⟨f, J, hf, hJ⟩
  choose f J hf hJ using hdomain
  have hscaled j : IsLocalBrownianIntegral hF j
      (fun u ω => γ.1 * ySdForward B γ mn j x u.1 ω) (fun u ω => γ.1 * J j u ω) := by
    have hcont : IsContinuousBrownianIntegral hF j (γ.1 • f j) (fun u ω => γ.1 * J j u ω) := by
      simpa only [zero_smul, add_zero, zero_mul] using (hJ j).linear_provider (hJ j) γ.1 0
    apply hcont.isLocal
    filter_upwards [hf j, Lp.coeFn_smul γ.1 (f j).1] with z hz hs hzt
    change (γ.1 • (f j).1) z = _
    rw [hs, Pi.smul_apply, smul_eq_mul, hz hzt]
  have hrow (j : Set.Icc mn.1.1 mn.1.2) :
      ∃ N, IsLocalBrownianIntegral hF j (fun u ω => γ.1 * ySdForward B γ mn j x u.1 ω) N ∧
        ∀ᵐ ω ∂P, Integrable (fun u => D j u ω) (occupationTimeMeasure T) ∧
          ∀ s t : Set.Iic T, s ≤ t →
            ySdForward B γ mn j x t.1 ω - ySdForward B γ mn j x s.1 ω =
              N t ω - N s ω + ∫ u in Set.Ioc s t, D j u ω ∂occupationTimeMeasure T := by
    by_cases h : mn.1.1 < j.1
    · obtain ⟨N, hN, he⟩ := last_level_differential P B hBmeas γ mn j h x T hF
      exact ⟨N, hN, by simpa only [D, dite_eq_left h] using he⟩
    · have hj : j = ⟨mn.1.1, ⟨le_rfl, mn.2⟩⟩ :=
        Subtype.ext (le_antisymm (not_lt.mp h) j.2.1)
      subst j
      obtain ⟨N, hN, he⟩ := first_level_differential P B hBmeas γ mn x T hF
      exact ⟨N, hN, by simpa only [D, lt_self_iff_false, dite_false, zero_sub] using he⟩
  refine ⟨f, J, hf, hJ, ae_all_iff.mpr fun j => ?_⟩
  obtain ⟨N, hN, he⟩ := hrow j
  filter_upwards [he, hN.indistinguishable_provider (hscaled j)] with ω hω hmatch
  refine ⟨hω.1, fun s t hst => ?_⟩
  have hh := hω.2 s t hst
  rw [hmatch t, hmatch s] at hh
  calc
    _ = γ.1 * J j t ω - γ.1 * J j s ω +
        ∫ u in Set.Ioc s t, D j u ω ∂occupationTimeMeasure T := hh
    _ = _ := by ring

end MildAux

end KPZHorizon

end
