module

public import PathLaws.Polymer.OCY.TodaDoobSemigroup
public import PathLaws.Polymer.OCY.TodaGeneratorAlgebra
public import PathLaws.Brownian.FeynmanKacRegularity.SpatialIto

@[expose] public section

/-! # The right generator of the Toda Doob semigroup

Sources: Corwin–Hammond, `Neilprop`, `e.QTLHgen`, and `genthsec`;
O'Connell, `gmy`(1).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology NNReal

namespace PathLaws.Polymer.OCY

private theorem euclidean_diagonal (N : ℕ) (g : TodaState N → ℝ)
    (hg : ContDiff ℝ ∞ g) (x : TodaState N)
    (z : EuclideanSpace ℝ (Fin (N + 1))) (i : Fin (N + 1)) :
    fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (N + 1)) =>
      g (x + EuclideanSpace.equiv (Fin (N + 1)) ℝ y))) z
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
      fderiv ℝ (fun y => fderiv ℝ g y (Pi.single i 1))
        (x + EuclideanSpace.equiv (Fin (N + 1)) ℝ z) (Pi.single i 1) := by
  let q : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] TodaState N :=
    (EuclideanSpace.equiv (Fin (N + 1)) ℝ).toContinuousLinearMap
  have hs : ContDiff ℝ ∞ (fun y => g (x + y)) := hg.comp (contDiff_const.add contDiff_id)
  have hd := q.iteratedFDeriv_comp_right hs z (i := 2) (by norm_num)
  have he := congrArg (fun L => L (fun _ => EuclideanSpace.single i 1)) hd
  rw [iteratedFDeriv_two_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_left] at he
  have hsingle : q (EuclideanSpace.single i 1) = Pi.single i 1 := rfl
  simp only [hsingle] at he
  have hdiff := hg.differentiable_iteratedFDeriv
    (show (1 : WithTop ℕ∞) < ∞ by exact_mod_cast ENat.natCast_lt_top 1) (x + q z)
  have hdiag := hdiff.iteratedFDeriv_succ_apply_left' (m := fun _ : Fin 2 => Pi.single i 1)
  simpa only [Function.comp_def, iteratedFDeriv_one_apply, Fin.tail, q,
    ContinuousLinearEquiv.coe_coe] using he.trans hdiag

private theorem normalized_killed_numerator (N : ℕ) (ψ f : TodaState N → ℝ)
    (hs : ContDiff ℝ ∞ ψ) (hψ : ∀ x, whittaker_value N x (ψ x))
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    let D := fun z : TodaState N => (1 / 2 : ℝ) * (∑ i : Fin (N + 1),
      fderiv ℝ (fun y => fderiv ℝ (fun y => ψ y * f y) y (Pi.single i 1))
        z (Pi.single i 1)) -
      (∑ i : Fin N, Real.exp (z i.succ - z i.castSucc)) * (ψ z * f z)
    Continuous (fun z => D z / ψ z) ∧ HasCompactSupport (fun z => D z / ψ z) ∧
      ∀ z, toda_generator_value N ψ f z (D z / ψ z) := by
  -- The killed numerator is continuous and compactly supported.
  obtain ⟨hD, hDc⟩ := toda_killed_numerator_continuous_compactSupport N ψ f hψ
    (hf.of_le (by norm_num)) hfc
  dsimp only at hD hDc ⊢
  refine ⟨hD.div hs.continuous (fun z => ne_of_gt (hψ z).2.1), ?_, ?_⟩
  · -- Division by the positive ground state cannot enlarge the support.
    convert hDc.mul_right (f' := fun z => (ψ z)⁻¹) using 1
    ext z
    exact div_eq_mul_inv _ _
  · -- Conjugation identifies the quotient with the Toda generator at each point.
    intro z
    exact toda_ground_state_conjugation N ψ f hψ (hf.of_le (by norm_num)) z

/-- The normalized endpoint law satisfies the all-time Dynkin identity, using the
killed numerator of `toda_ground_state_conjugation` as its generator. -/
theorem toda_doob_dynkin_of_endpoint_law (N : ℕ) (ψ : TodaState N → ℝ)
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
            ψ (fun i => x i + w i t) / ψ x)))) :
    ∀ (x : TodaState N) (f : TodaState N → ℝ),
    ContDiff ℝ ∞ f → HasCompactSupport f →
    let D := fun z : TodaState N => (1 / 2 : ℝ) * (∑ i : Fin (N + 1),
      fderiv ℝ (fun y => fderiv ℝ (fun y => ψ y * f y) y (Pi.single i 1))
        z (Pi.single i 1)) -
      (∑ i : Fin N, Real.exp (z i.succ - z i.castSucc)) * (ψ z * f z)
    (∀ t, Integrable f (K t x)) ∧
    (∀ z, toda_generator_value N ψ f z (D z / ψ z)) ∧
    (∀ t, Integrable (fun z => D z / ψ z) (K t x)) ∧
    Continuous (fun s : ℝ => ∫ z, D z / ψ z ∂K s.toNNReal x) ∧
    (∀ T : ℝ≥0, IntervalIntegrable (fun s : ℝ =>
      ∫ z, D z / ψ z ∂K s.toNNReal x) volume 0 (T : ℝ)) ∧
    (∀ T : ℝ≥0, (∫ z, f z ∂K T x) - f x =
      ∫ s : ℝ in 0..(T : ℝ), ∫ z, D z / ψ z ∂K s.toNNReal x) ∧
    HasDerivWithinAt (fun t : ℝ => ∫ y, f y ∂K t.toNNReal x)
      (D x / ψ x) (Set.Ici 0) 0 := by
  classical
  intro x f hf hfc
  let P := brownianInputLaw N W
  let q : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] TodaState N :=
    (EuclideanSpace.equiv (Fin (N + 1)) ℝ).toContinuousLinearMap
  let X := fun (t : ℝ≥0) (w : InputPaths N) => fun i => x i + w i t
  let V₀ := fun z : TodaState N => ∑ i : Fin N, Real.exp (z i.succ - z i.castSucc)
  let G := fun z => ψ z * f z
  let D := fun z => (1 / 2 : ℝ) * (∑ i : Fin (N + 1),
    fderiv ℝ (fun y => fderiv ℝ G y (Pi.single i 1)) z (Pi.single i 1)) - V₀ z * G z
  let J := fun (t : ℝ≥0) (w : InputPaths N) => ∫ s : ℝ in 0..(t : ℝ), V₀ (X s.toNNReal w)
  have hV₀ : Continuous V₀ := by dsimp only [V₀]; fun_prop
  have hV₀pos (z) : 0 ≤ V₀ z := Finset.sum_nonneg fun _ _ => Real.exp_nonneg _
  have hG : ContDiff ℝ ∞ G := hs.mul hf
  have hGc : HasCompactSupport G := hfc.mul_left
  obtain ⟨hD, hDc⟩ := toda_killed_numerator_continuous_compactSupport N ψ f hψ
    (hf.of_le (by norm_num)) hfc
  change Continuous D at hD
  change HasCompactSupport D at hDc
  obtain ⟨C, hC⟩ := hDc.exists_bound_of_continuous hD
  obtain ⟨C₁, hC₁⟩ := (hGc.fderiv ℝ).exists_bound_of_continuous
    (hG.continuous_fderiv (by simp))
  have hC₁pos : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ x)
  -- All endpoint and running-integral expressions are jointly continuous.
  have hX : Continuous (fun p : ℝ≥0 × InputPaths N => X p.1 p.2) := by
    apply continuous_pi
    intro i
    exact continuous_const.add (continuous_eval.comp
      (((continuous_apply i).comp continuous_snd).prodMk continuous_fst))
  have hJ : Continuous (fun p : ℝ≥0 × InputPaths N => J p.1 p.2) := by
    have hc : Continuous (fun p : (ℝ≥0 × InputPaths N) × ℝ =>
        V₀ (X p.2.toNNReal p.1.2)) :=
      hV₀.comp (hX.comp ((continuous_real_toNNReal.comp continuous_snd).prodMk
        continuous_fst.snd))
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (f := fun p : ℝ≥0 × InputPaths N => fun s => V₀ (X s.toNNReal p.2))
      (a₀ := 0) hc (NNReal.continuous_coe.comp continuous_fst)
  have hJtime (w : InputPaths N) : Continuous (fun s : ℝ => V₀ (X s.toNNReal w)) :=
    hV₀.comp (hX.comp (continuous_real_toNNReal.prodMk continuous_const))
  have hJe (t : ℝ≥0) (w : InputPaths N) : Real.exp (-J t w) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (intervalIntegral.integral_nonneg t.2 fun _ _ => hV₀pos _)
  have hDb (t : ℝ≥0) (w : InputPaths N) : ‖Real.exp (-J t w) * D (X t w)‖ ≤ C := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hJe t w)).trans (hC _)
  -- Smooth compact tests are integrable for every probability transition.
  have hfi (t : ℝ≥0) : Integrable f (K t x) := by
    let := hsem.1 t
    obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
    exact (integrable_const B).mono' hf.continuous.aestronglyMeasurable
      (ae_of_all _ hB)
  -- The continuous extended time integrand will be differentiated at zero.
  let H := fun s : ℝ => ∫ w, Real.exp (-J s.toNNReal w) * D (X s.toNNReal w) ∂P
  have hweighted : Continuous (fun p : ℝ≥0 × InputPaths N =>
      Real.exp (-J p.1 p.2) * D (X p.1 p.2)) := hJ.neg.rexp.mul (hD.comp hX)
  have hH : Continuous H := by
    apply continuous_of_dominated (bound := fun _ => C)
    · intro s
      exact (hweighted.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro s
      exact ae_of_all _ (hDb s.toNNReal)
    · exact integrable_const C
    · exact ae_of_all _ fun w =>
        hweighted.comp (continuous_real_toNNReal.prodMk continuous_const)
  -- For each horizon use the full killed drift in the integrating-factor Itô formula.
  have hito (T : ℝ≥0) :
      (∫ w, Real.exp (-J T w) * G (X T w) ∂P) - G x = ∫ s : ℝ in 0..(T : ℝ), H s := by
    let B := fun u : Iic T => fun w : InputPaths N => brownianVectorEval u.1 w
    have hB : IsBrownianVectorOn (brownianVectorNaturalFiltration (ι := Fin (N + 1)))
        1 T B P := isBrownianVectorOn_pi_provider (fun _ => W) (fun _ => hW) T
    let g := fun z : EuclideanSpace ℝ (Fin (N + 1)) => G (x + q z)
    have hg : ContDiff ℝ ∞ g := hG.comp (contDiff_const.add q.contDiff)
    let F := C12Function.ofSpatial T g (hg.of_le (by norm_num))
    let V : InputPaths N → C(Iic T, ℝ) := fun w =>
      ⟨fun u => -V₀ (X u.1 w),
        (hV₀.comp (hX.comp (continuous_subtype_val.prodMk continuous_const))).neg⟩
    have hV (u : Iic T) : Measurable[brownianVectorNaturalFiltration u.1]
        (fun w => V w u) :=
      (hV₀.measurable.comp (measurable_const.add
        (q.continuous.measurable.comp (hB.adapted u)))).neg
    let A := fun u w => ∫ v in Iic u, V w v ∂occupationTimeMeasure T
    -- Restrict the running potential to its actual prefix and real interval.
    have hA (u : Iic T) (w : InputPaths N) : A u w = -J u.1 w := by
      dsimp only [A]
      rw [← (time_integral_restrictHorizon u (V w) (V w).continuous).2.2]
      change (∫ v : Iic u.1, -V₀ (X v.1 w) ∂occupationTimeMeasure u.1) = _
      rw [integral_neg]
      have he := (FeynmanKacRegularityAux.occupation_integral_eq_interval
        _ (hJtime w) u.1).2.2
      simp only [Real.toNNReal_coe] at he
      exact congrArg Neg.neg he
    have hAc : Continuous (fun p : Iic T × InputPaths N => A p.1 p.2) := by
      simp_rw [hA]
      exact (hJ.comp (continuous_fst.subtype_val.prodMk continuous_snd)).neg
    -- Identity covariance leaves exactly the Pi diagonal Hessians and -V₀ G.
    have hdrift (u : Iic T) (w : InputPaths N) :
        F.generator 1 u (B u w) + V w u * F.toFun (u.1 : ℝ) (B u w) = D (X u.1 w) := by
      change (0 + (1 / 2 : ℝ) * ∑ i, ∑ j,
        (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) i j *
          fderiv ℝ (fderiv ℝ g) (B u w) (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1)) + _ = _
      simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, zero_add,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      have hd (i : Fin (N + 1)) : fderiv ℝ (fderiv ℝ g) (B u w)
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
          fderiv ℝ (fun y => fderiv ℝ G y (Pi.single i 1)) (X u.1 w) (Pi.single i 1) :=
        euclidean_diagonal N G hG x (B u w) i
      simp_rw [hd]
      change _ + -V₀ (X u.1 w) * G (X u.1 w) = _
      rw [neg_mul, ← sub_eq_add_neg]
    let S := fun i u w => Real.exp (A u w) *
      F.gradient u (B u w) (EuclideanSpace.single i 1)
    have hSa (i : Fin (N + 1)) (u : Iic T) :
        Measurable[brownianVectorNaturalFiltration u.1] (S i u) :=
      (measurable_time_integral_of_continuous_adapted V hV u).exp.mul
        ((F.continuous_gradient.clm_apply continuous_const).measurable.comp
          (measurable_const.prodMk (hB.adapted u)))
    have hSc (i : Fin (N + 1)) : ∀ᵐ w ∂P, Continuous (fun u => S i u w) :=
      ae_of_all _ fun w =>
        (hAc.comp (continuous_id.prodMk continuous_const)).rexp.mul
          ((F.continuous_gradient.clm_apply continuous_const).comp
            (continuous_id.prodMk (FeynmanKacRegularityAux.vectorPathOn T w).continuous))
    -- The first differential retains compact support; its constant bound controls all directions.
    have hdg (z : EuclideanSpace ℝ (Fin (N + 1))) :
        fderiv ℝ g z = (fderiv ℝ G (x + q z)).comp q :=
      ((hG.differentiable (by simp) _).hasFDerivAt.comp z
        (q.hasFDerivAt.const_add x)).fderiv
    have hSb (i : Fin (N + 1)) (u : Iic T) (w : InputPaths N) : ‖S i u w‖ ≤ C₁ := by
      change ‖Real.exp (A u w) * fderiv ℝ g (B u w) (EuclideanSpace.single i 1)‖ ≤ _
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hdg,
        ContinuousLinearMap.comp_apply, hA]
      have he : q (EuclideanSpace.single i 1) = Pi.single i 1 := rfl
      rw [he]
      have hv : ‖(Pi.single i 1 : TodaState N)‖ ≤ 1 := by
        apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
        intro j
        simp only [Pi.single_apply]
        split <;> norm_num
      exact (mul_le_of_le_one_left (norm_nonneg _) (hJe u.1 w)).trans
        (((fderiv ℝ G (x + q (B u w))).le_opNorm _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (hC₁ _)))
    have hsq (i : Fin (N + 1)) : Integrable (fun z : ℝ≥0 × InputPaths N =>
        if hz : z.1 ≤ T then S i ⟨z.1, hz⟩ z.2 ^ 2 else 0) (timeProbabilityMeasure T P) := by
      have hm := (aestronglyMeasurable_finiteHorizon_extension (S i) (hSa i) (hSc i)).pow 2
      have hm' : AEStronglyMeasurable (fun z : ℝ≥0 × InputPaths N =>
          if hz : z.1 ≤ T then S i ⟨z.1, hz⟩ z.2 ^ 2 else 0) (timeProbabilityMeasure T P) := by
        apply hm.congr
        apply ae_of_all
        intro z
        change (if hz : z.1 ≤ T then S i ⟨z.1, hz⟩ z.2 else 0) ^ 2 =
          (if hz : z.1 ≤ T then S i ⟨z.1, hz⟩ z.2 ^ 2 else 0)
        split
        · rfl
        · exact zero_pow two_ne_zero
      apply ((integrable_const (μ := P) (C₁ ^ 2)).comp_snd
        (Measure.map Real.toNNReal (volume.restrict (Icc (0 : ℝ) (T : ℝ))))).mono' hm'
      filter_upwards [ae_timeProbabilityMeasure_mem_Ioc T P] with z hz
      rw [dite_eq_left hz.2, Real.norm_eq_abs, abs_sq, ← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) hC₁pos).mpr
        (by simpa only [Real.norm_eq_abs] using hSb i ⟨z.1, hz.2⟩ z.2)
    have hgen : Integrable (fun p : Iic T × InputPaths N =>
        Real.exp (A p.1 p.2) * (F.generator 1 p.1 (B p.1 p.2) +
          V p.2 p.1 * F.toFun (p.1.1 : ℝ) (B p.1 p.2))) ((occupationTimeMeasure T).prod P) := by
      simp_rw [hdrift, hA]
      exact (integrable_const C).mono'
        (hweighted.comp (continuous_fst.subtype_val.prodMk continuous_snd)).aestronglyMeasurable
        (ae_of_all _ fun p => hDb p.1.1 p.2)
    obtain ⟨_, _, _, he⟩ := ito_integrating_factor_expectation hB F V hV hsq hgen
    change (∫ w, Real.exp (A ⟨T, le_rfl⟩ w) * G (X T w) ∂P) - G (x + q 0) =
      ∫ u : Iic T, (∫ w, Real.exp (A u w) *
        (F.generator 1 u (B u w) + V w u * F.toFun (u.1 : ℝ) (B u w)) ∂P)
        ∂occupationTimeMeasure T at he
    simp_rw [hA, hdrift] at he
    rw [map_zero, add_zero] at he
    have ht := (FeynmanKacRegularityAux.occupation_integral_eq_interval H hH T).2.2
    simp only [H, Real.toNNReal_coe] at ht
    exact he.trans ht
  -- Evaluate the literal normalized endpoint law on the test function.
  have hkernel (t : ℝ≥0) : (∫ y, f y ∂K t x) =
      (∫ w, Real.exp (-J t w) * G (X t w) ∂P) / ψ x := by
    let R := fun w => Real.exp (-J t w) * ψ (X t w) / ψ x
    have hR : Measurable R :=
      (((hJ.comp (continuous_const.prodMk continuous_id)).neg.rexp.mul
        (hs.continuous.comp (hX.comp (continuous_const.prodMk continuous_id)))).div_const _).measurable
    have hXt : Measurable (X t) := (hX.comp (continuous_const.prodMk continuous_id)).measurable
    rw [hK t x]
    change (∫ y, f y ∂Measure.map (X t)
      (P.withDensity (fun w => ENNReal.ofReal (R w)))) = _
    rw [integral_map hXt.aemeasurable hf.continuous.aestronglyMeasurable]
    change (∫ w, f (X t w) ∂P.withDensity (fun w => ENNReal.ofReal (R w))) = _
    rw [integral_withDensity_eq_integral_toReal_smul hR.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
    apply integral_congr_ae
    apply ae_of_all
    intro w
    dsimp only [R, G]
    rw [ENNReal.toReal_ofReal (le_of_lt (div_pos
      (mul_pos (Real.exp_pos _) (hψ _).2.1) (hψ x).2.1)), smul_eq_mul]
    ring
  have hinc (t : ℝ≥0) : (∫ y, f y ∂K t x) =
      f x + (∫ s : ℝ in 0..(t : ℝ), H s) / ψ x := by
    rw [hkernel]
    have he := hito t
    change _ - ψ x * f x = _ at he
    rw [sub_eq_iff_eq_add.mp he, add_div, mul_div_cancel_left₀ _ (ne_of_gt (hψ x).2.1), add_comm]
  -- The normalized killed numerator is a bounded continuous compact test.
  obtain ⟨hAc, hAcc, hAval⟩ := normalized_killed_numerator N ψ f hs hψ hf hfc
  change Continuous (fun z => D z / ψ z) at hAc
  change HasCompactSupport (fun z => D z / ψ z) at hAcc
  change ∀ z, toda_generator_value N ψ f z (D z / ψ z) at hAval
  obtain ⟨C₂, hC₂⟩ := hAcc.exists_bound_of_continuous hAc
  have hAi (t : ℝ≥0) : Integrable (fun z => D z / ψ z) (K t x) := by
    let := hsem.1 t
    exact (integrable_const C₂).mono' hAc.aestronglyMeasurable (ae_of_all _ hC₂)
  -- Push the generator test through the same literal endpoint law.  Positivity
  -- cancels the ground state at the endpoint, with no uniform lower bound.
  have hkernelD (t : ℝ≥0) : (∫ z, D z / ψ z ∂K t x) = H t / ψ x := by
    let R := fun w => Real.exp (-J t w) * ψ (X t w) / ψ x
    have hR : Measurable R :=
      (((hJ.comp (continuous_const.prodMk continuous_id)).neg.rexp.mul
        (hs.continuous.comp (hX.comp (continuous_const.prodMk continuous_id)))).div_const _).measurable
    have hXt : Measurable (X t) := (hX.comp (continuous_const.prodMk continuous_id)).measurable
    rw [hK t x]
    change (∫ z, D z / ψ z ∂Measure.map (X t)
      (P.withDensity (fun w => ENNReal.ofReal (R w)))) = _
    rw [integral_map hXt.aemeasurable hAc.aestronglyMeasurable]
    rw [integral_withDensity_eq_integral_toReal_smul hR.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_div]
    apply integral_congr_ae
    apply ae_of_all
    intro w
    dsimp only [R]
    rw [ENNReal.toReal_ofReal (le_of_lt (div_pos
      (mul_pos (Real.exp_pos _) (hψ _).2.1) (hψ x).2.1)), smul_eq_mul]
    simp only [Real.toNNReal_coe]
    field_simp [ne_of_gt (hψ (X t w)).2.1]
  -- The transported expectation inherits continuity, including at time zero.
  have hcont : Continuous (fun s : ℝ => ∫ z, D z / ψ z ∂K s.toNNReal x) := by
    have heq : (fun s : ℝ => ∫ z, D z / ψ z ∂K s.toNNReal x) =
        fun s : ℝ => H s / ψ x := by
      funext s
      simpa only [H, Real.toNNReal_coe] using hkernelD s.toNNReal
    rw [heq]
    exact hH.div_const _
  have hint (T : ℝ≥0) : IntervalIntegrable (fun s : ℝ =>
      ∫ z, D z / ψ z ∂K s.toNNReal x) volume 0 (T : ℝ) := hcont.intervalIntegrable _ _
  -- Divide the Itô increment by the fixed starting value and transport it.
  have hdynkin (T : ℝ≥0) : (∫ z, f z ∂K T x) - f x =
      ∫ s : ℝ in 0..(T : ℝ), ∫ z, D z / ψ z ∂K s.toNNReal x := by
    rw [hinc T, add_sub_cancel_left]
    rw [← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro s _
    have h := hkernelD s.toNNReal
    simp only [H, Real.toNNReal_coe] at h
    exact h.symm
  -- Brownian paths start at zero almost surely, so the time integrand starts at D x.
  have hH0 : H 0 = D x := by
    have hB := isBrownianVectorOn_pi_provider (fun _ : Fin (N + 1) => W)
      (fun _ => hW) (0 : ℝ≥0)
    have hz : X 0 =ᵐ[P] fun _ => x := by
      filter_upwards [hB.zero] with w hw
      funext i
      have hi := congrArg (fun z : EuclideanSpace ℝ (Fin (N + 1)) => z i) hw
      exact add_eq_left.mpr hi
    simp only [H, Real.toNNReal_zero]
    have he : (fun w => Real.exp (-J 0 w) * D (X 0 w)) =ᵐ[P] fun _ => D x := by
      filter_upwards [hz] with w hw
      simp only [J, NNReal.coe_zero, intervalIntegral.integral_same, neg_zero,
        Real.exp_zero, one_mul, hw]
    rw [integral_congr_ae he, integral_const, probReal_univ, one_smul]
  -- The fundamental theorem gives the right derivative of the same kernel expectation.
  have hd := ((intervalIntegral.integral_hasDerivAt_right
    (hH.intervalIntegrable 0 0) hH.stronglyMeasurable.stronglyMeasurableAtFilter
    hH.continuousAt).div_const (ψ x)).const_add (f x)
  rw [hH0] at hd
  refine ⟨hfi, hAval, hAi, hcont, hint, hdynkin, ?_⟩
  apply hd.hasDerivWithinAt.congr
  · intro t ht
    simpa only [Real.coe_toNNReal t ht] using hinc t.toNNReal
  · simp only [Real.toNNReal_zero, hsem.2.1, Kernel.id_apply, integral_dirac,
      intervalIntegral.integral_same, zero_div, add_zero]

/-- Corwin–Hammond, `Neilprop`, `e.QTLHgen`, and `genthsec`, and O'Connell,
`gmy`(1): the literal normalized killed Brownian semigroup has the Toda right
generator on smooth compactly supported tests. The Whittaker witness, density
certificates, and transition kernel are shared with the semigroup construction. -/
theorem exists_smooth_whittaker_doob_semigroup_generator (N : ℕ) :
    ∃ ψ : TodaState N → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, whittaker_value N x (ψ x)) ∧
      ∀ W : ProbabilityMeasure C(ℝ≥0, ℝ),
        IsBrownianReal (fun u w => w u) W.toMeasure →
        let R := fun (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) =>
          Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal)))) *
            ψ (fun i => x i + w i t) / ψ x
        (∀ (x : TodaState N) (t : ℝ≥0),
          (∀ w : InputPaths N,
            Integrable (fun u : Iic t => ∑ i : Fin N,
              Real.exp ((x i.succ + w i.succ u.1) -
                (x i.castSucc + w i.castSucc u.1))) (occupationTimeMeasure t) ∧
            IntervalIntegrable (fun s : ℝ => ∑ i : Fin N,
              Real.exp ((x i.succ + w i.succ s.toNNReal) -
                (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
          (∀ w, 0 < R t x w) ∧ Integrable (R t x) (brownianInputLaw N W) ∧
          (∫ w, R t x w ∂brownianInputLaw N W) = 1) ∧
        ∃ K : ℝ≥0 → Kernel (TodaState N) (TodaState N),
          is_conservative_transition_semigroup N K ∧ has_toda_generator N ψ K ∧
          ∀ (t : ℝ≥0) (x : TodaState N), K t x =
            Measure.map (fun w : InputPaths N => fun i => x i + w i t)
              ((brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal (R t x w))) := by
  obtain ⟨ψ, hs, hψ, htransition⟩ := exists_smooth_whittaker_doob_semigroup N
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW
  obtain ⟨hcert, K, hsem, hK⟩ := htransition W hW
  refine ⟨hcert, K, hsem, ?_, hK⟩
  intro x f hf hfc
  obtain ⟨hfi, hval, _, _, _, _, hd⟩ :=
    toda_doob_dynkin_of_endpoint_law N ψ hs hψ W hW K hsem hK x f hf hfc
  exact ⟨hfi, _, hval x, hd⟩

end PathLaws.Polymer.OCY

end
