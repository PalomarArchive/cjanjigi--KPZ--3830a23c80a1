module

public import PathLaws.Polymer.OCY.TodaDoobSemigroup
public import Mathlib.Probability.Kernel.CondDistrib

@[expose] public section

/-! # Restarting the full Toda Doob path

The normalized path density in Corwin–Hammond, `genthsec`, splits at a
fixed time. The resulting joint law retains the whole past and future arcs,
as required for the autonomous lower row in O’Connell, Section 8.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ContDiff Topology NNReal ENNReal

namespace PathLaws.Polymer.OCY

/-- Corwin–Hammond, `genthsec`: the literal normalized Toda Doob path measures
restart at deterministic times, with the same smooth Whittaker witness and
conservative endpoint semigroup. Both closed arcs include their endpoints;
either horizon may be zero. This supplies the autonomous path input used in
O’Connell, Section 8. -/
theorem exists_smooth_whittaker_doob_path_restart (N : ℕ) :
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
          is_conservative_transition_semigroup N K ∧
          (∀ (t : ℝ≥0) (x : TodaState N), K t x =
            Measure.map (fun w : InputPaths N => fun i => x i + w i t)
              ((brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal (R t x w)))) ∧
          let P := brownianInputLaw N W
          let Q := fun t x => P.withDensity (fun w => ENNReal.ofReal (R t x w))
          let E := EuclideanSpace ℝ (Fin (N + 1))
          let A := fun q : ℝ≥0 => C(Iic q, E)
          let X := fun (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) =>
            fun i => x i + w i t
          let S := fun (s q : ℝ≥0) (x : TodaState N) (w : InputPaths N) =>
            (⟨fun u => WithLp.toLp 2 (X (s + u.1) x w),
              (PiLp.continuous_toLp 2 (fun _ : Fin (N + 1) => ℝ)).comp
                (continuous_pi fun i => continuous_const.add
                  ((w i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ : A q)
          let e := fun (q : ℝ≥0) (p : A q) => fun i => p ⟨q, le_rfl⟩ i
          ∃ L : (q : ℝ≥0) → Kernel (TodaState N) (A q),
            (∀ q, IsMarkovKernel (L q)) ∧
            (∀ q y, L q y = (Q q y).map (S 0 q y)) ∧
            (∀ q y, (L q y).map (e q) = K q y) ∧
            ∀ (x : TodaState N) (s q : ℝ≥0),
              let U := S 0 s x
              let V := S s q x
              ∃ hQ : IsProbabilityMeasure (Q (s + q) x),
                letI := hQ
                ∃ C : Kernel (A s) (A q), IsMarkovKernel C ∧
                  (∀ p, C p = L q (e s p)) ∧
                  (Q (s + q) x).map (fun w => (U w, V w)) = ((Q s x).map U) ⊗ₘ C ∧
                  (Q (s + q) x).map U = (Q s x).map U ∧
                  condDistrib V U (Q (s + q) x) =ᵐ[(Q (s + q) x).map U] C := by
  classical
  -- Retain all certificates and the common semigroup from the accepted witness.
  obtain ⟨ψ, hs, hψ, hsemigroup⟩ := exists_smooth_whittaker_doob_semigroup N
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW
  obtain ⟨hcert, K, hsem, hK⟩ := hsemigroup W hW
  refine ⟨hcert, K, hsem, hK, ?_⟩
  let P := brownianInputLaw N W
  let E := EuclideanSpace ℝ (Fin (N + 1))
  let A := fun q : ℝ≥0 => C(Iic q, E)
  let X := fun (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) =>
    fun i => x i + w i t
  let S := fun (s q : ℝ≥0) (x : TodaState N) (w : InputPaths N) =>
    (⟨fun u => WithLp.toLp 2 (X (s + u.1) x w),
      (PiLp.continuous_toLp 2 (fun _ : Fin (N + 1) => ℝ)).comp
        (continuous_pi fun i => continuous_const.add
          ((w i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ : A q)
  let e := fun (q : ℝ≥0) (p : A q) => fun i => p ⟨q, le_rfl⟩ i
  let R := fun (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) =>
    Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin N,
      Real.exp ((x i.succ + w i.succ r.toNNReal) -
        (x i.castSucc + w i.castSucc r.toNNReal)))) * ψ (X t x w) / ψ x
  let Q := fun t x => P.withDensity (fun w => ENNReal.ofReal (R t x w))
  change ∃ L : (q : ℝ≥0) → Kernel (TodaState N) (A q),
    (∀ q, IsMarkovKernel (L q)) ∧ (∀ q y, L q y = (Q q y).map (S 0 q y)) ∧
    (∀ q y, (L q y).map (e q) = K q y) ∧ ∀ x s q,
      ∃ hQ : IsProbabilityMeasure (Q (s + q) x), letI := hQ
      ∃ C : Kernel (A s) (A q), IsMarkovKernel C ∧ (∀ p, C p = L q (e s p)) ∧
        (Q (s + q) x).map (fun w => (S 0 s x w, S s q x w)) =
          ((Q s x).map (S 0 s x)) ⊗ₘ C ∧
        (Q (s + q) x).map (S 0 s x) = (Q s x).map (S 0 s x) ∧
        condDistrib (S s q x) (S 0 s x) (Q (s + q) x) =ᵐ[
          (Q (s + q) x).map (S 0 s x)] C
  let T := fun (t : ℝ≥0) (y : TodaState N) (z : A t) =>
    ContinuousMap.const (Iic t) (WithLp.toLp 2 y) + z
  let J := fun (t : ℝ≥0) (y : TodaState N) (z : A t) =>
    ∫ u : Iic t, ∑ i : Fin N,
      Real.exp ((y i.succ + z u i.succ) - (y i.castSucc + z u i.castSucc))
      ∂occupationTimeMeasure t
  let Y := fun (t : ℝ≥0) (y : TodaState N) (z : A t) =>
    fun i => y i + z ⟨t, le_rfl⟩ i
  let D := fun (t : ℝ≥0) (y : TodaState N) (z : A t) =>
    Real.exp (-J t y z) * ψ (Y t y z) / ψ y
  -- Transport the continuous potential to the real interval in the literal R.
  have hJR (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) :
      J t x (FeynmanKacRegularityAux.vectorPathOn t w) =
        ∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin N,
          Real.exp ((x i.succ + w i.succ r.toNNReal) -
            (x i.castSucc + w i.castSucc r.toNNReal)) := by
    have he := (FeynmanKacRegularityAux.occupation_integral_eq_interval
      (fun r : ℝ => ∑ i : Fin N,
        Real.exp ((x i.succ + w i.succ r.toNNReal) -
          (x i.castSucc + w i.castSucc r.toNNReal))) (by fun_prop) t).2.2
    simpa only [J, A, E, FeynmanKacRegularityAux.vectorPathOn, brownianVectorEval,
      ContinuousMap.coe_mk, WithLp.ofLp_toLp, Real.toNNReal_coe] using he
  have hDR (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) :
      D t x (FeynmanKacRegularityAux.vectorPathOn t w) = R t x w := by
    dsimp only [D]
    rw [hJR]
    rfl
  have hYpath (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) :
      Y t x (FeynmanKacRegularityAux.vectorPathOn t w) = X t x w := rfl
  -- Joint measurability of the compact-path density and its translation.
  have hT (t : ℝ≥0) : Measurable (fun p : TodaState N × A t => T t p.1 p.2) := by
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    exact ((WithLp.measurable_toLp 2 (Fin (N + 1) → ℝ)).comp measurable_fst).add
      ((ContinuousMap.measurable_eval u).comp measurable_snd)
  have hY (t : ℝ≥0) : Measurable (fun p : TodaState N × A t => Y t p.1 p.2) := by
    apply Measurable.of_eval
    intro i
    exact ((measurable_pi_apply i).comp measurable_fst).add
      (((PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) i).comp
        ((continuous_eval_const (⟨t, le_rfl⟩ : Iic t)).comp continuous_snd)).measurable)
  have hJ (t : ℝ≥0) : Measurable (fun p : TodaState N × A t => J t p.1 p.2) := by
    have he (i : Fin (N + 1)) : Continuous (fun p : (TodaState N × A t) × Iic t =>
        p.1.1 i + p.1.2 p.2 i) :=
      ((continuous_apply i).comp continuous_fst.fst).add
        ((PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) i).comp
          (continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd)))
    have hc : Continuous (fun p : (TodaState N × A t) × Iic t =>
        ∑ i : Fin N, Real.exp ((p.1.1 i.succ + p.1.2 p.2 i.succ) -
          (p.1.1 i.castSucc + p.1.2 p.2 i.castSucc))) :=
      continuous_finsetSum _ fun i _ => ((he i.succ).sub (he i.castSucc)).rexp
    exact hc.stronglyMeasurable.integral_prod_right'.measurable
  have hD (t : ℝ≥0) : Measurable (fun p : TodaState N × A t => D t p.1 p.2) :=
    ((hJ t).neg.exp.mul (hs.continuous.measurable.comp (hY t))).div
      (hs.continuous.measurable.comp measurable_fst)
  have hpath (t : ℝ≥0) :=
    FeynmanKacRegularityAux.measurable_vectorPathOn (ι := Fin (N + 1)) t
  have hS (s q : ℝ≥0) : Measurable (fun p : TodaState N × InputPaths N => S s q p.1 p.2) := by
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    apply (WithLp.measurable_toLp 2 (Fin (N + 1) → ℝ)).comp
    exact Measurable.of_eval fun i =>
      ((measurable_pi_apply i).comp measurable_fst).add
        ((ContinuousMap.measurable_eval (s + u.1)).comp
          ((measurable_pi_apply i).comp measurable_snd))
  have hSt (s q : ℝ≥0) (x : TodaState N) : Measurable (S s q x) :=
    (hS s q).comp (measurable_const.prodMk measurable_id)
  have he (q : ℝ≥0) : Measurable (e q) :=
    Measurable.of_eval fun i =>
      (PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) i).measurable.comp
        (ContinuousMap.measurable_eval (⟨q, le_rfl⟩ : Iic q))
  have hR (t : ℝ≥0) : Measurable (fun p : TodaState N × InputPaths N => R t p.1 p.2) := by
    have hm := (hD t).comp (measurable_fst.prodMk ((hpath t).comp measurable_snd))
    have heq : (fun p : TodaState N × InputPaths N =>
        D t p.1 (FeynmanKacRegularityAux.vectorPathOn t p.2)) =
        (fun p => R t p.1 p.2) := funext fun p => hDR t p.1 p.2
    change Measurable (fun p : TodaState N × InputPaths N =>
      D t p.1 (FeynmanKacRegularityAux.vectorPathOn t p.2)) at hm
    rwa [heq] at hm
  have hRt (t : ℝ≥0) (x : TodaState N) : Measurable (R t x) := by
    have hm := (hR t).comp (measurable_const.prodMk measurable_id :
      Measurable (fun w : InputPaths N => (x, w)))
    exact hm
  -- Mean one and positivity make the actual normalized weighted laws probabilities.
  have hQ (t : ℝ≥0) (x : TodaState N) : IsProbabilityMeasure (Q t x) := by
    constructor
    change P.withDensity (fun w => ENNReal.ofReal (R t x w)) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hcert x t).2.2.1
        (ae_of_all _ fun w => ((hcert x t).2.1 w).le),
      (hcert x t).2.2.2, ENNReal.ofReal_one]
  let M := fun (q : ℝ≥0) (y : TodaState N) => (Q q y).map (S 0 q y)
  -- Evaluate Borel arc sets by a lower integral over the fixed reference law.
  have hM (q : ℝ≥0) : Measurable (M q) := by
    apply Measure.measurable_of_measurable_coe
    intro B hB
    have hf : Measurable (fun p : TodaState N × InputPaths N =>
        ENNReal.ofReal (R q p.1 p.2) * B.indicator (fun _ => (1 : ℝ≥0∞)) (S 0 q p.1 p.2)) :=
      (hR q).ennreal_ofReal.mul ((measurable_const.indicator hB).comp (hS 0 q))
    have hm (y : TodaState N) : M q y B = ∫⁻ w,
        ENNReal.ofReal (R q y w) * B.indicator (fun _ => (1 : ℝ≥0∞)) (S 0 q y w) ∂P := by
      rw [show M q y = (P.withDensity (fun w => ENNReal.ofReal (R q y w))).map
        (S 0 q y) from rfl, Measure.map_apply (hSt 0 q y) hB,
        withDensity_apply _ (hSt 0 q y hB), ← lintegral_indicator (hSt 0 q y hB)]
      apply lintegral_congr
      intro w
      by_cases hw : S 0 q y w ∈ B <;> simp only [Set.indicator_apply,
        Set.mem_preimage, hw, ite_true, ite_false, mul_one, mul_zero]
    convert hf.lintegral_prod_right' (ν := P) using 1
    exact funext hm
  let L : (q : ℝ≥0) → Kernel (TodaState N) (A q) := fun q => ⟨M q, hM q⟩
  have hL (q : ℝ≥0) : IsMarkovKernel (L q) := by
    constructor
    intro y
    have := hQ q y
    change IsProbabilityMeasure ((Q q y).map (S 0 q y))
    infer_instance
  refine ⟨L, hL, fun _ _ => rfl, ?_, ?_⟩
  · intro q y
    change ((Q q y).map (S 0 q y)).map (e q) = K q y
    rw [Measure.map_map (he q) (hSt 0 q y), hK]
    congr 1
    funext w i
    exact congrArg (fun t => y i + w i t) (zero_add q)
  intro x s q
  refine ⟨hQ (s + q) x, ?_⟩
  have := hQ (s + q) x
  have := hQ s x
  have := hL q
  let U := S 0 s x
  let V := S s q x
  let C := (L q).comap (e s) (he s)
  have hC : IsMarkovKernel C := inferInstance
  refine ⟨C, hC, fun _ => rfl, ?_⟩
  let Z := FeynmanKacRegularityAux.vectorIncrementPathOn (ι := Fin (N + 1)) s q
  let g := fun w : InputPaths N => ENNReal.ofReal (R s x w)
  let ℱ := brownianVectorNaturalFiltration (ι := Fin (N + 1))
  have hB : IsBrownianVectorOn ℱ 1 (s + q)
      (fun u w => brownianVectorEval u.1 w) P :=
    isBrownianVectorOn_pi_provider (fun _ : Fin (N + 1) => W) (fun _ => hW) (s + q)
  have hZ : Measurable Z := FeynmanKacRegularityAux.measurable_vectorIncrementPathOn s q
  obtain ⟨hlaw, hindep⟩ :=
    FeynmanKacRegularityAux.vectorIncrementPathOn_law_indep hB s q le_rfl
  -- The whole prefix, its endpoint and its density belong to the natural past.
  have hpast : Measurable[ℱ s]
      (FeynmanKacRegularityAux.vectorPathOn (ι := Fin (N + 1)) s) := by
    let : MeasurableSpace (InputPaths N) := ℱ s
    exact ContinuousMap.measurable_iff_eval.2 fun u =>
      (hB.adapted ⟨u.1, u.2.trans (show s ≤ s + q from le_self_add)⟩).mono
        (ℱ.mono u.2) le_rfl
  have hU : Measurable[ℱ s] U := by
    have hm := (hT s).comp (measurable_const.prodMk hpast :
      Measurable[ℱ s] (fun w : InputPaths N =>
        (x, FeynmanKacRegularityAux.vectorPathOn s w)))
    convert hm using 1
    funext w
    apply ContinuousMap.ext
    intro u
    simp only [U, S, X, T, ContinuousMap.coe_mk, zero_add]
    rfl
  have heU (w : InputPaths N) : e s (U w) = X s x w := by
    funext i
    exact congrArg (fun t => x i + w i t) (zero_add s)
  have hg : Measurable[ℱ s] g := by
    let V₀ : C(E, ℝ) := ⟨fun z => ∑ i : Fin N, Real.exp (z i.succ - z i.castSucc),
      continuous_finsetSum _ fun i _ =>
        ((PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) i.succ).sub
          (PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) i.castSucc)).rexp⟩
    have hi := (FeynmanKacRegularityAux.measurable_continuousPathIntegral V₀ s
      (WithLp.toLp 2 x)).comp hpast
    have hm := (hi.neg.exp.mul
      (hs.continuous.measurable.comp ((he s).comp hU))).div_const (ψ x)
    have hr : Measurable[ℱ s] (fun w => R s x w) := by
      convert hm using 1
      funext w
      rw [← hDR]
      change D s x (FeynmanKacRegularityAux.vectorPathOn s w) =
        Real.exp (-(∫ u : Iic s, V₀ (WithLp.toLp 2 x +
          FeynmanKacRegularityAux.vectorPathOn s w u) ∂occupationTimeMeasure s)) *
          ψ (e s (U w)) / ψ x
      rw [heU]
      rfl
    exact hr.ennreal_ofReal
  -- Split the continuous running potential on the actual compact time carriers.
  have hsplit (w : InputPaths N) :
      J (s + q) x (FeynmanKacRegularityAux.vectorPathOn (s + q) w) =
        J s x (FeynmanKacRegularityAux.vectorPathOn s w) + J q (e s (U w)) (Z w) := by
    rw [heU]
    have hh := FeynmanKacRegularityAux.integral_prefix_add_interval
      (fun u : Iic (s + q) => ∑ i : Fin N,
        Real.exp ((x i.succ + w i.succ u.1) - (x i.castSucc + w i.castSucc u.1)))
      ((hcert x (s + q)).1 w).1
      ⟨s, (show s ≤ s + q from le_self_add)⟩ ⟨s + q, le_rfl⟩
      (show s ≤ s + q from le_self_add)
    have htime :
        J (s + q) x (FeynmanKacRegularityAux.vectorPathOn (s + q) w) =
          J s x (FeynmanKacRegularityAux.vectorPathOn s w) +
          ∫ u : Iic q, ∑ i : Fin N,
            Real.exp ((x i.succ + w i.succ (s + u.1)) -
              (x i.castSucc + w i.castSucc (s + u.1))) ∂occupationTimeMeasure q := by
      convert! hh using 1
      simp only [OccupationExponential.prefixTime, OccupationExponential.intervalTime]
      exact congrArg (fun r : ℝ≥0 =>
        J s x (FeynmanKacRegularityAux.vectorPathOn s w) +
        ∫ u : Iic r, ∑ i : Fin N,
          Real.exp ((x i.succ + w i.succ (s + u.1)) -
            (x i.castSucc + w i.castSucc (s + u.1))) ∂occupationTimeMeasure r)
        (add_tsub_cancel_left s q).symm
    rw [htime]
    congr 1
    apply integral_congr_ae
    apply ae_of_all
    intro u
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    change (x i.succ + w i.succ (s + u.1)) -
        (x i.castSucc + w i.castSucc (s + u.1)) =
      (x i.succ + w i.succ s + (w i.succ (s + u.1) - w i.succ s)) -
        (x i.castSucc + w i.castSucc s + (w i.castSucc (s + u.1) - w i.castSucc s))
    ring
  have hterminal (w : InputPaths N) : Y q (e s (U w)) (Z w) = X (s + q) x w := by
    rw [heU]
    funext i
    change x i + w i s + (w i (s + q) - w i s) = x i + w i (s + q)
    ring
  have hfuture (w : InputPaths N) : T q (e s (U w)) (Z w) = V w := by
    apply ContinuousMap.ext
    intro u
    apply PiLp.ext
    intro i
    change e s (U w) i + (w i (s + u.1) - w i s) = x i + w i (s + u.1)
    rw [heU]
    change x i + w i s + (w i (s + u.1) - w i s) = _
    ring
  -- Positivity cancels the common intermediate Whittaker value.
  have hdensity (w : InputPaths N) :
      R (s + q) x w = R s x w * D q (e s (U w)) (Z w) := by
    rw [← hDR, ← hDR]
    dsimp only [D]
    rw [hsplit, neg_add, Real.exp_add, hterminal, hYpath]
    change _ = (_ * ψ (X s x w) / ψ x) * (_ * ψ (X (s + q) x w) / ψ (e s (U w)))
    rw [heU]
    field_simp [ne_of_gt (hψ (X s x w)).2.1]
  -- Test arbitrary measurable functions on the pair of complete arcs.
  have hjoint : (Q (s + q) x).map (fun w => (U w, V w)) = ((Q s x).map U) ⊗ₘ C := by
    apply Measure.ext_of_lintegral
    intro H hH
    let f : A s × A q → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (D q (e s p.1) p.2) * H (p.1, T q (e s p.1) p.2)
    have hm : Measurable (fun p : A s × A q => (e s p.1, p.2)) :=
      ((he s).comp measurable_fst).prodMk measurable_snd
    have hf : Measurable f :=
      ((hD q).comp hm).ennreal_ofReal.mul
        (hH.comp (measurable_fst.prodMk ((hT q).comp hm)))
    have hfreeze := OccupationExponentialAux.lintegral_freeze_independent
      (ℱ.le s) hU hZ hindep f hf g hg
    have hinner (p : A s) : (∫⁻ z, f (p, z) ∂P.map Z) = ∫⁻ v, H (p, v) ∂C p := by
      rw [hlaw.map_eq, lintegral_map (μ := P) (f := fun z => f (p, z))
        (hf.comp (measurable_const.prodMk measurable_id)) (hpath q)]
      change _ = ∫⁻ v, H (p, v) ∂(Q q (e s p)).map (S 0 q (e s p))
      rw [lintegral_map (f := fun v => H (p, v))
        (hH.comp (measurable_const.prodMk measurable_id))
        (hSt 0 q (e s p)), lintegral_withDensity_eq_lintegral_mul P
          (g := fun w => H (p, S 0 q (e s p) w)) (hRt q (e s p)).ennreal_ofReal
          ((hH.comp (measurable_const.prodMk measurable_id)).comp (hSt 0 q (e s p)))]
      apply lintegral_congr
      intro w
      dsimp only [f, Pi.mul_apply]
      rw [hDR]
      refine congrArg (fun v : A q => ENNReal.ofReal (R q (e s p) w) * H (p, v)) ?_
      apply ContinuousMap.ext
      intro u
      simp only [T, S, X, ContinuousMap.coe_mk, zero_add]
      rfl
    calc
      _ = ∫⁻ w, g w * f (U w, Z w) ∂P := by
        rw [lintegral_map hH ((hSt 0 s x).prodMk (hSt s q x)),
          lintegral_withDensity_eq_lintegral_mul P
            (g := fun w => H (U w, V w)) (hRt (s + q) x).ennreal_ofReal
            (hH.comp ((hSt 0 s x).prodMk (hSt s q x)))]
        apply lintegral_congr
        intro w
        dsimp only [Pi.mul_apply, g, f]
        rw [hdensity, ENNReal.ofReal_mul ((hcert x s).2.1 w).le, hfuture, mul_assoc]
      _ = ∫⁻ w, g w * (∫⁻ v, H (U w, v) ∂C (U w)) ∂P := by
        rw [hfreeze]
        simp_rw [hinner]
      _ = _ := by
        rw [Measure.lintegral_compProd hH,
          lintegral_map (hH.lintegral_kernel_prod_right' (κ := C)) (hSt 0 s x),
          lintegral_withDensity_eq_lintegral_mul P
            (g := fun w => ∫⁻ v, H (U w, v) ∂C (U w)) (hRt s x).ennreal_ofReal
            ((hH.lintegral_kernel_prod_right' (κ := C)).comp (hSt 0 s x))]
        rfl
  -- The first marginal gives prefix consistency, then uniqueness gives the conditional law.
  have hprefix : (Q (s + q) x).map U = (Q s x).map U := by
    have hh := congrArg Measure.fst hjoint
    rw [Measure.fst_map_prodMk (hSt 0 s x) (hSt s q x), Measure.fst_compProd] at hh
    exact hh
  have hjoint' : (Q (s + q) x).map (fun w => (U w, V w)) =
      ((Q (s + q) x).map U) ⊗ₘ C := by rw [hprefix]; exact hjoint
  exact ⟨hjoint, hprefix,
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (hSt 0 s x) (hSt s q x) hjoint'⟩

end PathLaws.Polymer.OCY

end
