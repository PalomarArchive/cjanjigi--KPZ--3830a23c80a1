module

public import KPZErgodicity.Main.Busemann.CesaroLimitMarginals
public import KPZErgodicity.Frozen.Main.ExtendedBusemann.SignedRecoveryIntegrand
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Measurability of fixed-coordinate recovery for the future pair. -/

open MeasureTheory

namespace KPZErgodicity

/-- The fixed-coordinate recovery event is Borel measurable when its integrand is
jointly continuous. This is the parameter-integration step for
`finite_start_recovery_provider`. -/
theorem measurableSet_recovery_of_continuous {A : Type*} [TopologicalSpace A]
    [MeasurableSpace A] [BorelSpace A] (f : A × ℝ → ℝ)
    (hf : Continuous f) (b : A → ℝ) (hb : Continuous b) :
    MeasurableSet {a | Integrable (fun w => f (a, w)) ∧
      0 < (∫ w, f (a, w)) ∧ b a = Real.log (∫ w, f (a, w))} := by
  -- Continuity of each section reduces integrability to a finite norm integral.
  have hs (a : A) : AEStronglyMeasurable (fun w => f (a, w)) volume :=
    (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  have hi : MeasurableSet {a | Integrable (fun w => f (a, w))} := by
    have hm := hf.measurable.enorm.lintegral_prod_right' (ν := (volume : Measure ℝ))
    have heq : {a | Integrable (fun w => f (a, w))} =
        {a | (∫⁻ w, ‖f (a, w)‖ₑ) < ⊤} := by
      ext a
      simp only [Set.mem_ofPred_eq, Integrable, hs a, true_and, hasFiniteIntegral_iff_enorm]
    rw [heq]
    exact measurableSet_lt hm measurable_const
  -- Parameter integration makes both positivity and the logarithmic equality measurable.
  have hm : Measurable (fun a => ∫ w, f (a, w)) :=
    hf.measurable.stronglyMeasurable.integral_prod_right'.measurable
  exact hi.inter ((measurableSet_lt measurable_const hm).inter
    (measurableSet_eq_fun hb.measurable (Real.measurable_log.comp hm)))

/-- The fixed-coordinate future-pair recovery event is Borel measurable, by
`measurableSet_recovery_of_continuous` and the future-pair readouts. -/
theorem measurableSet_futurePair_recovery (T r s t x y : ℝ)
    (hTr : T ≤ r) (hTs : T ≤ s) (hTt : T ≤ t) (hrt : r < t) :
    MeasurableSet {p : FutureGreenCocycle T |
      Integrable (fun w : ℝ => p.1 ⟨⟨(r,w,t,y), hrt⟩, hTr⟩ *
        Real.exp (p.2 ((⟨s,hTs⟩,x),(⟨r,hTr⟩,w)))) ∧
      0 < (∫ w : ℝ, p.1 ⟨⟨(r,w,t,y), hrt⟩, hTr⟩ *
        Real.exp (p.2 ((⟨s,hTs⟩,x),(⟨r,hTr⟩,w)))) ∧
      p.2 ((⟨s,hTs⟩,x),(⟨t,hTt⟩,y)) = Real.log (∫ w : ℝ,
        p.1 ⟨⟨(r,w,t,y), hrt⟩, hTr⟩ *
        Real.exp (p.2 ((⟨s,hTs⟩,x),(⟨r,hTr⟩,w))))} := by
  -- Joint evaluation is continuous on the locally compact future domains.
  let : LocallyCompactSpace GreensCDRP.strictTimeOrderedQuadruples :=
    (isOpen_lt continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd))).locallyCompactSpace
  let : LocallyCompactSpace (BrownianFutureGreenDomain T) :=
    (isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val)).locallyCompactSpace
  let : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace
  refine measurableSet_recovery_of_continuous (fun q : FutureGreenCocycle T × ℝ => q.1.1 ⟨⟨(r,q.2,t,y), hrt⟩, hTr⟩ * Real.exp (q.1.2 ((⟨s,hTs⟩,x),(⟨r,hTr⟩,q.2)))) ?_ (fun p => p.2 ((⟨s,hTs⟩,x),(⟨t,hTt⟩,y))) ?_
  · apply Continuous.mul
    · exact continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk (by fun_prop))
    · apply Real.continuous_exp.comp
      exact continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk (by fun_prop))
  · exact (continuous_eval_const _).comp continuous_snd

/-- Fixed-coordinate recovery transfers along the future-pair law, by
`finite_start_recovery_provider`. -/
theorem futurePair_recovery_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (S T lam r s t x y : ℝ) (hST : S ≤ T) (hTr : T < r) (hTs : T < s)
    (hrt : r < t) (U : BrownianStartSample Ω → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam S (U p))
    {D : Set ℝ} (l : D) (ν : Measure (ExtendedSpace Ω D))
    (hlaw : ProbabilityTheory.IdentDistrib (extendedFuturePair Z T l)
      (fun p : BrownianStartSample Ω =>
        (brownianFutureGreen (Z p.1) T, finiteStartIncrements S T hST (U p))) ν (P.prod BM)) :
    ∀ᵐ p ∂ν, let g := signedRecoveryIntegrand (Z p.1) (extendedBusemann p l) s x r t y hrt
      Integrable g ∧ 0 < ∫ w, g w ∧
        extendedBusemann p l ((s,x),(t,y)) = Real.log (∫ w, g w) := by
  let hTt : T ≤ t := (hTr.trans hrt).le
  -- The finite-start provider gives the event for the chosen Brownian solution.
  have hfinite : ∀ᵐ p ∂P.prod BM,
      let q := (brownianFutureGreen (Z p.1) T, finiteStartIncrements S T hST (U p))
      Integrable (fun w : ℝ => q.1 ⟨⟨(r,w,t,y), hrt⟩, hTr.le⟩ *
        Real.exp (q.2 ((⟨s,hTs.le⟩,x),(⟨r,hTr.le⟩,w)))) ∧
      0 < (∫ w : ℝ, q.1 ⟨⟨(r,w,t,y), hrt⟩, hTr.le⟩ *
        Real.exp (q.2 ((⟨s,hTs.le⟩,x),(⟨r,hTr.le⟩,w)))) ∧
      q.2 ((⟨s,hTs.le⟩,x),(⟨t,hTt⟩,y)) = Real.log (∫ w : ℝ,
        q.1 ⟨⟨(r,w,t,y), hrt⟩, hTr.le⟩ *
        Real.exp (q.2 ((⟨s,hTs.le⟩,x),(⟨r,hTr.le⟩,w)))) := by
    filter_upwards [finite_start_recovery_provider P W hW Z hZ BM hBM S lam, hU] with p hp hu
    have h := hp (U p) hu r s t x y (hST.trans_lt hTr) hrt (hST.trans_lt hTs)
    simpa only [brownianFutureGreen, finiteStartIncrements, GreensCDRP.sheGreen,
      GreensCDRP.greenFunction, ContinuousMap.coe_mk] using h.2.2.2
  -- Transfer the measurable event, then unfold the actual extended readouts.
  have h := hlaw.symm.ae_snd (measurableSet_futurePair_recovery T r s t x y hTr.le hTs.le hTt hrt) hfinite
  filter_upwards [h] with p hp
  change Integrable (fun w => signedRecoveryIntegrand (Z p.1) (extendedBusemann p l) s x r t y hrt w) ∧ _ at *
  simpa only [extendedFuturePair, extendedFutureRestriction, extendedBusemann,
    signedRecoveryIntegrand, brownianFutureGreen, ContinuousMap.coe_mk] using hp

/-- For fixed real coordinates, the supplied extended future-pair law has
logarithmic and exponential recovery, by `futurePair_recovery_ae`. -/
theorem extended_dense_recovery_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    {D : Set ℝ} (U : BrownianStartFamily Ω)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (ν : Measure (ExtendedSpace Ω D))
    (hlaw : ∀ (T S : ℝ) (hST : S ≤ T) (l : D), ProbabilityTheory.IdentDistrib (extendedFuturePair Z T l)
      (fun p : BrownianStartSample Ω =>
        (brownianFutureGreen (Z p.1) T, finiteStartIncrements S T hST (U (S, l) p)))
      ν (P.prod BM))
    (l : D) (r s t x y : ℝ) (hrt : r < t) :
    ∀ᵐ p ∂extendedProbability ν,
      let g := signedRecoveryIntegrand (Z p.1) (extendedBusemann p l) s x r t y hrt
      Integrable g ∧ 0 < ∫ w, g w ∧
        extendedBusemann p l ((s,x),(t,y)) = Real.log (∫ w, g w) ∧
        Real.exp (extendedBusemann p l ((s,x),(t,y))) = ∫ w, g w := by
  -- Choose a finite start strictly before the cut, then use its exact future-pair law.
  let T := min r s - 1
  let S := T - 1
  have hST : S ≤ T := by dsimp [S]; linarith
  have hTr : T < r := by dsimp [T]; linarith [min_le_left r s]
  have hTs : T < s := by dsimp [T]; linarith [min_le_right r s]
  have h := futurePair_recovery_ae P W hW Z hZ BM hBM S T l r s t x y
    hST hTr hTs hrt (U (S, l)) (hU S l) l ν (hlaw T S hST l)
  -- Completion preserves the almost-everywhere filter of the supplied Borel law.
  change ∀ᵐ p ∂ν.completion, _
  rw [Measure.ae_completion]
  filter_upwards [h] with p hp
  exact ⟨hp.1, hp.2.1, hp.2.2, by rw [hp.2.2, Real.exp_log hp.2.1]⟩

/-- Recovery holds on one event for all dense slopes and rational coordinates,
by `extended_dense_recovery_ae`. -/
theorem extended_dense_rational_recovery_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    {D : Set ℝ} [Countable D] (U : BrownianStartFamily Ω)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (ν : Measure (ExtendedSpace Ω D))
    (hlaw : ∀ (T S : ℝ) (hST : S ≤ T) (l : D), ProbabilityTheory.IdentDistrib (extendedFuturePair Z T l)
      (fun p : BrownianStartSample Ω =>
        (brownianFutureGreen (Z p.1) T, finiteStartIncrements S T hST (U (S, l) p)))
      ν (P.prod BM)) :
    ∀ᵐ p ∂extendedProbability ν, ∀ (l : D) (r s t x y : ℚ)
      (hrt : (r : ℝ) < t),
      let g := signedRecoveryIntegrand (Z p.1) (extendedBusemann p l) s x r t y hrt
      Integrable g ∧ 0 < ∫ w, g w ∧
        extendedBusemann p l ((s,x),(t,y)) = Real.log (∫ w, g w) ∧
        Real.exp (extendedBusemann p l ((s,x),(t,y))) = ∫ w, g w := by
  -- Countable intersections precede the strict-time implication.
  apply ae_all_iff.mpr; intro l
  apply ae_all_iff.mpr; intro r
  apply ae_all_iff.mpr; intro s
  apply ae_all_iff.mpr; intro t
  apply ae_all_iff.mpr; intro x
  apply ae_all_iff.mpr; intro y
  by_cases hrt : (r : ℝ) < t
  · filter_upwards [extended_dense_recovery_ae P W hW Z hZ BM hBM U hU ν hlaw l r s t x y hrt] with p hp
    intro _
    exact hp
  · exact Filter.Eventually.of_forall (fun _ h => (hrt h).elim)

end KPZErgodicity
end
