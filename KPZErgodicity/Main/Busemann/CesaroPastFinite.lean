module

public import KPZErgodicity.Main.Busemann.BrownianRestartProofsAux

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZErgodicity

private theorem past_height {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (A : KPZInvariance.Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P A.W Z)
    (S a : ℝ) (hSa : S < a) (lam t x : ℝ) (hSt : S ≤ t) (hta : t ≤ a)
    (U : Ω → BrownianStartSolution) (hU : Measurable U)
    (hu : ∀ᵐ p ∂P, is_brownian_start_solution (Z p) (A.B p) lam S (U p)) :
    Measurable[KPZInvariance.initialPastSigma P A.W A.B S a hSa]
      (fun p => brownianStartValue S (U p) t hSt x) := by
  let B := A.B
  have hB : Measurable[KPZInvariance.initialPastSigma P A.W B S a hSa] B := (comap_measurable B).mono le_sup_left le_rfl
  have hnull : GreensCDRP.nullSigmaAlgebra P ≤ KPZInvariance.initialPastSigma P A.W B S a hSa :=
    (GreensCDRP.nullSigmaAlgebra_le_noiseSigma P A.W _ _ _).trans le_sup_right
  have hactual : Measurable (fun p => brownianStartValue S (U p) t hSt x) := by
    exact (ContinuousMap.measurable_eval _).comp (measurable_subtype_coe.comp hU)
  rcases eq_or_lt_of_le hSt with rfl | hlt
  · -- The initial value is the Brownian exponential profile.
    apply GreensCDRP.measurable_of_ae_eq_of_nullSigmaAlgebra_le P hnull
      (show Measurable[KPZInvariance.initialPastSigma P A.W B S a hSa]
        (fun p => Real.exp (B p x + lam * x)) from
        (((ContinuousMap.measurable_eval x).comp hB).add measurable_const).exp) hactual
    filter_upwards [hu] with p hp
    have hx := hp.1 x
    change (U p).1 (⟨0, le_rfl⟩, x) = Real.exp (B p x + lam * x) at hx
    simpa only [brownianStartValue, sub_self] using hx
  · -- Joint measurability of the Green field and Brownian input gives the integral.
    have hzjoint := GreensCDRP.measurable_noiseSigma_rnField P A.W Z hZ S t hlt
    rw [← BorelSpace.measurable_eq] at hzjoint
    have hband : GreensCDRP.noiseSigma P A.W (S : EReal) (t : EReal)
        (EReal.coe_lt_coe_iff.2 hlt) ≤ KPZInvariance.initialPastSigma P A.W B S a hSa :=
      (GreensCDRP.noiseSigma_mono P A.W _ _ le_rfl
        (EReal.coe_le_coe_iff.2 hta)).trans le_sup_right
    have hint : Measurable[KPZInvariance.initialPastSigma P A.W B S a hSa] (fun p => ∫ y, GreensCDRP.greenFunction (Z p) 1 S y t x hlt *
        Real.exp (A.B p y + lam * y)) := by
      let : MeasurableSpace Ω := KPZInvariance.initialPastSigma P A.W B S a hSa
      have hz : Measurable (fun q : Ω × ℝ => Z q.1 (⟨(S, q.2, t, x), hlt.le⟩, 1)) :=
        hzjoint.comp ((measurable_fst.mono le_rfl hband).prodMk
          (measurable_const.prodMk (measurable_const.prodMk measurable_snd)))
      have hb : Measurable (fun q : Ω × ℝ => Real.exp (B q.1 q.2 + lam * q.2)) :=
        ((continuous_eval.measurable.comp ((hB.comp measurable_fst).prodMk measurable_snd)).add
          (measurable_const.mul measurable_snd)).exp
      have hh : Measurable (fun q : Ω × ℝ => GreensCDRP.heat (t - S) (x - q.2)) := by
        unfold GreensCDRP.heat
        exact (measurable_const.mul
          ((measurable_const.sub measurable_snd).pow_const 2 |>.neg |>.div_const _).exp).mul
          measurable_const
      exact ((hh.mul hz).mul hb).stronglyMeasurable.integral_prod_right'.measurable
    -- The physical solution identifies the actual representative with the integral a.e.
    apply GreensCDRP.measurable_of_ae_eq_of_nullSigmaAlgebra_le P hnull hint hactual
    filter_upwards [hu] with p hp
    exact (brownianStartValue_solution (Z p) (A.B p) lam S (U p) hp t hlt x).2.2.2.2.2.2

/-- Finite-start log differences are measurable in the completed initial/past
join and independent of future noise, by `indep_initialPastSigma_noiseSigma_future_provider`
and `brownianStartValue_solution`. -/
theorem finite_start_past_vector_indep_future
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartFamily Ω)
    (hU : Measurable (fun q : (ℝ × ℝ) × BrownianStartSample Ω => U q.1 q.2))
    (hu : ∀ S lam : ℝ, ∀ᵐ p ∂P.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (S a : ℝ) (hSa : S < a) (n : ℕ) (lam t₁ t₂ x₁ x₂ : Fin n → ℝ)
    (hs₁ : ∀ i, S ≤ t₁ i) (ha₁ : ∀ i, t₁ i ≤ a)
    (hs₂ : ∀ i, S ≤ t₂ i) (ha₂ : ∀ i, t₂ i ≤ a) :
    letI : MeasurableSpace (BrownianStartSample Ω) :=
      @NullMeasurableSpace.instMeasurableSpace (BrownianStartSample Ω) inferInstance (P.prod BM)
    Measurable[KPZInvariance.initialPastSigma (P.prod BM).completion
      (fun h p => W h p.1) Prod.snd S a hSa]
      (fun p i => Real.log (brownianStartValue S (U (S, lam i) p) (t₂ i) (hs₂ i) (x₂ i)) -
        Real.log (brownianStartValue S (U (S, lam i) p) (t₁ i) (hs₁ i) (x₁ i))) ∧
    IndepFun (fun p i => Real.log (brownianStartValue S (U (S, lam i) p) (t₂ i) (hs₂ i) (x₂ i)) -
        Real.log (brownianStartValue S (U (S, lam i) p) (t₁ i) (hs₁ i) (x₁ i)))
      (KPZInvariance.futureNoise (fun h p => W h p.1) a) (P.prod BM).completion := by
  -- Complete the product while retaining its Brownian and noise coordinates.
  have hsetup := completed_brownian_setting_of_transport brownianRestartGreenTransport
    P W hW Z hZ BM hBM
  have hUraw (l : ℝ) : Measurable (fun p => U (S, l) p) :=
    hU.comp (measurable_const.prodMk measurable_id)
  let μ₀ := P.prod BM
  let mc := @NullMeasurableSpace.instMeasurableSpace (BrownianStartSample Ω) inferInstance μ₀
  let μc := μ₀.completion
  have hprobc : IsProbabilityMeasure μc := ⟨measure_univ (μ := μ₀)⟩
  let : MeasurableSpace (BrownianStartSample Ω) := mc
  let : IsProbabilityMeasure μc := hprobc
  let : μc.IsComplete := Measure.completion.isComplete μ₀
  obtain ⟨A, hAw, hAb, hAZ⟩ := hsetup
  have hmU (l : ℝ) : Measurable (fun p => U (S, l) p) := by
    exact fun _ hs => ((hUraw l) hs).nullMeasurableSet
  have hphys (l : ℝ) : ∀ᵐ p ∂μc,
      is_brownian_start_solution (Z p.1) (A.B p) l S (U (S, l) p) := by
    rw [hAb]
    exact hu S l
  -- Both endpoint heights are measurable, so their log differences are jointly measurable.
  have hm : Measurable[KPZInvariance.initialPastSigma μc A.W A.B S a hSa]
      (fun p i => Real.log (brownianStartValue S (U (S, lam i) p) (t₂ i) (hs₂ i) (x₂ i)) -
        Real.log (brownianStartValue S (U (S, lam i) p) (t₁ i) (hs₁ i) (x₁ i))) := by
    have hcoord (i : Fin n) : Measurable[KPZInvariance.initialPastSigma μc A.W A.B S a hSa]
      (fun p => Real.log (brownianStartValue S (U (S, lam i) p) (t₂ i) (hs₂ i) (x₂ i)) -
        Real.log (brownianStartValue S (U (S, lam i) p) (t₁ i) (hs₁ i) (x₁ i))) := by
      exact ((past_height μc A (fun p => Z p.1) hAZ S a hSa (lam i) (t₂ i) (x₂ i)
        (hs₂ i) (ha₂ i) _ (hmU _) (hphys _)).log).sub
        ((past_height μc A (fun p => Z p.1) hAZ S a hSa (lam i) (t₁ i) (x₁ i)
        (hs₁ i) (ha₁ i) _ (hmU _) (hphys _)).log)
    exact (@measurable_pi_iff _ _ _ (KPZInvariance.initialPastSigma μc A.W A.B S a hSa) _ _).mpr hcoord
  -- Independence passes to the measurable vector and the original future vector.
  have hi := indep_of_indep_of_le_left
    (indep_of_indep_of_le_right
      (KPZInvariance.indep_initialPastSigma_noiseSigma_future_provider μc A S a hSa)
      (KPZInvariance.measurable_noiseSigma_futureNoise_provider μc A.W a).comap_le) hm.comap_le
  rw [hAw, hAb] at hm
  rw [hAw] at hi
  exact ⟨hm, hi⟩

end KPZErgodicity
