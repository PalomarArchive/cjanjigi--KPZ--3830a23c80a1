module

public import PathLaws.Frozen.BI.P10bBridgeOccupation.IntervalPathOnNonnegTime

public import PathLaws.Brownian.BridgeOccupationAux
public import PathLaws.Brownian.OccupationExponential

@[expose] public section

/-!
# Brownian bridge occupation

Time-carrier and first-half density interfaces for [BI-4.3].
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

universe u

namespace PathLaws

example {E : Type u} [TopologicalSpace E] {T : ℝ≥0}
    (X : C(Set.Icc (0 : ℝ) (T : ℝ), E)) (v : Set.Iic T) :
    intervalPathOnNonnegTime X v =
      X ⟨(v.1 : ℝ), v.1.coe_nonneg, v.2⟩ := rfl

/-- Finite occupation on an interval path is equivalent to time integrability.
On that domain the P7 occupation and exponential are the ordinary real time
integrals used for the overlap in [BI-4.3]. The time measure on the real interval
is the pullback of Lebesgue measure by its inclusion into the line. -/
theorem potentialOccupation_intervalPath_real_formula_provider
    {T : ℝ≥0} (V : ℝ → ℝ≥0) (hV : Measurable V)
    (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :
    (potentialOccupation V (intervalPathOnNonnegTime X) ≠ ⊤ ↔
      Integrable (fun v => (V (X v) : ℝ))
        ((volume : Measure ℝ).comap
          (fun v : Set.Icc (0 : ℝ) (T : ℝ) => (v : ℝ)))) ∧
    (potentialOccupation V (intervalPathOnNonnegTime X) ≠ ⊤ →
      Integrable (fun v => (V (X v) : ℝ))
        ((volume : Measure ℝ).comap
          (fun v : Set.Icc (0 : ℝ) (T : ℝ) => (v : ℝ))) ∧
      potentialOccupation V (intervalPathOnNonnegTime X) =
        ENNReal.ofReal (∫ v, (V (X v) : ℝ)
          ∂((volume : Measure ℝ).comap
            (fun v : Set.Icc (0 : ℝ) (T : ℝ) => (v : ℝ)))) ∧
      ∀ α : ℝ≥0,
        potentialOccupationExponential α V (intervalPathOnNonnegTime X) =
          ENNReal.ofReal (Real.exp ((α : ℝ) * ∫ v, (V (X v) : ℝ)
            ∂((volume : Measure ℝ).comap
              (fun v : Set.Icc (0 : ℝ) (T : ℝ) => (v : ℝ)))))) := by
  let e : Set.Iic T → Set.Icc (0 : ℝ) (T : ℝ) :=
    fun v => ⟨(v.1 : ℝ), v.1.coe_nonneg, v.2⟩
  have he : MeasurableEmbedding e := by
    apply Continuous.measurableEmbedding (show Continuous e by fun_prop)
    intro v w hvw
    apply Subtype.ext
    exact NNReal.coe_injective (congrArg (fun z : Set.Icc (0 : ℝ) (T : ℝ) => z.1) hvw)
  have hemap : (occupationTimeMeasure T).map e =
      (volume : Measure ℝ).comap
        (fun v : Set.Icc (0 : ℝ) (T : ℝ) => (v : ℝ)) := by
    apply (MeasurableEmbedding.subtype_coe measurableSet_Icc).map_injective
    rw [Measure.map_map measurable_subtype_coe he.measurable]
    change (occupationTimeMeasure T).map (fun u : Set.Iic T => (u.1 : ℝ)) = _
    rw [map_occupationTimeMeasure_provider, map_comap_subtype_coe measurableSet_Icc]
  have hp : MeasurePreserving e (occupationTimeMeasure T)
      ((volume : Measure ℝ).comap
        (fun v : Set.Icc (0 : ℝ) (T : ℝ) => (v : ℝ))) := ⟨he.measurable, hemap⟩
  have hi := hp.integrable_comp_emb he (g := fun v => (V (X v) : ℝ))
  have hint := hp.integral_comp he (fun v => (V (X v) : ℝ))
  have h := potentialOccupation_real_formula_provider V hV
    (intervalPathOnNonnegTime X) (intervalPathOnNonnegTime X).continuous.measurable
  change (Integrable (fun v => (V (X (e v)) : ℝ)) (occupationTimeMeasure T) ↔ _) at hi
  change (∫ v, (V (X (e v)) : ℝ) ∂occupationTimeMeasure T) = _ at hint
  change (potentialOccupation V (intervalPathOnNonnegTime X) ≠ ⊤ ↔ _) ∧ _
  constructor
  · exact h.1.trans hi
  · intro hfin
    obtain ⟨hInt, hOcc, hExp⟩ := h.2 hfin
    exact ⟨hi.mp hInt, hOcc.trans (congrArg ENNReal.ofReal hint),
      fun α => (hExp α).trans (congrArg (fun z : ℝ => ENNReal.ofReal (Real.exp ((α : ℝ) * z))) hint)⟩

/-- The law of the first half of a centered bridge is dominated by `sqrt 2`
times the Brownian law with the same variance rate. This is the first-half
density estimate in [BI-4.3]; the full density formula is P10A's
`map_prefixPath_brownianBridgeLaw_eq_withDensity_provider`. -/
theorem map_first_half_brownianBridgeLaw_le_provider
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun v w => w v) (W : Measure C(ℝ≥0, ℝ)))
    (v T : ℝ≥0) (hv : 0 < v) (hT : (0 : ℝ) < (T : ℝ)) :
    (brownianBridgeLaw hT 0 0 (scaledPathLaw v W) :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).map
        (prefixPath (half_le_self (show (0 : ℝ≥0) ≤ T from zero_le))) ≤
    ENNReal.ofReal (Real.sqrt 2) •
      ((scaledPathLaw v W : Measure C(ℝ≥0, ℝ)).map
        (brownianSegment (T / 2) 0)) := by
  have ha : T / 2 < T := by exact half_lt_self (NNReal.coe_pos.mp hT)
  have hratio : (T : ℝ) / ((T - T / 2 : ℝ≥0) : ℝ) = 2 := by
    rw [NNReal.coe_sub (half_le_self (show (0 : ℝ≥0) ≤ T from zero_le)), NNReal.coe_div, NNReal.coe_ofNat]
    field_simp
    ring
  have hp : Measurable (prefixPath ha.le) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact ContinuousMap.measurable_eval _
  -- Test the prefix domination estimate on measurable events.
  refine Measure.le_intro fun s hs _ => ?_
  have h := lintegral_prefix_brownianBridgeLaw_le_provider W hW v T (T / 2)
    hv hT ha (s.indicator (fun _ => (1 : ℝ≥0∞))) (measurable_const.indicator hs)
  rw [hratio] at h
  rw [← lintegral_map (measurable_const.indicator hs) hp,
    ← lintegral_map (measurable_const.indicator hs) (measurable_segment (T / 2) 0)] at h
  simpa only [lintegral_indicator hs, lintegral_one, Measure.restrict_apply_univ,
    Measure.smul_apply, smul_eq_mul] using h

private theorem measurable_prefixPath {T a : ℝ≥0} (ha : a ≤ T) :
    Measurable (prefixPath ha) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact ContinuousMap.measurable_eval _

private theorem measurable_reverseIntervalPath (T : ℝ≥0) :
    Measurable (reverseIntervalPath 0 (T : ℝ)) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro u
  exact ContinuousMap.measurable_eval _

private theorem measurable_intervalOccupation {T : ℝ≥0}
    (V : ℝ → ℝ≥0) (hV : Measurable V) (α : ℝ≥0) :
    Measurable (fun X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
      potentialOccupation V (intervalPathOnNonnegTime X)) ∧
    Measurable (fun X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
      potentialOccupationExponential α V (intervalPathOnNonnegTime X)) := by
  apply measurable_potentialOccupation_provider V hV
  change Measurable (fun p : Set.Iic T × C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
    p.2 ⟨(p.1.1 : ℝ), p.1.1.coe_nonneg, p.1.2⟩)
  fun_prop

private theorem occupation_half_split {T : ℝ≥0} (V : ℝ → ℝ≥0) (hV : Measurable V)
    (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) :
    potentialOccupation V (intervalPathOnNonnegTime X) =
      potentialOccupation V (intervalPathOnNonnegTime
        (prefixPath (half_le_self (show (0 : ℝ≥0) ≤ T from zero_le)) X)) +
      potentialOccupation V (intervalPathOnNonnegTime
        (prefixPath (half_le_self (show (0 : ℝ≥0) ≤ T from zero_le))
          (reverseIntervalPath 0 (T : ℝ) X))) := by
  have h := BridgeOccupationAux.lintegral_half_split T
    (fun u => (V (intervalPathOnNonnegTime X u) : ℝ≥0∞))
    (hV.comp (intervalPathOnNonnegTime X).continuous.measurable).coe_nnreal_ennreal
  change potentialOccupation V (intervalPathOnNonnegTime X) = _ at h
  rw [h]
  apply congrArg₂ (fun x y : ℝ≥0∞ => x + y)
  · rfl
  symm
  apply lintegral_congr
  intro u
  congr 2
  apply congrArg X
  apply Subtype.ext
  change (0 : ℝ) + (T : ℝ) - (u.1 : ℝ) = ((T - u.1 : ℝ≥0) : ℝ)
  rw [NNReal.coe_sub (u.2.trans (half_le_self (show (0 : ℝ≥0) ≤ T from zero_le))), zero_add]

private theorem bridge_half_bound
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun t w => w t) (W : Measure C(ℝ≥0, ℝ)))
    (T : ℝ≥0) (hT : (0 : ℝ) < (T : ℝ))
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ y : ℝ, (V y : ℝ≥0∞)) = 1) (α : ℝ≥0) :
    (∀ᵐ X ∂(brownianBridgeLaw hT 0 0 (scaledPathLaw 2 W) :
        Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)),
      potentialOccupation V (intervalPathOnNonnegTime
        (prefixPath (half_le_self (show (0 : ℝ≥0) ≤ T from zero_le)) X)) ≠ ⊤) ∧
    (∫⁻ X, potentialOccupationExponential α V (intervalPathOnNonnegTime
        (prefixPath (half_le_self (show (0 : ℝ≥0) ≤ T from zero_le)) X))
      ∂(brownianBridgeLaw hT 0 0 (scaledPathLaw 2 W) :
        Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) ≤
      ENNReal.ofReal (Real.sqrt 2 * occupationExponentialBound (T / 2) α) := by
  let ha : T / 2 ≤ T := half_le_self (show (0 : ℝ≥0) ≤ T from zero_le)
  let μ := (brownianBridgeLaw hT 0 0 (scaledPathLaw 2 W) :
    Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
  let ν := (scaledPathLaw 2 W : Measure C(ℝ≥0, ℝ))
  let F := fun X : C(Set.Icc (0 : ℝ) ((T / 2 : ℝ≥0) : ℝ), ℝ) =>
    potentialOccupationExponential α V (intervalPathOnNonnegTime X)
  have hm := measurable_intervalOccupation (T := T / 2) V hV α
  have hseg (w : C(ℝ≥0, ℝ)) :
      (intervalPathOnNonnegTime (brownianSegment (T / 2) 0 w) : Set.Iic (T / 2) → ℝ) =
        (fun u => w u.1) := by
    funext u
    change 0 + w ⟨(u.1 : ℝ), _⟩ = w u.1
    rw [zero_add]
    congr 1
  have hb := BridgeOccupationAux.scaled_segment_bound W hW (T / 2) V hV hmass α
  have hdom := map_first_half_brownianBridgeLaw_le_provider W hW 2 T (by norm_num) hT
  have hac := Measure.absolutelyContinuous_of_le_smul hdom
  constructor
  · have hfin : ∀ᵐ X ∂ν.map (brownianSegment (T / 2) 0),
        potentialOccupation V (intervalPathOnNonnegTime X) ≠ ⊤ := by
      apply (ae_map_iff (measurable_segment (T / 2) 0).aemeasurable
        (measurableSet_eq_fun hm.1 measurable_const).compl).mpr
      change ∀ᵐ w ∂ν, potentialOccupation V
        (intervalPathOnNonnegTime (brownianSegment (T / 2) 0 w)) ≠ ⊤
      simp_rw [hseg]
      exact hb.1
    have hp := hac.ae_le hfin
    exact ae_of_ae_map (measurable_prefixPath ha).aemeasurable hp
  · calc
      _ = ∫⁻ X, F X ∂μ.map (prefixPath ha) :=
        (lintegral_map hm.2 (measurable_prefixPath ha)).symm
      _ ≤ ∫⁻ X, F X ∂(ENNReal.ofReal (Real.sqrt 2) • ν.map (brownianSegment (T / 2) 0)) :=
        lintegral_mono' hdom (fun _ => le_rfl)
      _ = ENNReal.ofReal (Real.sqrt 2) *
          ∫⁻ w, potentialOccupationExponential α V (fun u : Set.Iic (T / 2) => w u.1) ∂ν := by
        rw [lintegral_smul_measure, lintegral_map hm.2 (measurable_segment (T / 2) 0)]
        simp only [smul_eq_mul, hseg]
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul (Real.sqrt_nonneg 2)]
        exact mul_le_mul_right hb.2 _

/-- Splitting a centered variance-two bridge in half, reversing its second half,
and applying Cauchy--Schwarz and the P7 line bound gives a uniform exponential
occupation bound for every measurable nonnegative mass-one potential. Finiteness
and the real exponential's integrability are included, as needed in [BI-4.3]. -/
theorem brownianBridge_potentialOccupationExponential_le_provider
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun v w => w v) (W : Measure C(ℝ≥0, ℝ)))
    (T : ℝ≥0) (hT : (0 : ℝ) < (T : ℝ))
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ y : ℝ, (V y : ℝ≥0∞)) = 1) (α : ℝ≥0) :
    (∀ᵐ X ∂(brownianBridgeLaw hT 0 0 (scaledPathLaw 2 W) :
        Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)),
      Integrable (fun v => (V (intervalPathOnNonnegTime X v) : ℝ))
        (occupationTimeMeasure T) ∧
      potentialOccupation V (intervalPathOnNonnegTime X) ≠ ⊤) ∧
    (∫⁻ X, potentialOccupationExponential α V (intervalPathOnNonnegTime X)
      ∂(brownianBridgeLaw hT 0 0 (scaledPathLaw 2 W) :
        Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) ≤
      ENNReal.ofReal
        (Real.sqrt 2 * occupationExponentialBound (T / 2) (2 * α)) ∧
    Integrable (fun X => Real.exp ((α : ℝ) *
      (potentialOccupation V (intervalPathOnNonnegTime X)).toReal))
      (brownianBridgeLaw hT 0 0 (scaledPathLaw 2 W) :
        Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) ∧
    (∫ X, Real.exp ((α : ℝ) *
        (potentialOccupation V (intervalPathOnNonnegTime X)).toReal)
      ∂(brownianBridgeLaw hT 0 0 (scaledPathLaw 2 W) :
        Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) ≤
      Real.sqrt 2 * occupationExponentialBound (T / 2) (2 * α) := by
  let μ := (brownianBridgeLaw hT 0 0 (scaledPathLaw 2 W) :
    Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))
  let ha : T / 2 ≤ T := half_le_self (show (0 : ℝ≥0) ≤ T from zero_le)
  let R := reverseIntervalPath 0 (T : ℝ)
  let O := fun X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) => potentialOccupation V (intervalPathOnNonnegTime X)
  let A := fun X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) => potentialOccupation V (intervalPathOnNonnegTime (prefixPath ha X))
  let F := fun (β : ℝ≥0) (X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) => potentialOccupationExponential β V
    (intervalPathOnNonnegTime (prefixPath ha X))
  let C := ENNReal.ofReal (Real.sqrt 2 * occupationExponentialBound (T / 2) (2 * α))
  have mR : Measurable R := measurable_reverseIntervalPath T
  have mF (β : ℝ≥0) : Measurable (F β) :=
    (measurable_intervalOccupation V hV β).2.comp (measurable_prefixPath ha)
  -- First-half density domination and P7 give both the moment and finiteness.
  have hb (β : ℝ≥0) := bridge_half_bound W hW T hT V hV hmass β
  have hrev : μ.map R = μ :=
    map_reverseIntervalPath_brownianBridgeLaw_provider W hW 2 T hT 0 0
  have hAf : ∀ᵐ X ∂μ, A X ≠ ⊤ := (hb α).1
  have hBf : ∀ᵐ X ∂μ, A (R X) ≠ ⊤ := by
    have h : ∀ᵐ X ∂μ.map R, A X ≠ ⊤ := hrev.symm ▸ hAf
    exact ae_of_ae_map mR.aemeasurable h
  have hsplit (X) : O X = A X + A (R X) := occupation_half_split V hV X
  have hfin : ∀ᵐ X ∂μ, O X ≠ ⊤ := by
    filter_upwards [hAf, hBf] with X hA hB
    rw [hsplit X]
    exact ENNReal.add_ne_top.mpr ⟨hA, hB⟩
  -- Reversal supplies the same first-half bound for the other factor.
  have hsecond : (∫⁻ X, F (2 * α) (R X) ∂μ) ≤ C := by
    rw [← lintegral_map (mF (2 * α)) mR, hrev]
    exact (hb (2 * α)).2
  have hp (X) (hX : A X ≠ ⊤) :
      F α X ^ (2 : ℝ) = F (2 * α) X := by
    change EReal.exp (((α : ℝ≥0∞) * A X).toEReal) ^ (2 : ℝ) =
      EReal.exp ((((2 * α : ℝ≥0) : ℝ≥0∞) * A X).toEReal)
    rw [BridgeOccupationAux.finite_exp α _ hX,
      BridgeOccupationAux.finite_exp (2 * α) _ hX, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
    congr 2
    simp only [NNReal.coe_mul, NNReal.coe_ofNat, Nat.cast_ofNat]
    ring
  have hprod : (fun X => potentialOccupationExponential α V (intervalPathOnNonnegTime X)) =ᵐ[μ]
      fun X => F α X * F α (R X) := by
    filter_upwards [hAf, hBf, hfin] with X hA hB hO
    change EReal.exp (((α : ℝ≥0∞) * O X).toEReal) = _
    rw [BridgeOccupationAux.finite_exp α _ hO]
    change _ = EReal.exp (((α : ℝ≥0∞) * A X).toEReal) *
      EReal.exp (((α : ℝ≥0∞) * A (R X)).toEReal)
    rw [BridgeOccupationAux.finite_exp α _ hA, BridgeOccupationAux.finite_exp α _ hB,
      ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      hsplit X, ENNReal.toReal_add hA hB, mul_add]
  -- Cauchy--Schwarz combines the two equal half bounds.
  have hexp : (∫⁻ X, potentialOccupationExponential α V (intervalPathOnNonnegTime X) ∂μ) ≤ C := by
    rw [lintegral_congr_ae hprod]
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      (mF α).aemeasurable ((mF α).comp mR).aemeasurable
    have h1 : (∫⁻ X, F α X ^ (2 : ℝ) ∂μ) ≤ C := by
      rw [lintegral_congr_ae (hAf.mono fun X hX => hp X hX)]
      exact (hb (2 * α)).2
    have h2 : (∫⁻ X, F α (R X) ^ (2 : ℝ) ∂μ) ≤ C := by
      rw [lintegral_congr_ae (hBf.mono fun X hX => hp (R X) hX)]
      exact hsecond
    refine hcs.trans ((mul_le_mul' (ENNReal.rpow_le_rpow h1 (by norm_num))
      (ENNReal.rpow_le_rpow h2 (by norm_num))).trans_eq ?_)
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
    norm_num
  have hC : 0 ≤ Real.sqrt 2 * occupationExponentialBound (T / 2) (2 * α) := by
    unfold occupationExponentialBound
    positivity
  have hr := OccupationExponential.integrable_real_exponential_of_lintegral_le O
    (measurable_intervalOccupation V hV α).1.aemeasurable hfin α _ hC hexp
  refine ⟨?_, hexp, hr.1, hr.2⟩
  filter_upwards [hfin] with X hX
  exact ⟨((potentialOccupation_real_formula_provider V hV
    (intervalPathOnNonnegTime X) (intervalPathOnNonnegTime X).continuous.measurable).1.mp hX), hX⟩

/-- Two independent variance-one bridges with the same endpoints have a centered
variance-two difference. Thus their overlap occupation has exponential moments
uniformly over their common endpoints and over measurable mass-one potentials.
The difference is second path minus first path; an even potential gives the same
overlap in either orientation. This supplies `E exp(α I)` in [BI-4.3] and K12a. -/
theorem two_brownianBridge_potentialOccupationExponential_le_provider
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun v w => w v) (W : Measure C(ℝ≥0, ℝ)))
    (T : ℝ≥0) (hT : (0 : ℝ) < (T : ℝ)) (x y : ℝ)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ z : ℝ, (V z : ℝ≥0∞)) = 1) (α : ℝ≥0) :
    (∀ᵐ X ∂((brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).prod
        (brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))),
      Integrable (fun v =>
        (V (intervalPathOnNonnegTime (X.2 - X.1) v) : ℝ))
        (occupationTimeMeasure T) ∧
      potentialOccupation V (intervalPathOnNonnegTime (X.2 - X.1)) ≠ ⊤) ∧
    (∫⁻ X, potentialOccupationExponential α V
        (intervalPathOnNonnegTime (X.2 - X.1))
      ∂((brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).prod
        (brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))) ≤
      ENNReal.ofReal
        (Real.sqrt 2 * occupationExponentialBound (T / 2) (2 * α)) ∧
    Integrable (fun X => Real.exp ((α : ℝ) *
      (potentialOccupation V
        (intervalPathOnNonnegTime (X.2 - X.1))).toReal))
      ((brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).prod
        (brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) ∧
    (∫ X, Real.exp ((α : ℝ) *
        (potentialOccupation V
          (intervalPathOnNonnegTime (X.2 - X.1))).toReal)
      ∂((brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).prod
        (brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))) ≤
      Real.sqrt 2 * occupationExponentialBound (T / 2) (2 * α) := by
  let μ := ((brownianBridgeLaw hT x y W :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).prod
    (brownianBridgeLaw hT x y W : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))
  let D := fun X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) ×
    C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) => X.2 - X.1
  have mD : Measurable D := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact ((ContinuousMap.measurable_eval u).comp measurable_snd).sub
      ((ContinuousMap.measurable_eval u).comp measurable_fst)
  -- P10A identifies the difference law, cancelling the common endpoints.
  have hmap : μ.map D = (brownianBridgeLaw hT 0 0 (scaledPathLaw 2 W) :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)) := by
    simpa only [BridgeOccupationAux.scaledPathLaw_one, sub_self, one_add_one_eq_two] using
      map_sub_brownianBridgeLaw_prod_provider W hW 1 1 T hT x y x y
  have hb := brownianBridge_potentialOccupationExponential_le_provider W hW T hT V hV hmass α
  have hm := measurable_intervalOccupation (T := T) V hV α
  have mr : Measurable (fun X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
      Real.exp ((α : ℝ) * (potentialOccupation V (intervalPathOnNonnegTime X)).toReal)) :=
    Real.measurable_exp.comp (hm.1.ennreal_toReal.const_mul _)
  -- Transport finiteness, both integrals and real integrability along this law.
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hb.1
    rw [← hmap] at h
    exact ae_of_ae_map mD.aemeasurable h
  · rw [← lintegral_map hm.2 mD, hmap]
    exact hb.2.1
  · have h := hb.2.2.1
    rw [← hmap] at h
    exact (integrable_map_measure mr.aestronglyMeasurable mD.aemeasurable).mp h
  · rw [← integral_map mD.aemeasurable mr.aestronglyMeasurable, hmap]
    exact hb.2.2.2

/-- For the overlap `I` of two bridges with common endpoints, `I exp(I)` is
integrable and bounded in expectation by the exponential bound at parameter two.
This follows from `I ≥ 0` and `I exp(I) ≤ exp(2I)`, and supplies the Gaussian
gradient second-moment bound in [BI-4.3] and K12a. The preceding theorem at
parameter one supplies the scalar second-moment bound in the same source step. -/
theorem two_brownianBridge_potentialOccupation_mul_exp_le_provider
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun v w => w v) (W : Measure C(ℝ≥0, ℝ)))
    (T : ℝ≥0) (hT : (0 : ℝ) < (T : ℝ)) (x y : ℝ)
    (V : ℝ → ℝ≥0) (hV : Measurable V)
    (hmass : (∫⁻ z : ℝ, (V z : ℝ≥0∞)) = 1) :
    (∀ᵐ X ∂((brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).prod
        (brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))),
      Integrable (fun v =>
        (V (intervalPathOnNonnegTime (X.2 - X.1) v) : ℝ))
        (occupationTimeMeasure T) ∧
      potentialOccupation V (intervalPathOnNonnegTime (X.2 - X.1)) ≠ ⊤) ∧
    Integrable (fun X =>
      (potentialOccupation V (intervalPathOnNonnegTime (X.2 - X.1))).toReal *
        Real.exp
          (potentialOccupation V (intervalPathOnNonnegTime (X.2 - X.1))).toReal)
      ((brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).prod
        (brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ))) ∧
    (∫ X,
        (potentialOccupation V (intervalPathOnNonnegTime (X.2 - X.1))).toReal *
          Real.exp
            (potentialOccupation V (intervalPathOnNonnegTime (X.2 - X.1))).toReal
      ∂((brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).prod
        (brownianBridgeLaw hT x y W :
          Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))) ≤
      Real.sqrt 2 * occupationExponentialBound (T / 2) 4 := by
  let μ := ((brownianBridgeLaw hT x y W :
      Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)).prod
    (brownianBridgeLaw hT x y W : Measure C(Set.Icc (0 : ℝ) (T : ℝ), ℝ)))
  let I := fun X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) ×
    C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) =>
      (potentialOccupation V (intervalPathOnNonnegTime (X.2 - X.1))).toReal
  have mD : Measurable (fun X : C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) ×
      C(Set.Icc (0 : ℝ) (T : ℝ), ℝ) => X.2 - X.1) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact ((ContinuousMap.measurable_eval u).comp measurable_snd).sub
      ((ContinuousMap.measurable_eval u).comp measurable_fst)
  have mI : Measurable I :=
    ((measurable_intervalOccupation V hV 2).1.comp mD).ennreal_toReal
  -- Apply the preceding exponential estimate at parameter two.
  have hb := two_brownianBridge_potentialOccupationExponential_le_provider W hW T hT x y V hV hmass 2
  have hi : Integrable (fun X => Real.exp (2 * I X)) μ := by
    simpa only [NNReal.coe_ofNat] using hb.2.2.1
  have hbound : (∫ X, Real.exp (2 * I X) ∂μ) ≤
      Real.sqrt 2 * occupationExponentialBound (T / 2) 4 := by
    simpa only [NNReal.coe_ofNat, show (2 : ℝ≥0) * 2 = 4 from by norm_num] using hb.2.2.2
  -- Nonnegativity and the elementary exponential inequality dominate I exp(I).
  have hnonneg (X) : 0 ≤ I X * Real.exp (I X) :=
    mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _)
  have hle (X) : I X * Real.exp (I X) ≤ Real.exp (2 * I X) := by
    have hI : I X ≤ Real.exp (I X) := by
      simpa only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] using
        Real.pow_div_factorial_le_exp (I X) (show 0 ≤ I X from ENNReal.toReal_nonneg) 1
    calc
      _ ≤ Real.exp (I X) * Real.exp (I X) :=
        mul_le_mul_of_nonneg_right hI (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add, two_mul]
  have hInt : Integrable (fun X => I X * Real.exp (I X)) μ :=
    hi.mono' (mI.mul (Real.measurable_exp.comp mI)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun X => by rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg X)]; exact hle X)
  exact ⟨hb.1, hInt, (integral_mono hInt hi hle).trans hbound⟩

end PathLaws

end
