module

public import GreensCDRP.KM.GreenConcentration
public import PathLaws.Probability.ConditionalBernstein
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Probability.Independence.Integration

@[expose] public section

/-! # Conditional estimates for heat replacement

The conditional Jensen and Doob steps in lane B, step 2, for `lm:Z-grid`.
These estimates keep the centre at the expectation of the log partition.
-/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal

namespace GreensCDRP

/-- Dividing a nonnegative integrable weight by its positive mass gives
an integrable random probability density. The formula is used only under
the positive-mass guard in heat replacement; `lm:Z-grid`, lane B. -/
theorem integrable_normalized_mixture_weight {Ω α : Type*} {G : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [mα : MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure α) [SFinite μ]
    (hG : G ≤ mΩ) (w : Ω → α → ℝ)
    (hw : Measurable[G.prod mα] (Function.uncurry w))
    (hw0 : ∀ ω z, 0 ≤ w ω z)
    (hiw : Integrable (Function.uncurry w) (P.prod μ))
    (hpos : ∀ᵐ ω ∂P, 0 < ∫ z, w ω z ∂μ) :
    Measurable[G.prod mα]
      (fun q : Ω × α => w q.1 q.2 / (∫ z, w q.1 z ∂μ)) ∧
    Integrable (fun q : Ω × α => w q.1 q.2 / (∫ z, w q.1 z ∂μ)) (P.prod μ) ∧
      ∀ᵐ ω ∂P, (∫ z, w ω z / (∫ a, w ω a ∂μ) ∂μ) = 1 := by
  let : MeasurableSpace Ω := mΩ
  have hmass : Measurable[G] (fun ω => ∫ z, w ω z ∂μ) := by
    let : MeasurableSpace Ω := G
    exact hw.stronglyMeasurable.integral_prod_right.measurable
  have hm : Measurable[G.prod mα]
      (fun q : Ω × α => w q.1 q.2 / (∫ z, w q.1 z ∂μ)) := by
    have he : (Function.uncurry w / (fun ω => ∫ z, w ω z ∂μ) ∘ Prod.fst) =
        (fun q : Ω × α => w q.1 q.2 / (∫ z, w q.1 z ∂μ)) := by
      funext q
      rw [Pi.div_apply]
      rfl
    rw [← he]
    exact hw.div (hmass.comp measurable_fst)
  have hprodG : G.prod mα ≤ mΩ.prod mα :=
    sup_le (measurable_fst.mono le_rfl hG).comap_le measurable_snd.comap_le
  have hprob : ∀ᵐ ω ∂P, (∫ z, w ω z / (∫ a, w ω a ∂μ) ∂μ) = 1 := by
    filter_upwards [hpos] with ω hω
    rw [integral_div, div_self hω.ne']
  refine ⟨hm, (integrable_prod_iff (hm.mono hprodG le_rfl).aestronglyMeasurable).mpr
    ⟨?_, ?_⟩, hprob⟩
  · filter_upwards [hiw.prod_right_ae] with ω hω
    exact hω.div_const (∫ z, w ω z ∂μ)
  · have heq : (fun ω => ∫ z, ‖w ω z / (∫ a, w ω a ∂μ)‖ ∂μ) =ᵐ[P] fun _ => (1 : ℝ) := by
      filter_upwards [hprob] with ω hω
      simpa only [Real.norm_of_nonneg (div_nonneg (hw0 ω _) (integral_nonneg (hw0 ω)))] using hω
    exact (integrable_const (1 : ℝ)).congr heq.symm

/-- The conditional exponential bound on all other bands descends to
the previously revealed bands by the tower property; `lm:Z-grid`, lane B. -/
theorem condExp_le_const_of_le {Ω : Type*} {F G : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (hFG : F ≤ G) (hG : G ≤ mΩ) {X : Ω → ℝ} {K : ℝ}
    (hb : ∀ᵐ ω ∂P, P[X | G] ω ≤ K) :
    ∀ᵐ ω ∂P, P[X | F] ω ≤ K := by
  have hm := condExp_mono (m := F) (μ := P) integrable_condExp (integrable_const K) hb
  filter_upwards [hm, condExp_condExp_of_le (μ := P) (f := X) hFG hG] with ω hω ht
  rw [ht, condExp_const (hFG.trans hG)] at hω
  exact hω

/-- Testing against events in a sigma-algebra proves a constant bound on
the conditional mean; the conditional-moment step of `lm:Z-grid`, lane B. -/
theorem condExp_le_const_of_setIntegral_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {G : MeasurableSpace Ω}
    (hG : G ≤ mΩ) {X : Ω → ℝ} {K : ℝ} (hi : Integrable X P)
    (hb : ∀ S : Set Ω, MeasurableSet[G] S →
      (∫ ω in S, X ω ∂P) ≤ P.real S * K) :
    ∀ᵐ ω ∂P, P[X | G] ω ≤ K := by
  let : MeasurableSpace Ω := mΩ
  have hiG : Integrable (P[X | G]) (P.trim hG) :=
    integrable_condExp.trim hG stronglyMeasurable_condExp
  have htrim : (P[X | G]) ≤ᵐ[P.trim hG] fun _ => K := by
    apply ae_le_of_forall_setIntegral_le hiG (integrable_const K)
    intro S hS _
    rw [← setIntegral_trim hG stronglyMeasurable_condExp hS,
      setIntegral_condExp hG hi hS, setIntegral_const, smul_eq_mul,
      measureReal_def, trim_measurableSet_eq hG hS]
    exact hb S hS
  exact (StronglyMeasurable.ae_le_trim_iff hG stronglyMeasurable_condExp
    stronglyMeasurable_const).mp htrim

/-- Fubini and independence bound the first moment of a nonnegative
random mixture by the marginal slab moment times its total weight.
This is the integration step for heat replacement in `lm:Z-grid`, lane B. -/
theorem integrable_independent_mixture {Ω α : Type*} {G B : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω]
    [mα : MeasurableSpace α] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure α) [SFinite μ]
    (hG : G ≤ mΩ) (hB : B ≤ mΩ) (hind : Indep G B P)
    (w f : Ω → α → ℝ) (K : ℝ)
    (hw : Measurable[G.prod mα] (Function.uncurry w))
    (hf : Measurable[B.prod mα] (Function.uncurry f))
    (hw0 : ∀ ω z, 0 ≤ w ω z) (hf0 : ∀ ω z, 0 ≤ f ω z)
    (hiw : Integrable (Function.uncurry w) (P.prod μ))
    (hif : ∀ z, Integrable (fun ω => f ω z) P)
    (hb : ∀ z, (∫ ω, f ω z ∂P) ≤ K) :
    Integrable (fun q : Ω × α => w q.1 q.2 * f q.1 q.2) (P.prod μ) ∧
      (∫ ω, ∫ z, w ω z * f ω z ∂μ ∂P) ≤
        K * ∫ ω, ∫ z, w ω z ∂μ ∂P := by
  let : MeasurableSpace Ω := mΩ
  have hprodG : G.prod mα ≤ mΩ.prod mα :=
    sup_le (measurable_fst.mono le_rfl hG).comap_le measurable_snd.comap_le
  have hprodB : B.prod mα ≤ mΩ.prod mα :=
    sup_le (measurable_fst.mono le_rfl hB).comap_le measurable_snd.comap_le
  have hw' : Measurable (Function.uncurry w) :=
    hw.mono hprodG le_rfl
  have hf' : Measurable (Function.uncurry f) :=
    hf.mono hprodB le_rfl
  have hm := hw'.mul hf'
  have hsect (z : α) : IndepFun (fun ω => w ω z) (fun ω => f ω z) P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le hind
      (hw.comp measurable_prodMk_right).comap_le
      (hf.comp measurable_prodMk_right).comap_le
  have hnorm (z : α) :
      (∫ ω, ‖w ω z * f ω z‖ ∂P) = (∫ ω, w ω z ∂P) * ∫ ω, f ω z ∂P := by
    simp_rw [Real.norm_of_nonneg (mul_nonneg (hw0 _ _) (hf0 _ _))]
    exact (hsect z).integral_fun_mul_eq_mul_integral
      (hw'.comp measurable_prodMk_right).aestronglyMeasurable
      (hf'.comp measurable_prodMk_right).aestronglyMeasurable
  have hdom (z : α) : (∫ ω, ‖w ω z * f ω z‖ ∂P) ≤ K * ∫ ω, w ω z ∂P := by
    rw [hnorm, mul_comm]
    exact mul_le_mul_of_nonneg_right (hb z) (integral_nonneg fun ω => hw0 ω z)
  have hi : Integrable (fun q : Ω × α => w q.1 q.2 * f q.1 q.2) (P.prod μ) := by
    apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
    refine ⟨?_, (hiw.integral_prod_right.const_mul K).mono' ?_ ?_⟩
    · filter_upwards [hiw.prod_left_ae] with z hz
      exact (hsect z).integrable_mul hz (hif z)
    · exact hm.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
    · filter_upwards with z
      rw [Real.norm_of_nonneg (integral_nonneg fun ω => norm_nonneg _)]
      exact hdom z
  refine ⟨hi, ?_⟩
  rw [integral_integral_swap hi, integral_integral_swap hiw, ← integral_const_mul]
  apply integral_mono_ae hi.integral_prod_right (hiw.integral_prod_right.const_mul K)
  filter_upwards with z
  calc
    (∫ ω, w ω z * f ω z ∂P) = ∫ ω, ‖w ω z * f ω z‖ ∂P := by
      simp_rw [Real.norm_of_nonneg (mul_nonneg (hw0 _ _) (hf0 _ _))]
    _ ≤ _ := hdom z

/-- A probability mixture whose random weights depend on the other
bands inherits a uniform conditional first-moment bound from the independent
slab field; `lm:Z-grid`, lane B, step 2. -/
theorem condExp_independent_probability_mixture_le {Ω α : Type*} {G B : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [mα : MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure α) [SFinite μ]
    (hG : G ≤ mΩ) (hB : B ≤ mΩ) (hind : Indep G B P)
    (w f : Ω → α → ℝ) (K : ℝ)
    (hw : Measurable[G.prod mα] (Function.uncurry w))
    (hf : Measurable[B.prod mα] (Function.uncurry f))
    (hw0 : ∀ ω z, 0 ≤ w ω z) (hf0 : ∀ ω z, 0 ≤ f ω z)
    (hiw : Integrable (Function.uncurry w) (P.prod μ))
    (hprob : ∀ᵐ ω ∂P, (∫ z, w ω z ∂μ) = 1)
    (hif : ∀ z, Integrable (fun ω => f ω z) P)
    (hb : ∀ z, (∫ ω, f ω z ∂P) ≤ K) :
    Integrable (fun ω => ∫ z, w ω z * f ω z ∂μ) P ∧
      ∀ᵐ ω ∂P, P[fun η => ∫ z, w η z * f η z ∂μ | G] ω ≤ K := by
  let : MeasurableSpace Ω := mΩ
  have hi := (integrable_independent_mixture P μ hG hB hind w f K
    hw hf hw0 hf0 hiw hif hb).1
  refine ⟨hi.integral_prod_left, condExp_le_const_of_setIntegral_le P hG
    hi.integral_prod_left ?_⟩
  intro S hS
  let v : Ω → α → ℝ := fun ω z => S.indicator (fun η => w η z) ω
  have hv : Measurable[G.prod mα] (Function.uncurry v) := by
    exact hw.indicator (hS.preimage measurable_fst)
  have hv0 (ω : Ω) (z : α) : 0 ≤ v ω z :=
    Set.indicator_nonneg (fun η _ => hw0 η z) ω
  have hiv : Integrable (Function.uncurry v) (P.prod μ) :=
    hiw.indicator ((hG _ hS).preimage measurable_fst)
  have hvw : (fun ω => ∫ z, v ω z ∂μ) = S.indicator (fun ω => ∫ z, w ω z ∂μ) := by
    funext ω
    by_cases hω : ω ∈ S
    · simp only [v, Set.indicator_of_mem hω]
    · simp only [v, Set.indicator_of_notMem hω, integral_zero]
  have hvf : (fun ω => ∫ z, v ω z * f ω z ∂μ) =
      S.indicator (fun ω => ∫ z, w ω z * f ω z ∂μ) := by
    funext ω
    by_cases hω : ω ∈ S
    · simp only [v, Set.indicator_of_mem hω]
    · simp only [v, Set.indicator_of_notMem hω, zero_mul, integral_zero]
  have hvprob : (∫ ω, ∫ z, v ω z ∂μ ∂P) = P.real S := by
    rw [hvw, integral_indicator (hG _ hS)]
    rw [setIntegral_congr_ae (hG _ hS) (hprob.mono fun _ h _ => h),
      setIntegral_const, smul_eq_mul, mul_one]
  have hbound := (integrable_independent_mixture P μ hG hB hind v f K
    hv hf hv0 hf0 hiv hif hb).2
  rw [hvf, integral_indicator (hG _ hS), hvprob, mul_comm] at hbound
  exact hbound

/-- Positive and inverse first moments of an independent slab control
the logarithm of a probability mixture with weights from the other bands.
This is the conditional heat-replacement estimate in `lm:Z-grid`, lane B. -/
theorem condExp_exp_abs_log_independent_mixture {Ω α : Type*}
    {G B : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [mα : MeasurableSpace α]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure α) [SFinite μ]
    (hG : G ≤ mΩ) (hB : B ≤ mΩ) (hind : Indep G B P)
    (w f : Ω → α → ℝ) (A C : ℝ)
    (hw : Measurable[G.prod mα] (Function.uncurry w))
    (hf : Measurable[B.prod mα] (Function.uncurry f))
    (hw0 : ∀ ω z, 0 ≤ w ω z) (hf0 : ∀ ω z, 0 ≤ f ω z)
    (hfpos : ∀ᵐ ω ∂P, ∀ z, 0 < f ω z)
    (hiw : Integrable (Function.uncurry w) (P.prod μ))
    (hprob : ∀ᵐ ω ∂P, (∫ z, w ω z ∂μ) = 1)
    (hif : ∀ z, Integrable (fun ω => f ω z) P)
    (hifi : ∀ z, Integrable (fun ω => (f ω z)⁻¹) P)
    (hb : ∀ z, (∫ ω, f ω z ∂P) ≤ A)
    (hbi : ∀ z, (∫ ω, (f ω z)⁻¹ ∂P) ≤ C) :
    (∀ᵐ ω ∂P, 0 < ∫ z, w ω z * f ω z ∂μ) ∧
    Integrable (fun ω => Real.exp |Real.log (∫ z, w ω z * f ω z ∂μ)|) P ∧
      ∀ᵐ ω ∂P, P[fun η => Real.exp |Real.log (∫ z, w η z * f η z ∂μ)| | G] ω ≤ A + C := by
  let : MeasurableSpace Ω := mΩ
  obtain ⟨hiX, hfirst⟩ := condExp_independent_probability_mixture_le P μ hG hB hind
    w f A hw hf hw0 hf0 hiw hprob hif hb
  obtain ⟨hiY, hsecond⟩ := condExp_independent_probability_mixture_le P μ hG hB hind
    w (fun ω z => (f ω z)⁻¹) C hw hf.inv hw0 (fun ω z => inv_nonneg.mpr (hf0 ω z))
    hiw hprob hifi hbi
  have hiwf := (integrable_independent_mixture P μ hG hB hind w f A
    hw hf hw0 hf0 hiw hif hb).1
  have hiwi := (integrable_independent_mixture P μ hG hB hind
    w (fun ω z => (f ω z)⁻¹) C hw hf.inv hw0
    (fun ω z => inv_nonneg.mpr (hf0 ω z)) hiw hifi hbi).1
  -- Positivity of the weight mass and the slab kernel gives positive finite mixture mass.
  have hposinv : ∀ᵐ ω ∂P, 0 < (∫ z, w ω z * f ω z ∂μ) ∧
      (∫ z, w ω z * f ω z ∂μ)⁻¹ ≤ ∫ z, w ω z * (f ω z)⁻¹ ∂μ := by
    filter_upwards [hiw.prod_right_ae, hiwf.prod_right_ae, hiwi.prod_right_ae,
      hprob, hfpos] with ω hiwω hixω hiyω hprobω hposω
    have hwpos : 0 < ∫ z, w ω z ∂μ := by rw [hprobω]; exact zero_lt_one
    have hsupport : Function.support (fun z => w ω z * f ω z) = Function.support (w ω) := by
      ext z
      change w ω z * f ω z ≠ 0 ↔ w ω z ≠ 0
      rw [mul_ne_zero_iff, and_iff_left (hposω z).ne']
    have hxpos : 0 < ∫ z, w ω z * f ω z ∂μ := by
      rw [integral_pos_iff_support_of_nonneg
        (fun z => mul_nonneg (hw0 ω z) (hf0 ω z)) hixω, hsupport]
      exact (integral_pos_iff_support_of_nonneg (hw0 ω) hiwω).mp hwpos
    have hj := (heat_replacement_mixture μ (w ω) (f ω)
      (hw.comp measurable_prodMk_left) (hw0 ω) hposω hiwω hixω hiyω hwpos hxpos).2.2.2.2.1
    simp only [hprobω, div_one] at hj
    exact ⟨hxpos, hj⟩
  have hiinv : Integrable (fun ω => (∫ z, w ω z * f ω z ∂μ)⁻¹) P := by
    refine hiY.mono' hiX.aemeasurable.inv.aestronglyMeasurable ?_
    filter_upwards [hposinv] with ω hω
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hω.1.le)]
    exact hω.2
  have hinvbound := condExp_mono (m := G) hiinv hiY (hposinv.mono fun _ h => h.2)
  exact ⟨hposinv.mono fun _ h => h.1,
    condExp_exp_abs_log_le_of_moments P G _ A C (hposinv.mono fun _ h => h.1)
      hiX hiinv hfirst (hinvbound.trans hsecond)⟩

/-- Independence factors a set integral of a function on the other
noise bands; the conditional-mean cancellation in `lm:Z-grid`, lane B. -/
theorem setIntegral_inter_of_indep {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) {B M : MeasurableSpace Ω} (hB : B ≤ mΩ) (hM : M ≤ mΩ)
    (hind : Indep B M P) {f : Ω → ℝ} (hf : Measurable[M] f) (hi : Integrable f P)
    {S T : Set Ω} (hS : MeasurableSet[M] S) (hT : MeasurableSet[B] T) :
    ∫ ω in S ∩ T, f ω ∂P = P.real T * ∫ ω in S, f ω ∂P := by
  let : MeasurableSpace Ω := mΩ
  have hmeas : Measurable[M] (S.indicator f) := hf.indicator hS
  have hfun := indep_of_indep_of_le_right hind hmeas.comap_le
  calc
    _ = ∫ ω in T, S.indicator f ω ∂P := by
      rw [setIntegral_indicator (hM _ hS), Set.inter_comm]
    _ = P.real T * ∫ ω, S.indicator f ω ∂P :=
      hfun.setIntegral_eq_mul hB (hi.indicator (hM _ hS)).aemeasurable hT
        measurable_id.aestronglyMeasurable
    _ = _ := by rw [integral_indicator (hM _ hS)]

/-- Revealing a band independent of all the bands on which a log
heat replacement depends does not change its conditional mean. The proof
tests on intersections of events and extends by a pi-system argument;
`lm:Z-grid`, lane B, step 2. -/
theorem condExp_sup_eq_of_indep {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {A B M : MeasurableSpace Ω}
    (hAM : A ≤ M) (hM : M ≤ mΩ) (hB : B ≤ mΩ) (hind : Indep B M P)
    {f : Ω → ℝ} (hf : Integrable f P) (hmf : Measurable[M] f) :
    P[f | A ⊔ B] =ᵐ[P] P[f | A] := by
  let : MeasurableSpace Ω := mΩ
  have hA := hAM.trans hM
  have hAB : A ⊔ B ≤ mΩ := sup_le hA hB
  have hindA := indep_of_indep_of_le_right hind hAM
  let C : Set (Set Ω) := {S | ∃ U V, MeasurableSet[A] U ∧
    MeasurableSet[B] V ∧ S = U ∩ V}
  have hC : IsPiSystem C := by
    rintro S ⟨U, V, hU, hV, rfl⟩ T ⟨U', V', hU', hV', rfl⟩ _
    refine ⟨U ∩ U', V ∩ V', hU.inter hU', hV.inter hV', ?_⟩
    ext ω
    simp only [Set.mem_inter_iff]
    tauto
  have hgen : A ⊔ B = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · refine sup_le (fun U hU => ?_) (fun V hV => ?_)
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨U, Set.univ, hU, @MeasurableSet.univ Ω B, (Set.inter_univ U).symm⟩
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, V, @MeasurableSet.univ Ω A, hV, (Set.univ_inter V).symm⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro S ⟨U, V, hU, hV, rfl⟩
      exact MeasurableSet.inter (m := A ⊔ B) (le_sup_left (a := A) U hU)
        (le_sup_right (b := B) V hV)
  have hmce : Measurable[A] (P[f | A]) := stronglyMeasurable_condExp.measurable
  have hsets (S : Set Ω) (hS : MeasurableSet[A ⊔ B] S) :
      ∫ ω in S, P[f | A] ω ∂P = ∫ ω in S, f ω ∂P := by
    induction S, hS using MeasurableSpace.induction_on_inter hgen hC with
    | empty => simp only [Measure.restrict_empty, integral_zero_measure]
    | basic S hS =>
      obtain ⟨U, V, hU, hV, rfl⟩ := hS
      rw [setIntegral_inter_of_indep P hB hA hindA hmce integrable_condExp hU hV,
        setIntegral_inter_of_indep P hB hM hind hmf hf (hAM _ hU) hV,
        setIntegral_condExp hA hf hU]
    | compl S hS ih =>
      rw [setIntegral_compl (hAB _ hS) integrable_condExp,
        setIntegral_compl (hAB _ hS) hf, ih, integral_condExp hA]
    | iUnion S hd hS ih =>
      rw [integral_iUnion (fun i => hAB _ (hS i)) hd integrable_condExp.integrableOn,
        integral_iUnion (fun i => hAB _ (hS i)) hd hf.integrableOn]
      exact tsum_congr ih
  exact (ae_eq_condExp_of_forall_setIntegral_eq hAB hf
    (fun _ _ _ => integrable_condExp.integrableOn) (fun S hS _ => hsets S hS)
    (stronglyMeasurable_condExp.mono (show A ≤ A ⊔ B from le_sup_left)).aestronglyMeasurable).symm

/-- Conditional Jensen bounds the exponential absolute moment of a
conditional mean by that of the original error; `lm:Z-grid`, lane B. -/
theorem exp_abs_condExp_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {G : MeasurableSpace Ω}
    (hG : G ≤ mΩ) {R : Ω → ℝ} (hR : Integrable R P)
    (heR : Integrable (fun ω => Real.exp |R ω|) P) :
    Integrable (fun ω => Real.exp |P[R | G] ω|) P ∧
      (fun ω => Real.exp |P[R | G] ω|) ≤ᵐ[P]
        P[fun ω => Real.exp |R ω| | G] := by
  let : MeasurableSpace Ω := mΩ
  -- Apply the absolute-value inequality, then conditional Jensen for exp.
  have hj := ConvexOn.map_condExp_le_univ hG convexOn_exp
    Real.continuous_exp.lowerSemicontinuous hR.abs heR
  have hb : (fun ω => Real.exp |P[R | G] ω|) ≤ᵐ[P]
      P[fun ω => Real.exp |R ω| | G] := by
    filter_upwards [abs_condExp_ae_le_condExp_abs (m := G) R, hj] with ω ha he
    exact (Real.exp_le_exp.mpr ha).trans he
  have hi : Integrable (P[fun ω => Real.exp |R ω| | G]) P := integrable_condExp
  refine ⟨hi.mono' ?_ ?_, hb⟩
  · have hm : Measurable[mΩ] (P[R | G]) :=
      stronglyMeasurable_condExp.measurable.mono hG le_rfl
    simpa only [Real.norm_eq_abs] using hm.norm.exp.aestronglyMeasurable
  · filter_upwards [hb] with ω hω
    simpa only [Real.norm_of_nonneg (Real.exp_nonneg _)] using hω

/-- The elementary two-term Cauchy--Schwarz estimate for the exponential
of a difference, used after conditional Jensen in `lm:Z-grid`, lane B. -/
theorem exp_half_abs_sub_le (x y : ℝ) :
    Real.exp ((1 / 2 : ℝ) * |x - y|) ≤
      (Real.exp |x| + Real.exp |y|) / 2 := by
  have hj := convexOn_exp.2 (Set.mem_univ |x|) (Set.mem_univ |y|)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  calc
    _ ≤ Real.exp ((|x| + |y|) / 2) :=
      Real.exp_le_exp.mpr (by linarith only [abs_sub x y])
    _ = Real.exp ((1 / 2 : ℝ) • |x| + (1 / 2 : ℝ) • |y|) := by
      congr 1
      simp only [smul_eq_mul]
      ring
    _ ≤ (1 / 2 : ℝ) • Real.exp |x| + (1 / 2 : ℝ) • Real.exp |y| := hj
    _ = _ := by simp only [smul_eq_mul]; ring

/-- A difference of successive conditional means of a replacement error
has a conditional exponential moment at parameter one half. This is the
Doob-difference estimate in `lm:Z-grid`, lane B. -/
theorem condExp_exp_half_abs_doob_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {F G : MeasurableSpace Ω}
    (hFG : F ≤ G) (hG : G ≤ mΩ) {R : Ω → ℝ} {K : ℝ}
    (hR : Integrable R P) (heR : Integrable (fun ω => Real.exp |R ω|) P)
    (hb : ∀ᵐ ω ∂P, P[fun ω => Real.exp |R ω| | F] ω ≤ K) :
    Integrable (fun ω => Real.exp ((1 / 2 : ℝ) *
      |P[R | G] ω - P[R | F] ω|)) P ∧
      ∀ᵐ ω ∂P, P[fun ω => Real.exp ((1 / 2 : ℝ) *
        |P[R | G] ω - P[R | F] ω|) | F] ω ≤ K := by
  let : MeasurableSpace Ω := mΩ
  have hF := hFG.trans hG
  obtain ⟨hiG, hjG⟩ := @exp_abs_condExp_le Ω mΩ P _ G hG R hR heR
  obtain ⟨hiF, hjF⟩ := @exp_abs_condExp_le Ω mΩ P _ F hF R hR heR
  let B : Ω → ℝ := fun ω =>
    (Real.exp |P[R | G] ω| + Real.exp |P[R | F] ω|) / 2
  have hiB : Integrable B P := (hiG.add hiF).div_const 2
  have hdom : (fun ω => Real.exp ((1 / 2 : ℝ) *
      |P[R | G] ω - P[R | F] ω|)) ≤ᵐ[P] B :=
    ae_of_all _ fun ω => exp_half_abs_sub_le _ _
  have hi : Integrable (fun ω => Real.exp ((1 / 2 : ℝ) *
      |P[R | G] ω - P[R | F] ω|)) P := by
    refine hiB.mono' ?_ ?_
    · have hmG : Measurable[mΩ] (P[R | G]) :=
        stronglyMeasurable_condExp.measurable.mono hG le_rfl
      have hmF : Measurable[mΩ] (P[R | F]) :=
        stronglyMeasurable_condExp.measurable.mono hF le_rfl
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        ((hmG.sub hmF).norm.const_mul (1 / 2 : ℝ)).exp.aestronglyMeasurable
    · filter_upwards [hdom] with ω hω
      simpa only [Real.norm_of_nonneg (Real.exp_nonneg _)] using hω
  refine ⟨hi, ?_⟩
  -- Conditional Jensen and the tower property bound both summands by the same mean.
  have hmonoG := condExp_mono (m := F) hiG integrable_condExp hjG
  have hmonoF := condExp_mono (m := F) hiF integrable_condExp hjF
  have hadd := condExp_add hiG hiF F
  have hscale := condExp_smul (μ := P) (1 / 2 : ℝ)
    ((fun ω => Real.exp |P[R | G] ω|) + (fun ω => Real.exp |P[R | F] ω|)) F
  have hB : B = (1 / 2 : ℝ) •
      ((fun ω => Real.exp |P[R | G] ω|) + (fun ω => Real.exp |P[R | F] ω|)) := by
    funext ω
    simp only [B, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have hscale' : P[B | F] =ᵐ[P] fun ω => (P[fun ω => Real.exp |P[R | G] ω| | F] ω +
      P[fun ω => Real.exp |P[R | F] ω| | F] ω) / 2 := by
    rw [hB]
    filter_upwards [hscale, hadd] with ω hs ha
    rw [hs, Pi.smul_apply, smul_eq_mul, ha, Pi.add_apply]
    ring
  have hmono := condExp_mono (m := F) hi hiB hdom
  filter_upwards [hmono, hscale', hmonoG, hmonoF,
    condExp_condExp_of_le (μ := P) (f := fun ω => Real.exp |R ω|) hFG hG,
    condExp_condExp_of_le (μ := P) (f := fun ω => Real.exp |R ω|) le_rfl hF,
    hb] with ω hm hs hg hf htG htF hk
  rw [htG] at hg
  rw [htF] at hf
  rw [hs] at hm
  linarith only [hm, hg, hf, hk]

/-- Cancelling the conditional means of the heat-replaced log partition
identifies the Doob increment with the increment of its log error;
`lm:Z-grid`, lane B. -/
theorem doob_sub_eq_replacement_error {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {F G : MeasurableSpace Ω} {L H : Ω → ℝ}
    (hL : Integrable L P) (hH : Integrable H P)
    (hcancel : P[H | G] =ᵐ[P] P[H | F]) :
    (fun ω => P[L | G] ω - P[L | F] ω) =ᵐ[P]
      fun ω => P[L - H | G] ω - P[L - H | F] ω := by
  filter_upwards [condExp_sub hL hH G, condExp_sub hL hH F, hcancel]
    with ω hg hf hc
  simp only [Pi.sub_apply] at hg hf
  rw [hg, hf, hc]
  ring

/-- The Doob sum telescopes from its initial conditional mean to its final
conditional mean; the decomposition used in `lm:Z-grid`, lane B. -/
theorem sum_doob_sub {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : ℕ → MeasurableSpace Ω) (L : Ω → ℝ) (n : ℕ) (ω : Ω) :
    ∑ i ∈ Finset.range n, (P[L | F (i + 1)] ω - P[L | F i] ω) =
      P[L | F n] ω - P[L | F 0] ω := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, sub_self]
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Heat-replacement errors with uniform conditional exponential moments
give the mean-centred two-sided Bernstein estimate for the Doob sum.
This is the probabilistic assembly in `lm:Z-grid`, lane B, step 2. -/
theorem doob_concentration_of_replacement_errors {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℕ mΩ)
    (L : Ω → ℝ) (n : ℕ) (K : ℝ) (hn : 0 < n)
    (hL : Integrable L P) (hstart : P[L | F 0] =ᵐ[P] fun _ => ∫ ω, L ω ∂P)
    (hfinish : Measurable[F n] L)
    (H : Fin n → Ω → ℝ)
    (hiH : ∀ i, Integrable (H i) P)
    (hcancel : ∀ i, P[H i | F (i.1 + 1)] =ᵐ[P] P[H i | F i.1])
    (he : ∀ i, Integrable (fun ω => Real.exp |L ω - H i ω|) P)
    (hb : ∀ i, ∀ᵐ ω ∂P,
      P[fun ω => Real.exp |L ω - H i ω| | F i.1] ω ≤ K)
    {u : ℝ} (hu : 0 ≤ u) :
    P.real {ω | u ≤ |L ω - ∫ η, L η ∂P|} ≤
      2 * Real.exp (-(min ((1 / 2 : ℝ) ^ 2 / (32 * max K 1)) ((1 / 2 : ℝ) / 4)) *
        min (u ^ 2 / n) u) := by
  let D : ℕ → Ω → ℝ := fun i => P[L | F (i + 1)] - P[L | F i]
  have hadapt (i : ℕ) : Measurable[F (i + 1)] (D i) :=
    stronglyMeasurable_condExp.measurable.sub
      (stronglyMeasurable_condExp.measurable.mono (F.mono (Nat.le_succ i)) le_rfl)
  have hiD (i : ℕ) : Integrable (D i) P := integrable_condExp.sub integrable_condExp
  have hzero (i : ℕ) : P[D i | F i] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (μ := P) (m := F i) (f := P[L | F (i + 1)])
        (g := P[L | F i]) integrable_condExp integrable_condExp,
      condExp_condExp_of_le (μ := P) (f := L) (F.mono (Nat.le_succ i)) (F.le _),
      condExp_condExp_of_le (μ := P) (f := L) le_rfl (F.le i)] with ω hs hg hf
    simpa only [D, Pi.sub_apply, hg, hf, sub_self, Pi.zero_apply] using hs
  have hmoment (i : ℕ) (hi : i < n) :
      Integrable (fun ω => Real.exp ((1 / 2 : ℝ) * |D i ω|)) P ∧
        ∀ᵐ ω ∂P, P[fun ω => Real.exp ((1 / 2 : ℝ) * |D i ω|) | F i] ω ≤ K := by
    have heq := doob_sub_eq_replacement_error P hL (hiH ⟨i, hi⟩) (hcancel ⟨i, hi⟩)
    have hexpeq := heq.fun_comp (fun x : ℝ => Real.exp ((1 / 2 : ℝ) * |x|))
    obtain ⟨hie, hbe⟩ := condExp_exp_half_abs_doob_le P (F.mono (Nat.le_succ i))
      (F.le _) (hL.sub (hiH ⟨i, hi⟩)) (he ⟨i, hi⟩) (hb ⟨i, hi⟩)
    exact ⟨hie.congr hexpeq.symm, (condExp_congr_ae hexpeq).le.trans hbe⟩
  have hsum : (fun ω => ∑ i ∈ Finset.range n, D i ω) =ᵐ[P]
      fun ω => L ω - ∫ η, L η ∂P := by
    filter_upwards [hstart] with ω hω
    change (∑ i ∈ Finset.range n, (P[L | F (i + 1)] ω - P[L | F i] ω)) = _
    rw [sum_doob_sub, condExp_of_stronglyMeasurable (F.le n) hfinish.stronglyMeasurable hL,
      hω]
  have htail := PathLaws.measure_abs_sum_ge_le_of_condExp_exp_abs (by norm_num : (0 : ℝ) < 1 / 2)
    n hn (fun i _ => hadapt i) (fun i _ => hiD i) (fun i hi => (hmoment i hi).1)
    (fun i _ => hzero i) (fun i hi => (hmoment i hi).2) hu
  have hsets : {ω | u ≤ |∑ i ∈ Finset.range n, D i ω|} =ᵐ[P]
      {ω | u ≤ |L ω - ∫ η, L η ∂P|} := by
    filter_upwards [hsum] with ω hω
    simp only [hω]
  rwa [measureReal_congr hsets] at htail

end GreensCDRP

end
