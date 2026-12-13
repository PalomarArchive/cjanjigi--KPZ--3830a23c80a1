module

public import KPZErgodicity.AppendixC.ExtensionMarkovSemigroup
public import KPZErgodicity.AppendixC.SeparatedWindowCorrelations
public import ErgodicTheory.TimeMeans
public import ErgodicTheory.AEFactor
public import KPZErgodicity.AppendixC.WindowApproximation
public import KPZErgodicity.Main.Green.StationaryStatePath

/-! Homogeneous transition correlations for the stationary extension. -/

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω]

/-- `separated_window_identity` and `extension_markov_semigroup`: a separated
window correlation is the history test weighted by the homogeneous transition
average of the fresh window. -/
theorem separated_window_homogeneous_identity
    (M : SHEModel Ω) (P : Measure State) [IsProbabilityMeasure P]
    (Q : Measure Gamma) (hQ : IsExtension M P Q)
    (K : ℝ≥0 → Kernel State State)
    (hread : ∀ t f, K t f = sheKernel M 0 ⟨(t : ℝ), t.2⟩ f)
    (S T t : ℝ) (hST : S ≤ T) (ht : 0 ≤ t)
    (a b : GammaS S → ℝ) (ha : IsBoundedBorelTest a)
    (hb : IsBoundedBorelTest b)
    (haHist : Measurable[history M S T] (fun z => a (jointS M S z))) :
    let ψ := fun g : State => ∫ ω, b (jointS M S (ω, g)) ∂sampleProbability M
    let response := fun z : Sample M × State => a (jointS M S z) *
      ∫ g, ψ g ∂K (Real.toNNReal t) (sols M S ⟨T, hST⟩ z.1 z.2)
    (∀ g, Integrable (fun ω => b (jointS M S (ω, g))) (sampleProbability M)) ∧
    (∀ z : Sample M × State, Integrable ψ
      (K (Real.toNNReal t) (sols M S ⟨T, hST⟩ z.1 z.2))) ∧
    Integrable response ((sampleProbability M).prod P) ∧
    Integrable (fun p => a (restrictS S p) *
      b (restrictS S (theta (t + (T - S)) p))) Q ∧
    (∫ p, a (restrictS S p) * b (restrictS S (theta (t + (T - S)) p)) ∂Q) =
      ∫ z, response z ∂(sampleProbability M).prod P := by
  have hsep : T ≤ S + (t + (T - S)) := by linarith
  have htime : (⟨S + (t + (T - S)), hsep⟩ : Set.Ici T) =
      ⟨T + ((Real.toNNReal t : ℝ≥0) : ℝ),
        le_add_of_nonneg_right (Real.toNNReal t).2⟩ := by
    apply Subtype.ext
    change S + (t + (T - S)) = T + (Real.toNNReal t : ℝ)
    rw [Real.coe_toNNReal t ht]
    ring
  -- Translate the elapsed time in the separated-window identity.
  have he := separated_window_identity M P Q hQ S T (t + (T - S)) hST hsep
    a b ha hb haHist
  have hk (g : State) : sheKernel M T ⟨S + (t + (T - S)), hsep⟩ g =
      K (Real.toNNReal t) g := by
    rw [htime, sheKernel_time_homogeneous, ← hread]
  simp only [hk] at he
  exact he

/-- `extension_restart_preserving` and `IsStationaryMarkovSemigroup.operator_coe`:
    the transition operator representative pulls back to the restart state. -/
theorem restart_operator_ae
    (M : SHEModel Ω) (P : Measure State) [IsProbabilityMeasure P]
    (hP : is_invariant_initial M P)
    (K : ℝ≥0 → Kernel State State)
    (hK : ErgodicTheory.IsStationaryMarkovSemigroup (⟨P, inferInstance⟩ : ProbabilityMeasure State) K)
    (S T : ℝ) (hST : S ≤ T) (t : ℝ≥0)
    (f : State → ℝ) (hf : MemLp f 2 P) :
    ∀ᵐ z ∂(sampleProbability M).prod P,
      hK.operator t (hf.toLp f) (sols M S ⟨T, hST⟩ z.1 z.2) =
        ∫ g, f g ∂K t (sols M S ⟨T, hST⟩ z.1 z.2) := by
  -- Pull back the operator representative along the stationary restart law.
  exact (extension_restart_preserving M P hP S T hST).quasiMeasurePreserving.ae
    (hK.operator_coe t hf).2

/-- `weighted_L2_error_tendsto` and `extension_restart_preserving`: a bounded
    history test preserves strong L² decay after restarting the SHE. -/
theorem restart_weighted_operator_tendsto
    (M : SHEModel Ω) (P : Measure State) [IsProbabilityMeasure P]
    (hP : is_invariant_initial M P)
    (K : ℝ≥0 → Kernel State State)
    (hK : ErgodicTheory.IsStationaryMarkovSemigroup (⟨P, inferInstance⟩ : ProbabilityMeasure State) K)
    (S T : ℝ) (hST : S ≤ T)
    (Y : Sample M × State → ℝ)
    (hY : AEStronglyMeasurable Y ((sampleProbability M).prod P))
    (hYbound : ∀ᵐ z ∂(sampleProbability M).prod P, |Y z| ≤ 1)
    (v : Lp ℝ 2 P)
    (hlim : Filter.Tendsto (fun t : ℝ≥0 => ‖hK.operator t v‖) Filter.atTop (nhds 0)) :
    (∀ t : ℝ≥0, Integrable (fun z => Y z *
      hK.operator t v (sols M S ⟨T, hST⟩ z.1 z.2)) ((sampleProbability M).prod P)) ∧
    Filter.Tendsto (fun t : ℝ≥0 => ∫ z, Y z *
      hK.operator t v (sols M S ⟨T, hST⟩ z.1 z.2) ∂(sampleProbability M).prod P)
      Filter.atTop (nhds 0) := by
  let := (sample_probability_provider M).2.1
  -- Strong L² convergence gives convergence of the extended L² norms.
  have hn : Filter.Tendsto (fun t : ℝ≥0 => eLpNorm (hK.operator t v) 2 P)
      Filter.atTop (nhds 0) := by
    have he (t : ℝ≥0) : ENNReal.ofReal ‖hK.operator t v‖ = eLpNorm (hK.operator t v) 2 P := by
      rw [ofReal_norm]
      simpa only [ProbabilityMeasure.coe_mk] using Lp.enorm_def (hK.operator t v)
    simpa only [he, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal hlim
  -- The restart has law P; bounded weighting is controlled by L² error.
  exact ErgodicTheory.weighted_L2_error_tendsto _ P _
    (extension_restart_preserving M P hP S T hST) Y hY hYbound
    (fun t => hK.operator t v) (fun t => by
      have hi : MemLp (hK.operator t v : State → ℝ) 2 P := by
        simpa only [ProbabilityMeasure.coe_mk] using Lp.memLp (hK.operator t v)
      exact hi.integrable (by norm_num))
    Filter.atTop hn

/-- `separated_window_homogeneous_identity` and `restart_weighted_operator_tendsto`:
strong L² mixing of the stationary transition semigroup makes separated-window
correlations converge to the product of their means. -/
theorem separated_window_mixing
    (M : SHEModel Ω) (P : Measure State) [IsProbabilityMeasure P]
    (hP : is_invariant_initial M P)
    (Q : Measure Gamma) (hQ : IsExtension M P Q)
    (K : ℝ≥0 → Kernel State State)
    (hread : ∀ t f, K t f = sheKernel M 0 ⟨(t : ℝ), t.2⟩ f)
    (hK : ErgodicTheory.IsStationaryMarkovSemigroup (⟨P, inferInstance⟩ : ProbabilityMeasure State) K)
    (hmix : ∀ (f : State → ℝ) (hf : MemLp f 2 P),
      Filter.Tendsto (fun t : ℝ≥0 => ‖hK.operator t
        ((hf.sub (memLp_const (∫ x, f x ∂P))).toLp
          (fun x => f x - ∫ y, f y ∂P))‖) Filter.atTop (nhds 0))
    (S T : ℝ) (hST : S ≤ T) (a b : GammaS S → ℝ)
    (ha : Measurable a) (hb : Measurable b)
    (haB : ∀ p, |a p| ≤ 1) (hbB : ∀ p, |b p| ≤ 1)
    (haHist : Measurable[history M S T] (fun z => a (jointS M S z))) :
    Integrable (fun p => a (restrictS S p)) Q ∧
    Integrable (fun p => b (restrictS S p)) Q ∧
    (∀ t, Integrable (fun p => a (restrictS S p) * b (restrictS S (theta t p))) Q) ∧
    Filter.Tendsto (fun t : ℝ => ∫ p, a (restrictS S p) * b (restrictS S (theta t p)) ∂Q)
      Filter.atTop (nhds ((∫ p, a (restrictS S p) ∂Q) * ∫ p, b (restrictS S p) ∂Q)) := by
  let := (sample_probability_provider M).2.1
  let := hQ.1
  let μ := (sampleProbability M).prod P
  let Y := fun z : Sample M × State => a (jointS M S z)
  let ψ := fun g : State => ∫ ω, b (jointS M S (ω, g)) ∂sampleProbability M
  let c := ∫ g, ψ g ∂P
  let φ := fun g => ψ g - c
  let hab : IsBoundedBorelTest a := ⟨ha, 1, haB⟩
  let hbb : IsBoundedBorelTest b := ⟨hb, 1, hbB⟩
  have hψ : MemLp ψ 2 P := (fresh_window_memLp M P S b hbb).2
  have hφ : MemLp φ 2 P := hψ.sub (memLp_const c)
  have hY : Measurable Y := ha.comp (measurable_jointS M S)
  have hYi : Integrable Y μ := ⟨hY.aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (ae_of_all _ fun z => haB _)⟩
  -- The stationary window marginal and Fubini identify both means.
  have hYa : (∫ z, Y z ∂μ) = ∫ p, a (restrictS S p) ∂Q := by
    rw [integral_prod_symm _ hYi]
    exact (fresh_window_mean M P Q hQ S a hab).2.2.2
  have hcb : c = ∫ p, b (restrictS S p) ∂Q :=
    (fresh_window_mean M P Q hQ S b hbb).2.2.2
  -- The L² operator of the centered fresh mean has vanishing weighted expectation.
  have hw := restart_weighted_operator_tendsto M P hP K hK S T hST Y
    hY.aestronglyMeasurable (ae_of_all _ fun z => haB _) (hφ.toLp φ) (hmix ψ hψ)
  let F := fun t : ℝ => ∫ p, a (restrictS S p) * b (restrictS S (theta t p)) ∂Q
  let w := fun t : ℝ≥0 => ∫ z, Y z *
    hK.operator t (hφ.toLp φ) (sols M S ⟨T, hST⟩ z.1 z.2) ∂μ
  have he (t : ℝ≥0) : F ((t : ℝ) + (T - S)) -
      (∫ p, a (restrictS S p) ∂Q) * ∫ p, b (restrictS S p) ∂Q = w t := by
    have hi := separated_window_homogeneous_identity M P Q hQ K hread S T (t : ℝ)
      hST t.2 a b hab hbb haHist
    rw [Real.toNNReal_coe] at hi
    have hop := restart_operator_ae M P hP K hK S T hST t φ hφ
    have hint : (∫ z, Y z * hK.operator t (hφ.toLp φ)
        (sols M S ⟨T, hST⟩ z.1 z.2) ∂μ) =
        ∫ z, Y z * ((∫ g, ψ g ∂K t (sols M S ⟨T, hST⟩ z.1 z.2)) - c) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hop] with z hz
      rw [hz]
      let : IsMarkovKernel (K t) := hK.1 t
      rw [show φ = fun g => ψ g - c from rfl,
        integral_sub (hi.2.1 z) (integrable_const c)]
      simp only [integral_const, probReal_univ, one_smul]
      rfl
    have hconst : Integrable (fun z => Y z * c) μ := hYi.mul_const c
    rw [← hYa, ← hcb]
    change F _ - (∫ z, Y z ∂μ) * c = w t
    rw [show F _ = _ from hi.2.2.2.2, ← integral_mul_const]
    rw [← integral_sub hi.2.2.1 hconst]
    rw [show w t = _ from hint]
    apply integral_congr_ae
    filter_upwards [] with z
    ring
  -- First take the separated limit, then translate by the fixed window offset.
  have hshift : Filter.Tendsto (fun t : ℝ => F (t + (T - S)) -
      (∫ p, a (restrictS S p) ∂Q) * ∫ p, b (restrictS S p) ∂Q)
      Filter.atTop (nhds 0) := by
    have hwlim : Filter.Tendsto w Filter.atTop (nhds 0) := hw.2
    apply (hwlim.comp tendsto_real_toNNReal_atTop).congr'
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
    simpa only [Function.comp_def, Real.coe_toNNReal t ht] using (he (Real.toNNReal t)).symm
  have hF : Filter.Tendsto F Filter.atTop
      (nhds ((∫ p, a (restrictS S p) ∂Q) * ∫ p, b (restrictS S p) ∂Q)) := by
    have h := hshift.add_const ((∫ p, a (restrictS S p) ∂Q) * ∫ p, b (restrictS S p) ∂Q)
    have hs : Filter.Tendsto (fun t : ℝ => t - (T - S)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using h.comp hs
  refine ⟨(fresh_window_mean M P Q hQ S a hab).2.2.1,
    (fresh_window_mean M P Q hQ S b hbb).2.2.1, ?_, hF⟩
  intro t
  have hm : Measurable (fun p => a (restrictS S p) * b (restrictS S (theta t p))) :=
    (ha.comp (continuous_restrictS S).measurable).mul
      ((hb.comp (continuous_restrictS S).measurable).comp
        (continuous_theta.measurable.comp (measurable_const.prodMk measurable_id)))
  refine ⟨hm.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := 1) (ae_of_all _ fun p => ?_)⟩
  rw [Real.norm_eq_abs, abs_mul]
  exact (mul_le_mul (haB _) (hbB _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)

private theorem event_correlation_integral (Q : Measure Gamma) [IsProbabilityMeasure Q]
    (A B : Set Gamma) (hA : MeasurableSet A) (hB : MeasurableSet B) (t : ℝ) :
    Integrable (fun p => A.indicator (fun _ => (1 : ℝ)) p *
      B.indicator (fun _ => (1 : ℝ)) (theta t p)) Q ∧
    (∫ p, A.indicator (fun _ => (1 : ℝ)) p *
      B.indicator (fun _ => (1 : ℝ)) (theta t p) ∂Q) =
      (Q (A ∩ theta t ⁻¹' B)).toReal := by
  classical
  have ht := continuous_theta.measurable.comp
    (measurable_const.prodMk measurable_id : Measurable (fun p : Gamma => (t, p)))
  -- Rewrite the indicator product as the indicator of the intersection.
  have he : (fun p => A.indicator (fun _ => (1 : ℝ)) p *
      B.indicator (fun _ => (1 : ℝ)) (theta t p)) =
      (A ∩ theta t ⁻¹' B).indicator (fun _ => (1 : ℝ)) := by
    funext p
    by_cases h : p ∈ A <;> by_cases h' : theta t p ∈ B <;> simp [h, h']
  rw [he]
  exact ⟨(integrable_const (1 : ℝ)).indicator (hA.inter (hB.preimage ht)),
    integral_indicator_one (hA.inter (hB.preimage ht))⟩

private theorem correlation_approximation_bound (Q : Measure Gamma) [IsProbabilityMeasure Q]
    (hQ : is_shift_invariant Q) (A B C D : Set Gamma)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C) (hD : MeasurableSet D)
    (t : ℝ) :
    |(Q (A ∩ theta t ⁻¹' B)).toReal - (Q (C ∩ theta t ⁻¹' D)).toReal| ≤
      (Q (symmDiff A C)).toReal + (Q (symmDiff B D)).toReal := by
  have hp : MeasurePreserving (theta t) Q Q :=
    ⟨continuous_theta.measurable.comp (measurable_const.prodMk measurable_id), hQ t⟩
  -- Invariance makes the symmetric-difference bound uniform in the shift.
  have hsub : symmDiff (A ∩ theta t ⁻¹' B) (C ∩ theta t ⁻¹' D) ⊆
      symmDiff A C ∪ theta t ⁻¹' symmDiff B D := by
    intro p
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union, Set.mem_preimage]
    tauto
  calc
    _ ≤ Q.real (symmDiff (A ∩ theta t ⁻¹' B) (C ∩ theta t ⁻¹' D)) :=
      abs_measureReal_sub_le_measureReal_symmDiff
        (hA.inter (hB.preimage hp.measurable)).nullMeasurableSet
        (hC.inter (hD.preimage hp.measurable)).nullMeasurableSet
    _ ≤ Q.real (symmDiff A C ∪ theta t ⁻¹' symmDiff B D) := measureReal_mono hsub
    _ ≤ Q.real (symmDiff A C) + Q.real (theta t ⁻¹' symmDiff B D) := measureReal_union_le _ _
    _ = _ := by
      rw [hp.measureReal_preimage (hB.symmDiff hD).nullMeasurableSet]
      rfl

private theorem window_event_mixing (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (hP : is_invariant_initial M P)
    (Q : Measure Gamma) (hQ : IsExtension M P Q)
    (K : ℝ≥0 → Kernel State State)
    (hread : ∀ t f, K t f = sheKernel M 0 ⟨(t : ℝ), t.2⟩ f)
    (hK : ErgodicTheory.IsStationaryMarkovSemigroup (⟨P, inferInstance⟩ : ProbabilityMeasure State) K)
    (hmix : ∀ (f : State → ℝ) (hf : MemLp f 2 P),
      Tendsto (fun t : ℝ≥0 => ‖hK.operator t
        ((hf.sub (memLp_const (∫ x, f x ∂P))).toLp
          (fun x => f x - ∫ y, f y ∂P))‖) atTop (nhds 0))
    (n : ℕ) (C D : Set (BoundedWindowIndex n → ℝ))
    (hC : MeasurableSet C) (hD : MeasurableSet D) :
    Tendsto (fun t : ℝ => (Q ((boundedWindow n ⁻¹' C) ∩
      theta t ⁻¹' (boundedWindow n ⁻¹' D))).toReal) atTop
      (nhds ((Q (boundedWindow n ⁻¹' C)).toReal * (Q (boundedWindow n ⁻¹' D)).toReal)) := by
  classical
  let := hQ.1
  let a := fun p : GammaS (-(n : ℝ)) => C.indicator (fun _ => (1 : ℝ)) (boundedWindowS n p)
  let b := fun p : GammaS (-(n : ℝ)) => D.indicator (fun _ => (1 : ℝ)) (boundedWindowS n p)
  have ha : Measurable a := (measurable_const.indicator hC).comp (measurable_boundedWindowS n)
  have hb : Measurable b := (measurable_const.indicator hD).comp (measurable_boundedWindowS n)
  have haB (p) : |a p| ≤ 1 := by dsimp [a]; by_cases h : boundedWindowS n p ∈ C <;> simp [h]
  have hbB (p) : |b p| ≤ 1 := by dsimp [b]; by_cases h : boundedWindowS n p ∈ D <;> simp [h]
  have haHist : Measurable[history M (-(n : ℝ)) n]
      (fun z => a (jointS M (-(n : ℝ)) z)) :=
    (measurable_const.indicator hC).comp (measurable_boundedWindowS_jointS M n)
  -- Apply separated-window mixing to the two indicator tests.
  obtain ⟨_, _, _, hm⟩ := separated_window_mixing M P hP Q hQ K hread hK hmix
    (-(n : ℝ)) n (by linarith [Nat.cast_nonneg (α := ℝ) n]) a b ha hb haB hbB haHist
  have hA := (measurable_boundedWindow n) hC
  have hB := (measurable_boundedWindow n) hD
  have he (t : ℝ) : (∫ p, a (restrictS (-(n : ℝ)) p) *
      b (restrictS (-(n : ℝ)) (theta t p)) ∂Q) =
      (Q ((boundedWindow n ⁻¹' C) ∩ theta t ⁻¹' (boundedWindow n ⁻¹' D))).toReal :=
    (event_correlation_integral Q _ _ hA hB t).2
  have hma : (∫ p, a (restrictS (-(n : ℝ)) p) ∂Q) = (Q (boundedWindow n ⁻¹' C)).toReal :=
    integral_indicator_one hA
  have hmb : (∫ p, b (restrictS (-(n : ℝ)) p) ∂Q) = (Q (boundedWindow n ⁻¹' D)).toReal :=
    integral_indicator_one hB
  simp only [he, hma, hmb] at hm
  exact hm

/-- `exists_common_boundedWindow_approx` and `separated_window_mixing`:
strong L² transition mixing gives correlations for all measurable extension events. -/
theorem extension_event_mixing (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (hP : is_invariant_initial M P)
    (Q : Measure Gamma) (hQ : IsExtension M P Q)
    (K : ℝ≥0 → Kernel State State)
    (hread : ∀ t f, K t f = sheKernel M 0 ⟨(t : ℝ), t.2⟩ f)
    (hK : ErgodicTheory.IsStationaryMarkovSemigroup (⟨P, inferInstance⟩ : ProbabilityMeasure State) K)
    (hmix : ∀ (f : State → ℝ) (hf : MemLp f 2 P),
      Tendsto (fun t : ℝ≥0 => ‖hK.operator t
        ((hf.sub (memLp_const (∫ x, f x ∂P))).toLp
          (fun x => f x - ∫ y, f y ∂P))‖) atTop (nhds 0))
    (A B : Set Gamma) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    Tendsto (fun t : ℝ => (Q (A ∩ theta t ⁻¹' B)).toReal) atTop
      (nhds ((Q A).toReal * (Q B).toReal)) := by
  let := hQ.1
  have hInv := (exists_unique_extension_provider M P hP).2.2 Q hQ
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  -- Approximate both events by events in the same bounded window.
  have hδ : 0 < ε / 8 := by positivity
  obtain ⟨n, C, D, hC, hD, heC, heD⟩ := exists_common_boundedWindow_approx Q A B hA hB
    (ENNReal.ofReal_pos.mpr hδ)
  let A' := boundedWindow n ⁻¹' C
  let B' := boundedWindow n ⁻¹' D
  have hA' : MeasurableSet A' := (measurable_boundedWindow n) hC
  have hB' : MeasurableSet B' := (measurable_boundedWindow n) hD
  let dA := (Q (symmDiff A A')).toReal
  let dB := (Q (symmDiff B B')).toReal
  have hdA : dA < ε / 8 := by
    exact (ENNReal.toReal_lt_toReal (measure_ne_top Q _) ENNReal.ofReal_ne_top).mpr heC |>.trans_eq
      (ENNReal.toReal_ofReal hδ.le)
  have hdB : dB < ε / 8 := by
    exact (ENNReal.toReal_lt_toReal (measure_ne_top Q _) ENNReal.ofReal_ne_top).mpr heD |>.trans_eq
      (ENNReal.toReal_ofReal hδ.le)
  have hgm := window_event_mixing M P hP Q hQ K hread hK hmix n C D hC hD
  have herr (t : ℝ) :
      |(Q (A ∩ theta t ⁻¹' B)).toReal - (Q (A' ∩ theta t ⁻¹' B')).toReal| ≤ dA + dB :=
    correlation_approximation_bound Q hInv A B A' B' hA hB hA' hB' t
  have hprod : |(Q A').toReal * (Q B').toReal - (Q A).toReal * (Q B).toReal| ≤ dA + dB := by
    rw [abs_sub_comm]
    have he : (Q A).toReal * (Q B).toReal - (Q A').toReal * (Q B').toReal =
        ((Q A).toReal - (Q A').toReal) * (Q B).toReal +
          (Q A').toReal * ((Q B).toReal - (Q B').toReal) := by ring
    rw [he]
    calc
      _ ≤ |(Q A).toReal - (Q A').toReal| * (Q B).toReal +
          (Q A').toReal * |(Q B).toReal - (Q B').toReal| := by
        simpa only [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using abs_add_le
          (((Q A).toReal - (Q A').toReal) * (Q B).toReal)
          ((Q A').toReal * ((Q B).toReal - (Q B').toReal))
      _ ≤ dA * 1 + 1 * dB := by
        apply add_le_add
        · exact mul_le_mul (abs_measureReal_sub_le_measureReal_symmDiff hA.nullMeasurableSet
            hA'.nullMeasurableSet) measureReal_le_one ENNReal.toReal_nonneg ENNReal.toReal_nonneg
        · exact mul_le_mul measureReal_le_one
            (abs_measureReal_sub_le_measureReal_symmDiff hB.nullMeasurableSet hB'.nullMeasurableSet)
            (abs_nonneg _) zero_le_one
      _ = dA + dB := by ring
  -- Shift invariance controls both approximation errors uniformly in time.
  filter_upwards [Metric.tendsto_nhds.mp hgm (ε / 2) (by positivity)] with t ht
  have htri := dist_triangle (Q (A ∩ theta t ⁻¹' B)).toReal
    (Q (A' ∩ theta t ⁻¹' B')).toReal ((Q A).toReal * (Q B).toReal)
  have htri' := dist_triangle (Q (A' ∩ theta t ⁻¹' B')).toReal
    ((Q A').toReal * (Q B').toReal) ((Q A).toReal * (Q B).toReal)
  simp only [Real.dist_eq] at ht htri htri' ⊢
  have he := herr t
  linarith

private theorem positive_shift_ergodic (Q : Measure Gamma) [IsProbabilityMeasure Q]
    (hInv : is_shift_invariant Q)
    (hmix : ∀ A B : Set Gamma, MeasurableSet A → MeasurableSet B →
      Tendsto (fun t : ℝ => (Q (A ∩ theta t ⁻¹' B)).toReal) atTop
        (nhds ((Q A).toReal * (Q B).toReal)))
    (u : ℝ) (hu : 0 < u) : Ergodic (theta u) Q := by
  have hpres : MeasurePreserving (theta u) Q Q :=
    ⟨continuous_theta.measurable.comp (measurable_const.prodMk measurable_id), hInv u⟩
  refine { hpres with aeconst_set := ?_ }
  intro A hA hAinv
  -- Repeated shifts are the iterates of the fixed shift.
  have hiter (n : ℕ) : (theta u)^[n] = theta ((n : ℝ) * u) := by
    induction n with
    | zero =>
        funext p
        simp only [Function.iterate_zero, id_eq, Nat.cast_zero, zero_mul, theta_zero]
    | succ n ih =>
        funext p
        rw [Function.iterate_succ_apply', ih, Nat.cast_succ, add_mul, one_mul, theta_add]
        rw [← theta_add, ← theta_add, add_comm]
  have hinv (n : ℕ) : theta ((n : ℝ) * u) ⁻¹' A = A := by
    rw [← hiter]
    exact Function.IsFixedPt.preimage_iterate hAinv n
  -- Mixing along n u and invariance force the event mass to equal its square.
  have hseq : Tendsto (fun n : ℕ => (Q (A ∩ theta ((n : ℝ) * u) ⁻¹' A)).toReal)
      atTop (nhds ((Q A).toReal * (Q A).toReal)) := by
    apply (hmix A A hA hA).comp
    simpa only [mul_comm] using
      (tendsto_natCast_atTop_atTop.const_mul_atTop hu : Tendsto (fun n : ℕ => u * (n : ℝ)) atTop atTop)
  have hconst : Tendsto (fun n : ℕ => (Q (A ∩ theta ((n : ℝ) * u) ⁻¹' A)).toReal)
      atTop (nhds ((Q A).toReal)) := by
    simp only [hinv, Set.inter_self]
    exact tendsto_const_nhds
  have hsquare := tendsto_nhds_unique hconst hseq
  have hreal : (Q A).toReal = 0 ∨ (Q A).toReal = 1 := by
    have h : (Q A).toReal * ((Q A).toReal - 1) = 0 := by nlinarith only [hsquare]
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  have hmeasure : Q A = 0 ∨ Q A = 1 := by
    have hback := ENNReal.ofReal_toReal (measure_ne_top Q A)
    rcases hreal with hzero | hone
    · left
      simpa only [hzero, ENNReal.ofReal_zero] using hback.symm
    · right
      simpa only [hone, ENNReal.ofReal_one] using hback.symm
  -- Convert the zero-one law to the set formulation of ergodicity.
  apply eventuallyEmptyOrUniv_iff.mpr
  rcases hmeasure with hz | ho
  · right
    exact measure_eq_zero_iff_ae_notMem.mp hz
  · left
    have hz : Q Aᶜ = 0 := by
      rw [measure_compl hA (measure_ne_top Q _), ho, measure_univ, tsub_self]
    exact (measure_eq_zero_iff_ae_notMem.mp hz).mono fun x hx => by simpa only [Set.mem_compl_iff, not_not] using hx

/-- `extension_event_mixing`: every nonzero shift of the stationary extension is ergodic. -/
theorem extension_shift_ergodic (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (hP : is_invariant_initial M P)
    (Q : Measure Gamma) (hQ : IsExtension M P Q)
    (K : ℝ≥0 → Kernel State State)
    (hread : ∀ t f, K t f = sheKernel M 0 ⟨(t : ℝ), t.2⟩ f)
    (hK : ErgodicTheory.IsStationaryMarkovSemigroup (⟨P, inferInstance⟩ : ProbabilityMeasure State) K)
    (hmix : ∀ (f : State → ℝ) (hf : MemLp f 2 P),
      Tendsto (fun t : ℝ≥0 => ‖hK.operator t
        ((hf.sub (memLp_const (∫ x, f x ∂P))).toLp
          (fun x => f x - ∫ y, f y ∂P))‖) atTop (nhds 0))
    (u : ℝ) (hu : u ≠ 0) : Ergodic (theta u) Q := by
  let := hQ.1
  have hInv := (exists_unique_extension_provider M P hP).2.2 Q hQ
  have hm A B hA hB := extension_event_mixing M P hP Q hQ K hread hK hmix A B hA hB
  by_cases hup : 0 < u
  · exact positive_shift_ergodic Q hInv hm u hup
  · have hn : 0 < -u := neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hup) hu)
    -- Negative translation is the inverse of the positive measurable equivalence.
    let e : Gamma ≃ᵐ Gamma :=
      { toFun := theta (-u)
        invFun := theta u
        left_inv := fun p => by rw [← theta_add, add_neg_cancel, theta_zero]
        right_inv := fun p => by rw [← theta_add, neg_add_cancel, theta_zero]
        measurable_toFun := continuous_theta.measurable.comp (measurable_const.prodMk measurable_id)
        measurable_invFun := continuous_theta.measurable.comp (measurable_const.prodMk measurable_id) }
    have he : Ergodic e Q := positive_shift_ergodic Q hInv hm (-u) hn
    exact he.symm

/-- `exists_stationary_state_readout` and `extension_shift_ergodic`: the literal
stationary state readout is ergodic under every nonzero state shift. -/
theorem stationary_state_readout_ergodic (M : SHEModel Ω) (P : Measure State)
    [IsProbabilityMeasure P] (hP : is_invariant_initial M P)
    (Q : Measure Gamma) (hQ : IsExtension M P Q)
    (K : ℝ≥0 → Kernel State State)
    (hread : ∀ t f, K t f = sheKernel M 0 ⟨(t : ℝ), t.2⟩ f)
    (hK : ErgodicTheory.IsStationaryMarkovSemigroup (⟨P, inferInstance⟩ : ProbabilityMeasure State) K)
    (hmix : ∀ (f : State → ℝ) (hf : MemLp f 2 P),
      Tendsto (fun t : ℝ≥0 => ‖hK.operator t
        ((hf.sub (memLp_const (∫ x, f x ∂P))).toLp
          (fun x => f x - ∫ y, f y ∂P))‖) atTop (nhds 0)) :
    ∃ F : Gamma → ℝ → State, Measurable F ∧
      (∀ u p, F (theta u p) = stateShift u (F p)) ∧
      (∀ u : ℝ, u ≠ 0 → Ergodic (stateShift u) (Q.map F)) ∧
      (∃ G : GammaS 0 → (Set.Ici (0 : ℝ) → State), Measurable G ∧
        (∀ p, G (restrictS 0 p) = fun t : Set.Ici (0 : ℝ) => F p t) ∧
        ∀ (z : Sample M × State) (t : Set.Ici (0 : ℝ)),
          G (jointS M 0 z) t = sols M 0 t z.1 z.2) := by
  obtain ⟨F, hF, hshift, ⟨G, hG, hfactor, hjoint⟩, _⟩ := exists_stationary_state_readout
  refine ⟨F, hF, hshift, ?_, G, hG, hfactor, ?_⟩
  · intro u hu
    have hs : Measurable (stateShift u) := Measurable.of_eval fun t => measurable_pi_apply (t + u)
    -- Equivariance transfers ergodicity to the image law of the literal readout.
    exact ErgodicTheory.ergodic_ae_factor Q (theta u) (stateShift u) F
      (extension_shift_ergodic M P hP Q hQ K hread hK hmix u hu) hs hF
      (ae_of_all _ (hshift u))
  · exact hjoint M

end KPZErgodicity.AppendixCExtension
