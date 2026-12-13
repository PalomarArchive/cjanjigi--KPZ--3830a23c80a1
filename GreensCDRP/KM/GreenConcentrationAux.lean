module

public import GreensCDRP.Setting.GreenFunction
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Chaos.Moment.NegativeSubmultiplicativity
public import GreensCDRP.Chaos.Moment.NegativeExponential
public import GreensCDRP.Chaos.Positivity.Positive
public import GreensCDRP.WalshChaos.ChaosIsometry
public import GreensCDRP.WalshChaos.RhoKSnoc
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic

@[expose] public section

/-! # Integrable logarithms and bridge means

Helpers for route B, step 1, of `lm:Z-grid` in the KPZ resubmission.
The normalized bridge measure is used before applying log Jensen.
-/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace GreensCDRP

/-- The positive and inverse first moments dominate the logarithm in
the bridge-Jensen argument for `lm:Z-grid`. -/
theorem abs_log_le_self_add_inv {x : ℝ} (hx : 0 < x) :
    |Real.log x| ≤ x + x⁻¹ := by
  apply abs_le.mpr
  constructor
  · have h := Real.neg_inv_le_log hx.le
    linarith only [h, hx]
  · have h := Real.log_le_self hx.le
    linarith only [h, inv_nonneg.mpr hx.le]

/-- Positive and inverse first moments give log integrability; route B
for `lm:Z-grid`. -/
theorem integrable_log_of_integrable_inv {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Ω → ℝ) (hf : ∀ᵐ ω ∂P, 0 < f ω)
    (hi : Integrable f P) (hinv : Integrable (fun ω => (f ω)⁻¹) P) :
    Integrable (fun ω => Real.log (f ω)) P := by
  apply (hi.add hinv).mono' hi.aemeasurable.log.aestronglyMeasurable
  filter_upwards [hf] with ω hω
  exact (Real.norm_eq_abs _).trans_le (abs_log_le_self_add_inv hω)

/-- The annealed normalized point kernel has mean one; the order-zero
and orthogonality conventions of `eq:SHEchaos`, used in `lm:Z-grid`. -/
theorem isRnField_integrable_and_integral_eq_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω)
    (hW : IsWhiteNoise P W) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) (s y t x β : ℝ) (hst : s < t) :
    Integrable (fun ω => Z ω (⟨(s, y, t, x), hst.le⟩, β)) P ∧
      (∫ ω, Z ω (⟨(s, y, t, x), hst.le⟩, β) ∂P) = 1 := by
  classical
  obtain ⟨_, I, hI, hpt⟩ := hZ
  obtain ⟨V, ⟨g, hg, hsum⟩, he⟩ := (hpt s y t x β hst.le).1 hst
  have hVi : Integrable (fun ω => V ω) P := (Lp.memLp V).integrable (by norm_num)
  have hi : Integrable (fun ω => Z ω (⟨(s, y, t, x), hst.le⟩, β)) P :=
    ((integrable_const 1).add hVi).congr he.symm
  -- Order zero represents the constant one; every positive order is orthogonal to it.
  let f₀ : Lp ℝ 2 (volume : Measure (Fin 0 → ℝ × ℝ)) :=
    indicatorConstLp 2 MeasurableSet.univ (by simp) 1
  obtain ⟨one, hone, hI₀⟩ := exists_multipleWienerIntegral_zero_eq_smul P W (I 0) (hI 0)
  have hf₀ : (f₀ : (Fin 0 → ℝ × ℝ) → ℝ) =ᵐ[volume] fun _ => 1 := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := MeasurableSet.univ)
      (hμs := (show (volume : Measure (Fin 0 → ℝ × ℝ)) Set.univ ≠ ∞ from by simp))
      (c := (1 : ℝ))] with q hq
    simpa only [f₀, Set.indicator_univ] using hq
  have hzero (k : ℕ) (hk : 1 ≤ k) : inner ℝ one (I k (g k)) = 0 := by
    have hsupport : ∀ᵐ q ∂(volume : Measure (Fin k → ℝ × ℝ)),
        ¬ StrictMono (fun i => (q i).1) → g k q = 0 := by
      filter_upwards [hg k hk] with q hq hn
      rw [hq]
      have hz : rhoK k s y t x q = 0 := by
        apply le_antisymm _ (rhoK_nonneg k s y t x q)
        exact le_of_not_gt (fun hp => hn ((rhoK_pos_iff k s y t x q).mp hp).2.1)
      rw [hz, zero_div]
    have horth := inner_multipleWienerIntegral_eq_zero_of_ne P W hW I hI 0 k
      (by omega) f₀ (g k) (ae_of_all _ fun q hn =>
        (hn (fun i => Fin.elim0 i)).elim) hsupport
    rw [hI₀ f₀ 1 hf₀, one_smul] at horth
    exact horth
  have hlim : Tendsto (fun n => inner ℝ one (∑ k ∈ Finset.Icc 1 n, β ^ k • I k (g k)))
      atTop (𝓝 (inner ℝ one V)) := (tendsto_const_nhds (x := one)).inner hsum
  have hsumzero (n : ℕ) : inner ℝ one (∑ k ∈ Finset.Icc 1 n, β ^ k • I k (g k)) = 0 := by
    rw [inner_sum]
    apply Finset.sum_eq_zero
    intro k hk
    rw [real_inner_smul_right, hzero k (Finset.mem_Icc.mp hk).1, mul_zero]
  have hVzero : inner ℝ one V = 0 := by
    apply tendsto_nhds_unique hlim
    simpa only [hsumzero] using (tendsto_const_nhds (x := (0 : ℝ)))
  have hmean : (∫ ω, V ω ∂P) = 0 := by
    rw [← hVzero, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hone] with ω hω
    simp only [hω, RCLike.inner_apply, conj_trivial, mul_one]
  refine ⟨hi, ?_⟩
  rw [integral_congr_ae he, integral_add (integrable_const 1) hVi,
    integral_const, probReal_univ, one_smul, hmean, add_zero]

/-- The fixed-endpoint log is integrable by the two first moments;
route B, bridge Jensen for `lm:Z-grid`. -/
theorem isRnField_integrable_log {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω)
    (hW : IsWhiteNoise P W) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) (s y t x β : ℝ) (hst : s < t) :
    Integrable (fun ω => Real.log (Z ω (⟨(s, y, t, x), hst.le⟩, β))) P := by
  have hp := (isRnField_ae_positive Ω P W hW Z hZ).mono fun _ h => h s y t x β hst.le
  have hinv := isRnField_integrable_negative_power P W hW Z hZ 1 one_pos s y t x β hst
  simp only [Real.rpow_neg_one] at hinv
  exact integrable_log_of_integrable_inv P _ hp
    (isRnField_integrable_and_integral_eq_one P W hW Z hZ s y t x β hst).1 hinv

/-- Log Jensen on a probability measure, proved by its tangent at the
positive mean; the bridge-Jensen step of `lm:Z-grid`. -/
theorem integral_log_le_log_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ)
    (hf : ∀ᵐ z ∂μ, 0 < f z) (hi : Integrable f μ)
    (hl : Integrable (fun z => Real.log (f z)) μ) (ha : 0 < ∫ z, f z ∂μ) :
    (∫ z, Real.log (f z) ∂μ) ≤ Real.log (∫ z, f z ∂μ) := by
  let a := ∫ z, f z ∂μ
  have htangent : ∀ᵐ z ∂μ, Real.log (f z) - Real.log a ≤ f z / a - 1 := by
    filter_upwards [hf] with z hz
    rw [← Real.log_div hz.ne' ha.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hz ha)
  have hb := integral_mono_ae (hl.sub (integrable_const _))
    ((hi.div_const a).sub (integrable_const 1)) htangent
  change (∫ z, Real.log (f z) - Real.log a ∂μ) ≤ (∫ z, f z / a - 1 ∂μ) at hb
  rw [integral_sub hl (integrable_const _), integral_sub (hi.div_const a)
    (integrable_const 1), integral_div] at hb
  simpa only [integral_const, probReal_univ, one_smul, a, div_self ha.ne',
    sub_self, sub_nonpos] using hb

/-- An integrable marginal law makes a jointly measurable family integrable
over an independent probability index; the Fubini step in `lm:Z-grid`. -/
theorem integrable_prod_of_identDistrib_sections {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : Ω → α → ℝ) (X : Ω → ℝ)
    (hm : Measurable (Function.uncurry f)) (hi : Integrable X P)
    (hd : ∀ z, ProbabilityTheory.IdentDistrib (fun ω => f ω z) X P P) :
    Integrable (Function.uncurry f) (P.prod μ) := by
  apply (integrable_prod_iff' hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun z => (hd z).symm.integrable_snd hi, ?_⟩
  have hn : (fun z => ∫ ω, ‖f ω z‖ ∂P) = fun _ : α => ∫ ω, ‖X ω‖ ∂P := by
    funext z
    exact ((hd z).comp measurable_norm).integral_eq
  change Integrable (fun z => ∫ ω, ‖f ω z‖ ∂P) μ
  rw [hn]
  exact integrable_const _

/-- Normalized log means are superadditive by log Jensen on the heat bridge,
then root-law covariance and Fubini; route B, step 1 of `lm:Z-grid`. -/
theorem isRnField_log_mean_superadditive {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω)
    (hW : IsWhiteNoise P W) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun ω => Real.log (Z ω (⟨(0, 0, a, 0), ha.le⟩, 1))) P ∧
    Integrable (fun ω => Real.log (Z ω (⟨(0, 0, b, 0), hb.le⟩, 1))) P ∧
    Integrable (fun ω => Real.log (Z ω (⟨(0, 0, a + b, 0), (add_pos ha hb).le⟩, 1))) P ∧
    (∫ ω, Real.log (Z ω (⟨(0, 0, a, 0), ha.le⟩, 1)) ∂P) +
      (∫ ω, Real.log (Z ω (⟨(0, 0, b, 0), hb.le⟩, 1)) ∂P) ≤
      ∫ ω, Real.log (Z ω (⟨(0, 0, a + b, 0), (add_pos ha hb).le⟩, 1)) ∂P := by
  let μ := (volume : Measure ℝ).withDensity (fun z => ENNReal.ofReal
    (heat (a + b - a) (0 - z) * heat (a - 0) (z - 0) / heat (a + b - 0) (0 - 0)))
  have : IsProbabilityMeasure μ := isProbabilityMeasure_bridge_split 0 0 a (a + b) 0 ha
    (lt_add_of_pos_right a hb)
  let F₁ : Ω → ℝ → ℝ := fun ω z => Z ω (⟨(0, 0, a, z), ha.le⟩, 1)
  let F₂ : Ω → ℝ → ℝ := fun ω z => Z ω (⟨(a, z, a + b, 0), (lt_add_of_pos_right a hb).le⟩, 1)
  have hd₁ (z : ℝ) := (isRnField_eval_root_identDistrib P W hW Z hZ 0 0 a z 1 ha).comp
    measurable_id.log
  have hd₂ (z : ℝ) := (isRnField_eval_root_identDistrib P W hW Z hZ a z (a + b) 0 1
    (lt_add_of_pos_right a hb)).comp measurable_id.log
  simp only [sub_zero] at hd₁
  have htime : a + b - a = b := by ring
  simp only [htime] at hd₂
  dsimp only [Function.comp_def, id_eq] at hd₁ hd₂
  have hma : Measurable (Function.uncurry F₁) := by
    have hm := measurable_uncurry_of_continuous_of_measurable (u := fun z ω => F₁ ω z)
      (fun ω => (Z ω).continuous.comp (by fun_prop))
      (fun _ => (ContinuousMap.measurable_eval _).comp hZ.1)
    exact hm.comp measurable_swap
  have hmb : Measurable (Function.uncurry F₂) := by
    have hm := measurable_uncurry_of_continuous_of_measurable (u := fun z ω => F₂ ω z)
      (fun ω => (Z ω).continuous.comp (by fun_prop))
      (fun _ => (ContinuousMap.measurable_eval _).comp hZ.1)
    exact hm.comp measurable_swap
  have hia := isRnField_integrable_log P W hW Z hZ 0 0 a 0 1 ha
  have hib := isRnField_integrable_log P W hW Z hZ 0 0 b 0 1 hb
  have his := isRnField_integrable_log P W hW Z hZ 0 0 (a + b) 0 1 (add_pos ha hb)
  refine ⟨hia, hib, his, ?_⟩
  have hi₁ := integrable_prod_of_identDistrib_sections P μ (fun ω z => Real.log (F₁ ω z))
    _ hma.log hia hd₁
  have hi₂ := integrable_prod_of_identDistrib_sections P μ (fun ω z => Real.log (F₂ ω z))
    _ hmb.log hib hd₂
  have hi := hi₁.add hi₂
  have hpos := isRnField_ae_positive Ω P W hW Z hZ
  have hCK := isRnField_bridge_split P W hW Z hZ 0 0 a (a + b) 0 1 ha
    (lt_add_of_pos_right a hb) one_ne_zero
  -- Concavity bounds the bridge average of the two logarithms by the full log.
  have hj : ∀ᵐ ω ∂P,
      (∫ z, (Real.log (F₁ ω z) + Real.log (F₂ ω z)) ∂μ) ≤
        Real.log (Z ω (⟨(0, 0, a + b, 0), (add_pos ha hb).le⟩, 1)) := by
    filter_upwards [hCK, hpos, hi.prod_right_ae] with ω hck hp hil
    change Integrable (fun z => Real.log (F₁ ω z) + Real.log (F₂ ω z)) μ at hil
    have he (z : ℝ) : Real.log (F₂ ω z * F₁ ω z) =
        Real.log (F₁ ω z) + Real.log (F₂ ω z) := by
      rw [Real.log_mul (hp _ _ _ _ _ _).ne' (hp _ _ _ _ _ _).ne', add_comm]
    have hlog : Integrable (fun z => Real.log (F₂ ω z * F₁ ω z)) μ := by
      exact hil.congr (ae_of_all _ fun z => (he z).symm)
    have hmean : 0 < ∫ z, F₂ ω z * F₁ ω z ∂μ := by
      rw [← hck.2]
      exact hp _ _ _ _ _ _
    have hjensen := integral_log_le_log_integral μ (fun z => F₂ ω z * F₁ ω z)
      (ae_of_all _ fun _ => mul_pos (hp _ _ _ _ _ _) (hp _ _ _ _ _ _)) hck.1 hlog hmean
    have hck' : Z ω (⟨(0, 0, a + b, 0), (add_pos ha hb).le⟩, 1) =
        ∫ z, F₂ ω z * F₁ ω z ∂μ := hck.2
    rw [← hck'] at hjensen
    simpa only [he] using hjensen
  calc
    _ = ∫ z, ∫ ω, (Real.log (F₁ ω z) + Real.log (F₂ ω z)) ∂P ∂μ := by
      have he (z : ℝ) : (∫ ω, (Real.log (F₁ ω z) + Real.log (F₂ ω z)) ∂P) =
          (∫ ω, Real.log (Z ω (⟨(0, 0, a, 0), ha.le⟩, 1)) ∂P) +
          (∫ ω, Real.log (Z ω (⟨(0, 0, b, 0), hb.le⟩, 1)) ∂P) := by
        have hi₁' : Integrable (fun ω => Real.log (F₁ ω z)) P := (hd₁ z).symm.integrable_snd hia
        have hi₂' : Integrable (fun ω => Real.log (F₂ ω z)) P := (hd₂ z).symm.integrable_snd hib
        rw [integral_add hi₁' hi₂']
        exact congrArg₂ (fun x y : ℝ => x + y) (hd₁ z).integral_eq (hd₂ z).integral_eq
      simp only [he, integral_const, probReal_univ, one_smul]
    _ = ∫ ω, ∫ z, (Real.log (F₁ ω z) + Real.log (F₂ ω z)) ∂μ ∂P :=
      (integral_integral_swap hi).symm
    _ ≤ _ := integral_mono_ae hi.integral_prod_left his hj

/-- The annealed upper bound and inverse moments bound the normalized log
mean uniformly on bounded duration windows, including near zero;
route B, the real-time remainder in `lm:Z-grid`. -/
theorem isRnField_log_mean_window_bounds {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : SpaceTimeNoise Ω)
    (hW : IsWhiteNoise P W) (Z : NormalizedGreenField Ω)
    (hZ : IsNormalizedGreenField P W Z) (H : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ d : Set.Ioi (0 : ℝ), d.1 ≤ H →
      Integrable (fun ω => Real.log (normalizedGreen (Z ω) 1 0 0 d 0 d.2.le)) P ∧
      -(K : ℝ) ≤ (∫ ω, Real.log (normalizedGreen (Z ω) 1 0 0 d 0 d.2.le) ∂P) ∧
      (∫ ω, Real.log (normalizedGreen (Z ω) 1 0 0 d 0 d.2.le) ∂P) ≤ 0 := by
  obtain ⟨A, hA, hbound⟩ := isRnField_negative_root_moment_exponential 1 one_pos
  refine ⟨A * Real.exp (A * H), mul_pos hA (Real.exp_pos _), ?_⟩
  intro d hd
  have hp := (isRnField_ae_positive Ω P W hW Z hZ).mono fun _ h => h 0 0 d 0 1 d.2.le
  have hl := isRnField_integrable_log P W hW Z hZ 0 0 d 0 1 d.2
  obtain ⟨hi, he⟩ := isRnField_integrable_and_integral_eq_one P W hW Z hZ 0 0 d 0 1 d.2
  obtain ⟨hinv, hb⟩ := hbound Ω P W hW Z hZ d d.2.le
  simp only [Real.rpow_neg_one] at hinv hb
  refine ⟨hl, ?_, ?_⟩
  · have hlow := integral_mono_ae hinv.neg hl (hp.mono fun _ h => Real.neg_inv_le_log h.le)
    change (∫ ω, -(Z ω (⟨(0, 0, d.1, 0), d.2.le⟩, 1))⁻¹ ∂P) ≤
      (∫ ω, Real.log (Z ω (⟨(0, 0, d.1, 0), d.2.le⟩, 1)) ∂P) at hlow
    rw [integral_neg] at hlow
    have hupper : (∫ ω, (normalizedGreen (Z ω) 1 0 0 d 0 d.2.le)⁻¹ ∂P) ≤
        A * Real.exp (A * H) := hb.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd hA.le)) hA.le)
    dsimp only [normalizedGreen] at hupper ⊢
    linarith only [hlow, hupper]
  · have hu := integral_mono_ae hl (hi.sub (integrable_const 1))
      (hp.mono fun _ h => Real.log_le_sub_one_of_pos h)
    change (∫ ω, Real.log (Z ω (⟨(0, 0, d.1, 0), d.2.le⟩, 1)) ∂P) ≤
      (∫ ω, Z ω (⟨(0, 0, d.1, 0), d.2.le⟩, 1) - 1 ∂P) at hu
    rw [integral_sub hi (integrable_const 1), he, integral_const, probReal_univ,
      one_smul, sub_self] at hu
    exact hu

/-- Real-time Fekete convergence for a nonpositive superadditive mean with
bounded-window lower bounds; the fixed-block argument of `lm:Z-grid`, route B.
The remainder is kept in `[h,2h]`, so no value at duration zero is introduced. -/
theorem green_mean_fekete (m : Set.Ioi (0 : ℝ) → ℝ)
    (hs : ∀ a b : Set.Ioi (0 : ℝ),
      m a + m b ≤ m ⟨a.1 + b.1, add_pos a.2 b.2⟩)
    (hu : ∀ d, m d ≤ 0)
    (hb : ∀ H : ℝ, ∃ K : ℝ, 0 < K ∧ ∀ d : Set.Ioi (0 : ℝ), d.1 ≤ H → -K ≤ m d) :
    ∃ a₀ : ℝ, IsLUB (Set.range (fun d => m d / d.1)) a₀ ∧
      m ⟨1, zero_lt_one⟩ ≤ a₀ ∧ a₀ ≤ 0 ∧
      Tendsto (fun d => m d / d.1) (Filter.comap Subtype.val atTop) (𝓝 a₀) := by
  let S := Set.range (fun d => m d / d.1)
  have hne : S.Nonempty := ⟨m ⟨1, zero_lt_one⟩ / 1, Set.mem_range_self _⟩
  have hupper : ∀ x ∈ S, x ≤ 0 := by
    rintro _ ⟨d, rfl⟩
    exact div_nonpos_of_nonpos_of_nonneg (hu d) d.2.le
  have hlub : IsLUB S (sSup S) := isLUB_csSup hne ⟨0, hupper⟩
  refine ⟨sSup S, hlub, ?_, hlub.2 hupper, ?_⟩
  · simpa only [div_one] using hlub.1 (Set.mem_range_self ⟨1, zero_lt_one⟩)
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨_, ⟨h, rfl⟩, hh⟩ := (lt_isLUB_iff hlub).mp hl
    have hhpos : 0 < h.1 := h.2
    obtain ⟨K, _, hwindow⟩ := hb (2 * h.1)
    have hgap : 0 < m h / h.1 - l := sub_pos.mpr hh
    -- Repeat the fixed block, leaving a positive bounded remainder.
    have hiterate (n : ℕ) (r : Set.Ioi (0 : ℝ)) :
        m r + (n : ℝ) * m h ≤
          m ⟨r.1 + (n : ℝ) * h.1, add_pos_of_pos_of_nonneg r.2
            (mul_nonneg (Nat.cast_nonneg _) h.2.le)⟩ := by
      induction n with
      | zero => simpa only [Nat.cast_zero, zero_mul, add_zero] using (le_refl (m r))
      | succ n ih =>
        have he : (⟨r.1 + (n : ℝ) * h.1 + h.1, add_pos
            (add_pos_of_pos_of_nonneg r.2 (mul_nonneg (Nat.cast_nonneg _) h.2.le)) h.2⟩ : Set.Ioi (0 : ℝ)) =
            ⟨r.1 + ((n + 1 : ℕ) : ℝ) * h.1, add_pos_of_pos_of_nonneg r.2
              (mul_nonneg (Nat.cast_nonneg _) h.2.le)⟩ := by
          apply Subtype.ext
          push_cast
          ring
        calc
          _ = (m r + (n : ℝ) * m h) + m h := by push_cast; ring
          _ ≤ m ⟨r.1 + (n : ℝ) * h.1, add_pos_of_pos_of_nonneg r.2
              (mul_nonneg (Nat.cast_nonneg _) h.2.le)⟩ + m h :=
            by linarith only [ih]
          _ ≤ _ := he ▸ hs ⟨r.1 + (n : ℝ) * h.1, add_pos_of_pos_of_nonneg r.2
            (mul_nonneg (Nat.cast_nonneg _) h.2.le)⟩ h
    have hev : ∀ᶠ d : Set.Ioi (0 : ℝ) in Filter.comap Subtype.val atTop,
        max h.1 ((K + 1) / (m h / h.1 - l)) ≤ d.1 :=
      (eventually_ge_atTop _).comap Subtype.val
    filter_upwards [hev] with d hd
    have hdh : h.1 ≤ d.1 := (le_max_left _ _).trans hd
    let n : ℕ := ⌊d.1 / h.1⌋₊ - 1
    have hf : 1 ≤ ⌊d.1 / h.1⌋₊ := (Nat.one_le_floor_iff _).mpr
      ((le_div_iff₀ h.2).mpr (by simpa only [one_mul] using hdh))
    have hn : (n : ℝ) = (⌊d.1 / h.1⌋₊ : ℝ) - 1 := by
      have hx : (n : ℝ) + 1 = (⌊d.1 / h.1⌋₊ : ℝ) := by
        exact_mod_cast (Nat.sub_add_cancel hf : n + 1 = ⌊d.1 / h.1⌋₊)
      linarith only [hx]
    have hnh : (n : ℝ) * h.1 = (⌊d.1 / h.1⌋₊ : ℝ) * h.1 - h.1 := by rw [hn]; ring
    have hflo := Nat.floor_le (div_nonneg d.2.le h.2.le)
    have hfhi := Nat.lt_floor_add_one (d.1 / h.1)
    have hnle : (n : ℝ) ≤ d.1 / h.1 := by linarith only [hn, hflo]
    have hr0 : 0 < d.1 - (n : ℝ) * h.1 := by
      have hmul := mul_le_mul_of_nonneg_right hflo h.2.le
      rw [div_mul_cancel₀ _ h.2.ne'] at hmul
      linarith only [hnh, hmul, hhpos]
    have hrle : d.1 - (n : ℝ) * h.1 ≤ 2 * h.1 := by
      have hmul := mul_lt_mul_of_pos_right hfhi h.2
      rw [div_mul_cancel₀ _ h.2.ne'] at hmul
      linarith only [hnh, hmul]
    let r : Set.Ioi (0 : ℝ) := ⟨d.1 - (n : ℝ) * h.1, hr0⟩
    have hsum := hiterate n r
    have he : (⟨r.1 + (n : ℝ) * h.1,
        add_pos_of_pos_of_nonneg r.2 (mul_nonneg (Nat.cast_nonneg _) h.2.le)⟩ : Set.Ioi (0 : ℝ)) = d := by
      apply Subtype.ext
      exact sub_add_cancel _ _
    rw [he] at hsum
    have hblock := mul_le_mul_of_nonpos_right hnle (hu h)
    have hlow : -K + d.1 * (m h / h.1) ≤ m d := by
      have hw := hwindow r hrle
      have heq : d.1 / h.1 * m h = d.1 * (m h / h.1) := by ring
      rw [heq] at hblock
      linarith only [hw, hsum, hblock]
    have hlarge : K + 1 ≤ (m h / h.1 - l) * d.1 := by
      have hd' := (le_max_right _ _).trans hd
      exact (div_le_iff₀ hgap).mp hd' |>.trans_eq (mul_comm _ _)
    apply (lt_div_iff₀ d.2).mpr
    nlinarith only [hlow, hlarge]
  · intro u hu'
    exact Eventually.of_forall fun d => (hlub.1 (Set.mem_range_self d)).trans_lt hu'

/-- Fekete convergence above a fixed duration and a bounded-window mean
bound below it give uniform recentering on `[d_star,2 C n]`;
route B, lane B recentering for `lm:Z-grid`. -/
theorem green_mean_window_recentering (m : Set.Ioi (0 : ℝ) → ℝ) (a₀ : ℝ)
    (hlim : Tendsto (fun d => m d / d.1) (Filter.comap Subtype.val atTop) (𝓝 a₀))
    (hu : ∀ d, m d ≤ 0)
    (hb : ∀ H : ℝ, ∃ K : ℝ, ∀ d : Set.Ioi (0 : ℝ), d.1 ≤ H → -K ≤ m d)
    (ε C : ℝ) (hε : 0 < ε) (hC : 0 < C) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ d : Set.Ioi (0 : ℝ),
      d.1 ≤ 2 * C * (n : ℝ) → |m d - a₀ * d.1| ≤ ε * (n : ℝ) := by
  have hδ : 0 < ε / (2 * C) := div_pos hε (mul_pos two_pos hC)
  have hnear := (Metric.tendsto_nhds.mp hlim) _ hδ
  rw [Filter.eventually_comap] at hnear
  obtain ⟨D, hD⟩ := eventually_atTop.mp hnear
  let H := max 1 D
  obtain ⟨K, hK⟩ := hb H
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge ((K + |a₀| * H) / ε)
  refine ⟨n₀, ?_⟩
  intro n hn d hd
  have hlarge : K + |a₀| * H ≤ ε * (n : ℝ) := by
    have hn' : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
    have hh := (div_le_iff₀ hε).mp (hn₀.trans hn')
    simpa only [mul_comm] using hh
  by_cases hsmall : d.1 ≤ H
  · -- Bounded durations use both bounded-window moment bounds.
    have hmabs : |m d| ≤ K := abs_le.mpr ⟨hK d hsmall, (hu d).trans
      (by linarith only [hu d, hK d hsmall])⟩
    calc
      |m d - a₀ * d.1| ≤ |m d| + |a₀ * d.1| := abs_sub _ _
      _ ≤ K + |a₀| * H := by
        rw [abs_mul, abs_of_pos d.2]
        exact add_le_add hmabs (mul_le_mul_of_nonneg_left hsmall (abs_nonneg _))
      _ ≤ _ := hlarge
  · -- Long durations use convergence of the normalized mean rate.
    have hlong : D ≤ d.1 := (le_max_right _ _).trans (le_of_not_ge hsmall)
    have hclose : |m d / d.1 - a₀| < ε / (2 * C) := by
      exact hD d.1 hlong d rfl
    have heq : m d - a₀ * d.1 = (m d / d.1 - a₀) * d.1 := by
      rw [sub_mul, div_mul_cancel₀ _ d.2.ne']
    rw [heq, abs_mul, abs_of_pos d.2]
    calc
      _ ≤ (ε / (2 * C)) * d.1 := mul_le_mul_of_nonneg_right hclose.le d.2.le
      _ ≤ (ε / (2 * C)) * (2 * C * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hd hδ.le
      _ = ε * (n : ℝ) := by field_simp

/-- Jensen for the inverse of a positive probability mixture, proved from
the supporting affine function; the heat-replacement step of `lm:Z-grid`. -/
theorem inv_integral_le_integral_inv {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ)
    (hf : ∀ᵐ z ∂μ, 0 < f z) (hi : Integrable f μ)
    (hinv : Integrable (fun z => (f z)⁻¹) μ) (ha : 0 < ∫ z, f z ∂μ) :
    (∫ z, f z ∂μ)⁻¹ ≤ ∫ z, (f z)⁻¹ ∂μ := by
  let a := ∫ z, f z ∂μ
  -- The tangent inequality is equivalent to the nonnegativity of `(f-a)^2`.
  have ht : ∀ᵐ z ∂μ, (2 * a - f z) / a ^ 2 ≤ (f z)⁻¹ := by
    filter_upwards [hf] with z hz
    rw [inv_eq_one_div]
    apply (div_le_div_iff₀ (sq_pos_of_pos ha) hz).mpr
    nlinarith only [sq_nonneg (f z - a)]
  have htint := ((integrable_const (2 * a)).sub hi).div_const (a ^ 2)
  have hbound := integral_mono_ae htint hinv ht
  change (∫ z, (2 * a - f z) / a ^ 2 ∂μ) ≤ (∫ z, (f z)⁻¹ ∂μ) at hbound
  rw [integral_div, integral_sub (integrable_const _) hi, integral_const,
    probReal_univ, one_smul] at hbound
  have heq : (2 * a - ∫ z, f z ∂μ) / a ^ 2 = a⁻¹ := by
    change (2 * a - a) / a ^ 2 = a⁻¹
    field_simp
    ring
  rw [heq] at hbound
  exact hbound

/-- Positive and inverse first moments dominate the exponential of the
absolute logarithm; heat-replacement errors in `lm:Z-grid`. -/
theorem exp_abs_log_le_self_add_inv {x : ℝ} (hx : 0 < x) :
    Real.exp |Real.log x| ≤ x + x⁻¹ := by
  rcases le_total 0 (Real.log x) with h | h
  · rw [abs_of_nonneg h, Real.exp_log hx]
    exact le_add_of_nonneg_right (inv_nonneg.mpr hx.le)
  · rw [abs_of_nonpos h, Real.exp_neg, Real.exp_log hx]
    exact le_add_of_nonneg_left hx.le

/-- The log replacement error has an integrable exponential whenever
the positive mixture and its inverse are integrable; `lm:Z-grid`, route B. -/
theorem integrable_exp_abs_log_of_integrable_inv {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (f : Ω → ℝ) (hf : ∀ᵐ ω ∂P, 0 < f ω)
    (hi : Integrable f P) (hinv : Integrable (fun ω => (f ω)⁻¹) P) :
    Integrable (fun ω => Real.exp |Real.log (f ω)|) P := by
  have hm : AEStronglyMeasurable (fun ω => Real.exp |Real.log (f ω)|) P := by
    simpa only [Real.norm_eq_abs] using hi.aemeasurable.log.norm.exp.aestronglyMeasurable
  apply (hi.add hinv).mono' hm
  filter_upwards [hf] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact exp_abs_log_le_self_add_inv hω

/-- Conditional positive and inverse first-moment bounds control the log
replacement error; the moment step of `lm:Z-grid`, route B. -/
theorem condExp_exp_abs_log_le_of_moments {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) (G : MeasurableSpace Ω) (f : Ω → ℝ) (A B : ℝ)
    (hf : ∀ᵐ ω ∂P, 0 < f ω) (hi : Integrable f P)
    (hinv : Integrable (fun ω => (f ω)⁻¹) P)
    (hfirst : ∀ᵐ ω ∂P, condExp G P f ω ≤ A)
    (hsecond : ∀ᵐ ω ∂P, condExp G P (fun ω => (f ω)⁻¹) ω ≤ B) :
    Integrable (fun ω => Real.exp |Real.log (f ω)|) P ∧
      ∀ᵐ ω ∂P, condExp G P (fun ω => Real.exp |Real.log (f ω)|) ω ≤ A + B := by
  have hexp := @integrable_exp_abs_log_of_integrable_inv Ω mΩ P f hf hi hinv
  refine ⟨hexp, ?_⟩
  have hmono := condExp_mono (m := G) hexp (hi.add hinv)
    (hf.mono fun _ h => exp_abs_log_le_self_add_inv h)
  filter_upwards [hmono, condExp_add hi hinv G, hfirst, hsecond] with ω hm ha h₁ h₂
  rw [ha] at hm
  change condExp G P (fun ω => Real.exp |Real.log (f ω)|) ω ≤
    condExp G P f ω + condExp G P (fun ω => (f ω)⁻¹) ω at hm
  exact hm.trans (add_le_add h₁ h₂)

/-- Normalize a positive heat-replacement weight before Jensen. The
resulting probability mixture controls the inverse ratio and its log error;
the deterministic mixture step of `lm:Z-grid`, route B. -/
theorem heat_replacement_mixture {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (w f : α → ℝ) (hw : Measurable w) (hw0 : ∀ z, 0 ≤ w z)
    (hf : ∀ z, 0 < f z) (hiw : Integrable w μ)
    (hiwf : Integrable (fun z => w z * f z) μ)
    (hiwi : Integrable (fun z => w z * (f z)⁻¹) μ)
    (hH : 0 < ∫ z, w z ∂μ) (hX : 0 < ∫ z, w z * f z ∂μ) :
    let H := ∫ z, w z ∂μ
    let X := ∫ z, w z * f z ∂μ
    let Y := ∫ z, w z * (f z)⁻¹ ∂μ
    let ν := μ.withDensity (fun z => ENNReal.ofReal (w z / H))
    IsProbabilityMeasure ν ∧ Integrable f ν ∧ Integrable (fun z => (f z)⁻¹) ν ∧
      (∫ z, f z ∂ν) = X / H ∧
      (X / H)⁻¹ ≤ Y / H ∧ Real.exp |Real.log (X / H)| ≤ X / H + Y / H := by
  intro H X Y ν
  have hd : Measurable (fun z => ENNReal.ofReal (w z / H)) := (hw.div_const H).ennreal_ofReal
  have hd0 (z : α) : 0 ≤ w z / H := div_nonneg (hw0 z) hH.le
  have hprob : IsProbabilityMeasure ν := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hiw.div_const H) (ae_of_all _ hd0),
      integral_div, div_self hH.ne', ENNReal.ofReal_one]
  have he (g : α → ℝ) : (fun z => (ENNReal.ofReal (w z / H)).toReal • g z) =
      fun z => (w z * g z) / H := by
    funext z
    rw [ENNReal.toReal_ofReal (hd0 z), smul_eq_mul]
    ring
  have hfi : Integrable f ν := by
    apply (integrable_withDensity_iff_integrable_smul' hd
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
    rw [he]
    exact hiwf.div_const H
  have hfii : Integrable (fun z => (f z)⁻¹) ν := by
    apply (integrable_withDensity_iff_integrable_smul' hd
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
    rw [he]
    exact hiwi.div_const H
  have hmean : (∫ z, f z ∂ν) = X / H := by
    rw [integral_withDensity_eq_integral_toReal_smul hd
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), he, integral_div]
  have hinvmean : (∫ z, (f z)⁻¹ ∂ν) = Y / H := by
    rw [integral_withDensity_eq_integral_toReal_smul hd
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), he, integral_div]
  have : IsProbabilityMeasure ν := hprob
  have hjensen := inv_integral_le_integral_inv ν f (ae_of_all _ hf) hfi hfii
    (by rw [hmean]; exact div_pos hX hH)
  rw [hmean, hinvmean] at hjensen
  refine ⟨hprob, hfi, hfii, hmean, hjensen, ?_⟩
  exact (exp_abs_log_le_self_add_inv (div_pos hX hH)).trans
    (add_le_add le_rfl hjensen)

end GreensCDRP

end
