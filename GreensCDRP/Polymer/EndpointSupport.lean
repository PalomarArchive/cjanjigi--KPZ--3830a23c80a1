module

public import GreensCDRP.Frozen.Polymer.IsP2PPolymer
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Order.IsLUB
public import GreensCDRP.Polymer.Provider.P2PFiniteDimRNBounds
public import GreensCDRP.Bridge.Provider.AffineBridgeRepresentation
public import GreensCDRP.Bridge.Provider.SupMoment
public import PathLaws.Brownian.Existence.OneSided
public import PathLaws.Brownian.Provider.BridgeEndpoints
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Endpoint support from the bridge density and first-moment limits in `eq:p2pIC`,
with the maximum-based domination of amended L19. -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped ENNReal NNReal

/-- In `eq:p2pIC`, path continuity and vanishing first moments force the
limiting coordinate to equal the prescribed endpoint. -/
theorem endpoint_eq_ae_of_first_moment_tendsto
    {s t : ℝ} (Q : PathLaw s t) (r : ℕ → ↥(Icc s t))
    (a : ↥(Icc s t)) (v : ℝ) (hr : Tendsto r atTop (𝓝 a))
    (hi : ∀ n, Integrable (fun X : Path s t => |X (r n) - v|) Q.toMeasure)
    (hm : Tendsto (fun n => ∫ X, |X (r n) - v| ∂Q.toMeasure) atTop (𝓝 0)) :
    ∀ᵐ X ∂Q.toMeasure, X a = v := by
  -- Path continuity identifies the pointwise limit in Fatou's lemma.
  let f : ℕ → Path s t → ℝ≥0∞ := fun n X => ENNReal.ofReal |X (r n) - v|
  have hf (n) : Measurable (f n) :=
    (ENNReal.continuous_ofReal.comp
      (((continuous_eval_const (r n)).sub continuous_const).abs)).measurable
  have hl (X : Path s t) : Tendsto (fun n => f n X) atTop
      (𝓝 (ENNReal.ofReal |X a - v|)) :=
    ENNReal.tendsto_ofReal (((X.continuous.tendsto a).comp hr).sub_const v |>.abs)
  have hz : Tendsto (fun n => ∫⁻ X, f n X ∂Q.toMeasure) atTop (𝓝 0) := by
    have heq (n) : (∫⁻ X, f n X ∂Q.toMeasure) =
        ENNReal.ofReal (∫ X, |X (r n) - v| ∂Q.toMeasure) :=
      (ofReal_integral_eq_lintegral_ofReal (hi n)
        (Eventually.of_forall fun X => abs_nonneg _)).symm
    simpa only [heq, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hm
  have hzero : (∫⁻ X, ENNReal.ofReal |X a - v| ∂Q.toMeasure) = 0 := by
    apply le_antisymm _ bot_le
    calc
      _ = ∫⁻ X, liminf (fun n => f n X) atTop ∂Q.toMeasure := by
        congr 1
        funext X
        exact (hl X).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ X, f n X ∂Q.toMeasure) atTop := lintegral_liminf_le hf
      _ = 0 := hz.liminf_eq
  -- A nonnegative function with zero lower integral vanishes almost everywhere.
  have ha := (lintegral_eq_zero_iff (ENNReal.continuous_ofReal.comp
    (((continuous_eval_const a).sub continuous_const).abs)).measurable).mp hzero
  filter_upwards [ha] with X hX
  exact sub_eq_zero.mp (abs_eq_zero.mp
    (le_antisymm (ENNReal.ofReal_eq_zero.mp hX) (abs_nonneg _)))

private theorem integrable_endpoint_majorant {s t : ℝ} (ν : PathLaw s t)
    (C x y v : ℝ) (h9 : Integrable (fun X : Path s t => ‖X‖ ^ (9 : ℕ)) ν.toMeasure) :
    Integrable (fun X : Path s t =>
      C * (1 + |x| ^ 4 + |y| ^ 4 + ‖X‖ ^ 4) ^ 2 * (‖X‖ + |v|)) ν.toMeasure := by
  -- L19's polynomial has degree nine in the bridge maximum.
  have hi (n : ℕ) (hn : n ≤ 9) : Integrable (fun X : Path s t => ‖X‖ ^ n) ν.toMeasure :=
    integrable_norm_pow_of_le aestronglyMeasurable_id hn h9
  let A := 1 + |x| ^ (4 : ℕ) + |y| ^ (4 : ℕ)
  have hpoly := (((((hi 1 (by decide)).const_mul (A ^ 2)).add
    (integrable_const (A ^ 2 * |v|))).add ((hi 5 (by decide)).const_mul (2 * A))).add
    ((hi 4 (by decide)).const_mul (2 * A * |v|))).add h9 |>.add
    ((hi 8 (by decide)).const_mul |v|)
  convert hpoly.const_mul C using 1
  funext X
  dsimp only [A, Pi.add_apply]
  ring

universe u

/-- `eq:p2pIC` and amended L19: the one-time bridge density, dominated
convergence, and path continuity give both prescribed CDRP endpoint values. -/
theorem isP2PPolymer_pins_ae (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (β s y t x : ℝ) (h : s < t) (Q : PathLaw s t),
      IsP2PPolymer (Z ω) β s y t x h Q → (Q.toMeasure {X | X ⟨s, le_rfl, h.le⟩ = y} = 1 ∧ Q.toMeasure {X | X ⟨t, h.le, le_rfl⟩ = x} = 1) := by
  obtain ⟨P_BM, hBM, _⟩ := PathLaws.existsUnique_isBrownianReal_eval
  filter_upwards [p2pFiniteDim_rnDeriv_bounds_ae_provider Ω P W hW Z hZ] with ω hω
  intro β s y t x h Q hQ
  let BB : PathLaw s t := brownianBridgeLaw h y x P_BM
  have hBB := isP2PPolymer_brownianBridgeLaw_zero_inverse_temperature_provider P_BM hBM s y t x h
  have hpins := PathLaws.Provider.brownianBridgeLaw_endpoints_ae P_BM hBM h y x
  let T := |s| + |t| + 2
  let B := |β| + 2
  have hT : 1 < T := by dsimp only [T]; linarith only [abs_nonneg s, abs_nonneg t]
  have hB : 1 < B := by dsimp only [B]; linarith only [abs_nonneg β]
  have hsT : s ∈ Icc (-T) T := by
    constructor <;> dsimp only [T] <;> linarith only [le_abs_self s, neg_abs_le s, abs_nonneg t]
  have htT : t ∈ Icc (-T) T := by
    constructor <;> dsimp only [T] <;> linarith only [le_abs_self t, neg_abs_le t, abs_nonneg s]
  have hβ : β ∈ Icc (-B) B := by
    constructor <;> dsimp only [B] <;> linarith only [le_abs_self β, neg_abs_le β]
  obtain ⟨C, hC, hRN⟩ := hω T B hT hB 1
  -- Keep the normalized Green ratio inside the bridge expectation.
  let ratio (r : ↥(Icc s t)) (X : Path s t) :=
    Z ω (⟨(s, y, r.1, X r), r.2.1⟩, β) *
      Z ω (⟨(r.1, X r, t, x), r.2.2⟩, β) /
      Z ω (⟨(s, y, t, x), h.le⟩, β)
  have hratio (r : ↥(Icc s t)) : Continuous (ratio r) := by
    apply Continuous.div_const
    apply Continuous.mul <;> exact (Z ω).continuous.comp (by fun_prop)
  have hratio_time (X : Path s t) : Continuous (fun r => ratio r X) := by
    apply Continuous.div_const
    apply Continuous.mul <;> exact (Z ω).continuous.comp (by fun_prop)
  have htransfer (r : ↥(Icc s t)) (hsr : s < r.1) (hrt : r.1 < t) :
      (∀ᵐ X ∂BB.toMeasure, 0 ≤ ratio r X ∧
        ratio r X ≤ C * (1 + |x| ^ 4 + |y| ^ 4 + ‖X‖ ^ 4) ^ 2) ∧
      ∀ v : ℝ,
        (Integrable (fun X => |X r - v|) Q.toMeasure ↔
          Integrable (fun X => ratio r X * |X r - v|) BB.toMeasure) ∧
        (∫ X, |X r - v| ∂Q.toMeasure) =
          ∫ X, ratio r X * |X r - v| ∂BB.toMeasure := by
    let τ : Fin 3 → ↥(Icc s t) := ![⟨s, le_rfl, h.le⟩, r, ⟨t, h.le, le_rfl⟩]
    have hτ : StrictMono τ := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      fin_cases i
      · exact hsr
      · exact hrt
    let σ := fun i => (τ i).1
    have hσ : StrictMono σ := (Subtype.strictMono_coe _).comp hτ
    let E := fun X : Path s t => fun i : Fin 1 => X (τ i.succ.castSucc)
    have hE : Measurable E := Measurable.of_eval fun i => (continuous_eval_const _).measurable
    obtain ⟨hd, he, hmapQ⟩ := hQ 1 τ hτ rfl rfl
    obtain ⟨hdB, heB, hmapBB⟩ := hBB 1 τ hτ rfl rfl
    obtain ⟨hd', he', hac, hrb⟩ := hRN σ hσ hsT htT y x β hβ
    let Qr := p2pFiniteDimLaw (Z ω) β y x σ hσ hd' he'
    let Br := p2pFiniteDimLaw 1 0 y x σ hσ (by simp) (by intro w i; simp)
    have hmQ : Q.toMeasure.map E = Qr := hmapQ
    have hmB : BB.toMeasure.map E = Br := hmapBB
    have hprobQ : IsProbabilityMeasure Qr := by rw [← hmQ]; infer_instance
    have hprobB : IsProbabilityMeasure Br := by rw [← hmB]; infer_instance
    let R (w : Fin 1 → ℝ) :=
      Z ω (⟨(s, y, r.1, w 0), r.2.1⟩, β) *
        Z ω (⟨(r.1, w 0, t, x), r.2.2⟩, β) /
        Z ω (⟨(s, y, t, x), h.le⟩, β)
    have hR : Continuous R := by
      apply Continuous.div_const
      apply Continuous.mul <;> exact (Z ω).continuous.comp (by fun_prop)
    have hlast (w : Fin 1 → ℝ) :
        Fin.snoc (α := fun _ : Fin 2 => ℝ) w x (1 : Fin 2) = x :=
      Fin.snoc_last (α := fun _ : Fin 2 => ℝ) x w
    have hderiv : ∀ᵐ w ∂Br, 0 ≤ R w ∧ (Qr.rnDeriv Br w).toReal = R w ∧
        R w ≤ C * ((1 + |w 0| ^ 4 + |y| ^ 4) * (1 + |x| ^ 4 + |w 0| ^ 4)) := by
      filter_upwards [hrb] with w hw
      have hw' : 0 < R w ∧ Qr.rnDeriv Br w = ENNReal.ofReal (R w) ∧
          Qr.rnDeriv Br w < ∞ ∧
          C⁻¹ * ((1 + |w 0| ^ 4 + |y| ^ 4) * (1 + |x| ^ 4 + |w 0| ^ 4))⁻¹ ≤
            (Qr.rnDeriv Br w).toReal ∧
          (Qr.rnDeriv Br w).toReal ≤
            C * ((1 + |w 0| ^ 4 + |y| ^ 4) * (1 + |x| ^ 4 + |w 0| ^ 4)) := by
        simpa [R, Qr, Br, σ, τ, Fin.prod_univ_two, Real.rpow_natCast, hlast] using hw
      have heq : (Qr.rnDeriv Br w).toReal = R w := by
        rw [hw'.2.1, ENNReal.toReal_ofReal hw'.1.le]
      exact ⟨hw'.1.le, heq, by simpa only [heq] using hw'.2.2.2.2⟩
    constructor
    · have hpath := ae_of_ae_map hE.aemeasurable (by rw [hmB]; exact hderiv)
      filter_upwards [hpath] with X hX
      refine ⟨hX.1, hX.2.2.trans ?_⟩
      change C * ((1 + |X r| ^ 4 + |y| ^ 4) * (1 + |x| ^ 4 + |X r| ^ 4)) ≤ _
      have hcoord : |X r| ^ 4 ≤ ‖X‖ ^ 4 :=
        pow_le_pow_left₀ (abs_nonneg _) (X.norm_coe_le_norm r) 4
      apply mul_le_mul_of_nonneg_left _ hC.le
      calc
        _ ≤ (1 + |x| ^ 4 + |y| ^ 4 + ‖X‖ ^ 4) *
            (1 + |x| ^ 4 + |y| ^ 4 + ‖X‖ ^ 4) := by
          apply mul_le_mul
          · linarith only [hcoord, pow_nonneg (abs_nonneg x) 4]
          · linarith only [hcoord, pow_nonneg (abs_nonneg y) 4]
          · positivity
          · positivity
        _ = _ := (pow_two _).symm
    · intro v
      have hf : Measurable (fun w : Fin 1 → ℝ => |w 0 - v|) := by fun_prop
      have hRf : StronglyMeasurable (fun w => R w * |w 0 - v|) :=
        (hR.measurable.mul hf).stronglyMeasurable
      have heq : (fun w => (Qr.rnDeriv Br w).toReal * |w 0 - v|) =ᵐ[Br]
          (fun w => R w * |w 0 - v|) :=
        hderiv.mono fun w hw => congrArg (fun a : ℝ => a * |w 0 - v|) hw.2.1
      constructor
      · calc
          Integrable (fun X => |X r - v|) Q.toMeasure ↔
              Integrable (fun w : Fin 1 → ℝ => |w 0 - v|) Qr := by
            rw [← hmQ, integrable_map_measure hf.aestronglyMeasurable hE.aemeasurable]
            rfl
          _ ↔ Integrable (fun w => (Qr.rnDeriv Br w).toReal * |w 0 - v|) Br :=
            (integrable_toReal_rnDeriv_mul_iff hac).symm
          _ ↔ Integrable (fun w => R w * |w 0 - v|) Br := integrable_congr heq
          _ ↔ Integrable (fun X => ratio r X * |X r - v|) BB.toMeasure := by
            rw [← hmB, integrable_map_measure hRf.aestronglyMeasurable hE.aemeasurable]
            rfl
      · calc
          (∫ X, |X r - v| ∂Q.toMeasure) = ∫ w, |w 0 - v| ∂Qr := by
            rw [← hmQ, integral_map hE.aemeasurable hf.aestronglyMeasurable]
            rfl
          _ = ∫ w, (Qr.rnDeriv Br w).toReal * |w 0 - v| ∂Br :=
            (integral_toReal_rnDeriv_mul hac).symm
          _ = ∫ w, R w * |w 0 - v| ∂Br := integral_congr_ae heq
          _ = ∫ X, ratio r X * |X r - v| ∂BB.toMeasure := by
            rw [← hmB, integral_map hE.aemeasurable hRf.aestronglyMeasurable]
            rfl
  -- The bridge maximum estimate makes both L19 majorants integrable.
  obtain ⟨K, _hK, hmax⟩ := brownianBridge_sup_moment_le_provider 9 (by norm_num)
  have h9 : Integrable (fun X : Path s t => ‖X‖ ^ (9 : ℕ)) BB.toMeasure := by
    simpa only [Real.rpow_ofNat] using (hmax P_BM hBM h y x).1
  have hmajor (v : ℝ) := integrable_endpoint_majorant BB C x y v h9
  have hdom (r : ↥(Icc s t)) (hsr : s < r.1) (hrt : r.1 < t) (v : ℝ) :
      ∀ᵐ X ∂BB.toMeasure, ‖ratio r X * |X r - v|‖ ≤
        C * (1 + |x| ^ 4 + |y| ^ 4 + ‖X‖ ^ 4) ^ 2 * (‖X‖ + |v|) := by
    filter_upwards [(htransfer r hsr hrt).1] with X hX
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hX.1, abs_abs]
    apply mul_le_mul hX.2 _ (abs_nonneg _) (by positivity)
    have hsub : |X r - v| ≤ |X r| + |v| := by
      simpa only [Real.norm_eq_abs] using norm_sub_le (X r) v
    exact hsub.trans (add_le_add (X.norm_coe_le_norm r) le_rfl)
  have hfirst_integrable (r : ↥(Icc s t)) (hr : s < r.1 ∧ r.1 < t) (v : ℝ) :
      Integrable (fun X => |X r - v|) Q.toMeasure := by
    apply ((htransfer r hr.1 hr.2).2 v).1.mpr
    exact (hmajor v).mono'
      (((hratio r).mul (((continuous_eval_const r).sub continuous_const).abs)).aestronglyMeasurable)
      (hdom r hr.1 hr.2 v)
  let interiorTimes : Set ↥(Icc s t) := {r | s < r.1 ∧ r.1 < t}
  have hlimit (a : ↥(Icc s t)) (v : ℝ) (ha : ∀ᵐ X ∂BB.toMeasure, X a = v) :
      Tendsto (fun r => ∫ X, |X r - v| ∂Q.toMeasure)
        (𝓝[interiorTimes] a) (𝓝 0) := by
    have hmeas (r : ↥(Icc s t)) :
        AEStronglyMeasurable (fun X => ratio r X * |X r - v|) BB.toMeasure :=
      ((hratio r).mul (((continuous_eval_const r).sub continuous_const).abs)).aestronglyMeasurable
    have htimes : ∀ᶠ r in 𝓝[interiorTimes] a, s < r.1 ∧ r.1 < t :=
      self_mem_nhdsWithin
    have hDCT := tendsto_integral_filter_of_dominated_convergence
      (fun X : Path s t => C * (1 + |x| ^ 4 + |y| ^ 4 + ‖X‖ ^ 4) ^ 2 * (‖X‖ + |v|))
      (Eventually.of_forall hmeas)
      (htimes.mono fun r hr => hdom r hr.1 hr.2 v) (hmajor v)
      (f := fun _ => 0) (by
        filter_upwards [ha] with X hX
        have hcoord := ((X.continuous.tendsto a).sub_const v).abs.mono_left
          (nhdsWithin_le_nhds (s := interiorTimes))
        have hrat := ((hratio_time X).tendsto a).mono_left
          (nhdsWithin_le_nhds (s := interiorTimes))
        simpa only [hX, sub_self, abs_zero, mul_zero] using hrat.mul hcoord)
    have heq : ∀ᶠ r in 𝓝[interiorTimes] a,
        (∫ X, ratio r X * |X r - v| ∂BB.toMeasure) = ∫ X, |X r - v| ∂Q.toMeasure :=
      htimes.mono fun r hr => ((htransfer r hr.1 hr.2).2 v).2.symm
    simpa only [integral_zero] using hDCT.congr' heq
  -- Take the two first-moment limits, then use continuity to pin the endpoints.
  obtain ⟨a, _ha, hamem, halim⟩ := exists_seq_strictAnti_tendsto' h
  obtain ⟨b, _hb, hbmem, hblim⟩ := exists_seq_strictMono_tendsto' h
  let ra : ℕ → ↥(Icc s t) := fun n => ⟨a n, (hamem n).1.le, (hamem n).2.le⟩
  let rb : ℕ → ↥(Icc s t) := fun n => ⟨b n, (hbmem n).1.le, (hbmem n).2.le⟩
  have hla : Tendsto ra atTop (𝓝 ⟨s, le_rfl, h.le⟩) := tendsto_subtype_rng.mpr halim
  have hlb : Tendsto rb atTop (𝓝 ⟨t, h.le, le_rfl⟩) := tendsto_subtype_rng.mpr hblim
  have hlaI : Tendsto ra atTop (𝓝[interiorTimes] ⟨s, le_rfl, h.le⟩) :=
    tendsto_nhdsWithin_iff.mpr ⟨hla, Eventually.of_forall hamem⟩
  have hlbI : Tendsto rb atTop (𝓝[interiorTimes] ⟨t, h.le, le_rfl⟩) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlb, Eventually.of_forall hbmem⟩
  have hleft := hlimit ⟨s, le_rfl, h.le⟩ y (hpins.mono fun X hX => hX.1)
  have hright := hlimit ⟨t, h.le, le_rfl⟩ x (hpins.mono fun X hX => hX.2)
  have hstart := endpoint_eq_ae_of_first_moment_tendsto Q ra _ y hla
    (fun n => hfirst_integrable (ra n) (hamem n) y) (hleft.comp hlaI)
  have hend := endpoint_eq_ae_of_first_moment_tendsto Q rb _ x hlb
    (fun n => hfirst_integrable (rb n) (hbmem n) x) (hright.comp hlbI)
  exact ⟨(mem_ae_iff_prob_eq_one (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet).mp hstart,
    (mem_ae_iff_prob_eq_one (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet).mp hend⟩

end GreensCDRP
