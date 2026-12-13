module
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Chaos.Moment.TemperatureFourth
public import GreensCDRP.Chaos.Moment.Spatial
public import GreensCDRP.Chaos.Moment.Time
public import GreensCDRP.Chaos.Moment.EnvelopeScaling
public import GreensCDRP.Chaos.Law.Covariance
public import GreensCDRP.Chaos.Law.Root
public import GreensCDRP.Analysis.MomentIntervalGeometry
public import GreensCDRP.WalshChaos.ChaosSumConventions
public import Mathlib.Tactic
public import GreensCDRP.Computations.Provider.BridgeSquareIntegral
public import GreensCDRP.Analysis.HeatMeasurable
public import GreensCDRP.Analysis.MomentMildApproximation
public import GreensCDRP.Noise.FiltrationCompatible
public import GreensCDRP.Walsh.IntegralExistsUnique
public import GreensCDRP.Walsh.MomentInequality
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# CDRP time increments from short increments and comparison with 1

L15, amended 2026-12-08: the coordinate decomposition in `prop:nogapbd` and
`prop:rncont` uses the printed time coefficient and radius-free space and temperature bounds.
-/

open MeasureTheory
open scoped ENNReal
@[expose] public section
namespace GreensCDRP.CoordinateBounds
universe u

/-- Measurability of the moment integrand (`prop:nogapbd`, amended L15). -/
lemma aem_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}
    (hf : AEMeasurable f P) (p : ℝ) :
    AEMeasurable (fun ω => ENNReal.ofReal |f ω| ^ p) P :=
  (ENNReal.measurable_ofReal.comp_aemeasurable
    (continuous_abs.measurable.comp_aemeasurable hf)).pow_const p
/-- Measurability of an L² representative (`prop:nogapbd`, amended L15). -/
lemma aem_coe {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (U : Lp ℝ 2 P) :
    AEMeasurable (fun ω => U ω) P :=
  (Lp.aestronglyMeasurable U).aemeasurable
/-- The moment triangle inequality (`prop:nogapbd`, amended L15). -/
lemma lintegral_tri {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ}
    (hp : 1 ≤ p) {f g h : Ω → ℝ} (hf : AEMeasurable f P) (hg : AEMeasurable g P) :
    ∫⁻ ω, ENNReal.ofReal |f ω - h ω| ^ p ∂P ≤
      2 ^ (p - 1) * (∫⁻ ω, ENNReal.ofReal |f ω - g ω| ^ p ∂P +
        ∫⁻ ω, ENNReal.ofReal |g ω - h ω| ^ p ∂P) := by
  rw [← lintegral_add_left' (aem_pow (f := fun ω => f ω - g ω) (hf.sub hg) p),
    ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp))]
  refine lintegral_mono fun ω => ?_
  calc ENNReal.ofReal |f ω - h ω| ^ p
      ≤ (ENNReal.ofReal |f ω - g ω| + ENNReal.ofReal |g ω - h ω|) ^ p := by
        gcongr
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ ≤ _ := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp
/-- Combining two estimates with the same moment envelope (`prop:nogapbd`, amended L15). -/
lemma two_rpow_combine {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (E : ℝ≥0∞) (p : ℝ) :
    (2 : ℝ≥0∞) ^ (p - 1) * (ENNReal.ofReal a * E + ENNReal.ofReal b * E) =
      ENNReal.ofReal (2 ^ (p - 1) * (a + b)) * E := by
  rw [← add_mul, ← ENNReal.ofReal_add ha hb, ← mul_assoc,
    ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
/-- Monotonicity of a real coefficient times the moment envelope (`prop:nogapbd`, amended L15). -/
lemma ofReal_mul_le {a b : ℝ} (E : ℝ≥0∞) (h : a ≤ b) :
    ENNReal.ofReal a * E ≤ ENNReal.ofReal b * E := by
  gcongr
/-- The triangle inequality for `p`-th moments, with the constant `2^(p-1)`. (`prop:nogapbd`, amended L15). -/
lemma tri_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ}
    (hp : 1 ≤ p) {f g h : Ω → ℝ} (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {E : ℝ≥0∞}
    (h₁ : ∫⁻ ω, ENNReal.ofReal |f ω - g ω| ^ p ∂P ≤ ENNReal.ofReal a * E)
    (h₂ : ∫⁻ ω, ENNReal.ofReal |g ω - h ω| ^ p ∂P ≤ ENNReal.ofReal b * E) :
    ∫⁻ ω, ENNReal.ofReal |f ω - h ω| ^ p ∂P ≤ ENNReal.ofReal (2 ^ (p - 1) * (a + b)) * E := by
  refine (lintegral_tri hp hf hg).trans ?_
  rw [← two_rpow_combine ha hb]
  gcongr
/-- The triangle inequality through `0`. (`prop:nogapbd`, amended L15). -/
lemma tri_bound0 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ}
    (hp : 1 ≤ p) {f h : Ω → ℝ} (hf : AEMeasurable f P)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {E : ℝ≥0∞}
    (h₁ : ∫⁻ ω, ENNReal.ofReal |f ω| ^ p ∂P ≤ ENNReal.ofReal a * E)
    (h₂ : ∫⁻ ω, ENNReal.ofReal |h ω| ^ p ∂P ≤ ENNReal.ofReal b * E) :
    ∫⁻ ω, ENNReal.ofReal |f ω - h ω| ^ p ∂P ≤ ENNReal.ofReal (2 ^ (p - 1) * (a + b)) * E :=
  tri_bound hp (g := fun _ => 0) hf aemeasurable_const ha hb
    (by simpa only [sub_zero] using h₁) (by simpa only [zero_sub, abs_neg] using h₂)
/-- Exchanging the two functions leaves their absolute-increment moment unchanged
(`prop:nogapbd`). -/
lemma lintegral_abs_sub_comm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (p : ℝ)
    (f g : Ω → ℝ) :
    ∫⁻ ω, ENNReal.ofReal |f ω - g ω| ^ p ∂P = ∫⁻ ω, ENNReal.ofReal |g ω - f ω| ^ p ∂P :=
  lintegral_congr fun ω => by rw [abs_sub_comm]
/-- A zero increment has zero positive-order moment (`prop:nogapbd`, amended L15). -/
lemma lintegral_sub_self {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ}
    (hp : 0 < p) (f : Ω → ℝ) : ∫⁻ ω, ENNReal.ofReal |f ω - f ω| ^ p ∂P = 0 := by
  simp only [sub_self, abs_zero, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos hp, lintegral_zero]
/-- The positive-order envelope `sup_{r ∈ [0, H]} E|1 + V(β, 0, 0, r, 0)|^p`. (`prop:nogapbd`, amended L15). -/
noncomputable def env {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P) (p β H : ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : r ∈ Set.Icc 0 H), ∫⁻ ω, ENNReal.ofReal |1 + V β 0 0 r 0 ω| ^ p ∂P

/-- The root moment envelope increases with its horizon (`prop:nogapbd`, amended L15). -/
lemma env_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P) (p β : ℝ) {H₁ H₂ : ℝ} (h : H₁ ≤ H₂) :
    env P V p β H₁ ≤ env P V p β H₂ := by
  unfold env
  exact iSup₂_le fun r hr => le_iSup₂_of_le r ⟨hr.1, hr.2.trans h⟩ le_rfl

/-- The five-variable family of normalized chaos sums. (`prop:nogapbd`, amended L15). -/
def FamHyp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P) : Prop :=
  ∀ β s y t x : ℝ, s ≤ t → HasChaosSeriesSum P I β
    (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) (V β s y t x)

/-- The two time estimates used in `prop:nogapbd`: `lem:thmoment` and the mild comparison with 1. -/
def TimeHyp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P) (p c : ℝ) : Prop :=
  (∀ β T K : ℝ, 1 ≤ T → 1 ≤ K → ∀ h ∈ Set.Ioo (0 : ℝ) 1, ∀ t x : ℝ,
    t ∈ Set.Icc 0 T → t + h ∈ Set.Icc 0 T → x ∈ Set.Icc (-K) K →
    (∫⁻ ω, ENNReal.ofReal |V β 0 0 (t + h) x ω - V β 0 0 t x ω| ^ p ∂P ≤
      ENNReal.ofReal (c * |β| ^ p * T ^ (3 * p / 4) * K ^ p * h ^ (p / 14)) * env P V p β T) ∧
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1, t ∈ Set.Icc δ T → t + h ∈ Set.Icc δ T →
      ∫⁻ ω, ENNReal.ofReal |V β 0 0 (t + h) x ω - V β 0 0 t x ω| ^ p ∂P ≤
        ENNReal.ofReal (c * |β| ^ p * δ ^ (-3 * p / 2) * T ^ (3 * p / 4) * K ^ p *
          h ^ (p / 4)) * env P V p β T)) ∧
  (∀ β H t x : ℝ, 0 ≤ t → t ≤ H →
    ∫⁻ ω, ENNReal.ofReal |V β 0 0 t x ω| ^ p ∂P ≤
      ENNReal.ofReal (c * |β| ^ p * H ^ (p / 4)) * env P V p β H)

/-- mom_BX for the root family, with the envelope in positive-order form. (`prop:nogapbd`, amended L15). -/
def SpaceHyp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P) (p d : ℝ) : Prop :=
  ∀ β t x y : ℝ, 0 ≤ t →
    ∫⁻ ω, ENNReal.ofReal |V β 0 0 t y ω - V β 0 0 t x ω| ^ p ∂P ≤
      ENNReal.ofReal (d * |β| ^ p * |x - y| ^ (p / 2)) * env P V p β t


/-- The centered one-point estimate from the mild equation: BDG and Hölder, followed by
`lem:int1` (`lem:xymoment`), give a radius-free duration power `p/4`. -/
private lemma root_anchor (p : ℝ) (hp : 2 < p) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
      ∀ I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
      (∀ k, IsMultipleWienerIntegral P W k (I k)) →
      ∀ V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P, FamHyp P I V →
      ∀ β H t x : ℝ, 0 ≤ t → t ≤ H →
        ∫⁻ ω, ENNReal.ofReal |V β 0 0 t x ω| ^ p ∂P ≤
          ENNReal.ofReal (c * |β| ^ p * H ^ (p / 4)) * env P V p β H := by
  have hp0 : 0 < p := by linarith
  let cW := ENNReal.ofReal (p - 1) * eLpNorm (fun u : ℝ => u) (ENNReal.ofReal p)
    (ProbabilityTheory.gaussianReal 0 1) ^ 2
  have hcW : cW ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top
    (ProbabilityTheory.memLp_id_gaussianReal' (ENNReal.ofReal p)
      ENNReal.ofReal_ne_top).eLpNorm_lt_top.ne)
  let k := Real.sqrt Real.pi / 2
  refine ⟨cW.toReal ^ (p / 2) * k ^ (p / 2) + 1, by positivity, ?_⟩
  intro Ω _ P W hW I hI V hV β H t x ht htH
  rcases eq_or_lt_of_le ht with rfl | htpos
  · have h0 : V β 0 0 0 x = 0 := hasChaosSeriesSum_unique P I β _ _ _
      (hV β 0 0 0 x le_rfl) (hasChaosSeriesSum_normalized_diagonal P I 0 0 x β)
    have hz : ∫⁻ ω, ENNReal.ofReal |V β 0 0 0 x ω| ^ p ∂P = 0 := by
      calc ∫⁻ ω, ENNReal.ofReal |V β 0 0 0 x ω| ^ p ∂P = ∫⁻ _ : Ω, 0 ∂P := by
            refine lintegral_congr_ae ?_
            filter_upwards [Lp.coeFn_zero ℝ 2 P] with ω hω
            rw [h0, hω]
            simp only [Pi.zero_apply, abs_zero, ENNReal.ofReal_zero,
              ENNReal.zero_rpow_of_pos hp0]
        _ = 0 := lintegral_zero
    rw [hz]
    exact zero_le
  have hP : IsProbabilityMeasure P := hW.2.1.isProbabilityMeasure
  have hG := isNoiseCompatible_noiseFiltration_of_isWhiteNoise Ω P W hW 0
  obtain ⟨J, hJ, -⟩ := existsUnique_isWalshIntegral_of_isNoiseCompatible Ω P W hW 0
    (noiseFiltration P W 0) hG
  have hroot : ∀ r z, 0 < r → HasChaosSeriesSum P I β
      (fun k q => rhoK k 0 0 r z q / heat (r - 0) (z - 0)) (V β 0 0 r z) := by
    intro r z hr
    exact hV β 0 0 r z hr.le
  -- Mild equation, with its elementary approximants for BDG.
  obtain ⟨X, hX, hJX, A, hA, hAc⟩ :=
    exists_normalized_mild_integrand_elementary_approximation P W hW 0
      (noiseFiltration P W 0) hG J hJ I hI p 0 β hp.le (fun r z => V β 0 0 r z)
      hroot t x htpos
  let c : ℝ × ℝ → ℝ := fun q => (Set.Ioo 0 t).indicator (fun _ => (1 : ℝ)) q.1 *
    (heat (t - q.1) (x - q.2) * heat q.1 q.2 / heat t x)
  have hmc : Measurable c :=
    ((measurable_const.indicator measurableSet_Ioo).comp measurable_fst).mul
      (Chaos.TimeMoment.measurable_bridge t x)
  have hsec : ∀ᵐ q ∂(volume : Measure (ℝ × ℝ)),
      (fun ω => (X : Lp ℝ 2 (P.prod (volume : Measure (ℝ × ℝ)))) (ω, q)) =ᵐ[P]
        fun ω => c q * (1 + V β 0 0 q.1 q.2 ω) := by
    simpa only [sub_zero] using hX
  -- Hölder bounds each section by the same root envelope, using `lem:cov`.
  have hD : ∀ q : ℝ × ℝ, c q ≠ 0 →
      eLpNorm (fun ω => 1 + V β 0 0 q.1 q.2 ω) (ENNReal.ofReal p) P ^ p ≤ env P V p β H := by
    intro q hq
    have hmem : q.1 ∈ Set.Ioo 0 t := by
      by_contra hn
      exact hq (by simp only [c, Set.indicator_of_notMem hn, zero_mul])
    have hlaw := normalized_chaos_root_identDistrib P W I 0 0 q.1 q.2 β
      (V β 0 0 q.1 q.2) (V β 0 0 q.1 0) hW (fun k _ => hI k) hmem.1
      (by simpa only [sub_zero] using hV β 0 0 q.1 q.2 hmem.1.le)
      (by simpa only [sub_zero] using hV β 0 0 q.1 0 hmem.1.le)
    rw [hlaw.eLpNorm_eq, ← lintegral_ofReal_abs_rpow_eq_eLpNorm P
      ((Lp.aestronglyMeasurable (V β 0 0 q.1 0)).const_add 1) hp0]
    exact le_iSup₂_of_le q.1 ⟨hmem.1.le, hmem.2.le.trans htH⟩ le_rfl
  -- `lem:int1` evaluates the deterministic squared bridge integral.
  have hB : ∫⁻ q, ENNReal.ofReal (c q ^ 2) ∂(volume : Measure (ℝ × ℝ)) ≤
      ENNReal.ofReal (Real.sqrt (t * Real.pi) / 2) :=
    (Chaos.TimeMoment.lintegral_bridge_kernel_sq htpos x).le
  have hJp := Chaos.Moment.moment_le_of_kernel P W hW _ hG J hJ p hp.le (fun r z => V β 0 0 r z)
    (env P V p β H) X A hA hAc c hmc hsec hD _ hB
  change eLpNorm (J X : Ω → ℝ) (ENNReal.ofReal p) P ^ p ≤
    cW ^ (p / 2) * (ENNReal.ofReal (Real.sqrt (t * Real.pi) / 2) ^ (p / 2) *
      env P V p β H) at hJp
  have hL : ∫⁻ ω, ENNReal.ofReal |V β 0 0 t x ω| ^ p ∂P =
      ‖β‖ₑ ^ p * eLpNorm (J X : Ω → ℝ) (ENNReal.ofReal p) P ^ p := by
    rw [lintegral_ofReal_abs_rpow_eq_eLpNorm P (Lp.aestronglyMeasurable _) hp0, ← hJX,
      eLpNorm_congr_ae (Lp.coeFn_smul β (J X)), eLpNorm_const_smul,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  have hs : (Real.sqrt (t * Real.pi) / 2) ^ (p / 2) = k ^ (p / 2) * t ^ (p / 4) := by
    rw [Real.sqrt_mul htpos.le]
    rw [show Real.sqrt t * Real.sqrt Real.pi / 2 = k * Real.sqrt t by dsimp [k]; ring]
    rw [Real.mul_rpow (by positivity) (by positivity), Real.sqrt_eq_rpow,
      ← Real.rpow_mul htpos.le]
    congr 2
    ring
  rw [hL]
  refine (mul_le_mul' le_rfl hJp).trans ?_
  rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le,
    ← ENNReal.ofReal_toReal hcW,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), hs,
    ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ofReal_mul_le
  have hpow : t ^ (p / 4) ≤ H ^ (p / 4) := Real.rpow_le_rpow htpos.le htH (by positivity)
  have hH : 0 ≤ H := ht.trans htH
  have key := mul_le_mul_of_nonneg_left hpow
    (show 0 ≤ cW.toReal ^ (p / 2) * k ^ (p / 2) * |β| ^ p by positivity)
  have hrest : 0 ≤ |β| ^ p * H ^ (p / 4) := by positivity
  nlinarith only [key, hrest]


/-- `lem:thmoment` for short gaps, and comparison with 1 for long gaps, retain the printed
`T^p K^p` time coefficient in `prop:nogapbd` (source 791–814 and 887–903; amended L15). -/
lemma root_time {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P} {p c : ℝ} (hp : 2 < p) (hc : 0 < c)
    (htime : TimeHyp P V p c) (β T K a b z : ℝ) (hT : 1 ≤ T) (hK : 1 ≤ K) (ha : 0 ≤ a)
    (hab : a ≤ b) (hb : b ≤ T) (hz : |z| ≤ K) :
    (∫⁻ ω, ENNReal.ofReal |V β 0 0 b z ω - V β 0 0 a z ω| ^ p ∂P ≤
      ENNReal.ofReal (2 ^ p * c * |β| ^ p * T ^ p * K ^ p * (b - a) ^ (p / 14)) * env P V p β T) ∧
    (∫⁻ ω, ENNReal.ofReal |V β 0 0 b z ω - V β 0 0 a z ω| ^ p ∂P ≤
      ENNReal.ofReal (2 ^ p * c * |β| ^ p * T ^ p * K ^ p) * env P V p β T) ∧
    (∀ δ ∈ Set.Ioo (0 : ℝ) 1, δ / 2 ≤ a →
      ∫⁻ ω, ENNReal.ofReal |V β 0 0 b z ω - V β 0 0 a z ω| ^ p ∂P ≤
        ENNReal.ofReal (2 ^ p * c * |β| ^ p * (δ / 2) ^ (-3 * p / 2) * T ^ p * K ^ p *
          (b - a) ^ (p / 4)) * env P V p β T) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have h2 : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow (by norm_num) hp0.le
  have hKp : (1 : ℝ) ≤ K ^ p := Real.one_le_rpow hK hp0.le
  have hbase : c * |β| ^ p * T ^ (3 * p / 4) * K ^ p ≤
      2 ^ p * c * |β| ^ p * T ^ p * K ^ p := by
    calc c * |β| ^ p * T ^ (3 * p / 4) * K ^ p ≤ c * |β| ^ p * T ^ p * K ^ p := by
            gcongr
            linarith
      _ ≤ 2 ^ p * (c * |β| ^ p * T ^ p * K ^ p) :=
            le_mul_of_one_le_left (by positivity) h2
      _ = _ := by ring
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [lintegral_sub_self hp0]
    exact ⟨zero_le, zero_le, fun _ _ _ => zero_le⟩
  have hba : 0 < b - a := sub_pos.mpr hlt
  rcases lt_or_ge (b - a) 1 with hshort | hlong
  · -- The printed short-increment estimate, without subdivision.
    have hs := htime.1 β T K hT hK (b - a) ⟨hba, hshort⟩ a z
      ⟨ha, hab.trans hb⟩ (by constructor <;> linarith)
      (abs_le.mp hz)
    rw [add_sub_cancel] at hs
    have hm : (b - a) ^ (p / 14) ≤ 1 := Real.rpow_le_one hba.le hshort.le (by positivity)
    refine ⟨hs.1.trans (ofReal_mul_le _ (mul_le_mul_of_nonneg_right hbase (by positivity))),
      hs.1.trans (ofReal_mul_le _ ?_), fun δ hδ hδa => ?_⟩
    · exact (mul_le_mul_of_nonneg_left hm
        (show 0 ≤ c * |β| ^ p * T ^ (3 * p / 4) * K ^ p by positivity)).trans
        (by simpa only [mul_one] using hbase)
    · have hδ0 : 0 < δ := hδ.1
      have hδ' : δ / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
      have hg := hs.2 (δ / 2) hδ' ⟨hδa, hab.trans hb⟩
        (by constructor <;> linarith)
      refine hg.trans (ofReal_mul_le _ ?_)
      have key := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hbase (by positivity : 0 ≤ (δ / 2) ^ (-3 * p / 2)))
        (by positivity : 0 ≤ (b - a) ^ (p / 4))
      nlinarith only [key]
  · -- Both centered values are controlled by the mild equation at horizon `T`.
    have hlong0 := tri_bound0 hp1 (aem_coe _) (by positivity) (by positivity)
      (htime.2 β T b z (ha.trans hab) hb) (htime.2 β T a z ha (hab.trans hb))
    have hlong1 : ∫⁻ ω, ENNReal.ofReal |V β 0 0 b z ω - V β 0 0 a z ω| ^ p ∂P ≤
        ENNReal.ofReal (2 ^ p * c * |β| ^ p * T ^ p * K ^ p) * env P V p β T := by
      refine hlong0.trans (ofReal_mul_le _ ?_)
      rw [show 2 ^ (p - 1) * (c * |β| ^ p * T ^ (p / 4) + c * |β| ^ p * T ^ (p / 4)) =
        2 ^ p * c * |β| ^ p * T ^ (p / 4) by
          rw [Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]; ring]
      calc 2 ^ p * c * |β| ^ p * T ^ (p / 4) ≤ 2 ^ p * c * |β| ^ p * T ^ p := by
              gcongr
              linarith
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hKp
    refine ⟨hlong1.trans (ofReal_mul_le _ (le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow hlong (by positivity)))), hlong1, fun δ hδ _ => ?_⟩
    have hgap : (1 : ℝ) ≤ (δ / 2) ^ (-3 * p / 2) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [hδ.1]) (by linarith [hδ.2])
        (by linarith)
    have hpow : (1 : ℝ) ≤ (b - a) ^ (p / 4) := Real.one_le_rpow hlong (by positivity)
    refine hlong1.trans (ofReal_mul_le _ ?_)
    have key := le_mul_of_one_le_right
      (show 0 ≤ 2 ^ p * c * |β| ^ p * T ^ p * K ^ p by positivity)
      (one_le_mul_of_one_le_of_one_le hgap hpow)
    nlinarith only [key]


/-- `lem:thmoment`, `lem:xymoment`, `lem:betamoment` (E1's strong form) and the monotonicity
of the envelope in the temperature, for the root family of a five-variable family. -/
lemma root_inputs (p : ℝ) (hp2 : 2 < p) :
    ∃ c d c₆ : ℝ, 0 < c ∧ 0 < d ∧ 0 < c₆ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
        (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
      ∀ I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
        (∀ k, IsMultipleWienerIntegral P W k (I k)) →
      ∀ V : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P, FamHyp P I V →
        TimeHyp P V p c ∧ SpaceHyp P V p d ∧
        (∀ b₁ b₂ t : ℝ, 0 ≤ t →
          ∫⁻ ω, ENNReal.ofReal |V b₁ 0 0 t 0 ω - V b₂ 0 0 t 0 ω| ^ p ∂P ≤
            ENNReal.ofReal (c₆ * t ^ (p / 4) * |b₁ - b₂| ^ p * Real.exp (c₆ * b₁ ^ 4 * t)) *
              env P V p b₂ t) ∧
        (∀ b B' H : ℝ, 0 ≤ H → |b| ≤ B' → env P V p b H ≤ env P V p B' H) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨c, hc, hBT⟩ := normalized_chaos_time_increment_moment_le.{u} p hp2
  obtain ⟨d, hd, hBX⟩ := normalized_chaos_spatial_increment_moment_le.{u} p hp2
  obtain ⟨c₆, hc₆, htemperature⟩ := normalized_chaos_temperature_increment_fourth_le.{u} p hp2.le
  obtain ⟨a, ha, hA⟩ := root_anchor.{u} p hp2
  refine ⟨c + a, d, c₆, by positivity, hd, hc₆, ?_⟩
  intro Ω _ P W hW I hI V hV
  have hpne : p ≠ 0 := hp0.ne'
  have hpnlt : ¬ p < 0 := not_lt.mpr hp0.le
  -- the root family `V(β, 0, 0, r, z)` and the four inputs in positive-order form
  have hroot : ∀ b r z : ℝ, 0 ≤ r → HasChaosSeriesSum P I b
      (fun k q => rhoK k 0 0 r z q / heat r z) (V b 0 0 r z) := fun b r z hr => by
    simpa only [sub_zero] using hV b 0 0 r z hr
  have htime : TimeHyp P V p (c + a) := by
    constructor
    · intro b T₀ K₀ hT₀ hK₀ h hh t x ht hth hx
      have key := hBT Ω P W hW I hI b (fun r z => V b 0 0 r z) (hroot b) T₀ K₀ hT₀ hK₀ h hh t x
        ht hth hx
      simp only [hpne, hpnlt, false_and, ↓reduceIte] at key
      have hT₀0 : 0 ≤ T₀ := by linarith
      have hh0 : 0 ≤ h := hh.1.le
      have hcA : c ≤ c + a := by linarith
      refine ⟨key.1.trans (ofReal_mul_le _ (by gcongr)), fun δ hδ htδ hthδ => ?_⟩
      have hδ0 : 0 < δ := hδ.1
      exact (key.2 δ hδ htδ hthδ).trans (ofReal_mul_le _ (by gcongr))
    · intro b H t x ht htH
      have hH : 0 ≤ H := ht.trans htH
      have haC : a ≤ c + a := by linarith
      exact (hA Ω P W hW I hI V hV b H t x ht htH).trans (ofReal_mul_le _ (by gcongr))
  have hspace : SpaceHyp P V p d := by
    intro b t x y ht
    have key := hBX Ω P W hW I hI b (fun r z => V b 0 0 r z) (hroot b) t x y ht
    simpa only [env, hpne, hpnlt, false_and, ↓reduceIte] using key
  have htemperature' : ∀ b₁ b₂ t : ℝ, 0 ≤ t →
      ∫⁻ ω, ENNReal.ofReal |V b₁ 0 0 t 0 ω - V b₂ 0 0 t 0 ω| ^ p ∂P ≤
        ENNReal.ofReal (c₆ * t ^ (p / 4) * |b₁ - b₂| ^ p * Real.exp (c₆ * b₁ ^ 4 * t)) *
          env P V p b₂ t := by
    intro b₁ b₂ t ht
    have key := htemperature Ω P W hW I hI b₁ b₂ (fun r z => V b₁ 0 0 r z) (fun r z => V b₂ 0 0 r z)
      (hroot b₁) (hroot b₂) t 0 ht
    simpa only [env, hpne, hpnlt, false_and, ↓reduceIte] using key
  have hmono : ∀ b B' H : ℝ, 0 ≤ H → |b| ≤ B' → env P V p b H ≤ env P V p B' H := by
    intro b B' H hH hb
    have key := normalized_chaos_envelope_mono_temperature.{u} p Ω P W hW I hI
      (fun b r => V b 0 0 r 0) (fun b r hr => hroot b r 0 hr) H b B' hH hb
    simpa only [env, hpne, hpnlt, false_and, ↓reduceIte] using key
  exact ⟨htime, hspace, htemperature', hmono⟩


end GreensCDRP.CoordinateBounds
