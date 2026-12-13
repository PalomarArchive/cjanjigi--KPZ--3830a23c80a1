module

public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import GreensCDRP.Noise.SigmaBasic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Covariance of elementary Walsh integrals

Interface of helper item W5 (Run 035 plan revision 2.1, §4.2, row W5). Let `W` be a white noise
and `G` a filtration compatible with `W` from time `s`. Take elementary integrands
`Y 1_{(a,b] × B}` and `Y' 1_{(a',b'] × B'}`: `s ≤ a`, `s ≤ a'`, the cells are Borel sets of finite
Lebesgue measure, `Y` is `G_a`-measurable, `Y'` is `G_{a'}`-measurable, and both are in `L²(ℙ)`.
* `Y W(1_{(a,b] × B})` is in `L²(ℙ)`;
* the pairwise covariance identity:
  `𝔼[Y W(1_{(a,b] × B}) · Y' W(1_{(a',b'] × B'})] = 𝔼[Y Y'] |(a,b] ∩ (a',b']| |B ∩ B'|`;
* the `L²(ℙ ⊗ dr dz)` inner product of the integrands has the same value:
  `∫ Y 1_{(a,b] × B} · Y' 1_{(a',b'] × B'} d(ℙ ⊗ dr dz) = 𝔼[Y Y'] |(a,b] ∩ (a',b']| |B ∩ B'|`.

Together they say that `Y 1_{(a,b] × B} ↦ Y W(1_{(a,b] × B})` preserves inner products, the input
of the isometric extension that defines the Walsh integral (Walsh 1986, Theorem 2.5;
Chen–Dalang 2015, arXiv:1307.0600v3, lines 1544–1546), item W6.

Proof of the covariance identity (calibration): for `a ≤ a'`, split the first cell at time `a'`,
`W(1_R) = U₁ + W(1_{R ∩ {r > a'}})` almost surely with `U₁ = W(1_{R ∩ {r ≤ a'}})`. `U₁` is
`G_{a'}`-measurable (compatibility, clause (iii)), so `𝔼[(Y U₁ Y') W(1_{R'})] = 0` by the
independence of `G_{a'}` and `𝓕^{W,0}_{a',∞}` (clause (iv)); the other term gives
`𝔼[Y Y'] 𝔼[W(1_{R ∩ {r > a'}}) W(1_{R'})] = 𝔼[Y Y'] |R ∩ R'|`. For `a = a'` no split is needed.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory
open scoped ENNReal

/-- `𝔼[Z W(f) W(g)] = 𝔼[Z] ⟨f, g⟩` for `Z` measurable for `G_c` and `f, g ∈ L_{c,∞}`. -/
private lemma integrable_and_integral_mul_noise_mul_noise {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (hG : IsNoiseCompatible P W s G)
    (c : ℝ) (hc : s ≤ c) (Z : Ω → ℝ) (hZ : Measurable[G c hc] Z) (hZi : Integrable Z P)
    (f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
    (hf : f ∈ timeBandL2 (c : EReal) ⊤ (EReal.coe_lt_top c))
    (hg : g ∈ timeBandL2 (c : EReal) ⊤ (EReal.coe_lt_top c)) :
    Integrable (fun ω => Z ω * (W f ω * W g ω)) P ∧
      ∫ ω, Z ω * (W f ω * W g ω) ∂P = (∫ ω, Z ω ∂P) * inner ℝ f g := by
  have hV : Measurable[noiseSigma P W (c : EReal) ⊤ (EReal.coe_lt_top c)]
      (fun ω => W f ω * W g ω) :=
    (measurable_noiseSigma_of_mem_timeBandL2 P W _ _ _ f hf).mul
      (measurable_noiseSigma_of_mem_timeBandL2 P W _ _ _ g hg)
  have hind : ProbabilityTheory.IndepFun Z (fun ω => W f ω * W g ω) P :=
    (ProbabilityTheory.IndepFun_iff_Indep _ _ _).2
      (ProbabilityTheory.indep_of_indep_of_le (hG.2.2.2 c hc) hZ.comap_le hV.comap_le)
  refine ⟨hind.integrable_mul hZi (hW.2.2.2.2 f g).1, ?_⟩
  rw [hind.integral_fun_mul_eq_mul_integral
    (hZ.mono (hG.1 c hc) le_rfl).aestronglyMeasurable
    ((hW.1 f).mul (hW.1 g)).aestronglyMeasurable, (hW.2.2.2.2 f g).2]

/-- `𝔼[V W(g)] = 0` for an integrable `V` measurable for `G_c` and `g ∈ L_{c,∞}`. -/
private lemma integrable_and_integral_mul_noise_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (hG : IsNoiseCompatible P W s G)
    (c : ℝ) (hc : s ≤ c) (V : Ω → ℝ) (hV : Measurable[G c hc] V) (hVi : Integrable V P)
    (g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
    (hg : g ∈ timeBandL2 (c : EReal) ⊤ (EReal.coe_lt_top c)) :
    Integrable (fun ω => V ω * W g ω) P ∧ ∫ ω, V ω * W g ω ∂P = 0 := by
  have hind : ProbabilityTheory.IndepFun V (W g) P :=
    (ProbabilityTheory.IndepFun_iff_Indep _ _ _).2
      (ProbabilityTheory.indep_of_indep_of_le (hG.2.2.2 c hc) hV.comap_le
        (measurable_noiseSigma_of_mem_timeBandL2 P W _ _ _ g hg).comap_le)
  refine ⟨hind.integrable_mul hVi (hW.2.2.1 g).1, ?_⟩
  rw [hind.integral_fun_mul_eq_mul_integral (hV.mono (hG.1 c hc) le_rfl).aestronglyMeasurable
    (hW.1 g).aestronglyMeasurable, (hW.2.2.1 g).2, mul_zero]

/-- `Y W(f) ∈ L²` for `Y ∈ L²` measurable for `G_c` and `f ∈ L_{c,∞}`. -/
private lemma memLp_two_mul_noise_of_mem_timeBandL2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (hG : IsNoiseCompatible P W s G)
    (c : ℝ) (hc : s ≤ c) (Y : Ω → ℝ) (hY : Measurable[G c hc] Y) (hY2 : MemLp Y 2 P)
    (f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)))
    (hf : f ∈ timeBandL2 (c : EReal) ⊤ (EReal.coe_lt_top c)) :
    MemLp (fun ω => Y ω * W f ω) 2 P := by
  have h := (integrable_and_integral_mul_noise_mul_noise P W hW s G hG c hc
    (fun ω => Y ω * Y ω) (hY.mul hY) (hY2.integrable_mul hY2) f f hf hf).1
  refine (memLp_two_iff_integrable_sq
    ((hY.mono (hG.1 c hc) le_rfl).mul (hW.1 f)).aestronglyMeasurable).2 ?_
  refine h.congr (ae_of_all _ fun ω => ?_)
  show Y ω * Y ω * (W f ω * W f ω) = (Y ω * W f ω) ^ 2
  ring

/-- The covariance identity in the abstract form: `W(f) = U₁ + W(f₂)` with `U₁` measurable for
`G_c` and `f₂, f' ∈ L_{c,∞}` give `𝔼[Y W(f) Y' W(f')] = 𝔼[Y Y'] ⟨f₂, f'⟩`. -/
private lemma integrable_and_integral_mul_noise_mul_mul_noise {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (hG : IsNoiseCompatible P W s G)
    (c : ℝ) (hc : s ≤ c) (Y Y' : Ω → ℝ) (hY : Measurable[G c hc] Y)
    (hY' : Measurable[G c hc] Y') (hY2 : MemLp Y 2 P) (hY2' : MemLp Y' 2 P)
    (f f₂ f' : Lp ℝ 2 (volume : Measure (ℝ × ℝ))) (U₁ : Ω → ℝ) (hU₁ : Measurable[G c hc] U₁)
    (hsplit : ∀ᵐ ω ∂P, W f ω = U₁ ω + W f₂ ω) (hYf : MemLp (fun ω => Y ω * W f ω) 2 P)
    (hf₂ : f₂ ∈ timeBandL2 (c : EReal) ⊤ (EReal.coe_lt_top c))
    (hf' : f' ∈ timeBandL2 (c : EReal) ⊤ (EReal.coe_lt_top c)) :
    Integrable (fun ω => (Y ω * W f ω) * (Y' ω * W f' ω)) P ∧
      ∫ ω, (Y ω * W f ω) * (Y' ω * W f' ω) ∂P = (∫ ω, Y ω * Y' ω ∂P) * inner ℝ f₂ f' := by
  have hYf₂ := memLp_two_mul_noise_of_mem_timeBandL2 P W hW s G hG c hc Y hY hY2 f₂ hf₂
  have hYU₁ : MemLp (fun ω => Y ω * U₁ ω) 2 P := by
    refine (hYf.sub hYf₂).ae_eq ?_
    filter_upwards [hsplit] with ω h
    simp only [Pi.sub_apply]
    rw [h]
    ring
  have t1 := integrable_and_integral_mul_noise_eq_zero P W hW s G hG c hc
    (fun ω => Y ω * U₁ ω * Y' ω) ((hY.mul hU₁).mul hY') (hYU₁.integrable_mul hY2') f' hf'
  have t2 := integrable_and_integral_mul_noise_mul_noise P W hW s G hG c hc
    (fun ω => Y ω * Y' ω) (hY.mul hY') (hY2.integrable_mul hY2') f₂ f' hf₂ hf'
  have hae : (fun ω => (Y ω * W f ω) * (Y' ω * W f' ω)) =ᵐ[P]
      fun ω => Y ω * U₁ ω * Y' ω * W f' ω + Y ω * Y' ω * (W f₂ ω * W f' ω) := by
    filter_upwards [hsplit] with ω h
    rw [h]
    ring
  refine ⟨(t1.1.add t2.1).congr hae.symm, ?_⟩
  rw [integral_congr_ae hae, integral_add t1.1 t2.1, t1.2, t2.2, zero_add]

/-- The covariance identity for `a ≤ a'`, with the measure of `R ∩ R'`. -/
private lemma integrable_and_integral_elementary_mul_elementary_of_le {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω)
    (hG : IsNoiseCompatible P W s G) (Y Y' : Ω → ℝ) (a b a' b' : ℝ) (B B' : Set ℝ)
    (hR : MeasurableSet (Set.Ioc a b ×ˢ B)) (hR' : MeasurableSet (Set.Ioc a' b' ×ˢ B'))
    (hRf : (volume : Measure (ℝ × ℝ)) (Set.Ioc a b ×ˢ B) ≠ ∞)
    (hRf' : (volume : Measure (ℝ × ℝ)) (Set.Ioc a' b' ×ˢ B') ≠ ∞)
    (ha : s ≤ a) (ha' : s ≤ a') (hY : Measurable[G a ha] Y) (hY' : Measurable[G a' ha'] Y')
    (hY2 : MemLp Y 2 P) (hY2' : MemLp Y' 2 P) (haa' : a ≤ a') :
    Integrable (fun ω => (Y ω * W (indicatorConstLp 2 hR hRf (1 : ℝ)) ω) *
      (Y' ω * W (indicatorConstLp 2 hR' hRf' (1 : ℝ)) ω)) P ∧
    ∫ ω, (Y ω * W (indicatorConstLp 2 hR hRf (1 : ℝ)) ω) *
        (Y' ω * W (indicatorConstLp 2 hR' hRf' (1 : ℝ)) ω) ∂P =
      (∫ ω, Y ω * Y' ω ∂P) *
        ((volume : Measure (ℝ × ℝ)) (Set.Ioc a b ×ˢ B ∩ Set.Ioc a' b' ×ˢ B')).toReal := by
  have hYc : Measurable[G a' ha'] Y := hY.mono (hG.2.1 a a' ha haa') le_rfl
  have hf : indicatorConstLp 2 hR hRf (1 : ℝ) ∈ timeBandL2 (a : EReal) ⊤ (EReal.coe_lt_top a) :=
    Noise.indicatorConstLp_mem_timeBandL2 _ hR hRf fun _ hp =>
      ⟨EReal.coe_le_coe_iff.2 hp.1.1.le, le_top⟩
  have hf' : indicatorConstLp 2 hR' hRf' (1 : ℝ) ∈
      timeBandL2 (a' : EReal) ⊤ (EReal.coe_lt_top a') :=
    Noise.indicatorConstLp_mem_timeBandL2 _ hR' hRf' fun _ hp =>
      ⟨EReal.coe_le_coe_iff.2 hp.1.1.le, le_top⟩
  have hYf := memLp_two_mul_noise_of_mem_timeBandL2 P W hW s G hG a ha Y hY hY2 _ hf
  rcases haa'.lt_or_eq with hlt | heq
  · -- Split the first cell at the time `a'`.
    have hR₁ : MeasurableSet (Set.Ioc a b ×ˢ B ∩ Set.Iic a' ×ˢ Set.univ) :=
      hR.inter (measurableSet_Iic.prod MeasurableSet.univ)
    have hR₂ : MeasurableSet (Set.Ioc a b ×ˢ B ∩ Set.Ioi a' ×ˢ Set.univ) :=
      hR.inter (measurableSet_Ioi.prod MeasurableSet.univ)
    have hR₁f : (volume : Measure (ℝ × ℝ)) (Set.Ioc a b ×ˢ B ∩ Set.Iic a' ×ˢ Set.univ) ≠ ∞ :=
      ne_top_of_le_ne_top hRf (measure_mono Set.inter_subset_left)
    have hR₂f : (volume : Measure (ℝ × ℝ)) (Set.Ioc a b ×ˢ B ∩ Set.Ioi a' ×ˢ Set.univ) ≠ ∞ :=
      ne_top_of_le_ne_top hRf (measure_mono Set.inter_subset_left)
    have hsum : indicatorConstLp 2 hR hRf (1 : ℝ) =
        indicatorConstLp 2 hR₁ hR₁f (1 : ℝ) + indicatorConstLp 2 hR₂ hR₂f (1 : ℝ) := by
      refine Lp.ext ?_
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hR) (hμs := hRf) (c := (1 : ℝ)),
        Lp.coeFn_add (indicatorConstLp 2 hR₁ hR₁f (1 : ℝ)) (indicatorConstLp 2 hR₂ hR₂f (1 : ℝ)),
        indicatorConstLp_coeFn (p := 2) (hs := hR₁) (hμs := hR₁f) (c := (1 : ℝ)),
        indicatorConstLp_coeFn (p := 2) (hs := hR₂) (hμs := hR₂f) (c := (1 : ℝ))]
        with p h0 hadd h1 h2
      rw [h0, hadd, Pi.add_apply, h1, h2]
      by_cases hp : p ∈ Set.Ioc a b ×ˢ B
      · by_cases hpa : p.1 ≤ a'
        · have hp1 : p ∈ Set.Ioc a b ×ˢ B ∩ Set.Iic a' ×ˢ Set.univ :=
            ⟨hp, hpa, Set.mem_univ _⟩
          have hp2 : p ∉ Set.Ioc a b ×ˢ B ∩ Set.Ioi a' ×ˢ Set.univ := fun h =>
            absurd h.2.1 (not_lt.2 hpa)
          rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp1,
            Set.indicator_of_notMem hp2, add_zero]
        · have hp1 : p ∉ Set.Ioc a b ×ˢ B ∩ Set.Iic a' ×ˢ Set.univ := fun h => hpa h.2.1
          have hp2 : p ∈ Set.Ioc a b ×ˢ B ∩ Set.Ioi a' ×ˢ Set.univ :=
            ⟨hp, not_le.1 hpa, Set.mem_univ _⟩
          rw [Set.indicator_of_mem hp, Set.indicator_of_notMem hp1,
            Set.indicator_of_mem hp2, zero_add]
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem fun h => hp h.1,
          Set.indicator_of_notMem fun h => hp h.1, add_zero]
    have hsplit : ∀ᵐ ω ∂P, W (indicatorConstLp 2 hR hRf (1 : ℝ)) ω =
        W (indicatorConstLp 2 hR₁ hR₁f (1 : ℝ)) ω + W (indicatorConstLp 2 hR₂ hR₂f (1 : ℝ)) ω := by
      filter_upwards [hW.2.2.2.1 1 1 (indicatorConstLp 2 hR₁ hR₁f (1 : ℝ))
        (indicatorConstLp 2 hR₂ hR₂f (1 : ℝ))] with ω h
      rw [hsum, ← one_mul (W (indicatorConstLp 2 hR₁ hR₁f (1 : ℝ)) ω),
        ← one_mul (W (indicatorConstLp 2 hR₂ hR₂f (1 : ℝ)) ω), ← h, one_smul, one_smul]
    have hst : s < a' := ha.trans_lt hlt
    have hf₁ : indicatorConstLp 2 hR₁ hR₁f (1 : ℝ) ∈
        timeBandL2 (s : EReal) (a' : EReal) (EReal.coe_lt_coe_iff.2 hst) :=
      Noise.indicatorConstLp_mem_timeBandL2 _ hR₁ hR₁f fun _ hp =>
        ⟨EReal.coe_le_coe_iff.2 (ha.trans hp.1.1.1.le), EReal.coe_le_coe_iff.2 hp.2.1⟩
    have hU₁ : Measurable[G a' ha'] (W (indicatorConstLp 2 hR₁ hR₁f (1 : ℝ))) :=
      (measurable_noiseSigma_of_mem_timeBandL2 P W _ _ _ _ hf₁).mono (hG.2.2.1 a' hst) le_rfl
    have hf₂ : indicatorConstLp 2 hR₂ hR₂f (1 : ℝ) ∈
        timeBandL2 (a' : EReal) ⊤ (EReal.coe_lt_top a') :=
      Noise.indicatorConstLp_mem_timeBandL2 _ hR₂ hR₂f fun _ hp =>
        ⟨EReal.coe_le_coe_iff.2 hp.2.1.le, le_top⟩
    obtain ⟨h1, h2⟩ := integrable_and_integral_mul_noise_mul_mul_noise P W hW s G hG a' ha'
      Y Y' hYc hY' hY2 hY2' _ _ _ _ hU₁ hsplit hYf hf₂ hf'
    have hRR : Set.Ioc a b ×ˢ B ∩ Set.Ioi a' ×ˢ Set.univ ∩ Set.Ioc a' b' ×ˢ B' =
        Set.Ioc a b ×ˢ B ∩ Set.Ioc a' b' ×ˢ B' := by
      ext p
      constructor
      · rintro ⟨⟨hp, -⟩, hp'⟩
        exact ⟨hp, hp'⟩
      · rintro ⟨hp, hp'⟩
        exact ⟨⟨hp, hp'.1.1, Set.mem_univ _⟩, hp'⟩
    refine ⟨h1, ?_⟩
    rw [h2, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hR₂ hR' hR₂f hRf',
      measureReal_def, hRR]
  · -- Equal starting times: no split.
    have hf'' : indicatorConstLp 2 hR hRf (1 : ℝ) ∈
        timeBandL2 (a' : EReal) ⊤ (EReal.coe_lt_top a') :=
      Noise.indicatorConstLp_mem_timeBandL2 _ hR hRf fun _ hp =>
        ⟨EReal.coe_le_coe_iff.2 (heq.symm.le.trans hp.1.1.le), le_top⟩
    obtain ⟨h1, h2⟩ := integrable_and_integral_mul_noise_mul_mul_noise P W hW s G hG a' ha'
      Y Y' hYc hY' hY2 hY2' _ _ _ (fun _ => 0) measurable_const
      (ae_of_all _ fun ω => (zero_add _).symm) hYf hf'' hf'
    refine ⟨h1, ?_⟩
    rw [h2, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hR hR' hRf hRf',
      measureReal_def]

/-- W5: for a white noise `W`, a filtration `G` compatible with `W` from `s`, and an elementary
integrand `Y 1_{(a,b] × B}` (`s ≤ a`, the cell a Borel set of finite measure, `Y` a
`G_a`-measurable random variable in `L²(ℙ)`), `Y W(1_{(a,b] × B})` is in `L²(ℙ)` (`sec:setting`). -/
theorem memLp_two_mul_noise_indicator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W) (s : ℝ)
    (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω) (hG : IsNoiseCompatible P W s G) (Y : Ω → ℝ)
    (a b : ℝ) (B : Set ℝ) (hR : MeasurableSet (Set.Ioc a b ×ˢ B))
    (hRf : (volume : Measure (ℝ × ℝ)) (Set.Ioc a b ×ˢ B) ≠ ∞) (ha : s ≤ a)
    (hY : Measurable[G a ha] Y) (hY2 : MemLp Y 2 P) :
    MemLp (fun ω => Y ω * W (indicatorConstLp 2 hR hRf (1 : ℝ)) ω) 2 P :=
  memLp_two_mul_noise_of_mem_timeBandL2 P W hW s G hG a ha Y hY hY2 _
    (Noise.indicatorConstLp_mem_timeBandL2 _ hR hRf fun _ hp =>
      ⟨EReal.coe_le_coe_iff.2 hp.1.1.le, le_top⟩)

/-- W5, the pairwise covariance identity: for elementary integrands `Y 1_{(a,b] × B}` and
`Y' 1_{(a',b'] × B'}` of a filtration compatible with the white noise `W`, both
`Y W(1_{(a,b] × B}) · Y' W(1_{(a',b'] × B'})` and `Y Y'` are integrable, and
`𝔼[Y W(1_{(a,b] × B}) · Y' W(1_{(a',b'] × B'})] = 𝔼[Y Y'] |(a,b] ∩ (a',b']| |B ∩ B'|` (`sec:setting`). -/
theorem integrable_and_integral_elementary_mul_elementary {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W) (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω)
    (hG : IsNoiseCompatible P W s G) (Y Y' : Ω → ℝ) (a b a' b' : ℝ) (B B' : Set ℝ)
    (hR : MeasurableSet (Set.Ioc a b ×ˢ B)) (hR' : MeasurableSet (Set.Ioc a' b' ×ˢ B'))
    (hRf : (volume : Measure (ℝ × ℝ)) (Set.Ioc a b ×ˢ B) ≠ ∞)
    (hRf' : (volume : Measure (ℝ × ℝ)) (Set.Ioc a' b' ×ˢ B') ≠ ∞)
    (ha : s ≤ a) (ha' : s ≤ a') (hY : Measurable[G a ha] Y) (hY' : Measurable[G a' ha'] Y')
    (hY2 : MemLp Y 2 P) (hY2' : MemLp Y' 2 P) :
    Integrable (fun ω => (Y ω * W (indicatorConstLp 2 hR hRf (1 : ℝ)) ω) *
      (Y' ω * W (indicatorConstLp 2 hR' hRf' (1 : ℝ)) ω)) P ∧
    Integrable (fun ω => Y ω * Y' ω) P ∧
    ∫ ω, (Y ω * W (indicatorConstLp 2 hR hRf (1 : ℝ)) ω) *
        (Y' ω * W (indicatorConstLp 2 hR' hRf' (1 : ℝ)) ω) ∂P =
      (∫ ω, Y ω * Y' ω ∂P) *
        (volume (Set.Ioc a b ∩ Set.Ioc a' b')).toReal * (volume (B ∩ B')).toReal := by
  rcases le_total a a' with h | h
  · obtain ⟨h1, h2⟩ := integrable_and_integral_elementary_mul_elementary_of_le P W hW s G hG
      Y Y' a b a' b' B B' hR hR' hRf hRf' ha ha' hY hY' hY2 hY2' h
    refine ⟨h1, hY2.integrable_mul hY2', ?_⟩
    rw [h2, Set.prod_inter_prod, Measure.volume_eq_prod, Measure.prod_prod, ENNReal.toReal_mul,
      mul_assoc]
  · obtain ⟨h1, h2⟩ := integrable_and_integral_elementary_mul_elementary_of_le P W hW s G hG
      Y' Y a' b' a b B' B hR' hR hRf' hRf ha' ha hY' hY hY2' hY2 h
    have hc : (fun ω => (Y ω * W (indicatorConstLp 2 hR hRf (1 : ℝ)) ω) *
        (Y' ω * W (indicatorConstLp 2 hR' hRf' (1 : ℝ)) ω)) =
        fun ω => (Y' ω * W (indicatorConstLp 2 hR' hRf' (1 : ℝ)) ω) *
          (Y ω * W (indicatorConstLp 2 hR hRf (1 : ℝ)) ω) :=
      funext fun ω => mul_comm _ _
    have hYY : ∫ ω, Y' ω * Y ω ∂P = ∫ ω, Y ω * Y' ω ∂P :=
      integral_congr_ae (ae_of_all _ fun ω => mul_comm _ _)
    rw [hc]
    refine ⟨h1, hY2.integrable_mul hY2', ?_⟩
    rw [h2, hYY, Set.prod_inter_prod, Measure.volume_eq_prod, Measure.prod_prod,
      ENNReal.toReal_mul, Set.inter_comm (Set.Ioc a' b'), Set.inter_comm B', mul_assoc]

/-- W5, the inner product of two elementary integrands in `L²(ℙ ⊗ dr dz)`: for `Y, Y' ∈ L²(ℙ)`
and Borel cells `(a,b] × B` (of finite measure) and `(a',b'] × B'`,
`(ω, q) ↦ Y(ω) 1_{(a,b] × B}(q) · Y'(ω) 1_{(a',b'] × B'}(q)` is integrable for `ℙ ⊗ dr dz`, `Y Y'`
is integrable for `ℙ`, and the first integral is `𝔼[Y Y'] |(a,b] ∩ (a',b']| |B ∩ B'|` (`sec:setting`). -/
theorem integrable_and_integral_prod_elementary_mul_elementary {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [SFinite P] (Y Y' : Ω → ℝ) (a b a' b' : ℝ) (B B' : Set ℝ)
    (hR : MeasurableSet (Set.Ioc a b ×ˢ B)) (hR' : MeasurableSet (Set.Ioc a' b' ×ˢ B'))
    (hRf : (volume : Measure (ℝ × ℝ)) (Set.Ioc a b ×ˢ B) ≠ ∞)
    (hY2 : MemLp Y 2 P) (hY2' : MemLp Y' 2 P) :
    Integrable (fun p : Ω × (ℝ × ℝ) =>
      (Y p.1 * (Set.Ioc a b ×ˢ B).indicator (fun _ => (1 : ℝ)) p.2) *
        (Y' p.1 * (Set.Ioc a' b' ×ˢ B').indicator (fun _ => (1 : ℝ)) p.2))
      (P.prod (volume : Measure (ℝ × ℝ))) ∧
    Integrable (fun ω => Y ω * Y' ω) P ∧
    ∫ p, (Y p.1 * (Set.Ioc a b ×ˢ B).indicator (fun _ => (1 : ℝ)) p.2) *
        (Y' p.1 * (Set.Ioc a' b' ×ˢ B').indicator (fun _ => (1 : ℝ)) p.2)
        ∂(P.prod (volume : Measure (ℝ × ℝ))) =
      (∫ ω, Y ω * Y' ω ∂P) *
        (volume (Set.Ioc a b ∩ Set.Ioc a' b')).toReal * (volume (B ∩ B')).toReal := by
  have h : ∀ p : Ω × (ℝ × ℝ),
      (Y p.1 * (Set.Ioc a b ×ˢ B).indicator (fun _ => (1 : ℝ)) p.2) *
        (Y' p.1 * (Set.Ioc a' b' ×ˢ B').indicator (fun _ => (1 : ℝ)) p.2) =
      (Y p.1 * Y' p.1) * (Set.Ioc a b ×ˢ B ∩ Set.Ioc a' b' ×ˢ B').indicator 1 p.2 := by
    intro p
    rw [Set.inter_indicator_one, Pi.mul_apply]
    simp only [Pi.one_def]
    ring
  have hRR : MeasurableSet (Set.Ioc a b ×ˢ B ∩ Set.Ioc a' b' ×ˢ B') := hR.inter hR'
  have hRRf : (volume : Measure (ℝ × ℝ)) (Set.Ioc a b ×ˢ B ∩ Set.Ioc a' b' ×ˢ B') ≠ ∞ :=
    ne_top_of_le_ne_top hRf (measure_mono Set.inter_subset_left)
  simp_rw [h]
  refine ⟨(hY2.integrable_mul hY2').mul_prod ((integrableOn_const hRRf).integrable_indicator hRR),
    hY2.integrable_mul hY2', ?_⟩
  rw [integral_prod_mul (fun ω => Y ω * Y' ω)
      ((Set.Ioc a b ×ˢ B ∩ Set.Ioc a' b' ×ˢ B').indicator 1),
    integral_indicator_one hRR, measureReal_def, Set.prod_inter_prod, Measure.volume_eq_prod,
    Measure.prod_prod, ENNReal.toReal_mul, mul_assoc]

end GreensCDRP

end
