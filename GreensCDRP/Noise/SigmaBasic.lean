module

public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Frozen.Assumptions.NullSigmaAlgebra
public import GreensCDRP.Frozen.Assumptions.TimeBandL2
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.Probability.Independence.Basic

/-!
# Basic facts on the noise σ-algebras

Interface of helper item W1 (Run 035 plan revision 2.1, §4.2): monotonicity of the bands
`L_{a,b}` and of `𝓕^{W,0}_{a,b}`; the generators and the null sets lie in `𝓕^{W,0}_{a,b}`;
`𝓕^{W,0}_{a,b}` and `𝓕^W_{s,t}` are sub-σ-algebras of `𝓕`; comparisons between `𝓕^W_{s,t}` and
`𝓕^{W,0}_{a,b}`; monotonicity of `𝓕^W_{s,t}` in `t`; adding the null sets to either side keeps
independence; and absorption of almost-everywhere modifications by a σ-algebra containing `𝔑`.
Right-continuity is not included (plan §4.0).
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Noise

/-- A finite-measure cell supported in the closed `EReal` time band belongs to
`L_{a,b}` (`sec:setting`). -/
theorem indicatorConstLp_mem_timeBandL2 {a b : EReal} (hab : a < b) {R : Set (ℝ × ℝ)}
    (hR : MeasurableSet R) (hRf : (volume : Measure (ℝ × ℝ)) R ≠ ∞)
    (hsub : ∀ p ∈ R, (p.1 : EReal) ∈ Set.Icc a b) :
    indicatorConstLp 2 hR hRf (1 : ℝ) ∈ timeBandL2 a b hab := by
  -- Outside the time band, support containment forces the indicator to vanish.
  show ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), (p.1 : EReal) ∉ Set.Icc a b →
    (indicatorConstLp 2 hR hRf (1 : ℝ) : ℝ × ℝ → ℝ) p = 0
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hR) (hμs := hRf) (c := (1 : ℝ))]
    with p hp hout
  rw [hp]
  exact Set.indicator_of_notMem (fun hpR => hout (hsub p hpR)) _

end Noise

/-- The bands are monotone: `L_{a,b} ⊆ L_{a',b'}` for `a' ≤ a` and `b ≤ b'` (`sec:setting`). -/
theorem timeBandL2_mono {a b a' b' : EReal} (hab : a < b) (hab' : a' < b') (ha : a' ≤ a)
    (hb : b ≤ b') : timeBandL2 a b hab ⊆ timeBandL2 a' b' hab' := by
  intro f hf
  simp only [timeBandL2, Set.mem_ofPred_eq] at hf ⊢
  filter_upwards [hf] with p hp hout
  exact hp fun hmem => hout ⟨ha.trans hmem.1, hmem.2.trans hb⟩


/-- `𝓕^{W,0}_{a,b} ≤ 𝓕^{W,0}_{a',b'}` for `a' ≤ a` and `b ≤ b'` (`sec:setting`). -/
theorem noiseSigma_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) {a b a' b' : EReal} (hab : a < b)
    (hab' : a' < b') (ha : a' ≤ a) (hb : b ≤ b') :
    noiseSigma P W a b hab ≤ noiseSigma P W a' b' hab' := by
  unfold noiseSigma
  refine sup_le (iSup₂_le fun f hf => le_sup_of_le_left ?_) le_sup_right
  exact le_iSup₂ (f := fun g (_ : g ∈ timeBandL2 a' b' hab') =>
    MeasurableSpace.comap (W g) inferInstance) f (timeBandL2_mono hab hab' ha hb hf)


/-- Each generator `W f`, `f ∈ L_{a,b}`, is `𝓕^{W,0}_{a,b}`-measurable (`sec:setting`). -/
theorem measurable_noiseSigma_of_mem_timeBandL2 {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (a b : EReal)
    (hab : a < b) (f : Lp ℝ 2 (volume : Measure (ℝ × ℝ))) (hf : f ∈ timeBandL2 a b hab) :
    Measurable[noiseSigma P W a b hab] (W f) := by
  rw [measurable_iff_comap_le]
  unfold noiseSigma
  exact le_sup_of_le_left (le_iSup₂ (f := fun g (_ : g ∈ timeBandL2 a b hab) =>
    MeasurableSpace.comap (W g) inferInstance) f hf)


/-- The null sets lie in `𝓕^{W,0}_{a,b}`: `𝔑 ≤ 𝓕^{W,0}_{a,b}` (`sec:setting`). -/
theorem nullSigmaAlgebra_le_noiseSigma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (a b : EReal) (hab : a < b) :
    nullSigmaAlgebra P ≤ noiseSigma P W a b hab := by
  unfold noiseSigma
  exact le_sup_right


/-- `𝓕^{W,0}_{a,b}` is a sub-σ-algebra of `𝓕` when every `W f` is measurable (`sec:setting`). -/
theorem noiseSigma_le {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : ∀ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)), Measurable (W f)) (a b : EReal)
    (hab : a < b) : noiseSigma P W a b hab ≤ mΩ := by
  unfold noiseSigma nullSigmaAlgebra
  exact sup_le (iSup₂_le fun f _ => (hW f).comap_le)
    (MeasurableSpace.generateFrom_le fun A hA => hA.1)


/-- `𝓕^W_{s,t} ≤ 𝓕^{W,0}_{a,b}` for every `a < s ≤ t < b` (`sec:setting`). -/
theorem noiseFiltration_le_noiseSigma {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (s t : ℝ) (hst : s ≤ t) (a b : EReal)
    (has : a < (s : EReal)) (htb : (t : EReal) < b) :
    noiseFiltration P W s t hst ≤
      noiseSigma P W a b (has.trans ((EReal.coe_le_coe_iff.2 hst).trans_lt htb)) := by
  intro A hA
  unfold noiseFiltration at hA
  simp only [MeasurableSpace.measurableSet_iInf] at hA
  exact hA a b has htb


/-- Clause (iii) of compatibility for `𝓕^W`: `𝓕^{W,0}_{s,t} ≤ 𝓕^W_{s,t}` for `s < t` (`sec:setting`). -/
theorem noiseSigma_le_noiseFiltration {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (s t : ℝ) (hst : s < t) :
    noiseSigma P W (s : EReal) (t : EReal) (EReal.coe_lt_coe_iff.2 hst) ≤
      noiseFiltration P W s t hst.le := by
  intro A hA
  unfold noiseFiltration
  simp only [MeasurableSpace.measurableSet_iInf]
  intro a b has htb
  exact noiseSigma_mono P W _ _ has.le htb.le A hA


/-- `𝓕^W_{s,t}` is a sub-σ-algebra of `𝓕` when every `W f` is measurable (`sec:setting`). -/
theorem noiseFiltration_le {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : ∀ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)), Measurable (W f)) (s t : ℝ)
    (hst : s ≤ t) : noiseFiltration P W s t hst ≤ mΩ :=
  (noiseFiltration_le_noiseSigma P W s t hst ⊥ ⊤ (EReal.bot_lt_coe s)
    (EReal.coe_lt_top t)).trans (noiseSigma_le P W hW _ _ _)


/-- `𝓕^W_{s,t}` increases in `t` (`sec:setting`). -/
theorem noiseFiltration_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (s t t' : ℝ) (hst : s ≤ t)
    (htt' : t ≤ t') : noiseFiltration P W s t hst ≤ noiseFiltration P W s t' (hst.trans htt') := by
  intro A hA
  unfold noiseFiltration at hA ⊢
  simp only [MeasurableSpace.measurableSet_iInf] at hA ⊢
  intro a b has htb
  exact hA a b has ((EReal.coe_le_coe_iff.2 htt').trans_lt htb)


/-- Adding the null sets `𝔑` to the left σ-algebra keeps independence (`sec:setting`). -/
theorem indep_sup_nullSigmaAlgebra {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (h : Indep m₁ m₂ P) :
    Indep (m₁ ⊔ nullSigmaAlgebra P) m₂ P := by
  -- Every set of `m₁ ⊔ 𝔑` is `P`-a.e. equal to a set of `m₁`.
  have hM : m₁ ⊔ nullSigmaAlgebra P ≤
      { MeasurableSet' := fun A => ∃ B, MeasurableSet[m₁] B ∧ A =ᵐ[P] B
        measurableSet_empty := ⟨∅, @MeasurableSet.empty Ω m₁, Filter.EventuallyEq.rfl⟩
        measurableSet_compl := fun A ⟨B, hB, hAB⟩ => ⟨Bᶜ, hB.compl, hAB.compl⟩
        measurableSet_iUnion := fun A hA =>
          ⟨⋃ i, Classical.choose (hA i),
            MeasurableSet.iUnion fun i => (Classical.choose_spec (hA i)).1,
            Filter.EventuallyEqSet.countable_iUnion fun i =>
              (Classical.choose_spec (hA i)).2⟩ } := by
    refine sup_le (fun A hA => ⟨A, hA, Filter.EventuallyEq.rfl⟩) ?_
    unfold nullSigmaAlgebra
    exact MeasurableSpace.generateFrom_le fun A hA =>
      ⟨∅, @MeasurableSet.empty Ω m₁, ae_eq_empty.2 hA.2⟩
  rw [Indep_iff] at h ⊢
  intro A C hA hC
  obtain ⟨B, hB, hAB⟩ : ∃ B, MeasurableSet[m₁] B ∧ A =ᵐ[P] B := hM A hA
  rw [measure_congr (hAB.inter (Filter.EventuallyEq.refl _ C)), measure_congr hAB]
  exact h B C hB hC


/-- Adding the null sets `𝔑` to the right σ-algebra keeps independence (`sec:setting`). -/
theorem indep_sup_nullSigmaAlgebra_right {Ω : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) (h : Indep m₁ m₂ P) :
    Indep m₁ (m₂ ⊔ nullSigmaAlgebra P) P :=
  (indep_sup_nullSigmaAlgebra (mΩ := mΩ) P h.symm).symm


/-- Absorption by `𝔑`: if `m ⊇ 𝔑`, `U` is `m`-measurable and the `𝓕`-measurable `V` equals `U`
almost everywhere, then `V` is `m`-measurable (`sec:setting`). -/
theorem measurable_of_ae_eq_of_nullSigmaAlgebra_le {Ω β : Type*} [MeasurableSpace β]
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (hm : nullSigmaAlgebra P ≤ m) {U V : Ω → β} (hU : Measurable[m] U) (hV : Measurable V)
    (hUV : V =ᵐ[P] U) : Measurable[m] V := by
  intro B hB
  set N := toMeasurable P {ω | ¬ V ω = U ω} with hNdef
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : P N = 0 := by
    rw [hNdef, measure_toMeasurable]
    exact ae_iff.1 hUV
  have hnull : ∀ A, MeasurableSet A → A ⊆ N → MeasurableSet[m] A := by
    intro A hA hAN
    apply hm
    unfold nullSigmaAlgebra
    exact MeasurableSpace.measurableSet_generateFrom ⟨hA, measure_mono_null hAN hN0⟩
  have hsplit : V ⁻¹' B = (U ⁻¹' B ∩ Nᶜ) ∪ (V ⁻¹' B ∩ N) := by
    ext ω
    by_cases hω : ω ∈ N
    · simp [hω]
    · have hVU : V ω = U ω := by
        by_contra hne
        exact hω (subset_toMeasurable P _ hne)
      simp [hω, hVU]
  rw [hsplit]
  exact ((hU hB).inter (hnull N hNm le_rfl).compl).union
    (hnull _ ((hV hB).inter hNm) Set.inter_subset_right)


end GreensCDRP

end
