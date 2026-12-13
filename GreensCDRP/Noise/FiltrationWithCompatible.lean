module

public import GreensCDRP.Frozen.Assumptions.NoiseCompatible
public import GreensCDRP.Frozen.Assumptions.NoiseFiltrationWith
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Independence.Basic
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.Noise.BandIndep
import GreensCDRP.Noise.FutureApprox
import GreensCDRP.Noise.IndepSup

/-!
# Compatibility with a random initial datum

The enlarged filtration is compatible with white noise under the joint independence condition E6
(`app:mild`).
-/

public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory

universe u v

/-- Splitting: `𝓕^{W,0}_{-∞,b} ≤ 𝓕^{W,0}_{-∞,s} ∨ 𝓕^{W,0}_{s,b}` for `s < b`, since
`W f = W(f 1_{r ≤ s}) + W(f 1_{r > s})` almost surely and the null sets absorb the difference. -/
private theorem noiseSigma_bot_le_sup {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W) (s b : ℝ)
    (hsb : s < b) :
    noiseSigma P W ⊥ (b : EReal) (EReal.bot_lt_coe b) ≤
      noiseSigma P W ⊥ (s : EReal) (EReal.bot_lt_coe s) ⊔
        noiseSigma P W (s : EReal) (b : EReal) (EReal.coe_lt_coe_iff.2 hsb) := by
  have hNM : nullSigmaAlgebra P ≤ noiseSigma P W ⊥ (s : EReal) (EReal.bot_lt_coe s) ⊔
      noiseSigma P W (s : EReal) (b : EReal) (EReal.coe_lt_coe_iff.2 hsb) :=
    (nullSigmaAlgebra_le_noiseSigma P W _ _ _).trans le_sup_left
  have hS : MeasurableSet {p : ℝ × ℝ | p.1 ≤ s} :=
    measurableSet_le measurable_fst measurable_const
  have hsplit : ∀ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
      f ∈ timeBandL2 ⊥ (b : EReal) (EReal.bot_lt_coe b) →
      ∃ f₁ f₂ : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        f₁ ∈ timeBandL2 ⊥ (s : EReal) (EReal.bot_lt_coe s) ∧
        f₂ ∈ timeBandL2 (s : EReal) (b : EReal) (EReal.coe_lt_coe_iff.2 hsb) ∧
        f = (1 : ℝ) • f₁ + (1 : ℝ) • f₂ := by
    intro f hf
    have hm₁ := (Lp.memLp f).indicator hS
    have hm₂ := (Lp.memLp f).indicator hS.compl
    obtain ⟨f₁, hf₁⟩ : ∃ g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        (g : ℝ × ℝ → ℝ) =ᵐ[volume] {p : ℝ × ℝ | p.1 ≤ s}.indicator (f : ℝ × ℝ → ℝ) :=
      ⟨hm₁.toLp _, hm₁.coeFn_toLp⟩
    obtain ⟨f₂, hf₂⟩ : ∃ g : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        (g : ℝ × ℝ → ℝ) =ᵐ[volume] {p : ℝ × ℝ | p.1 ≤ s}ᶜ.indicator (f : ℝ × ℝ → ℝ) :=
      ⟨hm₂.toLp _, hm₂.coeFn_toLp⟩
    refine ⟨f₁, f₂, ?_, ?_, ?_⟩
    · simp only [timeBandL2, Set.mem_ofPred_eq]
      filter_upwards [hf₁] with p hp hout
      rw [hp]
      refine Set.indicator_of_notMem (fun hps => hout ⟨bot_le, ?_⟩) _
      exact EReal.coe_le_coe_iff.2 hps
    · simp only [timeBandL2, Set.mem_ofPred_eq] at hf ⊢
      filter_upwards [hf₂, hf] with p hp hfp hout
      rw [hp]
      by_cases hps : p.1 ≤ s
      · exact Set.indicator_of_notMem (fun h => (h : p ∉ {p : ℝ × ℝ | p.1 ≤ s}) hps) _
      · rw [Set.indicator_of_mem hps]
        exact hfp fun hmem => hout ⟨EReal.coe_le_coe_iff.2 (le_of_not_ge hps), hmem.2⟩
    · apply Lp.ext
      filter_upwards [Lp.coeFn_add ((1 : ℝ) • f₁) ((1 : ℝ) • f₂), Lp.coeFn_smul (1 : ℝ) f₁,
        Lp.coeFn_smul (1 : ℝ) f₂, hf₁, hf₂] with p ha hs1 hs2 hp1 hp2
      rw [ha, Pi.add_apply, hs1, hs2, Pi.smul_apply, Pi.smul_apply, hp1, hp2, one_smul,
        one_smul, Set.indicator_self_add_compl_apply]
  unfold noiseSigma
  refine sup_le (iSup₂_le fun f hf => ?_) hNM
  rw [← measurable_iff_comap_le]
  obtain ⟨f₁, f₂, h₁, h₂, hsum⟩ := hsplit f hf
  have hae : W f =ᵐ[P] fun ω => W f₁ ω + W f₂ ω := by
    filter_upwards [hW.2.2.2.1 1 1 f₁ f₂] with ω hω
    rw [hsum, hω, one_mul, one_mul]
  have hU : Measurable[noiseSigma P W ⊥ (s : EReal) (EReal.bot_lt_coe s) ⊔
      noiseSigma P W (s : EReal) (b : EReal) (EReal.coe_lt_coe_iff.2 hsb)]
      fun ω => W f₁ ω + W f₂ ω :=
    Measurable.add
      ((measurable_noiseSigma_of_mem_timeBandL2 P W _ _ _ f₁ h₁).mono le_sup_left le_rfl)
      ((measurable_noiseSigma_of_mem_timeBandL2 P W _ _ _ f₂ h₂).mono le_sup_right le_rfl)
  exact measurable_of_ae_eq_of_nullSigmaAlgebra_le P hNM hU (hW.1 f) hae

/-- For a white noise `W` on a probability space, a measurable `X : Ω → E` and `s ∈ ℝ` such
that `σ(X) ∨ 𝓕^{W,0}_{-∞,s}` is independent of `𝓕^{W,0}_{s,∞}` (E6), the filtration
`(𝓕^{W,X}_{s,t})_{t ≥ s}` is compatible with `W` from `s` (`app:mild`, E6). -/
theorem isNoiseCompatible_noiseFiltrationWith_of_indep :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ (E : Type v) [MeasurableSpace E] (X : Ω → E) (s : ℝ), Measurable X →
      Indep (MeasurableSpace.comap X inferInstance ⊔
          noiseSigma P W ⊥ (s : EReal) (EReal.bot_lt_coe s))
        (noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s)) P →
      IsNoiseCompatible P W s (noiseFiltrationWith P W X s) := by
  intro Ω mΩ P _ W hW E _ X s hX hE6
  -- (i) sub-σ-algebras of `𝓕`.
  have hle : ∀ (t : ℝ) (ht : s ≤ t), noiseFiltrationWith P W X s t ht ≤ mΩ := by
    intro t ht A hA
    unfold noiseFiltrationWith at hA
    simp only [MeasurableSpace.measurableSet_iInf] at hA
    exact (sup_le (noiseSigma_le P W hW.1 _ _ _) hX.comap_le) A
      (hA ⊥ ⊤ (EReal.bot_lt_coe s) (EReal.coe_lt_top t))
  -- `𝓕^{W,X}_{s,t} ≤ 𝓕^{W,0}_{-∞,b} ∨ σ(X)` for `b > t`.
  have hproj : ∀ (t : ℝ) (ht : s ≤ t) (b : ℝ), t < b →
      noiseFiltrationWith P W X s t ht ≤
        noiseSigma P W ⊥ (b : EReal) (EReal.bot_lt_coe b) ⊔
          MeasurableSpace.comap X inferInstance := by
    intro t ht b htb A hA
    unfold noiseFiltrationWith at hA
    simp only [MeasurableSpace.measurableSet_iInf] at hA
    exact hA ⊥ b (EReal.bot_lt_coe s) (EReal.coe_lt_coe_iff.2 htb)
  refine ⟨hle, ?_, ?_, ?_⟩
  · -- (ii) monotone.
    intro t t' ht htt' A hA
    unfold noiseFiltrationWith at hA ⊢
    simp only [MeasurableSpace.measurableSet_iInf] at hA ⊢
    intro a b has htb
    exact hA a b has ((EReal.coe_le_coe_iff.2 htt').trans_lt htb)
  · -- (iii) the noise in `[s, t]`.
    intro t hst A hA
    unfold noiseFiltrationWith
    simp only [MeasurableSpace.measurableSet_iInf]
    intro a b has htb
    exact (le_sup_left : noiseSigma P W a b _ ≤ _) A
      (noiseSigma_mono P W _ _ has.le htb.le A hA)
  · -- (iv) independence of the noise after `t`, through `b n = t + 1/(n+1) ↓ t`.
    intro t ht
    have hb : ∀ n : ℕ, t < t + 1 / ((n : ℝ) + 1) := fun n => by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hind : ∀ n : ℕ, Indep
        (noiseSigma P W ((t + 1 / ((n : ℝ) + 1) : ℝ) : EReal) ⊤
          (EReal.coe_lt_top (t + 1 / ((n : ℝ) + 1))))
        (noiseFiltrationWith P W X s t ht) P := by
      intro n
      have hsb : s < t + 1 / ((n : ℝ) + 1) := ht.trans_lt (hb n)
      have hA : MeasurableSpace.comap X inferInstance ⊔
          noiseSigma P W ⊥ (s : EReal) (EReal.bot_lt_coe s) ≤ mΩ :=
        sup_le hX.comap_le (noiseSigma_le P W hW.1 _ _ _)
      have h₁₂₃ : Indep (MeasurableSpace.comap X inferInstance ⊔
            noiseSigma P W ⊥ (s : EReal) (EReal.bot_lt_coe s))
          (noiseSigma P W (s : EReal) ((t + 1 / ((n : ℝ) + 1) : ℝ) : EReal)
              (EReal.coe_lt_coe_iff.2 hsb) ⊔
            noiseSigma P W ((t + 1 / ((n : ℝ) + 1) : ℝ) : EReal) ⊤
              (EReal.coe_lt_top (t + 1 / ((n : ℝ) + 1)))) P :=
        indep_of_indep_of_le_right hE6
          (sup_le (noiseSigma_mono P W _ _ le_rfl le_top)
            (noiseSigma_mono P W _ _ (EReal.coe_le_coe_iff.2 hsb.le) le_rfl))
      have hjoin := indep_sup_of_indep_sup_of_indep P hA (noiseSigma_le P W hW.1 _ _ _)
        (noiseSigma_le P W hW.1 _ _ _) h₁₂₃
        (indep_noiseSigma_noiseSigma_top P W hW (s : EReal) (t + 1 / ((n : ℝ) + 1))
          (EReal.coe_lt_coe_iff.2 hsb))
      have hsub : noiseFiltrationWith P W X s t ht ≤
          (MeasurableSpace.comap X inferInstance ⊔
            noiseSigma P W ⊥ (s : EReal) (EReal.bot_lt_coe s)) ⊔
          noiseSigma P W (s : EReal) ((t + 1 / ((n : ℝ) + 1) : ℝ) : EReal)
            (EReal.coe_lt_coe_iff.2 hsb) := by
        refine (hproj t ht _ (hb n)).trans (sup_le ?_ (le_sup_left.trans le_sup_left))
        refine (noiseSigma_bot_le_sup P W hW s _ hsb).trans (sup_le ?_ le_sup_right)
        exact le_sup_right.trans le_sup_left
      exact (indep_of_indep_of_le_left hjoin hsub).symm
    have hmono : Monotone fun n : ℕ =>
        noiseSigma P W ((t + 1 / ((n : ℝ) + 1) : ℝ) : EReal) ⊤
          (EReal.coe_lt_top (t + 1 / ((n : ℝ) + 1))) := by
      intro n n' hnn'
      refine noiseSigma_mono P W _ _ (EReal.coe_le_coe_iff.2 ?_) le_rfl
      have hcast : (n : ℝ) ≤ n' := Nat.cast_le.2 hnn'
      have h1 : 1 / ((n' : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hsup := indep_iSup_of_directed_le hind (fun n => noiseSigma_le P W hW.1 _ _ _)
      (hle t ht) hmono.directed_le
    exact (indep_of_indep_of_le_left hsup (noiseSigma_le_iSup_noiseSigma P W hW t)).symm

end GreensCDRP

end
