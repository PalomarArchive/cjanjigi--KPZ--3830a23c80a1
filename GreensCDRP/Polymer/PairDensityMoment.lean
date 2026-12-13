module

public import GreensCDRP.Polymer.GridProjection
public import GreensCDRP.Polymer.Provider.P2PFiniteDimRNBounds
public import GreensCDRP.Polymer.BridgeWeightMoment
public import GreensCDRP.Polymer.PairDensityMomentAux
public import GreensCDRP.Polymer.HeatGridConvolution
public import GreensCDRP.InitialConditions.Provider.ChapmanKolmogorov
public import GreensCDRP.Chaos.Positivity.Positive

/-! The pair comparison in the proof of `eq:Q2pt`. -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- Pair observables satisfy the uniform comparison with the heat-grid second
moment used in `eq:Q2pt`. -/
theorem p2p_pair_lintegral_le (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ T B : ℝ, 1 < T → 1 < B → ∃ C : ℝ, 0 < C ∧
      ∀ {k : ℕ} (τ : Fin (k + 2) → ℝ) (hτ : StrictMono τ),
        τ 0 ∈ Icc (-T) T → τ (Fin.last (k + 1)) ∈ Icc (-T) T →
        ∀ y x β : ℝ, β ∈ Icc (-B) B → ∃ hden hstep,
          ∀ i j : Fin (k + 2), i < j → ∀ f : ℝ × ℝ → ℝ≥0∞, Measurable f →
          let H := fun w : Fin k → ℝ => f ((Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) i, (Fin.cons y (Fin.snoc w x) : Fin (k + 2) → ℝ) j)
          (∫⁻ w, H w ∂(p2pFiniteDimLaw (Z ω) β y x τ hτ hden hstep)) ≤
            ENNReal.ofReal (C * (1 + |x| ^ (16 : ℝ) + |y| ^ (16 : ℝ))) *
              (∫⁻ w, H w ^ (2 : ℕ) ∂(p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w i; simp))) ^ (1 / 2 : ℝ) := by
  -- Work on the simultaneous positivity, convolution, and RN-bound event.
  filter_upwards [isRnField_ae_positive Ω P W hW Z hZ,
    Provider.greenFunction_chapman_kolmogorov Ω P W hW Z hZ,
    GreensCDRP.p2pFiniteDim_rnDeriv_bounds_ae_provider Ω P W hW Z hZ] with ω hpos hCK hRN
  intro T B hT hB
  choose Cr hCr hRb using hRN T B hT hB
  let c := max (Cr 0) (max (Cr 1) (Cr 2))
  have hc : 0 < c := (hCr 0).trans_le (le_max_left _ _)
  have hcr (m : ℕ) (hm : m ≤ 2) : Cr m ≤ c := by
    interval_cases m
    · exact le_max_left _ _
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨D, hD, hmoment⟩ := GreensCDRP.bridge_weight_eighth_moment (2 * T)
    (mul_pos (by norm_num) (lt_trans (by norm_num) hT))
  refine ⟨c * (D + 1), mul_pos hc (by positivity), ?_⟩
  intro k τ hτ hτ0 hτlast y x β hβ
  let hp : ∀ (s y t x : ℝ) (h : s < t), 0 < normalizedGreen (Z ω) β s y t x h.le :=
    fun s y t x h => hpos s y t x β h.le
  have hCKβ : ∀ (s y r t x : ℝ) (hsr : s < r) (hrt : r < t),
      let g := fun a => greenFunction (Z ω) β r a t x hrt *
        greenFunction (Z ω) β s y r a hsr
      Integrable g volume ∧ greenFunction (Z ω) β s y t x (hsr.trans hrt) = ∫ a, g a :=
    fun s y r t x hsr hrt => hCK s y t x β r hsr hrt
  let hpBB : ∀ (s y t x : ℝ) (h : s < t),
      0 < normalizedGreen (1 : NormalizedGreenFunction) 0 s y t x h.le := by
    intro s y t x h; simp [normalizedGreen]
  refine ⟨hp _ _ _ _ (hτ (Fin.castSucc_lt_last 0)),
    fun w q => hp _ _ _ _ (hτ Fin.castSucc_lt_succ), ?_⟩
  intro i j hij f hf
  dsimp only
  -- Retain just the observations and endpoints before choosing the RN constant.
  obtain ⟨m, hm, ι, he0, helast, a, b, ha, hb, hcover⟩ := exists_pair_subgrid i j hij
  let σ := τ ∘ ι
  have hσ : StrictMono σ := hτ.comp ι.strictMono
  have hσ0 : σ 0 ∈ Icc (-T) T := by simpa only [σ, Function.comp_apply, he0] using hτ0
  have hσlast : σ (Fin.last (m + 1)) ∈ Icc (-T) T := by
    simpa only [σ, Function.comp_apply, helast] using hτlast
  obtain ⟨hden, hstep, hac, hrb⟩ := hRb m σ hσ hσ0 hσlast y x β hβ
  let Q := p2pFiniteDimLaw (Z ω) β y x σ hσ hden hstep
  let BB := p2pFiniteDimLaw 1 0 y x σ hσ (by simp) (by intro w q; simp)
  let Qbig := p2pFiniteDimLaw (Z ω) β y x τ hτ
    (hp _ _ _ _ (hτ (Fin.castSucc_lt_last 0)))
    (fun w q => hp _ _ _ _ (hτ Fin.castSucc_lt_succ))
  let BBbig := p2pFiniteDimLaw 1 0 y x τ hτ (by simp) (by intro w q; simp)
  have hprojQ := (GreensCDRP.fullGrid_map_subgrid (m := m) (Z ω) β y x hp hCKβ τ hτ).2 ι he0 helast
  have hprojBB := (GreensCDRP.fullGrid_map_subgrid (m := m) 1 0 y x hpBB
    heat_chapmanKolmogorov τ hτ).2 ι he0 helast
  have hpairQ := pair_lintegral_eq_of_fullGrid_map Qbig Q y x ι i j a b ha hb hprojQ f hf
  have hpairBB := pair_lintegral_eq_of_fullGrid_map BBbig BB y x ι i j a b ha hb hprojBB
    (fun p => f p ^ (2 : ℕ)) (hf.pow_const 2)
  rw [hpairQ, hpairBB]
  let H := fun w : Fin m → ℝ => f ((Fin.cons y (Fin.snoc w x) : Fin (m + 2) → ℝ) a,
    (Fin.cons y (Fin.snoc w x) : Fin (m + 2) → ℝ) b)
  let V := fun w : Fin m → ℝ => 1 + |x|^4 + |y|^4 +
    |(Fin.cons y (Fin.snoc w x) : Fin (m + 2) → ℝ) a|^4 +
    |(Fin.cons y (Fin.snoc w x) : Fin (m + 2) → ℝ) b|^4
  have hH : Measurable H := hf.comp (show Measurable (fun w : Fin m → ℝ =>
    ((Fin.cons y (Fin.snoc w x) : Fin (m + 2) → ℝ) a,
      (Fin.cons y (Fin.snoc w x) : Fin (m + 2) → ℝ) b)) from
    (show Continuous _ by fun_prop).measurable)
  have hV : Measurable V := (show Continuous V by dsimp only [V]; fun_prop).measurable
  have hV0 : ∀ w, 0 ≤ V w := by intro w; dsimp [V]; positivity
  have hQprob : IsProbabilityMeasure Q :=
    (GreensCDRP.fullGrid_map_subgrid (m := 0) (Z ω) β y x hp hCKβ σ hσ).1
  have hBBprob : IsProbabilityMeasure BB :=
    (GreensCDRP.fullGrid_map_subgrid (m := 0) 1 0 y x hpBB heat_chapmanKolmogorov σ hσ).1
  let _ : IsProbabilityMeasure Q := hQprob
  let _ : IsProbabilityMeasure BB := hBBprob
  let _ : Q.HaveLebesgueDecomposition BB :=
    Measure.haveLebesgueDecomposition_of_finiteMeasure
  -- The small-grid density is bounded by the fourth power of the pair weight.
  have hrle : ∀ᵐ w ∂BB, Q.rnDeriv BB w ≤ ENNReal.ofReal (c * V w ^ 4) := by
    filter_upwards [hrb] with w hw
    rw [← ENNReal.ofReal_toReal (ne_of_lt hw.2.2.1)]
    apply ENNReal.ofReal_le_ofReal
    exact hw.2.2.2.2.trans (mul_le_mul (hcr m hm)
      (pair_grid_weight_le hm y x w a b hcover) (by positivity) hc.le)
  have hmass : (∫⁻ w, ENNReal.ofReal (V w ^ 8) ∂BB) ≤
      ENNReal.ofReal (D * (1 + |x| ^ (32 : ℝ) + |y| ^ (32 : ℝ))) :=
    hmoment σ hσ y x a b (by linarith only [hσ0.1, hσlast.2])
  have hcs := pair_weight_cauchySchwarz BB H V hH hV hV0 D x y hD hmass
  -- Change measure, apply Cauchy–Schwarz, and collect the uniform constants.
  calc
    (∫⁻ w, H w ∂Q) = ∫⁻ w, Q.rnDeriv BB w * H w ∂BB :=
      (lintegral_rnDeriv_mul (μ := Q) (ν := BB) hac hH.aemeasurable).symm
    _ ≤ ∫⁻ w, ENNReal.ofReal c * (ENNReal.ofReal (V w ^ 4) * H w) ∂BB := by
      apply lintegral_mono_ae
      filter_upwards [hrle] with w hw
      simpa only [ENNReal.ofReal_mul hc.le, mul_assoc] using
        mul_le_mul' hw (le_refl (H w))
    _ = ENNReal.ofReal c * ∫⁻ w, ENNReal.ofReal (V w ^ 4) * H w ∂BB :=
      lintegral_const_mul _ ((ENNReal.measurable_ofReal.comp (hV.pow_const 4)).mul hH)
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal ((D + 1) *
        (1 + |x| ^ (16 : ℝ) + |y| ^ (16 : ℝ))) *
        (∫⁻ w, H w ^ (2 : ℕ) ∂BB) ^ (1 / 2 : ℝ)) := mul_le_mul' le_rfl hcs
    _ = ENNReal.ofReal (c * (D + 1) * (1 + |x| ^ (16 : ℝ) + |y| ^ (16 : ℝ))) *
        (∫⁻ w, H w ^ (2 : ℕ) ∂BB) ^ (1 / 2 : ℝ) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_assoc]

end GreensCDRP
