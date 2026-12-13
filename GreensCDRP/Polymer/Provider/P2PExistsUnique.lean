module

public import GreensCDRP.Polymer.GridProjectiveFamily
public import GreensCDRP.Polymer.Provider.P2PFiniteDimIncrementMoment
public import GreensCDRP.PathLaw.IntervalRealization
public import GreensCDRP.Polymer.InteriorEvaluationExt
public import GreensCDRP.Polymer.Provider.P2PExistsUniqueAux
public import GreensCDRP.Chaos.Positivity.Positive
public import GreensCDRP.InitialConditions.Provider.ChapmanKolmogorov

/-!
# CDRP point-to-point polymer existence

The construction in `prop:polyexist(i)` uses the projective finite laws and
`eq:Q2pt` with a fixed positive duration (E5).
-/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- `prop:polyexist(i)`. On one event, every endpoint pair and temperature has a
unique interior-characterized polymer law. -/
theorem existsUnique_p2pPolymer_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s y t x β : ℝ) (h : s < t),
      ∃! Q : PathLaw s t,
        IsP2PPolymer (Z ω) β s y t x h Q := by
  -- Intersect the simultaneous positivity, composition, and increment events first.
  filter_upwards [isRnField_ae_positive Ω P W hW Z hZ,
    Provider.greenFunction_chapman_kolmogorov Ω P W hW Z hZ,
    p2pFiniteDim_increment_moment_le_ae_provider Ω P W hW Z hZ] with ω hpos hCK hincr
  intro s y t x β h
  have hp : ∀ (a b c d : ℝ) (hac : a < c),
      0 < normalizedGreen (Z ω) β a b c d hac.le :=
    fun a b c d hac => hpos a b c d β hac.le
  have hck : ∀ (a b r c d : ℝ) (har : a < r) (hrc : r < c),
      let g := fun q => greenFunction (Z ω) β r q c d hrc *
        greenFunction (Z ω) β a b r q har
      Integrable g volume ∧ greenFunction (Z ω) β a b c d (har.trans hrc) = ∫ q, g q :=
    fun a b r c d har hrc => hCK a b c d β r har hrc
  -- Chapman–Kolmogorov supplies the projective probabilities on the closed interval.
  obtain ⟨L, hprob, hproj, hgrid⟩ :=
    exists_p2p_projectiveFamily (Z ω) β s y t x h hp hck
  let : ∀ F, IsProbabilityMeasure (L F) := hprob
  let T := |s| + |t| + 2
  let B := |β| + 2
  have hT : 1 < T := by dsimp [T]; linarith only [abs_nonneg s, abs_nonneg t]
  have hB : 1 < B := by dsimp [B]; linarith only [abs_nonneg β]
  have hsT : s ∈ Icc (-T) T := by
    constructor <;> dsimp [T] <;> linarith only [le_abs_self s, neg_abs_le s, abs_nonneg t]
  have htT : t ∈ Icc (-T) T := by
    constructor <;> dsimp [T] <;> linarith only [le_abs_self t, neg_abs_le t, abs_nonneg s]
  have hβB : β ∈ Icc (-B) B := by
    constructor <;> dsimp [B] <;> linarith only [le_abs_self β, neg_abs_le β]
  -- Fix the duration before the moment constant, and choose γ = 6 for the paper’s KC theorem.
  obtain ⟨C, hC, hmoment⟩ := hincr T B 6 (t - s) hT hB (by norm_num) (sub_pos.mpr h)
  let A := C * (1 + |x| ^ (16 + (6 : ℝ)) + |y| ^ (16 + (6 : ℝ)))
  have hA : 0 ≤ A := mul_nonneg hC.le (by positivity)
  have hpairs := p2p_projective_pair_moment_le h (Z ω) β y x hp L hproj hgrid 6 A
    (by norm_num) (by
      intro k τ hτ hl hr
      obtain ⟨hden, hstep, hbound⟩ := hmoment k τ hτ
        (by rw [hl]; exact hsT) (by rw [hr]; exact htT)
        (by rw [hl, hr]) y x β hβB
      refine ⟨hden, hstep, ?_⟩
      intro i j hij
      obtain ⟨hint, hbound⟩ := hbound i j hij
      refine ⟨hint, ?_⟩
      exact hbound.trans_eq (mul_right_comm C _ _))
  -- The paper’s KC theorem realizes the sixth-moment projective laws continuously.
  obtain ⟨Q, hQ⟩ := exists_interval_continuousPathLaw h ℝ L hproj A hA (by
    intro u v
    simpa only [show (6 : ℝ) / 2 = 3 by norm_num] using hpairs u v)
  have hpoly : IsP2PPolymer (Z ω) β s y t x h Q :=
    isP2PPolymer_of_projective_marginals h (Z ω) β y x hp L hgrid Q hQ
  -- The interior characterization determines the continuous law uniquely.
  exact ⟨Q, hpoly, fun R hR =>
    eq_of_isP2PPolymer_provider (Z ω) β s y t x h R Q hR hpoly⟩

end GreensCDRP

end
