module

public import GreensCDRP.Frozen.Assumptions.TimeSpaceInverseTemperatureHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.TimeSpaceTripleGapBox
public import GreensCDRP.Frozen.Assumptions.Superposition
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

public section
namespace GreensCDRP
open MeasureTheory Filter Topology
open scoped ENNReal

private theorem holderSTXB_readout {α γ η : ℝ} {Γ : Set ((ℝ × ℝ × ℝ) × ℝ)} {f : ↥Γ → ℝ}
    (hfin : timeSpaceInverseTemperatureHolderSeminorm α γ η Γ f < ∞) (p q : ↥Γ) (hpq : p ≠ q)
    (hD : 0 < |q.1.1.2.1 - p.1.1.2.1| ^ α + |q.1.1.1 - p.1.1.1| ^ α +
      |q.1.1.2.2 - p.1.1.2.2| ^ γ + |q.1.2 - p.1.2| ^ η) :
    |f p - f q| ≤ (timeSpaceInverseTemperatureHolderSeminorm α γ η Γ f).toReal *
      (|q.1.1.2.1 - p.1.1.2.1| ^ α + |q.1.1.1 - p.1.1.1| ^ α +
        |q.1.1.2.2 - p.1.1.2.2| ^ γ + |q.1.2 - p.1.2| ^ η) := by
  have h : ENNReal.ofReal (|f p - f q| /
      (|q.1.1.2.1 - p.1.1.2.1| ^ α + |q.1.1.1 - p.1.1.1| ^ α +
        |q.1.1.2.2 - p.1.1.2.2| ^ γ + |q.1.2 - p.1.2| ^ η)) ≤ timeSpaceInverseTemperatureHolderSeminorm α γ η Γ f := by
    unfold timeSpaceInverseTemperatureHolderSeminorm
    exact le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le hpq le_rfl))
  rw [ENNReal.ofReal_le_iff_le_toReal hfin.ne, div_le_iff₀ hD] at h
  exact h

/-- Deterministic core: finite H-56 seminorms of the forward superposition on every gap box
(the form of IC4 (b)) give continuity of `(t, x) ↦ Z_β(t,x | s;μ)` on `(s, ∞) × ℝ`, for every
real extension `V` of the superposition. -/
theorem continuousOn_superposition_of_holder (z : C(↥timeOrderedQuadruples × ℝ, ℝ)) (μ : Measure ℝ)
    (hH : ∀ δ B K T : ℝ, 0 < δ → 0 < B → 0 < K → 0 < T →
      ∀ α γ η : ℝ, α ∈ Set.Ioo 0 (1 / 4) → γ ∈ Set.Ioo 0 (1 / 2) → η ∈ Set.Ioo 0 1 →
        timeSpaceInverseTemperatureHolderSeminorm α γ η (timeSpaceTripleGapBox T K δ ×ˢ Set.Icc (-B) B) (fun p =>
          (superposition z p.1.2 p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.1.1 μ).toReal) < ∞)
    (s β : ℝ) (V : ℝ → ℝ → ℝ)
    (hV : ∀ (t : ℝ) (h : s < t) (x : ℝ), V t x = (superposition z β s t x h μ).toReal) :
    ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2) (Set.Ioi s ×ˢ Set.univ) := by
  rw [(isOpen_Ioi.prod isOpen_univ).continuousOn_iff]
  rintro ⟨t₀, x₀⟩ ⟨ht₀, -⟩
  simp only [Set.mem_Ioi] at ht₀
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (t₀ - s) / 2 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = |s| + |t₀| + 1 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = |x₀| + 1 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = |β| + 1 := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; linarith
  have hTpos : 0 < T := by rw [hT]; positivity
  have hKpos : 0 < K := by rw [hK]; positivity
  have hBpos : 0 < B := by rw [hB]; positivity
  have hα : (1 / 8 : ℝ) ∈ Set.Ioo 0 (1 / 4) := by norm_num
  have hγ : (1 / 4 : ℝ) ∈ Set.Ioo 0 (1 / 2) := by norm_num
  have hη : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := by norm_num
  have hfin := hH δ B K T hδpos hBpos hKpos hTpos (1 / 8) (1 / 4) (1 / 2) hα hγ hη
  have hmem : ∀ t x : ℝ, |t - t₀| < δ → |t - t₀| < 1 → |x - x₀| < 1 →
      ((s, t, x), β) ∈ timeSpaceTripleGapBox T K δ ×ˢ Set.Icc (-B) B := by
    intro t x h1 h2 h3
    rw [abs_lt] at h1 h2 h3
    have hs1 := le_abs_self s
    have hs2 := neg_abs_le s
    have ht1 := le_abs_self t₀
    have ht2 := neg_abs_le t₀
    have hx1 := le_abs_self x₀
    have hx2 := neg_abs_le x₀
    have hb1 := le_abs_self β
    have hb2 := neg_abs_le β
    simp only [Set.mem_prod, timeSpaceTripleGapBox, strictTimeOrderedTriples, Set.mem_ofPred_eq,
      Set.mem_Icc]
    refine ⟨⟨?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith
  have hM : 0 ≤ (timeSpaceInverseTemperatureHolderSeminorm (1 / 8) (1 / 4) (1 / 2)
      (timeSpaceTripleGapBox T K δ ×ˢ Set.Icc (-B) B) (fun p =>
        (superposition z p.1.2 p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.1.1 μ).toReal)).toReal :=
    ENNReal.toReal_nonneg
  set M := (timeSpaceInverseTemperatureHolderSeminorm (1 / 8) (1 / 4) (1 / 2)
      (timeSpaceTripleGapBox T K δ ×ˢ Set.Icc (-B) B) (fun p =>
        (superposition z p.1.2 p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.1.1 μ).toReal)).toReal with hMdef
  let g : ℝ × ℝ → ℝ := fun p =>
    M * (|t₀ - p.1| ^ (1 / 8 : ℝ) + |s - s| ^ (1 / 8 : ℝ) + |x₀ - p.2| ^ (1 / 4 : ℝ) +
      |β - β| ^ (1 / 2 : ℝ))
  have hg : Continuous g := by
    refine continuous_const.mul (((?_ : Continuous _).add continuous_const).add ?_ |>.add
      continuous_const)
    · exact (Real.continuous_rpow_const (by norm_num)).comp
        (continuous_abs.comp (continuous_const.sub continuous_fst))
    · exact (Real.continuous_rpow_const (by norm_num)).comp
        (continuous_abs.comp (continuous_const.sub continuous_snd))
  have hg0 : g (t₀, x₀) = 0 := by
    simp only [g, sub_self, abs_zero]
    rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    ring
  have hbound : ∀ᶠ p in 𝓝 (t₀, x₀), dist (V p.1 p.2) (V t₀ x₀) ≤ g p := by
    filter_upwards [Metric.ball_mem_nhds ((t₀, x₀) : ℝ × ℝ) (lt_min hδpos one_pos)] with p hp
    obtain ⟨t, x⟩ := p
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hp
    obtain ⟨h1, h2⟩ := hp
    have h1δ : |t - t₀| < δ := lt_of_lt_of_le h1 (min_le_left _ _)
    have h11 : |t - t₀| < 1 := lt_of_lt_of_le h1 (min_le_right _ _)
    have h21 : |x - x₀| < 1 := lt_of_lt_of_le h2 (min_le_right _ _)
    have hp := hmem t x h1δ h11 h21
    have hq := hmem t₀ x₀ (by simpa using hδpos) (by simp) (by simp)
    have hst : s < t := by
      rw [abs_lt] at h1δ
      linarith
    let F : ↥(timeSpaceTripleGapBox T K δ ×ˢ Set.Icc (-B) B) → ℝ := fun p =>
      (superposition z p.1.2 p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.2.1.1 μ).toReal
    have hVp : V t x = F ⟨((s, t, x), β), hp⟩ := hV t hst x
    have hVq : V t₀ x₀ = F ⟨((s, t₀, x₀), β), hq⟩ := hV t₀ ht₀ x₀
    rw [Real.dist_eq, hVp, hVq]
    by_cases hpq : (⟨((s, t, x), β), hp⟩ : ↥(timeSpaceTripleGapBox T K δ ×ˢ Set.Icc (-B) B)) =
        ⟨((s, t₀, x₀), β), hq⟩
    · rw [hpq, sub_self, abs_zero]
      exact mul_nonneg hM (by positivity)
    · have hD : 0 < |t₀ - t| ^ (1 / 8 : ℝ) + |s - s| ^ (1 / 8 : ℝ) +
          |x₀ - x| ^ (1 / 4 : ℝ) + |β - β| ^ (1 / 2 : ℝ) := by
        have h0 : 0 ≤ |s - s| ^ (1 / 8 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
        have h0' : 0 ≤ |β - β| ^ (1 / 2 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
        have ha : 0 ≤ |t₀ - t| ^ (1 / 8 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
        have hc : 0 ≤ |x₀ - x| ^ (1 / 4 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
        by_cases htt : t = t₀
        · have hxx : x ≠ x₀ := by
            intro hxx
            apply hpq
            apply Subtype.ext
            simp only [htt, hxx]
          have : 0 < |x₀ - x| ^ (1 / 4 : ℝ) :=
            Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 (Ne.symm hxx))) _
          linarith
        · have : 0 < |t₀ - t| ^ (1 / 8 : ℝ) :=
            Real.rpow_pos_of_pos (abs_pos.2 (sub_ne_zero.2 (Ne.symm htt))) _
          linarith
      exact holderSTXB_readout hfin _ _ hpq hD
  have hlim : Tendsto (fun p : ℝ × ℝ => dist (V p.1 p.2) (V t₀ x₀)) (𝓝 (t₀, x₀)) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) hbound ?_
    rw [← hg0]
    exact hg.tendsto _
  exact tendsto_iff_dist_tendsto_zero.2 hlim


end GreensCDRP
end
