module

public import KPZErgodicity.Main.Busemann.GreenRealLimit
public import KPZErgodicity.Main.Shape.GreenShortGapRatio

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace KPZErgodicity

/-- The CDRP short-gap quotient is uniformly continuous in the terminal time,
independently of the starting position. This combines
`green_short_gap_ratio_eventually_small` with compact continuity
(`cor:what->w`, `eq:buslimhat`). -/
theorem green_short_gap_ratio_uniform_time
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (d t e y : ℝ) (hdt : d < t) (hte : t < e), e - d < 1 →
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (u t' : ℝ) (hdt' : d < t'), |t' - t| < δ →
          |GreensCDRP.greenFunction (Z ω) 1 d u t' y hdt' /
              GreensCDRP.greenFunction (Z ω) 1 d u e 0 (by linarith) -
            GreensCDRP.greenFunction (Z ω) 1 d u t y hdt /
              GreensCDRP.greenFunction (Z ω) 1 d u e 0 (by linarith)| < ε := by
  filter_upwards [green_short_gap_ratio_eventually_small P W hW Z hZ,
    green_short_gap_log_eventually_lt P W hW Z hZ] with ω htail hpos
  obtain ⟨hz, _⟩ := hpos
  intro d t e y hdt hte hgap ε hε
  have hde : d < e := hdt.trans hte
  -- The short-gap estimate controls both terms outside one compact interval.
  obtain ⟨δ₀, R, hδ₀, hR⟩ := htail d t e y hdt hte hgap (ε / 2) (by positivity)
  let B := max R 1
  let a := (t - d) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  let K : Set (ℝ × ℝ) := Set.Icc (-B) B ×ˢ Set.Icc (t - a) (t + a)
  let F : ℝ × ℝ → ℝ := fun p =>
    (GreensCDRP.heat (max (d + a / 2) p.2 - d) (y - p.1) *
      Z ω (⟨(d, p.1, max (d + a / 2) p.2, y), by change d ≤ max (d + a / 2) p.2; have := le_max_left (d + a / 2) p.2; linarith⟩, 1)) /
    GreensCDRP.greenFunction (Z ω) 1 d p.1 e 0 hde
  have hden (u : ℝ) : 0 < GreensCDRP.greenFunction (Z ω) 1 d u e 0 hde := by
    exact mul_pos (GreensCDRP.HeatKernel.heat_pos (by linarith) _)
      (hz ⟨(d, u, e, 0), hde.le⟩)
  have hdur (p : ℝ × ℝ) : 0 < max (d + a / 2) p.2 - d := by
    have := le_max_left (d + a / 2) p.2
    linarith
  have hF : Continuous F := by
    have hn : Continuous (fun p : ℝ × ℝ =>
        GreensCDRP.heat (max (d + a / 2) p.2 - d) (y - p.1) *
          Z ω (⟨(d, p.1, max (d + a / 2) p.2, y), by change d ≤ max (d + a / 2) p.2; have := le_max_left (d + a / 2) p.2; linarith⟩, 1)) := by
      apply Continuous.mul
      · have hh : (fun p : ℝ × ℝ => GreensCDRP.heat (max (d + a / 2) p.2 - d) (y - p.1)) =
            (fun p : ℝ × ℝ => (Real.sqrt (2 * Real.pi * (max (d + a / 2) p.2 - d)))⁻¹ *
              Real.exp (-(y - p.1) ^ 2 / (2 * (max (d + a / 2) p.2 - d)))) := by
          funext p
          simp only [GreensCDRP.heat, Set.indicator_of_mem (show max (d + a / 2) p.2 - d ∈ Set.Ioi (0 : ℝ) from hdur p), mul_one]
        rw [hh]
        fun_prop (disch := (intro p; have hp := hdur p; positivity))
      · apply (Z ω).continuous.comp
        fun_prop
    have hd : Continuous (fun u : ℝ => GreensCDRP.greenFunction (Z ω) 1 d u e 0 hde) := by
      unfold GreensCDRP.greenFunction GreensCDRP.normalizedGreen
      apply Continuous.mul
      · unfold GreensCDRP.heat
        fun_prop
      · apply (Z ω).continuous.comp
        fun_prop
    exact hn.div (hd.comp continuous_fst) (fun p => ne_of_gt (hden p.1))
  have hcompact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨δ₁, hδ₁, hδ₁'⟩ := Metric.uniformContinuousOn_iff.mp
    (hcompact.uniformContinuousOn_of_continuous hF.continuousOn) ε hε
  refine ⟨min δ₀ (min a δ₁), lt_min hδ₀ (lt_min ha hδ₁), ?_⟩
  intro u t' hdt' ht'
  have ht₀ : |t' - t| < δ₀ := lt_of_lt_of_le ht' (min_le_left _ _)
  have hta : |t' - t| < a := lt_of_lt_of_le ht'
    ((min_le_right _ _).trans (min_le_left _ _))
  have ht₁ : |t' - t| < δ₁ := lt_of_lt_of_le ht'
    ((min_le_right _ _).trans (min_le_right _ _))
  by_cases hu : R ≤ |u|
  · have h₁ := hR u t' hdt' ht₀ hu
    have h₂ := hR u t hdt (by simpa using hδ₀) hu
    have hp₁ : 0 ≤ GreensCDRP.greenFunction (Z ω) 1 d u t' y hdt' /
        GreensCDRP.greenFunction (Z ω) 1 d u e 0 hde := by
      apply div_nonneg _ (hden u).le
      exact (mul_pos (GreensCDRP.HeatKernel.heat_pos (by linarith) _)
        (hz ⟨(d, u, t', y), hdt'.le⟩)).le
    have hp₂ : 0 ≤ GreensCDRP.greenFunction (Z ω) 1 d u t y hdt /
        GreensCDRP.greenFunction (Z ω) 1 d u e 0 hde := by
      apply div_nonneg _ (hden u).le
      exact (mul_pos (GreensCDRP.HeatKernel.heat_pos (by linarith) _)
        (hz ⟨(d, u, t, y), hdt.le⟩)).le
    apply abs_lt.mpr
    constructor <;> linarith
  · -- Compact continuity supplies a modulus uniform in the starting position.
    have huB : |u| ≤ B := le_trans (le_of_lt (lt_of_not_ge hu)) (le_max_left _ _)
    have huI : u ∈ Set.Icc (-B) B := by simpa only [Set.mem_Icc, abs_le] using huB
    have htI : t ∈ Set.Icc (t - a) (t + a) := by simp only [Set.mem_Icc]; constructor <;> linarith
    have ht'I : t' ∈ Set.Icc (t - a) (t + a) := by
      simp only [Set.mem_Icc]; have := abs_lt.mp hta; constructor <;> linarith
    have hdist : dist (u,t') (u,t) < δ₁ := by
      simp only [Prod.dist_eq, dist_self, Real.dist_eq, max_eq_right (abs_nonneg (t' - t))]
      exact ht₁
    have hh := hδ₁' (u,t') ⟨huI, ht'I⟩ (u,t) ⟨huI, htI⟩ hdist
    have hF' (v : ℝ) (hdv : d < v) (hv : d + a / 2 ≤ v) : F (u,v) =
        GreensCDRP.greenFunction (Z ω) 1 d u v y hdv /
          GreensCDRP.greenFunction (Z ω) 1 d u e 0 hde := by
      simp only [F, max_eq_right hv,
        GreensCDRP.greenFunction, GreensCDRP.normalizedGreen]
    have htlow : d + a / 2 ≤ t := by dsimp [a]; linarith
    have ht'low : d + a / 2 ≤ t' := by
      have := abs_lt.mp hta
      dsimp [a] at *
      linarith
    rw [hF' t' hdt' ht'low, hF' t hdt htlow] at hh
    simpa only [Real.dist_eq] using hh

end KPZErgodicity

end
