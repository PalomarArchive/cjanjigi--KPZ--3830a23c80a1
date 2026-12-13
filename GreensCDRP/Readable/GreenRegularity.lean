module

public import GreensCDRP.Setting.Provider.RnFieldMildGreen
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Setting.GreenFunction

/-!
# CDRP normalized Green function and mild equation
-/

public section

namespace GreensCDRP.Readable

open MeasureTheory

universe u

/-- CDRP normalized Green field regularity (parts (i)–(v) of
    `thm:rnreg`, arXiv:2208.11255v3, lines 225–236). The continuous
normalized field is measurable with respect to the white noise. On a single event it agrees
with the chaos series at strictly ordered dyadic parameters, equals one on the time diagonal
and at zero inverse temperature, and is positive throughout the closed time-ordered domain.
At each pair of strictly ordered times it is jointly measurable for the noise filtration and
the Borel σ-algebra in the other coordinates. -/
theorem exists_normalizedGreenField_regular :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : SpaceTimeNoise Ω), IsWhiteNoise P W →
    ∃ Z : NormalizedGreenField Ω,
      IsNormalizedGreenField P W Z ∧
      Measurable[⨆ f : Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
        MeasurableSpace.comap (W f) inferInstance] Z ∧
      (∃ I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P),
        (∀ k : ℕ, IsMultipleWienerIntegral P W k (I k)) ∧
        ∃ V U : ℝ → ℝ → ℝ → ℝ → ℝ → Lp ℝ 2 P,
          (∀ s y t x β : ℝ, ![s, y, t, x, β] ∈ dyadicPoints 5 → s < t →
            HasChaosSeriesSum P I β (fun k q => rhoK k s y t x q / heat (t - s) (x - y))
              (V s y t x β) ∧
            HasChaosSeriesSum P I β (fun k q => rhoK k s y t x q) (U s y t x β)) ∧
          ∀ᵐ ω ∂P,
            (∀ (s y t x β : ℝ) (h : s < t), ![s, y, t, x, β] ∈ dyadicPoints 5 →
              1 + V s y t x β ω = normalizedGreen (Z ω) β s y t x h.le ∧
              heat (t - s) (y - x) + U s y t x β ω = greenFunction (Z ω) β s y t x h) ∧
            (∀ t x y β : ℝ, normalizedGreen (Z ω) β t y t x (le_refl t) = 1) ∧
            (∀ (s y t x : ℝ) (h : s ≤ t), normalizedGreen (Z ω) 0 s y t x h = 1) ∧
            (∀ (s y t x β : ℝ) (h : s ≤ t), 0 < normalizedGreen (Z ω) β s y t x h)) ∧
      ∀ (s t : ℝ) (h : s < t),
        Measurable[MeasurableSpace.prod (noiseFiltration P W s t h.le) (borel (ℝ × ℝ × ℝ))]
          fun q : Ω × ℝ × ℝ × ℝ =>
            normalizedGreen (Z q.1) q.2.1 s q.2.2.2 t q.2.2.1 h.le :=
  GreensCDRP.Provider.exists_regular_normalizedGreenField

/-- CDRP Green function mild characterization (part (vi) of
    `thm:rnreg`, arXiv:2208.11255v3, lines 237–242). At a fixed initial point
and nonzero inverse temperature, the Green's function solves the mild equation. Every solution
in the stated mild class is a modification of it. Every solution in that class with almost
surely continuous paths is indistinguishable from it. -/
theorem greenFunction_mild :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : SpaceTimeNoise Ω), IsWhiteNoise P W →
    ∀ Z : NormalizedGreenField Ω, IsNormalizedGreenField P W Z →
    ∀ s y β : ℝ, β ≠ 0 →
      (∀ U : ℝ → ℝ → Ω → ℝ,
        (∀ (t : ℝ) (h : s < t) (x : ℝ) (ω : Ω), U t x ω = greenFunction (Z ω) β s y t x h) →
        IsMildSolution P W s (noiseFiltration P W s) β (fun t x _ => heat (t - s) (x - y)) U) ∧
      (∀ U : ℝ → ℝ → Ω → ℝ,
        IsMildSolution P W s (noiseFiltration P W s) β (fun t x _ => heat (t - s) (x - y)) U →
        ∀ (t : ℝ) (h : s < t) (x : ℝ), U t x =ᵐ[P] fun ω => greenFunction (Z ω) β s y t x h) ∧
      (∀ U : ℝ → ℝ → Ω → ℝ,
        IsMildSolution P W s (noiseFiltration P W s) β (fun t x _ => heat (t - s) (x - y)) U →
        (∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 ω) (Set.Ioi s ×ˢ Set.univ)) →
        ∀ᵐ ω ∂P, ∀ (t : ℝ) (h : s < t) (x : ℝ), U t x ω = greenFunction (Z ω) β s y t x h) :=
  GreensCDRP.Provider.greenFunction_mild_characterization

end GreensCDRP.Readable

end
