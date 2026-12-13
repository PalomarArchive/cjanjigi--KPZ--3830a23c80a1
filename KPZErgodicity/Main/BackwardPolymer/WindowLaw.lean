module

public import KPZErgodicity.Main.BackwardPolymer.WindowMarginals
public import KPZErgodicity.Frozen.Main.BackwardPolymer.BackwardPolymerBoundaryMeasure
public import GreensCDRP.KPZ.AsymptoticSlopeData
public import KPZErgodicity.Frozen.Main.FinitePolymer.ExistsUniqueIcmDiracPolymerAe

@[expose] public section

/-! Boundary admissibility for backward polymer windows, `sem-pol.a` and `pi`. -/

open MeasureTheory Filter
open scoped Topology

namespace KPZErgodicity

/-- The boundary measure is admissible when its continuous cocycle profile has two
asymptotic slopes (`sem-pol.a`, `pi`); this uses
`GreensCDRP.withDensity_exp_mem_icm_of_mem_hoa`. -/
theorem backwardPolymerBoundaryMeasure_mem_icm_of_slopes
    (b : SignedCocycle) (lam : ℝ) (sig : BusemannSign) (r lm lp : ℝ)
    (hbot : Tendsto (fun x : ℝ => b lam sig ((r, 0), (r, x)) / x) atBot (𝓝 lm))
    (htop : Tendsto (fun x : ℝ => b lam sig ((r, 0), (r, x)) / x) atTop (𝓝 lp)) :
    backwardPolymerBoundaryMeasure b lam sig r ∈ GreensCDRP.icm := by
  -- Continuity gives measurability and boundedness on every compact interval.
  have hc : Continuous (fun x : ℝ => b lam sig ((r, 0), (r, x))) := by
    exact (b lam sig).continuous.comp (by fun_prop)
  have hlocal : ∀ R : ℝ, ∃ C : ℝ, ∀ x ∈ Set.Icc (-R) R,
      |b lam sig ((r, 0), (r, x))| ≤ C := by
    intro R
    obtain ⟨C, hC⟩ := (isCompact_Icc.bddAbove_image
      (f := fun x : ℝ => |b lam sig ((r, 0), (r, x))|)
      (K := Set.Icc (-R) R) hc.abs.continuousOn)
    exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩
  -- The accepted slope criterion supplies all Gaussian integrability tests.
  exact GreensCDRP.withDensity_exp_mem_icm_of_mem_hoa ⟨hc.measurable, hlocal, hbot, htop⟩

/-- On one completed-measurable event, each cocycle boundary with two spatial
slopes has a unique finite ICM–Dirac polymer (`sem-pol.a`, `pi`). This specializes
`existsUnique_icm_dirac_polymer_ae` using
`backwardPolymerBoundaryMeasure_mem_icm_of_slopes`. -/
theorem backwardPolymerBoundary_existsUnique_of_slopes
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle) :
    ∃ E : Set HermiteSobolev.HDual,
      @MeasurableSet _ (HermiteSobolev.completedSigma P.1) E ∧
      HermiteSobolev.completedMeasure P.1 E = 1 ∧ ∀ ω ∈ E,
      ∀ (lam : ℝ) (sig : BusemannSign) (r t y : ℝ) (hrt : r < t) (lm lp : ℝ),
        Tendsto (fun x : ℝ => B ω lam sig ((r, 0), (r, x)) / x) atBot (𝓝 lm) →
        Tendsto (fun x : ℝ => B ω lam sig ((r, 0), (r, x)) / x) atTop (𝓝 lp) →
        ∃! M : GreensCDRP.PathLaw r t,
          is_icm_dirac_polymer (Z ω) r t hrt
            (backwardPolymerBoundaryMeasure (B ω) lam sig r) y M := by
  classical
  -- Choose one measurable full-measure set for all finite-polymer parameters.
  let : IsProbabilityMeasure P.1 := P.2.1
  have hall := existsUnique_icm_dirac_polymer_ae P.1 W hW Z hZ
  obtain ⟨N, hNsub, hNm, hN⟩ := exists_measurable_superset_of_null (ae_iff.mp hall)
  refine ⟨Nᶜ, hNm.compl.nullMeasurableSet, ?_, ?_⟩
  · change P.1 Nᶜ = 1
    rw [measure_compl hNm (by simp [hN]), hN]
    simp
  · intro ω hω lam sig r t y hrt lm lp hbot htop
    -- Apply the common finite-polymer event to the admissible boundary measure.
    have hgood : ∀ (r t : ℝ) (hrt : r < t) (f : ↥GreensCDRP.icm) (y : ℝ),
        ∃! M : GreensCDRP.PathLaw r t,
          is_icm_dirac_polymer (Z ω) r t hrt f.1 y M := by
      by_contra hbad
      exact hω (hNsub hbad)
    exact hgood r t hrt ⟨_, backwardPolymerBoundaryMeasure_mem_icm_of_slopes
      (B ω) lam sig r lm lp hbot htop⟩ y

end KPZErgodicity
