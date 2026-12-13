module

public import KPZHorizon.HorizonExistenceAux

@[expose] public section

/-! # KPZ horizon existence and rational construction

H, Proposition 2.10 `prop:KPZH_cons`, `mubetamont`, `eqn:KPZHdef`,
and `eqn:KHbig_mont`. KH-E22 uses the actual full-measure subtype
and locally uniform limits on both sides. Both one-sided Brownian laws and
rational agreement precede real finite laws and uniqueness. No horizon law
is selected here.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Queues

namespace KPZHorizon

/-- H Proposition 2.10, `prop:KPZH_cons`: the rational projective law and
its measurable locally uniform extension give the unique horizon law. -/
theorem kpz_horizon_law_exists_unique_provider (β : PositiveTemperature) :
    ∃! P : ProbabilityMeasure HorizonPath, is_kpz_horizon_law β P := by
  -- Construct the rational law on its full-measure pinning/order domain.
  obtain ⟨Q, hQ, _⟩ := rational_horizon_law_exists_unique_provider β
  obtain ⟨QS, hQS⟩ := rational_horizon_subtype_law β Q hQ
  obtain ⟨ext, mext, hext⟩ := measurable_rational_horizon_extension
  -- One-sided Brownian laws and rational agreement precede the real finite laws.
  obtain ⟨hP, _, _⟩ := RationalHorizon.extension_characterization
    β Q hQ QS hQS ext mext hext
  let P : ProbabilityMeasure HorizonPath := ⟨(QS : Measure _).map ext, hP.1⟩
  -- The coordinate σ-field and prescribed finite marginals give uniqueness.
  exact ⟨P, hP, fun P' hP' => Subtype.ext (horizon_law_unique β P' P hP' hP)⟩

/-- H `eqn:KPZHdef`: the measurable extension on the pinning/order
subtype has both one-sided Brownian laws, simultaneous rational agreement,
and the prescribed horizon pushforward, with the same witnesses. -/
theorem rational_horizon_construction_provider
    (β : PositiveTemperature)
    (Q : ProbabilityMeasure (ℚ → C(ℝ, ℝ))) (hQ : is_rational_horizon_law β Q)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    ∃ (ext : PathLaws.Cadlag.MonotoneRationalProfiles → HorizonPath)
      (QS : ProbabilityMeasure PathLaws.Cadlag.MonotoneRationalProfiles),
      Measurable ext ∧
      (∀ f, is_rational_horizon_extension f (ext f) ∧
        PathLaws.Cadlag.pinned_profiles (ext f).1 ∧
        PathLaws.Cadlag.monotone_increments (ext f).1) ∧
      (QS : Measure PathLaws.Cadlag.MonotoneRationalProfiles).map Subtype.val = Q ∧
      (QS : Measure PathLaws.Cadlag.MonotoneRationalProfiles).map ext = μ ∧
      (∀ᵐ f ∂(QS : Measure PathLaws.Cadlag.MonotoneRationalProfiles),
        ∀ q : ℚ, (ext f).1 (q : ℝ) = f.1 q ∧
          horizonLeftProfile (ext f) (q : ℝ) = f.1 q) ∧
      ∀ l : ℝ,
        PathLaws.is_two_sided_brownian_with_drift
          (fun f => (ext f).1 l) QS 1 l ∧
        PathLaws.is_two_sided_brownian_with_drift
          (fun f => horizonLeftProfile (ext f) l) QS 1 l := by
  obtain ⟨QS, hQS⟩ := rational_horizon_subtype_law β Q hQ
  obtain ⟨ext, mext, hext⟩ := measurable_rational_horizon_extension
  -- Establish both one-sided laws and the common rational event first.
  obtain ⟨hP, hagree, hbrownian⟩ := RationalHorizon.extension_characterization
    β Q hQ QS hQS ext mext hext
  -- Real finite laws then identify this same pushforward with the given law.
  have hmap : (QS : Measure _).map ext = μ := horizon_law_unique β _ μ hP hμ
  exact ⟨ext, QS, mext, hext, hQS, hmap, hagree, hbrownian⟩

end KPZHorizon
