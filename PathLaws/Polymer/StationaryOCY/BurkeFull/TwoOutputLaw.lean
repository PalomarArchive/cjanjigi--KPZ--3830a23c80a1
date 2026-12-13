module

public import PathLaws.Polymer.StationaryOCY.BurkeFull.TwoOutputDeconvolution
public import PathLaws.Frozen.KH.StationaryOCYBurke.PositiveReal
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw

@[expose] public section

/-!
# The two-output law from full Burke

Z, cor:Burke, and the approved joint-law reduction in H, Appendix A.1.
The only campaign dependency is the exact one-level consequence of full Burke.
-/

open MeasureTheory ProbabilityTheory Set
open PathLaws.Queues
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

/-- Z, cor:Burke, followed by H, Appendix A.1: the reflected free-energy
and residual outputs are independent Brownian paths with drifts one and zero.
The dependency is the complete one-level Burke contract, including its common event. -/
theorem two_output_law_zhang_of_full_of_deps
    (hburke : ∀ {β : PositiveReal} {φ : ℝ → ℝ}
    (P : Measure (StationaryOneLevel.Model β φ)) [IsProbabilityMeasure P]
    (_ : ∀ i, IsTwoSidedBrownianReal (fun M => StationaryOneLevel.originalPath M i) P)
    (_ : IndepFun (fun M => StationaryOneLevel.originalPath M 0)
      (fun M => StationaryOneLevel.originalPath M 1) P) (c : ℝ),
    IsBrownianReal (fun s M => StationaryOneLevel.topProcess M c s) P ∧
      IsBrownianReal (fun s M => StationaryOneLevel.bottomProcess M c s) P ∧
      HasLaw (fun M => StationaryOneLevel.G M 0 c) (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) P ∧
      IndepFun (fun M => StationaryOneLevel.topProcess M c) (fun M => StationaryOneLevel.bottomProcess M c) P ∧
      IndepFun (fun M => (StationaryOneLevel.topProcess M c, StationaryOneLevel.bottomProcess M c))
        (fun M => StationaryOneLevel.G M 0 c) P ∧
      (∀ᵐ M ∂P, Continuous (StationaryOneLevel.topProcess M c) ∧
        Continuous (StationaryOneLevel.bottomProcess M c)))
    {β : PositiveReal} {φ : ℝ → ℝ}
    (P : Measure (StationaryOneLevel.Model β φ)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => StationaryOneLevel.originalPath M i) P)
    (hind : IndepFun (fun M => StationaryOneLevel.originalPath M 0)
      (fun M => StationaryOneLevel.originalPath M 1) P) :
    ∃ R D : StationaryOneLevel.Model β φ → C(ℝ, ℝ),
      (∀ᵐ M ∂P, ∀ t : ℝ,
        D M t = StationaryOneLevel.F M 0 (-t) 0 - StationaryOneLevel.F M 0 0 0 + t ∧
        R M t = -StationaryOneLevel.originalPath M 0 (-t) + StationaryOneLevel.originalPath M 1 (-t) -
          StationaryOneLevel.F M 0 (-t) 0 + StationaryOneLevel.F M 0 0 0) ∧
      IsTwoSidedBrownianReal R P ∧ is_two_sided_brownian_with_drift D P 1 1 ∧
      IndepFun R D P := by
  -- At every corner the bottom horizontal has standard forward increments.
  have hbottom (c : ℝ) :
      IsBrownianReal (fun s M => StationaryOneLevel.bottomProcess M c s) P :=
    (hburke P hB hind c).2.1
  obtain ⟨B, Y, D, mB, mY, mD, hBlaw, hYlaw, hBY, hd, hDlaw, hformula⟩ :=
    TwoOutput.exists_unit_gap_brownian_departure P hB hind hbottom
  -- Sum conservation constructs the residual on the same continuous-path event.
  let R : StationaryOneLevel.Model β φ → PinnedPath := fun M =>
    ⟨(B M).val + (Y M).val - (D M).val, by
      change B M 0 + Y M 0 - D M 0 = 0
      rw [(B M).property, (Y M).property, (D M).property]
      ring⟩
  have mR : Measurable R :=
    (((measurable_subtype_coe.comp mB).add
      (measurable_subtype_coe.comp mY)).sub
      (measurable_subtype_coe.comp mD)).subtype_mk
  have hgraph : ∀ᵐ M ∂P,
      is_r β (B M) (Y M) (R M) ∧ is_d β (B M) (Y M) (D M) := by
    filter_upwards [hd] with M hM
    refine ⟨?_, hM⟩
    obtain ⟨p, hp, hpd⟩ := hM
    refine ⟨p, hp, fun t => ?_⟩
    change B M t + Y M t - D M t = r β p t
    rw [hpd, r, d, hp]
    ring
  -- Deconvolve the independent Gaussian sum from the Brownian departure.
  have hjoint := TwoOutput.burke_product_law_of_departure P β 0 1 zero_lt_one
    B Y R D mB.aemeasurable mY.aemeasurable mR.aemeasurable mD.aemeasurable
    hBlaw hYlaw hBY hgraph hDlaw
  have hRlaw : is_two_sided_brownian_with_drift (fun M => (R M).val) P 1 0 :=
    brownian_drift_of_identDistrib hBlaw
      ((hjoint.comp measurable_fst).symm.comp measurable_subtype_coe)
  have hRstandard : IsTwoSidedBrownianReal (fun M => (R M).val) P :=
    (isTwoSidedBrownianReal_iff_drift_one_zero_provider P _).mpr hRlaw
  have hRD : IndepFun R D P := indepFun_of_identDistrib_pair hBY hjoint.symm
  refine ⟨(fun M => (R M).val), (fun M => (D M).val), ?_,
    hRstandard, hDlaw, hRD.comp measurable_subtype_coe measurable_subtype_coe⟩
  -- Both literal formulas hold for all times on one common event.
  filter_upwards [hformula] with M hM
  intro t
  refine ⟨(hM t).2.2, ?_⟩
  change B M t + Y M t - D M t = _
  rw [(hM t).1, (hM t).2.1, (hM t).2.2]
  ring

end PathLaws.StationaryOCY
