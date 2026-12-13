module

public import PathLaws.Polymer.StationaryOCY.BurkeFull.ExponentialFunctionalScaling
public import PathLaws.Polymer.StationaryOneLevel.Basic
public import PathLaws.Frozen.KH.StationaryOCYBurke.PositiveReal
public import PathLaws.Probability.ScalarLaws
public import GaussianAnalysis.Mollifier.Real

@[expose] public section

/-! The full-Burke route from Z, `eq:gamma-law`, to H, `lem:int_Gamma`. -/

open MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal NNReal

universe u

namespace PathLaws.StationaryOCY

/-- H, `lem:int_Gamma`, follows from Z's unit-gap Gamma law by reflection
and Brownian scaling. The dependencies are the model-law contract produced
by KH-PROVE-BF-CONTRACT and the Gamma consequence produced by KH-PROVE-BF-ONE. -/
theorem reciprocal_exponential_functional_gamma_of_full_of_deps
    (h_model : ∀ {Ω : Type u} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (β : PositiveReal) (φ : ℝ → ℝ) (_ : StationaryOneLevel.is_mollifier φ)
      (B : Fin 2 → Ω → C(ℝ, ℝ))
      (_ : ∀ i, IsTwoSidedBrownianReal (B i) P)
      (_ : IndepFun (B 0) (B 1) P),
      ∃! μ : Measure (StationaryOneLevel.Model β φ),
        IsProbabilityMeasure μ ∧
        μ.map Subtype.val = P.map (fun ω i t => B i ω t) ∧
        (∀ i, IsTwoSidedBrownianReal (fun M => StationaryOneLevel.originalPath M i) μ) ∧
        IndepFun (fun M => StationaryOneLevel.originalPath M 0)
          (fun M => StationaryOneLevel.originalPath M 1) μ)
    (h_gamma : ∀ {β : PositiveReal} {φ : ℝ → ℝ}
      (P : Measure (StationaryOneLevel.Model β φ)) [IsProbabilityMeasure P]
      (_ : ∀ i, IsTwoSidedBrownianReal (fun M => StationaryOneLevel.originalPath M i) P)
      (_ : IndepFun (fun M => StationaryOneLevel.originalPath M 0)
        (fun M => StationaryOneLevel.originalPath M 1) P) (c : ℝ),
      HasLaw (fun M => StationaryOneLevel.G M 0 c) (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) P ∧
        (∀ᵐ M ∂P,
          IntegrableOn (fun γ => Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val c 0 γ -
            StationaryOneLevel.originalPath M 1 c - γ))) (Ioi 0) ∧
          0 < (∫ γ in Ioi 0, Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val c 0 γ -
            StationaryOneLevel.originalPath M 1 c - γ))) ∧
          StationaryOneLevel.G M 0 c = (∫ γ in Ioi 0,
            Real.exp (β.val * (StationaryOneLevel.hamiltonian M.val c 0 γ -
              StationaryOneLevel.originalPath M 1 c - γ)))⁻¹))
    {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Ω → C(ℝ, ℝ)) (hB : IsTwoSidedBrownianReal B P)
    (β : Queues.PositiveTemperature) (lam : ℝ) (hlam : 0 < lam) :
    ∃ X : Ω → ℝ,
      (∀ᵐ ω ∂P, Queues.is_reciprocal_exponential_functional β lam (B ω) (X ω)) ∧
      HasLaw X (gammaMeasure (lam * β.val⁻¹) (β.val ^ 2)⁻¹) P := by
  -- Realize independent standard inputs on a product, then use the model law.
  have hfst : IsTwoSidedBrownianReal (fun z : Ω × Ω => B z.1) (P.prod P) :=
    hB.comp_measurePreserving measurePreserving_fst
  have hsnd : IsTwoSidedBrownianReal (fun z : Ω × Ω => B z.2) (P.prod P) :=
    hB.comp_measurePreserving measurePreserving_snd
  let paths : Fin 2 → Ω × Ω → C(ℝ, ℝ) := ![fun z => B z.1, fun z => B z.2]
  have hpaths : ∀ i, IsTwoSidedBrownianReal (paths i) (P.prod P) := by
    intro i
    fin_cases i
    · exact hfst
    · exact hsnd
  have hpaths_ind : IndepFun (paths 0) (paths 1) (P.prod P) :=
    indepFun_prod₀ hB.aemeasurable_and_zero_provider.1 hB.aemeasurable_and_zero_provider.1
  obtain ⟨φ, _⟩ := GaussianAnalysis.exists_realMollifier_provider 1 zero_lt_one
  have hφ : StationaryOneLevel.is_mollifier φ.toFun :=
    ⟨φ.smooth, φ.even, φ.compactSupport, φ.nonneg, φ.integrable, φ.integral_eq_one⟩
  let θ : PositiveReal := ⟨β.val / lam, div_pos β.property hlam⟩
  obtain ⟨μ, hμ, _⟩ := h_model (P.prod P) θ φ.toFun hφ paths hpaths hpaths_ind
  let : IsProbabilityMeasure μ := hμ.1
  have hm := hμ.2.2.1
  have hind := hμ.2.2.2
  -- Z's Gamma law includes the integral guards at the zero corner.
  obtain ⟨hG, hZ⟩ := h_gamma μ hm hind 0
  have hpin : ∀ᵐ M ∂μ, ∀ i, StationaryOneLevel.originalPath M i 0 = 0 :=
    ae_all_iff.mpr fun i => (hm i).aemeasurable_and_zero_provider.2
  have hunit : ∀ᵐ M ∂μ,
      IntegrableOn (fun t => Real.exp (θ.val *
        ((StationaryOneLevel.originalPath M 0 + StationaryOneLevel.originalPath M 1) t - t)))
        (Ioi 0) ∧
      0 < (∫ t in Ioi 0, Real.exp (θ.val *
        ((StationaryOneLevel.originalPath M 0 + StationaryOneLevel.originalPath M 1) t - t))) ∧
      StationaryOneLevel.G M 0 0 = (∫ t in Ioi 0, Real.exp (θ.val *
        ((StationaryOneLevel.originalPath M 0 + StationaryOneLevel.originalPath M 1) t - t)))⁻¹ := by
    filter_upwards [hpin, hZ] with M hp hz
    have he (t : ℝ) : StationaryOneLevel.hamiltonian M.val 0 0 t -
        StationaryOneLevel.originalPath M 1 0 - t =
        (StationaryOneLevel.originalPath M 0 + StationaryOneLevel.originalPath M 1) t - t := by
      change StationaryOneLevel.originalPath M 1 (0 + t) +
        (StationaryOneLevel.originalPath M 0 (0 + t) - StationaryOneLevel.originalPath M 0 0) -
        StationaryOneLevel.originalPath M 1 0 - t = _
      rw [zero_add, hp 0, hp 1, sub_zero, sub_zero, ContinuousMap.add_apply]
      ring
    simpa only [he] using hz
  -- Both the independent sum and the reflected rescaling have diffusivity two.
  have hsum : is_two_sided_brownian_with_drift
      (fun M => StationaryOneLevel.originalPath M 0 + StationaryOneLevel.originalPath M 1)
      μ 2 0 := by
    have h := brownian_linear_combination
      ((isTwoSidedBrownianReal_iff_drift_one_zero_provider μ _).mp (hm 0))
      ((isTwoSidedBrownianReal_iff_drift_one_zero_provider μ _).mp (hm 1)) hind
      1 1 (by norm_num)
    simpa only [one_pow, one_mul, one_smul, mul_zero, add_zero, one_add_one_eq_two] using h
  have hscaledB := ExponentialFunctional.rescaled_brownian P B hB lam hlam
  have hdist := identDistrib_two_sided_brownian_with_drift_provider μ P _ _ 2 0 hsum hscaledB
  -- Apply the same measurable representative to the two whole-path laws.
  obtain ⟨F, hF, hFspec⟩ := ExponentialFunctional.exists_measurable_representative θ
  have hFunit : HasLaw
      (fun M => F (StationaryOneLevel.originalPath M 0 + StationaryOneLevel.originalPath M 1))
      (gammaMeasure θ.val⁻¹ (θ.val ^ 2)⁻¹) μ := by
    apply hG.congr
    filter_upwards [hunit] with M hM
    exact (hFspec _ hM.1 hM.2.1).trans hM.2.2.symm
  have hFscaled := (hdist.comp hF).hasLaw hFunit
  -- Positive multiplication by lam² divides the Gamma rate by lam².
  have hGamma := hasLaw_gammaMeasure_mul_provider P _ θ.val⁻¹ (θ.val ^ 2)⁻¹
    (lam ^ 2) (inv_pos.mpr θ.property) (inv_pos.mpr (sq_pos_of_pos θ.property))
    (sq_pos_of_pos hlam) hFscaled
  have hshape : θ.val⁻¹ = lam * β.val⁻¹ := by
    change (β.val / lam)⁻¹ = _
    rw [inv_div, div_eq_mul_inv]
  have hrate : (θ.val ^ 2)⁻¹ / lam ^ 2 = (β.val ^ 2)⁻¹ := by
    change ((β.val / lam) ^ 2)⁻¹ / lam ^ 2 = _
    field_simp
  rw [hshape, hrate] at hGamma
  -- Establish the original integral domain before identifying the representative.
  have hdomain := ExponentialFunctional.ae_integral_domain P B hB β lam hlam
  refine ⟨fun ω => lam ^ 2 * F
    (rescaleBrownianPath (-(lam ^ 2)⁻¹) (Real.sqrt 2 * lam) (B ω)), ?_, hGamma⟩
  filter_upwards [hdomain] with ω hω
  obtain ⟨hi, he⟩ := ExponentialFunctional.integral_rescale β lam hlam (B ω) hω.1
  have hp : 0 < (∫ t in Ioi 0, Real.exp (θ.val *
      (rescaleBrownianPath (-(lam ^ 2)⁻¹) (Real.sqrt 2 * lam) (B ω) t - t))) := by
    rw [he]
    exact mul_pos (sq_pos_of_pos hlam) hω.2
  refine ⟨hlam, hω.1, hω.2, ?_⟩
  rw [hFspec _ hi hp, he, mul_inv_rev, mul_left_comm,
    mul_inv_cancel₀ (pow_ne_zero _ hlam.ne'), mul_one]

end PathLaws.StationaryOCY
