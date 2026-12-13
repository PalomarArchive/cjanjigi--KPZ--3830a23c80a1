-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.Directional

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem polymer_directional_derivative_joint_integrable {Ω ι κ : Type*}
    [MeasurableSpace Ω] [Encodable ι] [Encodable κ]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete] (S : Setting P)
    (bW : HilbertBasis ι ℝ (Lp ℝ 2 (volume : Measure (ℝ × ℝ))))
    (b : HilbertBasis κ ℝ PolymerGaussianSpace)
    (ζ : Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℝ 2 P)
    (hζ : ∀ y, (ζ (GaussianAnalysis.orientedIntervalTest y) : Ω → ℝ) =ᵐ[P]
      fun ω => S.B ω y)
    (hζiso : GaussianAnalysis.IsIsonormalProcess P (fun h => (ζ h : Ω → ℝ)))
    (hindep : IndepFun (fun ω h => (ζ h : Ω → ℝ) ω) (fun ω h => S.W h ω) P)
    (φ : GaussianAnalysis.RealMollifier) (ε : {a : ℝ // 0 < a}) (hε : ε.1 ≤ 1)
    (s : ℝ) (T : ℝ≥0) (hT : 0 < T) (ν : StandardWienerLaw)
    (noise : PolymerNoise)
    (f : SpatialTestFunction) (F : ℝ → ℝ) (hF : GaussianAnalysis.is_bounded_c1 F)
    (x₁ : ℝ) :
    let V := polymerGaussianProcess S ζ
    let U := fun _ : Ω => ()
    let g := polymerInsertionDirection φ ε s T noise
    let c := fun X₁ X₂ => polymerShiftCoefficient φ ε s T (g X₁) X₂
    ∃ M : ℝ, 0 ≤ M ∧ (∀ X₁ X₂, |c X₁ X₂| ≤ M) ∧
    ∃ (Z : Ω → PositiveProfile)
      (A : C(Icc (0 : ℝ) (T : ℝ), ℝ) × ℝ × Ω → ℝ)
      (Q D : C(Icc (0 : ℝ) (T : ℝ), ℝ) × Ω → ℝ),
      Measurable Z ∧ Measurable A ∧ Measurable Q ∧ Measurable D ∧
      (∀ x, ∀ᵐ ω ∂P, ω ∈ polymerDomain S bW φ ε s T ν x ∧
        (Z ω).1 x = (mollifiedPartition S bW φ ε s T ν x ω).toReal) ∧
      (∀ X₁ x ω, |A (X₁, x, ω)| ≤ M) ∧
      (∀ X₁ x, ∀ᵐ ω ∂P, ∀ hω : ω ∈ polymerDomain S bW φ ε s T ν x,
        Integrable (c X₁) (polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩) ∧
        A (X₁, x, ω) = ∫ X₂, c X₁ X₂ ∂polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩) ∧
      (∀ X₁ ω, Integrable (fun x => deriv f.1 x * A (X₁, x, ω))) ∧
      (∀ᵐ z ∂(referencePathLaw ν T x₁).prod P,
        z.2 ∈ polymerDomain S bW φ ε s T ν x₁ ∧
        Q z = F (slopePairing f (Z z.2)) * pathWeight S bW φ ε s T z.1 z.2 /
          (mollifiedPartition S bW φ ε s T ν x₁ z.2).toReal ∧
        D z = (deriv F (slopePairing f (Z z.2)) *
          (-(∫ x, deriv f.1 x * A (z.1, x, z.2))) +
          F (slopePairing f (Z z.2)) * (c z.1 z.1 - A (z.1, x₁, z.2))) *
            (pathWeight S bW φ ε s T z.1 z.2 /
              (mollifiedPartition S bW φ ε s T ν x₁ z.2).toReal)) ∧
      Integrable (fun z => GaussianAnalysis.basisSeriesRepresentative b V
        (g z.1) z.2 * Q z) ((referencePathLaw ν T x₁).prod P) ∧
      Integrable D ((referencePathLaw ν T x₁).prod P) ∧
      ∀ᵐ X₁ ∂referencePathLaw ν T x₁,
        (g X₁ = 0 → (fun ω => D (X₁, ω)) =ᵐ[P] 0) ∧
        ∀ h : g X₁ ≠ 0,
          ∃ q : ℝ × ((PolymerGaussianSpace → ℝ) × Unit) → ℝ,
            Measurable q ∧ GaussianAnalysis.HasAEC1ScalarSections
              (P.map (GaussianAnalysis.gaussianResidualWithAux V ⟨g X₁, h⟩ U)) q ∧
            ((fun ω => Q (X₁, ω)) =ᵐ[P] fun ω => q
              (V (GaussianAnalysis.unitDirection ⟨g X₁, h⟩) ω,
                GaussianAnalysis.gaussianResidualWithAux V ⟨g X₁, h⟩ U ω)) ∧
            (GaussianAnalysis.gaussianDirectionalDerivative V ⟨g X₁, h⟩ U q =ᵐ[P]
              fun ω => D (X₁, ω)) ∧
            Integrable (fun ω => V (g X₁) ω * Q (X₁, ω)) P ∧
            Integrable (GaussianAnalysis.gaussianDirectionalDerivative V ⟨g X₁, h⟩ U q) P :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.polymer_directional_derivative_joint_integrable_provider P S bW b ζ hζ hζiso hindep φ ε hε s T hT ν noise f F hF x₁
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
