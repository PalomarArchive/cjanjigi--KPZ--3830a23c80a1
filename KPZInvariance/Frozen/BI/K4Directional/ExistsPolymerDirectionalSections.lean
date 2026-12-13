-- FROZEN_ANCHOR_PREFIX_BEGIN
module

public import KPZInvariance.Mollified.DirectionalScalarProvider

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace KPZInvariance

theorem exists_polymer_directional_sections {Ω ι κ : Type*}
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
    (g : {g : PolymerGaussianSpace // g ≠ 0}) (M : ℝ)
    (hc : ∀ X, |polymerShiftCoefficient φ ε s T g.1 X| ≤ M)
    (f : SpatialTestFunction) (F : ℝ → ℝ) (hF : GaussianAnalysis.is_bounded_c1 F)
    (x₁ : ℝ) (X₁ : C(Icc (0 : ℝ) (T : ℝ), ℝ))
    (hX₁ : X₁ ⟨0, le_rfl, T.2⟩ = x₁) :
    let V := polymerGaussianProcess S ζ
    let U := fun _ : Ω => ()
    let ρ := GaussianAnalysis.gaussianResidualWithAux V g U
    let c := polymerShiftCoefficient φ ε s T g.1
    let d := fun X => c X / ‖g.1‖
    let L₀ := residualPathWeight b φ ε s T
    let E := residualPolymerGoodSet ν T L₀ d f x₁
    Integrable (fun x => |deriv f.1 x|) ∧
    MeasurableSet E ∧ (∀ᵐ r ∂P.map ρ, r ∈ E) ∧
    ∃ (Z : Ω → PositiveProfile) (A : ℝ → Ω → ℝ) (Q : Ω → ℝ)
      (Y : ℝ × E → ℝ) (q : ℝ × ((PolymerGaussianSpace → ℝ) × Unit) → ℝ),
      Measurable Z ∧ Measurable (fun z : ℝ × Ω => A z.1 z.2) ∧
      Measurable Q ∧ Measurable Y ∧ Measurable q ∧
      (∀ ω, ContDiff ℝ 1 (Z ω).1) ∧ (∀ x ω, |A x ω| ≤ M) ∧
      (∀ x, ∀ᵐ ω ∂P, ω ∈ polymerDomain S bW φ ε s T ν x ∧
        ∀ hω : ω ∈ polymerDomain S bW φ ε s T ν x,
          (Z ω).1 x = (mollifiedPartition S bW φ ε s T ν x ω).toReal ∧
          Integrable c (polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩) ∧
          A x ω = ∫ X, c X ∂polymerLaw S bW φ ε s T ν x ⟨ω, hω⟩) ∧
      (∀ ω, Integrable (fun x => deriv f.1 x * A x ω)) ∧
      (∀ r : E, ContDiff ℝ 1 (fun a => Y (a, r)) ∧ ∀ a : ℝ,
        let V₀ := residualPositiveStarts ν T L₀ d 0 r.1
        residualPositiveStarts ν T L₀ d a r.1 = V₀ ∧
        IntegrableOn (fun x => deriv f.1 x * Real.log
          (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) d a).toReal)
          V₀ ∧
        Y (a, r) = -(∫ x in V₀, deriv f.1 x * Real.log
          (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) d a).toReal) ∧
        (∀ x ∈ V₀, Integrable (fun X => d X * shiftedPathWeight
          (fun X => L₀ X r.1) d a X /
          (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) d a).toReal)
            (referencePathLaw ν T x)) ∧
        IntegrableOn (fun x => deriv f.1 x *
          (∫ X, d X * shiftedPathWeight (fun X => L₀ X r.1) d a X /
            (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) d a).toReal
              ∂referencePathLaw ν T x)) V₀ ∧
        HasDerivAt (fun b => Y (b, r)) (-(∫ x in V₀, deriv f.1 x *
          (∫ X, d X * shiftedPathWeight (fun X => L₀ X r.1) d a X /
            (shiftedPathPartition (referencePathLaw ν T x) (fun X => L₀ X r.1) d a).toReal
              ∂referencePathLaw ν T x))) a ∧
        |deriv (fun b => Y (b, r)) a| ≤ M / ‖g.1‖ * ∫ x, |deriv f.1 x|) ∧
      (∀ (a : ℝ) (r : E), q (a, r.1) = F (Y (a, r)) *
        shiftedPathWeight (fun X => L₀ X r.1) d a X₁ /
          (shiftedPathPartition (referencePathLaw ν T x₁) (fun X => L₀ X r.1) d a).toReal) ∧
      (∀ a r, r ∉ E → q (a, r) = 0) ∧
      GaussianAnalysis.HasAEC1ScalarSections (P.map ρ) q ∧
      (∀ᵐ ω ∂P, ∀ hr : ρ ω ∈ E,
        Y (V (GaussianAnalysis.unitDirection g) ω, ⟨ρ ω, hr⟩) = slopePairing f (Z ω)) ∧
      (Q =ᵐ[P] fun ω => q (V (GaussianAnalysis.unitDirection g) ω, ρ ω)) ∧
      Integrable (fun ω => V g.1 ω * Q ω) P ∧
      Integrable (GaussianAnalysis.gaussianDirectionalDerivative V g U q) P ∧
      (∀ᵐ ω ∂P, ω ∈ polymerDomain S bW φ ε s T ν x₁ ∧
        Q ω = F (slopePairing f (Z ω)) * pathWeight S bW φ ε s T X₁ ω /
          (mollifiedPartition S bW φ ε s T ν x₁ ω).toReal ∧
        GaussianAnalysis.gaussianDirectionalDerivative V g U q ω =
          (deriv F (slopePairing f (Z ω)) * (-(∫ x, deriv f.1 x * A x ω)) +
            F (slopePairing f (Z ω)) * (c X₁ - A x₁ ω)) *
              (pathWeight S bW φ ε s T X₁ ω /
                (mollifiedPartition S bW φ ε s T ν x₁ ω).toReal)) ∧
      ∀ B : ℝ, (∀ y, |F y| ≤ B ∧ |deriv F y| ≤ B) →
        ∀ᵐ ω ∂P, |GaussianAnalysis.gaussianDirectionalDerivative V g U q ω| ≤
          M * B * ((∫ x, |deriv f.1 x|) + 2) *
            (pathWeight S bW φ ε s T X₁ ω /
              (mollifiedPartition S bW φ ε s T ν x₁ ω).toReal) :=
-- FROZEN_ANCHOR_PROOF_BEGIN
by exact KPZInvariance.exists_polymer_directional_sections_provider P S bW b ζ hζ hζiso hindep φ ε hε s T hT ν g M hc f F hF x₁ X₁ hX₁
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end KPZInvariance

end
-- FROZEN_ANCHOR_SUFFIX_END
