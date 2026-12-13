module

public import KPZHorizon.OCY.StripChaos

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

/-- The common unit-strip coupling and its Wiener chaos expansion, from H,
lem:Ywhitenoise, Brdef, Brderiv and Ygamma series integral; KH-E42. -/
theorem exists_strip_coupling_provider {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) :
    ∃ S : Lp ℝ 2 sdNoiseMeasure →ₗᵢ[ℝ] Lp ℝ 2 (volume : Measure (ℝ × ℝ)),
      (∀ f : Lp ℝ 2 sdNoiseMeasure,
        (S f : ℝ × ℝ → ℝ) =ᵐ[volume] stripLift (f : ℤ × ℝ → ℝ)) ∧
      GaussianAnalysis.IsWhiteNoise sdNoiseMeasure P (fun f => W (S f)) ∧
    ∃ B : ℤ → Ω → C(ℝ, ℝ),
      (∀ r, Measurable (B r)) ∧
      (∀ r, PathLaws.IsTwoSidedBrownianReal (B r) P) ∧ iIndepFun B P ∧
      (∀ (r : ℤ) (u : ℝ),
        (fun ω => B r ω u) =ᵐ[P] W (S (signedSdRowInterval r u))) ∧
      (∀ (r : ℤ) (a b : ℝ), a ≤ b →
        W (S (sdRowInterval r a b)) =ᵐ[P] fun ω => B r ω b - B r ω a) ∧
    ∃ I : (k : ℕ) → Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P,
      (∀ k, GreensCDRP.IsMultipleWienerIntegral P W k (I k)) ∧
    ∃ J : (k : ℕ) → SdMultipleIntegral P (fun f => W (S f)) k,
    ∃ hKsd : ∀ (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints),
        MemLp (sdChaosKernel k mn xy) 2
          (Measure.pi (fun _ : Fin k => sdNoiseMeasure)),
    ∃ hK : ∀ (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints),
        MemLp (stripChaosKernel k mn xy) 2 volume,
      (∀ (k : ℕ) (mn : LevelInterval) (xy : OrderedEndpoints),
        sdChaosTerm P k (J k) mn xy (hKsd k mn xy) =
          I k ((hK k mn xy).toLp (stripChaosKernel k mn xy))) ∧
      ∀ (γ : InverseTemperature) (mn : LevelInterval) (xy : OrderedEndpoints),
        ∃ hY : MemLp (fun ω => ySd (fun r => B r ω) γ mn xy) 2 P,
          HasSum (fun k => γ.1 ^ k •
            I k ((hK k mn xy).toLp (stripChaosKernel k mn xy)))
            (hY.toLp (fun ω => ySd (fun r => B r ω) γ mn xy)) :=
by
  exact StripChaos.exists_coupling P W hW

end KPZHorizon

end
