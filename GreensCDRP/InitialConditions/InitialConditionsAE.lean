module

public import GreensCDRP.Frozen.Assumptions.CICM
public import GreensCDRP.Frozen.Assumptions.CICMDistance
public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import GreensCDRP.Frozen.Assumptions.TimeSpaceInverseTemperatureHolderSeminorm
public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.ICMDistanceFamily
public import GreensCDRP.Frozen.Assumptions.ICMM
public import GreensCDRP.Frozen.Assumptions.ICMTestFamily
public import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.TerminalSuperposition
public import GreensCDRP.Frozen.Assumptions.TimeSpaceTripleGapBox
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import GreensCDRP.InitialConditions.PartitionFinite
public import GreensCDRP.InitialConditions.PreservationICM
public import GreensCDRP.InitialConditions.GaussianExplosion
public import GreensCDRP.InitialConditions.SuperpositionHolder
public import GreensCDRP.InitialConditions.SuperpositionSemigroup
public import GreensCDRP.InitialConditions.CICMInitialLimit
public import GreensCDRP.InitialConditions.ICMInitialLimit

/-! HR own-name counterpart of superposition_initial_conditions_ae. Source: GreensCDRP/Frozen/InitialConditions/Combined.lean; printed route and unresolved obligations are in notes.md. -/

public section
namespace GreensCDRP
open MeasureTheory
open scoped ENNReal
universe u

theorem isRnField_superposition_initial_conditions_ae :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P,
        (∀ μ ζ : Measure ℝ, (μ, ζ) ∈ icmm 4 →
          ∀ (s t β : ℝ) (h : s < t),
            0 < measureToMeasurePartitionFunction (Z ω) β s t h μ ζ ∧
            measureToMeasurePartitionFunction (Z ω) β s t h μ ζ < ∞) ∧
        (∀ μ ζ : Measure ℝ, μ ∈ icm → ζ ∈ icm →
          ∀ (s t β : ℝ) (h : s < t),
            volume.withDensity (fun x => superposition (Z ω) β s t x h μ) ∈ icm ∧
            volume.withDensity (fun y => terminalSuperposition (Z ω) β s t y h ζ) ∈ icm) ∧
        (∀ (μ ζ : Measure ℝ)
          [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ζ],
          μ ≠ 0 → ζ ≠ 0 → ∀ (s t : ℝ) (h : s < t),
          ENNReal.ofReal (1 / (2 * (t - s))) <
            (⨆ (a : ℝ) (_ : 0 < a)
              (_ : (∫⁻ y : ℝ, ENNReal.ofReal (Real.exp (-(a * y ^ 2))) ∂μ) = ∞ ∨
                (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(a * x ^ 2))) ∂ζ) = ∞),
              ENNReal.ofReal a) →
            ∀ β : ℝ, measureToMeasurePartitionFunction (Z ω) β s t h μ ζ = ∞) ∧
        (∀ μ ζ : Measure ℝ, μ ∈ icm → ζ ∈ icm →
          (∀ (s t x β : ℝ) (h : s < t),
            superposition (Z ω) β s t x h μ < ∞ ∧
            terminalSuperposition (Z ω) β s t x h ζ < ∞) ∧
          ∀ δ B K T : ℝ, 0 < δ → 0 < B → 0 < K → 0 < T →
          ∀ α γ η : ℝ, α ∈ Set.Ioo 0 (1 / 4) → γ ∈ Set.Ioo 0 (1 / 2) →
            η ∈ Set.Ioo 0 1 →
            let Γ := timeSpaceTripleGapBox T K δ ×ˢ Set.Icc (-B) B
            timeSpaceInverseTemperatureHolderSeminorm α γ η Γ (fun p =>
              (superposition (Z ω) p.1.2 p.1.1.1 p.1.1.2.1 p.1.1.2.2
                p.2.1.1 μ).toReal) < ∞ ∧
            timeSpaceInverseTemperatureHolderSeminorm α γ η Γ (fun p =>
              (terminalSuperposition (Z ω) p.1.2 p.1.1.1 p.1.1.2.1 p.1.1.2.2
                p.2.1.1 ζ).toReal) < ∞) ∧
        (∀ (μ : Measure ℝ) [IsLocallyFiniteMeasure μ],
          ∀ (s y t x β r : ℝ) (hsr : s < r) (hrt : r < t),
            superposition (Z ω) β s t x (hsr.trans hrt) μ =
              (∫⁻ z : ℝ, ENNReal.ofReal
                (heat (t - r) (x - z) * Z ω (⟨(r, z, t, x), hrt.le⟩, β)) *
                  superposition (Z ω) β s r z hsr μ) ∧
            terminalSuperposition (Z ω) β s t y (hsr.trans hrt) μ =
              (∫⁻ z : ℝ, terminalSuperposition (Z ω) β r t z hrt μ *
                ENNReal.ofReal (heat (r - s) (z - y) *
                  Z ω (⟨(s, y, r, z), hsr.le⟩, β)))) ∧
        ((∀ (g : ↥cicm) (s t x β : ℝ) (h : s < t),
            superposition (Z ω) β s t x h
              (volume.withDensity (fun y => ENNReal.ofReal (g.1 y))) < ∞ ∧
            terminalSuperposition (Z ω) β s t x h
              (volume.withDensity (fun y => ENNReal.ofReal (g.1 y))) < ∞) ∧
          ∀ B K T : ℝ, 0 < B → 0 < K → 0 < T → ∀ f : ↥cicm,
            ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
              ∀ (g : ↥cicm) (s t x β : ℝ) (h : s < t),
                cicmDistance f g < δ → s ∈ Set.Icc (-T) T → t ∈ Set.Icc (-T) T →
                t - s < δ → x ∈ Set.Icc (-K) K → β ∈ Set.Icc (-B) B →
                |(terminalSuperposition (Z ω) β s t x h
                  (volume.withDensity (fun y => ENNReal.ofReal (g.1 y)))).toReal - f.1 x| < ε ∧
                |(superposition (Z ω) β s t x h
                  (volume.withDensity (fun y => ENNReal.ofReal (g.1 y)))).toReal - f.1 x| < ε) ∧
        (∀ T B : ℝ, 0 < T → 0 < B → ∀ μ : ↥icm,
          ∀ f : ℝ → ℝ, Continuous f →
            (∃ A a : ℝ, 0 < A ∧ 0 < a ∧
              ∀ x : ℝ, 0 ≤ f x ∧ f x ≤ A * Real.exp (-(a * x ^ 2))) →
            Integrable f μ.1 ∧
            (∀ (ζ : ↥icm) (s t β : ℝ) (h : s < t),
              let ν := volume.withDensity (fun x => ENNReal.ofReal (f x))
              measureToMeasurePartitionFunction (Z ω) β s t h ζ.1 ν < ∞ ∧
              measureToMeasurePartitionFunction (Z ω) β s t h ν ζ.1 < ∞) ∧
            ∀ φ : {φ : ℕ → ℝ → ℝ // IsICMTestFamily φ},
              ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
                ∀ (ζ : ↥icm) (s t β : ℝ) (h : s < t),
                  icmDistanceFamily φ ⟨μ.1, Or.inl μ.2⟩ ⟨ζ.1, Or.inl ζ.2⟩ < δ →
                  s ∈ Set.Icc (-T) T → t ∈ Set.Icc (-T) T → t - s < δ →
                  β ∈ Set.Icc (-B) B →
                  let ν := volume.withDensity (fun x => ENNReal.ofReal (f x))
                  |(measureToMeasurePartitionFunction (Z ω) β s t h ζ.1 ν).toReal - (∫ y, f y ∂μ.1)| < ε ∧
                  |(measureToMeasurePartitionFunction (Z ω) β s t h ν ζ.1).toReal - (∫ x, f x ∂μ.1)| < ε) :=
  by
    intro Ω mΩ P hP W hW Z hZ
    filter_upwards [isRnField_measurePartition_pos_lt_top Ω P W hW Z hZ,
      isRnField_superposition_withDensity_mem_icm Ω P W hW Z hZ,
      isRnField_measurePartition_eq_top_of_gaussian_threshold Ω P W hW Z hZ,
      isRnField_superposition_holder_lt_top Ω P W hW Z hZ,
      isRnField_superposition_semigroup Ω P W hW Z hZ,
      isRnField_superposition_cicm_initial_limit Ω P W hW Z hZ,
      isRnField_measurePartition_icm_initial_limit Ω P W hW Z hZ] with ω h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

end GreensCDRP
end
