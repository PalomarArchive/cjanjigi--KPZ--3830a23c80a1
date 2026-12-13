module

public import GreensCDRP.Frozen.Assumptions.CICM
public import GreensCDRP.Frozen.Assumptions.CICMDistance
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.TerminalSuperposition
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib
import GreensCDRP.Frozen.Assumptions.MeasureToMeasurePartitionFunction
import GreensCDRP.Setting.Provider.ICMMDirac
import GreensCDRP.InitialConditions.PartitionFinite
import GreensCDRP.InitialConditions.DensityInitialLimit
import GreensCDRP.Topology.InitialDataNeighborhoods

/-!
# Initial-time continuity for CICM densities

The limit in `prop:IC:fcont` follows from the six density errors and the CICM
neighbourhood estimates (L9). Finiteness uses `prop:IC` (i) and `rem:ICMMdelta`.
-/

@[expose] public section
namespace GreensCDRP
open MeasureTheory
open scoped ENNReal
universe u

/-- `g(y) dy ∈ ICM` for `g ∈ CICM`. -/
private theorem withDensity_cicm_mem_icm (g : ↥cicm) :
    volume.withDensity (fun y => ENNReal.ofReal (g.1 y)) ∈ icm := by
  have hgm : Measurable fun y => ENNReal.ofReal (g.1 y) := g.2.1.measurable.ennreal_ofReal
  refine ⟨fun h0 => ?_, fun a ha => ?_⟩
  · have hpos : 0 < (volume.withDensity (fun y => ENNReal.ofReal (g.1 y))) Set.univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_pos_iff_support hgm]
      have hsupp : Function.support (fun y => ENNReal.ofReal (g.1 y)) = Set.univ :=
        Set.eq_univ_of_forall fun y => Function.mem_support.2
          (ENNReal.ofReal_pos.2 (g.2.2.1 y)).ne'
      rw [hsupp, Real.volume_univ]
      exact ENNReal.zero_lt_top
    rw [h0] at hpos
    simp at hpos
  · rw [lintegral_withDensity_eq_lintegral_mul _ hgm
      ((by fun_prop : Continuous fun y : ℝ => Real.exp (-(a * y ^ 2))).measurable.ennreal_ofReal)]
    refine lt_of_le_of_lt (le_of_eq (lintegral_congr fun y => ?_)) (g.2.2.2 a ha)
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (g.2.2.1 y).le, mul_comm]

private theorem measurePartition_dirac_right (z : C(↥timeOrderedQuadruples × ℝ, ℝ)) (β s t x : ℝ)
    (h : s < t) (μ : Measure ℝ) :
    measureToMeasurePartitionFunction z β s t h μ (Measure.dirac x) = superposition z β s t x h μ := by
  unfold measureToMeasurePartitionFunction
  rw [lintegral_dirac]

private theorem measurePartition_dirac_left (z : C(↥timeOrderedQuadruples × ℝ, ℝ)) (β s t x : ℝ)
    (h : s < t) (ζ : Measure ℝ) :
    measureToMeasurePartitionFunction z β s t h (Measure.dirac x) ζ = terminalSuperposition z β s t x h ζ := by
  unfold measureToMeasurePartitionFunction terminalSuperposition superposition
  refine lintegral_congr fun y => ?_
  rw [lintegral_dirac]

/-- Finiteness and uniform initial-time convergence for CICM densities, as in
`prop:IC:fcont`, simultaneously for both kernel orientations. -/
theorem isRnField_superposition_cicm_initial_limit :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P,
        (∀ (g : ↥cicm) (s t x β : ℝ) (h : s < t),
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
                (volume.withDensity (fun y => ENNReal.ofReal (g.1 y)))).toReal - f.1 x| < ε := by
  intro Ω _ P _ W hW Z hZ
  filter_upwards [isRnField_measurePartition_pos_lt_top Ω P W hW Z hZ,
    isRnField_superposition_density_limit Ω P W hW Z hZ] with ω hfin hlim
  refine ⟨fun g s t x β h => ?_, fun B K T hB hK hT f ε hε => ?_⟩
  · -- finiteness: `prop:IC` (i) with `rem:ICMMdelta`
    have hg := withDensity_cicm_mem_icm g
    obtain ⟨h1, h2⟩ := GreensCDRP.Provider.dirac_endpoints_mem_icmm x x _ _ hg hg 4
    have e1 := (hfin _ _ h1 s t β h).2
    have e2 := (hfin _ _ h2 s t β h).2
    rw [measurePartition_dirac_right] at e1
    rw [measurePartition_dirac_left] at e2
    exact ⟨e1, e2⟩
  · -- the limit: the six-term argument with the CICM neighbourhoods
    obtain ⟨δ₁, C₁, hδ₁, -, hmom⟩ := cicm_gaussian_moment_bounded_near f (1 / 2) (by norm_num)
    obtain ⟨R, η, δ₂, hη, hδ₂, hcore⟩ := hlim B K T hB hK hT f.1 f.2.1
      (fun y => (f.2.2.1 y).le) (f.2.2.2 (1 / 2) (by norm_num)) C₁ ε hε
    obtain ⟨δ₃, hδ₃, hclose⟩ := cicm_uniform_on_compact_near f R η hη
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃),
      fun g s t x β h hd hs ht hst hx hβ => ?_⟩
    have hd₁ : cicmDistance f g < δ₁ := lt_of_lt_of_le hd (min_le_left _ _)
    have hd₃ : cicmDistance f g < δ₃ :=
      lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _))
    have hst₂ : t - s < δ₂ := lt_of_lt_of_le hst ((min_le_right _ _).trans (min_le_left _ _))
    have hc := hcore g.1 g.2.1 (fun y => (g.2.2.1 y).le) (fun y hy => hclose g hd₃ y hy)
      (hmom g hd₁).le s t x β h hs ht hst₂ hx hβ
    exact ⟨hc.2.2.1, hc.2.2.2⟩

end GreensCDRP
end
