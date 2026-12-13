module

public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.MildSolution
public import GreensCDRP.Frozen.Assumptions.NoiseFiltration
public import GreensCDRP.Frozen.MildSolutions.BG.HasContinuousPathOn
public import GreensCDRP.Frozen.MildSolutions.BG.IsModificationOn
public import GreensCDRP.Frozen.MildSolutions.BG.IsIndistinguishableOn
public import GreensCDRP.Frozen.SHE.SheInitialData
public import GreensCDRP.Frozen.SHE.SheSolutionValue
public import GreensCDRP.SHE.SolutionFromDataAux
public import GreensCDRP.MildSolutions.Provider.SuperpositionMildICM
public import GreensCDRP.MildSolutions.Provider.NoiseFiltrationCompatible
public import GreensCDRP.InitialConditions.Provider.Holder
public import GreensCDRP.InitialConditions.ContinuousFromHolder
public import GreensCDRP.Chaos.Positivity.Positive

@[expose] public section

open MeasureTheory
open ProbabilityTheory

namespace GreensCDRP

/-- ZZf and eqn:SHE: deterministic data give the continuous mild solution. -/
theorem she_solution_from_deterministic_data_is_mild_general {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (β : ℝ) (hβ : 0 < β)
    (s : ℝ) (f : ℝ → ℝ) (hf : GreensCDRP.she_initial_data f) :
    (∀ (t : ℝ), s < t → ∀ y : ℝ,
      Integrable (fun x => GreensCDRP.heat (t - s) (y - x) * f x)) ∧
    ∃ U : ℝ → ℝ → Ω → ℝ,
      (∀ᵐ ω ∂P, ∀ (t : ℝ) (hst : s < t) (y : ℝ),
        GreensCDRP.she_solution_value (Z ω) β s t y hst f (U t y ω)) ∧
      GreensCDRP.IsMildSolution P W s (GreensCDRP.noiseFiltration P W s) β
        (fun t y _ => ∫ x : ℝ, GreensCDRP.heat (t - s) (y - x) * f x) U ∧
      (∀ᵐ ω ∂P, GreensCDRP.HasContinuousPathOn (Set.Ioi s) U ω) ∧
      ∀ V : ℝ → ℝ → Ω → ℝ,
        GreensCDRP.IsMildSolution P W s (GreensCDRP.noiseFiltration P W s) β
          (fun t y _ => ∫ x : ℝ, GreensCDRP.heat (t - s) (y - x) * f x) V →
        GreensCDRP.IsModificationOn P (Set.Ioi s) V U ∧
        ((∀ᵐ ω ∂P, GreensCDRP.HasContinuousPathOn (Set.Ioi s) V ω) →
          GreensCDRP.IsIndistinguishableOn P (Set.Ioi s) V U) := by
  have _ := hβ
  let μ := volume.withDensity (fun x => ENNReal.ofReal (f x))
  have hμ : μ ∈ icm := she_initial_data_withDensity_mem_icm f hf
  -- Apply the companion fixed-data mild characterization and uniqueness.
  obtain ⟨hint, hfinite, hmild⟩ := Provider.superposition_isMildSolution_of_mem_icm
    Ω P W hW Z hZ s β (noiseFiltration P W s)
    (Provider.isNoiseCompatible_noiseFiltration Ω P W hW s) μ hμ
  let U : ℝ → ℝ → Ω → ℝ := fun t y ω =>
    if hst : s < t then (superposition (Z ω) β s t y hst μ).toReal else 0
  have hU : ∀ (t : ℝ) (hst : s < t) (y : ℝ) (ω : Ω),
      U t y ω = (superposition (Z ω) β s t y hst μ).toReal := by
    intro t hst y ω
    exact dite_eq_left hst
  obtain ⟨hUmild, hUcont, hUunique⟩ := hmild U hU
  have hinit : (fun t y (_ : Ω) => ∫ x, heat (t - s) (y - x) ∂μ) =
      (fun t y (_ : Ω) => ∫ x, heat (t - s) (y - x) * f x) := by
    funext t y ω
    rw [integral_withDensity_eq_integral_toReal_smul₀ hf.1.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hf.2.1 _).le, smul_eq_mul, mul_comm]
  rw [hinit] at hUmild hUunique
  refine ⟨fun t hst y =>
    (she_initial_data_integrable_withDensity_iff f hf _).mp (hint t hst y),
    U, ?_, hUmild, hUcont, hUunique⟩
  -- Positivity and finiteness identify the physical density integral.
  filter_upwards [isRnField_ae_positive Ω P W hW Z hZ, hfinite] with ω hp hfin
  intro t hst y
  rw [hU t hst y ω]
  exact she_solution_value_of_pos_finite (Z ω) β s t y hst f hf
    (fun x => hp s x t y β hst.le) (hfin t hst y)

/-- ZZf and prop:IC: all data and temperatures have a unique readout on one event. -/
theorem she_solution_from_data_exists_general {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ f : ℝ → ℝ, GreensCDRP.she_initial_data f → ∀ β : ℝ, 0 < β →
      ∀ s : ℝ, ∃! U : C(Set.Ioi s × ℝ, ℝ),
        ∀ p : Set.Ioi s × ℝ,
          GreensCDRP.she_solution_value (Z ω) β s p.1.1 p.2 p.1.2 f (U p) := by
  -- Use the companion's common event of positivity, finiteness and Hölder bounds.
  filter_upwards [isRnField_ae_positive Ω P W hW Z hZ,
    Provider.superposition_holder_lt_top Ω P W hW Z hZ] with ω hp hh
  intro f hf β hβ s
  let μ := volume.withDensity (fun x => ENNReal.ofReal (f x))
  have hμ : μ ∈ icm := she_initial_data_withDensity_mem_icm f hf
  let V : ℝ → ℝ → ℝ := fun t y =>
    if hst : s < t then (superposition (Z ω) β s t y hst μ).toReal else 0
  have hV : ∀ (t : ℝ) (hst : s < t) (y : ℝ),
      V t y = (superposition (Z ω) β s t y hst μ).toReal := by
    intro t hst y
    exact dite_eq_left hst
  have hVc := continuousOn_superposition_of_holder (Z ω) μ
    (fun δ B K T hδ hB hK hT α γ η hα hγ hη =>
      ((hh μ μ hμ hμ).2 δ B K T hδ hB hK hT α γ η hα hγ hη).1) s β V hV
  let U : C(Set.Ioi s × ℝ, ℝ) := ⟨fun p => V p.1 p.2,
    hVc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd) (fun p => ⟨p.1.2, Set.mem_univ _⟩)⟩
  have hvalue : ∀ p : Set.Ioi s × ℝ,
      she_solution_value (Z ω) β s p.1.1 p.2 p.1.2 f (U p) := by
    intro p
    change she_solution_value (Z ω) β s p.1.1 p.2 p.1.2 f (V p.1 p.2)
    rw [hV p.1 p.1.2 p.2]
    exact she_solution_value_of_pos_finite (Z ω) β s p.1.1 p.2 p.1.2 f hf
      (fun x => hp s x p.1.1 p.2 β p.1.2.le)
      ((hh μ μ hμ hμ).1 s p.1.1 p.2 β p.1.2).1
  refine ⟨U, hvalue, fun Q hQ => ?_⟩
  -- The solution-value relation fixes every value of the continuous readout.
  ext p
  exact (hQ p).2.2.2.2.2.1.trans (hvalue p).2.2.2.2.2.1.symm

end GreensCDRP

end
