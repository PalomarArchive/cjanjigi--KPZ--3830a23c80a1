module

public import KPZErgodicity.Frozen.Main.HeightEvolution.BorelHeight
public import KPZErgodicity.Frozen.Main.HeightEvolution.HeightInitialMeasure
public import KPZErgodicity.Frozen.Main.HeightEvolution.IsHeightEvolutionAt
public import KPZErgodicity.Frozen.Main.HeightEvolution.IsHeightEvolution

public import KPZErgodicity.Main.Evolution.MeasureFlow
public import KPZErgodicity.Main.Evolution.Composition
public import KPZErgodicity.Main.Evolution.MildIdentification
public import GreensCDRP.InitialConditions.Provider.Preservation
public import GreensCDRP.Frozen.Assumptions.CKPZ
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-! # Guarded Hopf--Cole evolution for the KPZ main body

Source: KPZ resubmission
pin SHA-256 48e06978df2a1443039e5c79f1173d34ca79ca68ba763907daafe39afadb9426,
`sec:KPZ`, `eq:genKPZ`, and the Gaussian growth class following that display.
Applies KM-E3. The continuous class is the sealed GreensCDRP.ckpz, and its
continuous-state evolution and topology are supplied by kpz_height_continuous_ae.
Here the initial height can be any Borel function satisfying the printed Gaussian
integrability tests, expressed by GreensCDRP.she_initial_data on its exponential.
The Green field is GreensCDRP.sheGreen z 1. A real output is described only on
its finite positive domain, including Borel inputs outside the nonexplosive
class when their mass at the specified point is finite. No choice of a
characterized object is made. No additional erratum or open question.
-/

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal


example : BorelHeight = {f : ℝ → ℝ // Measurable f} := rfl


example (f : BorelHeight) : heightInitialMeasure f =
    volume.withDensity (fun x => ENNReal.ofReal (Real.exp (f.val x))) := rfl


example (z : GreensCDRP.NormalizedGreenFunction) (t y s : ℝ) (hst : s ≤ t)
    (f : BorelHeight) (hgt : ℝ) : is_height_evolution_at z t y s hst f hgt ↔
      if h : s = t then hgt = f.val y else
        Integrable (fun x => GreensCDRP.sheGreen z 1
          ⟨(s, x, t, y), lt_of_le_of_ne hst h⟩ *
          Real.exp (f.val x)) ∧
        0 < GreensCDRP.superposition z 1 s t y (lt_of_le_of_ne hst h)
          (heightInitialMeasure f) ∧
        GreensCDRP.superposition z 1 s t y (lt_of_le_of_ne hst h)
          (heightInitialMeasure f) < ⊤ ∧
        hgt = Real.log
          (GreensCDRP.superposition z 1 s t y (lt_of_le_of_ne hst h)
            (heightInitialMeasure f)).toReal := by
  classical
  rfl


example (z : GreensCDRP.NormalizedGreenFunction) (t s : ℝ) (hst : s ≤ t)
    (f : BorelHeight) (g : ℝ → ℝ) : is_height_evolution z t s hst f g ↔
      ∀ y : ℝ, is_height_evolution_at z t y s hst f (g y) := Iff.rfl

/-! ### The nonexplosive domain and `eq:genKPZ` -/

/-- `eq:genKPZ`: the printed Borel growth class is exactly the class for which
the exponential initial measure belongs to the sealed SHE state space. -/
theorem height_initial_data_iff_exp_mem_icm_provider (f : BorelHeight) :
    GreensCDRP.she_initial_data (fun x => Real.exp (f.val x)) ↔
      heightInitialMeasure f ∈ GreensCDRP.icm := by
  constructor
  · exact GreensCDRP.she_initial_data_withDensity_mem_icm _
  · intro hμ
    refine ⟨(Real.measurable_exp.comp f.property).aemeasurable,
      fun x => Real.exp_pos _, fun a ha => ?_⟩
    have hfinite := hμ.2 a ha
    change (∫⁻ x, ENNReal.ofReal (Real.exp (-(a * x ^ 2)))
      ∂(volume.withDensity (fun x => ENNReal.ofReal (Real.exp (f.val x))))) < ⊤ at hfinite
    have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (f.val x))) :=
      (Real.measurable_exp.comp f.property).ennreal_ofReal
    have hw : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-(a * x ^ 2)))) := by
      fun_prop
    rw [lintegral_withDensity_eq_lintegral_mul volume hm hw] at hfinite
    have heq : (fun x : ℝ => ENNReal.ofReal (Real.exp (f.val x)) *
        ENNReal.ofReal (Real.exp (-(a * x ^ 2)))) =
        (fun x => ENNReal.ofReal (Real.exp (-(a * x ^ 2)) * Real.exp (f.val x))) := by
      funext x
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    change (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (f.val x)) *
      ENNReal.ofReal (Real.exp (-(a * x ^ 2)))) < ⊤ at hfinite
    rw [heq] at hfinite
    exact ⟨((by fun_prop : Measurable (fun x : ℝ => Real.exp (-(a * x ^ 2)))).mul
      (Real.measurable_exp.comp f.property)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x =>
        (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le)).mpr hfinite⟩

/-- `eq:genKPZ`: on one event, every nonexplosive Borel initial height has a
unique physical height at every nonnegative duration. At positive duration that
height is in the existing continuous Gaussian-integrable height class. -/
-- ERRATUM KM-E3: preserve initial data at equality; real positive-time output is guarded.
theorem height_evolution_existsUnique_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ f : BorelHeight,
      GreensCDRP.she_initial_data (fun x => Real.exp (f.val x)) →
      ∀ (s t : ℝ) (hst : s ≤ t),
        (∃! g : ℝ → ℝ, is_height_evolution (Z ω) t s hst f g) ∧
        (s < t → ∀ g : ℝ → ℝ, is_height_evolution (Z ω) t s hst f g →
          g ∈ GreensCDRP.ckpz) := by
  classical
  -- The companion results supply one event for all data and preservation of ICM.
  filter_upwards [GreensCDRP.she_solution_from_data_exists_general P W hW Z hZ,
    GreensCDRP.Provider.superposition_withDensity_mem_icm Ω P W hW Z hZ] with ω hsol hpres
  intro f hf s t hst
  by_cases heq : s = t
  · subst t
    constructor
    · refine ⟨f.val, ?_, ?_⟩
      · intro y
        simp only [is_height_evolution_at, ↓reduceDIte]
      · intro g hg
        funext y
        simpa only [is_height_evolution_at, ↓reduceDIte] using hg y
    · intro hlt
      exact (lt_irrefl s hlt).elim
  · have hlt : s < t := lt_of_le_of_ne hst heq
    -- Superposition is continuous and finite positive before taking its logarithm.
    obtain ⟨U, hU, _⟩ := hsol _ hf 1 zero_lt_one s
    let V : ℝ → ℝ := fun y => U (⟨t, hlt⟩, y)
    have hvalue (y : ℝ) := hU (⟨t, hlt⟩, y)
    have hpos (y : ℝ) : 0 < V y := (hvalue y).2.2.2.2.1
    have hmass (y : ℝ) : V y =
        (GreensCDRP.superposition (Z ω) 1 s t y hlt (heightInitialMeasure f)).toReal :=
      (hvalue y).2.2.2.2.2.1
    have hlog : is_height_evolution (Z ω) t s hst f (fun y => Real.log (V y)) := by
      intro y
      rw [is_height_evolution_at, dite_eq_right heq]
      exact ⟨(hvalue y).2.2.2.1, (hvalue y).2.1, (hvalue y).2.2.1,
        congrArg Real.log (hmass y)⟩
    have hunique : ∀ g : ℝ → ℝ, is_height_evolution (Z ω) t s hst f g →
        g = fun y => Real.log (V y) := by
      intro g hg
      funext y
      have hy := hg y
      rw [is_height_evolution_at, dite_eq_right heq] at hy
      exact hy.2.2.2.trans (congrArg Real.log (hmass y)).symm
    refine ⟨⟨_, hlog, hunique⟩, fun _ g hg => ?_⟩
    rw [hunique g hg]
    -- ICM preservation is precisely the Gaussian integrability test after exp-log.
    have hμ := (height_initial_data_iff_exp_mem_icm_provider f).mp hf
    have hpreserved := (hpres (heightInitialMeasure f) (heightInitialMeasure f)
      hμ hμ s t 1 hlt).1
    have hdensity : (fun y => GreensCDRP.superposition (Z ω) 1 s t y hlt
        (heightInitialMeasure f)) = (fun y => ENNReal.ofReal (V y)) := by
      funext y
      rw [hmass y]
      exact (ENNReal.ofReal_toReal (hvalue y).2.2.1.ne).symm
    refine ⟨?_, fun a ha => ?_⟩
    · have hc : Continuous V := U.continuous.comp (continuous_const.prodMk continuous_id)
      exact hc.log (fun y => (hpos y).ne')
    · have hfinite := hpreserved.2 a ha
      have hc : Continuous V := U.continuous.comp (continuous_const.prodMk continuous_id)
      have hm : Measurable (fun y => ENNReal.ofReal (V y)) := hc.measurable.ennreal_ofReal
      have hw : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (-(a * x ^ 2)))) := by
        fun_prop
      rw [hdensity, lintegral_withDensity_eq_lintegral_mul volume hm hw] at hfinite
      simp only [Real.exp_log (hpos _)]
      convert hfinite using 1
      apply lintegral_congr
      intro y
      change ENNReal.ofReal (Real.exp (-(a * y ^ 2)) * V y) =
        ENNReal.ofReal (V y) * ENNReal.ofReal (Real.exp (-(a * y ^ 2)))
      rw [← ENNReal.ofReal_mul (hpos y).le, mul_comm]

end KPZErgodicity

end
