module

public import KPZErgodicity.Main.Evolution.MeasureFlow
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import GreensCDRP.Noise.SpaceTimeNoise
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.InitialConditions.Provider.Semigroup
public import GreensCDRP.GaussianAdapters.HeatKernel
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

/-! Composition of the physical measure flow (`eq:CK`, `CK`, `CK8`).
The sealed scalar semigroup supplies kernel composition and Tonelli; the
measure adapter retains extended densities and identity at equal times (KM-E2).
-/

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

/-- `CK`: the extended superposition density is measurable in its terminal point. -/
theorem measurable_superposition_density
    (z : GreensCDRP.NormalizedGreenFunction) (s t : ℝ) (hst : s < t)
    (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] :
    Measurable (fun x => GreensCDRP.superposition z 1 s t x hst μ) := by
  have hgreen : Continuous fun q : ℝ × ℝ =>
      z (⟨(s, q.2, t, q.1), hst.le⟩, (1 : ℝ)) := by fun_prop
  have hheat := GreensCDRP.HeatKernel.continuous_heat_space (t - s)
  have hkernel : Measurable fun q : ℝ × ℝ => ENNReal.ofReal
      (GreensCDRP.heat (t - s) (q.1 - q.2) *
        z (⟨(s, q.2, t, q.1), hst.le⟩, (1 : ℝ))) :=
    ((hheat.comp (continuous_fst.sub continuous_snd)).mul hgreen).measurable.ennreal_ofReal
  exact hkernel.lintegral_prod_right

/-- `CK8`: composition of the physical measure flow, including equal times.
The initial measure is locally finite as in the source; no finiteness is imposed
on the intermediate measure. Kernel and positive-time scalar composition are
reused from their sealed companion anchors. -/
-- ERRATUM KM-E2: order the times r ≤ s ≤ t, using extended composition and identity branches.
theorem she_evolution_cocycle_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (μ : Measure ℝ) [IsLocallyFiniteMeasure μ],
      ∀ (r s t : ℝ) (hrs : r ≤ s) (hst : s ≤ t),
        sheEvolution (Z ω) t s hst (sheEvolution (Z ω) s r hrs μ) =
          sheEvolution (Z ω) t r (hrs.trans hst) μ := by
  classical
  -- `eq:CK` and Tonelli give the sealed scalar identity `CK` on one event.
  filter_upwards [GreensCDRP.Provider.superposition_semigroup Ω P W hW Z hZ] with ω hω
  intro μ _ r s t hrs hst
  -- KM-E2: each coincident-time branch is the identity measure map.
  by_cases hrs' : r < s
  · by_cases hst' : s < t
    · have hrt : r < t := hrs'.trans hst'
      simp only [sheEvolution, GreensCDRP.initialMeasureEvolution,
        dite_eq_left hrs', dite_eq_left hst', dite_eq_left hrt]
      -- `CK8`: rewrite the intermediate density measure, allowing infinite values.
      congr 1
      funext x
      have hdensity := measurable_superposition_density (Z ω) r s hrs' μ
      have hgreen : Continuous fun y : ℝ =>
          Z ω (⟨(s, y, t, x), hst'.le⟩, (1 : ℝ)) := by fun_prop
      have hkernel : Measurable fun y : ℝ => ENNReal.ofReal
          (GreensCDRP.heat (t - s) (x - y) *
            Z ω (⟨(s, y, t, x), hst'.le⟩, (1 : ℝ))) :=
        (((GreensCDRP.HeatKernel.continuous_heat_space (t - s)).comp
          (continuous_const.sub continuous_id)).mul hgreen).measurable.ennreal_ofReal
      rw [GreensCDRP.superposition,
        lintegral_withDensity_eq_lintegral_mul volume hdensity hkernel]
      exact (lintegral_congr (fun y => mul_comm _ _)).trans
        (hω μ r 0 t x 1 s hrs' hst').1.symm
    · have heq : s = t := le_antisymm hst (le_of_not_gt hst')
      subst t
      simp only [sheEvolution, GreensCDRP.initialMeasureEvolution, lt_self_iff_false,
        dite_false, dite_eq_left hrs']
  · have heq : r = s := le_antisymm hrs (le_of_not_gt hrs')
    subst s
    simp only [sheEvolution, GreensCDRP.initialMeasureEvolution, lt_self_iff_false, dite_false]

end KPZErgodicity

end
