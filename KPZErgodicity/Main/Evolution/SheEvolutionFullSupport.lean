module

public import KPZErgodicity.Main.Evolution.Composition
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
public import KPZErgodicity.Frozen.AppendixD.FullSupportMeasure
import GreensCDRP.Chaos.Positivity.Positive
import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter Topology
open scoped ENNReal

/-- `Sst`, `eq:Solsco`: strict-time SHE evolution preserves full support on one event. -/
theorem she_evolution_full_support_ae {Ω : Type*} [MeasurableSpace Ω]
    (M : AppendixCExtension.SHEModel Ω) :
    ∀ᵐ ω ∂M.probability, ∀ (μ : AppendixD.FullSupportMeasure)
      (s t : ℝ) (hst : s < t),
      (sheEvolution (M.green ω) t s hst.le μ.1.1).support = Set.univ := by
  let := M.isProbability
  -- Green positivity holds simultaneously for all space-time arguments.
  filter_upwards [GreensCDRP.isRnField_ae_positive
    Ω M.probability M.noise M.whiteNoise M.green M.rnField] with ω hpositive
  intro μ s t hst
  let : IsFiniteMeasureOnCompacts μ.1.1 := μ.1.2
  have hmass : 0 < μ.1.1 Set.univ :=
    (Measure.mem_support_iff_forall (0 : ℝ)).mp
      (by rw [μ.2]; exact Set.mem_univ 0) Set.univ Filter.univ_mem
  -- Each superposition is positive because the initial measure charges the line.
  have hpos (x : ℝ) : 0 < GreensCDRP.superposition (M.green ω) 1 s t x hst μ.1.1 := by
    let g : ℝ → ℝ := fun y => GreensCDRP.heat (t - s) (x - y) *
      M.green ω (⟨(s, y, t, x), hst.le⟩, 1)
    have hg : Continuous g := by
      have hf : Continuous fun y : ℝ =>
          M.green ω (⟨(s, y, t, x), hst.le⟩, (1 : ℝ)) := by fun_prop
      exact ((GreensCDRP.HeatKernel.continuous_heat_space (t - s)).comp
        (continuous_const.sub continuous_id)).mul hf
    have hgp (y : ℝ) : 0 < g y :=
      mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hst) _)
        (hpositive s y t x 1 hst.le)
    change 0 < ∫⁻ y, ENNReal.ofReal (g y) ∂μ.1.1
    rw [lintegral_pos_iff_support hg.measurable.ennreal_ofReal]
    have hs : Function.support (fun y => ENNReal.ofReal (g y)) = Set.univ := by
      ext y
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (ENNReal.ofReal_pos.mpr (hgp y)).ne'
    rw [hs]
    exact hmass
  -- Every neighborhood contains an open set of positive Lebesgue measure.
  apply Set.eq_univ_of_forall
  intro x
  apply (Measure.mem_support_iff_forall x).mpr
  intro U hU
  obtain ⟨V, hVU, hVopen, hxV⟩ := mem_nhds_iff.mp hU
  have hmeas := measurable_superposition_density (M.green ω) s t hst μ.1.1
  have hVpos : 0 < volume V := hVopen.measure_pos volume ⟨x, hxV⟩
  have hsupport : Function.support
      (fun x => GreensCDRP.superposition (M.green ω) 1 s t x hst μ.1.1) = Set.univ := by
    ext y
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (hpos y).ne'
  have hevolve : 0 < sheEvolution (M.green ω) t s hst.le μ.1.1 V := by
    simp only [sheEvolution, GreensCDRP.initialMeasureEvolution, dite_eq_left hst,
      withDensity_apply _ hVopen.measurableSet]
    rw [setLIntegral_pos_iff hmeas, hsupport, Set.univ_inter]
    exact hVpos
  exact hevolve.trans_le (measure_mono hVU)

end KPZErgodicity

end
