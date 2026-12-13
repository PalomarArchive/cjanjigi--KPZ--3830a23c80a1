module

public import KPZErgodicity.Frozen.Main.MarkovEvolution.RadonEvolution
public import KPZErgodicity.Frozen.AppendixC.Extension.SHEModel
import KPZErgodicity.Frozen.Main.Evolution.SheEvolutionCocycle
import GreensCDRP.Chaos.Positivity.Positive
import GreensCDRP.GaussianAdapters.HeatKernel
import Mathlib.Topology.Order.Compact

/-! Compact mass explosion and the absorbing state in `Sst` and `eq:Solsco`. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal NNReal

private theorem radonState_eq_cemetery_of_compact_mass
    (ν : Measure ℝ) (K : Set ℝ) (hK : IsCompact K) (hmass : ν K = ⊤) :
    radonState ν = AppendixD.cemetery := by
  classical
  have hbad : ¬ (IsFiniteMeasureOnCompacts ν ∧ ν.support = Set.univ) := by
    intro h
    let := h.1
    exact hK.measure_ne_top hmass
  exact dite_eq_right hbad

/-- `Sst`, `eq:Solsco`: infinite mass on a compact set sends the measure to the
cemetery, and positivity and Green composition propagate this explosion forward. -/
theorem compact_mass_explosion_absorbing_provider
    {Ω : Type*} [MeasurableSpace Ω] (M : AppendixCExtension.SHEModel Ω) :
    ∀ᵐ ω ∂M.probability, ∀ (μ : AppendixD.FullSupportMeasure)
      (r s t : ℝ) (hrs : r < s) (hst : s < t),
      (∃ K : Set ℝ, IsCompact K ∧
        sheEvolution (M.green ω) s r hrs.le μ.1.1 K = ⊤) →
      radonEvolution (M.green ω) ⟨(r, s), hrs.le⟩ (Sum.inl μ) = AppendixD.cemetery ∧
      radonEvolution (M.green ω) ⟨(r, t), (hrs.trans hst).le⟩ (Sum.inl μ) =
        AppendixD.cemetery := by
  let := M.isProbability
  -- Work on one event for Green positivity and the Tonelli composition identity.
  filter_upwards [GreensCDRP.isRnField_ae_positive
    Ω M.probability M.noise M.whiteNoise M.green M.rnField,
    she_evolution_cocycle M.probability M.noise M.whiteNoise M.green M.rnField]
    with ω hpositive hcomposition
  intro μ r s t hrs hst hexplosion
  obtain ⟨K, hK, hmass⟩ := hexplosion
  let ν := sheEvolution (M.green ω) s r hrs.le μ.1.1
  have hνK : ν K = ⊤ := hmass
  -- The first evolved measure cannot be finite on compact sets.
  have hfirst : radonState ν = AppendixD.cemetery :=
    radonState_eq_cemetery_of_compact_mass ν K hK hνK
  have hnonempty : K.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, measure_empty] at hνK
    exact ENNReal.zero_ne_top hνK
  -- At each terminal point the later Green kernel has a positive compact minimum.
  have hinfinite (x : ℝ) : GreensCDRP.superposition (M.green ω) 1 s t x hst ν = ⊤ := by
    let g : ℝ → ℝ := fun y => GreensCDRP.heat (t - s) (x - y) *
      M.green ω (⟨(s, y, t, x), hst.le⟩, 1)
    have hgcontinuous : Continuous g := by
      have hfield : Continuous fun y : ℝ =>
          M.green ω (⟨(s, y, t, x), hst.le⟩, (1 : ℝ)) := by fun_prop
      exact ((GreensCDRP.HeatKernel.continuous_heat_space (t - s)).comp
        (continuous_const.sub continuous_id)).mul hfield
    have hgpositive (y : ℝ) : 0 < g y :=
      mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hst) _)
        (hpositive s y t x 1 hst.le)
    obtain ⟨y₀, _, hmin⟩ := hK.exists_isMinOn hnonempty hgcontinuous.continuousOn
    have hc : ENNReal.ofReal (g y₀) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (hgpositive y₀)).ne'
    -- Integrating this lower bound over the exploding compact set gives infinity.
    apply top_unique
    calc
      ⊤ = ∫⁻ _ in K, ENNReal.ofReal (g y₀) ∂ν := by
        rw [setLIntegral_const, hνK, ENNReal.mul_top hc]
      _ ≤ ∫⁻ y in K, ENNReal.ofReal (g y) ∂ν :=
        setLIntegral_mono' hK.measurableSet fun y hy => ENNReal.ofReal_le_ofReal (hmin hy)
      _ ≤ ∫⁻ y, ENNReal.ofReal (g y) ∂ν := setLIntegral_le_lintegral _ _
      _ = GreensCDRP.superposition (M.green ω) 1 s t x hst ν := rfl
  -- The later density is infinite everywhere, so a fixed compact interval explodes.
  have hlater : sheEvolution (M.green ω) t s hst.le ν (Set.Icc 0 1) = ⊤ := by
    simp only [sheEvolution, GreensCDRP.initialMeasureEvolution, dite_eq_left hst,
      withDensity_apply _ measurableSet_Icc]
    simp_rw [hinfinite]
    rw [setLIntegral_const, Real.volume_Icc]
    norm_num
  -- Green composition identifies this measure with evolution directly from r.
  let : IsFiniteMeasureOnCompacts μ.1.1 := μ.1.2
  have hterminal : sheEvolution (M.green ω) t r (hrs.trans hst).le μ.1.1
      (Set.Icc 0 1) = ⊤ := by
    rw [← hcomposition μ.1.1 r s t hrs.le hst.le]
    exact hlater
  exact ⟨hfirst, radonState_eq_cemetery_of_compact_mass _ _ isCompact_Icc hterminal⟩

end KPZErgodicity

end
