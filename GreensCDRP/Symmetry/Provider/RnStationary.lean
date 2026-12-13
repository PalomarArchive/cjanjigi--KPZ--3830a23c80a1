module

public import GreensCDRP.Frozen.Assumptions.IsStationaryPath
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.S7Shear
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Tactic.FunProp
import GreensCDRP.Symmetry.RnFieldShear

/-! Proof of the frozen theorem in `GreensCDRP.Frozen.Symmetry.NormalizedGreenFieldTerminalPathStationaryOfShears`. -/

public section

namespace GreensCDRP.Provider

open MeasureTheory

universe u

theorem normalizedGreenField_terminal_path_stationary_of_shears :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
    ∀ (s y t β : ℝ) (h : s < t) (Θ : ℝ → Ω → Ω),
      (∀ ν : ℝ, MeasurePreserving (Θ ν) P P) →
      (∀ (ν : ℝ) (f g : Lp ℝ 2 (volume : Measure (ℝ × ℝ))),
        (g : ℝ × ℝ → ℝ) =ᵐ[volume] shearFun s ν (f : ℝ × ℝ → ℝ) →
        (fun ω => W f (Θ ν ω)) =ᵐ[P] W g) →
      IsStationaryPath P
        (fun ω => (⟨fun x => Z ω (⟨(s, y, t, x), h.le⟩, β),
          by fun_prop⟩ : C(ℝ, ℝ))) :=
  by
    intro Ω _ P _ W hW Z hZ s y t β h Θ hΘ hact
    let X (ω : Ω) : C(ℝ, ℝ) :=
      ⟨fun x => Z ω (⟨(s, y, t, x), h.le⟩, β), by fun_prop⟩
    change IsStationaryPath P X
    have hXm : Measurable X :=
      (ContinuousMap.continuous_precomp
        (⟨fun x => ((⟨(s, y, t, x), h.le⟩ : ↥timeOrderedQuadruples), β), by fun_prop⟩ :
          C(ℝ, ↥timeOrderedQuadruples × ℝ))).measurable.comp hZ.1
    refine ⟨hXm.aemeasurable, fun z => ?_⟩
    have hsh : Measurable (fun F : C(ℝ, ℝ) => F.comp (ContinuousMap.addRight z)) :=
      (ContinuousMap.continuous_precomp _).measurable
    let ν := z / (t - s)
    have hθ := hΘ ν
    have hid := rnField_shear_normalized_ae hW hZ s ν hθ (hact ν)
    have hae : (fun ω => (X (Θ ν ω)).comp (ContinuousMap.addRight z)) =ᵐ[P] X := by
      have hne := ne_of_gt (sub_pos.mpr h)
      filter_upwards [hid] with ω hω
      ext x
      change Z (Θ ν ω) (⟨(s, y, t, x + z), h.le⟩, β) = Z ω (⟨(s, y, t, x), h.le⟩, β)
      simpa only [ν, sub_self, mul_zero, add_zero, div_mul_cancel₀ z hne] using hω s y t x β h.le
    calc
      P.map (fun ω => (X ω).comp (ContinuousMap.addRight z)) =
          (P.map (Θ ν)).map (fun ω => (X ω).comp (ContinuousMap.addRight z)) := by rw [hθ.map_eq]
      _ = P.map ((fun ω => (X ω).comp (ContinuousMap.addRight z)) ∘ Θ ν) :=
        Measure.map_map (hsh.comp hXm) hθ.measurable
      _ = P.map X := Measure.map_congr hae

end GreensCDRP.Provider

end
