module

public import GreensCDRP.Frozen.Assumptions.HeatKernel
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import GreensCDRP.Noise.RestartCompatible
import GreensCDRP.MildSolutions.RestartDatum
import GreensCDRP.MildSolutions.RestartGreen
import GreensCDRP.MildSolutions.SuperpositionBG
import GreensCDRP.Setting.Provider.RnFieldRegular
import GreensCDRP.Chaos.Provider.RnFieldAeEq
import GreensCDRP.GaussianAdapters.HeatKernel

/-! Green-function composition by restarting the mild equation and applying uniqueness
(`lem:ChaKol`, `lem:uniq`). -/

@[expose] public section
namespace GreensCDRP
open MeasureTheory
open scoped ENNReal
universe u

private theorem continuous_field_fixed (zf : C(↥timeOrderedQuadruples × ℝ, ℝ)) {α : Type*}
    [TopologicalSpace α] (g : α → ℝ × ℝ × ℝ × ℝ) (hg : Continuous g)
    (hmem : ∀ a, g a ∈ timeOrderedQuadruples) (β : ℝ) :
    Continuous (fun a => zf (⟨g a, hmem a⟩, β)) :=
  zf.continuous.comp ((hg.subtype_mk hmem).prodMk continuous_const)

/-- `(t, x) ↦ ρ(t − s, x − y) Z((s, y, t, x), β)` is continuous on `t > s`. -/
private theorem continuousOn_heat_mul_field_fixed {Ω : Type*}
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (ω : Ω) (s y β : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => if h : s < p.1 then
      heat (p.1 - s) (p.2 - y) * Z ω (⟨(s, y, p.1, p.2), h.le⟩, β) else 0)
      (Set.Ioi s ×ˢ Set.univ) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (fun p : ↥(Set.Ioi s ×ˢ (Set.univ : Set ℝ)) =>
      if h : s < p.1.1 then
        heat (p.1.1 - s) (p.1.2 - y) * Z ω (⟨(s, y, p.1.1, p.1.2), h.le⟩, β)
      else 0) = fun p =>
      (Real.sqrt (2 * Real.pi * (p.1.1 - s)))⁻¹ *
        Real.exp (-(p.1.2 - y) ^ 2 / (2 * (p.1.1 - s))) *
        Z ω (⟨(s, y, p.1.1, p.1.2), p.2.1.le⟩, β) := by
    funext p
    delta heat
    split
    · rw [Set.indicator_of_mem
        (show p.1.1 - s ∈ Set.Ioi 0 from sub_pos.2 p.2.1), mul_one]
    · rename_i h
      exact (h p.2.1).elim
  change Continuous (fun p : ↥(Set.Ioi s ×ˢ (Set.univ : Set ℝ)) =>
    if h : s < p.1.1 then
      heat (p.1.1 - s) (p.1.2 - y) * Z ω (⟨(s, y, p.1.1, p.1.2), h.le⟩, β) else 0)
  rw [heq]
  refine Continuous.mul ?_ (continuous_field_fixed (Z ω)
    (fun p : ↥(Set.Ioi s ×ˢ (Set.univ : Set ℝ)) => (s, y, p.1.1, p.1.2)) (by fun_prop)
    (fun p => p.2.1.le) β)
  have hd : ∀ p : ↥(Set.Ioi s ×ˢ (Set.univ : Set ℝ)), 2 * (p.1.1 - s) ≠ 0 := fun p =>
    mul_ne_zero (by norm_num) (sub_pos.2 p.2.1).ne'
  have hs : ∀ p : ↥(Set.Ioi s ×ˢ (Set.univ : Set ℝ)),
      Real.sqrt (2 * Real.pi * (p.1.1 - s)) ≠ 0 := fun p =>
    (Real.sqrt_pos.2 (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.2 p.2.1))).ne'
  exact ((Real.continuous_sqrt.comp (by fun_prop)).inv₀ hs).mul
    (Real.continuous_exp.comp (((by fun_prop : Continuous
      (fun p : ↥(Set.Ioi s ×ˢ (Set.univ : Set ℝ)) => -(p.1.2 - y) ^ 2))).div
      (by fun_prop) hd))

/-- The fixed-start Green composition identity of `lem:ChaKol`, with integrability,
on one event for all later endpoints. -/
theorem isRnField_integral_green_mul_green_fixed :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ (s y β r : ℝ) (hsr : s < r), β ≠ 0 →
      ∀ᵐ ω ∂P, ∀ (t x : ℝ) (hrt : r < t),
        Integrable (fun z =>
          (heat (t - r) (x - z) * Z ω (⟨(r, z, t, x), hrt.le⟩, β)) *
          (heat (r - s) (z - y) * Z ω (⟨(s, y, r, z), hsr.le⟩, β))) ∧
        heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), (hsr.trans hrt).le⟩, β) =
          ∫ z : ℝ,
            (heat (t - r) (x - z) * Z ω (⟨(r, z, t, x), hrt.le⟩, β)) *
            (heat (r - s) (z - y) * Z ω (⟨(s, y, r, z), hsr.le⟩, β)) :=
  by
  intro Ω _ P _ W hW Z hZ s y β r hsr hβ
  -- The restarted datum `f(z) = ρ(r − s, z − y) Z((s, y, r, z), β)` (H23).
  let f : Ω → C(ℝ, ℝ) := fun ω =>
    ⟨fun z => heat (r - s) (z - y) * Z ω (⟨(s, y, r, z), hsr.le⟩, β),
      ((HeatKernel.continuous_heat_space _).comp (continuous_id.sub continuous_const)).mul
        (continuous_field_fixed (Z ω) (fun z : ℝ => (s, y, r, z)) (by fun_prop)
          (fun _ => hsr.le) β)⟩
  obtain ⟨hfm, hfpos, hficm, hfbg⟩ :=
    isRnField_restart_datum Ω P W hW Z hZ s r y β hsr f (fun _ _ => rfl)
  -- The field `U(t,x) = ρ(t − s, x − y) Z((s, y, t, x), β)` restarted at `r` (H24).
  let U : ℝ → ℝ → Ω → ℝ := fun t x ω =>
    if h : s < t then heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β) else 0
  have hU : ∀ (t : ℝ) (hst : s < t) (x : ℝ) (ω : Ω),
      U t x ω = heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), hst.le⟩, β) := by
    intro t hst x ω
    simp only [U, hst, ↓reduceDIte]
  obtain ⟨-, hUmild⟩ := isMildSolution_green_restart Ω P W hW Z hZ s r y β hsr hβ U hU
  have hJ0 : (fun t x ω => ∫ z : ℝ, heat (t - r) (x - z) * U r z ω) =
      (fun t x ω => ∫ z : ℝ, heat (t - r) (x - z) * f ω z) := by
    funext t x ω
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [hU r hsr z ω]
    rfl
  rw [hJ0] at hUmild
  -- A7 for the restarted datum, from `r`, for the compatible past filtration (H22).
  have hG := isNoiseCompatible_noiseFiltration_restart Ω P W hW s r hsr.le
  obtain ⟨-, hfin, hV⟩ := isMildSolution_superposition_of_bg Ω P W hW Z hZ r β
    (fun t ht => noiseFiltration P W s t (hsr.le.trans ht)) hG f hfm hfpos hficm hfbg
  let V : ℝ → ℝ → Ω → ℝ := fun t x ω => if h : r < t then
    (superposition (Z ω) β r t x h ((volume : Measure ℝ).withDensity
      (fun z => ENNReal.ofReal (f ω z)))).toReal else 0
  obtain ⟨-, -, huniq⟩ := hV V (fun t h x ω => by simp only [V, h, ↓reduceDIte])
  have hUc : ∀ᵐ ω ∂P, ContinuousOn (fun p : ℝ × ℝ => U p.1 p.2 ω)
      (Set.Ioi r ×ˢ Set.univ) :=
    Filter.Eventually.of_forall fun ω => (continuousOn_heat_mul_field_fixed Z ω s y β).mono
      (Set.prod_mono (Set.Ioi_subset_Ioi hsr.le) le_rfl)
  have hind := (huniq U hUmild).2 hUc
  -- Positivity of the field, from the root and uniqueness of continuous modifications.
  obtain ⟨Z₀, hZ₀, -, ⟨I, -, V', U', -, hev⟩, -⟩ := GreensCDRP.Provider.exists_regular_normalizedGreenField Ω P W hW
  have hEq := GreensCDRP.Provider.isNormalizedGreenField_ae_eq_of_same_noise Ω P W hW Z Z₀ hZ hZ₀
  filter_upwards [hind, hfin, hEq, hev] with ω hω hfinω h1 h3
  have hpos : ∀ (s y t x β : ℝ) (h : s ≤ t), 0 < Z ω (⟨(s, y, t, x), h⟩, β) := by
    intro s y t x β h
    rw [h1]
    exact h3.2.2.2 s y t x β h
  intro t x hrt
  have hA : Continuous (fun z : ℝ => heat (t - r) (x - z) * Z ω (⟨(r, z, t, x), hrt.le⟩, β)) :=
    ((HeatKernel.continuous_heat_space _).comp (continuous_const.sub continuous_id)).mul
      (continuous_field_fixed (Z ω) (fun z : ℝ => (r, z, t, x)) (by fun_prop)
        (fun _ => hrt.le) β)
  have hgc : Continuous (fun z : ℝ =>
      (heat (t - r) (x - z) * Z ω (⟨(r, z, t, x), hrt.le⟩, β)) *
      (heat (r - s) (z - y) * Z ω (⟨(s, y, r, z), hsr.le⟩, β))) := hA.mul (f ω).continuous
  have hg0 : ∀ z : ℝ, 0 ≤ (heat (t - r) (x - z) * Z ω (⟨(r, z, t, x), hrt.le⟩, β)) *
      (heat (r - s) (z - y) * Z ω (⟨(s, y, r, z), hsr.le⟩, β)) := fun z =>
    mul_nonneg (mul_nonneg (HeatKernel.heat_nonneg _ _) (hpos _ _ _ _ _ _).le)
      (mul_nonneg (HeatKernel.heat_nonneg _ _) (hpos _ _ _ _ _ _).le)
  have hlin : superposition (Z ω) β r t x hrt ((volume : Measure ℝ).withDensity
      (fun z => ENNReal.ofReal (f ω z))) = ∫⁻ z : ℝ, ENNReal.ofReal
        ((heat (t - r) (x - z) * Z ω (⟨(r, z, t, x), hrt.le⟩, β)) *
          (heat (r - s) (z - y) * Z ω (⟨(s, y, r, z), hsr.le⟩, β))) := by
    unfold superposition
    rw [lintegral_withDensity_eq_lintegral_mul _ (f ω).continuous.measurable.ennreal_ofReal
      hA.measurable.ennreal_ofReal]
    refine lintegral_congr fun z => ?_
    rw [Pi.mul_apply, mul_comm, ← ENNReal.ofReal_mul
      (mul_nonneg (HeatKernel.heat_nonneg _ _) (hpos _ _ _ _ _ _).le)]
    rfl
  have hlt := hfinω t hrt x
  rw [hlin] at hlt
  refine ⟨⟨hgc.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hg0)).2 hlt⟩, ?_⟩
  rw [← hU t (hsr.trans hrt) x ω, hω t hrt x]
  simp only [V, hrt, ↓reduceDIte]
  rw [hlin, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg0)
    hgc.aestronglyMeasurable]

end GreensCDRP
end
