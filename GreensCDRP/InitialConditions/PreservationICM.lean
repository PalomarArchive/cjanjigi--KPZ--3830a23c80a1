module

public import GreensCDRP.Frozen.Assumptions.ICM
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.TerminalSuperposition
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib
import GreensCDRP.Continuity.RnPolynomialBounds
import GreensCDRP.Topology.ICM.Basic
import GreensCDRP.GaussianAdapters.HeatKernel
import GaussianAnalysis.HeatKernel.PolynomialGaussianSmoothing

/-! Preservation of ICM by superposition (`prop:IC:ICMpres`). -/

@[expose] public section
namespace GreensCDRP
open MeasureTheory
open scoped ENNReal
universe u

open ProbabilityTheory in
open scoped NNReal in
/-- The inner spatial integral in `prop:IC:ICMpres` is bounded by a Gaussian in the other variable
(Gaussian smoothing through the heat adapter). -/
private theorem lintegral_heat_poly_exp_le {τ a : ℝ} (hτ : 0 < τ) (ha : 0 < a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ v : ℝ,
      ∫⁻ u, ENNReal.ofReal (heat τ (u - v) * (1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ)) *
        Real.exp (-(a * u ^ 2))) ≤ ENNReal.ofReal (C * Real.exp (-(c * v ^ 2))) := by
  obtain ⟨C, c, hC, hc, h⟩ := GaussianAnalysis.lintegral_gaussianPDFReal_poly_exp_le ha hτ
  refine ⟨C, c, hC, hc, fun v => ?_⟩
  simp only [heat_eq_centered_gaussianPDFReal hτ]
  exact h (NNReal.mk τ hτ.le) le_rfl v

open ProbabilityTheory in
open scoped NNReal in
/-- The deterministic core of IC(ii): a continuous positive kernel with a heat-times-polynomial
upper bound maps `ICM` into `ICM` (`prop:IC:ICMpres`). -/
private theorem withDensity_mem_icm_of_kernel {K : ℝ → ℝ → ℝ}
    (hK : Continuous fun q : ℝ × ℝ => K q.1 q.2) (hpos : ∀ u v, 0 < K u v)
    {τ C : ℝ} (hτ : 0 < τ) (hC : 0 < C)
    (hup : ∀ u v, K u v ≤ C * (heat τ (u - v) * (1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ))))
    {μ : Measure ℝ} (hμ : μ ∈ icm) :
    volume.withDensity (fun u => ∫⁻ v, ENNReal.ofReal (K u v) ∂μ) ∈ icm := by
  have : SFinite μ := sFinite_of_mem_icm_union_zero (Or.inl hμ)
  have hKm : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (K q.1 q.2) :=
    hK.measurable.ennreal_ofReal
  have hFm : Measurable fun u => ∫⁻ v, ENNReal.ofReal (K u v) ∂μ :=
    hKm.lintegral_prod_right'
  have hFpos : ∀ u, 0 < ∫⁻ v, ENNReal.ofReal (K u v) ∂μ := by
    intro u
    have hm : Measurable fun v => ENNReal.ofReal (K u v) :=
      (hK.comp (Continuous.prodMk continuous_const continuous_id)).measurable.ennreal_ofReal
    rw [lintegral_pos_iff_support hm]
    have hsupp : Function.support (fun v => ENNReal.ofReal (K u v)) = Set.univ :=
      Set.eq_univ_of_forall fun v => Function.mem_support.2 (ENNReal.ofReal_pos.2 (hpos u v)).ne'
    rw [hsupp]
    exact Measure.measure_univ_pos.2 hμ.1
  refine ⟨?_, fun a ha => ?_⟩
  · intro h0
    have hpos' : 0 < (volume.withDensity (fun u => ∫⁻ v, ENNReal.ofReal (K u v) ∂μ))
        Set.univ := by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_pos_iff_support hFm]
      have hsupp : Function.support (fun u => ∫⁻ v, ENNReal.ofReal (K u v) ∂μ) = Set.univ :=
        Set.eq_univ_of_forall fun u => Function.mem_support.2 (hFpos u).ne'
      rw [hsupp, Real.volume_univ]
      exact ENNReal.zero_lt_top
    rw [h0] at hpos'
    simp at hpos'
  · obtain ⟨C₁, c, hC₁, hc, hbd⟩ := lintegral_heat_poly_exp_le hτ ha
    have hgm : Measurable fun u : ℝ => ENNReal.ofReal (Real.exp (-(a * u ^ 2))) :=
      (by fun_prop : Continuous fun u : ℝ => Real.exp (-(a * u ^ 2))).measurable.ennreal_ofReal
    have hjoint : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (C * (heat τ (q.1 - q.2) *
        (1 + |q.1| ^ (4 : ℝ) + |q.2| ^ (4 : ℝ)) * Real.exp (-(a * q.1 ^ 2)))) := by
      apply Measurable.ennreal_ofReal
      apply Continuous.measurable
      have hh := HeatKernel.continuous_heat_space τ
      have hr4 : Continuous fun w : ℝ => |w| ^ (4 : ℝ) :=
        continuous_abs.rpow_const fun _ => Or.inr (by norm_num)
      have he : Continuous fun q : ℝ × ℝ => Real.exp (-(a * q.1 ^ 2)) := by fun_prop
      exact continuous_const.mul (((hh.comp (continuous_fst.sub continuous_snd)).mul
        ((continuous_const.add (hr4.comp continuous_fst)).add (hr4.comp continuous_snd))).mul he)
    calc ∫⁻ u, ENNReal.ofReal (Real.exp (-(a * u ^ 2))) ∂volume.withDensity
          (fun u => ∫⁻ v, ENNReal.ofReal (K u v) ∂μ)
        = ∫⁻ u, (∫⁻ v, ENNReal.ofReal (K u v) ∂μ) *
            ENNReal.ofReal (Real.exp (-(a * u ^ 2))) :=
          lintegral_withDensity_eq_lintegral_mul _ hFm hgm
      _ = ∫⁻ u, ∫⁻ v, ENNReal.ofReal (K u v) *
            ENNReal.ofReal (Real.exp (-(a * u ^ 2))) ∂μ := by
          refine lintegral_congr fun u => ?_
          exact (lintegral_mul_const _
            (hK.comp (Continuous.prodMk continuous_const
              continuous_id)).measurable.ennreal_ofReal).symm
      _ ≤ ∫⁻ u, ∫⁻ v, ENNReal.ofReal (C * (heat τ (u - v) *
            (1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ)) * Real.exp (-(a * u ^ 2)))) ∂μ := by
          refine lintegral_mono fun u => lintegral_mono fun v => ?_
          rw [← ENNReal.ofReal_mul' (Real.exp_pos _).le]
          apply ENNReal.ofReal_le_ofReal
          calc K u v * Real.exp (-(a * u ^ 2))
              ≤ C * (heat τ (u - v) * (1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ))) *
                Real.exp (-(a * u ^ 2)) :=
                mul_le_mul_of_nonneg_right (hup u v) (Real.exp_pos _).le
            _ = C * (heat τ (u - v) * (1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ)) *
                Real.exp (-(a * u ^ 2))) := by ring
      _ = ∫⁻ v, ∫⁻ u, ENNReal.ofReal (C * (heat τ (u - v) *
            (1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ)) * Real.exp (-(a * u ^ 2)))) ∂volume ∂μ :=
          lintegral_lintegral_swap hjoint.aemeasurable
      _ ≤ ∫⁻ v, ENNReal.ofReal C * ENNReal.ofReal (C₁ * Real.exp (-(c * v ^ 2))) ∂μ := by
          refine lintegral_mono fun v => ?_
          calc ∫⁻ u, ENNReal.ofReal (C * (heat τ (u - v) *
                (1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ)) * Real.exp (-(a * u ^ 2))))
              = ∫⁻ u, ENNReal.ofReal C * ENNReal.ofReal (heat τ (u - v) *
                (1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ)) * Real.exp (-(a * u ^ 2))) :=
                lintegral_congr fun u => ENNReal.ofReal_mul hC.le
            _ = ENNReal.ofReal C * ∫⁻ u, ENNReal.ofReal (heat τ (u - v) *
                (1 + |u| ^ (4 : ℝ) + |v| ^ (4 : ℝ)) * Real.exp (-(a * u ^ 2))) :=
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
            _ ≤ ENNReal.ofReal C * ENNReal.ofReal (C₁ * Real.exp (-(c * v ^ 2))) := by
                gcongr
                exact hbd v
      _ = ENNReal.ofReal C * ENNReal.ofReal C₁ *
            ∫⁻ v, ENNReal.ofReal (Real.exp (-(c * v ^ 2))) ∂μ := by
          rw [← lintegral_const_mul' _ _ (by finiteness)]
          refine lintegral_congr fun v => ?_
          rw [ENNReal.ofReal_mul hC₁.le, mul_assoc]
      _ < ∞ := ENNReal.mul_lt_top (by finiteness) (hμ.2 c hc)

open ProbabilityTheory in
open scoped NNReal in
/-- `prop:IC:ICMpres`: forward and terminal superposition preserve ICM on one common event. -/
theorem isRnField_superposition_withDensity_mem_icm :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ μ ζ : Measure ℝ, μ ∈ icm → ζ ∈ icm →
        ∀ (s t β : ℝ) (h : s < t),
          volume.withDensity (fun x => superposition (Z ω) β s t x h μ) ∈ icm ∧
          volume.withDensity (fun y => terminalSuperposition (Z ω) β s t y h ζ) ∈ icm := by
  intro Ω _ P _ W hW Z hZ
  filter_upwards [isRnField_poly_bounds_ae Ω P W hW Z hZ] with ω hω
  intro μ ζ hμ hζ s t β h
  have hτ : 0 < t - s := sub_pos.2 h
  set T : ℝ := max |s| |t| + 1 with hT_def
  obtain ⟨C, hC, hCb⟩ := hω T (|β| + 1) (by positivity) (by positivity)
  have hsT : s ∈ Set.Icc (-T) T :=
    ⟨by linarith [neg_abs_le s, le_max_left |s| |t|],
      by linarith [le_abs_self s, le_max_left |s| |t|]⟩
  have htT : t ∈ Set.Icc (-T) T :=
    ⟨by linarith [neg_abs_le t, le_max_right |s| |t|],
      by linarith [le_abs_self t, le_max_right |s| |t|]⟩
  have hβB : β ∈ Set.Icc (-(|β| + 1)) (|β| + 1) :=
    ⟨by linarith [neg_abs_le β], by linarith [le_abs_self β]⟩
  have hb := fun y x => hCb s y t x β h.le hsT htT hβB
  have hZpos : ∀ y x, 0 < Z ω (⟨(s, y, t, x), h.le⟩, β) := fun y x =>
    lt_of_lt_of_le (by positivity) (hb y x).1
  have hZc : Continuous fun q : ℝ × ℝ => Z ω (⟨(s, q.2, t, q.1), h.le⟩, β) := by fun_prop
  have hZc' : Continuous fun q : ℝ × ℝ => Z ω (⟨(s, q.1, t, q.2), h.le⟩, β) := by fun_prop
  have hheat := HeatKernel.continuous_heat_space (t - s)
  refine ⟨?_, ?_⟩
  · refine withDensity_mem_icm_of_kernel
      (K := fun x y => heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β))
      (by fun_prop) (fun x y => mul_pos (HeatKernel.heat_pos hτ _) (hZpos y x)) hτ hC
      (fun x y => ?_) hμ
    calc heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)
        ≤ heat (t - s) (x - y) * (C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hb y x).2 (HeatKernel.heat_pos hτ _).le
      _ = C * (heat (t - s) (x - y) * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))) := by ring
  · refine withDensity_mem_icm_of_kernel
      (K := fun y x => heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β))
      (by fun_prop) (fun y x => mul_pos (HeatKernel.heat_pos hτ _) (hZpos y x)) hτ hC
      (fun y x => ?_) hζ
    have hsym : heat (t - s) (x - y) = heat (t - s) (y - x) := heat_sub_comm _ _ _
    calc heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), h.le⟩, β)
        ≤ heat (t - s) (x - y) * (C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hb y x).2 (HeatKernel.heat_pos hτ _).le
      _ = C * (heat (t - s) (y - x) * (1 + |y| ^ (4 : ℝ) + |x| ^ (4 : ℝ))) := by
          rw [hsym]
          ring

end GreensCDRP
end
