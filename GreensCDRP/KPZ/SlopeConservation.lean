module

public import GreensCDRP.Frozen.Assumptions.AsymptoticSlopeClass
public import GreensCDRP.Frozen.Assumptions.TimeOrderedQuadruples
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import GreensCDRP.Frozen.Assumptions.Superposition
public import GreensCDRP.Frozen.Assumptions.TerminalSuperposition
public import GreensCDRP.Frozen.Assumptions.WhiteNoise
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity

import GreensCDRP.Continuity.RnPolynomialBounds
import GreensCDRP.Convergence.SuperpositionReadouts
import GreensCDRP.GaussianAdapters.HeatKernel
import GreensCDRP.KPZ.AsymptoticSlopeData
import GreensCDRP.KPZ.SlopeSandwich
import GreensCDRP.WalshChaos.ChaosSumScaling
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Conservation of the asymptotic slopes

Proof of `prop:cons` (arXiv:2208.11255v3). The initial density is
`exp f` (L17). The normalized kernel is bounded above and below on a single event.
The deterministic Gaussian sandwich applies to the two orientations after using the
symmetry of the heat kernel for the backward superposition.
-/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

universe u

private theorem lintegral_heat_exp_density (τ : ℝ) (hτ : 0 < τ) (x : ℝ)
    (f k : ℝ → ℝ) (hf : Measurable f) (hk : Measurable k) :
    (∫⁻ y : ℝ, ENNReal.ofReal (heat τ (x - y) * k y)
      ∂volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f y)))) =
      ∫⁻ y : ℝ, ENNReal.ofReal (gaussianPDFReal 0 (NNReal.mk τ hτ.le) (x - y) *
        k y * Real.exp (f y)) := by
  let v := NNReal.mk τ hτ.le
  have hG : Measurable (fun y : ℝ => gaussianPDFReal 0 v (x - y)) :=
    (measurable_gaussianPDFReal 0 v).comp (measurable_const.sub measurable_id)
  have hI : Measurable (fun y : ℝ => ENNReal.ofReal (gaussianPDFReal 0 v (x - y) * k y)) :=
    (hG.mul hk).ennreal_ofReal
  have hf' : Measurable (fun y => ENNReal.ofReal (Real.exp (f y))) :=
    (Real.continuous_exp.measurable.comp hf).ennreal_ofReal
  simp_rw [heat_eq_centered_gaussianPDFReal hτ]
  rw [lintegral_withDensity_eq_lintegral_mul _ hf' hI]
  apply lintegral_congr
  intro y
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  ring

private theorem continuous_log_local_bound {F : ℝ → ℝ} (hF : Continuous F) (hp : ∀ x, 0 < F x) :
    Measurable (fun x => Real.log (F x)) ∧
      ∀ R : ℝ, ∃ C : ℝ, ∀ x ∈ Set.Icc (-R) R, |Real.log (F x)| ≤ C := by
  have hlog : Continuous (fun x => Real.log (F x)) := hF.log fun x => (hp x).ne'
  refine ⟨hlog.measurable, fun R => ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_Icc.bddAbove_image (f := fun x => |Real.log (F x)|)
    (K := Set.Icc (-R) R) hlog.abs.continuousOn)
  exact ⟨C, fun x hx => hC ⟨x, hx, rfl⟩⟩

/-- `prop:cons`: the Hopf–Cole evolution preserves both asymptotic slopes. -/
theorem KPZ.kpz_height_preserves_asymptotic_slopes_ae :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ), IsWhiteNoise P W →
    ∀ Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ), IsNormalizedGreenField P W Z →
      ∀ᵐ ω ∂P, ∀ lp lm β : ℝ, ∀ f : ℝ → ℝ, f ∈ asymptoticSlopeClass lm lp →
        ∀ (s t : ℝ) (h : s < t),
          (∀ x : ℝ,
            0 < superposition (Z ω) β s t x h
              (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f y)))) ∧
            superposition (Z ω) β s t x h
              (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f y)))) < ∞ ∧
            0 < terminalSuperposition (Z ω) β s t x h
              (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f y)))) ∧
            terminalSuperposition (Z ω) β s t x h
              (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f y)))) < ∞) ∧
          (fun x => Real.log ((superposition (Z ω) β s t x h
            (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f y))))).toReal)) ∈
            asymptoticSlopeClass lm lp ∧
          (fun y => Real.log ((terminalSuperposition (Z ω) β s t y h
            (volume.withDensity (fun x => ENNReal.ofReal (Real.exp (f x))))).toReal)) ∈
            asymptoticSlopeClass lm lp :=
  by
    intro Ω _ P _ W hW Z hZ
    filter_upwards [isRnField_poly_bounds_ae Ω P W hW Z hZ,
      isRnField_superposition_readout_ae Ω P W hW Z hZ] with ω hpoly hread
    intro lp lm β f hf s t h
    let ν := volume.withDensity (fun y => ENNReal.ofReal (Real.exp (f y)))
    let μ : ↥icm := ⟨ν, withDensity_exp_mem_icm_of_mem_hoa hf⟩
    have hSol := hread μ s t β h
    let S (x : ℝ) : ℝ≥0∞ := superposition (Z ω) β s t x h ν
    let U (x : ℝ) : ℝ≥0∞ := terminalSuperposition (Z ω) β s t x h ν
    have hRead (x : ℝ) : (0 < S x ∧ S x < ∞) ∧ (0 < U x ∧ U x < ∞) := hSol.1 x
    refine ⟨fun x => ⟨(hRead x).1.1, (hRead x).1.2, (hRead x).2.1, (hRead x).2.2⟩, ?_⟩
    let T := |s| + |t| + 1
    let B := |β| + 1
    have hT : 0 < T := by dsimp [T]; positivity
    have hB : 0 < B := by dsimp [B]; positivity
    have hs : s ∈ Set.Icc (-T) T := abs_le.mp (by dsimp [T]; linarith [abs_nonneg t])
    have ht : t ∈ Set.Icc (-T) T := abs_le.mp (by dsimp [T]; linarith [abs_nonneg s])
    have hβ : β ∈ Set.Icc (-B) B := abs_le.mp (by dsimp [B]; linarith)
    obtain ⟨C, hC, hCbd⟩ := hpoly T B hT hB
    let kF (x y : ℝ) := Z ω (⟨(s, y, t, x), h.le⟩, β)
    let kB (x y : ℝ) := Z ω (⟨(s, x, t, y), h.le⟩, β)
    have hkF (x y : ℝ) :
        C⁻¹ * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))⁻¹ ≤ kF x y ∧
        kF x y ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) :=
      hCbd s y t x β h.le hs ht hβ
    have hkB (x y : ℝ) :
        C⁻¹ * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ))⁻¹ ≤ kB x y ∧
        kB x y ≤ C * (1 + |x| ^ (4 : ℝ) + |y| ^ (4 : ℝ)) := by
      simpa only [kB, add_right_comm] using hCbd s x t y β h.le hs ht hβ
    have hmkF (x : ℝ) : Measurable (kF x) := by
      have hc : Continuous (fun y : ℝ => ((⟨(s, y, t, x), h.le⟩ : ↥timeOrderedQuadruples), β)) :=
        (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const
      exact ((Z ω).continuous.comp hc).measurable
    have hmkB (x : ℝ) : Measurable (kB x) := by
      have hc : Continuous (fun y : ℝ => ((⟨(s, x, t, y), h.le⟩ : ↥timeOrderedQuadruples), β)) :=
        (Continuous.subtype_mk (by fun_prop) _).prodMk continuous_const
      exact ((Z ω).continuous.comp hc).measurable
    have hτ : 0 < t - s := sub_pos.mpr h
    let v := NNReal.mk (t - s) hτ.le
    have hv : v ≠ 0 := by
      intro hz
      exact hτ.ne' (congrArg (fun a : ℝ≥0 => (a : ℝ)) hz)
    have hSF (x : ℝ) : S x = ∫⁻ y : ℝ,
        ENNReal.ofReal (gaussianPDFReal 0 v (x - y) * kF x y * Real.exp (f y)) :=
      lintegral_heat_exp_density (t - s) hτ x f (kF x) hf.1 (hmkF x)
    have hSB (x : ℝ) : U x = ∫⁻ y : ℝ,
        ENNReal.ofReal (gaussianPDFReal 0 v (x - y) * kB x y * Real.exp (f y)) := by
      change (∫⁻ y, ENNReal.ofReal (heat (t - s) (y - x) * kB x y) ∂ν) = _
      simp_rw [heat_sub_comm (t - s) x]
      exact lintegral_heat_exp_density (t - s) hτ x f (kB x) hf.1 (hmkB x)
    have hlimF := tendsto_log_lintegral_gaussian_weighted_slopes v hv lm lp f hf kF C hC hkF
      (fun x => hSF x ▸ (hRead x).1)
    have hlimB := tendsto_log_lintegral_gaussian_weighted_slopes v hv lm lp f hf kB C hC hkB
      (fun x => hSB x ▸ (hRead x).2)
    have hcontF : Continuous (fun x => (S x).toReal) := hSol.2.1.1
    have hcontB : Continuous (fun x => (U x).toReal) := hSol.2.2.1
    have hpF (x : ℝ) : 0 < (S x).toReal := ENNReal.toReal_pos (hRead x).1.1.ne' (hRead x).1.2.ne
    have hpB (x : ℝ) : 0 < (U x).toReal := ENNReal.toReal_pos (hRead x).2.1.ne' (hRead x).2.2.ne
    obtain ⟨hmF, hbF⟩ := continuous_log_local_bound hcontF hpF
    obtain ⟨hmB, hbB⟩ := continuous_log_local_bound hcontB hpB
    refine ⟨⟨hmF, hbF, ?_⟩, ⟨hmB, hbB, ?_⟩⟩
    · change Tendsto (fun x => Real.log (S x).toReal / x) atBot (𝓝 lm) ∧
        Tendsto (fun x => Real.log (S x).toReal / x) atTop (𝓝 lp)
      simpa only [hSF] using hlimF
    · change Tendsto (fun x => Real.log (U x).toReal / x) atBot (𝓝 lm) ∧
        Tendsto (fun x => Real.log (U x).toReal / x) atTop (𝓝 lp)
      simpa only [hSB] using hlimB

end GreensCDRP
end
