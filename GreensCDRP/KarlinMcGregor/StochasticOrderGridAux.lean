module

public import GreensCDRP.Frozen.KMG.KmgForwardDeterminant
public import GreensCDRP.Frozen.KMG.KmgBackwardDeterminant
public import GreensCDRP.Frozen.Assumptions.WeylChamber
public import GreensCDRP.Polymer.OneSidedConditioning
public import GreensCDRP.Polymer.Provider.P2PExistsUnique
public import GreensCDRP.Polymer.EndpointSupport
public import GreensCDRP.KarlinMcGregor.GridCellEventsAux
public import PathLaws.Measure.MonotoneDensityOrder
public import GreensCDRP.Setting.Provider.ICMMDirac
import GreensCDRP.KarlinMcGregor.TransitionPositivity
import GreensCDRP.KarlinMcGregor.TransitionMarginals
import Mathlib.Tactic

/-! Integral and coordinate adapters for the joint induction in `prop:stochmon` (D8). -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-- An increasing pair belongs to the order-two chamber used in `prop:stochmon`. -/
theorem pair_mem_weylChamber {a b : ℝ} (h : a < b) :
    ![a, b] ∈ weylChamber 2 := by
  change StrictMono ![a, b]
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  exact h

/-- The order-two determinant gives the one-coordinate comparison in
`prop:stochmon`, after the two marginal densities have been identified. -/
theorem integral_eval_le_of_density_det {s t : ℝ} (Q R : PathLaw s t)
    (r : ↥(Icc s t)) (p q : ℝ → ℝ)
    (hp : Measurable p ∧ (∀ x, 0 ≤ p x) ∧ Integrable p volume)
    (hq : Measurable q ∧ (∀ x, 0 ≤ q x) ∧ Integrable q volume)
    (hQ : Q.toMeasure.map (fun X => X r) = volume.withDensity (ENNReal.ofReal ∘ p))
    (hR : R.toMeasure.map (fun X => X r) = volume.withDensity (ENNReal.ofReal ∘ q))
    (hdet : ∀ a b, a < b → 0 < p a * q b - p b * q a)
    (f : ℝ → ℝ) (hf : Measurable f) (hmono : Monotone f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    Integrable (fun X => f (X r)) Q.toMeasure ∧
      Integrable (fun X => f (X r)) R.toMeasure ∧
      (∫ X, f (X r) ∂Q.toMeasure) ≤ ∫ X, f (X r) ∂R.toMeasure := by
  -- Apply the accepted increasing-test order to the coordinate pushforwards.
  have hm : Measurable (fun X : Path s t => X r) := ContinuousMap.measurable_eval r
  have hc (a b : ℝ) (hab : a < b) : q a * p b ≤ p a * q b := by
    have hd := hdet a b hab
    rw [mul_comm (q a) (p b)]
    exact (sub_pos.mp hd).le
  obtain ⟨hiQ, hiR, hle⟩ :=
    PathLaws.integral_monotone_le_of_density_cross_mul
      (Q.map (fun X => X r)) (R.map (fun X => X r)) p q hp hq hQ hR hc
      f hf hmono hb
  refine ⟨hiQ.comp_measurable hm, hiR.comp_measurable hm, ?_⟩
  simpa only [ProbabilityMeasure.toMeasure_map,
    integral_map hm.aemeasurable hf.aestronglyMeasurable] using hle

/-- A bounded finite-coordinate test is integrable for every path law in
the conditioning induction of `prop:stochmon`. -/
theorem integrable_grid_test {s t : ℝ} {k : ℕ} (Q : PathLaw s t)
    (τ : Fin k → ↥(Icc s t)) (f : (Fin k → ℝ) → ℝ)
    (hf : Measurable f) (hb : ∃ C : ℝ, ∀ v, |f v| ≤ C) :
    Integrable (fun X => f (pathGrid τ X)) Q.toMeasure := by
  obtain ⟨C, hC⟩ := hb
  exact Integrable.of_bound
    (hf.comp (Measurable.of_eval fun _ => ContinuousMap.measurable_eval _)).aestronglyMeasurable
    C (Eventually.of_forall fun X => by
      rw [Real.norm_eq_abs]
      exact hC _)


universe u

/-- One-point polymer expectations are ordered in `prop:stochmon`. -/
theorem polymer_stochastic_order_one_point_ae
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (β s r t : ℝ) (hsr : s < r) (hrt : r < t)
      (μ ζ : ↥icm) (a b : ℝ), a < b →
      (∀ Q R : PathLaw s t,
        (∃ H, IsM2MPolymer (Z ω) β s t (hsr.trans hrt)
          (Measure.dirac a) ζ.1 H Q) →
        (∃ H, IsM2MPolymer (Z ω) β s t (hsr.trans hrt)
          (Measure.dirac b) ζ.1 H R) →
        ∀ f : ℝ → ℝ, Measurable f → Monotone f →
          (∃ C : ℝ, ∀ x, |f x| ≤ C) →
          Integrable (fun X => f (X ⟨r, hsr.le, hrt.le⟩)) Q.toMeasure ∧
          Integrable (fun X => f (X ⟨r, hsr.le, hrt.le⟩)) R.toMeasure ∧
          (∫ X, f (X ⟨r, hsr.le, hrt.le⟩) ∂Q.toMeasure) ≤
            ∫ X, f (X ⟨r, hsr.le, hrt.le⟩) ∂R.toMeasure) ∧
      (∀ Q R : PathLaw s t,
        (∃ H, IsM2MPolymer (Z ω) β s t (hsr.trans hrt)
          μ.1 (Measure.dirac a) H Q) →
        (∃ H, IsM2MPolymer (Z ω) β s t (hsr.trans hrt)
          μ.1 (Measure.dirac b) H R) →
        ∀ f : ℝ → ℝ, Measurable f → Monotone f →
          (∃ C : ℝ, ∀ x, |f x| ≤ C) →
          Integrable (fun X => f (X ⟨r, hsr.le, hrt.le⟩)) Q.toMeasure ∧
          Integrable (fun X => f (X ⟨r, hsr.le, hrt.le⟩)) R.toMeasure ∧
          (∫ X, f (X ⟨r, hsr.le, hrt.le⟩) ∂Q.toMeasure) ≤
            ∫ X, f (X ⟨r, hsr.le, hrt.le⟩) ∂R.toMeasure) := by
  filter_upwards [kmg_transition_pos_ae Ω P W hW Z hZ,
    kmg_forward_marginal Ω P W hW Z hZ,
    kmg_backward_marginal Ω P W hW Z hZ] with ω hpos hforward hbackward
  intro β s r t hsr hrt μ ζ a b hab
  -- Order two supplies the domains as well as the determinant inequalities.
  obtain ⟨hf, hb, _, _⟩ := hpos 2 (by decide) s t (hsr.trans hrt) r ⟨hsr, hrt⟩ β
    ![a, b] ![a, b] ![0, 1] (pair_mem_weylChamber hab) (pair_mem_weylChamber hab)
    (pair_mem_weylChamber zero_lt_one) μ ζ
  constructor
  · intro Q R hQ hR f hfm hmono hbound
    obtain ⟨hp₁, hp₂, hp₃, _, hp₅⟩ := hforward β s r t a hsr hrt ζ hf Q hQ
    obtain ⟨hq₁, hq₂, hq₃, _, hq₅⟩ := hforward β s r t b hsr hrt ζ hf R hR
    refine (integral_eval_le_of_density_det Q R ⟨r, hsr.le, hrt.le⟩ _ _
      ⟨hp₁, hp₂, hp₃⟩ ⟨hq₁, hq₂, hq₃⟩ hp₅ hq₅ ?_ f hfm hmono hbound)
    intro c d hcd
    obtain ⟨_, _, hd, _⟩ := hpos 2 (by decide) s t (hsr.trans hrt) r ⟨hsr, hrt⟩ β
      ![a, b] ![a, b] ![c, d] (pair_mem_weylChamber hab) (pair_mem_weylChamber hab)
      (pair_mem_weylChamber hcd) μ ζ
    change 0 < Matrix.det (Matrix.of fun i j : Fin 2 =>
      kmgForwardKernel (Z ω) β s r t hsr hrt ζ hf (![a, b] i) (![c, d] j)) at hd
    rw [Matrix.det_fin_two] at hd
    exact hd
  · intro Q R hQ hR f hfm hmono hbound
    obtain ⟨hp₁, hp₂, hp₃, _, hp₅⟩ := hbackward β s r t a hsr hrt μ hb Q hQ
    obtain ⟨hq₁, hq₂, hq₃, _, hq₅⟩ := hbackward β s r t b hsr hrt μ hb R hR
    refine (integral_eval_le_of_density_det Q R ⟨r, hsr.le, hrt.le⟩ _ _
      ⟨hp₁, hp₂, hp₃⟩ ⟨hq₁, hq₂, hq₃⟩ hp₅ hq₅ ?_ f hfm hmono hbound)
    intro c d hcd
    obtain ⟨_, _, _, hd⟩ := hpos 2 (by decide) s t (hsr.trans hrt) r ⟨hsr, hrt⟩ β
      ![a, b] ![a, b] ![c, d] (pair_mem_weylChamber hab) (pair_mem_weylChamber hab)
      (pair_mem_weylChamber hcd) μ ζ
    change 0 < Matrix.det (Matrix.of fun i j : Fin 2 =>
      kmgBackwardKernel (Z ω) β s r t hsr hrt μ hb (![a, b] i) (![c, d] j)) at hd
    rw [Matrix.det_fin_two] at hd
    exact hd

end GreensCDRP
