module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Run 071 item mom_M4a: measurability of kernel fibers

Calibration: a complete proof of the interface, with no message at the same module path.

Origin: Run 074 intake audit IMb
-/

open MeasureTheory

public section

namespace GreensCDRP

/-- Jointly measurable L2 fibers give a strongly measurable map into L2. -/
theorem stronglyMeasurable_toLp_fibers {A E : Type*}
    [MeasurableSpace A] [MeasurableSpace E] (ν : Measure E) [SigmaFinite ν]
    [TopologicalSpace.SeparableSpace (Lp ℝ 2 ν)]
    (f : A × E → ℝ) (hf : Measurable f)
    (h : ∀ a, MemLp (fun e => f (a, e)) 2 ν) :
    StronglyMeasurable (fun a => (h a).toLp (fun e => f (a, e))) := by
  -- the distance from the fiber class to a fixed class is a measurable function of `a`
  have hdist : ∀ w : Lp ℝ 2 ν,
      Measurable fun a => dist ((h a).toLp (fun e => f (a, e))) w := by
    intro w
    have hw : Measurable (w : E → ℝ) := (Lp.stronglyMeasurable w).measurable
    have hjoint : Measurable fun x : A × E =>
        ‖f x - (w : E → ℝ) x.2‖ₑ ^ (2 : ENNReal).toReal :=
      ((hf.sub (hw.comp measurable_snd)).enorm).pow_const _
    have heq : (fun a => dist ((h a).toLp (fun e => f (a, e))) w) = fun a =>
        ((∫⁻ e, ‖f (a, e) - (w : E → ℝ) e‖ₑ ^ (2 : ENNReal).toReal ∂ν) ^
          (1 / (2 : ENNReal).toReal)).toReal := by
      funext a
      have hsm : AEStronglyMeasurable (fun e => f (a, e) - (w : E → ℝ) e) ν :=
        (h a).aestronglyMeasurable.sub (Lp.aestronglyMeasurable w)
      rw [Lp.dist_def, ← eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero
        ENNReal.ofNat_ne_top hsm]
      exact congrArg ENNReal.toReal
        (eLpNorm_congr_ae ((h a).coeFn_toLp.sub (Filter.EventuallyEq.refl _ _)))
    rw [heq]
    exact ((hjoint.lintegral_prod_right').pow_const _).ennreal_toReal
  -- open sets are countable unions of balls about a countable dense set
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (Lp ℝ 2 ν)
  borelize ↥(Lp ℝ 2 ν)
  refine Measurable.stronglyMeasurable (measurable_of_isOpen fun U hU => ?_)
  have hrepr : (fun a => (h a).toLp (fun e => f (a, e))) ⁻¹' U =
      ⋃ w ∈ D, ⋃ q ∈ {q : ℚ | 0 < q ∧ Metric.ball w (q : ℝ) ⊆ U},
        {a | dist ((h a).toLp (fun e => f (a, e))) w < (q : ℝ)} := by
    ext a
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro ha
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ ha
      obtain ⟨q, hq0, hqε⟩ := exists_rat_btwn (half_pos hε)
      obtain ⟨w, hwD, hdw⟩ := hDd.exists_dist_lt ((h a).toLp (fun e => f (a, e))) hq0
      refine ⟨w, hwD, q, ⟨Rat.cast_pos.mp hq0, fun y hy => hball ?_⟩, hdw⟩
      rw [Metric.mem_ball] at hy ⊢
      calc dist y ((h a).toLp (fun e => f (a, e)))
          ≤ dist y w + dist w ((h a).toLp (fun e => f (a, e))) := dist_triangle _ _ _
        _ = dist y w + dist ((h a).toLp (fun e => f (a, e))) w := by rw [dist_comm w]
        _ < (q : ℝ) + q := add_lt_add hy hdw
        _ < ε := by linarith
    · rintro ⟨w, -, q, ⟨-, hsub⟩, hd⟩
      exact hsub (Metric.mem_ball.mpr hd)
  rw [hrepr]
  exact MeasurableSet.biUnion hDc fun w _ =>
    MeasurableSet.biUnion (Set.to_countable _) fun q _ =>
      measurableSet_lt (hdist w) measurable_const

end GreensCDRP

end
