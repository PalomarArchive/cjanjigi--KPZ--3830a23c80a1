module

public import KPZErgodicity.Frozen.Main.SHECocycle.IsSheCocycle
public import KPZErgodicity.Frozen.Main.EternalSolution.EternalCorrespondence
public import KPZErgodicity.Frozen.Main.EternalSolution.IsEternalRestartOn
public import KPZErgodicity.Frozen.Main.EternalSolution.RationalRestartTimes

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

/-- Positive scaling preserves all guards of the physical SHE value in `f->u1`. -/
private theorem she_solution_value_mul (z : GreensCDRP.NormalizedGreenFunction)
    (β s t x : ℝ) (hst : s < t) (f : AppendixCExtension.Profile)
    (v c : ℝ) (hc : 0 < c)
    (h : GreensCDRP.she_solution_value z β s t x hst f.1 v) :
    GreensCDRP.she_solution_value z β s t x hst (fun y => c * f.1 y) (c * v) := by
  rcases h with ⟨hi, hp, hf, hint, hv, he, hr⟩
  -- The continuous initial profile scales its density measure by the same constant.
  have hmeasure : (volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal (c * f.1 y)) =
      ENNReal.ofReal c • volume.withDensity (fun y => ENNReal.ofReal (f.1 y)) := by
    simp_rw [ENNReal.ofReal_mul hc.le]
    exact withDensity_smul _ (ENNReal.measurable_ofReal.comp f.2.1.measurable)
  have hsuper : GreensCDRP.superposition z β s t x hst
      (volume.withDensity (fun y => ENNReal.ofReal (c * f.1 y))) =
      ENNReal.ofReal c * GreensCDRP.superposition z β s t x hst
        (volume.withDensity (fun y => ENNReal.ofReal (f.1 y))) := by
    rw [hmeasure, GreensCDRP.superposition, lintegral_smul_measure]
    rfl
  -- Gaussian integrability and real Green-product integrability scale by a constant.
  have hinit : GreensCDRP.she_initial_data (fun y => c * f.1 y) := by
    refine ⟨hi.1.const_mul c, fun y => mul_pos hc (hi.2.1 y), ?_⟩
    intro a ha
    have := (hi.2.2 a ha).const_mul c
    convert this using 1
    ext y
    ring
  have hreal : Integrable (fun y => GreensCDRP.greenFunction z β s y t x hst *
      (c * f.1 y)) := by
    convert hint.const_mul c using 1
    ext y
    ring
  refine ⟨hinit, ?_, ?_, hreal, mul_pos hc hv, ?_, ?_⟩
  · rw [hsuper]
    exact ENNReal.mul_pos (ne_of_gt (ENNReal.ofReal_pos.mpr hc)) (ne_of_gt hp)
  · rw [hsuper]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf
  · rw [hsuper, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le, he]
  · rw [hr, ← integral_const_mul]
    congr 1
    ext y
    ring

/-- `f->u1`, `f->u`: corresponding representatives satisfy the rational restart formula. -/
theorem eternal_correspondence_formula_provider {Ω : Type*} [MeasurableSpace Ω]
    (M : AppendixCExtension.SHEModel Ω) (B : AppendixE.WhiteNoiseBase M.probability)
    (D : SHECocycle B) (hD : is_she_cocycle M B D)
    (f : InvariantProfile D) (u : EternalSolution M B) :
    eternal_correspondence (Quotient.mk (invariantProfileSetoid D) f)
      (Quotient.mk (eternalSolutionSetoid M B) u) →
    (∀ᵐ ω ∂M.probability, is_eternal_restart_on M B rationalRestartTimes f.1 u.1 ω) ∧
    (∀ᵐ ω ∂M.probability, f.1 ω = AppendixCExtension.normalize ((u.1 ω).1 0)) := by
  have _hD := hD
  intro hcorr
  -- Quotient equality transports the representatives' time-zero identification.
  obtain ⟨f', u', hff, huu, hzero'⟩ := hcorr
  have hff' : f'.1 =ᵐ[M.probability] f.1 := Quotient.exact hff
  have huu' : u'.1 =ᵐ[M.probability] u.1 := Quotient.exact huu
  have hzero : ∀ᵐ ω ∂M.probability,
      f.1 ω = AppendixCExtension.normalize ((u.1 ω).1 0) := by
    filter_upwards [hzero', hff', huu'] with ω hz hf hu
    rw [← hf, ← hu]
    exact hz
  refine ⟨?_, hzero⟩
  -- Pull back at each rational shift, then intersect these countably many events.
  have hshift (q : ℚ) : ∀ᵐ ω ∂M.probability,
      f.1 (B.theta (q : ℝ) ω) = AppendixCExtension.normalize ((u.1 ω).1 (q : ℝ)) := by
    have hpull := (B.measure_preserving (q : ℝ)).quasiMeasurePreserving.ae hzero
    filter_upwards [hpull, u.2.2.2 (q : ℝ)] with ω hz hcov
    exact hz.trans (by simpa only [zero_add] using hcov 0)
  have hall : ∀ᵐ ω ∂M.probability, ∀ q : ℚ,
      f.1 (B.theta (q : ℝ) ω) = AppendixCExtension.normalize ((u.1 ω).1 (q : ℝ)) :=
    ae_all_iff.mpr hshift
  filter_upwards [hall, u.2.2.1] with ω hident heternal
  intro s hs hs0
  obtain ⟨q, rfl⟩ := hs
  -- Normalize the start profile by its positive value at zero.
  let c : ℝ := (((u.1 ω).1 (q : ℝ)).1 0)⁻¹
  have hc : 0 < c := inv_pos.mpr (((u.1 ω).1 (q : ℝ)).2.2.1 0)
  have hprofile : (f.1 (B.theta (q : ℝ) ω)).1.1 =
      fun y => c * (((u.1 ω).1 (q : ℝ)).1 y) := by
    rw [hident q]
    funext y
    change (((u.1 ω).1 (q : ℝ)).1 y) / (((u.1 ω).1 (q : ℝ)).1 0) = _
    exact div_eq_inv_mul _ _
  -- The physical identity at (0,0) gives a denominator equal to c.
  have hden := she_solution_value_mul (M.green ω) 1 (q : ℝ) 0 0 hs0
    ((u.1 ω).1 (q : ℝ)) (((u.1 ω).1 0).1 0) c hc
    ((heternal (q : ℝ) 0 hs0.le 0).2 hs0)
  rw [(u.1 ω).2, mul_one] at hden
  refine ⟨c, ?_, ?_⟩
  · rw [hprofile]
    exact hden
  -- The same scale applies to every terminal point on this single event.
  · intro t hst x
    refine ⟨c * (((u.1 ω).1 t).1 x), ?_, ?_⟩
    · rw [hprofile]
      exact she_solution_value_mul (M.green ω) 1 (q : ℝ) t x hst
        ((u.1 ω).1 (q : ℝ)) (((u.1 ω).1 t).1 x) c hc
        ((heternal (q : ℝ) t hst.le x).2 hst)
    · exact (mul_div_cancel_left₀ _ hc.ne').symm

end KPZErgodicity

end
