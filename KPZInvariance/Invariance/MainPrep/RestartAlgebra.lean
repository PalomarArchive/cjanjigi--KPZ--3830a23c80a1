module

public import KPZInvariance.StateSpace.Slice
public import KPZInvariance.Frozen.BI.K18MainTheorem.IsSliceSuperpositionProfile
public import KPZInvariance.Frozen.BI.K18MainTheorem.IsNormalizedSliceSuperpositionProfile

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZInvariance

/-- The semigroup identity gives the restarted profile by division by its
finite positive value at the intermediate origin; [BI-7.5]. The restarted
and normalized profiles use the guarded slice superposition predicates. -/
theorem slice_restart_of_superposition_semigroup
    (z : GreensCDRP.NormalizedGreenFunction) (B : C(ℝ, ℝ))
    (lam s t r : ℝ) (hst : s < t) (htr : t < r)
    (u : CicmSlice) (Vt V : C(ℝ, ℝ))
    (hz : ∀ (a y b x β : ℝ) (hab : a ≤ b),
      0 < z (⟨(a, y, b, x), hab⟩, β))
    (hVt : IsBrownianSuperpositionProfile z B lam s t hst Vt)
    (hV : IsBrownianSuperpositionProfile z B lam s r (hst.trans htr) V)
    (hu : IsNormalizedBrownianSuperpositionProfile z B lam s t hst
      (cicmSliceInclusion u))
    (hsem : ∀ x : ℝ,
      GreensCDRP.superposition z 1 s r x (hst.trans htr)
        (GreensCDRP.initialDensityMeasure (initialProfile B lam)) =
      ∫⁻ y : ℝ,
        ENNReal.ofReal (GreensCDRP.greenFunction z 1 t y r x htr) *
          GreensCDRP.superposition z 1 s t y hst
            (GreensCDRP.initialDensityMeasure (initialProfile B lam))) :
    ∃ R : C(ℝ, ℝ),
      IsSliceSuperpositionProfile z u t r htr R ∧
      (∀ x : ℝ, R x = V x / Vt 0) ∧
      IsNormalizedSliceSuperpositionProfile z u t r htr
        (fun x => V x / V 0) := by
  have hgc (a b x : ℝ) (hab : a < b) :
      Continuous (fun y => GreensCDRP.greenFunction z 1 a y b x hab) :=
    (GreensCDRP.continuous_greenFunction_strict_parameters z).comp
      (show Continuous (fun y : ℝ =>
        (⟨(1, a, y, b, x), hab⟩ : {p : ℝ × ℝ × ℝ × ℝ × ℝ //
          p.2.1 < p.2.2.2.1})) by fun_prop)
  have hgp (a y b x : ℝ) (hab : a < b) :
      0 < GreensCDRP.greenFunction z 1 a y b x hab :=
    mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hab) _)
      (hz a y b x 1 hab.le)
  have hVtp (x : ℝ) : 0 < Vt x := by
    rw [hVt.2 x]
    exact (hVt.1 x).2
  have hVp (x : ℝ) : 0 < V x := by
    rw [hV.2 x]
    exact (hV.1 x).2
  -- Identify each guarded Brownian profile with the nonnegative superposition.
  have hrepr (a : ℝ) (hsa : s < a) (W : C(ℝ, ℝ))
      (hW : IsBrownianSuperpositionProfile z B lam s a hsa W) (x : ℝ) :
      GreensCDRP.superposition z 1 s a x hsa
        (GreensCDRP.initialDensityMeasure (initialProfile B lam)) = ENNReal.ofReal (W x) := by
    unfold GreensCDRP.superposition GreensCDRP.initialDensityMeasure
    change (∫⁻ y, ENNReal.ofReal (GreensCDRP.greenFunction z 1 s y a x hsa)
      ∂volume.withDensity (fun y => ENNReal.ofReal (initialProfile B lam y))) = _
    rw [lintegral_withDensity_eq_lintegral_mul _
      (initialProfile B lam).continuous.measurable.ennreal_ofReal
      (hgc s a x hsa).measurable.ennreal_ofReal,
      hW.2 x, ofReal_integral_eq_lintegral_ofReal (hW.1 x).1
        (Filter.Eventually.of_forall (fun y =>
          (mul_pos (hgp s y a x hsa) (Real.exp_pos _)).le))]
    apply lintegral_congr
    intro y
    change ENNReal.ofReal (initialProfile B lam y) *
      ENNReal.ofReal (GreensCDRP.greenFunction z 1 s y a x hsa) = _
    rw [← ENNReal.ofReal_mul
      (show 0 ≤ initialProfile B lam y from (Real.exp_pos _).le), mul_comm]
  -- The semigroup lower integral is finite because the terminal profile is finite.
  have hlin (x : ℝ) :
      (∫⁻ y, ENNReal.ofReal (GreensCDRP.greenFunction z 1 t y r x htr * Vt y)) =
        ENNReal.ofReal (V x) := by
    calc
      _ = ∫⁻ y, ENNReal.ofReal (GreensCDRP.greenFunction z 1 t y r x htr) *
          GreensCDRP.superposition z 1 s t y hst
            (GreensCDRP.initialDensityMeasure (initialProfile B lam)) := by
        apply lintegral_congr
        intro y
        rw [hrepr t hst Vt hVt y, ENNReal.ofReal_mul (hgp t y r x htr).le]
      _ = GreensCDRP.superposition z 1 s r x (hst.trans htr)
          (GreensCDRP.initialDensityMeasure (initialProfile B lam)) := (hsem x).symm
      _ = _ := hrepr r (hst.trans htr) V hV x
  have hint (x : ℝ) :
      Integrable (fun y => GreensCDRP.greenFunction z 1 t y r x htr * Vt y)
        (volume : Measure ℝ) := by
    apply GreensCDRP.integrable_of_lintegral_ofReal_lt_top
      ((hgc t r x htr).mul Vt.continuous)
      (fun y => (mul_pos (hgp t y r x htr) (hVtp y)).le)
    change (∫⁻ y, ENNReal.ofReal (GreensCDRP.greenFunction z 1 t y r x htr * Vt y)) < ⊤
    rw [hlin x]
    exact ENNReal.ofReal_lt_top
  have hint_eq (x : ℝ) :
      (∫ y, GreensCDRP.greenFunction z 1 t y r x htr * Vt y) = V x := by
    have hp (y : ℝ) : 0 ≤ GreensCDRP.greenFunction z 1 t y r x htr * Vt y :=
      (mul_pos (hgp t y r x htr) (hVtp y)).le
    have he := (ofReal_integral_eq_lintegral_ofReal (hint x)
      (Filter.Eventually.of_forall hp)).trans (hlin x)
    have ht := congrArg ENNReal.toReal he
    simpa only [ENNReal.toReal_ofReal (integral_nonneg hp),
      ENNReal.toReal_ofReal (hVp x).le] using ht
  -- The supplied normalized datum is the time-t profile divided by Vt(0).
  have hue (y : ℝ) : u.1.1 y = Vt y / Vt 0 := by
    change cicmSliceInclusion u y = _
    rw [hu.2 y, hVt.2 y, hVt.2 0]
  have hintegrand (x : ℝ) :
      (fun y => GreensCDRP.greenFunction z 1 t y r x htr * u.1.1 y) =
        (fun y => (GreensCDRP.greenFunction z 1 t y r x htr * Vt y) / Vt 0) := by
    funext y
    rw [hue y, mul_div_assoc]
  have hrestart (x : ℝ) :
      (∫ y, GreensCDRP.greenFunction z 1 t y r x htr * u.1.1 y) = V x / Vt 0 := by
    rw [hintegrand x, integral_div, hint_eq x]
  have hguard (x : ℝ) :
      Integrable (fun y => GreensCDRP.greenFunction z 1 t y r x htr * u.1.1 y)
        (volume : Measure ℝ) ∧
      0 < ∫ y, GreensCDRP.greenFunction z 1 t y r x htr * u.1.1 y := by
    refine ⟨?_, ?_⟩
    · rw [hintegrand x]
      exact (hint x).div_const (Vt 0)
    · rw [hrestart x]
      exact div_pos (hVp x) (hVtp 0)
  -- Constant division preserves continuity; the same scalar cancels on normalization.
  refine ⟨⟨fun x => V x / Vt 0, V.continuous.div_const _⟩,
    ⟨hguard, fun x => (hrestart x).symm⟩, fun _ => rfl, hguard, ?_⟩
  intro x
  rw [hrestart x, hrestart 0, div_div_div_cancel_right₀ (hVtp 0).ne']

end KPZInvariance
