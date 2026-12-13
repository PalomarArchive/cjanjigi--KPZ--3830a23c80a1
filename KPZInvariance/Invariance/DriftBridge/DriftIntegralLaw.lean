module

public import KPZInvariance.StateSpace.Slice
public import KPZInvariance.Invariance.DriftBridge.IntegralLaws
public import KPZInvariance.Invariance.DriftBridge.GreenSymmetryLaws
public import GreensCDRP.Polymer.InteriorGreenTest
public import Mathlib.Probability.IdentDistribIndep

/-! Brownian-weighted spatial integration of the shear law, [BI-7.2]. -/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

/-- Finite evaluations of the drifted superposition have the sheared
zero-drift law, with the common exponential scalar retained; [BI-7.2]. -/
theorem brownian_superposition_shear_fin_eval_identDistrib
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P S.W Z)
    (lam s t : ℝ) (hst : s < t) (V₀ V : Ω → C(ℝ, ℝ))
    (hV₀m : Measurable V₀) (hVm : Measurable V)
    (hV₀ : ∀ᵐ ω ∂P,
      IsBrownianSuperpositionProfile (Z ω) (S.B ω) 0 s t hst (V₀ ω))
    (hV : ∀ᵐ ω ∂P,
      IsBrownianSuperpositionProfile (Z ω) (S.B ω) lam s t hst (V ω))
    (n : ℕ) (x : Fin n → ℝ) :
    IdentDistrib
      (fun ω i => V ω (x i))
      (fun ω i => Real.exp (lam * x i + lam ^ 2 * (t - s) / 2) *
        V₀ ω (x i + lam * (t - s))) P P := by
  have hBm : Measurable S.B := aemeasurable_iff_measurable.mp
    S.brownian.aemeasurable_and_zero_provider.1
  let f (ω : Ω) (y : ℝ) (i : Fin n) : ℝ :=
    GreensCDRP.greenFunction (Z ω) 1 s y t (x i) hst * initialProfile (S.B ω) lam y
  let g (ω : Ω) (y : ℝ) (i : Fin n) : ℝ :=
    (Real.exp (lam * (x i - y) + lam ^ 2 * (t - s) / 2) *
      GreensCDRP.greenFunction (Z ω) 1 s y t (x i + lam * (t - s)) hst) *
      initialProfile (S.B ω) lam y
  have hgreen (ω : Ω) (z : ℝ) :
      Continuous (fun y => GreensCDRP.greenFunction (Z ω) 1 s y t z hst) :=
    (GreensCDRP.continuous_greenFunction_strict_parameters (Z ω)).comp
      (show Continuous (fun y : ℝ =>
        (⟨(1, s, y, t, z), hst⟩ :
          {p : ℝ × ℝ × ℝ × ℝ × ℝ // p.2.1 < p.2.2.2.1})) from
        Continuous.subtype_mk (by fun_prop) _)
  have hfc (ω : Ω) (i : Fin n) : Continuous (fun y => f ω y i) :=
    (hgreen ω (x i)).mul (initialProfile (S.B ω) lam).continuous
  have hgc (ω : Ω) (i : Fin n) : Continuous (fun y => g ω y i) :=
    (((continuous_const.mul (continuous_const.sub continuous_id)).add
      continuous_const).rexp.mul (hgreen ω (x i + lam * (t - s)))).mul
      (initialProfile (S.B ω) lam).continuous
  have hgreenm (y z : ℝ) :
      Measurable (fun ω => GreensCDRP.greenFunction (Z ω) 1 s y t z hst) :=
    ((ContinuousMap.measurable_eval _).comp hZ.1).const_mul _
  have hinitialm (y : ℝ) : Measurable (fun ω => initialProfile (S.B ω) lam y) :=
    (((ContinuousMap.measurable_eval y).comp hBm).add measurable_const).exp
  have hfm (y : ℝ) (i : Fin n) : Measurable (fun ω => f ω y i) :=
    (hgreenm y (x i)).mul (hinitialm y)
  have hgm (y : ℝ) (i : Fin n) : Measurable (fun ω => g ω y i) :=
    ((hgreenm y (x i + lam * (t - s))).const_mul _).mul (hinitialm y)
  -- Pair the entire Brownian path independently with the flattened Green vector.
  have hfinite (k : ℕ) (y : Fin k → ℝ) :
      IdentDistrib (fun ω j i => f ω (y j) i) (fun ω j i => g ω (y j) i) P P := by
    let a (l : Fin (k * n)) : ℝ := y (finProdFinEquiv.symm l).1
    let b (l : Fin (k * n)) : ℝ := x (finProdFinEquiv.symm l).2
    have hzlaw := green_shear_fin_eval_identDistrib P S Z hZ lam s t hst (k * n) a b
    have hind := brownian_indep_green_fin_eval P S Z hZ s t hst (k * n) a b
    have hind' := (brownian_indep_green_fin_eval P S Z hZ s t hst (k * n) a
      (fun l => b l + lam * (t - s))).comp measurable_id
      (measurable_pi_iff.mpr fun l => (measurable_pi_apply l).const_mul
        (Real.exp (lam * (b l - a l) + lam ^ 2 * (t - s) / 2)))
    have hpair := (IdentDistrib.refl hBm.aemeasurable).prodMk hzlaw hind hind'
    have hmap : Measurable (fun p : C(ℝ, ℝ) × (Fin (k * n) → ℝ) =>
        fun j : Fin k => fun i : Fin n =>
          p.2 (finProdFinEquiv (j, i)) * initialProfile p.1 lam (y j)) := by
      apply measurable_pi_iff.mpr
      intro j
      apply measurable_pi_iff.mpr
      intro i
      exact ((measurable_pi_apply _).comp measurable_snd).mul
        ((((ContinuousMap.measurable_eval (y j)).comp measurable_fst).add measurable_const).exp)
    simpa only [Function.comp_def, a, b, Equiv.symm_apply_apply, f, g] using hpair.comp hmap
  -- Multiplying by the initial drift cancels the starting-coordinate shear factor.
  have hcancel (ω : Ω) (y : ℝ) (i : Fin n) :
      g ω y i = Real.exp (lam * x i + lam ^ 2 * (t - s) / 2) *
        (GreensCDRP.greenFunction (Z ω) 1 s y t (x i + lam * (t - s)) hst *
          initialProfile (S.B ω) 0 y) := by
    dsimp only [g, initialProfile, ContinuousMap.coe_mk]
    rw [zero_mul, add_zero]
    calc
      _ = (Real.exp (lam * (x i - y) + lam ^ 2 * (t - s) / 2) *
          Real.exp (S.B ω y + lam * y)) *
          GreensCDRP.greenFunction (Z ω) 1 s y t (x i + lam * (t - s)) hst := by ring
      _ = (Real.exp (lam * x i + lam ^ 2 * (t - s) / 2) * Real.exp (S.B ω y)) *
          GreensCDRP.greenFunction (Z ω) 1 s y t (x i + lam * (t - s)) hst := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
      _ = _ := by ring
  -- Apply mesh refinement and then exhaustion, retaining both integrability guards.
  apply integral_fin_family_identDistrib P n f g
    (fun ω i => V ω (x i))
    (fun ω i => Real.exp (lam * x i + lam ^ 2 * (t - s) / 2) *
      V₀ ω (x i + lam * (t - s)))
    (measurable_pi_iff.mpr fun i => (ContinuousMap.measurable_eval _).comp hVm)
    (measurable_pi_iff.mpr fun i => ((ContinuousMap.measurable_eval _).comp hV₀m).const_mul _)
    hfc hgc hfm hgm hfinite
  · filter_upwards [hV] with ω hω
    exact fun i => ⟨(hω.1 (x i)).1, hω.2 (x i)⟩
  · filter_upwards [hV₀] with ω hω
    intro i
    simp_rw [hcancel]
    exact ⟨((hω.1 (x i + lam * (t - s))).1).const_mul _,
      by rw [integral_const_mul, hω.2]⟩

end KPZInvariance
