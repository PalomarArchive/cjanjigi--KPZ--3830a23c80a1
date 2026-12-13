module

public import GreensCDRP.SHE.SolutionFromData
public import GreensCDRP.MildSolutions.Provider.SuperpositionMildBGV2
public import KPZHorizon.Frozen.SHE.InitialData.SheBrownianInitialProfile
public import PathLaws.Brownian.TwoSided
public import PathLaws.Brownian.MaximalTail
public import KPZInvariance.SettingAux

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace KPZHorizon

/-- H ZZf and KH-E29: random continuous data give the mild solution through the initial time. -/
theorem she_solution_from_random_data_is_mild_core {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (β : ℝ) (hβ : 0 < β)
    (s : ℝ) (G : (t : ℝ) → s ≤ t → MeasurableSpace Ω)
    (hG : GreensCDRP.IsNoiseCompatible P W s G) (X₀ : Ω → C(ℝ, ℝ))
    (hX₀ : Measurable[G s le_rfl] X₀)
    (hdata : ∀ᵐ ω ∂P, GreensCDRP.she_initial_data (X₀ ω))
    (hmom : GreensCDRP.HasExponentiallyBoundedInitialMoments P X₀) :
    (∀ᵐ ω ∂P, ∀ (t : ℝ), s < t → ∀ y : ℝ,
      Integrable (fun x => GreensCDRP.heat (t - s) (y - x) * X₀ ω x)) ∧
    ∃ U : ℝ → ℝ → Ω → ℝ,
      (∀ y ω, U s y ω = X₀ ω y) ∧
      (∀ᵐ ω ∂P, ∀ (t : ℝ) (hst : s < t) (y : ℝ),
        GreensCDRP.she_solution_value (Z ω) β s t y hst (X₀ ω) (U t y ω)) ∧
      GreensCDRP.IsMildSolution P W s G β
        (fun t y ω => ∫ x : ℝ, GreensCDRP.heat (t - s) (y - x) * X₀ ω x) U ∧
      (∀ᵐ ω ∂P, GreensCDRP.HasContinuousPathOn (Set.Ici s) U ω) ∧
      ∀ V : ℝ → ℝ → Ω → ℝ,
        GreensCDRP.IsMildSolution P W s G β
          (fun t y ω => ∫ x : ℝ, GreensCDRP.heat (t - s) (y - x) * X₀ ω x) V →
        GreensCDRP.IsModificationOn P (Set.Ioi s) V U ∧
        ((∀ᵐ ω ∂P, GreensCDRP.HasContinuousPathOn (Set.Ioi s) V ω) →
          GreensCDRP.IsIndistinguishableOn P (Set.Ioi s) V U) ∧
        ((∀ᵐ ω ∂P, GreensCDRP.HasContinuousPathOn (Set.Ici s) V ω) →
          GreensCDRP.IsIndistinguishableOn P (Set.Ici s) V U) :=
by
  have _ := hβ
  -- Apply the random-data mild theorem with the given compatible filtration.
  have hnonneg : ∀ᵐ ω ∂P, ∀ x, 0 ≤ X₀ ω x :=
    hdata.mono (fun _ hf x => (hf.2.1 x).le)
  have hicm : ∀ᵐ ω ∂P, GreensCDRP.initialDensityMeasure (X₀ ω) ∈ GreensCDRP.icm :=
    hdata.mono (fun _ hf => GreensCDRP.she_initial_data_withDensity_mem_icm _ hf)
  obtain ⟨hheat, hfinite, hall⟩ :=
    GreensCDRP.Provider.superposition_isMildSolution_and_ae_continuousOn_Ici_of_exponentially_bounded_initial_moments
      Ω P W hW Z hZ s β G hG X₀ hX₀ hnonneg hicm hmom
  let U : ℝ → ℝ → Ω → ℝ := fun t y ω =>
    if hst : s < t then
      (GreensCDRP.superposition (Z ω) β s t y hst
        (GreensCDRP.initialDensityMeasure (X₀ ω))).toReal else X₀ ω y
  have hU : GreensCDRP.IsSuperpositionProcess Z β s X₀ U := by
    intro t hst y ω
    exact dite_eq_left hst
  have hUs : ∀ y ω, U s y ω = X₀ ω y := fun _ _ => dite_eq_right (lt_irrefl s)
  obtain ⟨hmild, hcont, huniq⟩ := hall U hU hUs
  refine ⟨hheat, U, hUs, ?_, hmild, hcont.mono (fun _ h => h.2.2), huniq⟩
  -- Positivity and finiteness identify the density solution value on one event.
  filter_upwards [hdata, hfinite, GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ]
    with ω hf hfin hp
  intro t hst y
  rw [hU t hst y ω]
  exact GreensCDRP.she_solution_value_of_pos_finite (Z ω) β s t y hst (X₀ ω) hf
    (fun x => hp s x t y β hst.le) (hfin t hst y)

/-- H ZZf and KH-E29: the exact Brownian exponential moment. -/
theorem she_brownian_initial_moments_core {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → C(ℝ, ℝ))
    (hB : PathLaws.IsTwoSidedBrownianReal B P)
    (β : PathLaws.Queues.PositiveTemperature) (lam p : ℝ) (hp : 0 < p) (x : ℝ) :
    Integrable (fun ω => Real.exp (p * β.1 * (B ω x + lam * x))) P ∧
      (∫ ω, Real.exp (p * β.1 * (B ω x + lam * x)) ∂P) =
        Real.exp (p * β.1 * lam * x + (p * β.1) ^ 2 * |x| / 2) :=
by
  have _ := hp
  -- The Brownian endpoint has variance |x|; factor out the deterministic drift.
  have hg := hB.integrable_exp_mul_eval_provider (p * β.1) x
  have heq (ω : Ω) : Real.exp (p * β.1 * (B ω x + lam * x)) =
      Real.exp (p * β.1 * lam * x) * Real.exp (p * β.1 * B ω x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  constructor
  · simp_rw [heq]
    exact hg.1.const_mul _
  · simp_rw [heq]
    rw [integral_const_mul, hg.2, ← Real.exp_add]

/-- H ZZf and KH-E29: Brownian exponentials are admissible and satisfy the BG moments. -/
theorem she_brownian_initial_data_core {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (B : Ω → C(ℝ, ℝ))
    (hB : PathLaws.IsTwoSidedBrownianReal B P)
    (β : PathLaws.Queues.PositiveTemperature) (lam : ℝ) :
    (∀ᵐ ω ∂P, GreensCDRP.she_initial_data (sheBrownianInitialProfile β (B ω) lam)) ∧
      GreensCDRP.HasExponentiallyBoundedInitialMoments P
        (fun ω => sheBrownianInitialProfile β (B ω) lam) :=
by
  constructor
  · -- One linear envelope gives every Gaussian-weighted integral pathwise.
    filter_upwards [PathLaws.brownian_two_sided_ae_linear_growth_provider P
      (fun _ : Unit => B) (fun _ => hB.1) (fun _ => hB.2.1)] with ω hω
    obtain ⟨A, _, hA⟩ := (hω 1 zero_lt_one).2
    refine ⟨(sheBrownianInitialProfile β (B ω) lam).continuous.measurable.aemeasurable,
      fun _ => Real.exp_pos _, ?_⟩
    intro a ha
    apply KPZInvariance.integrable_gaussian_exp_of_linear_envelope
      ⟨fun x => β.1 * (B ω x + lam * x),
        continuous_const.mul ((B ω).continuous.add (continuous_const.mul continuous_id))⟩
      (β.1 * A) (β.1 * (1 + |lam|)) _ a ha
    intro x
    have hb := (le_abs_self (B ω x)).trans (hA () x)
    have hl := (le_abs_self (lam * x)).trans_eq (abs_mul lam x)
    have hsum : B ω x + lam * x ≤ A + (1 + |lam|) * |x| := by
      linarith only [hb, hl]
    have hmul := mul_le_mul_of_nonneg_left hsum β.2.le
    change β.1 * (B ω x + lam * x) ≤ _
    nlinarith only [hmul]
  · -- Convert the exact real moments into the BG extended moment bound.
    intro p hp
    let q := p * β.1
    let a := 1 + q * |lam| + q ^ 2 / 2
    have hq : 0 < q := mul_pos hp β.2
    refine ⟨a, by dsimp [a]; positivity, ?_⟩
    have hbound : (⨆ x : ℝ, ENNReal.ofReal (Real.exp (-(a * |x|))) *
        ∫⁻ ω, ‖sheBrownianInitialProfile β (B ω) lam x‖ₑ ^ p ∂P) ≤ 1 := by
      apply iSup_le
      intro x
      have hpow (ω : Ω) : ‖sheBrownianInitialProfile β (B ω) lam x‖ₑ ^ p =
          ENNReal.ofReal (Real.exp (q * (B ω x + lam * x))) := by
        change ‖Real.exp (β.1 * (B ω x + lam * x))‖ₑ ^ p = _
        rw [Real.enorm_of_nonneg (Real.exp_pos _).le,
          ENNReal.ofReal_rpow_of_nonneg (Real.exp_pos _).le hp.le, ← Real.exp_mul]
        congr 2
        dsimp [q]
        ring
      simp_rw [hpow]
      rw [← ofReal_integral_eq_lintegral_ofReal
        (she_brownian_initial_moments_core P B hB β lam p hp x).1
        (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le)),
        (she_brownian_initial_moments_core P B hB β lam p hp x).2,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      apply (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_one
      apply Real.exp_le_one_iff.mpr
      have hl : lam * x ≤ |lam| * |x| := (le_abs_self _).trans_eq (abs_mul lam x)
      have hpl := mul_le_mul_of_nonneg_left hl hq.le
      change -(a * |x|) + (q * lam * x + q ^ 2 * |x| / 2) ≤ 0
      dsimp [a]
      nlinarith only [hpl, abs_nonneg x]
    exact hbound.trans_lt ENNReal.one_lt_top

end KPZHorizon

end
