module

public import KPZErgodicity.Main.Busemann.BrownianStartProofsAux
public import KPZErgodicity.Frozen.AppendixC.Green
public import GreensCDRP.KMG.Provider.StrictTotalPositivity

@[expose] public section

open MeasureTheory Filter

namespace KPZErgodicity

/-- Rank one of `GreensCDRP.HasStrictlyTotallyPositiveGreenFunction` gives strict
positivity of the physical Green kernel, as used in the exit-tilt run plan. -/
theorem brownian_exit_green_pos (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (S t x v : ℝ) (hst : S < t) : 0 < AppendixC.green z S v t x hst := by
  have hc (a : ℝ) : (fun _ : Fin 1 => a) ∈ GreensCDRP.weylChamber 1 := by
    intro i j hij
    exact False.elim (by omega)
  have h := hz 1 (by omega) S t hst 1 (fun _ => x) (fun _ => v) (hc x) (hc v)
  change 0 < Matrix.det (fun _ _ : Fin 1 => GreensCDRP.greenFunction z 1 S v t x hst) at h
  have he := Matrix.det_fin_one (fun _ _ => GreensCDRP.greenFunction z 1 S v t x hst : Matrix (Fin 1) (Fin 1) ℝ)
  change 0 < GreensCDRP.greenFunction z 1 S v t x hst
  exact he ▸ h

/-- `brownianStartValue_solution` supplies the full-line partition integrability,
positivity and exact integral identity used in the exit-tilt run plan. -/
theorem brownian_exit_partition_certificates (z : GreensCDRP.NormalizedGreenFunction)
    (B : C(ℝ, ℝ)) (a S t x : ℝ) (hst : S < t) (u : BrownianStartSolution)
    (hu : is_brownian_start_solution z B a S u) :
    Integrable (fun v => AppendixC.green z S v t x hst * Real.exp (B v + a * v)) ∧
    0 < brownianStartValue S u t hst.le x ∧
    brownianStartValue S u t hst.le x =
      ∫ v, AppendixC.green z S v t x hst * Real.exp (B v + a * v) := by
  have h := brownianStartValue_solution z B a S u hu t hst x
  exact ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

private theorem brownian_exit_tilt_bound (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (B : C(ℝ, ℝ)) (S t x a c b : ℝ) (hst : S < t)
    (u v : BrownianStartSolution)
    (hu : is_brownian_start_solution z B a S u)
    (hv : is_brownian_start_solution z B (a - c) S v)
    (A : Set ℝ) (hA : MeasurableSet A) (hcut : ∀ y ∈ A, c * y ≤ c * b) :
    IntegrableOn (fun y => AppendixC.green z S y t x hst * Real.exp (B y + a * y)) A ∧
    IntegrableOn (fun y => Real.exp (c * b) *
      (AppendixC.green z S y t x hst * Real.exp (B y + (a - c) * y))) A ∧
    (∫ y in A, AppendixC.green z S y t x hst * Real.exp (B y + a * y)) ≤
      Real.exp (c * b) * brownianStartValue S v t hst.le x := by
  let f : ℝ → ℝ := fun y => AppendixC.green z S y t x hst * Real.exp (B y + a * y)
  let g : ℝ → ℝ := fun y => AppendixC.green z S y t x hst * Real.exp (B y + (a - c) * y)
  have hf : Integrable f := (brownian_exit_partition_certificates z B a S t x hst u hu).1
  have hg : Integrable g := (brownian_exit_partition_certificates z B (a-c) S t x hst v hv).1
  have hgpos (y : ℝ) : 0 ≤ g y := mul_nonneg (brownian_exit_green_pos z hz S t x y hst).le (Real.exp_pos _).le
  -- Factor the slope change into an exponential and use the cutoff comparison.
  have hpoint (y : ℝ) (hy : y ∈ A) : f y ≤ Real.exp (c*b) * g y := by
    have he : f y = Real.exp (c*y) * g y := by
      dsimp [f, g]
      have heexp : Real.exp (B y + a * y) = Real.exp (c*y) * Real.exp (B y + (a-c)*y) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [heexp]
      ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hcut y hy)) (hgpos y)
  refine ⟨hf.integrableOn, (hg.const_mul _).integrableOn, ?_⟩
  -- Compare the integrals on the restriction, then enlarge to the full partition.
  calc
    (∫ y in A, f y) ≤ ∫ y in A, Real.exp (c*b) * g y := by
      apply integral_mono_ae hf.integrableOn (hg.const_mul _).integrableOn
      filter_upwards [ae_restrict_mem hA] with y hy
      exact hpoint y hy
    _ = Real.exp (c*b) * ∫ y in A, g y := by rw [integral_const_mul]
    _ ≤ Real.exp (c*b) * ∫ y, g y := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ hgpos) hg
    _ = Real.exp (c*b) * brownianStartValue S v t hst.le x := by
      rw [(brownian_exit_partition_certificates z B (a-c) S t x hst v hv).2.2]

/-- The closed-tail slope-tilt bounds for exact Brownian-start partitions; the
partition certificates are `brownianStartValue_solution`, following the exit-tilt run plan. -/
theorem brownian_start_exit_tilt_bounds (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (B : C(ℝ, ℝ)) (S t x a δ bminus bplus : ℝ) (hst : S < t) (hδ : 0 < δ)
    (u₀ uminus uplus : BrownianStartSolution)
    (h₀ : is_brownian_start_solution z B a S u₀)
    (hminus : is_brownian_start_solution z B (a - δ) S uminus)
    (hplus0 : is_brownian_start_solution z B (a + δ) S uplus) :
    IntegrableOn (fun y => AppendixC.green z S y t x hst * Real.exp (B y + a*y)) (Set.Ici bplus) ∧
    IntegrableOn (fun y => AppendixC.green z S y t x hst * Real.exp (B y + a*y)) (Set.Iic bminus) ∧
    (∫ y in Set.Ici bplus, AppendixC.green z S y t x hst * Real.exp (B y + a*y)) ≤
      Real.exp (-δ*bplus) * brownianStartValue S uplus t hst.le x ∧
    (∫ y in Set.Iic bminus, AppendixC.green z S y t x hst * Real.exp (B y + a*y)) ≤
      Real.exp (δ*bminus) * brownianStartValue S uminus t hst.le x ∧
    (∫ y in Set.Ici bplus, AppendixC.green z S y t x hst * Real.exp (B y + a*y)) /
      brownianStartValue S u₀ t hst.le x ≤
      (Real.exp (-δ*bplus) * brownianStartValue S uplus t hst.le x) / brownianStartValue S u₀ t hst.le x ∧
    (∫ y in Set.Iic bminus, AppendixC.green z S y t x hst * Real.exp (B y + a*y)) /
      brownianStartValue S u₀ t hst.le x ≤
      (Real.exp (δ*bminus) * brownianStartValue S uminus t hst.le x) / brownianStartValue S u₀ t hst.le x := by
  -- On the right tail, -δ reverses the cutoff inequality.
  have hplus : is_brownian_start_solution z B (a - -δ) S uplus := by
    simpa only [sub_neg_eq_add] using hplus0
  have hr := brownian_exit_tilt_bound z hz B S t x a (-δ) bplus hst u₀ uplus h₀ hplus
    (Set.Ici bplus) measurableSet_Ici (by intro y hy; exact mul_le_mul_of_nonpos_left hy (neg_nonpos.mpr hδ.le))
  -- On the left tail, δ preserves the cutoff inequality.
  have hl := brownian_exit_tilt_bound z hz B S t x a δ bminus hst u₀ uminus h₀ hminus
    (Set.Iic bminus) measurableSet_Iic (by intro y hy; exact mul_le_mul_of_nonneg_left hy hδ.le)
  -- The base partition is positive, so division preserves both inequalities.
  have hcert := brownian_exit_partition_certificates z B a S t x hst u₀ h₀
  exact ⟨hr.1, hl.1, hr.2.2, hl.2.2,
    div_le_div_of_nonneg_right hr.2.2 hcert.2.1.le,
    div_le_div_of_nonneg_right hl.2.2 hcert.2.1.le⟩

/-- The exact closed-tail partition bounds hold on the common event from
`GreensCDRP.Provider.greenFunction_strict_total_positivity_ae`, for all Brownian
starts and parameters in the exit-tilt run plan. -/
theorem brownian_start_exit_tilt_bounds_ae
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (B : C(ℝ, ℝ)) (S t x a δ bminus bplus : ℝ) (hst : S < t),
      0 < δ → ∀ (u₀ uminus uplus : BrownianStartSolution),
      is_brownian_start_solution (Z ω) B a S u₀ →
      is_brownian_start_solution (Z ω) B (a-δ) S uminus →
      is_brownian_start_solution (Z ω) B (a+δ) S uplus →
      IntegrableOn (fun y => AppendixC.green (Z ω) S y t x hst * Real.exp (B y + a*y)) (Set.Ici bplus) ∧
      IntegrableOn (fun y => AppendixC.green (Z ω) S y t x hst * Real.exp (B y + a*y)) (Set.Iic bminus) ∧
      (∫ y in Set.Ici bplus, AppendixC.green (Z ω) S y t x hst * Real.exp (B y + a*y)) ≤
        Real.exp (-δ*bplus) * brownianStartValue S uplus t hst.le x ∧
      (∫ y in Set.Iic bminus, AppendixC.green (Z ω) S y t x hst * Real.exp (B y + a*y)) ≤
        Real.exp (δ*bminus) * brownianStartValue S uminus t hst.le x ∧
      (∫ y in Set.Ici bplus, AppendixC.green (Z ω) S y t x hst * Real.exp (B y + a*y)) /
        brownianStartValue S u₀ t hst.le x ≤
        (Real.exp (-δ*bplus) * brownianStartValue S uplus t hst.le x) / brownianStartValue S u₀ t hst.le x ∧
      (∫ y in Set.Iic bminus, AppendixC.green (Z ω) S y t x hst * Real.exp (B y + a*y)) /
        brownianStartValue S u₀ t hst.le x ≤
        (Real.exp (δ*bminus) * brownianStartValue S uminus t hst.le x) / brownianStartValue S u₀ t hst.le x := by
  -- Select one total-positivity event before choosing any parameters or solutions.
  filter_upwards [GreensCDRP.Provider.greenFunction_strict_total_positivity_ae Ω P W hW Z hZ] with ω hz
  intro B S t x a δ bminus bplus hst hδ u₀ uminus uplus h₀ hminus hplus
  exact brownian_start_exit_tilt_bounds (Z ω) hz B S t x a δ bminus bplus hst hδ
    u₀ uminus uplus h₀ hminus hplus

end KPZErgodicity

end
