module

public import KPZHorizon.Frozen.HighTemperatureLimit.HorizonTemperatureProfiles
public import KPZHorizon.Frozen.HighTemperatureLimit.HorizonRescaledProfiles
public import KPZHorizon.Frozen.HighTemperatureLimit.BrownianAffineProfiles

public import KPZHorizon.Horizon
public import KPZHorizon.HorizonExistence
public import KPZHorizon.InputsLaw
public import KPZHorizon.HighTemperatureLimitAux2

@[expose] public section

/-!
# The high-temperature rescalings of the KPZ horizon

H `thm:SHlimit`, final paragraph for `tempscal` and `KPZscal`.
Gamma concentration gives the common Brownian limit; horizon scaling
transfers it to the rescaling at fixed inverse temperature.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Queues

namespace KPZHorizon

/-- H `tempscal`: evaluate the horizon profile at the doubled spatial coordinate. -/
theorem horizonTemperatureProfiles_apply {k : ℕ} (lam : OrderedDrifts k)
    (F : HorizonPath) (x : ℝ) (i : Fin k) :
    horizonTemperatureProfiles lam F x i = F.1 (lam.1 i) (2 * x) := rfl

/-- H `KPZscal`: evaluate the shifted profile with its height and spatial rescaling. -/
theorem horizonRescaledProfiles_apply (γ : PositiveTemperature) (α : ℝ) {k : ℕ} (lam : OrderedDrifts k)
    (F : HorizonPath) (x : ℝ) (i : Fin k) :
    horizonRescaledProfiles γ α lam F x i =
      γ.1⁻¹ * F.1 (α + γ.1⁻¹ * lam.1 i) (2 * γ.1 ^ 2 * x) -
        2 * γ.1 * α * x := by
  change γ.1⁻¹ * F.1 (α + γ.1⁻¹ * lam.1 i) (γ.1 ^ 2 * (2 * x)) +
    (-γ.1 * α) * (2 * x) = _
  have hspace : γ.1 ^ 2 * (2 * x) = 2 * γ.1 ^ 2 * x := by ring
  rw [hspace]
  ring

/-- H `thm:SHlimit`: all affine profiles use the same Brownian path. -/
theorem brownianAffineProfiles_apply {k : ℕ} (lam : OrderedDrifts k)
    (B : C(ℝ, ℝ)) (x : ℝ) (i : Fin k) :
    brownianAffineProfiles lam B x i = B (2 * x) + 2 * lam.1 i * x := rfl

/-- H `thm:SHlimit`, final paragraph for `tempscal`: the finite drift
vector at inverse temperature tending to zero converges to affine shifts
of one standard two-sided Brownian path.
The proof follows `thm:lambda-F`, `XYconv`, `itm:KPZHBM` and `itm:shinv`,
then the finite union bound and Brownian marginal tightness. -/
-- ERRATUM KH-E8: normalize the Gamma variable by γ; reanchor negative positions.
theorem horizon_high_temperature_limit_provider
    {k : ℕ} (lam : OrderedDrifts k)
    (μ : PositiveTemperature → Measure HorizonPath)
    (hμ : ∀ γ : PositiveTemperature, is_kpz_horizon_law γ (μ γ))
    (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : PathLaws.IsTwoSidedBrownianReal (fun B => B) W) :
    Tendsto (fun γ : PositiveTemperature =>
      ProbabilityMeasure.map (⟨μ γ, (hμ γ).1⟩ : ProbabilityMeasure HorizonPath)
        (horizonTemperatureProfiles lam))
      (Filter.comap (Subtype.val : PositiveTemperature → ℝ) (𝓝[>] (0 : ℝ)))
      (𝓝 (W.map (brownianAffineProfiles lam))) := by
  -- Work along an arbitrary sequence of inverse temperatures; the whole-line
  -- adapter supplies tightness and the finite spatial limit.
  apply Filter.tendsto_of_seq_tendsto
  intro γ hγ
  have hγ0 : Tendsto (fun n => (γ n).1) atTop (𝓝 0) :=
    (tendsto_comap_iff.mp hγ).mono_right nhdsWithin_le_nhds
  have hpath := HighTemperature.horizon_path_limit
    lam γ hγ0 (fun n => μ (γ n)) (fun n => hμ (γ n)) W hW
  let double : C(ℝ, Fin k → ℝ) → C(ℝ, Fin k → ℝ) :=
    fun f => f.comp (PathLaws.linearDriftPath 2)
  have hd : Continuous double := ContinuousMap.continuous_precomp _
  have hAffine : Continuous (fun B : C(ℝ, ℝ) => PathLaws.WholeLine.bundleProfiles
      (fun i : Fin k => B + PathLaws.linearDriftPath (lam.1 i))) :=
    PathLaws.WholeLine.continuous_bundleProfiles_provider.comp
      (continuous_pi fun _ => continuous_id.add continuous_const)
  have hmap (n : ℕ) : ProbabilityMeasure.map
      (ProbabilityMeasure.map (⟨μ (γ n), (hμ (γ n)).1⟩ : ProbabilityMeasure HorizonPath)
        (PathLaws.Cadlag.profileProjection lam.1)) double =
      ProbabilityMeasure.map (⟨μ (γ n), (hμ (γ n)).1⟩ : ProbabilityMeasure HorizonPath)
        (horizonTemperatureProfiles lam) := by
    apply Subtype.ext
    exact Measure.map_map hd.measurable (PathLaws.Cadlag.measurable_profileProjection_provider lam.1)
  have hlimit : ProbabilityMeasure.map
      (W.map (fun B => PathLaws.WholeLine.bundleProfiles
        (fun i : Fin k => B + PathLaws.linearDriftPath (lam.1 i)))) double =
      W.map (brownianAffineProfiles lam) := by
    apply Subtype.ext
    change ((W : Measure C(ℝ, ℝ)).map _).map double = (W : Measure C(ℝ, ℝ)).map _
    rw [Measure.map_map hd.measurable hAffine.measurable]
    congr 1
    funext B
    apply ContinuousMap.ext
    intro x
    funext i
    change B (2 * x) + lam.1 i * (2 * x) = B (2 * x) + 2 * lam.1 i * x
    ring
  have ht := (ProbabilityMeasure.continuous_map hd).continuousAt.tendsto.comp hpath
  simpa only [Function.comp_def, hmap, hlimit] using ht

/-- H `thm:SHlimit`, final paragraph for `KPZscal`: apply horizon scaling
`itm:KHscale` and the first high-temperature limit at inverse
temperature `βγ`. -/
-- ERRATUM KH-E7: the scaled inverse temperature is βγ.
theorem horizon_rescaled_high_temperature_limit_provider
    (β : PositiveTemperature) (α : ℝ)
    {k : ℕ} (lam : OrderedDrifts k)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (W : ProbabilityMeasure C(ℝ, ℝ))
    (hW : PathLaws.IsTwoSidedBrownianReal (fun B => B) W) :
    Tendsto (fun γ : PositiveTemperature =>
      ProbabilityMeasure.map (⟨μ, hμ.1⟩ : ProbabilityMeasure HorizonPath)
        (horizonRescaledProfiles γ α lam))
      (Filter.comap (Subtype.val : PositiveTemperature → ℝ) (𝓝[>] (0 : ℝ)))
      (𝓝 (W.map (brownianAffineProfiles lam))) := by
  -- Choose horizon laws using the existence theorem.
  choose P hP using fun θ => (kpz_horizon_law_exists_unique_provider θ).exists
  have htemp := horizon_high_temperature_limit_provider
    lam (fun θ => (P θ).toMeasure) hP W hW
  have he (γ : PositiveTemperature) :
      ProbabilityMeasure.map (⟨μ, hμ.1⟩ : ProbabilityMeasure HorizonPath)
        (horizonRescaledProfiles γ α lam) =
      ProbabilityMeasure.map (P (temperatureProduct β γ)) (horizonTemperatureProfiles lam) := by
    -- Evaluate the full-family scaling identity at the shifted drifts,
    -- then double the spatial coordinate.
    let e : (ℝ → C(ℝ, ℝ)) → C(ℝ, Fin k → ℝ) := fun G =>
      PathLaws.WholeLine.bundleProfiles (fun i =>
        (G (α + γ.1⁻¹ * lam.1 i)).comp (PathLaws.linearDriftPath 2))
    have me : Measurable e :=
      PathLaws.WholeLine.continuous_bundleProfiles_provider.measurable.comp
        (Measurable.of_eval fun i =>
          (ContinuousMap.continuous_precomp (PathLaws.linearDriftPath 2)).measurable.comp
            (measurable_pi_apply (α + γ.1⁻¹ * lam.1 i)))
    have hs := horizon_scaling_invariance_provider β γ (-γ.1 * α)
      μ (P (temperatureProduct β γ)) hμ (hP (temperatureProduct β γ))
    have hd := hs.comp me
    have hshift (l : ℝ) : γ.1 * (α + γ.1⁻¹ * l) + (-γ.1 * α) = l := by
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ γ.2.ne', one_mul]
      ring
    have hfun : e ∘ horizonReindexedFamily γ (-γ.1 * α) =
        horizonTemperatureProfiles lam := by
      funext F
      apply ContinuousMap.ext
      intro x
      funext i
      change F.1 (γ.1 * (α + γ.1⁻¹ * lam.1 i) + (-γ.1 * α)) (2 * x) =
        F.1 (lam.1 i) (2 * x)
      rw [hshift]
    change IdentDistrib (horizonRescaledProfiles γ α lam)
      (e ∘ horizonReindexedFamily γ (-γ.1 * α)) μ
      (P (temperatureProduct β γ)).toMeasure at hd
    rw [hfun] at hd
    exact Subtype.ext hd.map_eq
  -- Multiplication by the fixed positive β preserves approach to zero
  -- through positive inverse temperatures.
  have hv : Tendsto (Subtype.val : PositiveTemperature → ℝ)
      (Filter.comap (Subtype.val : PositiveTemperature → ℝ) (𝓝[>] (0 : ℝ)))
      (𝓝[>] (0 : ℝ)) := tendsto_comap
  have hθ : Tendsto (temperatureProduct β)
      (Filter.comap (Subtype.val : PositiveTemperature → ℝ) (𝓝[>] (0 : ℝ)))
      (Filter.comap (Subtype.val : PositiveTemperature → ℝ) (𝓝[>] (0 : ℝ))) := by
    apply tendsto_comap_iff.mpr
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa only [temperatureProduct, Function.comp_def, mul_zero] using
        (hv.mono_right nhdsWithin_le_nhds).const_mul β.1
    · exact .of_forall fun γ => (temperatureProduct β γ).2
  apply (htemp.comp hθ).congr'
  exact .of_forall fun γ => (he γ).symm

end KPZHorizon
