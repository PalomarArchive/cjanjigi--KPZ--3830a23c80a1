module

public import KPZInvariance.Frozen.BI.K1Setting.Setting
public import KPZInvariance.Frozen.BI.K1Setting.InitialProfile
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSlice
public import KPZInvariance.Frozen.BI.K17bSlice.CicmSliceInclusion
public import KPZInvariance.Frozen.BI.K18aFutureIndependence.FutureNoise
public import KPZInvariance.Frozen.BI.K17bSlice.InstBorelSpaceCicmSlice
public import KPZInvariance.Invariance.MainPrep.ProfileAdapters
public import KPZInvariance.Noise.FutureIndependence

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZInvariance

/-- At the identity endpoint, a measurable initial slice and the continuous
initial profile have product law with future noise; [BI-7.3], [BI-7.5]. -/
theorem exists_brownian_initial_joint_versions_provider
    {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (S : Setting P) (lam t : ℝ) :
    ∃ F : Ω → CicmSlice, Measurable F ∧
      (∀ᵐ ω ∂P, cicmSliceInclusion (F ω) = initialProfile (S.B ω) lam) ∧
      Measure.map (fun ω => (F ω, futureNoise S.W t ω)) P =
        (Measure.map F P).prod (Measure.map (futureNoise S.W t) P) ∧
      Measure.map (fun ω => (initialProfile (S.B ω) lam, futureNoise S.W t ω)) P =
        (Measure.map (fun ω => initialProfile (S.B ω) lam) P).prod
          (Measure.map (futureNoise S.W t) P) := by
  -- Keep the slice version a measurable function of the initial profile.
  obtain ⟨r, hr, hrid, _⟩ := exists_measurable_cicmSlice_retraction
  let f : Ω → C(ℝ, ℝ) := fun ω => initialProfile (S.B ω) lam
  let F : Ω → CicmSlice := fun ω => r (f ω)
  have hmB : Measurable S.B := aemeasurable_iff_measurable.mp
    S.brownian.aemeasurable_and_zero_provider.1
  have hfm : Measurable f := (continuous_initialProfile lam).measurable.comp hmB
  have hFm : Measurable F := hr.comp hfm
  have hFprof : ∀ᵐ ω ∂P, cicmSliceInclusion (F ω) = initialProfile (S.B ω) lam := by
    filter_upwards [initialProfile_ae_mem_cicmSlice_provider P S lam] with ω hω
    obtain ⟨u, hu⟩ := hω
    change cicmSliceInclusion (r (initialProfile (S.B ω) lam)) = _
    rw [← hu, hrid]
  -- Restrict the entire independent noise vector to its future coordinates.
  have hrestrict : Measurable
      (fun w : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → ℝ =>
        fun h : ↥(GreensCDRP.timeBandL2 (t : EReal) ⊤ (EReal.coe_lt_top t)) => w h.1) :=
    measurable_pi_iff.mpr (fun h => measurable_pi_apply h.1)
  have hind : IndepFun f (futureNoise S.W t) P :=
    S.independent.comp (continuous_initialProfile lam).measurable hrestrict
  have hindF : IndepFun F (futureNoise S.W t) P := hind.comp hr measurable_id
  have hfuture := measurable_futureNoise S.W S.white_noise.1 t
  -- Independence gives each product identity directly.
  exact ⟨F, hFm, hFprof,
    hindF.map_prod_eq_prod_map_map hFm.aemeasurable hfuture.aemeasurable,
    hind.map_prod_eq_prod_map_map hfm.aemeasurable hfuture.aemeasurable⟩

end KPZInvariance
