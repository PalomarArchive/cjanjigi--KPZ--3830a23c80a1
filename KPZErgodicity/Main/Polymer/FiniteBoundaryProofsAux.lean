module

public import KPZErgodicity.Main.Polymer.FiniteBoundary
public import GreensCDRP.Polymer.Provider.M2MExistsUniqueWithFiniteDimLaw
public import GreensCDRP.Polymer.Provider.M2MHolder
public import GreensCDRP.Polymer.Provider.M2MMarkov
public import GreensCDRP.Polymer.Provider.M2MDiracEndpoints
public import GreensCDRP.Setting.Provider.ICMMDirac
public import GreensCDRP.Polymer.OneSidedConditioning
public import GreensCDRP.KarlinMcGregor.TransitionMarginals
public import GreensCDRP.SHE.SolutionFromData
public import GreensCDRP.KMG.Provider.StochasticMonotonicity

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

/-- `sec:CDRP`, `pi-rf`: all finite-start ICM–Dirac polymers exist uniquely
on one event, shared by every start, terminal point and initial measure. -/
theorem existsUnique_icm_dirac_polymer_ae_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r t : ℝ) (hrt : r < t) (f : ↥GreensCDRP.icm) (y : ℝ),
      ∃! M : GreensCDRP.PathLaw r t,
        is_icm_dirac_polymer (Z ω) r t hrt f.1 y M := by
  classical
  -- Choose all endpoint laws on the companion's common environment event.
  filter_upwards [GreensCDRP.existsUnique_p2pPolymer_ae_provider Ω P W hW Z hZ,
    GreensCDRP.existsUnique_m2mPolymer_with_finiteDimLaw_ae_provider Ω P W hW Z hZ]
    with ω hp hm
  intro r t hrt f y
  choose Q hQ using fun a b => (hp r a t b 1 hrt).exists
  have hPair := (GreensCDRP.Provider.dirac_endpoints_mem_icmm y y f.1 f.1 f.2 f.2 4).1
  obtain ⟨M, hM, hu, _⟩ := hm 1 r t hrt f.1 (Measure.dirac y) hPair Q hQ
  refine ⟨M, ⟨f.2, Q, hM⟩, ?_⟩
  -- Component uniqueness makes the mixture independent of the supplied family.
  rintro N ⟨_, R, hR⟩
  have he : R = Q := by
    funext a b
    exact (hp r a t b 1 hrt).unique (hR.2.1 a b) (hQ a b)
  subst R
  exact hu N hR

/-- `pi-rf`: every finite mesh includes both endpoints; the initial coordinate
is integrated against `f` and the terminal coordinate against the Dirac measure. -/
theorem icm_dirac_polymer_finite_dim_law_ae_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r t : ℝ) (hrt : r < t) (f : ↥GreensCDRP.icm) (y : ℝ)
      (M : GreensCDRP.PathLaw r t), is_icm_dirac_polymer (Z ω) r t hrt f.1 y M →
      ∀ (k : ℕ) (τ : Fin (k + 2) → ↥(Set.Icc r t)) (hτ : StrictMono τ)
        (hr : (τ 0).1 = r) (ht : (τ (Fin.last (k + 1))).1 = t),
        ∃ hPair hdenPos hdenFinite hpartitionField hstep,
          M.toMeasure.map (fun X i => X (τ i)) =
            GreensCDRP.m2mFiniteDimLaw (Z ω) 1 r t hrt f.1 (Measure.dirac y)
              hPair τ hτ hr ht hdenPos hdenFinite hpartitionField hstep := by
  -- Retain both boundary coordinates in the sealed finite-dimensional law.
  filter_upwards [GreensCDRP.m2mPolymer_finiteDimLaw_ae_provider Ω P W hW Z hZ]
    with ω hω
  intro r t hrt f y M hM k τ hτ hr ht
  have hPair := hM.2.choose_spec.1
  exact ⟨hPair, hω 1 r t hrt f.1 (Measure.dirac y) hPair M hM.2 k τ hτ hr ht⟩

/-- `sec:CDRP`: the polymer starts backward from its specified terminal point. -/
theorem icm_dirac_polymer_terminal_ae_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r t : ℝ) (hrt : r < t) (f : ↥GreensCDRP.icm) (y : ℝ)
      (M : GreensCDRP.PathLaw r t), is_icm_dirac_polymer (Z ω) r t hrt f.1 y M →
      M.toMeasure {X | X ⟨t, hrt.le, le_rfl⟩ = y} = 1 := by
  classical
  filter_upwards [GreensCDRP.m2mPolymer_dirac_endpoints_ae_provider Ω P W hW Z hZ,
    GreensCDRP.existsUnique_p2pPolymer_ae_provider Ω P W hW Z hZ,
    GreensCDRP.existsUnique_m2mPolymer_with_finiteDimLaw_ae_provider Ω P W hW Z hZ]
    with ω hboundary hp hm
  intro r t hrt f y M hM
  -- Supply the auxiliary forward mixture required by the two-boundary interface.
  choose Q hQ using fun a b => (hp r a t b 1 hrt).exists
  have hPair := (GreensCDRP.Provider.dirac_endpoints_mem_icmm y y f.1 f.1 f.2 f.2 4).2
  obtain ⟨N,hN,_,_⟩ := hm 1 r t hrt (Measure.dirac y) f.1 hPair Q hQ
  -- Read the terminal half of the sealed Dirac-boundary support result.
  exact (hboundary 1 r t y y hrt f f N M ⟨Q,hN⟩ hM.2).2

/-- `sec:CDRP`: under every ICM–Dirac law paths are Holder continuous with every
exponent strictly between zero and one half, including both endpoints. -/
theorem icm_dirac_polymer_holder_ae_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r t : ℝ) (hrt : r < t) (f : ↥GreensCDRP.icm) (y : ℝ)
      (M : GreensCDRP.PathLaw r t), is_icm_dirac_polymer (Z ω) r t hrt f.1 y M →
      ∀ η : ℝ, η ∈ Set.Ioo 0 (1 / 2) →
        M.toMeasure {X | GreensCDRP.pathHolderSeminorm η X < ⊤} = 1 := by
  -- The companion support event is simultaneous in all measures and exponents.
  filter_upwards [GreensCDRP.m2mPolymer_holder_ae_provider Ω P W hW Z hZ] with ω hω
  intro r t hrt f y M hM η hη
  exact hω 1 r t η hrt f.1 (Measure.dirac y) hM.2.choose_spec.1 hη M hM.2

/-- `pi-rx`: Dirac initial data give exactly the sealed point-to-point law.
Its IsP2PPolymer characterization uses p2pFiniteDimLaw on every finite mesh. -/
theorem icm_dirac_polymer_dirac_iff_p2p_ae_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r x t y : ℝ) (hrt : r < t) (M : GreensCDRP.PathLaw r t),
      is_icm_dirac_polymer (Z ω) r t hrt (Measure.dirac x) y M ↔
        GreensCDRP.IsP2PPolymer (Z ω) 1 r x t y hrt M := by
  classical
  filter_upwards [GreensCDRP.existsUnique_p2pPolymer_ae_provider Ω P W hW Z hZ,
    existsUnique_icm_dirac_polymer_ae_provider P W hW Z hZ] with ω hp hm
  intro r x t y hrt M
  -- A double Dirac mixture equals its endpoint component.
  have hcollapse (Q : ℝ → ℝ → GreensCDRP.PathLaw r t) (N : GreensCDRP.PathLaw r t)
      (hN : GreensCDRP.IsM2MPolymer (Z ω) 1 r t hrt
        (Measure.dirac x) (Measure.dirac y) Q N) : N = Q x y := by
    exact GreensCDRP.eq_p2p_of_isM2MPolymer_dirac hN
  constructor
  · rintro ⟨_, Q, hQ⟩
    rw [hcollapse Q M hQ]
    exact hQ.2.1 x y
  · intro hM
    have hx : Measure.dirac x ∈ GreensCDRP.icm := by
      refine ⟨Measure.dirac_ne_zero, ?_⟩
      intro a _ha
      rw [lintegral_dirac]
      exact ENNReal.ofReal_lt_top
    obtain ⟨N, hN, _⟩ := hm r t hrt ⟨Measure.dirac x, hx⟩ y
    obtain ⟨Q, hQ⟩ := hN.2
    have hNP : GreensCDRP.IsP2PPolymer (Z ω) 1 r x t y hrt N := by
      rw [hcollapse Q N hQ]
      exact hQ.2.1 x y
    have heq := (hp r x t y 1 hrt).unique hM hNP
    exact heq ▸ ⟨hx, Q, hQ⟩

/-- `pi-rx`: the Dirac specialization has exactly the sealed point-to-point
finite-dimensional density, with its fixed spatial endpoints. -/
theorem point_polymer_finite_dim_law_ae_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r x t y : ℝ) (hrt : r < t) (M : GreensCDRP.PathLaw r t),
      is_icm_dirac_polymer (Z ω) r t hrt (Measure.dirac x) y M →
      ∀ (k : ℕ) (τ : Fin (k + 2) → ↥(Set.Icc r t)) (hτ : StrictMono τ),
        (τ 0).1 = r → (τ (Fin.last (k + 1))).1 = t → ∃ hden hstep,
          M.toMeasure.map (fun X => fun i : Fin k => X (τ i.succ.castSucc)) =
            GreensCDRP.p2pFiniteDimLaw (Z ω) 1 x y (fun i => (τ i).1)
              ((Subtype.strictMono_coe _).comp hτ) hden hstep := by
  -- The point-to-point characterization is exactly the interior mesh identity.
  filter_upwards [icm_dirac_polymer_dirac_iff_p2p_ae_provider P W hW Z hZ] with ω hω
  intro r x t y hrt M hM
  exact (hω r x t y hrt M).mp hM

/-- `pi-rf`: all superposition guards hold on the companion common event. -/
theorem finite_polymer_green_guards_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r t : ℝ) (hrt : r < t) (f : ↥GreensCDRP.icm) (y : ℝ),
      Integrable (fun x => GreensCDRP.sheGreen (Z ω) 1 ⟨(r,x,t,y), hrt⟩) f.1 ∧
      0 < GreensCDRP.superposition (Z ω) 1 r t y hrt f.1 ∧
      GreensCDRP.superposition (Z ω) 1 r t y hrt f.1 < ⊤ := by
  filter_upwards [GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ,
    GreensCDRP.Provider.superposition_holder_lt_top Ω P W hW Z hZ] with ω hp hf
  intro r t hrt f y
  have hc : Continuous (fun x : ℝ => GreensCDRP.sheGreen (Z ω) 1 ⟨(r,x,t,y), hrt⟩) := by
    fun_prop
  have hpos (x : ℝ) : 0 < GreensCDRP.sheGreen (Z ω) 1 ⟨(r,x,t,y), hrt⟩ :=
    mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hrt) _) (hp r x t y 1 hrt.le)
  have hfinite := ((hf f.1 f.1 f.2 f.2).1 r t y 1 hrt).1
  have hpositive : 0 < GreensCDRP.superposition (Z ω) 1 r t y hrt f.1 := by
    change 0 < ∫⁻ x, ENNReal.ofReal (GreensCDRP.sheGreen (Z ω) 1 ⟨(r,x,t,y), hrt⟩) ∂f.1
    rw [lintegral_pos_iff_support hc.measurable.ennreal_ofReal]
    have hsupp : Function.support (fun x => ENNReal.ofReal
        (GreensCDRP.sheGreen (Z ω) 1 ⟨(r,x,t,y), hrt⟩)) = Set.univ :=
      Set.eq_univ_of_forall fun x => (ENNReal.ofReal_pos.mpr (hpos x)).ne'
    rw [hsupp]
    exact Measure.measure_univ_pos.mpr f.2.1
  exact ⟨⟨hc.measurable.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (hpos x).le)).mpr hfinite⟩,
    hpositive, hfinite⟩

/-- `pi-rf`: a positive finite extended normalizer gives a real probability density. -/
theorem finite_polymer_normalize_density (μ : Measure ℝ) (g : ℝ → ℝ)
    (hg : Measurable g) (hp : ∀ x, 0 ≤ g x) (D : ℝ≥0∞)
    (hD : 0 < D ∧ D < ⊤) (hmass : (∫⁻ x, ENNReal.ofReal (g x) ∂μ) = D) :
    μ.withDensity (fun x => ENNReal.ofReal (g x) / D) =
      μ.withDensity (fun x => ENNReal.ofReal (g x / D.toReal)) ∧
    Integrable (fun x => g x / D.toReal) μ ∧
    (∫ x, g x / D.toReal ∂μ) = 1 := by
  have hi : Integrable g μ := ⟨hg.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hp)).mpr (hmass ▸ hD.2)⟩
  have hreal : (∫ x, g x ∂μ) = D.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hg.aestronglyMeasurable, hmass]
  have hdreal := ENNReal.toReal_pos hD.1.ne' hD.2.ne
  refine ⟨?_, hi.div_const _, ?_⟩
  · congr 1
    funext x
    rw [ENNReal.ofReal_div_of_pos hdreal, ENNReal.ofReal_toReal hD.2.ne]
  · rw [integral_div, hreal, div_self hdreal.ne']

/-- `pi-rf`: the three-point mesh identifies the interior coordinate law. -/
theorem finite_polymer_interior_marginal_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r s t : ℝ) (hrs : r < s) (hst : s < t)
      (f : ↥GreensCDRP.icm) (y : ℝ) (M : GreensCDRP.PathLaw r t),
      is_icm_dirac_polymer (Z ω) r t (hrs.trans hst) f.1 y M →
      M.toMeasure.map (fun X => X ⟨s,hrs.le,hst.le⟩) =
        volume.withDensity (fun w =>
          ENNReal.ofReal (GreensCDRP.sheGreen (Z ω) 1 ⟨(s,w,t,y),hst⟩) *
            GreensCDRP.superposition (Z ω) 1 r s w hrs f.1 /
            GreensCDRP.superposition (Z ω) 1 r t y (hrs.trans hst) f.1) := by
  filter_upwards [GreensCDRP.kmg_backward_marginal Ω P W hW Z hZ,
    finite_polymer_green_guards_ae P W hW Z hZ] with ω hback hg
  intro r s t hrs hst f y M hM
  -- The common superposition guards give the companion kernel's domain.
  have hdom : GreensCDRP.HasFinitePositiveBackwardBoundaryValues (Z ω) 1 r s t hrs hst f :=
    ⟨fun w => (hg r s hrs f w).2, fun x => (hg r t (hrs.trans hst) f x).2⟩
  have hm := (hback 1 r s t y hrs hst f hdom M hM.2).2.2.2.2
  rw [hm]
  -- Convert the guarded real kernel to the displayed extended density.
  have hden := hg r t (hrs.trans hst) f y
  have hdenReal := ENNReal.toReal_pos hden.2.1.ne' hden.2.2.ne
  congr 1
  funext w
  change ENNReal.ofReal (GreensCDRP.sheGreen (Z ω) 1 ⟨(s,w,t,y),hst⟩ *
      (GreensCDRP.superposition (Z ω) 1 r s w hrs f.1).toReal /
      (GreensCDRP.superposition (Z ω) 1 r t y (hrs.trans hst) f.1).toReal) = _
  rw [ENNReal.ofReal_div_of_pos hdenReal, ENNReal.ofReal_mul' ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (hg r s hrs f w).2.2.ne,
    ENNReal.ofReal_toReal hden.2.2.ne]

end KPZErgodicity

end
