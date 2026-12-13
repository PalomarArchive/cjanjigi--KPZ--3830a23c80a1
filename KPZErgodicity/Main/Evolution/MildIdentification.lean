module

public import KPZErgodicity.Main.Evolution.GreenSlab
public import GreensCDRP.SHE.SolutionFromData
public import GreensCDRP.Setting.Provider.RnFieldRegular
public import GreensCDRP.CanonicalNoise.Identification
public import GaussianAnalysis.Isonormal.Completion
public import HermiteSobolev.Frozen.Gaussian.CanonicalMeasure
public import HermiteSobolev.Frozen.ProbabilitySpace.CompletedMeasure

@[expose] public section

open MeasureTheory

namespace KPZErgodicity

/-- NEind and pr:IC:1: every Gaussian-integrable density has a unique physical value. -/
theorem she_solution_value_existsUnique_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ f : ℝ → ℝ, GreensCDRP.she_initial_data f →
      ∀ (s t y : ℝ) (hst : s < t),
        ∃! v : ℝ, GreensCDRP.she_solution_value (Z ω) 1 s t y hst f v := by
  -- Specialize the common-event continuous solution at temperature one.
  filter_upwards [GreensCDRP.she_solution_from_data_exists_general P W hW Z hZ] with ω hω
  intro f hf s t y hst
  obtain ⟨U, hU, _⟩ := hω f hf 1 zero_lt_one s
  refine ⟨U (⟨t, hst⟩, y), hU (⟨t, hst⟩, y), fun v hv => ?_⟩
  exact hv.2.2.2.2.2.1.trans (hU (⟨t, hst⟩, y)).2.2.2.2.2.1.symm


/-- thm:She1 and eq:genmild: the canonical Green field has measurable slabs and physical mild superpositions. -/
-- ERRATUM KM-E1: the deterministic initial heat term uses elapsed time t - s.
theorem exists_green_physical_solution_provider
    (ι : HermiteSobolev.Inclusion) (μ : HermiteSobolev.CanonicalMeasure ι)
    (W : HermiteSobolev.L2 → HermiteSobolev.HDual → ℝ)
    (hW : HermiteSobolev.IsWhiteNoise μ.val W) :
    letI : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma μ.val
    let P := HermiteSobolev.completedMeasure μ.val
    ∃ Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual,
      GreensCDRP.IsNormalizedGreenField P W Z ∧
      (∀ ω, Continuous (GreensCDRP.sheGreen (Z ω) 1)) ∧
      (∀ (s t : ℝ) (hst : s < t),
        Measurable[GreensCDRP.noiseFiltration P W s t hst.le]
          (fun ω => greenSlab (Z ω) s t hst)) ∧
      ∀ f : Measure ℝ, f ∈ GreensCDRP.icm → ∀ s : ℝ,
        (∀ (t : ℝ), s < t → ∀ y : ℝ,
          Integrable (fun x => GreensCDRP.heat (t - s) (y - x)) f) ∧
        ∃ U : ℝ → ℝ → HermiteSobolev.HDual → ℝ,
          GreensCDRP.IsMildSolution P W s (GreensCDRP.noiseFiltration P W s) 1
            (fun t y _ => ∫ x, GreensCDRP.heat (t - s) (y - x) ∂f) U ∧
          (∀ᵐ ω ∂P, GreensCDRP.HasContinuousPathOn (Set.Ioi s) U ω) ∧
          (∀ᵐ ω ∂P, ∀ (t : ℝ) (hst : s < t) (y : ℝ),
            Integrable (fun x => GreensCDRP.sheGreen (Z ω) 1 ⟨(s, x, t, y), hst⟩) f ∧
            0 < GreensCDRP.superposition (Z ω) 1 s t y hst f ∧
            GreensCDRP.superposition (Z ω) 1 s t y hst f < ⊤ ∧
            U t y ω = ∫ x, GreensCDRP.sheGreen (Z ω) 1 ⟨(s, x, t, y), hst⟩ ∂f ∧
            ENNReal.ofReal (U t y ω) =
              GreensCDRP.superposition (Z ω) 1 s t y hst f) ∧
          ∀ V : ℝ → ℝ → HermiteSobolev.HDual → ℝ,
            GreensCDRP.IsMildSolution P W s (GreensCDRP.noiseFiltration P W s) 1
              (fun t y _ => ∫ x, GreensCDRP.heat (t - s) (y - x) ∂f) V →
            (∀ᵐ ω ∂P, GreensCDRP.HasContinuousPathOn (Set.Ioi s) V ω) →
            GreensCDRP.IsIndistinguishableOn P (Set.Ioi s) U V := by
  -- Complete the canonical noise without changing its laws.
  have hWc := GaussianAnalysis.isIsonormalProcess_completion μ.val W
    ((GreensCDRP.hermiteSobolev_isIsonormalProcess_iff μ.val W).mp hW)
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma μ.val
  let P := HermiteSobolev.completedMeasure μ.val
  have hprob : IsProbabilityMeasure P := ⟨μ.property.1.measure_univ⟩
  let := hprob
  have hwhite : GreensCDRP.IsWhiteNoise P W :=
    (GreensCDRP.hermiteSobolev_isWhiteNoise_iff_aux P W).mp
      ((GreensCDRP.hermiteSobolev_isIsonormalProcess_iff P W).mpr hWc)
  -- Specialize the regular normalized field to temperature one and restore the heat factor.
  obtain ⟨Z, hZ, _, _, hslab⟩ :=
    GreensCDRP.Provider.exists_regular_normalizedGreenField
      HermiteSobolev.HDual P W hwhite
  refine ⟨Z, hZ, fun ω => (GreensCDRP.sheGreen (Z ω) 1).continuous, ?_, ?_⟩
  · -- Measurability of continuous slabs follows from measurability of evaluations.
    intro s t hst
    let G := GreensCDRP.noiseFiltration P W s t hst.le
    let : MeasurableSpace HermiteSobolev.HDual := G
    apply ContinuousMap.measurable_iff_eval.mpr
    intro p
    change Measurable
      (fun ω => GreensCDRP.heat (t - s) (p.2 - p.1) *
        Z ω (⟨(s, p.1, t, p.2), hst.le⟩, 1))
    have heval : Measurable
        (fun ω => Z ω (⟨(s, p.1, t, p.2), hst.le⟩, 1)) :=
      (hslab s t hst).comp (measurable_id.prodMk
        (measurable_const (a := (1, p.2, p.1))))
    exact measurable_const.mul heval
  · intro f hf s
    -- The companion fixed-measure characterization supplies mildness and uniqueness.
    obtain ⟨hint, hfinite, hmild⟩ :=
      GreensCDRP.Provider.superposition_isMildSolution_of_mem_icm
        HermiteSobolev.HDual P W hwhite Z hZ s 1
        (GreensCDRP.noiseFiltration P W s)
        (GreensCDRP.Provider.isNoiseCompatible_noiseFiltration
          HermiteSobolev.HDual P W hwhite s) f hf
    let U : ℝ → ℝ → HermiteSobolev.HDual → ℝ := fun t y ω =>
      if hst : s < t then (GreensCDRP.superposition (Z ω) 1 s t y hst f).toReal else 0
    have hU : ∀ (t : ℝ) (hst : s < t) (y : ℝ) (ω : HermiteSobolev.HDual),
        U t y ω = (GreensCDRP.superposition (Z ω) 1 s t y hst f).toReal := by
      intro t hst y ω
      exact dite_eq_left hst
    obtain ⟨hUmild, hUcont, hUunique⟩ := hmild U hU
    refine ⟨hint, U, hUmild, hUcont, ?_, ?_⟩
    · -- Positivity and finiteness convert the extended superposition to its real integral.
      filter_upwards [GreensCDRP.isRnField_ae_positive
        HermiteSobolev.HDual P W hwhite Z hZ, hfinite] with ω hp hfin
      intro t hst y
      have hc : Continuous (fun x : ℝ =>
          GreensCDRP.sheGreen (Z ω) 1 ⟨(s, x, t, y), hst⟩) :=
        (GreensCDRP.sheGreen (Z ω) 1).continuous.comp
          ((continuous_const.prodMk (continuous_id.prodMk
            (continuous_const.prodMk continuous_const))).subtype_mk (fun _ => hst))
      have hpos : ∀ x : ℝ, 0 < GreensCDRP.sheGreen (Z ω) 1 ⟨(s, x, t, y), hst⟩ :=
        fun x => mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hst) _)
          (hp s x t y 1 hst.le)
      have hpositive : 0 < GreensCDRP.superposition (Z ω) 1 s t y hst f := by
        change 0 < ∫⁻ x, ENNReal.ofReal
          (GreensCDRP.sheGreen (Z ω) 1 ⟨(s, x, t, y), hst⟩) ∂f
        rw [lintegral_pos_iff_support hc.measurable.ennreal_ofReal]
        have hsupp : Function.support (fun x => ENNReal.ofReal
            (GreensCDRP.sheGreen (Z ω) 1 ⟨(s, x, t, y), hst⟩)) = Set.univ :=
          Set.eq_univ_of_forall fun x => Function.mem_support.mpr
            (ENNReal.ofReal_pos.mpr (hpos x)).ne'
        rw [hsupp]
        exact Measure.measure_univ_pos.mpr hf.1
      have hi : Integrable (fun x =>
          GreensCDRP.sheGreen (Z ω) 1 ⟨(s, x, t, y), hst⟩) f :=
        ⟨hc.measurable.aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (hpos x).le)).mpr
            (hfin t hst y)⟩
      refine ⟨hi, hpositive, hfin t hst y, ?_, ?_⟩
      · rw [hU t hst y ω]
        exact (integral_eq_lintegral_of_nonneg_ae
          (ae_of_all _ fun x => (hpos x).le) hc.measurable.aestronglyMeasurable).symm
      · rw [hU t hst y ω, ENNReal.ofReal_toReal (hfin t hst y).ne]
    · -- Uniqueness and continuous paths give indistinguishability in the requested order.
      intro V hV hVc
      have hEq := (hUunique V hV).2 hVc
      filter_upwards [hEq] with ω hω
      intro t hst y
      exact (hω t hst y).symm

end KPZErgodicity

end
