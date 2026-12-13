module

public import KPZErgodicity.Main.Green.BusemannStateMarginal
public import KPZErgodicity.Main.GreenReconstruction.FixedSignFull
public import KPZErgodicity.Main.GreenReconstruction.BusemannPathEvent
public import KPZErgodicity.Main.Green.BusemannQuotientEvolution
public import GreensCDRP.Convergence.Provider.JointContinuity
import GreensCDRP.Topology.CICM.Basic
import PathLaws.Brownian.DriftedLawsExistence
import HermiteSobolev.Symmetry.TestActions

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter

/-- `stationary_busemann_anchored_profile_ae` and
`original_noise_busemann_fixed_slope_sign_eq`: all integer starts and all
coordinates of a finite slope tuple satisfy the fixed-time conditions on one event. -/
theorem busemann_tuple_integer_profiles_ae
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
    {n : ℕ} (lam : Fin n → ℝ) :
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      (∀ i, lam i ∈ equalSignDomain (B ω)) ∧
      ∀ (s : ℤ) (i : Fin n),
        (fun x => Real.exp (B ω (lam i) .minus (((s : ℝ), 0), ((s : ℝ), x)))) ∈
          GreensCDRP.cicm ∧
        Real.exp (B ω (lam i) .minus (((s : ℝ), 0), ((s : ℝ), 0))) = 1 := by
  -- Countably many integer starts and finitely many coordinates share an event.
  have hprofiles := ae_all_iff.mpr fun s : ℤ => ae_all_iff.mpr fun i : Fin n =>
    stationary_busemann_anchored_profile_ae ι U R P W hW hrecall Z hZ B hB Q hQ s (lam i)
  -- Fixed-slope sign equality holds simultaneously for the finite tuple.
  have hsign := ae_all_iff.mpr fun i : Fin n =>
    original_noise_busemann_fixed_slope_sign_eq ι P W hW hrecall Z hZ B hB (lam i)
  exact hsign.and hprofiles

/-- `original_busemann_path_event` and `strict_green_positive`: recovery
identifies the superposition from a guarded initial profile with the raw
exponential of the cocycle, before imposing any terminal profile condition. -/
theorem busemann_raw_superposition
    (b : ContinuousCocycle) (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (s t : ℝ) (hst : s < t)
    (hf : (fun x => Real.exp (b ((s, 0), (s, x)))) ∈ GreensCDRP.cicm)
    (hrec : ∀ x : ℝ,
      Integrable (signedRecoveryIntegrand z b s 0 s t x hst) ∧
      Real.exp (b ((s, 0), (t, x))) =
        ∫ w, signedRecoveryIntegrand z b s 0 s t x hst w) :
    ∀ x : ℝ, GreensCDRP.superposition z 1 s t x hst
      (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (b ((s, 0), (s, y)))))) =
        ENNReal.ofReal (Real.exp (b ((s, 0), (t, x)))) := by
  intro x
  -- The density and Green kernel are measurable and the recovery integrand is nonnegative.
  have hk : Measurable (fun w : ℝ => ENNReal.ofReal
      (GreensCDRP.sheGreen z 1 ⟨(s,w,t,x), hst⟩)) := by
    exact ((GreensCDRP.sheGreen z 1).continuous.comp (by fun_prop)).measurable.ennreal_ofReal
  have hfmeas : Measurable (fun w : ℝ => ENNReal.ofReal (Real.exp (b ((s,0),(s,w))))) :=
    hf.1.measurable.ennreal_ofReal
  have hnonneg (w : ℝ) : 0 ≤ signedRecoveryIntegrand z b s 0 s t x hst w :=
    mul_nonneg (strict_green_positive z hz s t hst w x).le (Real.exp_nonneg _)
  -- Transport the real recovery integral to the nonnegative superposition integral.
  change (∫⁻ w, ENNReal.ofReal (GreensCDRP.sheGreen z 1 ⟨(s,w,t,x), hst⟩)
    ∂(volume.withDensity (fun w => ENNReal.ofReal (Real.exp (b ((s,0),(s,w))))))) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hfmeas hk]
  simp only [Pi.mul_apply]
  rw [show (∫⁻ w, ENNReal.ofReal (Real.exp (b ((s,0),(s,w)))) *
      ENNReal.ofReal (GreensCDRP.sheGreen z 1 ⟨(s,w,t,x), hst⟩)) =
      ∫⁻ w, ENNReal.ofReal (signedRecoveryIntegrand z b s 0 s t x hst w) from
    lintegral_congr (fun w => by
      simp only [signedRecoveryIntegrand]
      rw [mul_comm (GreensCDRP.sheGreen z 1 ⟨(s,w,t,x), hst⟩),
        ENNReal.ofReal_mul (Real.exp_nonneg _)]),
    ← ofReal_integral_eq_lintegral_ofReal (hrec x).1 (ae_of_all _ hnonneg), ← (hrec x).2]

/-- `eq:CICM`: multiplication by a positive constant preserves the continuous
Gaussian-integrable density domain. -/
theorem cicm_pos_mul (f : GreensCDRP.cicm) (c : ℝ) (hc : 0 < c) :
    (fun x => c * f.1 x) ∈ GreensCDRP.cicm := by
  refine ⟨continuous_const.mul f.2.1, fun x => mul_pos hc (f.2.2.1 x), ?_⟩
  intro a ha
  -- Scale the integrable Gaussian-weighted profile and transport its finite integral.
  have hi := (GreensCDRP.integrable_cicm f ha).const_mul c
  have hi' : Integrable (fun x : ℝ => Real.exp (-(a * x ^ 2)) * (c * f.1 x)) := by
    convert hi using 1; funext x; ring
  exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun x =>
    mul_nonneg (Real.exp_pos _).le (mul_nonneg hc.le (f.2.2.1 x).le)))).1 hi'.2

/-- `thm:jcont` and `original_busemann_path_event`: the CICM-valued
superposition and cocycle additivity yield the normalized terminal profile. -/
theorem busemann_terminal_profile_cicm
    (b : ContinuousCocycle) (z : GreensCDRP.NormalizedGreenFunction)
    (hz : GreensCDRP.HasStrictlyTotallyPositiveGreenFunction z)
    (s t : ℝ) (hst : s < t)
    (hf : (fun x => Real.exp (b ((s, 0), (s, x)))) ∈ GreensCDRP.cicm)
    (g : GreensCDRP.cicm)
    (hg : ∀ x, g.1 x = (GreensCDRP.superposition z 1 s t x hst
      (volume.withDensity (fun y => ENNReal.ofReal (Real.exp (b ((s,0),(s,y))))))).toReal)
    (hadd : ∀ x, b ((s,0),(t,0)) + b ((t,0),(t,x)) = b ((s,0),(t,x)))
    (hrec : ∀ x : ℝ,
      Integrable (signedRecoveryIntegrand z b s 0 s t x hst) ∧
      Real.exp (b ((s, 0), (t, x))) =
        ∫ w, signedRecoveryIntegrand z b s 0 s t x hst w) :
    (fun x => Real.exp (b ((t,0),(t,x)))) ∈ GreensCDRP.cicm := by
  -- Recovery gives the raw evolved profile without constructing a terminal subtype.
  have hraw := busemann_raw_superposition b z hz s t hst hf hrec
  have hg' (x : ℝ) : g.1 x = Real.exp (b ((s,0),(t,x))) := by
    rw [hg x, hraw x, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  -- Additivity and inverse positive scaling identify the normalized profile.
  have heq : (fun x => Real.exp (b ((t,0),(t,x)))) =
      (fun x => Real.exp (-(b ((s,0),(t,0)))) * g.1 x) := by
    funext x
    rw [hg' x, ← hadd x, ← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact cicm_pos_mul g _ (Real.exp_pos _)

/-- `stationary_busemann_anchored_profile_ae`, `original_busemann_path_event`,
`original_noise_busemann_fixed_slope_sign_eq`, and `thm:jcont`: the actual
signed cocycle belongs to the tuple domain at every real time almost surely,
and its exact sample preimage is measurable in the completed sigma algebra. -/
theorem busemann_tuple_domain_event
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (Q : Measure C(ℝ, ℝ)) [IsProbabilityMeasure Q]
    (hQ : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q)
    {n : ℕ} (lam : Fin n → ℝ) :
    @MeasurableSet _ (HermiteSobolev.completedSigma P.1) {ω | B ω ∈ busemannTupleDomain lam} ∧
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, B ω ∈ busemannTupleDomain lam := by
  let : IsProbabilityMeasure P.1 := P.property.1
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P.1) := ⟨measure_univ (μ := P.1)⟩
  obtain ⟨E, hEm, hE, hpath⟩ := original_busemann_path_event P.1 W hW Z hZ B hB
  have hEae : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, ω ∈ E :=
    ae_iff.mpr ((prob_compl_eq_zero_iff hEm).mpr hE)
  have hjoint : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      ∃ F : (ℝ × GreensCDRP.cicm × {q : ℝ × ℝ // q.1 ≤ q.2}) → GreensCDRP.cicm,
        ∀ (β : ℝ) (f : GreensCDRP.cicm) (s t : ℝ) (h : s < t),
          (F (β, f, ⟨(s,t), h.le⟩)).1 =
            fun x => (GreensCDRP.superposition (Z ω) β s t x h
              (volume.withDensity (fun y => ENNReal.ofReal (f.1 y)))).toReal := by
    have h := @GreensCDRP.Provider.superposition_joint_continuous_ae _ HermiteSobolev.instMeasurableSpaceHDual P.1 P.property.1 W hW Z hZ
    change ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, _ at h
    filter_upwards [h] with ω hω
    obtain ⟨_, _, _, _, F, G, hF, hzero, hcont, hcont'⟩ := hω
    exact ⟨F, fun β f s t hst => (hF β f s t hst).1⟩
  have hpos : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      GreensCDRP.HasStrictlyTotallyPositiveGreenFunction (Z ω) :=
    @GreensCDRP.Provider.greenFunction_strict_total_positivity_ae _ HermiteSobolev.instMeasurableSpaceHDual P.1 P.property.1 W hW Z hZ
  have hall : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1,
      B ω ∈ busemannTupleDomain lam := by
    filter_upwards [busemann_tuple_integer_profiles_ae ι U R P W hW hrecall Z hZ B hB Q hQ lam,
      hEae, hjoint, hpos] with ω hfixed hω hF hz
    obtain ⟨F, hF⟩ := hF
    obtain ⟨_, _, hadd, _, hrec⟩ := hpath ω hω
    refine ⟨hfixed.1, ?_⟩
    intro t i
    -- A preceding integer supplies an admissible initial profile.
    obtain ⟨s, hst⟩ := exists_int_lt t
    let f : GreensCDRP.cicm := ⟨_, (hfixed.2 s i).1⟩
    refine ⟨?_, ?_⟩
    · -- Recovery and the common CICM evolution transfer membership to t.
      apply busemann_terminal_profile_cicm (B ω (lam i) .minus) (Z ω) hz (s : ℝ) t hst f.2
        (F (1, f, ⟨((s : ℝ), t), hst.le⟩))
      · intro x
        exact congrFun (hF 1 f s t hst) x
      · intro x
        exact hadd (lam i) .minus s 0 t 0 t x
      · intro x
        exact ⟨(hrec s t s 0 x (lam i) .minus hst).1,
          (hrec s t s 0 x (lam i) .minus hst).2.2⟩
    · -- Additivity forces the cocycle to vanish at identical endpoints.
      have h := hadd (lam i) .minus t 0 t 0 t 0
      have hz' : B ω (lam i) .minus ((t,0),(t,0)) = 0 := by linarith
      rw [hz', Real.exp_zero]
  -- The complement is null, hence measurable for the completed measure.
  have hnull : HermiteSobolev.completedMeasure P.1 {ω | B ω ∉ busemannTupleDomain lam} = 0 :=
    ae_iff.mp hall
  let : (HermiteSobolev.completedMeasure P.1).IsComplete := Measure.completion.isComplete P.1
  refine ⟨?_, hall⟩
  simpa only [Set.compl_ofPred, not_not] using (measurableSet_of_null hnull).compl

/-- `busemann_tuple_domain_event`, with the standard Brownian path law and
symmetry actions supplied by their existence theorems: the actual Busemann
tuple has a measurable full sample domain. -/
theorem original_busemann_tuple_domain_event
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    {n : ℕ} (lam : Fin n → ℝ) :
    @MeasurableSet _ (HermiteSobolev.completedSigma P.1) {ω | B ω ∈ busemannTupleDomain lam} ∧
    ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, B ω ∈ busemannTupleDomain lam := by
  -- Choose the accepted symmetry actions and a standard Brownian path law.
  obtain ⟨U₀, hU, _⟩ := HermiteSobolev.L2Actions.exists_unique
  let U : HermiteSobolev.L2Actions := ⟨U₀, hU⟩
  obtain ⟨R₀, hR, _⟩ := HermiteSobolev.TestActions.exists_unique ι U
  let R : HermiteSobolev.TestActions ι U := ⟨R₀, hR⟩
  obtain ⟨Q, ⟨hQ, hBrownian⟩, _⟩ :=
    PathLaws.existsUnique_two_sided_brownian_with_drift_law_provider 1 0 (by norm_num)
  let : IsProbabilityMeasure Q := hQ
  have hstd : PathLaws.IsTwoSidedBrownianReal (fun b : C(ℝ, ℝ) => b) Q :=
    (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider Q _).mpr hBrownian
  -- Apply the common-event result without extra parameters in the conclusion.
  exact busemann_tuple_domain_event ι U R P W hW hrecall Z hZ B hB Q hstd lam

end KPZErgodicity
end
