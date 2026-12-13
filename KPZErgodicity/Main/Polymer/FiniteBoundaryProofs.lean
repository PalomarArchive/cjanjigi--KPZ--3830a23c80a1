module

public import KPZErgodicity.Main.Polymer.FiniteBoundaryProofsAux
public import GreensCDRP.SHE.SolutionFromData
public import GreensCDRP.Polymer.OneSidedConditioning
public import Mathlib.Probability.ConditionalExpectation

@[expose] public section

namespace KPZErgodicity

open MeasureTheory
open scoped ENNReal

/-- `sec:CDRP`: the observed endpoints specify the conditional bridge. -/
theorem icm_dirac_polymer_condExp_segment_ae_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r u v t : ℝ) (hru : r < u) (huv : u < v) (hvt : v < t)
      (f : ↥GreensCDRP.icm) (y : ℝ) (M : GreensCDRP.PathLaw r t),
      is_icm_dirac_polymer (Z ω) r t (hru.trans (huv.trans hvt)) f.1 y M →
      ∀ Qseg : ℝ → ℝ → GreensCDRP.PathLaw u v,
        (∀ a b, GreensCDRP.IsP2PPolymer (Z ω) 1 u a v b huv (Qseg a b)) →
      ∀ F : GreensCDRP.Path u v → ℝ, Measurable F →
        (∃ C : ℝ, ∀ X, |F X| ≤ C) →
        let ambient : MeasurableSpace (GreensCDRP.Path r t) := inferInstance
        let outside := GreensCDRP.outsidePathSigma hru huv hvt
        letI : MeasurableSpace (GreensCDRP.Path r t) := ambient
        let test : GreensCDRP.Path r t → ℝ := fun X =>
          F (GreensCDRP.restrictPath hru.le hvt.le X)
        let predicted : GreensCDRP.Path r t → ℝ := fun X =>
          ∫ Y, F Y ∂(Qseg (X ⟨u, hru.le, (huv.trans hvt).le⟩)
            (X ⟨v, (hru.trans huv).le, hvt.le⟩)).toMeasure
        outside ≤ ambient ∧ (∀ a b, Integrable F (Qseg a b).toMeasure) ∧
        Integrable test M.toMeasure ∧ Integrable predicted M.toMeasure ∧
        @Measurable _ _ outside inferInstance predicted ∧
        condExp outside M.toMeasure test =ᵐ[M.toMeasure] predicted := by
  filter_upwards [GreensCDRP.m2mPolymer_condExp_segment_ae_provider Ω P W hW Z hZ] with ω hω
  intro r u v t hru huv hvt f y M hM Qseg hQseg F hF hb
  -- Apply the sealed outside-segment conditional expectation identity.
  obtain ⟨hout, hi, ht, hm, he⟩ := hω 1 r u v t hru huv hvt f.1
    (Measure.dirac y) hM.2.choose_spec.1 M hM.2 Qseg hQseg F hF hb
  dsimp only at hout hi ht hm he ⊢
  -- The bounded segment expectation is integrable under the probability law.
  obtain ⟨C, hC⟩ := hb
  have hp : Integrable (fun X : GreensCDRP.Path r t =>
      ∫ Y, F Y ∂(Qseg (X ⟨u, hru.le, (huv.trans hvt).le⟩)
        (X ⟨v, (hru.trans huv).le, hvt.le⟩)).toMeasure) M.toMeasure := by
    apply (integrable_const C).mono' (hm.mono hout le_rfl).aestronglyMeasurable
    apply ae_of_all
    intro X
    have hbound := norm_integral_le_of_norm_le_const
      (μ := (Qseg (X ⟨u, hru.le, (huv.trans hvt).le⟩)
        (X ⟨v, (hru.trans huv).le, hvt.le⟩)).toMeasure)
      (ae_of_all _ fun Y => (show ‖F Y‖ ≤ C from hC Y))
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using hbound
  exact ⟨hout, hi, ht, hp, hm, he⟩

/-- `lm:mono`: specialize the companion order, using the general Borel extension. -/
theorem icm_dirac_polymer_stoch_mono_ae_of_borel_extension
    (borel_extension : ∀ {s t : ℝ}
    (Q R : ProbabilityMeasure C(Set.Icc s t, ℝ))
    (_hcont : ∀ F : C(C(Set.Icc s t, ℝ), ℝ), (∃ C : ℝ, ∀ X, |F X| ≤ C) →
      (∀ X Y, (∀ u, X u ≤ Y u) → F X ≤ F Y) →
      Integrable F (Q : Measure C(Set.Icc s t, ℝ)) ∧
      Integrable F (R : Measure C(Set.Icc s t, ℝ)) ∧
      (∫ X, F X ∂(Q : Measure C(Set.Icc s t, ℝ))) ≤ ∫ X, F X ∂(R : Measure C(Set.Icc s t, ℝ))),
    ∀ G : C(Set.Icc s t, ℝ) → ℝ, Measurable G →
      (∃ C : ℝ, ∀ X, |G X| ≤ C) →
      (∀ X Y, (∀ u, X u ≤ Y u) → G X ≤ G Y) →
      Integrable G (Q : Measure C(Set.Icc s t, ℝ)) ∧
      Integrable G (R : Measure C(Set.Icc s t, ℝ)) ∧
      (∫ X, G X ∂(Q : Measure C(Set.Icc s t, ℝ))) ≤ ∫ X, G X ∂(R : Measure C(Set.Icc s t, ℝ)))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r t : ℝ) (hrt : r < t) (f : ↥GreensCDRP.icm)
      (x y : ℝ), x < y → ∀ M N : GreensCDRP.PathLaw r t,
      is_icm_dirac_polymer (Z ω) r t hrt f.1 x M →
      is_icm_dirac_polymer (Z ω) r t hrt f.1 y N →
      GreensCDRP.StochLE M.toMeasure N.toMeasure ∧
      ∀ F : GreensCDRP.Path r t → ℝ, Measurable F →
        (∃ C : ℝ, ∀ X, |F X| ≤ C) →
        (∀ X Y, (∀ u, X u ≤ Y u) → F X ≤ F Y) →
        Integrable F M.toMeasure ∧ Integrable F N.toMeasure ∧
        (∫ X, F X ∂M.toMeasure) ≤ ∫ X, F X ∂N.toMeasure := by
  classical
  filter_upwards [GreensCDRP.Provider.polymer_stochastic_monotonicity_ae Ω P W hW Z hZ,
    GreensCDRP.existsUnique_p2pPolymer_ae_provider Ω P W hW Z hZ,
    GreensCDRP.existsUnique_m2mPolymer_with_finiteDimLaw_ae_provider Ω P W hW Z hZ]
    with ω horder hp hm
  intro r t hrt f x y hxy M N hM hN
  -- Construct the auxiliary forward laws needed by the two-direction companion API.
  have hd : Measure.dirac x ∈ GreensCDRP.icm := by
    refine ⟨Measure.dirac_ne_zero, ?_⟩
    intro a _ha
    rw [lintegral_dirac]
    exact ENNReal.ofReal_lt_top
  choose Q hQ using fun a b => (hp r a t b 1 hrt).exists
  have hpair (a : ℝ) := (GreensCDRP.Provider.dirac_endpoints_mem_icmm a a
    (Measure.dirac x) (Measure.dirac x) hd hd 4).2
  obtain ⟨A, hA, _, _⟩ := hm 1 r t hrt (Measure.dirac x) (Measure.dirac x) (hpair x) Q hQ
  obtain ⟨B, hB, _, _⟩ := hm 1 r t hrt (Measure.dirac y) (Measure.dirac x) (hpair y) Q hQ
  have ho := (horder r t hrt 1 x y hxy x y hxy f ⟨Measure.dirac x, hd⟩
    A B M N ⟨Q, hA⟩ ⟨Q, hB⟩ hM.2 hN.2).2
  exact ⟨ho, borel_extension M N ho.2.2⟩

/-- `pi-rf`: normalize the semigroup identity to obtain the interior density. -/
theorem icm_dirac_polymer_interior_density_ae_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r s s' : ℝ) (hrs : r < s) (hss' : s < s')
      (f : ↥GreensCDRP.icm) (w' : ℝ),
      ∃ (hnum : ∀ w : ℝ,
          Integrable (fun x => GreensCDRP.sheGreen (Z ω) 1 ⟨(r, x, s, w), hrs⟩) f.1 ∧
          0 < GreensCDRP.superposition (Z ω) 1 r s w hrs f.1 ∧
          GreensCDRP.superposition (Z ω) 1 r s w hrs f.1 < ⊤), ∃ hden,
        piRfKernel (Z ω) r s s' hrs.le hss' f w' hden =
          volume.withDensity (fun w => ENNReal.ofReal
            (piRfInteriorDensity (Z ω) r s s' hrs hss' f w w' (hnum w) hden)) ∧
        Integrable (fun w =>
          piRfInteriorDensity (Z ω) r s s' hrs hss' f w w' (hnum w) hden) ∧
        (∫ w, piRfInteriorDensity (Z ω) r s s' hrs hss' f w w' (hnum w) hden) = 1 := by
  filter_upwards [finite_polymer_green_guards_ae P W hW Z hZ,
    GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ,
    GreensCDRP.Provider.superposition_semigroup Ω P W hW Z hZ] with ω hg hp hsemi
  intro r s s' hrs hss' f w'
  let := GreensCDRP.isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl f.2)
  have hnum := hg r s hrs f
  have hden := hg r s' (hrs.trans hss') f w'
  let D := GreensCDRP.superposition (Z ω) 1 r s' w' (hrs.trans hss') f.1
  let g : ℝ → ℝ := fun w => GreensCDRP.sheGreen (Z ω) 1 ⟨(s,w,s',w'),hss'⟩ *
    (GreensCDRP.superposition (Z ω) 1 r s w hrs f.1).toReal
  have hm : Measurable g := by
    exact (show Continuous (fun w : ℝ => GreensCDRP.sheGreen (Z ω) 1
      ⟨(s,w,s',w'),hss'⟩) by fun_prop).measurable.mul
      (measurable_superposition_density (Z ω) r s hrs f.1).ennreal_toReal
  have hnonneg (w : ℝ) : 0 ≤ g w := mul_nonneg
    (mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hss') _)
      (hp s w s' w' 1 hss'.le)).le ENNReal.toReal_nonneg
  have heq (w : ℝ) : ENNReal.ofReal (g w) =
      ENNReal.ofReal (GreensCDRP.sheGreen (Z ω) 1 ⟨(s,w,s',w'),hss'⟩) *
        GreensCDRP.superposition (Z ω) 1 r s w hrs f.1 := by
    dsimp only [g]
    rw [ENNReal.ofReal_mul' ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hnum w).2.2.ne]
  have hmass : (∫⁻ w, ENNReal.ofReal (g w)) = D := by
    simp_rw [heq]
    exact (hsemi f.1 r 0 s' w' 1 s hrs hss').1.symm
  obtain ⟨hk, hi, hn⟩ := finite_polymer_normalize_density volume g hm hnonneg D
    ⟨hden.2.1, hden.2.2⟩ hmass
  refine ⟨hnum, hden, ?_, hi, hn⟩
  -- The strict-time branch uses volume as its reference measure.
  rw [piRfKernel, dite_eq_right hrs.ne]
  simp_rw [← heq]
  exact hk

/-- `pi-rf`, KM-E11: the boundary density is relative to the initial datum. -/
theorem icm_dirac_polymer_initial_marginal_ae_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r t : ℝ) (hrt : r < t) (f : ↥GreensCDRP.icm) (y : ℝ)
      (M : GreensCDRP.PathLaw r t), is_icm_dirac_polymer (Z ω) r t hrt f.1 y M →
      ∃ hden, M.toMeasure.map (fun X => X ⟨r, le_rfl, hrt.le⟩) =
          piRfKernel (Z ω) r r t le_rfl hrt f y hden ∧
        piRfKernel (Z ω) r r t le_rfl hrt f y hden =
          f.1.withDensity (fun w => ENNReal.ofReal
            (piRfBoundaryDensity (Z ω) r t hrt f w y hden)) ∧
        Integrable (fun w => piRfBoundaryDensity (Z ω) r t hrt f w y hden) f.1 ∧
        (∫ w, piRfBoundaryDensity (Z ω) r t hrt f w y hden ∂f.1) = 1 := by
  filter_upwards [finite_polymer_green_guards_ae P W hW Z hZ,
    GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ,
    GreensCDRP.isP2PPolymer_pins_ae Ω P W hW Z hZ] with ω hg hp hpin
  rintro r t hrt f y M ⟨_, Q, hQ⟩
  have hden := hg r t hrt f y
  let g : ℝ → ℝ := fun a => GreensCDRP.sheGreen (Z ω) 1 ⟨(r,a,t,y),hrt⟩
  let D := GreensCDRP.superposition (Z ω) 1 r t y hrt f.1
  have hgm : Measurable g := (show Continuous g by fun_prop).measurable
  have hgpos (a : ℝ) : 0 ≤ g a := (mul_pos
    (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hrt) _) (hp r a t y 1 hrt.le)).le
  obtain ⟨hk, hi, hn⟩ := finite_polymer_normalize_density f.1 g hgm hgpos D
    ⟨hden.2.1, hden.2.2⟩ rfl
  refine ⟨hden, ?_, ?_, hi, hn⟩
  · -- The endpoint pin reduces the mixture to a density against f.
    rw [piRfKernel, dite_eq_left rfl]
    apply Measure.ext
    intro A hA
    have heval : Measurable (fun X : GreensCDRP.Path r t => X ⟨r,le_rfl,hrt.le⟩) :=
      ContinuousMap.measurable_eval _
    rw [Measure.map_apply heval hA, (hQ.2.2.2.2 _ (heval hA)).2]
    simp_rw [lintegral_dirac]
    have hcomponent (a : ℝ) :
        (Q a y).toMeasure ((fun X => X ⟨r,le_rfl,hrt.le⟩) ⁻¹' A) =
          A.indicator (fun _ => (1 : ℝ≥0∞)) a := by
      have ha := (mem_ae_iff_prob_eq_one (measurableSet_eq_fun heval measurable_const)).mpr
        (hpin 1 r a t y hrt (Q a y) (hQ.2.1 a y)).1
      have he : (Q a y).toMeasure.map (fun X => X ⟨r,le_rfl,hrt.le⟩) = Measure.dirac a := by
        calc
          _ = (Q a y).toMeasure.map (fun _ => a) := Measure.map_congr ha
          _ = Measure.dirac a := by simp only [Measure.map_const, measure_univ, one_smul]
      rw [← Measure.map_apply heval hA, he, Measure.dirac_apply' _ hA]
      rfl
    simp_rw [hcomponent]
    have hpartition : GreensCDRP.measureToMeasurePartitionFunction (Z ω) 1 r t hrt
        f.1 (Measure.dirac y) = D := by
      rw [GreensCDRP.measureToMeasurePartitionFunction, lintegral_dirac]
    rw [hpartition, withDensity_apply _ hA]
    change D⁻¹ * (∫⁻ a, ENNReal.ofReal (g a) * A.indicator (fun _ => 1) a ∂f.1) =
      ∫⁻ a in A, ENNReal.ofReal (g a) / D ∂f.1
    have hind (a : ℝ) : ENNReal.ofReal (g a) * A.indicator (fun _ => 1) a =
        A.indicator (fun a => ENNReal.ofReal (g a)) a := by
      by_cases ha : a ∈ A
      · simp only [Set.indicator_of_mem ha, mul_one]
      · simp only [Set.indicator_of_notMem ha, mul_zero]
    simp_rw [hind]
    rw [lintegral_indicator hA]
    simp_rw [div_eq_mul_inv]
    rw [lintegral_mul_const _ hgm.ennreal_ofReal, mul_comm]
  · -- Convert the extended quotient only after positivity and finiteness.
    rw [piRfKernel, dite_eq_left rfl]
    exact hk

/-- `pi-rx`: evaluate the initial Dirac integral in the interior density. -/
theorem point_polymer_interior_density_ae_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r s s' : ℝ) (hrs : r < s) (hss' : s < s') (x w' : ℝ),
      ∃ (hf : Measure.dirac x ∈ GreensCDRP.icm)
        (hpos : 0 < GreensCDRP.sheGreen (Z ω) 1 ⟨(r, x, s', w'), hrs.trans hss'⟩),
        ∃ hden,
        piRfKernel (Z ω) r s s' hrs.le hss' ⟨Measure.dirac x, hf⟩ w' hden =
          volume.withDensity (fun w => ENNReal.ofReal
            (piRxDensity (Z ω) r s s' hrs hss' x w w' hpos)) ∧
        Integrable (fun w => piRxDensity (Z ω) r s s' hrs hss' x w w' hpos) ∧
        (∫ w, piRxDensity (Z ω) r s s' hrs hss' x w w' hpos) = 1 := by
  filter_upwards [icm_dirac_polymer_interior_density_ae_provider P W hW Z hZ,
    GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ] with ω hd hp
  intro r s s' hrs hss' x w'
  have hf : Measure.dirac x ∈ GreensCDRP.icm := by
    refine ⟨Measure.dirac_ne_zero, ?_⟩
    intro a _ha
    rw [lintegral_dirac]
    exact ENNReal.ofReal_lt_top
  have hgreen (a b c d : ℝ) (hac : a < c) :
      0 < GreensCDRP.sheGreen (Z ω) 1 ⟨(a,b,c,d),hac⟩ :=
    mul_pos (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hac) _) (hp a b c d 1 hac.le)
  have heval (a c d : ℝ) (hac : a < c) :
      (GreensCDRP.superposition (Z ω) 1 a c d hac (Measure.dirac x)).toReal =
        GreensCDRP.sheGreen (Z ω) 1 ⟨(a,x,c,d),hac⟩ := by
    rw [GreensCDRP.superposition, lintegral_dirac]
    change (ENNReal.ofReal (GreensCDRP.sheGreen (Z ω) 1 ⟨(a,x,c,d),hac⟩)).toReal = _
    exact ENNReal.toReal_ofReal (hgreen a x c d hac).le
  obtain ⟨hnum, hden, hk, hi, hn⟩ := hd r s s' hrs hss' ⟨Measure.dirac x,hf⟩ w'
  have he : (fun w => piRfInteriorDensity (Z ω) r s s' hrs hss'
      ⟨Measure.dirac x,hf⟩ w w' (hnum w) hden) =
      (fun w => piRxDensity (Z ω) r s s' hrs hss' x w w'
        (hgreen r x s' w' (hrs.trans hss'))) := by
    funext w
    dsimp only [piRfInteriorDensity, piRxDensity]
    rw [heval, heval]
  refine ⟨hf, hgreen r x s' w' (hrs.trans hss'), hden, ?_, ?_, ?_⟩
  · exact hk.trans (congrArg (fun d : ℝ → ℝ => volume.withDensity
      (fun w => ENNReal.ofReal (d w))) he)
  · exact he ▸ hi
  · exact he ▸ hn

/-- `pi-rf`, KM-E11: every earlier coordinate has the endpoint-inclusive kernel law. -/
theorem finite_polymer_coordinate_kernel_ae
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r s t : ℝ) (hrs : r ≤ s) (hst : s < t)
      (f : ↥GreensCDRP.icm) (y : ℝ) (M : GreensCDRP.PathLaw r t),
      is_icm_dirac_polymer (Z ω) r t (hrs.trans_lt hst) f.1 y M →
      ∀ hden, M.toMeasure.map (fun X => X ⟨s,hrs,hst.le⟩) =
        piRfKernel (Z ω) r s t hrs hst f y hden := by
  filter_upwards [icm_dirac_polymer_initial_marginal_ae_provider P W hW Z hZ,
    finite_polymer_interior_marginal_ae P W hW Z hZ] with ω hb hi
  intro r s t hrs hst f y M hM hden
  by_cases he : r = s
  · subst s
    obtain ⟨_, hm, _⟩ := hb r t hst f y M hM
    exact hm
  · rw [piRfKernel, dite_eq_right he]
    exact hi r s t (lt_of_le_of_ne hrs he) hst f y M hM

/-- `pi-rf`: conditioning on the future reads the shorter endpoint law. -/
-- ERRATUM KM-E11: at the initial boundary the reference measure is f.
theorem icm_dirac_polymer_backward_transition_ae_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (r t : ℝ) (hrt : r < t) (f : ↥GreensCDRP.icm) (y : ℝ)
      (M : GreensCDRP.PathLaw r t), is_icm_dirac_polymer (Z ω) r t hrt f.1 y M →
      ∀ (s s' : ℝ) (hrs : r ≤ s) (hss' : s < s') (hs't : s' ≤ t),
        ∃ (hden : ∀ w' : ℝ,
          Integrable (fun x => GreensCDRP.sheGreen (Z ω) 1
            ⟨(r, x, s', w'), hrs.trans_lt hss'⟩) f.1 ∧
          0 < GreensCDRP.superposition (Z ω) 1 r s' w' (hrs.trans_lt hss') f.1 ∧
          GreensCDRP.superposition (Z ω) 1 r s' w' (hrs.trans_lt hss') f.1 < ⊤),
          (∀ w', IsProbabilityMeasure
            (piRfKernel (Z ω) r s s' hrs hss' f w' (hden w'))) ∧
          ∀ F : ℝ → ℝ, Measurable F → (∃ C : ℝ, ∀ w, |F w| ≤ C) →
            let ambient : MeasurableSpace (GreensCDRP.Path r t) := inferInstance
            let future := polymerFutureSigma r s' t (hrs.trans hss'.le)
            letI : MeasurableSpace (GreensCDRP.Path r t) := ambient
            let test : GreensCDRP.Path r t → ℝ := fun X =>
              F (X ⟨s, hrs, hss'.le.trans hs't⟩)
            let predicted : GreensCDRP.Path r t → ℝ := fun X =>
              ∫ w, F w ∂(piRfKernel (Z ω) r s s' hrs hss' f
                (X ⟨s', hrs.trans hss'.le, hs't⟩)
                (hden (X ⟨s', hrs.trans hss'.le, hs't⟩)))
            future ≤ ambient ∧
            (∀ w', Integrable F (piRfKernel (Z ω) r s s' hrs hss' f w' (hden w'))) ∧
            Integrable test M.toMeasure ∧ Integrable predicted M.toMeasure ∧
            @Measurable _ _ future inferInstance predicted ∧
            condExp future M.toMeasure test =ᵐ[M.toMeasure] predicted := by
  classical
  filter_upwards [finite_polymer_green_guards_ae P W hW Z hZ,
    existsUnique_icm_dirac_polymer_ae_provider P W hW Z hZ,
    finite_polymer_coordinate_kernel_ae P W hW Z hZ,
    GreensCDRP.measurable_m2mPolymer_one_sided_laws_ae Ω P W hW Z hZ,
    GreensCDRP.m2mPolymer_condExp_prefix_ae Ω P W hW Z hZ,
    icm_dirac_polymer_terminal_ae_provider P W hW Z hZ] with ω hg hex hcoord hm hp hterminal
  intro r t hrt f y M hM s s' hrs hss' hs't
  have hcut : r < s' := hrs.trans_lt hss'
  have hden := hg r s' hcut f
  choose R hR using fun w => (hex r s' hcut f w).exists
  have hmap (w : ℝ) := hcoord r s s' hrs hss' f w (R w) (hR w) (hden w)
  have hRm : Measurable (fun w => (R w).toMeasure) :=
    (hm 1 r s' (s'+1) hcut (lt_add_one s') f f).1 R (fun w => (hR w).2)
  have hprob (w : ℝ) : IsProbabilityMeasure (piRfKernel (Z ω) r s s' hrs hss' f w (hden w)) := by
    rw [← hmap w]
    infer_instance
  refine ⟨hden, hprob, ?_⟩
  intro F hF hb
  dsimp only
  let ambient : MeasurableSpace (GreensCDRP.Path r t) := inferInstance
  let future := polymerFutureSigma r s' t (hrs.trans hss'.le)
  let : MeasurableSpace (GreensCDRP.Path r t) := ambient
  have heval (u : ↥(Set.Icc r t)) : Measurable (fun X : GreensCDRP.Path r t => X u) :=
    ContinuousMap.measurable_eval u
  have hout : future ≤ (inferInstance : MeasurableSpace (GreensCDRP.Path r t)) := iSup_le fun u =>
    (heval ⟨u.1,(hrs.trans hss'.le).trans u.2.1,u.2.2⟩).comap_le
  have hcutm : @Measurable _ _ future (borel ℝ)
      (fun X : GreensCDRP.Path r t => X ⟨s',hrs.trans hss'.le,hs't⟩) :=
    Measurable.of_comap_le (le_iSup (fun u : ↥(Set.Icc s' t) =>
      (borel ℝ).comap (fun X : GreensCDRP.Path r t =>
        X ⟨u.1,(hrs.trans hss'.le).trans u.2.1,u.2.2⟩)) ⟨s',le_rfl,hs't⟩)
  have hint (w : ℝ) : Integrable F (piRfKernel (Z ω) r s s' hrs hss' f w (hden w)) := by
    let := hprob w
    obtain ⟨C,hC⟩ := hb
    exact Integrable.of_bound hF.aestronglyMeasurable C
      (ae_of_all _ fun v => (Real.norm_eq_abs _).trans_le (hC v))
  have hexpect (w : ℝ) : (∫ v, F v ∂piRfKernel (Z ω) r s s' hrs hss' f w (hden w)) =
      ∫ X, F (X ⟨s,hrs,hss'.le⟩) ∂(R w).toMeasure := by
    rw [← hmap w]
    exact integral_map (ContinuousMap.measurable_eval _).aemeasurable hF.aestronglyMeasurable
  let κ : ProbabilityTheory.Kernel ℝ (GreensCDRP.Path r s') := ⟨fun w => (R w).toMeasure,hRm⟩
  have hG : Measurable (fun w => ∫ v, F v ∂piRfKernel (Z ω) r s s' hrs hss' f w (hden w)) := by
    simp_rw [hexpect]
    exact (hF.comp (ContinuousMap.measurable_eval _)).stronglyMeasurable.integral_kernel
      (κ := κ) |>.measurable
  have hpred := hG.comp hcutm
  obtain ⟨C,hC⟩ := hb
  have ht : Integrable (fun X : GreensCDRP.Path r t => F (X ⟨s,hrs,hss'.le.trans hs't⟩)) M.toMeasure :=
    Integrable.of_bound (hF.comp (ContinuousMap.measurable_eval _)).aestronglyMeasurable C
      (ae_of_all _ fun X => (Real.norm_eq_abs _).trans_le (hC _))
  have hi : Integrable (fun X : GreensCDRP.Path r t =>
      ∫ v, F v ∂piRfKernel (Z ω) r s s' hrs hss' f
        (X ⟨s',hrs.trans hss'.le,hs't⟩) (hden _)) M.toMeasure := by
    apply Integrable.of_bound (hpred.mono hout le_rfl).aestronglyMeasurable C
    apply ae_of_all
    intro X
    let := hprob (X ⟨s',hrs.trans hss'.le,hs't⟩)
    simpa only [Function.comp_apply,Measure.real,measure_univ,ENNReal.toReal_one,mul_one] using
      norm_integral_le_of_norm_le_const (μ := piRfKernel (Z ω) r s s' hrs hss' f
        (X ⟨s',hrs.trans hss'.le,hs't⟩) (hden _))
        (ae_of_all _ fun v => (Real.norm_eq_abs _).trans_le (hC v))
  refine ⟨hout,hint,ht,hi,hpred,?_⟩
  by_cases hstrict : s' < t
  · -- For an interior cut, reuse the companion one-sided Markov property.
    have hfuture : (⨆ v : {v : ↥(Set.Icc r t) // (⟨s',hcut.le,hstrict.le⟩ : ↥(Set.Icc r t)) ≤ v},
        (borel ℝ).comap (fun X : GreensCDRP.Path r t => X v.1)) = future := by
      apply le_antisymm
      · apply iSup_le
        intro v
        exact le_iSup_of_le ⟨v.1.1,v.2,v.1.2.2⟩ le_rfl
      · apply iSup_le
        intro u
        exact le_iSup_of_le ⟨⟨u.1,(hrs.trans hss'.le).trans u.2.1,u.2.2⟩,u.2.1⟩ le_rfl
    have hd : Measure.dirac y ∈ GreensCDRP.icm := by
      refine ⟨Measure.dirac_ne_zero,?_⟩
      intro a _ha
      rw [lintegral_dirac]
      exact ENNReal.ofReal_lt_top
    have hprefix := hp 1 r s' t hcut hstrict f ⟨Measure.dirac y,hd⟩ M hM.2
      R (fun w => (hR w).2) (fun X => F (X ⟨s,hrs,hss'.le⟩))
      (hF.comp (ContinuousMap.measurable_eval _)) ⟨C,fun X => hC _⟩
    dsimp only at hprefix
    rw [hfuture] at hprefix
    have he := hprefix.2.2.2.2
    change condExp future M.toMeasure (fun X : GreensCDRP.Path r t =>
      F (X ⟨s,hrs,hss'.le.trans hs't⟩)) =ᵐ[M.toMeasure]
        (fun X => ∫ Y, F (Y ⟨s,hrs,hss'.le⟩) ∂(R (X ⟨s',hcut.le,hstrict.le⟩)).toMeasure) at he
    filter_upwards [he] with X hX
    exact hX.trans (hexpect _).symm
  · -- At the terminal cut, the retained coordinate is almost surely its pin.
    have heq : s' = t := le_antisymm hs't (le_of_not_gt hstrict)
    subst s'
    let : MeasurableSpace (GreensCDRP.Path r t) := ambient
    have hfuture : future = (borel ℝ).comap
        (fun X : GreensCDRP.Path r t => X ⟨t,hrt.le,le_rfl⟩) := by
      apply le_antisymm
      · apply iSup_le
        intro u
        have hu : u.1 = t := le_antisymm u.2.2 u.2.1
        have hevaleq : (fun X : GreensCDRP.Path r t =>
            X ⟨u.1,(hrs.trans hss'.le).trans u.2.1,u.2.2⟩) =
            (fun X => X ⟨t,hrt.le,le_rfl⟩) := by
          funext X
          congr 1
          exact Subtype.ext hu
        rw [hevaleq]
      · exact le_iSup (fun u : ↥(Set.Icc t t) => (borel ℝ).comap
          (fun X : GreensCDRP.Path r t => X ⟨u.1,(hrs.trans hss'.le).trans u.2.1,u.2.2⟩))
          ⟨t,le_rfl,le_rfl⟩
    have hpin : ∀ᵐ X ∂M.toMeasure, X ⟨t,hrt.le,le_rfl⟩ = y :=
      (mem_ae_iff_prob_eq_one (measurableSet_eq_fun
        (ContinuousMap.measurable_eval _) measurable_const)).mpr
          (hterminal r t hrt f y M hM)
    have hind : ProbabilityTheory.IndepFun (id : GreensCDRP.Path r t → GreensCDRP.Path r t)
        (fun X : GreensCDRP.Path r t => X ⟨t,hrt.le,le_rfl⟩) M.toMeasure :=
      (ProbabilityTheory.indepFun_const_right (mβ := ambient) (mβ' := borel ℝ)
        (μ := M.toMeasure) (id : GreensCDRP.Path r t → GreensCDRP.Path r t) y).congr
          Filter.EventuallyEq.rfl (Filter.EventuallyEq.symm hpin)
    have hind' : ProbabilityTheory.Indep ambient future M.toMeasure := by
      rw [hfuture]
      change ProbabilityTheory.Indep ambient ((inferInstance : MeasurableSpace ℝ).comap
        (fun X : GreensCDRP.Path r t => X ⟨t,hrt.le,le_rfl⟩)) M.toMeasure
      simpa only [MeasurableSpace.comap_id] using
        (ProbabilityTheory.IndepFun_iff_Indep _ _ _).mp hind
    have hcond := condExp_indep_eq (m₁ := ambient) le_rfl hout
      (hF.comp (heval ⟨s,hrs,hss'.le⟩)).stronglyMeasurable hind'
    have hRy : R y = M := (hex r t hrt f y).unique (hR y) hM
    filter_upwards [hcond,hpin] with X hX hpinX
    change condExp future M.toMeasure (fun X : GreensCDRP.Path r t =>
      F (X ⟨s,hrs,hss'.le⟩)) X = ∫ v, F v ∂piRfKernel (Z ω) r s t hrs hss' f
        (X ⟨t,hrt.le,le_rfl⟩) (hden _)
    calc
      _ = ∫ Y : GreensCDRP.Path r t, F (Y ⟨s,hrs,hss'.le⟩) ∂M.toMeasure := hX
      _ = _ := by rw [hpinX,hexpect,hRy]

end KPZErgodicity

end
