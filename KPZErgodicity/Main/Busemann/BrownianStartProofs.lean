module

public import KPZErgodicity.Main.Busemann.BrownianStartProofsAux
public import KPZErgodicity.Main.Evolution.Composition
public import Mathlib.MeasureTheory.Integral.Prod
public import GreensCDRP.InitialConditions.Provider.Preservation
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZErgodicity

/-- def:bS: countable continuous-path readouts give a jointly measurable
version, with one measurable exceptional event for all parameters. -/
theorem exists_measurable_brownian_start_family_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    ∃ U : BrownianStartFamily Ω,
      Measurable (fun q : (ℝ × ℝ) × BrownianStartSample Ω => U q.1 q.2) ∧
      ∀ S lam : ℝ, ∀ᵐ p ∂P.prod BM,
        is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p) := by
  classical
  obtain ⟨E, hEae, hEm, hE⟩ :=
    (brownian_start_solution_existsUnique_provider P W hW Z hZ BM hBM).exists_measurable_mem
  let one : BrownianStartSolution := ⟨ContinuousMap.const _ 1, fun _ => zero_lt_one⟩
  let U : BrownianStartFamily Ω := fun a p =>
    if hp : p ∈ E then (hE p hp a.1 a.2).exists.choose else one
  have hU (a : ℝ × ℝ) (p : BrownianStartSample Ω) (hp : p ∈ E) :
      is_brownian_start_solution (Z p.1) p.2 a.2 a.1 (U a p) := by
    dsimp [U]
    rw [dite_eq_left hp]
    exact (hE p hp a.1 a.2).exists.choose_spec
  refine ⟨U, ?_, ?_⟩
  · let : LocallyCompactSpace (Set.Ici (0 : ℝ)) := isClosed_Ici.locallyCompactSpace
    let : LocallyCompactSpace ↥GreensCDRP.timeOrderedQuadruples :=
      (show IsClosed GreensCDRP.timeOrderedQuadruples from
        isClosed_le continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd))).locallyCompactSpace
    -- Evaluate the same physical integral at each point of the path carrier.
    apply Measurable.subtype_mk
    apply ContinuousMap.measurable_iff_eval.mpr
    intro v
    change Measurable (fun q : (ℝ × ℝ) × BrownianStartSample Ω => (U q.1 q.2).1 v)
    have hEpre : MeasurableSet {q : (ℝ × ℝ) × BrownianStartSample Ω | q.2 ∈ E} :=
      hEm.preimage measurable_snd
    by_cases hr : 0 < (v.1 : ℝ)
    · have hk : Measurable (fun w : ((ℝ × ℝ) × BrownianStartSample Ω) × ℝ =>
          GreensCDRP.greenFunction (Z w.1.2.1) 1 w.1.1.1 w.2
            (w.1.1.1 + v.1) v.2 (lt_add_of_pos_right _ hr) *
              Real.exp (w.1.2.2 w.2 + w.1.1.2 * w.2)) := by
        have hz : Measurable (fun w : ((ℝ × ℝ) × BrownianStartSample Ω) × ℝ =>
            Z w.1.2.1 (⟨(w.1.1.1, w.2, w.1.1.1 + v.1, v.2),
              (lt_add_of_pos_right _ hr).le⟩, 1)) :=
          continuous_eval.measurable.comp
            ((hZ.1.comp (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk
              (by fun_prop))
        change Measurable (fun w : ((ℝ × ℝ) × BrownianStartSample Ω) × ℝ =>
          (GreensCDRP.heat ((w.1.1.1 + v.1) - w.1.1.1) (v.2 - w.2) *
            Z w.1.2.1 (⟨(w.1.1.1, w.2, w.1.1.1 + v.1, v.2),
              (lt_add_of_pos_right _ hr).le⟩, 1)) *
            Real.exp (w.1.2.2 w.2 + w.1.1.2 * w.2))
        have hheat : Measurable (fun w : ((ℝ × ℝ) × BrownianStartSample Ω) × ℝ =>
            GreensCDRP.heat ((w.1.1.1 + v.1) - w.1.1.1) (v.2 - w.2)) := by
          simp only [add_sub_cancel_left]
          exact (GreensCDRP.HeatKernel.continuous_heat_space v.1).measurable.comp (by fun_prop)
        exact (hheat.mul hz).mul
          (((continuous_eval.measurable.comp
            ((measurable_snd.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).add
            ((by fun_prop : Measurable (fun w : ((ℝ × ℝ) × BrownianStartSample Ω) × ℝ =>
              w.1.1.2 * w.2)))).exp)
      have hi := hk.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ)) |>.measurable
      have heq : (fun q : (ℝ × ℝ) × BrownianStartSample Ω => (U q.1 q.2).1 v) =
          {q : (ℝ × ℝ) × BrownianStartSample Ω | q.2 ∈ E}.piecewise
            (fun q => ∫ x : ℝ, GreensCDRP.greenFunction (Z q.2.1) 1 q.1.1 x
              (q.1.1 + v.1) v.2 (lt_add_of_pos_right _ hr) *
              Real.exp (q.2.2 x + q.1.2 * x)) (fun _ => 1) := by
        funext q
        by_cases hp : q.2 ∈ E
        · rw [Set.piecewise_eq_of_mem _ _ _ (show q ∈ {q : (ℝ × ℝ) × BrownianStartSample Ω | q.2 ∈ E} from hp)]
          exact ((hU q.1 q.2 hp).2 v.1 hr v.2).2.2.2.2.2.2
        · simp only [U, hp, dite_false, Set.piecewise_eq_of_notMem _ _ _ (show q ∉ {q : (ℝ × ℝ) × BrownianStartSample Ω | q.2 ∈ E} from hp)]
          rfl
      rw [heq]
      exact hi.piecewise hEpre measurable_const
    · have hv : v.1 = (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) :=
        Subtype.ext (le_antisymm (le_of_not_gt hr) v.1.2)
      have heq : (fun q : (ℝ × ℝ) × BrownianStartSample Ω => (U q.1 q.2).1 v) =
          {q : (ℝ × ℝ) × BrownianStartSample Ω | q.2 ∈ E}.piecewise
            (fun q => Real.exp (q.2.2 v.2 + q.1.2 * v.2)) (fun _ => 1) := by
        funext q
        by_cases hp : q.2 ∈ E
        · rw [Set.piecewise_eq_of_mem _ _ _ (show q ∈ {q : (ℝ × ℝ) × BrownianStartSample Ω | q.2 ∈ E} from hp)]
          change (U q.1 q.2).1 (v.1, v.2) = _
          rw [hv]
          exact (hU q.1 q.2 hp).1 v.2
        · simp only [U, hp, dite_false, Set.piecewise_eq_of_notMem _ _ _ (show q ∉ {q : (ℝ × ℝ) × BrownianStartSample Ω | q.2 ∈ E} from hp)]
          rfl
      rw [heq]
      apply Measurable.piecewise hEpre _ measurable_const
      exact (((ContinuousMap.measurable_eval v.2).comp
        (measurable_snd.comp measurable_snd)).add (by fun_prop)).exp
  · intro S lam
    filter_upwards [hEae] with p hp
    exact hU (S, lam) p hp

/-- `NEBus`: finite-start increments satisfy the two recovery formulas on a
common event at each fixed start and tilt. Both real integrals are integrable
and strictly positive before their logarithms or ratios are used. -/
theorem finite_start_recovery_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (S lam : ℝ) :
    ∀ᵐ p ∂P.prod BM, ∀ u : BrownianStartSolution,
      is_brownian_start_solution (Z p.1) p.2 lam S u →
      ∀ (r s t x y : ℝ) (hSr : S < r) (hrt : r < t) (hSs : S < s),
        let b := finiteStartIncrements S S le_rfl u
        let g := fun z : ℝ => GreensCDRP.greenFunction (Z p.1) 1 r z t y hrt
        Integrable (fun z => g z * brownianStartValue S u r hSr.le z) ∧
        0 < ∫ z : ℝ, g z * brownianStartValue S u r hSr.le z ∧
        b ((⟨s, hSs.le⟩, x), (⟨t, (hSr.trans hrt).le⟩, y)) =
          Real.log ((∫ z : ℝ, g z * brownianStartValue S u r hSr.le z) /
            brownianStartValue S u s hSs.le x) ∧
        Integrable (fun z => g z * Real.exp (b ((⟨s, hSs.le⟩, x),
          (⟨r, hSr.le⟩, z)))) ∧
        0 < ∫ z : ℝ, g z * Real.exp (b ((⟨s, hSs.le⟩, x), (⟨r, hSr.le⟩, z))) ∧
        b ((⟨s, hSs.le⟩, x), (⟨t, (hSr.trans hrt).le⟩, y)) =
          Real.log (∫ z : ℝ, g z * Real.exp
            (b ((⟨s, hSs.le⟩, x), (⟨r, hSr.le⟩, z)))) := by
  classical
  have hn := (she_evolution_cocycle_provider P W hW Z hZ).and
    ((GreensCDRP.Provider.superposition_withDensity_mem_icm Ω P W hW Z hZ).and
      (GreensCDRP.she_solution_from_data_exists_general P W hW Z hZ))
  -- Composition and preservation hold simultaneously before choosing any solution.
  filter_upwards [Measure.QuasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := BM)) hn,
    Measure.QuasiMeasurePreserving.ae
      (Measure.quasiMeasurePreserving_snd (μ := P) (ν := BM))
      (brownian_tilt_initial_data_provider BM hBM)] with p hp hB
  intro u hu r s t x y hSr hrt hSs
  dsimp only
  let μ := brownianInitialMeasure p.2 lam
  have hμ : μ ∈ GreensCDRP.icm := (hB lam).2
  let : IsFiniteMeasureOnCompacts μ :=
    GreensCDRP.isFiniteMeasureOnCompacts_of_lintegral_exp_lt_top (hμ.2 1 zero_lt_one)
  have hval (a : ℝ) (ha : S < a) (z : ℝ) :=
    brownianStartValue_solution (Z p.1) p.2 lam S u hu a ha z
  have hdensity (a : ℝ) (ha : S < a) (z : ℝ) :
      ENNReal.ofReal (brownianStartValue S u a ha.le z) =
        GreensCDRP.superposition (Z p.1) 1 S a z ha μ := by
    rw [(hval a ha z).2.2.2.2.2.1]
    exact ENNReal.ofReal_toReal (hval a ha z).2.2.1.ne
  -- The intermediate density is positive, continuous and again Gaussian admissible.
  let fr : C(ℝ, ℝ) := ⟨fun z => brownianStartValue S u r hSr.le z,
    u.1.continuous.comp (by fun_prop)⟩
  have hfrpos (z : ℝ) : 0 < fr z := u.2 _
  let ν := volume.withDensity (fun z => ENNReal.ofReal (fr z))
  have hνeq : ν = sheEvolution (Z p.1) r S hSr.le μ := by
    simp only [sheEvolution, GreensCDRP.initialMeasureEvolution, dite_eq_left hSr]
    change volume.withDensity (fun z => ENNReal.ofReal (fr z)) = _
    exact withDensity_congr_ae (ae_of_all _ (hdensity r hSr))
  have hν : ν ∈ GreensCDRP.icm := by
    have hpres := (hp.2.1 μ μ hμ hμ S r 1 hSr).1
    rw [hνeq]
    simpa only [sheEvolution, GreensCDRP.initialMeasureEvolution, dite_eq_left hSr] using hpres
  have hfr : GreensCDRP.she_initial_data fr := by
    refine ⟨fr.continuous.measurable.aemeasurable, hfrpos, ?_⟩
    intro a ha
    have hm := hν.2 a ha
    rw [lintegral_withDensity_eq_lintegral_mul _ fr.continuous.measurable.ennreal_ofReal
      (by fun_prop)] at hm
    have hi : (∫⁻ z : ℝ, ENNReal.ofReal (Real.exp (-(a * z ^ 2)) * fr z)) < ⊤ := by
      simpa only [Pi.mul_apply, ← ENNReal.ofReal_mul (hfrpos _).le, mul_comm] using hm
    exact ⟨(by fun_prop : Continuous (fun z => Real.exp (-(a * z ^ 2)) * fr z)).measurable.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ (fun z =>
        (mul_pos (Real.exp_pos _) (hfrpos z)).le))).mpr hi⟩
  obtain ⟨R, hR, _⟩ := hp.2.2 fr hfr 1 zero_lt_one r
  have hRcont : Continuous (fun z : ℝ => R (⟨t, hrt⟩, z)) :=
    R.continuous.comp (continuous_const.prodMk continuous_id)
  have hucont : Continuous (fun z : ℝ => brownianStartValue S u t (hSr.trans hrt).le z) :=
    u.1.continuous.comp (by fun_prop)
  -- The measure cocycle identifies the two continuous densities almost everywhere.
  have hflow := hp.1 μ S r t hSr.le hrt.le
  rw [← hνeq] at hflow
  have hmeq : volume.withDensity (fun z => ENNReal.ofReal (R (⟨t, hrt⟩, z))) =
      volume.withDensity (fun z => ENNReal.ofReal
        (brownianStartValue S u t (hSr.trans hrt).le z)) := by
    simpa only [sheEvolution, GreensCDRP.initialMeasureEvolution,
      dite_eq_left hrt, dite_eq_left (hSr.trans hrt),
      (fun z => ENNReal.ofReal_toReal (hR (⟨t, hrt⟩, z)).2.2.1.ne),
      (fun z => (hR (⟨t, hrt⟩, z)).2.2.2.2.2.1), hdensity t (hSr.trans hrt)] using hflow
  have hae := (withDensity_eq_iff_of_sigmaFinite hRcont.measurable.ennreal_ofReal.aemeasurable
    hucont.measurable.ennreal_ofReal.aemeasurable).mp hmeq
  have haeReal : (fun z => R (⟨t, hrt⟩, z)) =ᵐ[volume]
      (fun z => brownianStartValue S u t (hSr.trans hrt).le z) := by
    filter_upwards [hae] with z hz
    have hzpos : 0 ≤ brownianStartValue S u t (hSr.trans hrt).le z := (u.2 _).le
    have ht := congrArg ENNReal.toReal hz
    simpa only [ENNReal.toReal_ofReal (hR (⟨t, hrt⟩, z)).2.2.2.2.1.le,
      ENNReal.toReal_ofReal hzpos] using ht
  have hpoint := congrFun (MeasureTheory.Measure.eq_of_ae_eq haeReal hRcont hucont) y
  have hint := (hR (⟨t, hrt⟩, y)).2.2.2.1
  have hmass : (∫ z : ℝ, GreensCDRP.greenFunction (Z p.1) 1 r z t y hrt *
      brownianStartValue S u r hSr.le z) =
        brownianStartValue S u t (hSr.trans hrt).le y :=
    (hR (⟨t, hrt⟩, y)).2.2.2.2.2.2.symm.trans hpoint
  -- Positive denominators permit the logarithm and exponential cancellation.
  have hspos : 0 < brownianStartValue S u s hSs.le x := u.2 _
  have htpos : 0 < brownianStartValue S u t (hSr.trans hrt).le y := u.2 _
  have hexp (z : ℝ) : Real.exp
      (finiteStartIncrements S S le_rfl u ((⟨s, hSs.le⟩, x), (⟨r, hSr.le⟩, z))) =
        brownianStartValue S u r hSr.le z / brownianStartValue S u s hSs.le x := by
    change Real.exp (Real.log (brownianStartValue S u r hSr.le z) -
      Real.log (brownianStartValue S u s hSs.le x)) = _
    rw [Real.exp_sub, Real.exp_log (show 0 < brownianStartValue S u r hSr.le z from u.2 _),
      Real.exp_log hspos]
  have hscaled : (fun z : ℝ => GreensCDRP.greenFunction (Z p.1) 1 r z t y hrt *
      Real.exp (finiteStartIncrements S S le_rfl u ((⟨s, hSs.le⟩, x), (⟨r, hSr.le⟩, z)))) =
        (fun z => (GreensCDRP.greenFunction (Z p.1) 1 r z t y hrt *
          brownianStartValue S u r hSr.le z) / brownianStartValue S u s hSs.le x) := by
    funext z
    rw [hexp, mul_div_assoc]
  have hscaledMass : (∫ z : ℝ, GreensCDRP.greenFunction (Z p.1) 1 r z t y hrt *
      Real.exp (finiteStartIncrements S S le_rfl u ((⟨s, hSs.le⟩, x), (⟨r, hSr.le⟩, z)))) =
        brownianStartValue S u t (hSr.trans hrt).le y /
          brownianStartValue S u s hSs.le x := by
    rw [hscaled, integral_div, hmass]
  have hlog : finiteStartIncrements S S le_rfl u
      ((⟨s, hSs.le⟩, x), (⟨t, (hSr.trans hrt).le⟩, y)) =
        Real.log (brownianStartValue S u t (hSr.trans hrt).le y /
          brownianStartValue S u s hSs.le x) := by
    exact (Real.log_div htpos.ne' hspos.ne').symm
  refine ⟨hint, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmass]
    exact htpos
  · rw [hmass]
    exact hlog
  · rw [hscaled]
    exact hint.div_const _
  · rw [hscaledMass]
    exact div_pos htpos hspos
  · rw [hscaledMass]
    exact hlog


end KPZErgodicity

end
