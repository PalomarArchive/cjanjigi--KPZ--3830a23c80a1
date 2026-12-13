module

public import KPZErgodicity.Main.Busemann.BrownianStart
public import KPZInvariance.SettingAux
public import PathLaws.Brownian.DriftedLawsAux
public import PathLaws.Brownian.MaximalTail
public import GreensCDRP.SHE.SolutionFromDataAux

public import GreensCDRP.SHE.SolutionFromData
public import GreensCDRP.MildSolutions.SuperpositionBGEndpoint
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace KPZErgodicity

/-- `f-la`: one Brownian path gives Gaussian-integrable positive data at every
tilt, and each corresponding density measure is in the sealed ICM class. -/
theorem brownian_tilt_initial_data_provider
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    ∀ᵐ B ∂BM, ∀ lam : ℝ,
      GreensCDRP.she_initial_data (brownianTiltFamily B lam).1 ∧
      brownianInitialMeasure B lam ∈ GreensCDRP.icm := by
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider BM (fun B => B)).mpr hBM
  -- A single linear envelope controls all tilts and Gaussian weights.
  filter_upwards [PathLaws.brownian_two_sided_ae_linear_growth_provider BM
    (fun _ : Unit => fun B => B) (fun _ => hb.1) (fun _ => hb.2.1)] with B hB
  obtain ⟨A, _, hA⟩ := (hB 1 zero_lt_one).2
  intro lam
  have hint (a : ℝ) (ha : 0 < a) :
      Integrable (fun x => Real.exp (-(a * x ^ 2)) * (brownianTiltFamily B lam).1 x) := by
    apply KPZInvariance.integrable_gaussian_exp_of_linear_envelope
      ⟨fun x => B x + lam * x, B.continuous.add (continuous_const.mul continuous_id)⟩
      A (1 + |lam|) _ a ha
    intro x
    have hbnd := (le_abs_self (B x)).trans (hA () x)
    have hl := (le_abs_self (lam * x)).trans_eq (abs_mul lam x)
    change B x + lam * x ≤ A + (1 + |lam|) * |x|
    nlinarith only [hbnd, hl]
  -- The density criterion also supplies membership of the measure in ICM.
  have hf : GreensCDRP.she_initial_data (brownianTiltFamily B lam).1 :=
    ⟨(brownianTiltFamily B lam).1.continuous.measurable.aemeasurable,
      (brownianTiltFamily B lam).2, hint⟩
  exact ⟨hf, GreensCDRP.she_initial_data_withDensity_mem_icm _ hf⟩


/-- NEind and def:bS: the common density-limit event supplies the initial value
and continuity at the start for all tilts and starts. -/
theorem brownian_start_solution_existsUnique_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    ∀ᵐ p ∂P.prod BM, ∀ S lam : ℝ,
      ∃! u : BrownianStartSolution, is_brownian_start_solution (Z p.1) p.2 lam S u := by
  classical
  have hnoise : ∀ᵐ ω ∂P,
      (∀ f : ℝ → ℝ, GreensCDRP.she_initial_data f → ∀ β : ℝ, 0 < β →
        ∀ s : ℝ, ∃! U : C(Set.Ioi s × ℝ, ℝ),
          ∀ q : Set.Ioi s × ℝ,
            GreensCDRP.she_solution_value (Z ω) β s q.1 q.2 q.1.2 f (U q)) ∧
      (∀ (s β : ℝ) (f : C(ℝ, ℝ)), (∀ x, 0 ≤ f x) →
        (volume.withDensity (fun x => ENNReal.ofReal (f x))) ∈ GreensCDRP.icm →
        ∀ V : ℝ → ℝ → ℝ,
          (∀ (t : ℝ) (h : s < t) (x : ℝ), V t x =
            (GreensCDRP.superposition (Z ω) β s t x h
              (volume.withDensity (fun y => ENNReal.ofReal (f y)))).toReal) →
          (∀ x, V s x = f x) →
          ContinuousOn (fun q : ℝ × ℝ => V q.1 q.2) (Set.Ioi s ×ˢ Set.univ) →
          ContinuousOn (fun q : ℝ × ℝ => V q.1 q.2) (Set.Ici s ×ˢ Set.univ)) :=
    (GreensCDRP.she_solution_from_data_exists_general P W hW Z hZ).and
      (GreensCDRP.continuousOn_closed_of_superposition_density_limit_ae Ω P W hW Z hZ)
  -- Lift the two common events to the independent product.
  filter_upwards [Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst (μ := P) (ν := BM)) hnoise,
    Measure.QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := P) (ν := BM))
      (brownian_tilt_initial_data_provider BM hBM)] with p hp hB
  intro S lam
  let f := (brownianTiltFamily p.2 lam).1
  have hf := (hB lam).1
  obtain ⟨U, hU, _⟩ := hp.1 f hf 1 zero_lt_one S
  -- Extend the positive-time path by the prescribed continuous initial profile.
  let V : ℝ → ℝ → ℝ := fun t x => if h : S < t then U (⟨t, h⟩, x) else f x
  have hVs (x : ℝ) : V S x = f x := dite_eq_right (lt_irrefl S)
  have hVU (t : ℝ) (h : S < t) (x : ℝ) : V t x = U (⟨t, h⟩, x) := dite_eq_left h
  have hV (t : ℝ) (h : S < t) (x : ℝ) : V t x =
      (GreensCDRP.superposition (Z p.1) 1 S t x h
        (volume.withDensity (fun y => ENNReal.ofReal (f y)))).toReal :=
    (hVU t h x).trans (hU (⟨t, h⟩, x)).2.2.2.2.2.1
  have hcont : ContinuousOn (fun q : ℝ × ℝ => V q.1 q.2)
      (Set.Ioi S ×ˢ Set.univ) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have hc : Continuous (fun q : ↥(Set.Ioi S ×ˢ (Set.univ : Set ℝ)) =>
        U (⟨q.1.1, q.2.1⟩, q.1.2)) := U.continuous.comp (by fun_prop)
    exact hc.congr (fun q => (hVU q.1.1 q.2.1 q.1.2).symm)
  have hclosed := hp.2 S 1 f (fun x => (hf.2.1 x).le) (hB lam).2 V hV hVs hcont
  let u : BrownianStartSolution := ⟨⟨fun q => V (S + q.1) q.2,
    hclosed.comp_continuous (f := fun q : BrownianFuturePoint 0 => (S + (q.1 : ℝ), q.2)) (by fun_prop)
      (fun q => ⟨le_add_of_nonneg_right q.1.2, Set.mem_univ _⟩)⟩, by
        intro q
        change 0 < V (S + q.1) q.2
        by_cases h : 0 < (q.1 : ℝ)
        · rw [hVU _ (lt_add_of_pos_right S h)]
          exact (hU (⟨S + q.1, lt_add_of_pos_right S h⟩, q.2)).2.2.2.2.1
        · have hz : (q.1 : ℝ) = 0 := le_antisymm (le_of_not_gt h) q.1.2
          simp only [hz, add_zero, hVs]
          exact hf.2.1 q.2⟩
  have hu : is_brownian_start_solution (Z p.1) p.2 lam S u := by
    refine ⟨?_, ?_⟩
    · intro x
      exact (show V (S + 0) x = f x by rw [add_zero, hVs])
    · intro r hr x
      change GreensCDRP.she_solution_value _ _ _ _ _ _ _ (V (S + r) x)
      rw [hVU _ (lt_add_of_pos_right S hr)]
      exact hU (⟨S + r, lt_add_of_pos_right S hr⟩, x)
  refine ⟨u, hu, ?_⟩
  -- Both characterizations determine every point, including elapsed time zero.
  intro v hv
  apply Subtype.ext
  apply ContinuousMap.ext
  intro q
  by_cases h : 0 < (q.1 : ℝ)
  · exact (hv.2 q.1 h q.2).2.2.2.2.2.1.trans
      (hu.2 q.1 h q.2).2.2.2.2.2.1.symm
  · have hz : q.1 = (⟨0, le_rfl⟩ : Set.Ici (0 : ℝ)) :=
      Subtype.ext (le_antisymm (le_of_not_gt h) q.1.2)
    change v.1 (q.1, q.2) = u.1 (q.1, q.2)
    rw [hz]
    exact (hv.1 q.2).trans (hu.1 q.2).symm

/-- NEind: the elapsed-time characterization at an absolute positive time. -/
theorem brownianStartValue_solution (z : GreensCDRP.NormalizedGreenFunction)
    (B : C(ℝ, ℝ)) (lam S : ℝ) (u : BrownianStartSolution)
    (hu : is_brownian_start_solution z B lam S u) (t : ℝ) (hst : S < t) (x : ℝ) :
    GreensCDRP.she_solution_value z 1 S t x hst (brownianTiltFamily B lam).1
      (brownianStartValue S u t hst.le x) := by
  have h := hu.2 (t - S) (sub_pos.mpr hst) x
  simpa only [add_sub_cancel, brownianStartValue] using h

end KPZErgodicity

end
