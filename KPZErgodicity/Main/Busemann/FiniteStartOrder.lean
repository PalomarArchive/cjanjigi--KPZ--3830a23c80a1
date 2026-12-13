module

public import KPZErgodicity.Main.Busemann.FiniteStartOrderAux
public import KPZErgodicity.Main.Busemann.BrownianStartProofs

@[expose] public section

open MeasureTheory ProbabilityTheory Filter

namespace KPZErgodicity

/-- `lm:mono`: at a fixed start and fixed ordered pair of tilts, one event
 gives the ordered spatial increments for every time and spatial pair. -/
theorem finite_start_increments_mono_provider
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (S lam mu : ℝ) (hmu : mu < lam) :
    ∀ᵐ p ∂P.prod BM, ∀ u v : BrownianStartSolution,
      is_brownian_start_solution (Z p.1) p.2 lam S u →
      is_brownian_start_solution (Z p.1) p.2 mu S v →
      ∀ (x y t : ℝ) (_hxy : x < y) (hst : S ≤ t),
        finiteStartIncrements S S le_rfl v ((⟨t, hst⟩, x), (⟨t, hst⟩, y)) ≤
          finiteStartIncrements S S le_rfl u ((⟨t, hst⟩, x), (⟨t, hst⟩, y)) := by
  classical
  have hb := (PathLaws.isTwoSidedBrownianReal_iff_drift_one_zero_provider BM
    (fun B => B)).mpr hBM
  have hlinear := PathLaws.brownian_two_sided_ae_linear_growth_provider BM
    (fun _ : Unit => fun B => B) (fun _ => hb.1) (fun _ => hb.2.1)
  have hz := (GreensCDRP.she_solution_from_data_exists_general P W hW Z hZ).and
    ((existsUnique_icm_dirac_polymer_ae_provider P W hW Z hZ).and
    ((icm_dirac_polymer_initial_marginal_ae_provider P W hW Z hZ).and
    ((icm_dirac_polymer_stoch_mono_ae_provider P W hW Z hZ).and
      (GreensCDRP.isRnField_ae_positive Ω P W hW Z hZ))))
  -- All starts, endpoints and intermediate tilts share these two good events.
  filter_upwards [Measure.QuasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_fst (μ := P) (ν := BM)) hz,
    Measure.QuasiMeasurePreserving.ae
    (Measure.quasiMeasurePreserving_snd (μ := P) (ν := BM))
      (hlinear.and (brownian_tilt_initial_data_provider BM hBM))] with p hp hB
  obtain ⟨A, _, hA⟩ := (hB.1 1 zero_lt_one).2
  have henv (c : ℝ) := finite_start_order_envelope_initial_data p.2 A 1
    (fun z => (le_abs_self (p.2 z)).trans (hA () z)) c
  intro u v hu hv x y t hxy hst
  by_cases heq : S = t
  · subst t
    exact finiteStartIncrements_initial_mono (Z p.1) p.2 S lam mu hmu u v hu hv x y hxy
  have hlt : S < t := lt_of_le_of_ne hst heq
  let g : ℝ → ℝ → ℝ := fun w z => GreensCDRP.greenFunction (Z p.1) 1 S z t w hlt
  have hgc (w : ℝ) : Continuous (g w) := by
    exact (GreensCDRP.continuous_greenFunction_strict_parameters (Z p.1)).comp
      (show Continuous (fun z : ℝ =>
        (⟨(1, S, z, t, w), hlt⟩ : {q : ℝ × ℝ × ℝ × ℝ × ℝ //
          q.2.1 < q.2.2.2.1})) by fun_prop)
  have hgp (w z : ℝ) : 0 ≤ g w z := (mul_pos
    (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr hlt) _)
    (hp.2.2.2.2 S z t w 1 hlt.le)).le
  have hint (w c : ℝ) : Integrable
      (fun z => g w z * Real.exp (p.2 z + c * |z|)) := by
    obtain ⟨R, hR, _⟩ := hp.1 _ (henv c) 1 zero_lt_one S
    exact (hR (⟨t, hlt⟩, w)).2.2.2.1
  have hmass (w a : ℝ) : 0 < ∫ z : ℝ, g w z * Real.exp (p.2 z + a * z) := by
    obtain ⟨R, hR, _⟩ := hp.1 _ (hB.2 a).1 1 zero_lt_one S
    have hr := hR (⟨t, hlt⟩, w)
    have he : R (⟨t, hlt⟩, w) = ∫ z : ℝ, g w z * Real.exp (p.2 z + a * z) :=
      hr.2.2.2.2.2.2
    rw [← he]
    exact hr.2.2.2.2.1
  -- Identify the derivative with the initial-coordinate expectation.
  have hmoment (a w : ℝ) (M : GreensCDRP.PathLaw S t)
      (hM : is_icm_dirac_polymer (Z p.1) S t hlt (brownianInitialMeasure p.2 a) w M) :
      Integrable (fun X => X ⟨S, le_rfl, hlt.le⟩) M.toMeasure ∧
      (∫ X, X ⟨S, le_rfl, hlt.le⟩ ∂M.toMeasure) =
        (∫ z : ℝ, g w z * (z * Real.exp (p.2 z + a * z))) /
          (∫ z : ℝ, g w z * Real.exp (p.2 z + a * z)) := by
    let f : ↥GreensCDRP.icm := ⟨brownianInitialMeasure p.2 a, (hB.2 a).2⟩
    obtain ⟨hden, hm, hk, _, _⟩ := hp.2.2.1 S t hlt f w M hM
    obtain ⟨R, hR, _⟩ := hp.1 _ (hB.2 a).1 1 zero_lt_one S
    have hr := hR (⟨t, hlt⟩, w)
    have hd : (GreensCDRP.superposition (Z p.1) 1 S t w hlt f.1).toReal =
        ∫ z : ℝ, g w z * Real.exp (p.2 z + a * z) :=
      hr.2.2.2.2.2.1.symm.trans hr.2.2.2.2.2.2
    have hmap : M.toMeasure.map (fun X => X ⟨S, le_rfl, hlt.le⟩) =
        (brownianInitialMeasure p.2 a).withDensity (fun z => ENNReal.ofReal
          (g w z / (∫ z : ℝ, g w z * Real.exp (p.2 z + a * z)))) := by
      rw [hm, hk]
      simp only [piRfBoundaryDensity, hd]
      rfl
    exact finite_start_order_boundary_moment M.toMeasure _ (ContinuousMap.measurable_eval _)
      p.2 a (g w) (hgc w) (hgp w) _ (hmass w a) hmap
      (finite_start_order_partition_hasDerivAt (g w) p.2 (hgc w) (hgp w) (hint w) a).1
  -- Stochastic order gives the sign of the derivative after clipping.
  have hsign (a : ℝ) :
      (∫ z : ℝ, g x z * (z * Real.exp (p.2 z + a * z))) /
          (∫ z : ℝ, g x z * Real.exp (p.2 z + a * z)) ≤
      (∫ z : ℝ, g y z * (z * Real.exp (p.2 z + a * z))) /
          (∫ z : ℝ, g y z * Real.exp (p.2 z + a * z)) := by
    let f : ↥GreensCDRP.icm := ⟨brownianInitialMeasure p.2 a, (hB.2 a).2⟩
    obtain ⟨M, hM, _⟩ := hp.2.1 S t hlt f x
    obtain ⟨N, hN, _⟩ := hp.2.1 S t hlt f y
    obtain ⟨hiM, heM⟩ := hmoment a x M hM
    obtain ⟨hiN, heN⟩ := hmoment a y N hN
    rw [← heM, ← heN]
    exact finite_start_order_boundary_expectation_le S t hlt M N
      (hp.2.2.2.1 S t hlt f x y hxy M N hM hN).2 hiM hiN
  -- A nonnegative derivative makes the difference of log partitions monotone.
  have hmono : Monotone (fun a : ℝ =>
      Real.log (∫ z : ℝ, g y z * Real.exp (p.2 z + a * z)) -
      Real.log (∫ z : ℝ, g x z * Real.exp (p.2 z + a * z))) := by
    apply monotone_of_hasDerivAt_nonneg
      (fun a => (finite_start_order_log_partition_hasDerivAt (g y) p.2
        (hgc y) (hgp y) (hint y) a (hmass y a)).sub
        (finite_start_order_log_partition_hasDerivAt (g x) p.2
        (hgc x) (hgp x) (hint x) a (hmass x a)))
    exact fun a => sub_nonneg.mpr (hsign a)
  -- The physical solution relation recovers both prescribed endpoint tilts.
  have hread (a : ℝ) (U : BrownianStartSolution)
      (hU : is_brownian_start_solution (Z p.1) p.2 a S U) (w : ℝ) :
      brownianStartValue S U t hst w = ∫ z : ℝ, g w z * Real.exp (p.2 z + a * z) :=
    (brownianStartValue_solution (Z p.1) p.2 a S U hU t hlt w).2.2.2.2.2.2
  change Real.log (brownianStartValue S v t hst y) -
    Real.log (brownianStartValue S v t hst x) ≤
    Real.log (brownianStartValue S u t hst y) - Real.log (brownianStartValue S u t hst x)
  rw [hread mu v hv y, hread mu v hv x, hread lam u hu y, hread lam u hu x]
  exact hmono hmu.le

end KPZErgodicity
