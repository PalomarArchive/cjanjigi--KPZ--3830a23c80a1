module

public import KPZErgodicity.Main.Busemann.StartLawKernel
public import KPZErgodicity.Main.Busemann.BrownianRestartProofs

@[expose] public section

/-! A fixed-slope marginal of the finite-window laws in `lm:tight`. -/

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory

/-- A finite-start slope has the terminal-start law, by the accepted
`finite_start_joint_future_law_provider` and its second marginal (`lm:tight`). -/
theorem finiteStartLaw_map_slope
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) (T : ℝ)
    (U : BrownianStartFamily Ω)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (S : Set.Iic T)
    (hreadout : AEMeasurable (finiteStartLawReadout D T U S) (P.prod BM))
    (lam : D) :
    (finiteStartLaw P BM D T U S hreadout).map
      (fun q : FiniteStartLawSpace Ω D T => q.2 lam) =
      Measure.map (fun p : BrownianStartSample Ω =>
        finiteStartIncrements T T le_rfl (U (T, lam) p)) (P.prod BM) := by
  -- Transfer the accepted joint law to the chosen slope coordinate.
  have hjoint := finite_start_joint_future_law_provider P W hW Z hZ BM hBM lam S.1 T S.2
    (fun p => U (S, lam) p) (fun p => U (T, lam) p) (hU S.1 lam) (hU T lam)
  have heval : Measurable (fun q : C(BrownianFutureGreenDomain T, ℝ) ×
      FiniteStartIncrementPath T => q.2) :=
    measurable_snd
  have hmap := hjoint.comp_of_aemeasurable heval.aemeasurable
  -- The measurable representative used by `finiteStartLaw` agrees a.e. with its literal readout.
  rw [finiteStartLaw, Measure.mapₗ_apply_of_measurable hreadout.measurable_mk,
    Measure.map_map (by fun_prop) hreadout.measurable_mk]
  have hcoord : (fun p => (hreadout.mk (finiteStartLawReadout D T U S) p).2 lam) =ᵐ[P.prod BM]
      (fun p => finiteStartIncrements S T S.2 (U (S, lam) p)) := by
    filter_upwards [hreadout.ae_eq_mk] with p hp
    exact congrArg (fun q : FiniteStartLawSpace Ω D T => q.2 lam) hp.symm
  calc
    Measure.map ((fun q : FiniteStartLawSpace Ω D T => q.2 lam) ∘
        hreadout.mk (finiteStartLawReadout D T U S)) (P.prod BM) =
        Measure.map (fun p => finiteStartIncrements S T S.2 (U (S, lam) p))
          (P.prod BM) := Measure.map_congr hcoord
    _ = Measure.map (fun p => finiteStartIncrements T T le_rfl (U (T, lam) p))
          (P.prod BM) := by simpa [Function.comp_def] using hmap.map_eq

/-- The normalized Cesàro window law has the same fixed-slope marginal, by
`finite_start_joint_future_law_provider` and the constant-cylinder normalization in
`finiteStartCesaroLaw_time_mass` (`lm:tight`). -/
theorem finiteStartCesaroLaw_map_slope
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) (T : ℝ)
    (U : BrownianStartFamily Ω)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (hreadout : ∀ R : Set.Iic T,
      AEMeasurable (finiteStartLawReadout D T U R) (P.prod BM))
    (hkernel : Measurable (fun R => finiteStartLaw P BM D T U R (hreadout R)))
    (S : Set.Iio T) (lam : D) :
    (finiteStartCesaroLaw P BM D T U hreadout hkernel S).map
      (fun q : FiniteStartLawSpace Ω D T => q.2 lam) =
      Measure.map (fun p : BrownianStartSample Ω =>
        finiteStartIncrements T T le_rfl (U (T, lam) p)) (P.prod BM) := by
  -- The slope cylinder is constant in the start time by the finite-start theorem.
  have hcylinder (R : Set.Iic T) :
      (finiteStartLaw P BM D T U R (hreadout R)).map
        (fun q : FiniteStartLawSpace Ω D T => q.2 lam) =
      Measure.map (fun p : BrownianStartSample Ω =>
        finiteStartIncrements T T le_rfl (U (T, lam) p)) (P.prod BM) :=
    finiteStartLaw_map_slope P W hW Z hZ BM hBM D T U hU R (hreadout R) lam
  -- Evaluate the Cesàro bind on this measurable projection and insert the constant law.
  ext A hA
  have hproj : Measurable (fun q : FiniteStartLawSpace Ω D T => q.2 lam) :=
    measurable_pi_apply lam |>.comp measurable_snd
  rw [Measure.map_apply hproj hA, finiteStartCesaroLaw, Measure.smul_apply,
    Measure.bind_apply (hproj hA)
      (finiteStartLawKernel P BM D T U hreadout hkernel).aemeasurable]
  have hconst (R : Set.Iic T) :
      finiteStartLawKernel P BM D T U hreadout hkernel R
          ((fun q : FiniteStartLawSpace Ω D T => q.2 lam) ⁻¹' A) =
        Measure.map (fun p : BrownianStartSample Ω =>
          finiteStartIncrements T T le_rfl (U (T, lam) p)) (P.prod BM) A := by
    change finiteStartLaw P BM D T U R (hreadout R)
      ((fun q : FiniteStartLawSpace Ω D T => q.2 lam) ⁻¹' A) = _
    rw [← Measure.map_apply hproj hA, hcylinder R]
  simp_rw [hconst]
  -- The finite positive averaging length cancels the constant integral's length factor.
  rw [lintegral_const, finiteStartCesaroLaw_time_mass]
  have hlength_pos : 0 < T - S.1 := sub_pos.mpr S.2
  have hlength_ne_zero : ENNReal.ofReal (T - S.1) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr hlength_pos)
  have hlength_ne_top : ENNReal.ofReal (T - S.1) ≠ ⊤ := ENNReal.ofReal_ne_top
  change (ENNReal.ofReal (T - S.1))⁻¹ *
      (Measure.map (fun p : BrownianStartSample Ω =>
        finiteStartIncrements T T le_rfl (U (T, lam) p)) (P.prod BM) A *
        ENNReal.ofReal (T - S.1)) = _
  rw [mul_left_comm, ENNReal.inv_mul_cancel hlength_ne_zero hlength_ne_top, mul_one]

end KPZErgodicity

end
