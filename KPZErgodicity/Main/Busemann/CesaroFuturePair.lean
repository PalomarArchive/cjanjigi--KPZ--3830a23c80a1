module

public import KPZErgodicity.Main.Busemann.StartLawKernel
public import KPZErgodicity.Main.Busemann.BrownianRestartProofs
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

@[expose] public section

/-! A fixed future Green and slope pair of the finite-window laws in `lm:tight`. -/

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction

/-- The finite-start future Green and slope pair has the terminal-start joint law,
by `finite_start_joint_future_law_provider` (`lm:tight`). -/
theorem finiteStartLaw_map_futurePair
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
      (fun q : FiniteStartLawSpace Ω D T => (brownianFutureGreen (Z q.1) T, q.2 lam)) =
      Measure.map (fun p : BrownianStartSample Ω =>
        (brownianFutureGreen (Z p.1) T, finiteStartIncrements T T le_rfl (U (T, lam) p))) (P.prod BM) := by
  -- Transfer the accepted joint law to the chosen slope coordinate.
  have hjoint := finite_start_joint_future_law_provider P W hW Z hZ BM hBM lam S.1 T S.2
    (fun p => U (S, lam) p) (fun p => U (T, lam) p) (hU S.1 lam) (hU T lam)
  have hgreen : Measurable (fun ω => brownianFutureGreen (Z ω) T) :=
    (measurable_futureGreen_noiseSigma P W Z hZ T).mono
      (GreensCDRP.noiseSigma_le P W hW.1 _ _ _) le_rfl
  have hproj : Measurable (fun q : FiniteStartLawSpace Ω D T =>
      (brownianFutureGreen (Z q.1) T, q.2 lam)) :=
    (hgreen.comp measurable_fst).prodMk ((measurable_pi_apply lam).comp measurable_snd)
  -- The measurable representative used by `finiteStartLaw` agrees a.e. with its literal readout.
  rw [finiteStartLaw, Measure.mapₗ_apply_of_measurable hreadout.measurable_mk,
    Measure.map_map hproj hreadout.measurable_mk]
  have hcoord : (fun p => (brownianFutureGreen (Z (hreadout.mk (finiteStartLawReadout D T U S) p).1) T,
      (hreadout.mk (finiteStartLawReadout D T U S) p).2 lam)) =ᵐ[P.prod BM]
      (fun p => (brownianFutureGreen (Z p.1) T, finiteStartIncrements S T S.2 (U (S, lam) p))) := by
    filter_upwards [hreadout.ae_eq_mk] with p hp
    exact congrArg (fun q : FiniteStartLawSpace Ω D T => (brownianFutureGreen (Z q.1) T, q.2 lam)) hp.symm
  calc
    Measure.map ((fun q : FiniteStartLawSpace Ω D T => (brownianFutureGreen (Z q.1) T, q.2 lam)) ∘
        hreadout.mk (finiteStartLawReadout D T U S)) (P.prod BM) =
        Measure.map (fun p => (brownianFutureGreen (Z p.1) T, finiteStartIncrements S T S.2 (U (S, lam) p)))
          (P.prod BM) := Measure.map_congr hcoord
    _ = Measure.map (fun p => (brownianFutureGreen (Z p.1) T, finiteStartIncrements T T le_rfl (U (T, lam) p)))
          (P.prod BM) := hjoint.map_eq

/-- The normalized Cesàro window law has the same fixed future Green and slope pair, by
`finite_start_joint_future_law_provider` and the constant-cylinder normalization in
`finiteStartCesaroLaw_time_mass` (`lm:tight`). -/
theorem finiteStartCesaroLaw_map_futurePair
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
      (fun q : FiniteStartLawSpace Ω D T => (brownianFutureGreen (Z q.1) T, q.2 lam)) =
      Measure.map (fun p : BrownianStartSample Ω =>
        (brownianFutureGreen (Z p.1) T, finiteStartIncrements T T le_rfl (U (T, lam) p))) (P.prod BM) := by
  -- The slope cylinder is constant in the start time by the finite-start theorem.
  have hcylinder (R : Set.Iic T) :
      (finiteStartLaw P BM D T U R (hreadout R)).map
        (fun q : FiniteStartLawSpace Ω D T => (brownianFutureGreen (Z q.1) T, q.2 lam)) =
      Measure.map (fun p : BrownianStartSample Ω =>
        (brownianFutureGreen (Z p.1) T, finiteStartIncrements T T le_rfl (U (T, lam) p))) (P.prod BM) :=
    finiteStartLaw_map_futurePair P W hW Z hZ BM hBM D T U hU R (hreadout R) lam
  -- Evaluate the Cesàro bind on this measurable projection and insert the constant law.
  ext A hA
  have hgreen : Measurable (fun ω => brownianFutureGreen (Z ω) T) :=
    (measurable_futureGreen_noiseSigma P W Z hZ T).mono
      (GreensCDRP.noiseSigma_le P W hW.1 _ _ _) le_rfl
  have hproj : Measurable (fun q : FiniteStartLawSpace Ω D T => (brownianFutureGreen (Z q.1) T, q.2 lam)) :=
    (hgreen.comp measurable_fst).prodMk ((measurable_pi_apply lam).comp measurable_snd)
  rw [Measure.map_apply hproj hA, finiteStartCesaroLaw, Measure.smul_apply,
    Measure.bind_apply (hproj hA)
      (finiteStartLawKernel P BM D T U hreadout hkernel).aemeasurable]
  have hconst (R : Set.Iic T) :
      finiteStartLawKernel P BM D T U hreadout hkernel R
          ((fun q : FiniteStartLawSpace Ω D T => (brownianFutureGreen (Z q.1) T, q.2 lam)) ⁻¹' A) =
        Measure.map (fun p : BrownianStartSample Ω =>
          (brownianFutureGreen (Z p.1) T, finiteStartIncrements T T le_rfl (U (T, lam) p))) (P.prod BM) A := by
    change finiteStartLaw P BM D T U R (hreadout R)
      ((fun q : FiniteStartLawSpace Ω D T => (brownianFutureGreen (Z q.1) T, q.2 lam)) ⁻¹' A) = _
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
        (brownianFutureGreen (Z p.1) T, finiteStartIncrements T T le_rfl (U (T, lam) p))) (P.prod BM) A *
        ENNReal.ofReal (T - S.1)) = _
  rw [mul_left_comm, ENNReal.inv_mul_cancel hlength_ne_zero hlength_ne_top, mul_one]

variable {X Y Z C : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
  [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]

private theorem futurePair_integral_error (μ : Measure (X × Y)) [IsFiniteMeasure μ]
    (P : Measure X) (hmarg : μ.map Prod.fst = P)
    (G : X → Z) (hG : Measurable G) (H : C(Y,C))
    (f : Z →ᵇ ℝ) (g : C →ᵇ ℝ) (a : X →ᵇ ℝ) :
    ‖(∫ q, f (G q.1) * g (H q.2) ∂μ) -
      (∫ q, a q.1 * g (H q.2) ∂μ)‖ ≤
      ‖g‖ * ∫ x, ‖f (G x) - a x‖ ∂P := by
  -- Bound both product tests and their first-coordinate difference.
  have hm : Measurable (fun x => f (G x) - a x) := (f.measurable.comp hG).sub a.measurable
  have hh : Measurable (fun q : X × Y => g (H q.2)) := g.measurable.comp (H.continuous.measurable.comp measurable_snd)
  have hfi : Integrable (fun q : X × Y => f (G q.1) * g (H q.2)) μ := by
    apply Integrable.of_bound (((f.measurable.comp (hG.comp measurable_fst)).mul hh).aestronglyMeasurable) (‖f‖ * ‖g‖)
    filter_upwards [] with q
    dsimp only [Pi.mul_apply, Function.comp_apply]
    rw [norm_mul]
    exact mul_le_mul (f.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  have hai : Integrable (fun q : X × Y => a q.1 * g (H q.2)) μ := by
    apply Integrable.of_bound (((a.measurable.comp measurable_fst).mul hh).aestronglyMeasurable) (‖a‖ * ‖g‖)
    filter_upwards [] with q
    dsimp only [Pi.mul_apply, Function.comp_apply]
    rw [norm_mul]
    exact mul_le_mul (a.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  have hd : Integrable (fun q : X × Y => ‖f (G q.1) - a q.1‖) μ := by
    apply Integrable.of_bound (hm.norm.comp measurable_fst).aestronglyMeasurable (‖f‖ + ‖a‖)
    filter_upwards [] with q
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add (f.norm_coe_le_norm _) (a.norm_coe_le_norm _))
  rw [← integral_sub hfi hai]
  -- Pull the error integral back to the fixed first marginal.
  calc
    ‖∫ q, (f (G q.1) * g (H q.2) - a q.1 * g (H q.2)) ∂μ‖ ≤
        ∫ q, ‖f (G q.1) * g (H q.2) - a q.1 * g (H q.2)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ q, ‖g‖ * ‖f (G q.1) - a q.1‖ ∂μ := by
      apply integral_mono (hfi.sub hai).norm (hd.const_mul _)
      intro q
      dsimp only [Pi.sub_apply]
      rw [← sub_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (norm_nonneg _)).trans_eq (mul_comm _ _)
    _ = ‖g‖ * ∫ x, ‖f (G x) - a x‖ ∂P := by
      rw [integral_const_mul]
      congr 1
      rw [← hmarg, integral_map measurable_fst.aemeasurable hm.norm.aestronglyMeasurable]

/-- Fixed first marginals preserve a constant measurable future-pair law under weak
convergence, by L¹ approximation and product-test determination (`lm:tight`). -/
theorem map_futurePair_eq_of_integral_tendsto {I : Type*} (l : Filter I) [NeBot l]
    [NormalSpace X] [HasOuterApproxClosed Z] [HasOuterApproxClosed C]
    (P : Measure X) [IsProbabilityMeasure P] [P.WeaklyRegular]
    (μ : I → Measure (X × Y)) (ν : Measure (X × Y)) (ρ : Measure (Z × C))
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) [IsProbabilityMeasure ν] [IsFiniteMeasure ρ]
    (hmarg : ∀ i, (μ i).map Prod.fst = P) (hν : ν.map Prod.fst = P)
    (G : X → Z) (hG : Measurable G) (H : C(Y,C))
    (hweak : ∀ b : (X × Y) →ᵇ ℝ,
      Tendsto (fun i => ∫ q, b q ∂μ i) l (𝓝 (∫ q, b q ∂ν)))
    (hpair : ∀ᶠ i in l, (μ i).map (fun q => (G q.1, H q.2)) = ρ) :
    ν.map (fun q => (G q.1, H q.2)) = ρ := by
  -- Product tests determine the joint law, and mapping evaluates them on the window.
  have hmap : Measurable (fun q : X × Y => (G q.1, H q.2)) :=
    (hG.comp measurable_fst).prodMk (H.continuous.measurable.comp measurable_snd)
  have : IsFiniteMeasure (ν.map (fun q => (G q.1, H q.2))) := ν.isFiniteMeasure_map _
  apply Measure.ext_of_integral_mul_boundedContinuousFunction
  intro f g
  have htest (m : Measure (X × Y)) :
      (∫ p, f p.1 * g p.2 ∂m.map (fun q => (G q.1, H q.2))) =
      ∫ q, f (G q.1) * g (H q.2) ∂m := by
    apply integral_map hmap.aemeasurable
    exact ((f.measurable.comp measurable_fst).mul (g.measurable.comp measurable_snd)).aestronglyMeasurable
  rw [htest]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm ?_ (norm_nonneg _)
  apply le_of_forall_pos_le_add
  intro δ hδ
  -- Approximate the measurable first-coordinate test in L¹ of the fixed marginal.
  let K : ℝ := max 1 ‖g‖
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKbound : ‖g‖ ≤ K := le_max_right _ _
  have hfint : Integrable (fun x => f (G x)) P := by
    apply Integrable.of_bound (f.measurable.comp hG).aestronglyMeasurable ‖f‖
    exact Filter.Eventually.of_forall (fun x => f.norm_coe_le_norm _)
  obtain ⟨a, ha, _⟩ := hfint.exists_boundedContinuous_integral_sub_le (div_pos (half_pos hδ) hK)
  have herror (m : Measure (X × Y)) [IsProbabilityMeasure m] (hm : m.map Prod.fst = P) :
      ‖(∫ q, f (G q.1) * g (H q.2) ∂m) - (∫ q, a q.1 * g (H q.2) ∂m)‖ ≤ δ / 2 := by
    calc
      _ ≤ ‖g‖ * ∫ x, ‖f (G x) - a x‖ ∂P := futurePair_integral_error m P hm G hG H f g a
      _ ≤ K * (δ / 2 / K) := mul_le_mul hKbound ha (integral_nonneg fun _ => norm_nonneg _) (le_of_lt hK)
      _ = δ / 2 := by field_simp
  let b : (X × Y) →ᵇ ℝ := a.compContinuous ContinuousMap.fst *
    g.compContinuous (H.comp ContinuousMap.snd)
  -- The constant pair law puts the continuous approximations in a closed interval.
  have hlim := hweak b
  have hevent : ∀ᶠ i in l,
      (∫ q, b q ∂μ i) ∈ Set.Icc ((∫ p, f p.1 * g p.2 ∂ρ) - δ / 2)
        ((∫ p, f p.1 * g p.2 ∂ρ) + δ / 2) := by
    filter_upwards [hpair] with i hi
    let := hμ i
    have hh := herror (μ i) (hmarg i)
    rw [← htest, hi] at hh
    change ‖(∫ p, f p.1 * g p.2 ∂ρ) - (∫ q, b q ∂μ i)‖ ≤ δ / 2 at hh
    rw [Real.norm_eq_abs, abs_le] at hh
    constructor <;> linarith
  have hinterval := isClosed_Icc.mem_of_tendsto hlim hevent
  -- Pass that interval to the limit and add the limit's own approximation error.
  have hlast := herror ν hν
  change ‖(∫ q, f (G q.1) * g (H q.2) ∂ν) - (∫ q, b q ∂ν)‖ ≤ δ / 2 at hlast
  rw [Real.norm_eq_abs, abs_le] at hlast ⊢
  rcases hinterval with ⟨hlo, hhi⟩
  constructor <;> linarith

end KPZErgodicity

end
