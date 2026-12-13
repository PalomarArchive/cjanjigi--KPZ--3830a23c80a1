module

public import KPZErgodicity.Main.Busemann.CesaroPastFinite
public import KPZErgodicity.Main.Busemann.CesaroBaseMarginal
public import KPZErgodicity.Main.Busemann.CesaroFuturePair
public import KPZErgodicity.Main.Busemann.ExtendedSpace
public import KPZErgodicity.Frozen.Main.CesaroLaw.CesaroWeakConvergence

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology BoundedContinuousFunction

namespace KPZErgodicity

/-- A start family satisfying the physical solution condition agrees at each
fixed start and slope with a jointly measurable family, by
`exists_measurable_brownian_start_family_provider` and
`brownian_start_solution_existsUnique_provider` (`def:bS`). -/
theorem exists_measurable_start_family_ae_eq
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (U : BrownianStartFamily Ω)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p)) :
    ∃ V : BrownianStartFamily Ω,
      Measurable (fun q : (ℝ × ℝ) × BrownianStartSample Ω => V q.1 q.2) ∧
      (∀ S lam : ℝ, ∀ᵐ p ∂P.prod BM,
        is_brownian_start_solution (Z p.1) p.2 lam S (V (S, lam) p)) ∧
      ∀ S lam : ℝ, (fun p => U (S, lam) p) =ᵐ[P.prod BM] (fun p => V (S, lam) p) := by
  -- Select the measurable physical family supplied by the accepted existence theorem.
  obtain ⟨V, hVm, hV⟩ := exists_measurable_brownian_start_family_provider P W hW Z hZ BM hBM
  refine ⟨V, hVm, hV, ?_⟩
  intro S lam
  -- Uniqueness identifies the two solutions at each fixed pair of parameters.
  filter_upwards [brownian_start_solution_existsUnique_provider P W hW Z hZ BM hBM,
    hU S lam, hV S lam] with p hp hu hv
  exact (hp S lam).unique hu hv


/-- A finite vector of window increments factors from a future-noise event under
one finite-start law, by `finite_start_past_vector_indep_future` and
`finiteStartLaw_map_fst` (`lm:tight`). -/
theorem finiteStartLaw_past_vector_future_factor
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) (R a : ℝ) (hRa : R < a)
    (U V : BrownianStartFamily Ω)
    (hVmeas : Measurable (fun q : (ℝ × ℝ) × BrownianStartSample Ω => V q.1 q.2))
    (hV : ∀ S lam : ℝ, ∀ᵐ p ∂P.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (V (S, lam) p))
    (hUV : ∀ S lam : ℝ, (fun p => U (S, lam) p) =ᵐ[P.prod BM]
      (fun p => V (S, lam) p))
    (Q : Set.Iic R) (hreadout : AEMeasurable (finiteStartLawReadout D R U Q) (P.prod BM))
    (n : ℕ) (lam : Fin n → D) (t₁ t₂ x₁ x₂ : Fin n → ℝ)
    (hr₁ : ∀ i, R ≤ t₁ i) (ha₁ : ∀ i, t₁ i ≤ a)
    (hr₂ : ∀ i, R ≤ t₂ i) (ha₂ : ∀ i, t₂ i ≤ a)
    (B : Set (Fin n → ℝ)) (hB : MeasurableSet B)
    (C : Set (↥(GreensCDRP.timeBandL2 (a : EReal) ⊤ (EReal.coe_lt_top a)) → ℝ))
    (hC : MeasurableSet C) :
    let H : FiniteStartLawSpace Ω D R → (Fin n → ℝ) := fun q i =>
      q.2 (lam i) ((⟨t₁ i, hr₁ i⟩, x₁ i), (⟨t₂ i, hr₂ i⟩, x₂ i))
    let A := (KPZInvariance.futureNoise W a) ⁻¹' C
    finiteStartLaw P BM D R U Q hreadout (H ⁻¹' B ∩ Prod.fst ⁻¹' A) =
      finiteStartLaw P BM D R U Q hreadout (H ⁻¹' B) * P A := by
  classical
  dsimp only
  let H : FiniteStartLawSpace Ω D R → (Fin n → ℝ) := fun q i =>
    q.2 (lam i) ((⟨t₁ i, hr₁ i⟩, x₁ i), (⟨t₂ i, hr₂ i⟩, x₂ i))
  let A := (KPZInvariance.futureNoise W a) ⁻¹' C
  have hHm : Measurable H := measurable_pi_iff.mpr fun i =>
    (ContinuousMap.measurable_eval _).comp ((measurable_pi_apply (lam i)).comp measurable_snd)
  have hA : MeasurableSet A := (KPZInvariance.measurable_futureNoise W hW.1 a) hC
  -- Compare the literal window readout with the measurable physical vector at all coordinates.
  have heq : (fun p => H (finiteStartLawReadout D R U Q p)) =ᵐ[P.prod BM]
      (fun p i => Real.log (brownianStartValue Q (V (Q, lam i) p) (t₂ i)
          (Q.2.trans (hr₂ i)) (x₂ i)) -
        Real.log (brownianStartValue Q (V (Q, lam i) p) (t₁ i)
          (Q.2.trans (hr₁ i)) (x₁ i))) := by
    have hall : ∀ᵐ p ∂P.prod BM, ∀ i, U (Q, lam i) p = V (Q, lam i) p :=
      Filter.eventually_all.mpr fun i => hUV Q (lam i)
    filter_upwards [hall] with p hp
    funext i
    change Real.log (brownianStartValue Q (U (Q, lam i) p) (t₂ i) _ (x₂ i)) -
      Real.log (brownianStartValue Q (U (Q, lam i) p) (t₁ i) _ (x₁ i)) = _
    rw [hp i]
  -- Apply completed-space independence, then return its event masses to the original measure.
  have hind := (finite_start_past_vector_indep_future P W hW Z hZ BM hBM V hVmeas hV
    Q a (lt_of_le_of_lt Q.2 hRa) n (fun i => (lam i : ℝ)) t₁ t₂ x₁ x₂
    (fun i => Q.2.trans (hr₁ i)) ha₁ (fun i => Q.2.trans (hr₂ i)) ha₂).2
  have hrect := hind.measure_inter_preimage_eq_mul B C hB hC
  -- The measurable representative preserves both the vector and base coordinates almost surely.
  have hvec : (fun p => H (hreadout.mk (finiteStartLawReadout D R U Q) p)) =ᵐ[P.prod BM]
      (fun p i => Real.log (brownianStartValue Q (V (Q, lam i) p) (t₂ i)
          (Q.2.trans (hr₂ i)) (x₂ i)) -
        Real.log (brownianStartValue Q (V (Q, lam i) p) (t₁ i)
          (Q.2.trans (hr₁ i)) (x₁ i))) := by
    filter_upwards [hreadout.ae_eq_mk, heq] with p hp hq
    exact (congrArg H hp).symm.trans hq
  have hbase : (fun p => (hreadout.mk (finiteStartLawReadout D R U Q) p).1) =ᵐ[P.prod BM]
      (fun p => p.1) := by
    filter_upwards [hreadout.ae_eq_mk] with p hp
    exact (congrArg Prod.fst hp).symm
  have hmass : P.prod BM ((Prod.fst : BrownianStartSample Ω → Ω) ⁻¹' A) = P A := by
    rw [← Measure.map_apply measurable_fst hA, Measure.map_fst_prod, measure_univ, one_smul]
  -- Push the two measurable rectangles through the actual finite-start law.
  rw [finiteStartLaw, Measure.mapₗ_apply_of_measurable hreadout.measurable_mk,
    Measure.map_apply hreadout.measurable_mk ((hHm hB).inter (measurable_fst hA)),
    Measure.map_apply hreadout.measurable_mk (hHm hB)]
  have hjoint : (hreadout.mk (finiteStartLawReadout D R U Q)) ⁻¹' (H ⁻¹' B ∩ Prod.fst ⁻¹' A) =ᵐ[P.prod BM]
      ((fun p i => Real.log (brownianStartValue Q (V (Q, lam i) p) (t₂ i)
          (Q.2.trans (hr₂ i)) (x₂ i)) -
        Real.log (brownianStartValue Q (V (Q, lam i) p) (t₁ i)
          (Q.2.trans (hr₁ i)) (x₁ i))) ⁻¹' B ∩
        (fun p => KPZInvariance.futureNoise W a p.1) ⁻¹' C) := by
    filter_upwards [hvec, hbase] with p hv hb
    simp only [Set.mem_preimage, Set.mem_inter_iff, hv, hb, A]
  have hsingle : (hreadout.mk (finiteStartLawReadout D R U Q)) ⁻¹' (H ⁻¹' B) =ᵐ[P.prod BM]
      ((fun p i => Real.log (brownianStartValue Q (V (Q, lam i) p) (t₂ i)
          (Q.2.trans (hr₂ i)) (x₂ i)) -
        Real.log (brownianStartValue Q (V (Q, lam i) p) (t₁ i)
          (Q.2.trans (hr₁ i)) (x₁ i))) ⁻¹' B) := by
    filter_upwards [hvec] with p hp
    simp only [Set.mem_preimage, hp]
  rw [measure_congr hjoint, measure_congr hsingle]
  change (P.prod BM) _ = (P.prod BM) _ * (P.prod BM) _ at hrect
  rw [← hmass]
  exact hrect


/-- The actual Cesàro window law factors every finite past-vector event from
future noise, by `finiteStartLaw_past_vector_future_factor` and the normalized
bind in `finiteStartCesaroLaw` (`lm:tight`). -/
theorem finiteStartCesaroLaw_past_vector_future_factor
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) (R a : ℝ) (hRa : R < a)
    (U : BrownianStartFamily Ω)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (hreadout : ∀ Q : Set.Iic R, AEMeasurable (finiteStartLawReadout D R U Q) (P.prod BM))
    (hkernel : Measurable (fun Q => finiteStartLaw P BM D R U Q (hreadout Q)))
    (S : Set.Iio R)
    (n : ℕ) (lam : Fin n → D) (t₁ t₂ x₁ x₂ : Fin n → ℝ)
    (hr₁ : ∀ i, R ≤ t₁ i) (ha₁ : ∀ i, t₁ i ≤ a)
    (hr₂ : ∀ i, R ≤ t₂ i) (ha₂ : ∀ i, t₂ i ≤ a)
    (B : Set (Fin n → ℝ)) (hB : MeasurableSet B)
    (C : Set (↥(GreensCDRP.timeBandL2 (a : EReal) ⊤ (EReal.coe_lt_top a)) → ℝ))
    (hC : MeasurableSet C) :
    let H : FiniteStartLawSpace Ω D R → (Fin n → ℝ) := fun q i =>
      q.2 (lam i) ((⟨t₁ i, hr₁ i⟩, x₁ i), (⟨t₂ i, hr₂ i⟩, x₂ i))
    let A := (KPZInvariance.futureNoise W a) ⁻¹' C
    finiteStartCesaroLaw P BM D R U hreadout hkernel S (H ⁻¹' B ∩ Prod.fst ⁻¹' A) =
      finiteStartCesaroLaw P BM D R U hreadout hkernel S (H ⁻¹' B) * P A := by
  classical
  dsimp only
  let H : FiniteStartLawSpace Ω D R → (Fin n → ℝ) := fun q i =>
    q.2 (lam i) ((⟨t₁ i, hr₁ i⟩, x₁ i), (⟨t₂ i, hr₂ i⟩, x₂ i))
  let A := (KPZInvariance.futureNoise W a) ⁻¹' C
  have hHm : Measurable H := measurable_pi_iff.mpr fun i =>
    (ContinuousMap.measurable_eval _).comp ((measurable_pi_apply (lam i)).comp measurable_snd)
  have hA : MeasurableSet A := (KPZInvariance.measurable_futureNoise W hW.1 a) hC
  -- Choose a single measurable family and apply finite-start factorization at each start.
  obtain ⟨V, hVm, hV, hUV⟩ := exists_measurable_start_family_ae_eq P W hW Z hZ BM hBM U hU
  have hfactor (Q : Set.Iic R) :
      finiteStartLawKernel P BM D R U hreadout hkernel Q (H ⁻¹' B ∩ Prod.fst ⁻¹' A) =
        finiteStartLawKernel P BM D R U hreadout hkernel Q (H ⁻¹' B) * P A := by
    exact finiteStartLaw_past_vector_future_factor P W hW Z hZ BM hBM D R a hRa U V
      hVm hV hUV Q (hreadout Q) n lam t₁ t₂ x₁ x₂ hr₁ ha₁ hr₂ ha₂ B hB C hC
  -- Evaluate both measurable events under the same bind and extract the fixed base factor.
  rw [finiteStartCesaroLaw, Measure.smul_apply, Measure.smul_apply,
    Measure.bind_apply ((hHm hB).inter (measurable_fst hA))
      (finiteStartLawKernel P BM D R U hreadout hkernel).aemeasurable,
    Measure.bind_apply (hHm hB)
      (finiteStartLawKernel P BM D R U hreadout hkernel).aemeasurable]
  simp_rw [hfactor]
  rw [lintegral_mul_const _ ((finiteStartLawKernel P BM D R U hreadout hkernel).measurable_coe (hHm hB)),
    smul_eq_mul, smul_eq_mul, mul_assoc]

private theorem factor_integral {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] [TopologicalSpace Z] [BorelSpace Z]
    (m : Measure (X × Y)) [IsProbabilityMeasure m] (P : Measure X)
    (H : X × Y → Z) (hH : Measurable H) (A : Set X) (hA : MeasurableSet A)
    (hf : ∀ B : Set Z, MeasurableSet B →
      m (H ⁻¹' B ∩ Prod.fst ⁻¹' A) = m (H ⁻¹' B) * P A)
    (g : Z →ᵇ ℝ) :
    (∫ q, (A.indicator (fun _ => (1 : ℝ)) q.1) * g (H q) ∂m) =
      (P A).toReal * ∫ q, g (H q) ∂m := by
  -- Rectangle factorization identifies the restricted vector measure.
  have hm : (m.restrict (Prod.fst ⁻¹' A)).map H = (P A) • m.map H := by
    ext B hB
    rw [Measure.map_apply hH hB, Measure.restrict_apply (hH hB),
      Measure.smul_apply, Measure.map_apply hH hB, hf B hB, smul_eq_mul, mul_comm]
  have hg : AEStronglyMeasurable g (m.map H) := g.continuous.aestronglyMeasurable
  have hgrestrict : AEStronglyMeasurable g ((m.restrict (Prod.fst ⁻¹' A)).map H) :=
    g.continuous.aestronglyMeasurable
  -- Rewrite restriction as an indicator, then integrate through the two vector laws.
  have hi : (fun q => A.indicator (fun _ => (1 : ℝ)) q.1 * g (H q)) =
      (Prod.fst ⁻¹' A).indicator (fun q => g (H q)) := by
    funext q
    by_cases hq : q.1 ∈ A <;> simp [Set.indicator, hq]
  rw [hi, integral_indicator (measurable_fst hA), ← integral_map hH.aemeasurable hgrestrict,
    hm, integral_smul_measure, ← integral_map hH.aemeasurable hg, smul_eq_mul]

private theorem indicator_integral_error {X Y Z : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (m : Measure (X × Y)) [IsFiniteMeasure m]
    (P : Measure X) (hmarg : m.map Prod.fst = P)
    (A : Set X) (hA : MeasurableSet A) (H : C(Y,Z))
    (g : Z →ᵇ ℝ) (a : X →ᵇ ℝ) :
    ‖(∫ q, A.indicator (fun _ => (1 : ℝ)) q.1 * g (H q.2) ∂m) -
      (∫ q, a q.1 * g (H q.2) ∂m)‖ ≤
      ‖g‖ * ∫ x, ‖A.indicator (fun _ => (1 : ℝ)) x - a x‖ ∂P := by
  -- Both mixed tests and their error are integrable by their uniform bounds.
  let f : X → ℝ := A.indicator (fun _ => 1)
  have hfm : Measurable f := measurable_const.indicator hA
  have hfbound (x : X) : ‖f x‖ ≤ 1 := by
    by_cases hx : x ∈ A <;> simp [f, hx]
  have hm : Measurable (fun x => f x - a x) := hfm.sub a.measurable
  have hh : Measurable (fun q : X × Y => g (H q.2)) := g.measurable.comp (H.continuous.measurable.comp measurable_snd)
  have hfi : Integrable (fun q : X × Y => f q.1 * g (H q.2)) m := by
    apply Integrable.of_bound (((hfm.comp measurable_fst).mul hh).aestronglyMeasurable) (1 * ‖g‖)
    filter_upwards [] with q
    dsimp only [Pi.mul_apply, Function.comp_apply]
    rw [norm_mul]
    exact mul_le_mul (hfbound _) (g.norm_coe_le_norm _) (norm_nonneg _) (by norm_num)
  have hai : Integrable (fun q : X × Y => a q.1 * g (H q.2)) m := by
    apply Integrable.of_bound (((a.measurable.comp measurable_fst).mul hh).aestronglyMeasurable) (‖a‖ * ‖g‖)
    filter_upwards [] with q
    dsimp only [Pi.mul_apply, Function.comp_apply]
    rw [norm_mul]
    exact mul_le_mul (a.norm_coe_le_norm _) (g.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  have hd : Integrable (fun q : X × Y => ‖f q.1 - a q.1‖) m := by
    apply Integrable.of_bound (hm.norm.comp measurable_fst).aestronglyMeasurable (1 + ‖a‖)
    filter_upwards [] with q
    dsimp only [Function.comp_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add (hfbound _) (a.norm_coe_le_norm _))
  -- Bound the mixed error and transfer it to the common base marginal.
  change ‖(∫ q, f q.1 * g (H q.2) ∂m) - (∫ q, a q.1 * g (H q.2) ∂m)‖ ≤ _
  rw [← integral_sub hfi hai]
  calc
    ‖∫ q, (f q.1 * g (H q.2) - a q.1 * g (H q.2)) ∂m‖ ≤
        ∫ q, ‖f q.1 * g (H q.2) - a q.1 * g (H q.2)‖ ∂m := norm_integral_le_integral_norm _
    _ ≤ ∫ q, ‖g‖ * ‖f q.1 - a q.1‖ ∂m := by
      apply integral_mono (hfi.sub hai).norm (hd.const_mul _)
      intro q
      dsimp only [Pi.sub_apply]
      rw [← sub_mul, norm_mul]
      exact (mul_le_mul_of_nonneg_left (g.norm_coe_le_norm _) (norm_nonneg _)).trans_eq (mul_comm _ _)
    _ = ‖g‖ * ∫ x, ‖f x - a x‖ ∂P := by
      rw [integral_const_mul]
      congr 1
      rw [← hmarg, integral_map measurable_fst.aemeasurable hm.norm.aestronglyMeasurable]

private theorem weak_factor {X Y Z I : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [NormalSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [HasOuterApproxClosed Z]
    (l : Filter I) [NeBot l] (P : Measure X) [IsProbabilityMeasure P] [P.WeaklyRegular]
    (μ : I → Measure (X × Y)) (ν : Measure (X × Y))
    (hμ : ∀ i, IsProbabilityMeasure (μ i)) [IsProbabilityMeasure ν]
    (hmarg : ∀ i, (μ i).map Prod.fst = P) (hν : ν.map Prod.fst = P)
    (H : C(Y,Z)) (A : Set X) (hA : MeasurableSet A)
    (hweak : ∀ b : (X × Y) →ᵇ ℝ,
      Tendsto (fun i => ∫ q, b q ∂μ i) l (𝓝 (∫ q, b q ∂ν)))
    (hf : ∀ i (B : Set Z), MeasurableSet B →
      μ i ((fun q => H q.2) ⁻¹' B ∩ Prod.fst ⁻¹' A) =
        μ i ((fun q => H q.2) ⁻¹' B) * P A) :
    ∀ B : Set Z, MeasurableSet B →
      ν ((fun q => H q.2) ⁻¹' B ∩ Prod.fst ⁻¹' A) =
        ν ((fun q => H q.2) ⁻¹' B) * P A := by
  -- Determine the restricted vector measure by bounded continuous tests.
  have hH : Measurable (fun q : X × Y => H q.2) := H.continuous.measurable.comp measurable_snd
  have hm : (ν.restrict (Prod.fst ⁻¹' A)).map (fun q => H q.2) = (P A) • ν.map (fun q => H q.2) := by
    have : IsFiniteMeasure ((ν.restrict (Prod.fst ⁻¹' A)).map (fun q => H q.2)) := (ν.restrict _).isFiniteMeasure_map _
    have : IsFiniteMeasure ((P A) • ν.map (fun q => H q.2)) := by
      apply Measure.smul_finite
      exact (measure_ne_top P A)
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro g
    rw [integral_map hH.aemeasurable g.continuous.aestronglyMeasurable,
      integral_smul_measure, integral_map hH.aemeasurable g.continuous.aestronglyMeasurable, smul_eq_mul]
    rw [← integral_indicator (measurable_fst hA)]
    have heq : (Prod.fst ⁻¹' A).indicator (fun q : X × Y => g (H q.2)) =
        fun q => A.indicator (fun _ => (1 : ℝ)) q.1 * g (H q.2) := by
      funext q
      by_cases hq : q.1 ∈ A <;> simp [Set.indicator, hq]
    rw [heq]
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply le_antisymm ?_ (norm_nonneg _)
    apply le_of_forall_pos_le_add
    intro δ hδ
    -- Approximate the base event indicator in L¹ of the fixed marginal.
    let K : ℝ := max 1 ‖g‖
    have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hKbound : ‖g‖ ≤ K := le_max_right _ _
    have hfint : Integrable (A.indicator (fun _ => (1 : ℝ))) P := (integrable_const (1 : ℝ)).indicator hA
    obtain ⟨a, ha, _⟩ := hfint.exists_boundedContinuous_integral_sub_le (div_pos (half_pos hδ) hK)
    have herror (m : Measure (X × Y)) [IsProbabilityMeasure m] (hmarginal : m.map Prod.fst = P) :
        ‖(∫ q, A.indicator (fun _ => (1 : ℝ)) q.1 * g (H q.2) ∂m) -
          (∫ q, a q.1 * g (H q.2) ∂m)‖ ≤ δ / 2 := by
      calc
        _ ≤ ‖g‖ * ∫ x, ‖A.indicator (fun _ => (1 : ℝ)) x - a x‖ ∂P :=
          indicator_integral_error m P hmarginal A hA H g a
        _ ≤ K * (δ / 2 / K) := mul_le_mul hKbound ha (integral_nonneg fun _ => norm_nonneg _) (le_of_lt hK)
        _ = δ / 2 := by field_simp
    -- The vector marginal may vary; its continuous test converges along with the mixed test.
    let b : (X × Y) →ᵇ ℝ := a.compContinuous ContinuousMap.fst * g.compContinuous (H.comp ContinuousMap.snd)
    let c : (X × Y) →ᵇ ℝ := g.compContinuous (H.comp ContinuousMap.snd)
    have hlim := (hweak b).sub ((hweak c).const_mul (P A).toReal)
    have hevent : ∀ᶠ i in l,
        ((∫ q, b q ∂μ i) - (P A).toReal * ∫ q, c q ∂μ i) ∈ Set.Icc (-(δ / 2)) (δ / 2) := by
      filter_upwards [] with i
      let := hμ i
      have htest := factor_integral (μ i) P (fun q => H q.2) hH A hA (hf i) g
      have hh := herror (μ i) (hmarg i)
      rw [htest] at hh
      change ‖(P A).toReal * (∫ q, c q ∂μ i) - (∫ q, b q ∂μ i)‖ ≤ δ / 2 at hh
      rw [Real.norm_eq_abs, abs_le] at hh
      constructor <;> linarith
    -- Pass the uniform error interval to the limit and use the same bound there.
    have hinterval := isClosed_Icc.mem_of_tendsto hlim hevent
    have hlast := herror ν hν
    change ‖(∫ q, A.indicator (fun _ => (1 : ℝ)) q.1 * g (H q.2) ∂ν) - (∫ q, b q ∂ν)‖ ≤ δ / 2 at hlast
    change ‖(∫ q, A.indicator (fun _ => (1 : ℝ)) q.1 * g (H q.2) ∂ν) - (P A).toReal * (∫ q, c q ∂ν)‖ ≤ 0 + δ
    rw [Real.norm_eq_abs, abs_le] at hlast ⊢
    rcases hinterval with ⟨hlo, hhi⟩
    constructor <;> linarith
  -- Evaluate the resulting measure identity on the requested vector event.
  intro B hB
  have eqB := congrArg (fun m : Measure Z => m B) hm
  rw [Measure.map_apply hH hB, Measure.restrict_apply (hH hB),
    Measure.smul_apply, Measure.map_apply hH hB, smul_eq_mul, mul_comm] at eqB
  exact eqB

/-- The finite past cocycle vector is independent of the future-noise vector under
the actual Cesàro limit, by `finiteStartCesaroLaw_past_vector_future_factor`
and `cesaro_weak_convergence` (`lm:tight`). -/
theorem cesaro_limit_past_vector_indep_future
    {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [NormalSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.WeaklyRegular]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (R a : ℝ) (hRa : R < a)
    (U : BrownianStartFamily Ω)
    (hU : ∀ S lam : ℝ, ∀ᵐ p ∂P.prod BM,
      is_brownian_start_solution (Z p.1) p.2 lam S (U (S, lam) p))
    (hreadout : ∀ Q : Set.Iic R, AEMeasurable (finiteStartLawReadout D R U Q) (P.prod BM))
    (hkernel : Measurable (fun Q => finiteStartLaw P BM D R U Q (hreadout Q)))
    (ν : Measure (ExtendedSpace Ω D)) [IsProbabilityMeasure ν]
    (hbase : ν.map extendedBase = P) (S : ℕ → ℝ) (hS : Tendsto S atTop atBot)
    (hweak : cesaro_weak_convergence P BM D R U hreadout hkernel ν S)
    (n : ℕ) (lam : Fin n → D) (t₁ t₂ x₁ x₂ : Fin n → ℝ)
    (hr₁ : ∀ i, R ≤ t₁ i) (ha₁ : ∀ i, t₁ i ≤ a)
    (hr₂ : ∀ i, R ≤ t₂ i) (ha₂ : ∀ i, t₂ i ≤ a) :
    IndepFun (fun p i => p.2 (lam i) ((t₁ i,x₁ i),(t₂ i,x₂ i)))
      (fun p => KPZInvariance.futureNoise W a (extendedBase p)) ν := by
  -- The finite vector and the restriction from the extended space are continuous.
  let : LocallyCompactSpace (Set.Ici R) := isClosed_Ici.locallyCompactSpace
  let H : C(D → FiniteStartIncrementPath R, Fin n → ℝ) := ⟨fun q i =>
    q (lam i) ((⟨t₁ i, hr₁ i⟩, x₁ i), (⟨t₂ i, hr₂ i⟩, x₂ i)), by
      apply continuous_pi
      intro i
      exact (continuous_eval_const _).comp (continuous_apply (lam i))⟩
  have hrest : Continuous (extendedFutureRestriction (Ω := Ω) D R) := by
    apply continuous_fst.prodMk
    apply continuous_pi
    intro lam'
    let f : C(BrownianFuturePoint R × BrownianFuturePoint R, (ℝ × ℝ) × (ℝ × ℝ)) := ⟨fun q => ((q.1.1.1,q.1.2),(q.2.1.1,q.2.2)), by fun_prop⟩
    change Continuous (fun p : ExtendedSpace Ω D => (p.2 lam').comp f)
    exact (ContinuousMap.continuous_precomp f).comp ((continuous_apply lam').comp continuous_snd)
  -- The limiting window preserves the base marginal and the sequence filter is nontrivial.
  let μ := fun r => finiteStartCesaroLaw P BM D R U hreadout hkernel r
  let νR := ν.map (extendedFutureRestriction D R)
  have hmν : νR.map Prod.fst = P := by
    rw [Measure.map_map measurable_fst hrest.measurable]
    exact hbase
  have : IsProbabilityMeasure νR := (Measure.isProbabilityMeasure_map_iff hrest.measurable.aemeasurable).2 inferInstance
  have : NeBot (cesaroSequenceFilter S R) := by
    apply Filter.NeBot.comap_of_range_mem
    · infer_instance
    · have he : ∀ᶠ n in atTop, S n < R := hS.eventually (eventually_lt_atBot R)
      change ∀ᶠ n in atTop, S n ∈ Set.range (Subtype.val : Set.Iio R → ℝ)
      filter_upwards [he] with n hn
      exact ⟨⟨S n, hn⟩, rfl⟩
  -- Apply the fixed-base limit argument separately to each future-vector event.
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro B C hB hC
  let A := KPZInvariance.futureNoise W a ⁻¹' C
  have hA : MeasurableSet A := (KPZInvariance.measurable_futureNoise W hW.1 a) hC
  have hr := weak_factor (cesaroSequenceFilter S R) P μ νR
    (fun r => finiteStartCesaroLaw_isProbabilityMeasure P BM D R U hreadout hkernel r)
    (fun r => finiteStartCesaroLaw_map_fst P BM D R U hreadout hkernel r) hmν H A hA
    (fun b => (hweak b).2.2)
    (fun r B' hB' => finiteStartCesaroLaw_past_vector_future_factor P W hW Z hZ BM hBM D R a hRa U hU hreadout hkernel r n lam t₁ t₂ x₁ x₂ hr₁ ha₁ hr₂ ha₂ B' hB' C hC)
    B hB
  -- Pull the factorization back to the actual extended law.
  dsimp only [νR] at hr
  have hHB : MeasurableSet ((fun q : FiniteStartLawSpace Ω D R => H q.2) ⁻¹' B) := (H.measurable.comp measurable_snd) hB
  rw [Measure.map_apply hrest.measurable (hHB.inter (measurable_fst hA)),
    Measure.map_apply hrest.measurable hHB] at hr
  have hmarg : ν ((fun p => KPZInvariance.futureNoise W a (extendedBase p)) ⁻¹' C) = P A := by
    change ν (extendedBase ⁻¹' A) = P A
    rw [← Measure.map_apply (show Measurable (extendedBase : ExtendedSpace Ω D → Ω) from measurable_fst) hA, hbase]
  rw [hmarg]
  exact hr

end KPZErgodicity

end
