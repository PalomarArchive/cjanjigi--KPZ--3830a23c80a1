module

public import KPZErgodicity.Frozen.Main.RecoveryIntegrals.IsRightRecoveryIntegral
public import KPZErgodicity.Frozen.Main.RecoveryIntegrals.IsLeftRecoveryIntegral
public import KPZErgodicity.Main.Busemann.CesaroDenseRealRecovery
public import KPZErgodicity.Main.Busemann.CesaroLimitMarginals
public import KPZErgodicity.Main.Busemann.CesaroLimitTranslation
public import KPZErgodicity.Main.Provider.ExtendedBusemann.ExistsSignedBusemannExtension
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsDenseSignedExtension
public import KPZErgodicity.Frozen.Main.CocycleDrift.IsCesaroLimitLaw
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter
open scoped NNReal

/-- Finite-cutoff continuity and interval integrability in `int-cont` and `integrals`. -/
theorem recovery_integrals_finite_continuous
    (z : GreensCDRP.NormalizedGreenFunction) (b : ContinuousCocycle) (M : ℝ≥0) :
    ∃ right left : C(RecoveryEndpoint, ℝ), ∀ q : RecoveryEndpoint,
      is_right_recovery_integral z b (M : RecoveryCutoff) q (right q) ∧
      is_left_recovery_integral z b (M : RecoveryCutoff) q (left q) := by
  -- The Green kernel and cocycle are jointly continuous on the strict time domain.
  let g : RecoveryEndpoint → ℝ → ℝ := fun q w =>
    signedRecoveryIntegrand z b q.1.1 q.1.2.1 q.1.1 q.1.2.2.1 q.1.2.2.2 q.2 w
  have hg : Continuous (Function.uncurry g) := by
    dsimp [g, signedRecoveryIntegrand]
    apply Continuous.mul
    · exact (GreensCDRP.sheGreen z 1).continuous.comp (by fun_prop)
    · exact Real.continuous_exp.comp (b.continuous.comp (by fun_prop))
  have hx : Continuous (fun q : RecoveryEndpoint => q.1.2.1) := by fun_prop
  -- The moving-endpoint primitive keeps the orientation of the interval.
  have hr : Continuous (fun q => ∫ w in q.1.2.1..(M : ℝ), g q w) := by
    have h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (μ := volume) (a₀ := (M : ℝ)) hg hx
    convert h.neg using 1
    funext q
    exact intervalIntegral.integral_symm (M : ℝ) q.1.2.1
  have hl : Continuous (fun q => ∫ w in -(M : ℝ)..q.1.2.1, g q w) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (μ := volume) (a₀ := -(M : ℝ)) hg hx
  refine ⟨⟨_, hr⟩, ⟨_, hl⟩, ?_⟩
  intro q
  -- Every spatial section is continuous, hence interval integrable.
  have hsection : Continuous (g q) := hg.comp (continuous_const.prodMk continuous_id)
  exact ⟨⟨hsection.intervalIntegrable _ _, rfl⟩, ⟨hsection.intervalIntegrable _ _, rfl⟩⟩

/-- The common dense-slope recovery event follows from `cesaro_limit_map_futurePair`
and `extended_dense_real_recovery_ae`. -/
theorem recovery_dense_integrable_ae
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) :
    ∀ᵐ p ∂extendedProbability ν, ∀ (l : D) (r s t x y : ℝ) (hrt : r < t),
      Integrable (signedRecoveryIntegrand (Z p.1) (extendedBusemann p l) s x r t y hrt) ∧
      (∫ w, signedRecoveryIntegrand (Z p.1) (extendedBusemann p l) s x r t y hrt w) =
        Real.exp (extendedBusemann p l ((s,x),(t,y))) := by
  obtain ⟨U, hreadout, hkernel, hU, Sseq, hprob, hS, hweak⟩ := hconstructed
  let : IsProbabilityMeasure ν := hprob
  let : IsProbabilityMeasure P.1 := P.property.1
  let : PolishSpace HermiteSobolev.HDual := HermiteSobolev.polishSpace_HDual
  -- The Cesàro marginal and the finite-start joint law identify each future pair.
  have hlaw (T S : ℝ) (hST : S ≤ T) (l : D) :
      ProbabilityTheory.IdentDistrib (extendedFuturePair Z T l)
        (fun p : BrownianStartSample HermiteSobolev.HDual =>
          (brownianFutureGreen (Z p.1) T, finiteStartIncrements S T hST (U (S, l) p)))
        ν (P.1.prod BM) := by
    have heq := cesaro_limit_map_futurePair ι P W hW Z hZ BM hBM D T U hU
      (hreadout T) (hkernel T) ν Sseq hS (hweak T) l
    have hj := finite_start_joint_future_law_provider P.1 W hW Z hZ BM hBM l S T hST
      (fun p => U (S, l) p) (fun p => U (T, l) p) (hU S l) (hU T l)
    let : LocallyCompactSpace (Set.Ici T) := isClosed_Ici.locallyCompactSpace
    have hc := continuous_extendedFutureRestriction D T
    have hg : Measurable (fun ω => brownianFutureGreen (Z ω) T) :=
      (measurable_futureGreen_noiseSigma P.1 W Z hZ T).mono
        (GreensCDRP.noiseSigma_le P.1 W hW.1 _ _ _) le_rfl
    have hm : Measurable (extendedFuturePair Z T l) :=
      (hg.comp measurable_fst).prodMk (((measurable_pi_apply l).comp measurable_snd).comp hc.measurable)
    exact (ProbabilityTheory.IdentDistrib.mk hm.aemeasurable hj.aemeasurable_snd heq).trans hj.symm
  -- The accepted dense recovery theorem supplies one event for all parameters.
  filter_upwards [extended_dense_real_recovery_ae P.1 W hW Z hZ BM hBM U hU ν hlaw] with p hp
  intro l r s t x y hrt
  exact ⟨(hp l r s t x y hrt).1, (hp l r s t x y hrt).2.2.2.symm⟩

/-- Literal dense limits identify any supplied signed cocycle with the recovery
cocycle from `signed_extension_profiles_and_cocycles`. -/
theorem signed_recovery_of_dense_limits
    (D : Set ℝ) (hdense : Dense D)
    (z : GreensCDRP.NormalizedGreenFunction) (hz : green_positive z)
    (c : DenseSlopeIndex D → ContinuousCocycle)
    (hadd : ∀ (mu : DenseSlopeIndex D) (x y w : ℝ × ℝ),
      c mu (x,y) + c mu (y,w) = c mu (x,w))
    (horder : ∀ t x y : ℝ, x ≤ y → Monotone (fun mu => c mu ((t,x),(t,y))))
    (hrec : ∀ (mu : DenseSlopeIndex D) (r t y : ℝ) (hrt : r < t),
      Integrable (signedRecoveryIntegrand z (c mu) r 0 r t y hrt) ∧
      (∫ w, signedRecoveryIntegrand z (c mu) r 0 r t y hrt w) =
        Real.exp (c mu ((r,0),(t,y))))
    (b : SignedCocycle)
    (hb : ∀ (lam : ℝ) (sig : BusemannSign) q,
      dense_signed_limit D c lam sig q (b lam sig q)) :
    ∀ (lam : ℝ) (sig : BusemannSign) (r s x t y : ℝ) (hrt : r < t),
      Integrable (signedRecoveryIntegrand z (b lam sig) s x r t y hrt) ∧
      (∫ w, signedRecoveryIntegrand z (b lam sig) s x r t y hrt w) =
        Real.exp (b lam sig ((s,x),(t,y))) := by
  -- Construct the accepted recovery cocycle using the common dense data.
  obtain ⟨F, B, hpin, hF, hord, hB, hba, hbzero, hbrev, hbspatial, hbref, hbrec, hbtime, hblast⟩ :=
    signed_extension_profiles_and_cocycles D hdense z hz c hadd horder hrec
  intro lam sig r s x t y hrt
  -- The nontrivial one-sided filter uniquely determines the supplied cocycle.
  have heq : b lam sig = B lam sig := by
    ext q
    cases sig with
    | minus =>
      let _ := dense_slope_left_neBot D hdense lam
      exact tendsto_nhds_unique (hb lam .minus q) (hB lam .minus q)
    | plus =>
      let _ := dense_slope_right_neBot D hdense lam
      exact tendsto_nhds_unique (hb lam .plus q) (hB lam .plus q)
  rw [heq]
  exact ⟨(hbrec lam sig r s x t y hrt).1, (hbrec lam sig r s x t y hrt).2.2.1.symm⟩

/-- Recovery for the supplied extension follows on one event from
`signed_recovery_of_dense_limits` and the Cesàro dense recovery and order events. -/
theorem supplied_signed_recovery_ae
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν)
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F) :
    ∀ᵐ p ∂extendedProbability ν, ∀ (lam : ℝ) (sig : BusemannSign)
      (r s x t y : ℝ) (hrt : r < t),
      Integrable (signedRecoveryIntegrand (Z p.1) (F p lam sig) s x r t y hrt) ∧
      (∫ w, signedRecoveryIntegrand (Z p.1) (F p lam sig) s x r t y hrt w) =
        Real.exp (F p lam sig ((s,x),(t,y))) := by
  obtain ⟨U, hreadout, hkernel, hU, S, hν, hS, hweak⟩ := hconstructed
  let : IsProbabilityMeasure ν := hν
  -- Pull the Green positivity event back along the completed base projection.
  have hbase := cesaro_limit_completed_base ι P BM D 0 U (hreadout 0)
    (hkernel 0) ν S hS (hweak 0)
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  have hz0 : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, green_positive (Z ω) := by
    change ∀ᵐ ω ∂P.1.completion, _
    rw [Measure.ae_completion]
    exact cgh_green_positive_ae P.1 W hW Z hZ
  have hz : ∀ᵐ p ∂extendedProbability ν, green_positive (Z p.1) := by
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    exact hbase.quasiMeasurePreserving.ae hz0
  -- Intersect the dense additivity, order, recovery and supplied limit events.
  have ha := cesaro_limit_cocycle_completed_ae ι P BM D U hreadout hkernel ν S hS hweak
  have ho := cesaro_limit_slope_order_completed_ae ι P W hW Z hZ BM hBM D U hU
    hreadout hkernel ν S hS hweak
  have hr := recovery_dense_integrable_ae ι P W hW Z hZ BM hBM D ν
    ⟨U, hreadout, hkernel, hU, S, hν, hS, hweak⟩
  filter_upwards [hz, ha, ho, hr, hF] with p hp pa po pr pf
  apply signed_recovery_of_dense_limits D hdense (Z p.1) hp (extendedBusemann p)
  · exact fun mu x y w => (pa mu).1 x y w
  · intro t x y hxy a b hab
    exact po a b hab t x y hxy
  · intro mu r t y hrt
    exact pr mu r r t 0 y hrt
  · exact pf

-- Compact symmetric truncations converge uniformly to the continuous recovery mass.
private theorem recovery_truncation_uniform
    (z : GreensCDRP.NormalizedGreenFunction) (hz : green_positive z)
    (b : ContinuousCocycle)
    (hrec : ∀ (r x t y : ℝ) (hrt : r < t),
      Integrable (signedRecoveryIntegrand z b r x r t y hrt) ∧
      (∫ w, signedRecoveryIntegrand z b r x r t y hrt w) =
        Real.exp (b ((r,x),(t,y))))
    (K : Set RecoveryEndpoint) (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun (m : ℕ) (q : RecoveryEndpoint) =>
        ∫ w in Set.Icc (-(m : ℝ)) (m : ℝ),
          signedRecoveryIntegrand z b q.1.1 q.1.2.1 q.1.1 q.1.2.2.1 q.1.2.2.2 q.2 w)
      (fun q => Real.exp (b ((q.1.1,q.1.2.1),(q.1.2.2.1,q.1.2.2.2)))) atTop K := by
  let g : RecoveryEndpoint → ℝ → ℝ := fun q w =>
    signedRecoveryIntegrand z b q.1.1 q.1.2.1 q.1.1 q.1.2.2.1 q.1.2.2.2 q.2 w
  have hg : Continuous (Function.uncurry g) := by
    dsimp [g, signedRecoveryIntegrand]
    exact ((GreensCDRP.sheGreen z 1).continuous.comp (by fun_prop)).mul
      (Real.continuous_exp.comp (b.continuous.comp (by fun_prop)))
  let S : ℕ → Set ℝ := fun m => Set.Icc (-(m : ℝ)) (m : ℝ)
  have hSmono : Monotone S := by
    intro m n hmn
    exact Set.Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hmn)) (Nat.cast_le.mpr hmn)
  have hSuniv : (⋃ m, S m) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro w
    obtain ⟨n, hn⟩ := exists_nat_gt |w|
    exact Set.mem_iUnion.mpr ⟨n, abs_le.mp (le_of_lt hn)⟩
  let : LocallyCompactSpace RecoveryEndpoint :=
    (show IsOpen GreensCDRP.strictTimeOrderedQuadruples from
      isOpen_lt continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd))).locallyCompactSpace
  -- Dini's theorem applies to continuous increasing masses on the compact set.
  apply Monotone.tendstoUniformlyOn_of_forall_tendsto hK
  · intro m
    exact (continuous_parametric_integral_of_continuous hg isCompact_Icc).continuousOn
  · intro q hq m n hmn
    apply setIntegral_mono_set (hrec q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2).1.integrableOn
    · filter_upwards with w
      have htime : q.1.1 < q.1.2.2.1 := q.2
      change 0 ≤ GreensCDRP.heat (q.1.2.2.1-q.1.1) (q.1.2.2.2-w) *
        z (⟨(q.1.1,w,q.1.2.2.1,q.1.2.2.2), htime.le⟩, 1) * _
      exact mul_nonneg (mul_nonneg
        (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr htime) _).le (hz _).le)
        (Real.exp_pos _).le
    · exact Filter.Eventually.of_forall (hSmono hmn)
  · exact (Real.continuous_exp.comp (b.continuous.comp (by fun_prop))).continuousOn
  · intro q hq
    -- The intervals exhaust the line and recovery identifies their limiting mass.
    have hi := (hrec q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2).1
    have ht := tendsto_setIntegral_of_monotone (fun m => measurableSet_Icc) hSmono
      (show IntegrableOn (g q) (⋃ m, S m) from hi.integrableOn)
    rw [hSuniv, Measure.restrict_univ,
      (hrec q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2).2] at ht
    exact ht

-- Each discarded half-line is contained in the complement of the symmetric interval.
private theorem recovery_tail_bounds (f : ℝ → ℝ) (hf : Integrable f)
    (hn : ∀ w, 0 ≤ f w) (x a : ℝ) :
    0 ≤ (∫ w in Set.Ici x, f w) - (∫ w in x..a, f w) ∧
    (∫ w in Set.Ici x, f w) - (∫ w in x..a, f w) ≤
      (∫ w, f w) - (∫ w in Set.Icc (-a) a, f w) ∧
    0 ≤ (∫ w in Set.Iic x, f w) - (∫ w in -a..x, f w) ∧
    (∫ w in Set.Iic x, f w) - (∫ w in -a..x, f w) ≤
      (∫ w, f w) - (∫ w in Set.Icc (-a) a, f w) := by
  -- Subtract the oriented truncations to expose the two fixed tails.
  have hr := intervalIntegral.integral_Ici_sub_Ici' (a := x) (b := a)
    hf.integrableOn hf.integrableOn
  have hl := intervalIntegral.integral_Iic_sub_Iic (a := -a) (b := x)
    hf.integrableOn hf.integrableOn
  have hc := setIntegral_compl (s := Set.Icc (-a) a) measurableSet_Icc hf
  -- Both tails lie in the complement of the symmetric interval.
  have hrsub : Set.Ioi a ⊆ (Set.Icc (-a) a)ᶜ := by
    intro w hw hmem
    exact (not_le_of_gt hw) hmem.2
  have hlsub : Set.Iio (-a) ⊆ (Set.Icc (-a) a)ᶜ := by
    intro w hw hmem
    exact (not_le_of_gt hw) hmem.1
  have hrle := setIntegral_mono_set hf.integrableOn
    (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall hrsub)
  have hlle := setIntegral_mono_set hf.integrableOn
    (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall hlsub)
  rw [← integral_Ici_eq_integral_Ioi] at hrle
  rw [← integral_Iic_eq_integral_Iio] at hlle
  rw [hc] at hrle hlle
  have hrn : 0 ≤ ∫ w in Set.Ici a, f w := integral_nonneg_of_ae (Filter.Eventually.of_forall hn)
  have hln : 0 ≤ ∫ w in Set.Iic (-a), f w := integral_nonneg_of_ae (Filter.Eventually.of_forall hn)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith only [hr, hl, hrle, hlle, hrn, hln]

-- Recovery and positivity give continuity of the two infinite-cutoff integrals.
private theorem recovery_infinite_continuous
    (z : GreensCDRP.NormalizedGreenFunction) (hz : green_positive z)
    (b : ContinuousCocycle)
    (hrec : ∀ (r x t y : ℝ) (hrt : r < t),
      Integrable (signedRecoveryIntegrand z b r x r t y hrt) ∧
      (∫ w, signedRecoveryIntegrand z b r x r t y hrt w) =
        Real.exp (b ((r,x),(t,y)))) :
    ∃ right left : C(RecoveryEndpoint, ℝ), ∀ q : RecoveryEndpoint,
      is_right_recovery_integral z b none q (right q) ∧
      is_left_recovery_integral z b none q (left q) := by
  let g : RecoveryEndpoint → ℝ → ℝ := fun q w =>
    signedRecoveryIntegrand z b q.1.1 q.1.2.1 q.1.1 q.1.2.2.1 q.1.2.2.2 q.2 w
  let R : RecoveryEndpoint → ℝ := fun q => ∫ w in Set.Ici q.1.2.1, g q w
  let L : RecoveryEndpoint → ℝ := fun q => ∫ w in Set.Iic q.1.2.1, g q w
  let Rm : ℕ → RecoveryEndpoint → ℝ := fun m q => ∫ w in q.1.2.1..(m : ℝ), g q w
  let Lm : ℕ → RecoveryEndpoint → ℝ := fun m q => ∫ w in -(m : ℝ)..q.1.2.1, g q w
  -- The finite-cutoff theorem supplies continuous approximants.
  have hfinite (m : ℕ) : Continuous (Rm m) ∧ Continuous (Lm m) := by
    obtain ⟨r, l, hr⟩ := recovery_integrals_finite_continuous z b ⟨m, Nat.cast_nonneg m⟩
    have hR : Rm m = r := by
      funext q
      exact (hr q).1.2.symm
    have hL : Lm m = l := by
      funext q
      exact (hr q).2.2.symm
    exact ⟨hR ▸ r.continuous, hL ▸ l.continuous⟩
  let : LocallyCompactSpace RecoveryEndpoint :=
    (show IsOpen GreensCDRP.strictTimeOrderedQuadruples from
      isOpen_lt continuous_fst (continuous_fst.comp (continuous_snd.comp continuous_snd))).locallyCompactSpace
  -- The symmetric discarded mass controls both errors uniformly on each compact set.
  have hlocal (K : Set RecoveryEndpoint) (hK : IsCompact K) :
      TendstoUniformlyOn Rm R atTop K ∧ TendstoUniformlyOn Lm L atTop K := by
    have hu := recovery_truncation_uniform z hz b hrec K hK
    constructor <;> rw [Metric.tendstoUniformlyOn_iff]
    all_goals
      intro ε hε
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hu) ε hε] with m hm
      intro q hq
      have hi := (hrec q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2).1
      have hn (w : ℝ) : 0 ≤ g q w := by
        have ht : q.1.1 < q.1.2.2.1 := q.2
        change 0 ≤ GreensCDRP.heat (q.1.2.2.1-q.1.1) (q.1.2.2.2-w) *
          z (⟨(q.1.1,w,q.1.2.2.1,q.1.2.2.2), ht.le⟩, 1) * _
        exact mul_nonneg (mul_nonneg
          (GreensCDRP.HeatKernel.heat_pos (sub_pos.mpr ht) _).le (hz _).le)
          (Real.exp_pos _).le
      have hb := recovery_tail_bounds (g q) hi hn q.1.2.1 (m : ℝ)
      have he := hm q hq
      rw [Real.dist_eq, abs_of_nonneg] at he
      · rw [Real.dist_eq, abs_of_nonneg] <;> dsimp [R, L, Rm, Lm] at * <;>
          linarith only [he, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2,
            (hrec q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2).2]
      · rw [← (hrec q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2).2]
        dsimp [g] at hb
        linarith only [hb.1, hb.2.1]
  -- Pass the uniform limits to continuity on compact neighborhoods.
  have hcR : Continuous R := by
    apply continuous_iff_continuousAt.mpr
    intro q
    obtain ⟨K, hK, hKq⟩ := exists_compact_mem_nhds q
    exact ((hlocal K hK).1.continuousOn (Filter.Eventually.frequently
      (Filter.Eventually.of_forall fun m => (hfinite m).1.continuousOn))) q
        (mem_of_mem_nhds hKq) |>.continuousAt hKq
  have hcL : Continuous L := by
    apply continuous_iff_continuousAt.mpr
    intro q
    obtain ⟨K, hK, hKq⟩ := exists_compact_mem_nhds q
    exact ((hlocal K hK).2.continuousOn (Filter.Eventually.frequently
      (Filter.Eventually.of_forall fun m => (hfinite m).2.continuousOn))) q
        (mem_of_mem_nhds hKq) |>.continuousAt hKq
  -- Full-line integrability supplies the literal half-line integrability flags.
  refine ⟨⟨R, hcR⟩, ⟨L, hcL⟩, ?_⟩
  intro q
  exact ⟨⟨(hrec q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2).1.integrableOn, rfl⟩,
    ⟨(hrec q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 q.2).1.integrableOn, rfl⟩⟩

/-- The recovery integrals in `int-cont` are continuous for both cutoff flags,
using `supplied_signed_recovery_ae` and the common Green positivity event. -/
theorem recovery_integrals_continuous_provider
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (_hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D] (hdense : Dense D)
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν)
    (F : ExtendedSpace HermiteSobolev.HDual D → SignedCocycle)
    (hF : is_dense_signed_extension ν F) (M : RecoveryCutoff) :
    ∀ᵐ p ∂extendedProbability ν, ∀ (lam : ℝ) (sig : BusemannSign),
      ∃ right left : C(RecoveryEndpoint, ℝ), ∀ q : RecoveryEndpoint,
        is_right_recovery_integral (Z p.1) (F p lam sig) M q (right q) ∧
        is_left_recovery_integral (Z p.1) (F p lam sig) M q (left q) := by
  -- Transfer the Green positivity event to the completed extension.
  obtain ⟨U, hreadout, hkernel, hU, S, hν, hS, hweak⟩ := hconstructed
  let : IsProbabilityMeasure ν := hν
  have hbase := cesaro_limit_completed_base ι P BM D 0 U (hreadout 0)
    (hkernel 0) ν S hS (hweak 0)
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  have hz0 : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, green_positive (Z ω) := by
    change ∀ᵐ ω ∂P.1.completion, _
    rw [Measure.ae_completion]
    exact cgh_green_positive_ae P.1 W hW Z hZ
  have hz : ∀ᵐ p ∂extendedProbability ν, green_positive (Z p.1) := by
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    exact hbase.quasiMeasurePreserving.ae hz0
  -- One intersection supplies recovery and positivity for every slope and sign.
  have hr := supplied_signed_recovery_ae ι P W hW Z hZ BM hBM D hdense ν
    ⟨U, hreadout, hkernel, hU, S, hν, hS, hweak⟩ F hF
  filter_upwards [hz, hr] with p hp pr
  intro lam sig
  cases M with
  | none =>
    apply recovery_infinite_continuous (Z p.1) hp (F p lam sig)
    intro r x t y hrt
    exact pr lam sig r r x t y hrt
  | some M =>
    exact recovery_integrals_finite_continuous (Z p.1) (F p lam sig) M

/-- The dense recovery interfaces `recovery_dense_integrable_ae` and
`cesaro_limit_completed_base` give the untruncated continuity of `int-cont`
simultaneously for every dense slope. -/
theorem dense_recovery_integrals_continuous_ae
    (ι : HermiteSobolev.Inclusion) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (D : Set ℝ) [Countable D]
    (ν : Measure (ExtendedSpace HermiteSobolev.HDual D))
    (hconstructed : is_cesaro_limit_law P BM D Z ν) :
    ∀ᵐ p ∂extendedProbability ν, ∀ l : D,
      ∃ right left : C(RecoveryEndpoint, ℝ), ∀ q : RecoveryEndpoint,
        is_right_recovery_integral (Z p.1) (extendedBusemann p l) none q (right q) ∧
        is_left_recovery_integral (Z p.1) (extendedBusemann p l) none q (left q) := by
  obtain ⟨U, hreadout, hkernel, hU, S, hν, hS, hweak⟩ := hconstructed
  let : IsProbabilityMeasure ν := hν
  -- Pull Green positivity back through the completed base projection.
  have hbase := cesaro_limit_completed_base ι P BM D 0 U (hreadout 0)
    (hkernel 0) ν S hS (hweak 0)
  let : MeasurableSpace (ExtendedSpace HermiteSobolev.HDual D) := extendedSigma ν
  have hz0 : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P.1, green_positive (Z ω) := by
    change ∀ᵐ ω ∂P.1.completion, _
    rw [Measure.ae_completion]
    exact cgh_green_positive_ae P.1 W hW Z hZ
  have hz : ∀ᵐ p ∂extendedProbability ν, green_positive (Z p.1) := by
    let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P.1
    exact hbase.quasiMeasurePreserving.ae hz0
  -- On the common event, full-line recovery supplies the continuity argument.
  have hr := recovery_dense_integrable_ae ι P W hW Z hZ BM hBM D ν
    ⟨U, hreadout, hkernel, hU, S, hν, hS, hweak⟩
  filter_upwards [hz, hr] with p hp pr
  intro l
  apply recovery_infinite_continuous (Z p.1) hp (extendedBusemann p l)
  intro r x t y hrt
  exact pr l r r t x y hrt

end KPZErgodicity

end
