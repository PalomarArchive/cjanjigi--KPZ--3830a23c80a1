module

public import KPZErgodicity.Main.Shape.CghRescaledOcyTopCurve
public import KPZErgodicity.Main.Shape.CghSpatialShift
public import KPZHorizon.Provider.OCY.ScalingLimit.ExistsOcyScalingCoupling
public import GreensCDRP.Chaos.Provider.RnFieldAeEq
public import GreensCDRP.GaussianAdapters.HeatKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws.Polymer.SemiDiscrete

namespace KPZErgodicity

/-- The weak-noise temperature from H `thm:OCYtoSHE`, with limit temperature one. -/
noncomputable def ocyWeakTemperature (N : ℕ+) : InverseTemperature :=
  ⟨(N : ℝ) ^ (-(1 / 4 : ℝ)), Real.rpow_pos_of_pos (by positivity) _⟩

private theorem ocyWeakTemperature_scaling :
    Tendsto (fun N : ℕ+ => (N : ℝ) ^ (1 / 4 : ℝ) * (ocyWeakTemperature N).1)
      atTop (𝓝 1) := by
  -- The positive and negative quarter powers cancel for every positive N.
  have h : (fun N : ℕ+ => (N : ℝ) ^ (1 / 4 : ℝ) * (ocyWeakTemperature N).1) =
      fun _ => (1 : ℝ) := by
    funext N
    change (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) = 1
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < N)]
    simp only [add_neg_cancel, Real.rpow_zero]
  rw [h]
  exact tendsto_const_nhds

private theorem exists_cgh_scaled_measurable_profile
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z) (d : Set.Ioi (0 : ℝ)) :
    ∃ H : Ω → C(ℝ, ℝ), Measurable H ∧
      ∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω), ∀ x : ℝ,
        H ω x = cghScaledHeight ⟨Z ω, hz⟩ d ⟨1, zero_lt_one⟩ x := by
  let q : C(ℝ, ℝ) := ⟨fun x => x ^ 2 / 2, by fun_prop⟩
  let F : Ω → C(ℝ, ℝ) := fun ω => cghParabolicProfileVersion Z d 0 ω - q
  -- Remove the deterministic parabola from the accepted profile version.
  have hF : AEMeasurable F P := by
    apply PathLaws.aemeasurable_continuousMap_of_eval
    intro x
    exact ((ContinuousMap.measurable_eval x).comp_aemeasurable
      (cghParabolicProfileVersion_aemeasurable P W hW Z hZ d 0)).sub_const _
  refine ⟨hF.mk F, hF.measurable_mk, ?_⟩
  -- The measurable modification and positivity hold on one common event.
  filter_upwards [cgh_green_positive_ae P W hW Z hZ, hF.ae_eq_mk] with ω hz heq
  refine ⟨hz, fun x => ?_⟩
  rw [← heq]
  simp only [F, ContinuousMap.sub_apply, q, ContinuousMap.coe_mk,
    cghParabolicProfileVersion_apply Z d 0 ω hz, zero_add, cghParabolicHeight]
  ring

private theorem exists_measurable_rescaled_ocy_top_curve
    {Ω : Type*} [MeasurableSpace Ω] (N : ℕ+) (d : Set.Ioi (0 : ℝ))
    (B : ℤ → Ω → C(ℝ, ℝ)) (γ : InverseTemperature)
    (hkernel : Measurable (fun q : ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
      KPZHorizon.scaledOcyKernel (fun r => B r q.2) γ N q.1)) :
    ∃ H : Ω → C(ocyTopDomain N d, ℝ), Measurable H ∧
      ∀ ω, is_rescaled_ocy_top_curve N d (fun r => B r ω) γ (H ω) := by
  classical
  -- Choose the canonical unique continuous curve for each environment.
  let H : Ω → C(ocyTopDomain N d, ℝ) := fun ω =>
    Classical.choose (existsUnique_rescaled_ocy_top_curve N d (fun r => B r ω) γ)
  have hH (ω : Ω) : is_rescaled_ocy_top_curve N d (fun r => B r ω) γ (H ω) :=
    (Classical.choose_spec (existsUnique_rescaled_ocy_top_curve N d (fun r => B r ω) γ)).1
  refine ⟨H, ?_, hH⟩
  -- Pointwise evaluations are the measurable logarithmic kernel formula.
  have hopen : IsOpen (ocyTopDomain N d) := by
    change IsOpen {x : ℝ | 0 < KPZHorizon.ocyBrownianCoordinate N d
      ((d : ℝ) ^ (2 / 3 : ℝ) * x)}
    apply isOpen_lt continuous_const
    fun_prop [KPZHorizon.ocyBrownianCoordinate]
  let : LocallyCompactSpace (ocyTopDomain N d) := hopen.locallyCompactSpace
  apply ContinuousMap.measurable_iff_eval.mpr
  intro x
  have hm : Measurable (fun ω => KPZHorizon.scaledOcyKernel (fun r => B r ω) γ N
      ⟨(0, 0, (d : ℝ), (d : ℝ) ^ (2 / 3 : ℝ) * x.1), d.2⟩) :=
    hkernel.comp (measurable_const.prodMk measurable_id)
  have heq : (fun ω => H ω x) = fun ω => (d : ℝ) ^ (-(1 / 3 : ℝ)) *
      (Real.log (KPZHorizon.scaledOcyKernel (fun r => B r ω) γ N
        ⟨(0, 0, (d : ℝ), (d : ℝ) ^ (2 / 3 : ℝ) * x.1), d.2⟩) + (d : ℝ) / 24) := by
    funext ω
    exact (hH ω x).2
  rw [heq]
  exact ((Real.measurable_log.comp hm).add_const _).const_mul _

private theorem ocyTopDomain_eventually (d : Set.Ioi (0 : ℝ)) (x : ℝ) :
    ∀ᶠ N : ℕ+ in atTop, x ∈ ocyTopDomain N d := by
  -- Dividing by sqrt N leaves a positive constant plus a vanishing term.
  have hN : Tendsto (fun N : ℕ+ => (N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hi : Tendsto (fun N : ℕ+ => (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hN)
  have ht : Tendsto (fun N : ℕ+ => (d : ℝ) +
      ((d : ℝ) ^ (2 / 3 : ℝ) * x) * (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 (d : ℝ)) := by
    simpa only [mul_zero, add_zero] using tendsto_const_nhds.add (hi.const_mul _)
  filter_upwards [ht.eventually (Ioi_mem_nhds d.2)] with N hNpos
  change 0 < KPZHorizon.ocyBrownianCoordinate N d ((d : ℝ) ^ (2 / 3 : ℝ) * x)
  have hs : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hp := mul_pos hNpos (show (0 : ℝ) < N by positivity)
  have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hcancel : (Real.sqrt (N : ℝ))⁻¹ * (N : ℝ) = Real.sqrt (N : ℝ) := by
    field_simp
    simpa only [pow_two] using hsq.symm
  unfold KPZHorizon.ocyBrownianCoordinate
  calc
    0 < ((d : ℝ) + ((d : ℝ) ^ (2 / 3 : ℝ) * x) *
        (Real.sqrt (N : ℝ))⁻¹) * (N : ℝ) := hp
    _ = (d : ℝ) * (N : ℝ) +
        ((d : ℝ) ^ (2 / 3 : ℝ) * x) * Real.sqrt (N : ℝ) := by
      rw [add_mul, mul_assoc, hcancel]

private theorem finite_ocyTopDomain_cutoff (d : Set.Ioi (0 : ℝ))
    (n : ℕ) (x : Fin n → ℝ) :
    ∃ N₀ : ℕ+, ∀ N : ℕ+, N₀ ≤ N → ∀ i, x i ∈ ocyTopDomain N d := by
  -- Intersect the eventual domain conditions over the finite evaluation list.
  have h : ∀ᶠ N : ℕ+ in atTop, ∀ i, x i ∈ ocyTopDomain N d :=
    eventually_all.mpr fun i => ocyTopDomain_eventually d (x i)
  exact eventually_atTop.mp h

private theorem exists_ocy_coupling_for_given_green
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z) :
    ∃ B : ℕ+ → ℤ → Ω → C(ℝ, ℝ),
      (∀ N r, Measurable (B N r)) ∧
      (∀ N r, PathLaws.IsTwoSidedBrownianReal (B N r) P) ∧
      (∀ N, iIndepFun (B N) P) ∧
      (∀ N : ℕ+, Measurable (fun q : ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
        KPZHorizon.scaledOcyKernel (fun r => B N r q.2) (ocyWeakTemperature N) N q.1)) ∧
      ∀ p : ↥GreensCDRP.strictTimeOrderedQuadruples,
        (∀ N : ℕ+, Integrable (fun ω =>
          |KPZHorizon.scaledOcyKernel (fun r => B N r ω) (ocyWeakTemperature N) N p -
            GreensCDRP.sheGreen (Z ω) 1 p| ^ 2) P) ∧
        Tendsto (fun N : ℕ+ => ∫ ω,
          |KPZHorizon.scaledOcyKernel (fun r => B N r ω) (ocyWeakTemperature N) N p -
            GreensCDRP.sheGreen (Z ω) 1 p| ^ 2 ∂P) atTop (𝓝 0) := by
  -- Specialize the sealed coupling to the weak temperature sequence.
  obtain ⟨_, _, B, hmB, hB, hiB, _, _, Z₀, hZ₀, _, hBm,
    _, _, _, _, _, _, hseries⟩ :=
    KPZHorizon.exists_ocy_scaling_coupling_provider P W hW 1 zero_lt_one ocyWeakTemperature
      ocyWeakTemperature_scaling
  -- The two continuous normalized fields agree on a single common event.
  have heq := GreensCDRP.Provider.isNormalizedGreenField_ae_eq_of_same_noise Ω P W hW Z₀ Z hZ₀ hZ
  refine ⟨B, hmB, hB, hiB, hBm, fun p => ?_⟩
  have hfun (N : ℕ+) : (fun ω =>
      |KPZHorizon.scaledOcyKernel (fun r => B N r ω) (ocyWeakTemperature N) N p -
        GreensCDRP.sheGreen (Z₀ ω) 1 p| ^ 2) =ᵐ[P] (fun ω =>
      |KPZHorizon.scaledOcyKernel (fun r => B N r ω) (ocyWeakTemperature N) N p -
        GreensCDRP.sheGreen (Z ω) 1 p| ^ 2) := by
    filter_upwards [heq] with ω hω
    rw [hω]
  -- Transfer both integrability and the squared-error limit along that event.
  refine ⟨fun N => ((hseries p).2.2.2.1 N).congr (hfun N), ?_⟩
  have hi : (fun N : ℕ+ => ∫ ω,
      |KPZHorizon.scaledOcyKernel (fun r => B N r ω) (ocyWeakTemperature N) N p -
        GreensCDRP.sheGreen (Z₀ ω) 1 p| ^ 2 ∂P) = (fun N : ℕ+ => ∫ ω,
      |KPZHorizon.scaledOcyKernel (fun r => B N r ω) (ocyWeakTemperature N) N p -
        GreensCDRP.sheGreen (Z ω) 1 p| ^ 2 ∂P) := by
    funext N
    exact integral_congr_ae (hfun N)
  rw [← hi]
  exact (hseries p).2.2.2.2.1

private theorem finite_l2_tendsto_in_measure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (f : ℕ+ → Ω → Fin n → ℝ) (g : Ω → Fin n → ℝ)
    (hint : ∀ N i, Integrable (fun ω => |f N ω i - g ω i| ^ 2) P)
    (hlim : ∀ i, Tendsto (fun N => ∫ ω, |f N ω i - g ω i| ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P f atTop g := by
  let E (N : ℕ+) (ω : Ω) := ∑ i : Fin n, |f N ω i - g ω i| ^ 2
  have hE0 (N : ℕ+) (ω : Ω) : 0 ≤ E N ω :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hEi (N : ℕ+) : Integrable (E N) P :=
    integrable_finsetSum _ fun i _ => hint N i
  -- The finite sum of squared errors has vanishing expectation.
  have hEt : Tendsto (fun N => ∫ ω, E N ω ∂P) atTop (𝓝 0) := by
    have heq (N : ℕ+) : (∫ ω, E N ω ∂P) =
        ∑ i : Fin n, ∫ ω, |f N ω i - g ω i| ^ 2 ∂P :=
      integral_finsetSum _ (fun i _ => hint N i)
    simp_rw [heq]
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun i _ => hlim i)
  -- The maximum coordinate distance is bounded by the square root of that sum.
  have hnorm (N : ℕ+) (ω : Ω) : dist (f N ω) (g ω) ≤ Real.sqrt (E N ω) := by
    rw [dist_eq_norm]
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro i
    change |f N ω i - g ω i| ≤ Real.sqrt (E N ω)
    apply (Real.le_sqrt (abs_nonneg _) (hE0 N ω)).2
    exact Finset.single_le_sum (f := fun j : Fin n => |f N ω j - g ω j| ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  -- Markov's inequality turns this bound into convergence in measure.
  apply tendstoInMeasure_iff_measureReal_dist.mpr
  intro ε hε
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (g := fun N => (∫ ω, E N ω ∂P) / ε ^ 2) _
    (by simpa only [zero_div] using hEt.div_const (ε ^ 2))
  filter_upwards [] with N
  calc
    P.real {ω | ε ≤ dist (f N ω) (g ω)} ≤ P.real {ω | ε ^ 2 ≤ E N ω} := by
      apply measureReal_mono _ (measure_ne_top _ _)
      intro ω hω
      exact (Real.le_sqrt hε.le (hE0 N ω)).1 (hω.trans (hnorm N ω))
    _ ≤ (∫ ω, E N ω ∂P) / ε ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos hε)).2 (by
        simpa only [mul_comm] using
          mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hE0 N)) (hEi N) (ε ^ 2))

private theorem finite_log_tendsto_in_measure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (f : ℕ → Ω → Fin n → ℝ) (g : Ω → Fin n → ℝ)
    (hf : ∀ N, Measurable (f N))
    (hpos : ∀ᵐ ω ∂P, ∀ i, 0 < g ω i)
    (hfg : TendstoInMeasure P f atTop g) :
    TendstoInMeasure P (fun N ω i => Real.log (f N ω i)) atTop
      (fun ω i => Real.log (g ω i)) := by
  -- Every subsequence has a further almost surely convergent subsequence.
  apply (exists_seq_tendstoInMeasure_atTop_iff ?_).2
  · intro ns hns
    obtain ⟨ms, hms, hae⟩ := (hfg.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ms, hms, ?_⟩
    filter_upwards [hae, hpos] with ω hω hp
    apply tendsto_pi_nhds.mpr
    intro i
    -- Logarithm is continuous at each strictly positive limit coordinate.
    exact (Real.continuousAt_log (hp i).ne').tendsto.comp
      ((tendsto_pi_nhds.mp hω) i)
  · intro N
    apply Measurable.aestronglyMeasurable
    apply measurable_pi_iff.mpr
    intro i
    exact Real.measurable_log.comp ((measurable_pi_apply i).comp (hf N))

private theorem finite_log_pnat_tendsto_in_measure
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ) (f : ℕ+ → Ω → Fin n → ℝ) (g : Ω → Fin n → ℝ)
    (hf : ∀ N, Measurable (f N))
    (hpos : ∀ᵐ ω ∂P, ∀ i, 0 < g ω i)
    (hfg : TendstoInMeasure P f atTop g) :
    TendstoInMeasure P (fun N ω i => Real.log (f N ω i)) atTop
      (fun ω i => Real.log (g ω i)) := by
  -- Reindex by the order isomorphism between naturals and positive naturals.
  have hs : Tendsto Nat.succPNat atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro N
    exact ⟨N.natPred, fun k hk => by
      simpa only [PNat.succPNat_natPred] using Nat.succPNat_mono hk⟩
  have hp : Tendsto PNat.natPred atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro m
    refine ⟨Nat.succPNat m, ?_⟩
    intro N hN
    have h := (Nat.succPNat_le_succPNat).1
      (show Nat.succPNat m ≤ Nat.succPNat N.natPred by simpa using hN)
    exact h
  have h := finite_log_tendsto_in_measure P n (fun k => f k.succPNat) g
    (fun k => hf k.succPNat) hpos (hfg.comp hs)
  simpa only [Function.comp_def, PNat.succPNat_natPred] using h.comp hp

/-- H `thm:OCYtoSHE` and CGH `eq:Upsilon`: one coupling gives all finite
dimensional limits of the uncorrected scaled top curve. -/
theorem exists_ocy_cgh_top_curve_finite_dimensional_coupling
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (d : Set.Ioi (0 : ℝ)) :
    ∃ B : ℕ+ → ℤ → Ω → C(ℝ, ℝ),
      (∀ (N : ℕ+) (r : ℤ), Measurable (B N r)) ∧
      (∀ (N : ℕ+) (r : ℤ), PathLaws.IsTwoSidedBrownianReal (B N r) P) ∧
      (∀ N : ℕ+, iIndepFun (B N) P) ∧
    ∃ H : Ω → C(ℝ, ℝ), Measurable H ∧
      (∀ᵐ ω ∂P, ∃ hz : green_positive (Z ω),
        ∀ x : ℝ, H ω x = cghScaledHeight ⟨Z ω, hz⟩ d ⟨1, zero_lt_one⟩ x) ∧
    ∃ HN : (N : ℕ+) → Ω → C(ocyTopDomain N d, ℝ),
      (∀ N : ℕ+, Measurable (HN N)) ∧
      (∀ N : ℕ+, ∀ᵐ ω ∂P,
        is_rescaled_ocy_top_curve N d (fun r => B N r ω) (ocyWeakTemperature N) (HN N ω)) ∧
      ∀ (n : ℕ) (x : Fin n → ℝ), ∃ N₀ : ℕ+,
        ∃ hx : ∀ N : ℕ+, N₀ ≤ N → ∀ i : Fin n, x i ∈ ocyTopDomain N d,
          TendstoInDistribution
            (fun (N : {N : ℕ+ // N₀ ≤ N}) ω (i : Fin n) =>
              HN N.1 ω ⟨x i, hx N.1 N.2 i⟩) atTop
            (fun ω (i : Fin n) => H ω (x i)) (fun _ => P) P := by
  classical
  -- Fix the Brownian coupling, limiting profile and all prelimit curves first.
  obtain ⟨B, hBm, hB, hBi, hkernel, hL2⟩ := exists_ocy_coupling_for_given_green P W hW Z hZ
  obtain ⟨H, hHm, hH⟩ := exists_cgh_scaled_measurable_profile P W hW Z hZ d
  have hex (N : ℕ+) := exists_measurable_rescaled_ocy_top_curve N d (B N)
    (ocyWeakTemperature N) (hkernel N)
  choose HN hHNm hHN using hex
  refine ⟨B, hBm, hB, hBi, H, hHm, hH, HN, hHNm,
    fun N => ae_of_all _ (hHN N), ?_⟩
  intro n x
  obtain ⟨N₀, hx⟩ := finite_ocyTopDomain_cutoff d n x
  refine ⟨N₀, hx, ?_⟩
  let p (i : Fin n) : ↥GreensCDRP.strictTimeOrderedQuadruples :=
    ⟨(0, 0, (d : ℝ), (d : ℝ) ^ (2 / 3 : ℝ) * x i), d.2⟩
  let f (N : ℕ+) (ω : Ω) (i : Fin n) :=
    KPZHorizon.scaledOcyKernel (fun r => B N r ω) (ocyWeakTemperature N) N (p i)
  let g (ω : Ω) (i : Fin n) := GreensCDRP.sheGreen (Z ω) 1 (p i)
  have hfm (N : ℕ+) : Measurable (f N) := by
    apply measurable_pi_iff.mpr
    intro i
    exact (hkernel N).comp (measurable_const.prodMk measurable_id)
  have hpos : ∀ᵐ ω ∂P, ∀ i, 0 < g ω i := by
    filter_upwards [cgh_green_positive_ae P W hW Z hZ] with ω hz i
    change 0 < GreensCDRP.heat ((d : ℝ) - 0) ((d : ℝ) ^ (2 / 3 : ℝ) * x i - 0) *
      (Z ω) (⟨(0, 0, (d : ℝ), (d : ℝ) ^ (2 / 3 : ℝ) * x i), d.2.le⟩, 1)
    exact mul_pos (GreensCDRP.HeatKernel.heat_pos (by rw [sub_zero]; exact d.2) _) (hz _)
  -- Pointwise L² bounds imply convergence in measure for the finite array.
  have hmeasure : TendstoInMeasure P f atTop g :=
    finite_l2_tendsto_in_measure P n f g (fun N i => (hL2 (p i)).1 N)
      (fun i => (hL2 (p i)).2)
  have hlog := finite_log_pnat_tendsto_in_measure P n f g hfm hpos hmeasure
  have hlogm (N : ℕ+) : AEMeasurable (fun ω i => Real.log (f N ω i)) P := by
    apply Measurable.aemeasurable
    exact measurable_pi_iff.mpr fun i => Real.measurable_log.comp
      ((measurable_pi_apply i).comp (hfm N))
  have hdist := hlog.tendstoInDistribution hlogm
  let φ : (Fin n → ℝ) → (Fin n → ℝ) := fun v i =>
    (d : ℝ) ^ (-(1 / 3 : ℝ)) * (v i + (d : ℝ) / 24)
  have hφ : Continuous φ := by
    apply continuous_pi
    intro i
    exact continuous_const.mul ((continuous_apply i).add continuous_const)
  have hdist' := hdist.continuous_comp hφ
  have hcoe : Tendsto (fun N : {N : ℕ+ // N₀ ≤ N} => N.1) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro N
    refine ⟨⟨max N N₀, le_max_right _ _⟩, ?_⟩
    intro M hM
    exact (le_max_left N N₀).trans hM
  have hdistSub : TendstoInDistribution
      (fun (N : {N : ℕ+ // N₀ ≤ N}) ω => φ (fun i => Real.log (f N.1 ω i)))
      atTop (fun ω => φ (fun i => Real.log (g ω i))) (fun _ => P) P :=
    ⟨fun N => hdist'.forall_aemeasurable N.1, hdist'.aemeasurable_limit,
      hdist'.tendsto.comp hcoe⟩
  -- The guarded curve formulas and the uncorrected CGH profile identify the readouts.
  apply hdistSub.congr
  · intro N
    exact ae_of_all P fun ω => by
      funext i
      exact ((hHN N.1 ω) ⟨x i, hx N.1 N.2 i⟩).2.symm
  · filter_upwards [hH] with ω hω
    obtain ⟨hz, hzH⟩ := hω
    funext i
    rw [hzH]
    simp only [φ, g, p, cghScaledHeight, narrowWedgeHeight, one_mul]

end KPZErgodicity

end
