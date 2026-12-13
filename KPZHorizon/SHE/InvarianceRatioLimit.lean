module

public import KPZHorizon.SHE.InvarianceCoupledBoundary
public import KPZHorizon.OCY.BoundaryTuples
public import Mathlib.Data.PNat.Basic

/-! Ratios of the fixed coupled boundary integrals in H `873`, KH-E54. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues
open PathLaws.Polymer.SemiDiscrete

namespace KPZHorizon

local instance : LocallyCompactSpace ↥GreensCDRP.strictTimeOrderedQuadruples :=
  (isOpen_lt (continuous_fst : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.1))
    continuous_snd.snd.fst).locallyCompactSpace

/-- H `873`, KH-E54: an eventually integrable summed L¹ error controls the
finite array in probability, also when either coordinate set is empty. -/
theorem she_invar_array_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {k m : ℕ}
    (A : ℕ+ → Ω → Fin k → Fin m → ℝ) (a : Ω → Fin k → Fin m → ℝ)
    (hi : ∀ᶠ N in atTop, Integrable (fun ω => ∑ i, ∑ j, |A N ω i j - a ω i j|) P)
    (ht : Tendsto (fun N => ∫ ω, ∑ i, ∑ j, |A N ω i j - a ω i j| ∂P)
      atTop (𝓝 0)) : TendstoInMeasure P A atTop a := by
  let E (N : ℕ+) (ω : Ω) := ∑ i, ∑ j, |A N ω i j - a ω i j|
  have hE0 (N : ℕ+) (ω : Ω) : 0 ≤ E N ω :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hnorm (N : ℕ+) (ω : Ω) : ‖A N ω - a ω‖ ≤ E N ω := by
    apply (pi_norm_le_iff_of_nonneg (hE0 N ω)).mpr
    intro i
    apply (pi_norm_le_iff_of_nonneg (hE0 N ω)).mpr
    intro j
    change |A N ω i j - a ω i j| ≤ E N ω
    exact (Finset.single_le_sum (fun j _ => abs_nonneg (A N ω i j - a ω i j))
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ =>
        abs_nonneg (A N ω i j - a ω i j)) (Finset.mem_univ i))
  apply tendstoInMeasure_iff_measureReal_dist.mpr
  intro ε hε
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (g := fun N => (∫ ω, E N ω ∂P) / ε) _
    (by simpa only [zero_div] using ht.div_const ε)
  filter_upwards [hi] with N hN
  calc
    P.real {ω | ε ≤ dist (A N ω) (a ω)} ≤ P.real {ω | ε ≤ E N ω} :=
      measureReal_mono (fun ω hω => hω.trans
        (by simpa only [dist_eq_norm] using hnorm N ω)) (measure_ne_top _ _)
    _ ≤ (∫ ω, E N ω ∂P) / ε :=
      (le_div_iff₀ hε).mpr (by simpa only [mul_comm] using
        mul_meas_ge_le_integral_of_nonneg (ae_of_all _ (hE0 N)) hN ε)

/-- H `873`, KH-E54: the subsequence criterion transports finite integral
arrays through division at their positive limiting zero-coordinate values. -/
theorem she_invar_ratio_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {k m : ℕ}
    (A : ℕ+ → Ω → Fin k → Fin (m + 1) → ℝ)
    (a : Ω → Fin k → Fin (m + 1) → ℝ)
    (hm : ∀ N, AEMeasurable (A N) P)
    (hlim : TendstoInMeasure P A atTop a)
    (hpos : ∀ᵐ ω ∂P, ∀ i, 0 < a ω i 0) :
    TendstoInMeasure P (fun N ω j i => A N ω i j / A N ω i 0)
      atTop (fun ω j i => a ω i j / a ω i 0) := by
  let e := OrderIso.pnatIsoNat
  have hmR (N : ℕ+) : AEMeasurable (fun ω j i => A N ω i j / A N ω i 0) P :=
    AEMeasurable.of_eval fun j => AEMeasurable.of_eval fun i =>
      ((hm N).eval i |>.eval j).div ((hm N).eval i |>.eval 0)
  have hn : TendstoInMeasure P
      (fun n : ℕ => fun ω j i => A (e.symm n) ω i j / A (e.symm n) ω i 0)
      atTop (fun ω j i => a ω i j / a ω i 0) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff
      (fun n => (hmR (e.symm n)).aestronglyMeasurable)).mpr
    intro ns hns
    obtain ⟨ms, hms, hconv⟩ := (hlim.comp (e.symm.tendsto_atTop.comp
      hns.tendsto_atTop)).exists_seq_tendsto_ae
    refine ⟨ms, hms, ?_⟩
    filter_upwards [hconv, hpos] with ω hω hp
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_pi_nhds.mpr
    intro i
    exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hω i)) j).div
      ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hω i)) 0) (ne_of_gt (hp i))
  have h := hn.comp e.tendsto_atTop
  simpa only [Function.comp_def, OrderIso.symm_apply_apply] using h

/-- H `873`, KH-E54: the fixed product coupling and its continuous
realizations converge jointly at every observation, retaining zero. -/
theorem she_invar_product_ratios_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (B : ℕ+ → ℤ → Ω → C(ℝ, ℝ)) (hmB : ∀ N r, Measurable (B N r))
    (hB : ∀ N r, PathLaws.IsTwoSidedBrownianReal (B N r) P)
    (hiB : ∀ N, iIndepFun (B N) P)
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (hZm : Measurable (fun q : ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
      GreensCDRP.sheGreen (Z q.2) β.1 q.1))
    (hBm : ∀ N : ℕ+, Measurable
      (fun q : ↥GreensCDRP.strictTimeOrderedQuadruples × Ω =>
        scaledOcyKernel (fun r => B N r q.2) (sheInvarTemperature β N) N q.1))
    (hL2 : ∀ p : ↥GreensCDRP.strictTimeOrderedQuadruples,
      (∀ N : ℕ+, Integrable (fun ω =>
        |scaledOcyKernel (fun r => B N r ω) (sheInvarTemperature β N) N p -
          GreensCDRP.sheGreen (Z ω) β.1 p| ^ 2) P) ∧
      Tendsto (fun N : ℕ+ => ∫ ω,
        |scaledOcyKernel (fun r => B N r ω) (sheInvarTemperature β N) N p -
          GreensCDRP.sheGreen (Z ω) β.1 p| ^ 2 ∂P) atTop (𝓝 0))
    (t : ℝ) (ht : 0 < t) (k : ℕ) (lam : OrderedDrifts k)
    (N₀ : ℕ+) (S : Set (Ω × HorizonPath)) (PS : ProbabilityMeasure S)
    (hPS : Measure.map Subtype.val (PS : Measure S) = P.prod μ)
    (U : ℕ+ → S → C(ℝ, Fin k → ℝ)) (V : S → C(ℝ, Fin k → ℝ))
    (hmU : ∀ N, Measurable (U N))
    (hU : ∀ (ω : S) (N : ℕ+), N₀ ≤ N →
      is_normalized_scaled_ocy_boundary (fun r => B N r ω.1.1)
        (sheInvarTemperature β N) N t ht (horizonExpProjection β lam.1 ω.1.2) (U N ω))
    (hV : ∀ ω : S, is_normalized_she_boundary (Z ω.1.1) β t ht
      (horizonExpProjection β lam.1 ω.1.2) (V ω))
    (m : ℕ) (y : Fin m → ℝ) :
    TendstoInDistribution
      (fun (N : ℕ+) (ω : S) (j : Fin (m + 1)) =>
        U N ω ((Fin.cons 0 y : Fin (m + 1) → ℝ) j)) atTop
      (fun (ω : S) (j : Fin (m + 1)) =>
        V ω ((Fin.cons 0 y : Fin (m + 1) → ℝ) j)) (fun _ => PS) PS := by
  let : IsProbabilityMeasure μ := hμ.1
  let R := P.prod μ
  have hfst : MeasurePreserving Prod.fst R P := measurePreserving_fst
  have hsnd : MeasurePreserving Prod.snd R μ := measurePreserving_snd
  have hsub : MeasurePreserving Subtype.val (PS : Measure S) R :=
    ⟨measurable_subtype_coe, hPS⟩
  let W' : GreensCDRP.SpaceTimeNoise (Ω × HorizonPath) := fun f ω => W f ω.1
  let B' (N : ℕ+) (r : ℤ) (ω : Ω × HorizonPath) := B N r ω.1
  let Z' : GreensCDRP.NormalizedGreenField (Ω × HorizonPath) := fun ω => Z ω.1
  have hmB' (N : ℕ+) (r : ℤ) : Measurable (B' N r) := (hmB N r).comp measurable_fst
  have hB' (N : ℕ+) (r : ℤ) : PathLaws.IsTwoSidedBrownianReal (B' N r) R :=
    (hB N r).comp_measurePreserving hfst
  have hiB' (N : ℕ+) : iIndepFun (B' N) R :=
    she_invar_indep_comp hfst (B N) (hmB N) (hiB N)
  have mp : Measurable (fun q : ↥GreensCDRP.strictTimeOrderedQuadruples ×
      (Ω × HorizonPath) => (q.1, q.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have hZm' := hZm.comp mp
  have hBm' (N : ℕ+) := (hBm N).comp mp
  have hL2' (p : ↥GreensCDRP.strictTimeOrderedQuadruples) :
      (∀ N : ℕ+, Integrable (fun ω : Ω × HorizonPath =>
        |scaledOcyKernel (fun r => B' N r ω) (sheInvarTemperature β N) N p -
          GreensCDRP.sheGreen (Z' ω) β.1 p| ^ 2) R) ∧
      Tendsto (fun N : ℕ+ => ∫ ω : Ω × HorizonPath,
        |scaledOcyKernel (fun r => B' N r ω) (sheInvarTemperature β N) N p -
          GreensCDRP.sheGreen (Z' ω) β.1 p| ^ 2 ∂ R) atTop (𝓝 0) := by
    refine ⟨fun N => hfst.integrable_comp_of_integrable ((hL2 p).1 N), ?_⟩
    apply (hL2 p).2.congr
    intro N
    have he := integral_map (μ := R) hfst.measurable.aemeasurable
      (hfst.map_eq.symm ▸ ((hL2 p).1 N).aestronglyMeasurable)
    rw [hfst.map_eq] at he
    exact he
  let f (i : Fin k) (ω : Ω × HorizonPath) (x : ℝ) := horizonExpProjection β lam.1 ω.2 x i
  have mh := measurable_horizonExpProjection β lam.1
  have mf (i : Fin k) : Measurable (fun H : HorizonPath => fun x =>
      horizonExpProjection β lam.1 H x i) :=
    Measurable.of_eval fun x => ((measurable_pi_apply i).comp
      (ContinuousMap.measurable_eval x)).comp mh
  have hf (i : Fin k) : Measurable (Function.uncurry (f i)) := by
    have hc : Continuous (fun p : C(ℝ, Fin k → ℝ) × ℝ => p.1 p.2 i) := by fun_prop
    exact hc.measurable.comp ((mh.comp measurable_fst.snd).prodMk measurable_snd)
  have hgrowth (i : Fin k) : boundary_mean_growth R (f i) := by
    obtain ⟨α, hα, hg⟩ := (she_horizon_exponential_data_core β μ hμ k lam).2.1 i
    refine ⟨α, hα, fun x => ⟨hsnd.integrable_comp_of_integrable (hg x).1, ?_⟩⟩
    have he := integral_map (μ := R) hsnd.measurable.aemeasurable
      (hsnd.map_eq.symm ▸ (hg x).1.aestronglyMeasurable)
    rw [hsnd.map_eq] at he
    exact he.symm.trans_le (hg x).2
  have hindN (i : Fin k) (N : ℕ+) : IndepFun (f i) (fun ω p =>
      scaledOcyKernel (fun r => B' N r ω) (sheInvarTemperature β N) N p) R := by
    exact (indepFun_prod (Measurable.of_eval fun p => (hBm N).comp
      (measurable_const.prodMk measurable_id)) (mf i)).symm
  have hindZ (i : Fin k) : IndepFun (f i)
      (fun ω => GreensCDRP.sheGreen (Z' ω) β.1) R := by
    have mz : Measurable (fun ω : Ω => GreensCDRP.sheGreen (Z ω) β.1) := by
      apply ContinuousMap.measurable_iff_eval.mpr
      intro p
      exact hZm.comp (f := fun ω : Ω => (p, ω))
        (measurable_const.prodMk measurable_id)
    exact (indepFun_prod mz (mf i)).symm
  -- BOUNDARY is applied to these lifted witnesses, with zero among the observations.
  obtain ⟨M, A, a, hmA, _, hsa, hpa, hi, hlim, _⟩ :=
    ocy_boundary_tuples_tendsto R W'
      (GreensCDRP.isWhiteNoise_comp_measurePreserving hfst hW) β.1 β.2
      (sheInvarTemperature β) B' hmB' hB' hiB' Z'
      (GreensCDRP.isNormalizedGreenField_prod_fst μ hZ) hZm' hBm' hL2' k f hf
      (fun _ _ _ => Real.exp_pos _) hgrowth hindN hindZ t ht (m + 1) (Fin.cons 0 y : Fin (m + 1) → ℝ)
  let AS (N : ℕ+) (ω : S) := A N ω.1
  let aS (ω : S) := a ω.1
  have hmAS (N : ℕ+) : AEMeasurable (AS N) (PS : Measure S) :=
    (hmA N).comp_quasiMeasurePreserving hsub.quasiMeasurePreserving
  have hiS : ∀ᶠ N in atTop, Integrable
      (fun ω : S => ∑ i, ∑ j, |AS N ω i j - aS ω i j|) (PS : Measure S) :=
    (eventually_ge_atTop M).mono fun N hn =>
      hsub.integrable_comp_of_integrable (hi N hn).2
  have hlimS : Tendsto (fun N => ∫ ω : S,
      ∑ i, ∑ j, |AS N ω i j - aS ω i j| ∂(PS : Measure S)) atTop (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [eventually_ge_atTop M] with N hn
    have he := integral_map (μ := (PS : Measure S)) hsub.measurable.aemeasurable
      (hsub.map_eq.symm ▸ (hi N hn).2.aestronglyMeasurable)
    rw [hsub.map_eq] at he
    exact he
  have hsaS := hsub.quasiMeasurePreserving.ae hsa
  have hpaS := hsub.quasiMeasurePreserving.ae hpa
  have hpos : ∀ᵐ ω ∂(PS : Measure S), ∀ i, 0 < aS ω i 0 := by
    filter_upwards [hsaS] with ω hω i
    exact (hω i 0).2.2.2.2.1
  have hr := she_invar_ratio_tendstoInMeasure (PS : Measure S) AS aS hmAS
    (she_invar_array_tendstoInMeasure (PS : Measure S) AS aS hiS hlimS) hpos
  -- Uniqueness of each guarded value identifies the realized numerator and denominator.
  have hratioA : ∀ᶠ N in atTop, (fun ω : S => fun j i => AS N ω i j / AS N ω i 0)
      =ᵐ[(PS : Measure S)] (fun ω j => U N ω ((Fin.cons 0 y : Fin (m + 1) → ℝ) j)) := by
    filter_upwards [eventually_ge_atTop M, eventually_ge_atTop N₀] with N hN hn
    filter_upwards [hpaS] with ω hω
    obtain ⟨D, hD, _, hUD⟩ := hU ω N hn
    have he (i : Fin k) (j : Fin (m + 1)) : AS N ω i j = D ((Fin.cons 0 y : Fin (m + 1) → ℝ) j) i :=
      (hω N hN i j).2.trans (hD i ((Fin.cons 0 y : Fin (m + 1) → ℝ) j)).2.symm
    funext j i
    rw [he i j, he i 0, Fin.cons_zero, hUD]
  have hratioa : (fun ω : S => fun j i => aS ω i j / aS ω i 0)
      =ᵐ[(PS : Measure S)] (fun ω j => V ω ((Fin.cons 0 y : Fin (m + 1) → ℝ) j)) := by
    filter_upwards [hsaS] with ω hω
    obtain ⟨D, hD, _, hVD⟩ := hV ω
    have he (i : Fin k) (j : Fin (m + 1)) : aS ω i j = D ((Fin.cons 0 y : Fin (m + 1) → ℝ) j) i :=
      (hω i j).2.2.2.2.2.1.trans (hD i ((Fin.cons 0 y : Fin (m + 1) → ℝ) j)).2.2.2.2.2.1.symm
    funext j i
    rw [he i j, he i 0, Fin.cons_zero, hVD]
  exact (TendstoInMeasure.congr' hratioA hratioa hr).tendstoInDistribution
    (fun N => (Measurable.of_eval fun j =>
      (ContinuousMap.measurable_eval ((Fin.cons 0 y : Fin (m + 1) → ℝ) j)).comp (hmU N)).aemeasurable)

end KPZHorizon

end
