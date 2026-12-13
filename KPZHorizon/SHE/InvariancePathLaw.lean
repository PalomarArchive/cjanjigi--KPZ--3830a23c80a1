module

public import KPZHorizon.SHE.InvarianceRatioLimit
public import PathLaws.Measure.FiniteEvaluationExt

/-! Identification of the continuous limiting path law in H `872`–`873`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology PathLaws.Queues

namespace KPZHorizon

/-- H `872`–`873`, KH-E54: constant late path laws and the finite evaluation
limit identify the continuous SHE law and give convergence of the entire paths. -/
theorem she_invar_identDistrib_of_fin_limit {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (k : ℕ) (lam : OrderedDrifts k) (N₀ : ℕ+)
    (U : ℕ+ → Ω → C(ℝ, Fin k → ℝ)) (V : Ω → C(ℝ, Fin k → ℝ))
    (hmU : ∀ N, Measurable (U N)) (hmV : Measurable V)
    (hlaw : ∀ N, N₀ ≤ N → IdentDistrib (U N) (horizonExpProjection β lam.1) P μ)
    (hfin : ∀ (m : ℕ) (y : Fin m → ℝ),
      TendstoInDistribution
        (fun (N : ℕ+) ω (j : Fin (m + 1)) => U N ω ((Fin.cons 0 y : Fin (m + 1) → ℝ) j)) atTop
        (fun ω (j : Fin (m + 1)) => V ω ((Fin.cons 0 y : Fin (m + 1) → ℝ) j)) (fun _ => P) P) :
    IdentDistrib V (horizonExpProjection β lam.1) P μ ∧
      TendstoInDistribution U atTop V (fun _ => P) P := by
  let : IsProbabilityMeasure μ := hμ.1
  have mh := measurable_horizonExpProjection β lam.1
  -- Compare the constant prelimit evaluation law with the integral ratio limit.
  have hVF (m : ℕ) (y : Fin m → ℝ) : IdentDistrib
      (fun ω j => V ω (y j)) (fun H j => horizonExpProjection β lam.1 H (y j)) P μ := by
    let ev : C(ℝ, Fin k → ℝ) → Fin (m + 1) → Fin k → ℝ :=
      fun p j => p ((Fin.cons 0 y : Fin (m + 1) → ℝ) j)
    have mev : Measurable ev := Measurable.of_eval fun j =>
      ContinuousMap.measurable_eval ((Fin.cons 0 y : Fin (m + 1) → ℝ) j)
    have hc : TendstoInDistribution (fun N => ev ∘ U N) atTop
        (ev ∘ horizonExpProjection β lam.1) (fun _ => P) μ := by
      refine ⟨fun N => (mev.comp (hmU N)).aemeasurable,
        (mev.comp mh).aemeasurable, ?_⟩
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop N₀] with N hN
      apply Subtype.ext
      exact ((hlaw N hN).comp mev).map_eq.symm
    have heq := tendstoInDistribution_unique (fun N => ev ∘ U N) (hfin m y) hc
    have hid : IdentDistrib (ev ∘ V) (ev ∘ horizonExpProjection β lam.1) P μ :=
      ⟨(mev.comp hmV).aemeasurable, (mev.comp mh).aemeasurable, heq⟩
    have hr := hid.comp (Measurable.of_eval fun j : Fin m => measurable_pi_apply j.succ)
    simpa only [Function.comp_def, ev, Fin.cons_succ] using hr
  -- Continuity of the realizations allows finite evaluations to determine their law.
  have hVlaw := PathLaws.identDistrib_continuous_of_fin_eval hmV.aemeasurable
    mh.aemeasurable hVF
  refine ⟨hVlaw, ⟨fun N => (hmU N).aemeasurable, hmV.aemeasurable, ?_⟩⟩
  -- The entire pushforward measure is eventually the limiting pushforward measure.
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop N₀] with N hN
  apply Subtype.ext
  exact hVlaw.map_eq.trans ((hlaw N hN).map_eq.symm)

/-- H `872`–`873`, KH-E53–54: the original white-noise coupling supports
continuous normalized boundary paths, their finite evaluation limit, and the
invariant full path law without changing its Brownian or Green witnesses. -/
theorem exists_she_invar_boundary_coupling_impl {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : GreensCDRP.SpaceTimeNoise Ω)
    (hW : GreensCDRP.IsWhiteNoise P W) (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ) :
    ∃ B : ℕ+ → ℤ → Ω → C(ℝ, ℝ),
      (∀ (N : ℕ+) (r : ℤ), Measurable (B N r)) ∧
      (∀ (N : ℕ+) (r : ℤ), PathLaws.IsTwoSidedBrownianReal (B N r) P) ∧
      (∀ N : ℕ+, iIndepFun (B N) P) ∧
    ∃ Z : GreensCDRP.NormalizedGreenField Ω,
      GreensCDRP.IsNormalizedGreenField P W Z ∧
      ∀ (t : ℝ) (ht : 0 < t) (k : ℕ) (lam : OrderedDrifts k),
      ∃ N₀ : ℕ+, ∃ S : Set (Ω × HorizonPath),
        MeasurableSet S ∧ (P.prod μ) S = 1 ∧
      ∃ PS : ProbabilityMeasure S,
        Measure.map Subtype.val (PS : Measure S) = P.prod μ ∧
      ∃ U : ℕ+ → S → C(ℝ, Fin k → ℝ), ∃ V : S → C(ℝ, Fin k → ℝ),
        (∀ N : ℕ+, Measurable (U N)) ∧ Measurable V ∧
        (∀ (ω : S) (N : ℕ+), N₀ ≤ N →
          is_normalized_scaled_ocy_boundary (fun r => B N r ω.1.1)
            (sheInvarTemperature β N) N t ht
            (horizonExpProjection β lam.1 ω.1.2) (U N ω)) ∧
        (∀ ω : S, is_normalized_she_boundary (Z ω.1.1) β t ht
          (horizonExpProjection β lam.1 ω.1.2) (V ω)) ∧
        (∀ N : ℕ+, N₀ ≤ N →
          IdentDistrib (U N) (horizonExpProjection β lam.1) PS μ) ∧
        (∀ (m : ℕ) (y : Fin m → ℝ),
          TendstoInDistribution
            (fun (N : ℕ+) (ω : S) (j : Fin (m + 1)) =>
              U N ω ((Fin.cons 0 y : Fin (m + 1) → ℝ) j)) atTop
            (fun (ω : S) (j : Fin (m + 1)) =>
              V ω ((Fin.cons 0 y : Fin (m + 1) → ℝ) j)) (fun _ => PS) PS) ∧
        IdentDistrib V (horizonExpProjection β lam.1) PS μ ∧
        TendstoInDistribution U atTop V (fun _ => PS) PS := by
  -- Choose the rows and Green field once, on the original noise space.
  obtain ⟨B, hmB, hB, hiB, Z, hZ, hZm, hBm, hL2⟩ :=
    exists_she_invar_base_coupling P W hW β
  refine ⟨B, hmB, hB, hiB, Z, hZ, ?_⟩
  intro t ht k lam
  obtain ⟨N₀, S, mS, hS, PS, hPS, U, V, hmU, hmV, hU, hV, hlaw⟩ :=
    exists_she_invar_continuous_realizations P W hW β μ hμ B hmB hB hiB Z hZ t ht k lam
  have hfin := she_invar_product_ratios_tendsto P W hW β μ hμ B hmB hB hiB Z hZ
    hZm hBm hL2 t ht k lam N₀ S PS hPS U V hmU hU hV
  have hpaths := she_invar_identDistrib_of_fin_limit (PS : Measure S) β μ hμ k lam N₀
    U V hmU hmV hlaw hfin
  exact ⟨N₀, S, mS, hS, PS, hPS, U, V, hmU, hmV, hU, hV, hlaw, hfin, hpaths⟩

end KPZHorizon

end
