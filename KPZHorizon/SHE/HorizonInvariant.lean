module

public import KPZHorizon.SHE.InvariancePathLaw
public import KPZHorizon.SHE.NormalizedBoundaryReadout
public import GreensCDRP.Chaos.Provider.RnFieldAeEq

/-! The SHE invariant law on the original probability space, H `thm:SHEinvar`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open PathLaws.Queues

namespace KPZHorizon

local instance : LocallyCompactSpace ↥GreensCDRP.strictTimeOrderedQuadruples :=
  (isOpen_lt (continuous_fst : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.1))
    continuous_snd.snd.fst).locallyCompactSpace

private theorem measurable_she_green {Ω : Type*} [MeasurableSpace Ω]
    (Z : GreensCDRP.NormalizedGreenField Ω) (hZ : Measurable Z) (β : ℝ) :
    Measurable (fun ω => GreensCDRP.sheGreen (Z ω) β) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro p
  change Measurable (fun ω => GreensCDRP.heat (p.1.2.2.1 - p.1.1)
    (p.1.2.2.2 - p.1.2.1) * Z ω (⟨p.1, (show p.1.1 < p.1.2.2.1 from p.2).le⟩, β))
  exact measurable_const.mul ((ContinuousMap.measurable_eval _).comp hZ)

/-- H `thm:SHEinvar`, `873`, KH-E53–54: the given independent horizon and
Green field have the invariant normalized SHE law on a full subtype of the
original probability space. -/
theorem she_horizon_invariant_impl {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β : PositiveTemperature)
    (μ : Measure HorizonPath) (hμ : is_kpz_horizon_law β μ)
    (H : Ω → HorizonPath) (hH : Measurable H) (hHlaw : Measure.map H P = μ)
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (hHZ : IndepFun H (fun ω => GreensCDRP.sheGreen (Z ω) β.1) P)
    (t : ℝ) (ht : 0 < t) (k : ℕ) (lam : OrderedDrifts k) :
    ∃ S : Set Ω, MeasurableSet S ∧ P S = 1 ∧
      ∃ PS : Measure S, IsProbabilityMeasure PS ∧ Measure.map Subtype.val PS = P ∧
        ∃ U : S → C(ℝ, Fin k → ℝ), Measurable U ∧
          (∀ ω : S, is_normalized_she_boundary (Z ω.1) β t ht
            (horizonExpProjection β lam.1 (H ω.1)) (U ω)) ∧
          IdentDistrib U (horizonExpProjection β lam.1) PS μ := by
  let : IsProbabilityMeasure μ := hμ.1
  let e := horizonExpProjection β lam.1
  have me : Measurable e := measurable_horizonExpProjection β lam.1
  -- Brownian growth supplies all coordinates of the given initial data at once.
  have hdata := (show MeasurePreserving H P μ from ⟨hH, hHlaw⟩).quasiMeasurePreserving.ae
    (she_horizon_exponential_data_core β μ hμ k lam).2.2
  obtain ⟨S, mS, hS, U, mU, hU, _, _, _, hUeval⟩ :=
    exists_normalized_she_boundary_readout P W hW Z hZ (e ∘ H)
      (me.comp hH) hdata β t ht
  obtain ⟨PS, hPS, hPSmap⟩ := supported_subtype_law P S mS (ae_iff.mpr hS)
  let : IsProbabilityMeasure PS := hPS
  -- The accepted independent coupling has the invariant continuous limit law.
  obtain ⟨_, _, _, _, Z₀, hZ₀, hc⟩ :=
    exists_she_invar_boundary_coupling_impl P W hW β μ hμ
  obtain ⟨_, T, _, _, PT, hPTmap, _, V, _, mV, _, hV, _, _, hVlaw, _⟩ :=
    hc t ht k lam
  -- Continuous Green fields driven by the same white noise agree on one event.
  let g := fun ω => GreensCDRP.sheGreen (Z ω) β.1
  let g₀ := fun ω => GreensCDRP.sheGreen (Z₀ ω) β.1
  have mg : Measurable g := measurable_she_green Z hZ.1 β.1
  have mg₀ : Measurable g₀ := measurable_she_green Z₀ hZ₀.1 β.1
  have hgg : g =ᵐ[P] g₀ := by
    filter_upwards [GreensCDRP.Provider.isNormalizedGreenField_ae_eq_of_same_noise
      Ω P W hW Z Z₀ hZ hZ₀] with ω hω
    exact congrArg (fun z => GreensCDRP.sheGreen z β.1) hω
  -- Independence identifies the joint law of the Green kernel and initial path.
  have mf : Measurable (e ∘ H) := me.comp hH
  have hflaw : P.map (e ∘ H) = μ.map e := by
    rw [← Measure.map_map me hH, hHlaw]
  have hind : IndepFun g (e ∘ H) P := hHZ.symm.comp measurable_id me
  have hpair : IdentDistrib (fun ω => (g ω, e (H ω)))
      (fun ω : Ω × HorizonPath => (g₀ ω.1, e ω.2)) P (P.prod μ) := by
    refine ⟨(mg.prodMk mf).aemeasurable,
      ((mg₀.comp measurable_fst).prodMk (me.comp measurable_snd)).aemeasurable, ?_⟩
    calc
      P.map (fun ω => (g ω, e (H ω))) = (P.map g).prod (P.map (e ∘ H)) :=
        hind.map_prod_eq_prod_map_map mg.aemeasurable mf.aemeasurable
      _ = (P.map g₀).prod (μ.map e) := by rw [Measure.map_congr hgg, hflaw]
      _ = (P.prod μ).map (fun ω => (g₀ ω.1, e ω.2)) :=
        Measure.map_prod_map P μ mg₀ me
  -- Passing to the full subtypes preserves this joint input law exactly.
  have hpairS : IdentDistrib (fun ω : S => (g ω.1, e (H ω.1)))
      (fun ω : T => (g₀ ω.1.1, e ω.1.2)) PS (PT : Measure T) := by
    have mp : Measurable (fun ω => (g ω, e (H ω))) := mg.prodMk mf
    have mq : Measurable (fun ω : Ω × HorizonPath => (g₀ ω.1, e ω.2)) :=
      (mg₀.comp measurable_fst).prodMk (me.comp measurable_snd)
    refine ⟨(mp.comp measurable_subtype_coe).aemeasurable,
      (mq.comp measurable_subtype_coe).aemeasurable, ?_⟩
    change PS.map ((fun ω => (g ω, e (H ω))) ∘ Subtype.val) =
      (PT : Measure T).map ((fun ω : Ω × HorizonPath => (g₀ ω.1, e ω.2)) ∘ Subtype.val)
    rw [← Measure.map_map mp measurable_subtype_coe,
      ← Measure.map_map mq measurable_subtype_coe, hPSmap, hPTmap]
    exact hpair.map_eq
  -- The literal normalized integrals identify every finite evaluation law.
  have hfin (n : ℕ) (y : Fin n → ℝ) :
      IdentDistrib (fun ω j => U ω (y j)) (fun ω j => V ω (y j)) PS (PT : Measure T) := by
    have mr : Measurable (fun p : C(↥GreensCDRP.strictTimeOrderedQuadruples, ℝ) ×
        C(ℝ, Fin k → ℝ) => fun j i => normalizedSheFiniteEvaluation t ht y p i j) :=
      Measurable.of_eval fun j => Measurable.of_eval fun i =>
        (measurable_pi_apply j).comp ((measurable_pi_apply i).comp
          (measurable_normalizedSheFiniteEvaluation t ht y))
    have hr := hpairS.comp mr
    have hu (ω : S) : (fun j => U ω (y j)) =
        (fun j i => normalizedSheFiniteEvaluation t ht y (g ω.1, e (H ω.1)) i j) := by
      funext j i
      exact congrFun (congrFun (hUeval n y ω) i) j
    have hv (ω : T) : (fun j => V ω (y j)) =
        (fun j i => normalizedSheFiniteEvaluation t ht y (g₀ ω.1.1, e ω.1.2) i j) := by
      funext j i
      exact (normalized_she_boundary_integral_formula (Z₀ ω.1.1) β t ht
        (e ω.1.2) (V ω) (hV ω)).2.2 (y j) i
    convert hr using 1
    · exact funext hu
    · exact funext hv
  -- Continuous paths are determined in law by their finite evaluations.
  have hUV := PathLaws.identDistrib_continuous_of_fin_eval mU.aemeasurable
    mV.aemeasurable hfin
  exact ⟨S, mS, (mem_ae_iff_prob_eq_one mS).mp (ae_iff.mpr hS), PS, hPS,
    hPSmap, U, mU, hU, hUV.trans hVlaw⟩

end KPZHorizon

end
