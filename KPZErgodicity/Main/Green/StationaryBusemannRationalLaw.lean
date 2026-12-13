module

public import KPZErgodicity.Main.GreenReconstruction.BusemannBrownianSlopeExtension
public import HermiteSobolev.Measure.CompletedEvents
public import KPZErgodicity.Main.Busemann.BrownianRestartProofs
public import KPZErgodicity.Main.Green.StationaryRationalRatio

@[expose] public section

namespace KPZErgodicity

open MeasureTheory Filter ProbabilityTheory
open scoped Topology

/-- Continuity of the cocycle extends rational-time spatial laws to real times;
compare `signed_spatial_law_of_rational`. -/
theorem stationary_spatial_law_of_rational_times
    (P : Measure HermiteSobolev.HDual) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P W Z B)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hrat : ∀ (t lam : ℚ),
      @IdentDistrib HermiteSobolev.HDual C(ℝ, ℝ) C(ℝ × ℝ, ℝ)
        (HermiteSobolev.completedSigma P) inferInstance inferInstance
        (fun ω => signedSpatialIncrements (B ω) (lam : ℝ) .minus (t : ℝ))
        (fun f => brownianSpatialIncrements f (lam : ℝ))
        (HermiteSobolev.completedMeasure P) BM)
    (t : ℝ) (lam : ℚ) :
    @IdentDistrib HermiteSobolev.HDual C(ℝ, ℝ) C(ℝ × ℝ, ℝ)
      (HermiteSobolev.completedSigma P) inferInstance inferInstance
      (fun ω => signedSpatialIncrements (B ω) (lam : ℝ) .minus t)
      (fun f => brownianSpatialIncrements f (lam : ℝ))
      (HermiteSobolev.completedMeasure P) BM := by
  let : MeasurableSpace HermiteSobolev.HDual := HermiteSobolev.completedSigma P
  let : IsProbabilityMeasure (HermiteSobolev.completedMeasure P) :=
    ⟨measure_univ (μ := P)⟩
  -- The cocycle readout is a measurable continuous path.
  have hpath : Measurable (fun ω => signedSpatialIncrements (B ω) (lam : ℝ) .minus t) := by
    have hev : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
        (fun b : SignedCocycle => b (lam : ℝ) .minus) :=
      Measurable.of_comap_le (le_iSup_of_le (lam : ℝ) (le_iSup_of_le .minus le_rfl))
    let Q : C(ℝ × ℝ, (ℝ × ℝ) × (ℝ × ℝ)) :=
      ⟨fun p => ((t, p.1), (t, p.2)), by fun_prop⟩
    exact (ContinuousMap.continuous_precomp Q).measurable.comp (hev.comp hB.1)
  have hbrown : AEMeasurable (fun f => brownianSpatialIncrements f (lam : ℝ)) BM := by
    apply PathLaws.aemeasurable_continuousMap_of_eval
    intro p
    change AEMeasurable (fun f : C(ℝ, ℝ) => f p.2 - f p.1 + (lam : ℝ) * (p.2 - p.1)) BM
    exact (((ContinuousMap.measurable_eval p.2).sub (ContinuousMap.measurable_eval p.1)).add measurable_const).aemeasurable
  obtain ⟨u, _, _, hu⟩ := Real.exists_seq_rat_strictMono_tendsto t
  -- At each finite collection of points, endpoint continuity gives convergence.
  apply PathLaws.identDistrib_continuous_of_fin_eval hpath.aemeasurable hbrown
  intro n x
  let X : ℕ → HermiteSobolev.HDual → (Fin n → ℝ) :=
    fun k ω i => signedSpatialIncrements (B ω) (lam : ℝ) .minus (u k : ℝ) (x i)
  let Y : C(ℝ, ℝ) → (Fin n → ℝ) :=
    fun f i => brownianSpatialIncrements f (lam : ℝ) (x i)
  let Xlim : HermiteSobolev.HDual → (Fin n → ℝ) :=
    fun ω i => signedSpatialIncrements (B ω) (lam : ℝ) .minus t (x i)
  have heval : Measurable (fun f : C(ℝ × ℝ, ℝ) => fun i => f (x i)) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval (x i)
  have hlaw (k : ℕ) : IdentDistrib (X k) Y (HermiteSobolev.completedMeasure P) BM :=
    (hrat (u k) lam).comp heval
  have hx : AEMeasurable Xlim (HermiteSobolev.completedMeasure P) :=
    heval.comp_aemeasurable hpath.aemeasurable
  have hy : AEMeasurable Y BM := heval.comp_aemeasurable hbrown
  have hcx : ∀ᵐ ω ∂HermiteSobolev.completedMeasure P,
      Tendsto (fun k => X k ω) atTop (𝓝 (Xlim ω)) := by
    filter_upwards with ω
    apply tendsto_pi_nhds.mpr
    intro i
    exact ((B ω (lam : ℝ) .minus).continuous.continuousAt.tendsto).comp
      ((hu.prodMk_nhds tendsto_const_nhds).prodMk_nhds (hu.prodMk_nhds tendsto_const_nhds))
  have hdx := tendstoInDistribution_of_ae_tendsto (fun k => (hlaw k).aemeasurable_fst) hx hcx
  -- The approximating finite laws are constant, so their weak limit is Y's law.
  have hdy : TendstoInDistribution X atTop Y
      (fun _ => HermiteSobolev.completedMeasure P) BM := by
    refine ⟨fun k => (hlaw k).aemeasurable_fst, hy, ?_⟩
    have heq : (fun k => (⟨(HermiteSobolev.completedMeasure P).map (X k),
        inferInstance⟩ : ProbabilityMeasure (Fin n → ℝ))) =
        (fun _ => (⟨BM.map Y, inferInstance⟩ : ProbabilityMeasure (Fin n → ℝ))) := by
      funext k
      exact Subtype.ext (hlaw k).map_eq
    rw [heq]
    exact tendsto_const_nhds
  exact ⟨hx, hy, tendstoInDistribution_unique X hdx hdy⟩

/-- A measure-preserving map also preserves the completed measures; compare
`MeasurePreserving.completion_self`. -/
theorem measure_preserving_completion
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} {f : Ω → E}
    (hf : MeasurePreserving f P Q) :
    @MeasurePreserving (NullMeasurableSpace Ω P) (NullMeasurableSpace E Q)
      _ _ f P.completion Q.completion := by
  -- Null-measurable sets pull back along a measure-preserving map.
  have hm : @Measurable (NullMeasurableSpace Ω P) (NullMeasurableSpace E Q) _ _ f := by
    intro s hs
    change @NullMeasurableSet E mE s Q at hs
    change @NullMeasurableSet Ω mΩ (f ⁻¹' s) P
    exact hs.preimage hf.quasiMeasurePreserving
  refine ⟨hm, ?_⟩
  -- Completion does not change the measure of either set.
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hm hs]
  change P (f ⁻¹' s) = Q s
  exact hf.measure_preimage hs

/-- Completion preserves the pushforward of an almost-everywhere measurable map,
using `HermiteSobolev.map_completion_of_measurable`. -/
theorem map_completion_of_aemeasurable
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    (P : Measure Ω) {f : Ω → E} (hf : AEMeasurable f P) :
    @Measure.map Ω E (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P))
      mE f P.completion = @Measure.map Ω E mΩ mE f P := by
  -- Replace the map by its measurable representative on both measures.
  have he : f =ᵐ[P.completion] hf.mk f := by
    rw [Measure.ae_completion]
    exact hf.ae_eq_mk
  calc
    _ = @Measure.map Ω E (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P))
        mE (hf.mk f) P.completion := Measure.map_congr he
    _ = @Measure.map Ω E mΩ mE (hf.mk f) P :=
      HermiteSobolev.map_completion_of_measurable P hf.measurable_mk
    _ = _ := (Measure.map_congr hf.ae_eq_mk).symm


/-- Completing the source preserves identical laws from
`finite_start_spatial_brownian_law_provider`. -/
theorem identDistrib_completion_source
    {Ω E : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    (P : Measure Ω) {f g : Ω → E} (h : IdentDistrib f g P P) :
    @IdentDistrib (NullMeasurableSpace Ω P) (NullMeasurableSpace Ω P) E
      _ _ mE f g P.completion P.completion := by
  -- Almost-everywhere measurable maps become measurable on the completion.
  refine ⟨h.aemeasurable_fst.nullMeasurable.measurable'.aemeasurable,
    h.aemeasurable_snd.nullMeasurable.measurable'.aemeasurable, ?_⟩
  -- Each completed pushforward agrees with the original one.
  calc
    _ = @Measure.map Ω E mΩ mE f P := map_completion_of_aemeasurable P h.aemeasurable_fst
    _ = @Measure.map Ω E mΩ mE g P := h.map_eq
    _ = _ := (map_completion_of_aemeasurable P h.aemeasurable_snd).symm

/-- The accepted `finite_start_spatial_brownian_law_provider` retains its
Brownian reference law on the completion of the product noise space. -/
theorem finite_start_spatial_law_completed_product
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : GreensCDRP.SpaceTimeNoise Ω) (hW : GreensCDRP.IsWhiteNoise P W)
    (Z : GreensCDRP.NormalizedGreenField Ω)
    (hZ : GreensCDRP.IsNormalizedGreenField P W Z)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (lam S T : ℝ) (hst : S ≤ T)
    (U : BrownianStartSample Ω → BrownianStartSolution)
    (hU : ∀ᵐ p ∂P.prod BM, is_brownian_start_solution (Z p.1) p.2 lam S (U p)) :
    @IdentDistrib (NullMeasurableSpace (BrownianStartSample Ω) (P.prod BM))
      C(ℝ, ℝ) C(ℝ × ℝ, ℝ) _ _ _
      (fun p => finiteStartSpatialIncrements S T hst (U p))
      (fun f => brownianSpatialIncrements f lam) (P.prod BM).completion BM := by
  -- Complete the accepted finite-start identity on its original product space.
  have hlaw := identDistrib_completion_source (P.prod BM)
    (finite_start_spatial_brownian_law_provider P W hW Z hZ BM hBM lam S T hst U hU)
  have hm : Measurable (fun f : C(ℝ, ℝ) => brownianSpatialIncrements f lam) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro p
    change Measurable (fun f : C(ℝ, ℝ) => f p.2 - f p.1 + lam * (p.2 - p.1))
    exact ((ContinuousMap.measurable_eval p.2).sub
      (ContinuousMap.measurable_eval p.1)).add measurable_const
  -- The reference readout depends only on the Brownian marginal; completion
  -- preserves its pushforward before the ordinary product marginal is taken.
  refine ⟨hlaw.aemeasurable_fst, hm.aemeasurable, hlaw.map_eq.trans ?_⟩
  calc
    _ = (P.prod BM).map (fun p : BrownianStartSample Ω =>
        brownianSpatialIncrements p.2 lam) :=
      map_completion_of_aemeasurable (P.prod BM) (hm.comp measurable_snd).aemeasurable
    _ = BM.map (fun f => brownianSpatialIncrements f lam) := by
      change (P.prod BM).map ((fun f => brownianSpatialIncrements f lam) ∘ Prod.snd) = _
      rw [← Measure.map_map hm measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul]

/-- Transfer a law on the completed product through its first marginal, using
`measure_preserving_completion`. -/
theorem identDistrib_of_completed_product_fst
    {Ω E F : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace F]
    (P : Measure Ω) (Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (G : Ω → F) (H : E → F)
    (hG : @Measurable (NullMeasurableSpace Ω P) F _ _ G)
    (h : @IdentDistrib (NullMeasurableSpace (Ω × E) (P.prod Q)) E F _ _ _
      (fun p => G p.1) H (P.prod Q).completion Q) :
    @IdentDistrib (NullMeasurableSpace Ω P) E F _ _ _ G H P.completion Q := by
  -- Complete the first projection of the original product.
  have hf : @MeasurePreserving (NullMeasurableSpace (Ω × E) (P.prod Q))
      (NullMeasurableSpace Ω P) _ _ Prod.fst (P.prod Q).completion P.completion :=
    KPZErgodicity.measure_preserving_completion (measurePreserving_fst (μ := P) (ν := Q))
  -- The first marginal identifies the completed pushforwards.
  refine ⟨hG.aemeasurable, h.aemeasurable_snd, ?_⟩
  calc
    _ = @Measure.map (NullMeasurableSpace (Ω × E) (P.prod Q)) F _ _ (G ∘ Prod.fst) (P.prod Q).completion := by
      exact (congrArg (fun m : Measure (NullMeasurableSpace Ω P) => @Measure.map (NullMeasurableSpace Ω P) F _ _ G m) hf.map_eq).symm.trans (Measure.map_map hG hf.measurable)
    _ = _ := h.map_eq

/-- The second projection retains its original marginal after completion, by
`map_completion_of_aemeasurable`. -/
theorem measure_preserving_completed_product_snd
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    @MeasurePreserving (NullMeasurableSpace (Ω × E) (P.prod Q)) E _ _
      Prod.snd (P.prod Q).completion Q := by
  -- Original measurability extends to the completed source.
  have hm : @Measurable (NullMeasurableSpace (Ω × E) (P.prod Q)) E _ _ Prod.snd :=
    (measurable_snd : Measurable (Prod.snd : Ω × E → E)).nullMeasurable.measurable'
  refine ⟨hm, ?_⟩
  -- The completed pushforward is the original second marginal.
  calc
    _ = @Measure.map (Ω × E) E _ _ Prod.snd (P.prod Q) :=
      KPZErgodicity.map_completion_of_aemeasurable (P.prod Q) measurable_snd.aemeasurable
    _ = _ := by rw [Measure.map_snd_prod, measure_univ, one_smul]

/-- The constant-law case of the finite-vector limit argument in
`signed_spatial_law_of_rational`, using `tendstoInDistribution_unique`. -/
theorem identDistrib_of_ae_tendsto_constant_law
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {n : ℕ} {X : ℕ → Ω → (Fin n → ℝ)} {L : Ω → (Fin n → ℝ)}
    {Y : Ω' → (Fin n → ℝ)}
    (hlaw : ∀ k, IdentDistrib (X k) Y P Q) (hL : AEMeasurable L P)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun k => X k ω) atTop (𝓝 (L ω))) :
    IdentDistrib L Y P Q := by
  -- Almost sure finite-vector convergence supplies one weak limit.
  have hx := tendstoInDistribution_of_ae_tendsto
    (fun k => (hlaw k).aemeasurable_fst) hL hlim
  have hY := (hlaw 0).aemeasurable_snd
  -- All approximating pushforwards equal the same reference probability law.
  have hy : TendstoInDistribution X atTop Y (fun _ => P) Q := by
    refine ⟨fun k => (hlaw k).aemeasurable_fst, hY, ?_⟩
    have heq : (fun k => (⟨P.map (X k), inferInstance⟩ : ProbabilityMeasure (Fin n → ℝ))) =
        (fun _ : ℕ => (⟨Q.map Y, inferInstance⟩ : ProbabilityMeasure (Fin n → ℝ))) := by
      funext k
      exact Subtype.ext (hlaw k).map_eq
    rw [heq]
    exact tendsto_const_nhds
  -- Uniqueness identifies the almost sure limit with the reference law.
  exact ⟨hL, hY, tendstoInDistribution_unique X hx hy⟩

/-- A positive exponential ratio limit yields the corresponding logarithmic
increment limit, as required by `exists_stationary_rational_ratio_subsequence`. -/
theorem log_increment_tendsto_of_ratio
    (a b : ℕ → ℝ) (c : ℝ)
    (h : Tendsto (fun k => a k / b k) atTop (𝓝 (Real.exp c))) :
    Tendsto (fun k => Real.log (a k) - Real.log (b k)) atTop (𝓝 c) := by
  -- The limiting ratio is nonzero, so both factors are eventually nonzero.
  have hn : ∀ᶠ k in atTop, a k / b k ≠ 0 :=
    h.eventually (isOpen_ne.mem_nhds (Real.exp_ne_zero c))
  have hl := (Real.continuousAt_log (Real.exp_ne_zero c)).tendsto.comp h
  rw [Real.log_exp] at hl
  -- Rewrite the logarithm of the ratio on that eventual set.
  apply hl.congr'
  filter_upwards [hn] with k hk
  have ha : a k ≠ 0 := by
    intro hz
    apply hk
    simp only [hz, zero_div]
  have hb : b k ≠ 0 := by
    intro hz
    apply hk
    simp only [hz, div_zero]
  exact Real.log_div ha hb

/-- The same field and subsequence from
`exists_stationary_rational_ratio_subsequence` have almost surely convergent
finite vectors of logarithmic spatial increments at rational observations.
The initially inadmissible cuts use the Brownian reference path. -/
theorem exists_stationary_rational_log_increment_subsequence
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0) :
    ∃ (V : BrownianStartFamily HermiteSobolev.HDual) (u : ℕ → ℕ),
      (∀ S lam : ℝ, ∀ᵐ p ∂P.1.prod BM,
        is_brownian_start_solution (Z p.1) p.2 lam S (V (S, lam) p)) ∧
      StrictMono u ∧
      ∀ (t lam : ℚ) (n : ℕ) (x : Fin n → ℚ × ℚ), ∀ᵐ p ∂P.1.prod BM,
        Tendsto (fun k i =>
          (if h : -(u k : ℝ) < (t : ℝ) then
            finiteStartSpatialIncrements (-(u k : ℝ)) (t : ℝ) h.le
              (V (-(u k : ℝ), (lam : ℝ)) p)
          else brownianSpatialIncrements p.2 (lam : ℝ))
            ((x i).1, (x i).2)) atTop
          (𝓝 (fun i => signedSpatialIncrements (B p.1) (lam : ℝ) .minus
            (t : ℝ) ((x i).1, (x i).2))) := by
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  -- Keep the simultaneous ratio field and deterministic subsequence unchanged.
  obtain ⟨V, u, E, _, hV, hu, hEm, hE, _, hratio⟩ :=
    exists_stationary_rational_ratio_subsequence ι U R P W hW hrecall Z hZ B hB BM hBM
  refine ⟨V, u, hV, hu, ?_⟩
  intro t lam n x
  have hcut : ∀ᶠ k in atTop, -(u k : ℝ) < (t : ℝ) := by
    have ht := (tendsto_natCast_atTop_atTop.comp hu.tendsto_atTop).eventually
      (eventually_gt_atTop (-(t : ℝ)))
    filter_upwards [ht] with k hk
    change -(t : ℝ) < (u k : ℝ) at hk
    linarith only [hk]
  have hmem : ∀ᵐ p ∂P.1.prod BM, p ∈ E := by
    rw [ae_iff]
    change P.1.prod BM Eᶜ = 0
    rw [measure_compl hEm (measure_ne_top _ _), hE, measure_univ, tsub_self]
  -- On the common event, apply continuity of log to each exponential ratio limit.
  filter_upwards [hmem] with p hp
  apply tendsto_pi_nhds.mpr
  intro i
  let a : ℕ → ℝ := fun k => if h : -(u k : ℝ) < (t : ℝ) then
    brownianStartValue (-(u k : ℝ)) (V (-(u k : ℝ), (lam : ℝ)) p)
      (t : ℝ) h.le ((x i).2 : ℝ) else 0
  let b : ℕ → ℝ := fun k => if h : -(u k : ℝ) < (t : ℝ) then
    brownianStartValue (-(u k : ℝ)) (V (-(u k : ℝ), (lam : ℝ)) p)
      (t : ℝ) h.le ((x i).1 : ℝ) else 0
  have hab : Tendsto (fun k => a k / b k) atTop
      (𝓝 (Real.exp (B p.1 (lam : ℝ) .minus
        (((t : ℝ), ((x i).1 : ℝ)), ((t : ℝ), ((x i).2 : ℝ)))))) := by
    apply (hratio p hp lam t (x i).1 (x i).2).congr'
    filter_upwards [hcut] with k hk
    simp only [a, b, dite_eq_left hk]
  have hlog := log_increment_tendsto_of_ratio a b _ hab
  -- Eventually every cut is admissible, so the totalization has no effect.
  apply hlog.congr'
  filter_upwards [hcut] with k hk
  simp only [a, b, dite_eq_left hk]
  rfl

/-- Dense finite evaluations determine continuous-path laws by
`PathLaws.eq_of_finset_eval_map_eq_on_dense`. -/
theorem identDistrib_continuous_of_dense_fin_eval
    {Ω Ω' I S : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [TopologicalSpace I] [LocallyCompactSpace I] [SecondCountableTopology I]
    [MetricSpace S] [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [BorelSpace S]
    {P : Measure Ω} {Q : Measure Ω'} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    {U : Ω → C(I, S)} {V : Ω' → C(I, S)}
    (D : Set I) (hD : Dense D) (hU : AEMeasurable U P) (hV : AEMeasurable V Q)
    (hfin : ∀ (n : ℕ) (x : Fin n → D),
      IdentDistrib (fun ω i => U ω (x i).1) (fun ω i => V ω (x i).1) P Q) :
    IdentDistrib U V P Q := by
  classical
  refine ⟨hU, hV, ?_⟩
  apply PathLaws.eq_of_finset_eval_map_eq_on_dense _ _ D hD
  intro F
  -- Reindex the finite subset by a finite type, including the empty case.
  let e := Fintype.equivFin F
  have hlaw := hfin (Fintype.card F) (fun i => (e.symm i).1)
  have hr := hlaw.comp (Measurable.of_eval fun i => measurable_pi_apply (e i))
  have hm : Measurable (fun f : C(I, S) => fun u : F => f u.1.1) :=
    Measurable.of_eval fun u => ContinuousMap.measurable_eval u.1.1
  -- Transfer the finite-dimensional equality to the path pushforwards.
  rw [AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hU,
    AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hV]
  simpa only [Function.comp_def, Equiv.symm_apply_apply] using hr.map_eq

/-- The rational-slope stationary spatial law follows from
`exists_stationary_rational_ratio_subsequence` and rational-time continuity. -/
theorem stationary_busemann_rational_spatial_law
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (t : ℝ) (lam : ℚ) :
    @IdentDistrib HermiteSobolev.HDual C(ℝ, ℝ) C(ℝ × ℝ, ℝ)
      (HermiteSobolev.completedSigma P.1) inferInstance inferInstance
      (fun ω => signedSpatialIncrements (B ω) (lam : ℝ) .minus t)
      (fun f => brownianSpatialIncrements f (lam : ℝ))
      (HermiteSobolev.completedMeasure P.1) BM := by
  classical
  let : IsProbabilityMeasure P.1 := P.property.1
  -- Use one simultaneous subsequence for all rational observations.
  obtain ⟨V, u, hV, _, hconv⟩ :=
    exists_stationary_rational_log_increment_subsequence ι U R P W hW hrecall Z hZ B hB BM hBM
  apply stationary_spatial_law_of_rational_times P.1 W Z B hB BM
  intro q r
  let ν := P.1.prod BM
  let Ω := NullMeasurableSpace _ ν
  let mΩ : MeasurableSpace Ω := NullMeasurableSpace.instMeasurableSpace
  let μ : @Measure Ω mΩ := ν.completion
  have hf0 : @MeasurePreserving Ω (NullMeasurableSpace HermiteSobolev.HDual P.1) _ _ Prod.fst μ P.1.completion :=
    measure_preserving_completion (measurePreserving_fst (μ := P.1) (ν := BM))
  have hsnd : @MeasurePreserving Ω C(ℝ, ℝ) _ _ Prod.snd μ BM :=
    measure_preserving_completed_product_snd P.1 BM
  have hfinite (S T a : ℝ) (h : S ≤ T) :=
    finite_start_spatial_law_completed_product P.1 W hW Z hZ BM hBM a S T h _ (hV S a)
  have hμ : IsProbabilityMeasure μ := ⟨measure_univ (μ := ν)⟩
  let : MeasurableSpace Ω := mΩ
  let : IsProbabilityMeasure μ := hμ
  let G : HermiteSobolev.HDual → C(ℝ × ℝ, ℝ) :=
    fun ω => signedSpatialIncrements (B ω) (r : ℝ) .minus (q : ℝ)
  let H : C(ℝ, ℝ) → C(ℝ × ℝ, ℝ) :=
    fun f => brownianSpatialIncrements f (r : ℝ)
  -- The cocycle readout is measurable on completed noise.
  have hG : @Measurable (NullMeasurableSpace HermiteSobolev.HDual P.1) _ _ _ G := by
    have hev : @Measurable _ _ signedCocycleSigma (borel ContinuousCocycle)
        (fun b : SignedCocycle => b (r : ℝ) .minus) :=
      Measurable.of_comap_le (le_iSup_of_le (r : ℝ) (le_iSup_of_le .minus le_rfl))
    let Q : C(ℝ × ℝ, (ℝ × ℝ) × (ℝ × ℝ)) :=
      ⟨fun p => (((q : ℝ), p.1), ((q : ℝ), p.2)), by fun_prop⟩
    exact (ContinuousMap.continuous_precomp Q).measurable.comp (hev.comp hB.1)
  have hH : Measurable H := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro p
    change Measurable (fun f : C(ℝ, ℝ) => f p.2 - f p.1 + (r : ℝ) * (p.2 - p.1))
    exact ((ContinuousMap.measurable_eval p.2).sub (ContinuousMap.measurable_eval p.1)).add measurable_const
  have hfst : @MeasurePreserving Ω (NullMeasurableSpace HermiteSobolev.HDual P.1) _ _ Prod.fst μ P.1.completion := hf0
  let D : Set (ℝ × ℝ) := Set.range (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ))
  have hD : Dense D := Rat.denseRange_cast.prodMap Rat.denseRange_cast
  -- Rational finite-dimensional distributions converge to the cocycle readout.
  have hfull : @IdentDistrib Ω C(ℝ, ℝ) C(ℝ × ℝ, ℝ) mΩ _ _ (fun p => G p.1) H μ BM := by
    apply identDistrib_continuous_of_dense_fin_eval D hD
      (hG.comp hfst.measurable).aemeasurable hH.aemeasurable
    intro n x
    let z : Fin n → ℚ × ℚ := fun i => Classical.choose (x i).2
    have hz (i : Fin n) : Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ) (z i) = (x i).1 :=
      Classical.choose_spec (x i).2
    let ev : C(ℝ × ℝ, ℝ) → (Fin n → ℝ) := fun f i => f (x i).1
    have hev : Measurable ev := Measurable.of_eval fun i => ContinuousMap.measurable_eval (x i).1
    let X : ℕ → Ω → (Fin n → ℝ) := fun k p =>
      ev (if h : -(u k : ℝ) < (q : ℝ) then
        finiteStartSpatialIncrements (-(u k : ℝ)) (q : ℝ) h.le
          (V (-(u k : ℝ), (r : ℝ)) p)
      else H p.2)
    -- Each finite-start vector has the Brownian law, including the totalized cuts.
    have hlaw (k : ℕ) : IdentDistrib (X k) (ev ∘ H) μ BM := by
      dsimp only [X]
      split
      next h => exact (hfinite (-(u k : ℝ)) (q : ℝ) (r : ℝ) h.le).comp hev
      next _ =>
        exact ⟨(hev.comp (hH.comp hsnd.measurable)).aemeasurable,
          (hev.comp hH).aemeasurable, by
            exact (Measure.map_map (hev.comp hH) hsnd.measurable).symm.trans
              (congrArg (fun m : Measure C(ℝ, ℝ) => m.map (ev ∘ H)) hsnd.map_eq)⟩
    -- Identify the finite-vector limit by uniqueness of weak limits.
    apply identDistrib_of_ae_tendsto_constant_law hlaw
      (hev.comp (hG.comp hfst.measurable)).aemeasurable
    rw [Measure.ae_completion]
    filter_upwards [hconv q r n z] with p hp
    change Tendsto (fun k => X k p) atTop (𝓝 (fun i => G p.1 (x i).1))
    simpa only [X, ev, G, H, Function.comp_apply, ← hz, Prod.map] using hp
  -- Transfer through the completed first projection.
  exact identDistrib_of_completed_product_fst P.1 BM G H hG hfull

/-- The stationary spatial law for both signs follows from
`signed_spatial_law_of_rational`. -/
theorem stationary_busemann_signed_spatial_law
    (ι : HermiteSobolev.Inclusion) (U : HermiteSobolev.L2Actions)
    (R : HermiteSobolev.TestActions ι U) (P : HermiteSobolev.CanonicalMeasure ι)
    (W : GreensCDRP.SpaceTimeNoise HermiteSobolev.HDual)
    (hW : GreensCDRP.IsWhiteNoise P.1 W)
    (hrecall : ∀ (f : HermiteSobolev.H) (ω : HermiteSobolev.HDual),
      W (ι.1 f) ω = HermiteSobolev.evaluation f ω)
    (Z : GreensCDRP.NormalizedGreenField HermiteSobolev.HDual)
    (hZ : GreensCDRP.IsNormalizedGreenField P.1 W Z)
    (B : HermiteSobolev.HDual → SignedCocycle)
    (hB : is_original_noise_busemann P.1 W Z B)
    (BM : Measure C(ℝ, ℝ)) [IsProbabilityMeasure BM]
    (hBM : PathLaws.is_two_sided_brownian_with_drift (fun B => B) BM 1 0)
    (t lam : ℝ) (sig : BusemannSign) :
    @IdentDistrib HermiteSobolev.HDual C(ℝ, ℝ) C(ℝ × ℝ, ℝ)
      (HermiteSobolev.completedSigma P.1) inferInstance inferInstance
      (fun ω => signedSpatialIncrements (B ω) lam sig t)
      (fun f => brownianSpatialIncrements f lam)
      (HermiteSobolev.completedMeasure P.1) BM := by
  let : IsProbabilityMeasure P.1 := P.property.1
  -- Extend the rational-slope laws to each real slope and sign.
  exact signed_spatial_law_of_rational P.1 W Z B hB BM
    (fun s q => stationary_busemann_rational_spatial_law ι U R P W hW hrecall Z hZ B hB BM hBM s q)
    t lam sig


end KPZErgodicity

end
