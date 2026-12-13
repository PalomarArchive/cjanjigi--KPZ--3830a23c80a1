module

public import KPZHorizon.Consistency
public import Mathlib.Probability.Kernel.Invariance
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import KPZHorizon.Frozen.QueueChain.ZeroSlopeDriver
public import KPZHorizon.Frozen.QueueChain.QueueChainState
public import KPZHorizon.Frozen.QueueChain.IsStandardDriverLaw
public import KPZHorizon.Frozen.QueueChain.IsQueueUpdate
public import KPZHorizon.Frozen.QueueChain.IsQueueKernel

@[expose] public section

/-! # The common-driver queue update

H, Theorem 2.9 `thm:OCYinvar` and `eqn:OCYMC` (KH-E62).
The common-driver update defines a Borel Markov kernel on the positive-slope
state space. The deterministic projection square identifies it with the
queue image of the multiline process; `QueueChainInvariant` proves invariance.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open PathLaws PathLaws.Queues

universe u

namespace KPZHorizon

/-- H, `eqn:OCYMC`: inclusion of the full-measure driver domain is a Borel embedding. -/
theorem zeroSlopeDriver_measurableEmbedding :
    MeasurableEmbedding (fun B : ZeroSlopeDriver => B.1.1) := by
  have hs : MeasurableSet {B : PinnedPath | has_left_slope B 0} :=
    measurableSet_has_left_slope_provider.preimage (measurable_id.prodMk measurable_const)
  have hp : MeasurableSet {f : C(ℝ, ℝ) | f 0 = 0} :=
    (isClosed_eq (continuous_eval_const 0) continuous_const).measurableSet
  exact (MeasurableEmbedding.subtype_coe hp).comp (MeasurableEmbedding.subtype_coe hs)

/-- H, `eqn:OCYMC`: Brownian characterization determines the driver law uniquely. -/
theorem standard_driver_law_unique (W V : Measure ZeroSlopeDriver)
    (hW : is_standard_driver_law W) (hV : is_standard_driver_law V) : W = V := by
  have he := (hW.2.identDistrib_provider hV.2).map_eq
  exact zeroSlopeDriver_measurableEmbedding.map_injective he

/-- H, `eqn:OCYMC`: the standard Brownian driver has a unique probability law
on its full-measure zero-left-slope subtype. -/
-- ERRATUM KH-E62: expose the full-measure driver domain used by the kernel.
theorem standard_driver_law_exists_unique_provider :
    ∃! W : Measure ZeroSlopeDriver, is_standard_driver_law W := by
  -- Restrict the pinned Brownian law to its almost sure left-slope event.
  obtain ⟨P, hP, hB⟩ := pinned_brownian_law_exists 0
  let : IsProbabilityMeasure P := hP
  have hs : MeasurableSet {B : PinnedPath | has_left_slope B 0} :=
    measurableSet_has_left_slope_provider.preimage (measurable_id.prodMk measurable_const)
  obtain ⟨W, hW, he⟩ := supported_subtype_law P _ hs
    (brownian_left_slope P Subtype.val 0 hB)
  have hd := (brownian_map_iff W Subtype.val measurable_subtype_coe
    Subtype.val measurable_subtype_coe 1 0)
  rw [he] at hd
  have hb := (isTwoSidedBrownianReal_iff_drift_one_zero_provider W
    (fun B : ZeroSlopeDriver => B.1.1)).mpr (hd.mp hB)
  exact ⟨W, ⟨hW, hb⟩, fun V hV => standard_driver_law_unique V W hV ⟨hW, hb⟩⟩

/-- H, `eqn:OCYMC`: coordinatewise queue graphs are single-valued. -/
theorem queue_update_unique (β : PositiveTemperature) {n : ℕ}
    (B : PinnedPath) (η ζ ζ' : Fin n → PinnedPath)
    (hζ : is_queue_update β B η ζ) (hζ' : is_queue_update β B η ζ') : ζ = ζ' := by
  funext i
  exact is_d_unique β B (η i) (ζ i) (ζ' i) (hζ i) (hζ' i)

/-- H, `thm:OCYinvar`: a zero-left-slope driver and a positive-slope state
give a unique coordinatewise queue update, still in the printed state space. -/
-- ERRATUM KH-E62: slope and increment-order preservation supply the state-space assertion.
theorem queue_update_well_defined_provider (β : PositiveTemperature) (n : ℕ)
    (B : ZeroSlopeDriver) (η : QueueChainState n) :
    (∃! ζ : Fin n → PinnedPath, is_queue_update β B.1 η.1 ζ) ∧
      ∀ ζ : Fin n → PinnedPath, is_queue_update β B.1 η.1 ζ →
        ζ ∈ xSpacePositive n := by
  obtain ⟨⟨a, ha, hmono⟩, hinc⟩ := η.2
  -- Every coordinate has a positive slope gap over the same zero-slope driver.
  have hex (i : Fin n) : ∃! D, is_d β B.1 (η.1 i) D :=
    (queue_outputs_exists_unique_provider β _ _
      (queue_preserves_left_slopes_provider β _ _ 0 (a i) B.2 (ha i).2 (ha i).1).1).2.1
  classical
  refine ⟨⟨fun i => (hex i).choose, fun i => (hex i).choose_spec.1,
    fun ζ hζ => queue_update_unique β B.1 η.1 ζ _ hζ
      (fun i => (hex i).choose_spec.1)⟩, ?_⟩
  intro ζ hζ
  have hsl (i : Fin n) : has_left_slope (ζ i) (a i) := by
    obtain ⟨_, p, hp, _, hd⟩ :=
      queue_preserves_left_slopes_provider β B.1 (η.1 i) 0 (a i) B.2 (ha i).2 (ha i).1
    have he : (ζ i : ℝ → ℝ) = d β p := funext (is_d_apply_eq β _ _ _ (hζ i) p hp)
    rw [he]
    exact hd
  refine ⟨⟨a, fun i => ⟨(ha i).1, hsl i⟩, hmono⟩, ?_⟩
  intro i j hij
  -- Strict increment order is preserved by a common driver.
  have hstrict := hinc i j hij
  obtain ⟨p, p', hp, hp', _, _, hcomp⟩ :=
    d_preserves_increment_order_provider β B.1 (η.1 i) (η.1 j) 0 (a i) (a j)
      B.2 (ha i).2 (ha j).2 (ha i).1 (ha j).1
      (fun x y hxy => (hstrict x y hxy).le)
  have hei : (ζ i : ℝ → ℝ) = d β p := funext (is_d_apply_eq β _ _ _ (hζ i) p hp)
  have hej : (ζ j : ℝ → ℝ) = d β p' := funext (is_d_apply_eq β _ _ _ (hζ j) p' hp')
  rw [hei, hej]
  exact hcomp hstrict

/-- H, `eqn:OCYMC`: the common-driver update is jointly Borel measurable
on its actual driver and state domain, with values in that state space. -/
-- ERRATUM KH-E62: the Borel queue graphs give the jointly measurable transition map.
theorem queue_update_measurable_provider (β : PositiveTemperature) (n : ℕ) :
    ∃ T : ZeroSlopeDriver × QueueChainState n → QueueChainState n,
      Measurable T ∧ ∀ p, is_queue_update β p.1.1 p.2.1 (T p).1 := by
  obtain ⟨Q, D, R, hmap, _, mD, _⟩ := queue_maps_measurable_provider β
  -- Feed every coordinate into the Borel single-queue map.
  have hdom (p : ZeroSlopeDriver × QueueChainState n) (i : Fin n) :
      queue_domain p.1.1 (p.2.1 i) := by
    obtain ⟨a, ha, _⟩ := p.2.2.1
    exact (queue_preserves_left_slopes_provider β _ _ 0 (a i)
      p.1.2 (ha i).2 (ha i).1).1
  let input (i : Fin n) : ZeroSlopeDriver × QueueChainState n → QueueDomain :=
    fun p => ⟨(p.1.1, p.2.1 i), hdom p i⟩
  have minput (i : Fin n) : Measurable (input i) :=
    ((measurable_subtype_coe.comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd))).subtype_mk
  let output : ZeroSlopeDriver × QueueChainState n → Fin n → PinnedPath :=
    fun p i => D (input i p)
  have hout (p : ZeroSlopeDriver × QueueChainState n) :
      is_queue_update β p.1.1 p.2.1 (output p) := fun i => (hmap (input i p)).2.1
  let T : ZeroSlopeDriver × QueueChainState n → QueueChainState n := fun p =>
    ⟨output p, (queue_update_well_defined_provider β n p.1 p.2).2 _ (hout p)⟩
  exact ⟨T, (Measurable.of_eval fun i => mD.comp (minput i)).subtype_mk, hout⟩

/-- H, `thm:OCYinvar`, `eqn:OCYMC`: there is exactly one measurable
common-driver kernel described by the printed transition rule. -/
-- ERRATUM KH-E62: supply kernel existence and uniqueness before asserting invariance.
theorem queue_kernel_exists_unique_provider (β : PositiveTemperature) (n : ℕ) :
    ∃! κ : Kernel (QueueChainState n) (QueueChainState n),
      is_queue_kernel β n κ := by
  obtain ⟨W, hW, _⟩ := standard_driver_law_exists_unique_provider
  obtain ⟨T, mT, hT⟩ := queue_update_measurable_provider β n
  let : IsProbabilityMeasure W := hW.1
  -- Integrating Borel sections of the common update gives a Borel kernel.
  let κ : Kernel (QueueChainState n) (QueueChainState n) :=
    ⟨fun η => W.map (fun B => T (B, η)), by
      apply Measure.measurable_of_measurable_coe
      intro s hs
      convert measurable_measure_prodMk_right (μ := W) (mT hs) using 1
      funext η
      exact Measure.map_apply (mT.comp (measurable_id.prodMk measurable_const)) hs⟩
  refine ⟨κ, ⟨W, hW, T, mT, hT, fun _ => rfl⟩, ?_⟩
  rintro κ' ⟨W', hW', T', _, hT', hκ'⟩
  -- Both the driver law and the guarded pointwise update are unique.
  have hWW : W' = W := standard_driver_law_unique W' W hW' hW
  subst W'
  apply Kernel.ext
  intro η
  rw [hκ' η]
  apply congrArg (fun f => W.map f)
  funext B
  exact Subtype.ext (queue_update_unique β B.1 η.1 _ _ (hT' (B, η)) (hT (B, η)))

/-- H, `eqn:OCYMC`: every transition of the common-driver kernel is a
probability measure. Kernel measurability is already in the carrier `Kernel`. -/
-- ERRATUM KH-E62: the Borel pushforward of the Brownian driver is a Markov kernel.
theorem queue_kernel_markov_provider (β : PositiveTemperature) (n : ℕ)
    (κ : Kernel (QueueChainState n) (QueueChainState n))
    (hκ : is_queue_kernel β n κ) : IsMarkovKernel κ := by
  obtain ⟨W, hW, T, mT, _, hκ⟩ := hκ
  let : IsProbabilityMeasure W := hW.1
  constructor
  intro η
  rw [hκ η]
  exact (Measure.isProbabilityMeasure_map_iff
    (mT.comp (measurable_id.prodMk measurable_const)).aemeasurable).mpr inferInstance

/-- H, `eqn:OCYMC`: an independent fresh Brownian driver gives precisely the
specified transition from the current state; both coordinates retain their joint law. -/
-- ERRATUM KH-E62: realize the common-driver rule as the joint transition law.
theorem queue_transition_joint_law_provider {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (β : PositiveTemperature) (n : ℕ)
    (κ : Kernel (QueueChainState n) (QueueChainState n)) (hκ : is_queue_kernel β n κ)
    (B : Ω → ZeroSlopeDriver) (η ζ : Ω → QueueChainState n)
    (hBmeas : Measurable B) (hηmeas : Measurable η) (hζmeas : Measurable ζ)
    (hB : IsTwoSidedBrownianReal (fun ω => (B ω).1.1) P)
    (hInd : IndepFun B η P)
    (hupdate : ∀ᵐ ω ∂P, is_queue_update β (B ω).1 (η ω).1 (ζ ω).1) :
    Measure.map (fun ω => (η ω, ζ ω)) P = (Measure.map η P).compProd κ := by
  have hmarkov := queue_kernel_markov_provider β n κ hκ
  let : IsMarkovKernel κ := hmarkov
  obtain ⟨W, hW, T, mT, hT, hκ⟩ := hκ
  let : IsProbabilityMeasure W := hW.1
  -- Brownian law uniqueness identifies the actual fresh driver's distribution.
  have hBW : P.map B = W := by
    apply zeroSlopeDriver_measurableEmbedding.map_injective
    rw [Measure.map_map zeroSlopeDriver_measurableEmbedding.measurable hBmeas]
    exact (hB.identDistrib_provider hW.2).map_eq
  let H : QueueChainState n × ZeroSlopeDriver → QueueChainState n × QueueChainState n :=
    fun p => (p.1, T (p.2, p.1))
  have mH : Measurable H := measurable_fst.prodMk (mT.comp measurable_swap)
  have mPair := hηmeas.prodMk hBmeas
  -- Single-valuedness replaces the given output by the measurable update.
  have heq : (fun ω => (η ω, ζ ω)) =ᵐ[P] (fun ω => H (η ω, B ω)) := by
    filter_upwards [hupdate] with ω hω
    exact congrArg (Prod.mk (η ω)) (Subtype.ext
      (queue_update_unique β (B ω).1 (η ω).1 _ _ hω (hT (B ω, η ω))))
  have hid : IdentDistrib (fun ω => (η ω, ζ ω)) (fun ω => H (η ω, B ω)) P P :=
    ⟨(hηmeas.prodMk hζmeas).aemeasurable, (mH.comp mPair).aemeasurable,
      Measure.map_congr heq⟩
  have hjoint : P.map (fun ω => (η ω, B ω)) = (P.map η).prod W := by
    rw [hInd.symm.map_prod_eq_prod_map_map hηmeas.aemeasurable hBmeas.aemeasurable, hBW]
  -- Independence gives the product law; its section formula is compProd.
  calc
    _ = P.map (fun ω => H (η ω, B ω)) := hid.map_eq
    _ = (P.map (fun ω => (η ω, B ω))).map H := (Measure.map_map mH mPair).symm
    _ = ((P.map η).prod W).map H := congrArg (fun Q => Q.map H) hjoint
    _ = _ := by
      ext s hs
      rw [Measure.map_apply mH hs, Measure.prod_apply (mH hs), Measure.compProd_apply hs]
      apply lintegral_congr
      intro x
      rw [hκ x, Measure.map_apply (show Measurable (fun B => T (B, x)) from
        mT.comp (measurable_id.prodMk measurable_const))
        (measurable_prodMk_left hs)]
      rfl

/-- H, proof of `thm:OCYinvar`: coordinate `k` of the projected update is the
right-nested queue of the first `k` multiline outputs. At `k=1` this is the
single departure definition; larger prefixes use the existing intertwining. -/
-- ERRATUM KH-E62: start the calculation with D_β(B,η^k), with η = script D_β(Y).
theorem queue_projection_coordinate_provider (β : PositiveTemperature) {n : ℕ} (a : ℝ)
    (B : PinnedPath) (Y η Ybar : Fin n → PinnedPath) (C : Fin (n + 1) → PinnedPath)
    (hB : has_left_slope B a) (hY : Y ∈ ySpaceAbove n a)
    (hη : is_script_d β Y η) (hupdate : is_multiline_update β B Y C Ybar)
    (k : Fin n) (Z : PinnedPath) :
    is_d β B (η k) Z ↔ is_d_iterate β k.1 (pathPrefix Ybar k) Z := by
  obtain ⟨b, hb, hmono⟩ := hY
  let bk : Fin (k.1 + 1) → ℝ := fun i => b ⟨i.1, by omega⟩
  have hbk : StrictMono bk := fun _ _ h => hmono h
  have hcons : StrictMono (Fin.cons a bk) :=
    Fin.strictMono_cons.mpr ⟨fun i => (hb _).1, hbk⟩
  have hsl (i : Fin (k.1 + 2)) :
      has_left_slope (Fin.cons (α := fun _ => PinnedPath) B (pathPrefix Y k) i)
        (Fin.cons (α := fun _ => ℝ) a bk i) := by
    refine Fin.cases hB (fun j => ?_) i
    exact (hb _).2
  -- Form the guarded driver-plus-prefix iterate, exactly as in Appendix A.
  obtain ⟨⟨Z₀, hZ₀, _⟩, _⟩ := d_iterate_exists_unique_of_left_slopes_provider
    β (k.1 + 1) (Fin.cons B (pathPrefix Y k)) (Fin.cons a bk) hsl hcons
  have hleft : is_d β B (η k) Z₀ := by
    obtain ⟨U, hU, hd⟩ := hZ₀
    have he : U = η k := is_d_iterate_unique β k.1 _ U (η k) hU (hη k)
    exact he ▸ hd
  let Ck : Fin (k.1 + 2) → PinnedPath := fun i => C ⟨i.1, by omega⟩
  have hupdatek : is_multiline_update β B (pathPrefix Y k) Ck (pathPrefix Ybar k) :=
    ⟨hupdate.1, fun i => hupdate.2 ⟨i.1, by omega⟩⟩
  have hYk : Fin.cons B (pathPrefix Y k) ∈ ySpaceReal (k.1 + 2) :=
    ⟨Fin.cons a bk, fun i => ⟨Set.mem_univ _, hsl i⟩, hcons⟩
  -- Apply the existing intertwining to this prefix (also the single-line case).
  have hright : is_d_iterate β k.1 (pathPrefix Ybar k) Z₀ :=
    multiline_iterate_intertwining β k.1 B _ _ Ck Z₀ hYk hZ₀ hupdatek
  constructor
  · intro hd
    exact (is_d_unique β B (η k) Z₀ Z hleft hd) ▸ hright
  · intro hd
    exact (is_d_iterate_unique β k.1 _ Z₀ Z hright hd) ▸ hleft

/-- H, proof of `thm:OCYinvar`: the full common-driver update of the queue
image equals the queue image of the multiline update, on their actual domains. -/
-- ERRATUM KH-E62: T_β^B(script D_β(Y)) = script D_β(S_β^B(Y)), in the corrected order.
theorem queue_projection_provider (β : PositiveTemperature) {n : ℕ} (a : ℝ)
    (B : PinnedPath) (Y η Ybar : Fin n → PinnedPath) (C : Fin (n + 1) → PinnedPath)
    (hB : has_left_slope B a) (hY : Y ∈ ySpaceAbove n a)
    (hη : is_script_d β Y η) (hupdate : is_multiline_update β B Y C Ybar)
    (ζ : Fin n → PinnedPath) :
    is_queue_update β B η ζ ↔ is_script_d β Ybar ζ := by
  -- Assemble the coordinate calculation without changing the common driver.
  exact forall_congr' fun k => queue_projection_coordinate_provider β a B Y η Ybar C
    hB hY hη hupdate k (ζ k)

/-- H, `thm:OCYinvar`: positive input drifts put the finite queue law on
the printed positive-slope state subtype, with its original inclusion law. -/
theorem mu_positive_state_law (β : PositiveTemperature) {n : ℕ}
    (lam : OrderedDrifts n) (hlampos : ∀ i, 0 < lam.1 i)
    (μ : Measure (Fin n → PinnedPath)) (hμ : is_mu β lam μ) :
    ∃ μX : Measure (QueueChainState n), IsProbabilityMeasure μX ∧
      μX.map Subtype.val = μ := by
  obtain ⟨ν, hν, F, hF, mF, rfl⟩ := hμ
  let : IsProbabilityMeasure (ν.map Subtype.val) := hν.1
  let : IsProbabilityMeasure ν :=
    Measure.isProbabilityMeasure_of_map measurable_subtype_coe.aemeasurable
  have mout : Measurable (fun Y => (F Y).1) := measurable_subtype_coe.comp mF
  let : IsProbabilityMeasure (ν.map (fun Y => (F Y).1)) :=
    (Measure.isProbabilityMeasure_map_iff mout.aemeasurable).mpr inferInstance
  have mx : MeasurableSet (xSpacePositive n) :=
    measurableSet_xSpace_provider n (Set.Ioi 0) measurableSet_Ioi
  -- The input's common slope event supplies exactly the prescribed positive drifts.
  have hs : ∀ᵐ Y ∂ν, ∀ i, has_left_slope (Y.1 i) (lam.1 i) :=
    ae_of_ae_map measurable_subtype_coe.aemeasurable (nu_supported_provider lam _ hν).1
  have hfull : ∀ᵐ η ∂(ν.map (fun Y => (F Y).1)), η ∈ xSpacePositive n := by
    apply (ae_map_iff mout.aemeasurable mx).mpr
    filter_upwards [hs] with Y hY
    have hpos : Y.1 ∈ ySpace n (Set.Ioi 0) :=
      ⟨lam.1, fun i => ⟨hlampos i, hY i⟩, lam.2⟩
    exact script_d_mem_xSpace_provider β n (Set.Ioi 0) Y.1 (F Y).1 hpos (hF Y)
  exact supported_subtype_law _ _ mx hfull

end KPZHorizon
