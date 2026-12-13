module

public import PathLaws.Polymer.StationaryOCY.Moments
public import PathLaws.Frozen.KH.StationaryOCYBurke.OutputSpaceMeasurable

@[expose] public section

/-!
# One-level consequences of full Burke

Z, `cor:Burke`, specialized using `eq:level-zero-identification` and
`eq:top-process`. The full Burke theorem is an explicit dependency.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology ENNReal

namespace PathLaws.StationaryOCY

private noncomputable def oneLevelModel {β : PositiveReal} {φ : ℝ → ℝ}
    (M : StationaryOneLevel.Model β φ) : Model β 1 :=
  ⟨fun i => StationaryOneLevel.originalPath M i, integral_domain_one M⟩

private theorem measurable_oneLevelModel {β : PositiveReal} {φ : ℝ → ℝ} :
    Measurable (oneLevelModel : StationaryOneLevel.Model β φ → Model β 1) :=
  (Measurable.of_eval StationaryOneLevel.measurable_originalPath).subtype_mk

private theorem indep_map_iff {Ω E A B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace A] [MeasurableSpace B]
    (P : Measure Ω) {T : Ω → E} (hT : Measurable T)
    {f : E → A} {g : E → B} (hf : Measurable f) (hg : Measurable g) :
    IndepFun f g (P.map T) ↔ IndepFun (f ∘ T) (g ∘ T) P := by
  simp only [indepFun_iff_measure_inter_preimage_eq_mul]
  constructor <;> intro h s t hs ht
  · have he := h s t hs ht
    rw [Measure.map_apply hT ((hf hs).inter (hg ht)),
      Measure.map_apply hT (hf hs), Measure.map_apply hT (hg ht)] at he
    exact he
  · rw [Measure.map_apply hT ((hf hs).inter (hg ht)),
      Measure.map_apply hT (hf hs), Measure.map_apply hT (hg ht)]
    exact h s t hs ht

private theorem brownian_map {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) {T : Ω → E} (hT : Measurable T)
    {X : ℝ≥0 → E → ℝ} (hm : ∀ t, Measurable (X t))
    (hc : ∀ z, Continuous (fun t => X t z))
    (hX : IsBrownianReal (fun t ω => X t (T ω)) P) :
    IsBrownianReal X (P.map T) := by
  refine ⟨⟨fun I => ?_⟩, Filter.Eventually.of_forall hc⟩
  have hI : Measurable (fun z => I.restrict (X · z)) :=
    Measurable.of_eval fun t => hm t
  refine ⟨hI.aemeasurable, ?_⟩
  rw [Measure.map_map hI hT]
  exact (hX.toIsPreBrownianReal.hasLaw I).map_eq

private theorem brownian_comp {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) {T : Ω → E} (hT : Measurable T)
    {X : ℝ≥0 → E → ℝ} (hX : IsBrownianReal X (P.map T)) :
    IsBrownianReal (fun t ω => X t (T ω)) P := by
  refine ⟨⟨fun I => (hX.toIsPreBrownianReal.hasLaw I).fun_comp
    (hasLaw_map hT.aemeasurable)⟩, ae_of_ae_map hT.aemeasurable hX.cont⟩

private theorem independent_two {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Fin 2 → Ω → A)
    (h : IndepFun (f 0) (f 1) P) : iIndepFun f P := by
  classical
  apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro S s hs
  have hS : S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {0, 1} := by
    by_cases h0 : 0 ∈ S <;> by_cases h1 : 1 ∈ S
    · exact Or.inr (Or.inr (Or.inr (by ext i; fin_cases i <;> simp [h0, h1])))
    · exact Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1]))
    · exact Or.inr (Or.inr (Or.inl (by ext i; fin_cases i <;> simp [h0, h1])))
    · exact Or.inl (by ext i; fin_cases i <;> simp [h0, h1])
  rcases hS with rfl | rfl | rfl | rfl
  · simp only [Finset.notMem_empty, iInter_false, iInter_univ, measure_univ,
      Finset.prod_empty]
  · simp only [Finset.mem_singleton, iInter_iInter_eq_left, Finset.prod_singleton]
  · simp only [Finset.mem_singleton, iInter_iInter_eq_left, Finset.prod_singleton]
  · simpa only [Finset.mem_insert, Finset.mem_singleton, iInter_iInter_eq_or_left,
      iInter_iInter_eq_left,
      Finset.prod_pair (show (0 : Fin 2) ≠ 1 by decide)] using
      h.measure_inter_preimage_eq_mul (s 0) (s 1) (hs 0 (by simp)) (hs 1 (by simp))

private theorem brownian_full_interval {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {I : Set ℝ≥0} (hI : I = univ) (X : I → Ω → ℝ)
    (hX : is_standard_brownian_on I X P) :
    IsBrownianReal (fun t => X ⟨t, hI ▸ mem_univ t⟩) P := by
  subst I
  exact (is_standard_brownian_on_univ_iff_provider _ P).1 hX

private theorem measurable_Z_eval {β : PositiveReal} {n : ℕ}
    (k : Fin (n + 1)) (u : ℝ) :
    Measurable (fun M : Model β n => Z M u k) := by
  exact (measurable_Z_F (β := β) k).1.comp
    (show Measurable (fun M : Model β n => (M, u)) from
      measurable_id.prodMk measurable_const)

private theorem measurable_F_eval {β : PositiveReal} {n : ℕ}
    (k : Fin (n + 1)) (u : ℝ) :
    Measurable (fun M : Model β n => F M u k) := by
  exact (measurable_Z_F (β := β) k).2.comp
    (show Measurable (fun M : Model β n => (M, u)) from
      measurable_id.prodMk measurable_const)
private theorem measurable_horizontal {β : PositiveReal} {n : ℕ+}
    (x : DownRightPath n) (k : Fin (n.val + 1)) :
    Measurable (fun M : Model β n.val => horizontal M x k) := by
  apply Measurable.of_eval
  intro s
  unfold horizontal horizontalAlong
  split_ifs
  all_goals
    exact (measurable_F_eval _ _).sub (measurable_F_eval _ _)
private theorem measurable_output {β : PositiveReal} {n : ℕ+}
    (x : DownRightPath n) (j : Fin (n.val + 1) ⊕ Fin n.val) :
    Measurable (pathOutput (β := β) x j) := by
  cases j with
  | inl k => exact measurable_horizontal x k
  | inr i =>
    change Measurable (fun M : Model β n.val => Z M (x.val i) i.succ / Z M (x.val i) i.castSucc)
    exact (measurable_Z_eval _ _).div (measurable_Z_eval _ _)

private theorem oneLevel_independence {β : PositiveReal} {φ : ℝ → ℝ}
    (P : Measure (StationaryOneLevel.Model β φ))
    (T : StationaryOneLevel.Model β φ → Model β 1) (hT : Measurable T) (c : ℝ)
    (e : (k : Fin 2) → ℝ≥0 → horizontalInterval (oneLevelPath c) k)
    (hi : iIndepFun (pathOutput (β := β) (oneLevelPath c)) (P.map T)) :
    IndepFun (fun M s => horizontal (T M) (oneLevelPath c) 1 (e 1 s))
      (fun M s => horizontal (T M) (oneLevelPath c) 0 (e 0 s)) P ∧
    IndepFun (fun M => ((fun s => horizontal (T M) (oneLevelPath c) 1 (e 1 s)),
      (fun s => horizontal (T M) (oneLevelPath c) 0 (e 0 s))))
      (fun M => G (T M) c 0) P := by
  have hmeas := measurable_output (β := β) (oneLevelPath c)
  -- Read the three mutually independent coordinates, then restrict the time carrier.
  have hpair := (hi.indepFun (i := Sum.inl 1) (j := Sum.inl 0) (by decide)).comp
    (φ := fun f => fun s => f (e 1 s)) (ψ := fun f => fun s => f (e 0 s))
    (by fun_prop) (by fun_prop)
  have htriple := (hi.indepFun_prodMk hmeas (Sum.inl 1) (Sum.inl 0) (Sum.inr 0)
    (by decide) (by decide)).comp
    (φ := fun z => ((fun s => z.1 (e 1 s)), (fun s => z.2 (e 0 s))))
    (ψ := id) (by fun_prop) measurable_id
  have hpairP := (indep_map_iff P hT
    ((Measurable.of_eval fun s => measurable_pi_apply (e 1 s)).comp (hmeas (Sum.inl 1)))
    ((Measurable.of_eval fun s => measurable_pi_apply (e 0 s)).comp (hmeas (Sum.inl 0)))).1 hpair
  have htripleP := (indep_map_iff P hT
    (((Measurable.of_eval fun s => measurable_pi_apply (e 1 s)).comp (hmeas (Sum.inl 1))).prodMk
      ((Measurable.of_eval fun s => measurable_pi_apply (e 0 s)).comp (hmeas (Sum.inl 0))))
    (hmeas (Sum.inr 0))).1 htriple
  exact ⟨hpairP, htripleP⟩

/-- Full Burke at one level gives the two Brownian outputs, their mutual
independence, and the Gamma ratio, for arbitrary `φ`; Z, `cor:Burke`. -/
theorem burke_one_level_of_full_of_deps
    (hfull : ∀ (n : ℕ+) (β : PositiveReal)
      (P : Measure (Model β n.val)) [IsProbabilityMeasure P]
      (_ : ∀ i, IsTwoSidedBrownianReal (fun M => M.val i) P)
      (_ : iIndepFun (fun i => fun M : Model β n.val => M.val i) P)
      (x : DownRightPath n),
      iIndepFun (pathOutput x) P ∧
        (∀ k, is_standard_brownian_on (horizontalInterval x k)
          (fun s M => horizontal M x k s) P) ∧
        (∀ i, HasLaw (fun M => G M (x.val i) i)
          (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) P) ∧
        (∀ᵐ M ∂P, ∀ k, Continuous (horizontal M x k)))
    {β : PositiveReal} {φ : ℝ → ℝ}
    (P : Measure (StationaryOneLevel.Model β φ)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => StationaryOneLevel.originalPath M i) P)
    (hind : IndepFun (fun M => StationaryOneLevel.originalPath M 0)
      (fun M => StationaryOneLevel.originalPath M 1) P) (c : ℝ) :
    IsBrownianReal (fun s M => StationaryOneLevel.topProcess M c s) P ∧
      IsBrownianReal (fun s M => StationaryOneLevel.bottomProcess M c s) P ∧
      HasLaw (fun M => StationaryOneLevel.G M 0 c) (gammaMeasure β.val⁻¹ (β.val ^ 2)⁻¹) P ∧
      IndepFun (fun M => StationaryOneLevel.topProcess M c)
        (fun M => StationaryOneLevel.bottomProcess M c) P ∧
      IndepFun (fun M => (StationaryOneLevel.topProcess M c, StationaryOneLevel.bottomProcess M c))
        (fun M => StationaryOneLevel.G M 0 c) P ∧
      (∀ᵐ M ∂P, Continuous (StationaryOneLevel.topProcess M c) ∧
        Continuous (StationaryOneLevel.bottomProcess M c)) := by
  -- Push the original continuous environment onto the all-level integral domain.
  let T : StationaryOneLevel.Model β φ → Model β 1 := oneLevelModel
  have hT : Measurable T := measurable_oneLevelModel
  let ν := P.map T
  have hνprob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hcoord (i : Fin 2) : Measurable (fun M : Model β 1 => M.val i) :=
    (measurable_pi_apply i).comp measurable_subtype_coe
  have heval (i : Fin 2) (t : ℝ) : Measurable (fun M : Model β 1 => M.val i t) :=
    (ContinuousMap.measurable_eval t).comp (hcoord i)
  have hνB (i : Fin 2) : IsTwoSidedBrownianReal (fun M : Model β 1 => M.val i) ν := by
    refine ⟨brownian_map P hT (fun t => heval i t)
      (fun M => (M.val i).continuous.comp NNReal.continuous_coe) (hB i).1,
      brownian_map P hT (fun t => heval i (-t))
        (fun M => (M.val i).continuous.comp NNReal.continuous_coe.neg) (hB i).2.1, ?_⟩
    exact (indep_map_iff P hT (Measurable.of_eval fun t : ℝ≥0 => heval i t)
      (Measurable.of_eval fun t : ℝ≥0 => heval i (-(t : ℝ)))).2 (hB i).2.2
  have hνind : iIndepFun (fun i => fun M : Model β 1 => M.val i) ν :=
    independent_two ν _ ((indep_map_iff P hT (hcoord 0) (hcoord 1)).2 hind)
  -- The path with its single corner has two unrestricted horizontal half-lines.
  obtain ⟨hi, hb, hg, hc⟩ := @hfull 1 β ν hνprob hνB hνind (oneLevelPath c)
  have hinterval (k : Fin 2) : horizontalInterval (oneLevelPath c) k = univ := by
    have hh : ¬ (0 < k.val ∧ k.val < (1 : ℕ+).val) := by
      change ¬ (0 < k.val ∧ k.val < 1)
      omega
    simp only [horizontalInterval, hh, ↓reduceDIte]
  let e (k : Fin 2) (s : ℝ≥0) : horizontalInterval (oneLevelPath c) k :=
    ⟨s, by rw [hinterval]; exact mem_univ s⟩
  have he (k : Fin 2) : Continuous (e k) := continuous_id.subtype_mk _
  have hbottom (M : StationaryOneLevel.Model β φ) :
      (fun s => horizontal (T M) (oneLevelPath c) 0 (e 0 s)) =
        StationaryOneLevel.bottomProcess M c := by
    obtain ⟨_, hid, _⟩ := one_level_horizontal_identification_provider M c
    exact hid
  have htop (M : StationaryOneLevel.Model β φ) :
      (fun s => horizontal (T M) (oneLevelPath c) 1 (e 1 s)) =
        StationaryOneLevel.topProcess M c := by
    obtain ⟨_, _, hid⟩ := one_level_horizontal_identification_provider M c
    exact hid
  have hbottom_apply (M : StationaryOneLevel.Model β φ) (s : ℝ≥0) :
      horizontal (T M) (oneLevelPath c) 0 (e 0 s) =
        StationaryOneLevel.bottomProcess M c s := congrFun (hbottom M) s
  have htop_apply (M : StationaryOneLevel.Model β φ) (s : ℝ≥0) :
      horizontal (T M) (oneLevelPath c) 1 (e 1 s) =
        StationaryOneLevel.topProcess M c s := congrFun (htop M) s
  have hratio (M : StationaryOneLevel.Model β φ) :
      G (T M) c 0 = StationaryOneLevel.G M 0 c := by
    obtain ⟨_, _, hid⟩ := one_level_identification_provider M
    exact (hid c).2
  have hbrown (k : Fin 2) :
      IsBrownianReal (fun s M => horizontal (T M) (oneLevelPath c) k (e k s)) P := by
    have hbk : IsBrownianReal
        (fun (s : ℝ≥0) (M : Model β 1) => horizontal M (oneLevelPath c) k (e k s)) ν :=
      brownian_full_interval ν (hinterval k) _ (hb k)
    exact brownian_comp P hT hbk
  have ⟨hpairP, htripleP⟩ := oneLevel_independence P T hT c e hi
  have hgamma := (hg 0).fun_comp (hasLaw_map hT.aemeasurable)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · convert hbrown 1 using 1
    funext s M
    exact (htop_apply M s).symm
  · convert hbrown 0 using 1
    funext s M
    exact (hbottom_apply M s).symm
  · change HasLaw (fun M => G (T M) c 0) _ P at hgamma
    exact hgamma.congr (Filter.Eventually.of_forall fun M => (hratio M).symm)
  · convert hpairP using 1
    · funext M
      exact (htop M).symm
    · funext M
      exact (hbottom M).symm
  · convert htripleP using 1
    · funext M
      exact congrArg₂ Prod.mk (htop M).symm (hbottom M).symm
    · funext M
      exact (hratio M).symm
  · filter_upwards [ae_of_ae_map hT.aemeasurable hc] with M hM
    exact ⟨htop M ▸ (hM 1).comp (he 1), hbottom M ▸ (hM 0).comp (he 0)⟩

end PathLaws.StationaryOCY
