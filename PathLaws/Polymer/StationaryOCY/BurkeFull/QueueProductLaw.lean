module

public import PathLaws.Polymer.StationaryOCY.BurkeFull.ReflectedQueue
public import PathLaws.Polymer.StationaryOCY.BurkeFull.QueueLawTransport
public import PathLaws.Frozen.KH.StationaryOCYBurke.PositiveReal
public import GaussianAnalysis.Mollifier.Real

@[expose] public section

/-!
# The queue product law from the full Burke consequences

Z, `eq:Z` and `cor:Burke`, give the reflected unit-gap queue pair.
H, `lem:pQscaling`, changes its drift gap and temperature; measurable
queue graphs then give the product-law clause of H, `thm:ocy`.
-/

open MeasureTheory ProbabilityTheory Filter Set GaussianAnalysis
open scoped Topology
open PathLaws.Queues

namespace PathLaws.StationaryOCY

namespace QueueLaw

private theorem unit_queue_pair {β : PositiveReal} {φ : ℝ → ℝ}
    (P : Measure (StationaryOneLevel.Model β φ)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => StationaryOneLevel.originalPath M i) P)
    (hind : IndepFun (fun M => StationaryOneLevel.originalPath M 0)
      (fun M => StationaryOneLevel.originalPath M 1) P)
    (R D : StationaryOneLevel.Model β φ → C(ℝ, ℝ))
    (hformula : ∀ᵐ M ∂P, ∀ t : ℝ,
      D M t = StationaryOneLevel.F M 0 (-t) 0 - StationaryOneLevel.F M 0 0 0 + t ∧
      R M t = -StationaryOneLevel.originalPath M 0 (-t) +
        StationaryOneLevel.originalPath M 1 (-t) - StationaryOneLevel.F M 0 (-t) 0 +
          StationaryOneLevel.F M 0 0 0)
    (hR : IsTwoSidedBrownianReal R P)
    (hD : is_two_sided_brownian_with_drift D P 1 1) (hRD : IndepFun R D P) :
    ∃ B₀ Y₀ R₀ D₀ : StationaryOneLevel.Model β φ → PinnedPath,
      is_two_sided_brownian_with_drift (fun M => (B₀ M).val) P 1 0 ∧
      is_two_sided_brownian_with_drift (fun M => (Y₀ M).val) P 1 1 ∧
      is_two_sided_brownian_with_drift (fun M => (R₀ M).val) P 1 0 ∧
      is_two_sided_brownian_with_drift (fun M => (D₀ M).val) P 1 1 ∧
      IndepFun B₀ Y₀ P ∧ IndepFun R₀ D₀ P ∧
      (∀ᵐ M ∂P, is_r β (B₀ M) (Y₀ M) (R₀ M) ∧
        is_d β (B₀ M) (Y₀ M) (D₀ M)) := by
  -- Reflect the inputs, changing the sign of the first path and adding unit drift to the second.
  let bm : C(ℝ, ℝ) → PinnedPath := fun w => pinPath (rescaleBrownianPath (-1) (-1) w)
  let ym : C(ℝ, ℝ) → PinnedPath := fun w =>
    pinPath (affineBrownianPath 1 1 (rescaleBrownianPath (-1) 1 w))
  let B₀ : StationaryOneLevel.Model β φ → PinnedPath :=
    fun M => bm (StationaryOneLevel.originalPath M 0)
  let Y₀ : StationaryOneLevel.Model β φ → PinnedPath :=
    fun M => ym (StationaryOneLevel.originalPath M 1)
  let R₀ := fun M => pinPath (R M)
  let D₀ := fun M => pinPath (D M)
  have mb : Measurable bm := by
    apply measurable_pinPath.comp
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    change Measurable (fun w : C(ℝ, ℝ) => (-1 : ℝ) * w ((-1 : ℝ) * t))
    exact measurable_const.mul (ContinuousMap.measurable_eval _)
  have my : Measurable ym := by
    apply measurable_pinPath.comp
    apply ContinuousMap.measurable_iff_eval.mpr
    intro t
    change Measurable (fun w : C(ℝ, ℝ) => (1 : ℝ) * ((1 : ℝ) * w ((-1 : ℝ) * t)) + 1 * t)
    exact (measurable_const.mul (measurable_const.mul
      (ContinuousMap.measurable_eval _))).add measurable_const
  have hb0 := (isTwoSidedBrownianReal_iff_drift_one_zero_provider P _).mp (hB 0)
  have hb1 := (isTwoSidedBrownianReal_iff_drift_one_zero_provider P _).mp (hB 1)
  have hbr : is_two_sided_brownian_with_drift
      (fun M => rescaleBrownianPath (-1) (-1) (StationaryOneLevel.originalPath M 0)) P 1 0 := by
    simpa using is_two_sided_brownian_with_drift_rescale_provider P _ 1 0 hb0
      (-1) (-1) (by norm_num) (by norm_num)
  have hyr := is_two_sided_brownian_with_drift_reflect_provider P _ 1 0 hb1
  have hys : IsTwoSidedBrownianReal
      (fun M => rescaleBrownianPath (-1) 1 (StationaryOneLevel.originalPath M 1)) P :=
    (isTwoSidedBrownianReal_iff_drift_one_zero_provider P _).mpr (by simpa using hyr)
  have hyraw : is_two_sided_brownian_with_drift
      (fun M => affineBrownianPath 1 1
        (rescaleBrownianPath (-1) 1 (StationaryOneLevel.originalPath M 1))) P 1 1 := by
    simpa only [one_pow] using
      is_two_sided_brownian_with_drift_affine_provider P _ hys 1 1 one_ne_zero
  have hB₀ : is_two_sided_brownian_with_drift (fun M => (B₀ M).val) P 1 0 :=
    brownian_pinPath hbr
  have hY₀ : is_two_sided_brownian_with_drift (fun M => (Y₀ M).val) P 1 1 :=
    brownian_pinPath hyraw
  have hR₀ : is_two_sided_brownian_with_drift (fun M => (R₀ M).val) P 1 0 :=
    brownian_pinPath ((isTwoSidedBrownianReal_iff_drift_one_zero_provider P R).mp hR)
  have hD₀ : is_two_sided_brownian_with_drift (fun M => (D₀ M).val) P 1 1 :=
    brownian_pinPath hD
  -- Ordered Brownian left slopes supply every queue integral guard.
  have hdomain : ∀ᵐ M ∂P, queue_domain (B₀ M) (Y₀ M) := by
    filter_upwards [brownian_left_slope P _ 0 hB₀, brownian_left_slope P _ 1 hY₀]
      with M hM hM'
    exact (queue_preserves_left_slopes_provider β (B₀ M) (Y₀ M) 0 1 hM hM'
      zero_lt_one).1
  have hpin : ∀ᵐ M ∂P, ∀ i, StationaryOneLevel.originalPath M i 0 = 0 :=
    ae_all_iff.mpr (fun i => (hB i).aemeasurable_and_zero_provider.2)
  have hDz := (is_two_sided_brownian_with_drift_aemeasurable_zero_provider P D 1 1 hD).2
  refine ⟨B₀, Y₀, R₀, D₀, hB₀, hY₀, hR₀, hD₀, hind.comp mb my,
    hRD.comp measurable_pinPath measurable_pinPath, ?_⟩
  -- On one common event the reflected partition calculation identifies both outputs.
  filter_upwards [hdomain, hpin, hformula, hR.aemeasurable_and_zero_provider.2, hDz]
    with M hdom hz hf hr0 hd0
  change ∀ i, M.val i 0 = 0 at hz
  apply reflected_graphs M (B₀ M) (Y₀ M) (R₀ M) (D₀ M) hdom
  · intro t
    change pinPath (rescaleBrownianPath (-1) (-1) _) t = _
    rw [pinPath_apply]
    change (-1 : ℝ) * M.val 0 ((-1 : ℝ) * t) -
      (-1 : ℝ) * M.val 0 ((-1 : ℝ) * 0) = _
    simp only [neg_one_mul, mul_zero, hz 0, sub_zero]
  · intro t
    rw [show Y₀ M = ym (StationaryOneLevel.originalPath M 1) from rfl, pinPath_apply]
    change 1 * (1 * M.val 1 ((-1 : ℝ) * t)) + 1 * t -
      (1 * (1 * M.val 1 ((-1 : ℝ) * 0)) + 1 * 0) = _
    simp only [one_mul, neg_one_mul, mul_zero, hz 1, add_zero, sub_zero]
  · intro t
    change pinPath (R M) t = _
    rw [pinPath_apply, hr0, sub_zero]
    exact (hf t).2
  · intro t
    change pinPath (D M) t = _
    rw [pinPath_apply, hd0, sub_zero]
    exact (hf t).1

end QueueLaw

universe u

/-- Independent Brownian queue inputs keep their joint law under residual
and departure; H, `thm:ocy`, product-law clause, from Z, `cor:Burke`.
The model-law dependency is specialized to sample spaces in `Type u`.
Dependencies: KH-PROVE-BF-MODELLAW and KH-PROVE-BF-TWO. -/
theorem queue_product_law_of_full_of_deps
    (h_model_law : ∀ {Ω : Type u} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (β : StationaryOneLevel.PositiveReal) (φ : ℝ → ℝ)
      (_ : StationaryOneLevel.is_mollifier φ)
      (B : Fin 2 → Ω → C(ℝ, ℝ))
      (_ : ∀ i, IsTwoSidedBrownianReal (B i) P)
      (_ : IndepFun (B 0) (B 1) P),
      ∃! μ : Measure (StationaryOneLevel.Model β φ),
        IsProbabilityMeasure μ ∧
        μ.map Subtype.val = P.map (fun ω i t => B i ω t) ∧
        (∀ i, IsTwoSidedBrownianReal (fun M => StationaryOneLevel.originalPath M i) μ) ∧
        IndepFun (fun M => StationaryOneLevel.originalPath M 0)
          (fun M => StationaryOneLevel.originalPath M 1) μ)
    (h_two_output : ∀ {β : PositiveReal} {φ : ℝ → ℝ}
      (P : Measure (StationaryOneLevel.Model β φ)) [IsProbabilityMeasure P]
      (_ : ∀ i, IsTwoSidedBrownianReal (fun M => StationaryOneLevel.originalPath M i) P)
      (_ : IndepFun (fun M => StationaryOneLevel.originalPath M 0)
        (fun M => StationaryOneLevel.originalPath M 1) P),
      ∃ R D : StationaryOneLevel.Model β φ → C(ℝ, ℝ),
        (∀ᵐ M ∂P, ∀ t : ℝ,
          D M t = StationaryOneLevel.F M 0 (-t) 0 - StationaryOneLevel.F M 0 0 0 + t ∧
          R M t = -StationaryOneLevel.originalPath M 0 (-t) +
            StationaryOneLevel.originalPath M 1 (-t) - StationaryOneLevel.F M 0 (-t) 0 +
              StationaryOneLevel.F M 0 0 0) ∧
        IsTwoSidedBrownianReal R P ∧ is_two_sided_brownian_with_drift D P 1 1 ∧
        IndepFun R D P)
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (β : PositiveTemperature) (a b : ℝ) (hab : a < b) (B Y : Ω → PinnedPath)
    (hB : is_two_sided_brownian_with_drift (fun ω => (B ω).val) P 1 a)
    (hY : is_two_sided_brownian_with_drift (fun ω => (Y ω).val) P 1 b)
    (hind : IndepFun B Y P) :
    ∃ R D : Ω → PinnedPath,
      (∀ᵐ ω ∂P, is_r β (B ω) (Y ω) (R ω) ∧ is_d β (B ω) (Y ω) (D ω)) ∧
      IdentDistrib (fun ω => (R ω, D ω)) (fun ω => (B ω, Y ω)) P P := by
  -- Normalize the drift gap and the corresponding queue temperature.
  let δ : PositiveTemperature := ⟨b - a, sub_pos.mpr hab⟩
  let θ : PositiveReal := ⟨β.val / δ.val, div_pos β.property δ.property⟩
  have htemperature : temperatureProduct θ δ = β := by
    apply Subtype.ext
    exact div_mul_cancel₀ β.val δ.property.ne'
  -- Realize two independent standard inputs on the product of the given sample space.
  let W : Ω → C(ℝ, ℝ) := fun ω => (B ω).val - linearDriftPath a
  have hW : IsTwoSidedBrownianReal W P := by
    simpa only [Real.sqrt_one, inv_one, one_smul] using hB.2
  have hleft := hW.comp_measurePreserving (measurePreserving_fst (μ := P) (ν := P))
  have hright := hW.comp_measurePreserving (measurePreserving_snd (μ := P) (ν := P))
  let paths : Fin 2 → Ω × Ω → C(ℝ, ℝ) := ![fun z => W z.1, fun z => W z.2]
  have hpaths : ∀ i, IsTwoSidedBrownianReal (paths i) (P.prod P) := by
    intro i
    fin_cases i
    · exact hleft
    · exact hright
  have hindpaths : IndepFun (paths 0) (paths 1) (P.prod P) :=
    indepFun_prod₀ hW.aemeasurable_and_zero_provider.1 hW.aemeasurable_and_zero_provider.1
  obtain ⟨φ, _⟩ := exists_realMollifier_provider 1 zero_lt_one
  have hφ : StationaryOneLevel.is_mollifier φ.toFun :=
    ⟨φ.smooth, φ.even, isCompact_Icc.of_isClosed_subset isClosed_closure φ.support_subset,
      φ.nonneg, φ.integrable, φ.integral_eq_one⟩
  obtain ⟨μ, hμ, _⟩ := h_model_law (P.prod P) θ φ.toFun hφ paths hpaths hindpaths
  let : IsProbabilityMeasure μ := hμ.1
  -- The full two-output law supplies the independent unit-gap reflected outputs.
  obtain ⟨Rraw, Draw, hformula, hRraw, hDraw, hrawind⟩ :=
    h_two_output μ hμ.2.2.1 hμ.2.2.2
  obtain ⟨B₀, Y₀, R₀, D₀, hB₀, hY₀, hR₀, hD₀, hi₀, ho₀, hg₀⟩ :=
    QueueLaw.unit_queue_pair μ hμ.2.2.1 hμ.2.2.2 Rraw Draw hformula hRraw hDraw hrawind
  -- H's simultaneous space-time scaling changes drifts 0,1 to a,b.
  let B' := fun M => tTransformPinned δ a (B₀ M)
  let Y' := fun M => tTransformPinned δ a (Y₀ M)
  let R' := fun M => tTransformPinned δ a (R₀ M)
  let D' := fun M => tTransformPinned δ a (D₀ M)
  have mt := (tTransform_measurable_provider δ a 0).2.1
  have hgap : δ.val * 1 + a = b := by dsimp only [δ]; ring
  have hB' : is_two_sided_brownian_with_drift (fun M => (B' M).val) μ 1 a := by
    simpa only [B', tTransformPinned, mul_zero, zero_add] using
      QueueLaw.brownian_tTransform μ _ 0 hB₀ δ a
  have hY' : is_two_sided_brownian_with_drift (fun M => (Y' M).val) μ 1 b := by
    simpa only [Y', tTransformPinned, hgap] using
      QueueLaw.brownian_tTransform μ _ 1 hY₀ δ a
  have hR' : is_two_sided_brownian_with_drift (fun M => (R' M).val) μ 1 a := by
    simpa only [R', tTransformPinned, mul_zero, zero_add] using
      QueueLaw.brownian_tTransform μ _ 0 hR₀ δ a
  have hD' : is_two_sided_brownian_with_drift (fun M => (D' M).val) μ 1 b := by
    simpa only [D', tTransformPinned, hgap] using
      QueueLaw.brownian_tTransform μ _ 1 hD₀ δ a
  have hgraph : ∀ᵐ M ∂μ, is_r β (B' M) (Y' M) (R' M) ∧ is_d β (B' M) (Y' M) (D' M) := by
    filter_upwards [hg₀] with M hM
    exact htemperature ▸ ⟨is_r_tTransform_provider θ δ a _ _ _ hM.1,
      is_d_tTransform_provider θ δ a _ _ _ hM.2⟩
  -- Independence upgrades the two Brownian marginal identities to joint identities.
  have hinput := (QueueLaw.identDistrib_pinned B' B a hB' hB).prodMk
    (QueueLaw.identDistrib_pinned Y' Y b hY' hY) (hi₀.comp mt mt) hind
  have houtput := (QueueLaw.identDistrib_pinned R' B' a hR' hB').prodMk
    (QueueLaw.identDistrib_pinned D' Y' b hD' hY') (ho₀.comp mt mt) (hi₀.comp mt mt)
  exact QueueLaw.transport_product_law P μ β B Y B' Y' R' D' hgraph houtput hinput

end PathLaws.StationaryOCY
