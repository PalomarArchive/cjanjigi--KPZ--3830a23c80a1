module

public import KPZHorizon.Zhang.BurkeGaussSteinAux
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# Zhang's horizontal corner Stein identity and weighted Gaussian law

The vertex contraction and integration in Z `eq:global-Gaussian-Stein`,
followed by the weighted characterization in Z `rem:Stein-operators`.
The merged free-energy identities supply the expected derivative.
-/

open MeasureTheory ProbabilityTheory Filter Set
open PathLaws PathLaws.StationaryOneLevel GaussianAnalysis
open scoped Topology ENNReal NNReal

namespace KPZHorizon.Zhang

/-- The horizontal identity in Z `eq:global-Gaussian-Stein`, obtained by
integrating the vertex-prefix contraction over a mesh interval. -/
theorem corner_gaussian_stein_provider
    {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {p m : ℕ} (c : ℝ) (s t : Fin p → ℝ≥0)
    (hst : ∀ r, s r < t r) (a : Fin (m + 1) → ℝ)
    (ha : StrictMono a) (ha0 : a 0 = c) (test : CornerTest p m) (j : Fin m) :
    Integrable (fun M => lowerVariables M a j * test.val (cornerVariables M c s t a)) P ∧
    Integrable (fun M => cornerHorizontalPartial test j (cornerVariables M c s t a)) P ∧
    (∫ M, lowerVariables M a j * test.val (cornerVariables M c s t a) ∂P) =
      (a j.succ - a j.castSucc) *
        ∫ M, cornerHorizontalPartial test j (cornerVariables M c s t a) ∂P := by
  have _ := hst
  let y := GAUSS.vertices c s t a
  let k := GAUSS.levels p m
  let f := GAUSS.vertexTest test β.val
  have hn : 1 ≤ (m + 1) + (p + (p + 1)) := by omega
  -- The regular identity supplies every endpoint integrability guard.
  have hi (x : ℝ) : Integrable (fun M => test.val (cornerVariables M c s t a) * F M 0 x 0) P := by
    simpa only [f, y, k, GAUSS.vertexTest_eval _ c s t a ha0 test] using
      (free_energy_identity_regular_provider P hB hind hn y k f).1 x
  have hpartial := GAUSS.integrable_corner_partial P c s t a test j
  -- On the open interval the entrance kernel is the vertex-prefix indicator.
  have hder (x : ℝ) (hx : x ∈ Ioo (a j.castSucc) (a j.succ)) :
      HasDerivAt (fun u => ∫ M, test.val (cornerVariables M c s t a) * F M 0 u 0 ∂P)
        (∫ M, cornerHorizontalPartial test j (cornerVariables M c s t a) ∂P) x := by
    have hmark : ∀ r, k r = 0 → x ≠ y r := by
      intro r
      refine Fin.addCases (fun i hi => ?_) (fun i hi => ?_) r
      · simpa only [y, GAUSS.vertices, Fin.append_left] using GAUSS.mesh_ne a ha j x hx i
      · simp only [k, GAUSS.levels, Fin.append_right] at hi
        exact False.elim (by omega)
    obtain ⟨_, ht, hd⟩ := free_energy_identity_off_provider P hB hind hn y k f x hmark
    have he : (∑ r, ∫ M, testPartial f r (freeEnergyVector M 0 y k) *
        limitKernel M (k r) x (y r) ∂P) =
        ∫ M, cornerHorizontalPartial test j (cornerVariables M c s t a) ∂P := by
      rw [← integral_finsetSum _ (fun r _ => ht r)]
      exact integral_congr_ae (Eventually.of_forall fun M =>
        GAUSS.corner_kernel_contraction M c s t a ha ha0 test j x hx)
    simpa only [f, y, k, GAUSS.vertexTest_eval _ c s t a ha0 test, he] using hd
  -- Continuity at the two marked endpoints justifies the integration step.
  have hc := (GAUSS.corner_expected_continuous P hB hind c s t a ha0 test).2
  obtain ⟨x, hx, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun u => ∫ M, test.val (cornerVariables M c s t a) * F M 0 u 0 ∂P)
    (fun _ => ∫ M, cornerHorizontalPartial test j (cornerVariables M c s t a) ∂P)
    (ha j.castSucc_lt_succ) hc.continuousOn
    hder
  have heq : (∫ M, test.val (cornerVariables M c s t a) * F M 0 (a j.succ) 0 ∂P) -
      (∫ M, test.val (cornerVariables M c s t a) * F M 0 (a j.castSucc) 0 ∂P) =
      (a j.succ - a j.castSucc) *
        ∫ M, cornerHorizontalPartial test j (cornerVariables M c s t a) ∂P := by
    have h := (eq_div_iff (sub_ne_zero.mpr (ha j.castSucc_lt_succ).ne')).mp hslope
    exact h.symm.trans (mul_comm _ _)
  have hprod : Integrable (fun M => lowerVariables M a j *
      test.val (cornerVariables M c s t a)) P := by
    apply ((hi (a j.succ)).sub (hi (a j.castSucc))).congr
    exact Eventually.of_forall fun M => by dsimp only [lowerVariables, Pi.sub_apply]; ring
  refine ⟨hprod, hpartial, ?_⟩
  calc
    _ = ∫ M, test.val (cornerVariables M c s t a) * F M 0 (a j.succ) 0 -
        test.val (cornerVariables M c s t a) * F M 0 (a j.castSucc) 0 ∂P := by
      apply integral_congr_ae
      exact Eventually.of_forall fun M => by dsimp only [lowerVariables]; ring
    _ = _ := by rw [integral_sub (hi _) (hi _), heq]

namespace GAUSS

/-- Compact nonnegative complement weights preserve the scalar Gaussian
law by the finite-measure characterization; Z `rem:Stein-operators`. -/
theorem compact_weighted_gaussian {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {p m : ℕ} (c : ℝ) (s t : Fin p → ℝ≥0) (hst : ∀ r, s r < t r)
    (a : Fin (m + 1) → ℝ) (ha : StrictMono a) (ha0 : a 0 = c) (j : Fin m)
    (h : (((Fin p → ℝ) × ℝ) × ({i : Fin m // i ≠ j} → ℝ)) → ℝ)
    (hh : is_compact_c1_test {z | 0 < z.1.2} h) (hh0 : ∀ z, 0 ≤ h z) :
    Integrable (fun M => h ((splitCorner p m j (cornerVariables M c s t a)).1)) P ∧
    (P.withDensity (fun M => ENNReal.ofReal
      (h ((splitCorner p m j (cornerVariables M c s t a)).1)))).map
        (fun M => lowerVariables M a j) =
      ENNReal.ofReal (∫ M, h ((splitCorner p m j (cornerVariables M c s t a)).1) ∂P) •
        gaussianReal 0 ⟨a j.succ - a j.castSucc, (sub_pos.mpr (ha j.castSucc_lt_succ)).le⟩ := by
  let Z := fun M : Model β φ.toFun => splitCorner p m j (cornerVariables M c s t a)
  let X := fun M : Model β φ.toFun => lowerVariables M a j
  have hZm : Measurable Z := (splitCorner p m j).continuous.measurable.comp (measurable_cornerVariables c s t a)
  have hXm : Measurable X := hZm.snd
  have hhm : Measurable (fun M => h (Z M).1) := hh.1.continuous.measurable.comp hZm.fst
  obtain ⟨C, hC⟩ := hh.2.1.exists_bound_of_continuous hh.1.continuous
  have hhi : Integrable (fun M => h (Z M).1) P :=
    (integrable_const (μ := P) C).mono' hhm.aestronglyMeasurable
      (Eventually.of_forall fun M => hC _)
  let w := fun M => Real.toNNReal (h (Z M).1)
  have hwm : Measurable w := hhm.real_toNNReal
  have hwr (M : Model β φ.toFun) : (w M : ℝ) = h (Z M).1 := Real.coe_toNNReal _ (hh0 _)
  have hwi : Integrable (fun M => (w M : ℝ)) P := by simpa only [hwr] using hhi
  let ν := weightedLaw P X w hXm.aemeasurable hwm.aemeasurable
  let : IsFiniteMeasure ν := isFiniteMeasure_weightedLaw_provider P X w hXm.aemeasurable hwi
  -- The free-energy moments give the first moment of every bounded weighted law.
  have hF (u : ℝ) : Integrable (fun M => F M 0 u 0) P :=
    (free_energy_zero_memLp P hB hind u 0 2 (by norm_num)).integrable (by norm_num)
  have hXi : Integrable X P := (hF (a j.succ)).sub (hF (a j.castSucc))
  have hFirst : Integrable (fun x : ℝ => x) ν := by
    apply (integrable_weightedLaw_iff_provider P X w hXm.aemeasurable hwm.aemeasurable
      id measurable_id.aestronglyMeasurable).mpr
    simpa only [id_eq, hwr] using
      hXi.bdd_mul hhm.aestronglyMeasurable (Eventually.of_forall fun M => hC _)
  -- Apply the corner identity to the compact product of weight and scalar test.
  have hstein : satisfies_compact_stein_identity id 0
      ⟨a j.succ - a j.castSucc, (sub_pos.mpr (ha j.castSucc_lt_succ)).le⟩ ν := by
    intro f hf hfc
    obtain ⟨hL, hD, heq⟩ := corner_gaussian_stein_provider P hB hind c s t hst a ha ha0
      (tensorTest j h hh f hf hfc) j
    have hLP : Integrable (fun M => (w M : ℝ) * ((X M - 0) * f (X M))) P := by
      apply hL.congr
      exact Eventually.of_forall fun M => by
        dsimp only
        rw [tensorTest_eval, hwr]
        change X M * (h (Z M).1 * f (X M)) = h (Z M).1 * ((X M - 0) * f (X M))
        ring
    have hDP : Integrable (fun M => (w M : ℝ) * deriv f (X M)) P := by
      simpa only [tensorTest_partial, hwr, X, Z, splitCorner_apply, cornerVariables] using hD
    have hLν : Integrable (fun x : ℝ => (x - 0) * f x) ν :=
      (integrable_weightedLaw_iff_provider P X w hXm.aemeasurable hwm.aemeasurable _
        (((measurable_id.sub_const 0).mul hf.continuous.measurable).aestronglyMeasurable)).mpr hLP
    have hDν : Integrable (deriv f) ν :=
      (integrable_weightedLaw_iff_provider P X w hXm.aemeasurable hwm.aemeasurable _
        (hf.continuous_deriv le_rfl).aestronglyMeasurable).mpr hDP
    refine ⟨hLν, hDν, ?_⟩
    change (∫ x, (x - 0) * f x ∂weightedLaw P X w hXm.aemeasurable hwm.aemeasurable) =
      (a j.succ - a j.castSucc) * ∫ x, deriv f x ∂weightedLaw P X w hXm.aemeasurable hwm.aemeasurable
    rw [(integral_weightedLaw_provider P X w hXm.aemeasurable hwm.aemeasurable _ hLν).2,
      (integral_weightedLaw_provider P X w hXm.aemeasurable hwm.aemeasurable _ hDν).2]
    convert heq using 1
    · apply integral_congr_ae
      exact Eventually.of_forall fun M => by
        dsimp only
        rw [tensorTest_eval, hwr]
        change h (Z M).1 * ((X M - 0) * f (X M)) = X M * (h (Z M).1 * f (X M))
        ring
    · congr 1
      exact integral_congr_ae (Eventually.of_forall fun M => by
        dsimp only
        rw [hwr, tensorTest_partial]
        rfl)
  have heq := eq_smul_gaussianReal_of_compact_stein_provider ν 0 _ hFirst hstein
  rw [weightedLaw_univ_provider P X w hXm.aemeasurable hwi] at heq
  simp only [hwr] at heq
  refine ⟨hhi, ?_⟩
  exact heq

/-- Compact complement weights identify the full two-block product law;
Z `rem:Stein-operators`, using its compact-test approximation argument. -/
theorem corner_coordinate_product {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {p m : ℕ} (c : ℝ) (s t : Fin p → ℝ≥0) (hst : ∀ r, s r < t r)
    (a : Fin (m + 1) → ℝ) (ha : StrictMono a) (ha0 : a 0 = c) (j : Fin m) :
    P.map (fun M => splitCorner p m j (cornerVariables M c s t a)) =
      ((P.map (fun M => splitCorner p m j (cornerVariables M c s t a))).map Prod.fst).prod
        (gaussianReal 0 ⟨a j.succ - a j.castSucc, (sub_pos.mpr (ha j.castSucc_lt_succ)).le⟩) := by
  let Z := fun M : Model β φ.toFun => splitCorner p m j (cornerVariables M c s t a)
  let μ := P.map Z
  let v : ℝ≥0 := ⟨a j.succ - a j.castSucc, (sub_pos.mpr (ha j.castSucc_lt_succ)).le⟩
  let γ := gaussianReal 0 v
  have hZm : Measurable Z := (splitCorner p m j).continuous.measurable.comp (measurable_cornerVariables c s t a)
  let U : Set (((Fin p → ℝ) × ℝ) × ({i : Fin m // i ≠ j} → ℝ)) := {z | 0 < z.1.2}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_fst.snd
  have hdom : ∀ᵐ z ∂μ, z.1 ∈ U ∧ z.2 ∈ (univ : Set ℝ) := by
    apply (ae_map_iff hZm.aemeasurable (hU.measurableSet.prod MeasurableSet.univ)).mpr
    exact Eventually.of_forall fun M => ⟨(vertical_ratio_provider M 0 c).1, mem_univ _⟩
  change μ = (μ.map Prod.fst).prod γ
  apply eq_prod_of_compact_weighted_laws_aux U univ hU isOpen_univ μ γ hdom
    (Eventually.of_forall fun _ => mem_univ _)
  intro h hh hn
  obtain ⟨hi, he⟩ := compact_weighted_gaussian P hB hind c s t hst a ha ha0 j h hh hn
  have hμh : Integrable (fun z => h z.1) μ :=
    (integrable_map_measure (hh.1.continuous.comp continuous_fst).aestronglyMeasurable
      hZm.aemeasurable).mpr hi
  refine ⟨hμh, ?_⟩
  rw [weightedLaw_map_comp P Z Prod.snd (fun z => Real.toNNReal (h z.1))
    hZm measurable_snd (hh.1.continuous.comp continuous_fst).measurable.real_toNNReal]
  rw [integral_map hZm.aemeasurable hμh.aestronglyMeasurable]
  exact he

end GAUSS

/-- Bounded nonnegative Borel weights of the complementary variables leave
one lower increment Gaussian, with its original variance and weighted mass;
Z `rem:Stein-operators`. -/
theorem corner_weighted_gaussian_provider {β : PositiveReal} {φ : RealMollifier}
    (P : Measure (Model β φ.toFun)) [IsProbabilityMeasure P]
    (hB : ∀ i, IsTwoSidedBrownianReal (fun M => originalPath M i) P)
    (hind : IndepFun (fun M => originalPath M 0) (fun M => originalPath M 1) P)
    {p m : ℕ} (c : ℝ) (s t : Fin p → ℝ≥0)
    (hst : ∀ r, s r < t r) (a : Fin (m + 1) → ℝ)
    (ha : StrictMono a) (ha0 : a 0 = c) (j : Fin m)
    (h : (((Fin p → ℝ) × ℝ) × ({i : Fin m // i ≠ j} → ℝ)) → ℝ)
    (hh : Measurable h) (hh0 : ∀ z, 0 ≤ h z) (hhb : ∃ C : ℝ, ∀ z, h z ≤ C) :
    Integrable (fun M => h ((upperVariables M c s t, G M 0 c),
      fun i => lowerVariables M a i.val)) P ∧
    (P.withDensity (fun M => ENNReal.ofReal (h ((upperVariables M c s t, G M 0 c),
      fun i => lowerVariables M a i.val)))).map (fun M => lowerVariables M a j) =
      ENNReal.ofReal (∫ M, h ((upperVariables M c s t, G M 0 c),
        fun i => lowerVariables M a i.val) ∂P) •
      gaussianReal 0 ⟨a j.succ - a j.castSucc, (sub_pos.mpr (ha j.castSucc_lt_succ)).le⟩ := by
  let Z := fun M : Model β φ.toFun => GAUSS.splitCorner p m j (cornerVariables M c s t a)
  let μ := P.map Z
  let v : ℝ≥0 := ⟨a j.succ - a j.castSucc, (sub_pos.mpr (ha j.castSucc_lt_succ)).le⟩
  let γ := gaussianReal 0 v
  have hZm : Measurable Z := (GAUSS.splitCorner p m j).continuous.measurable.comp
    (measurable_cornerVariables c s t a)
  have hprod : μ = (μ.map Prod.fst).prod
      (gaussianReal 0 ⟨a j.succ - a j.castSucc, (sub_pos.mpr (ha j.castSucc_lt_succ)).le⟩) :=
    GAUSS.corner_coordinate_product P hB hind c s t hst a ha ha0 j
  obtain ⟨C, hC⟩ := hhb
  have hhi : Integrable (fun z => h z.1) μ :=
    (integrable_const (μ := μ) C).mono' (hh.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hh0 _)]
        exact hC _)
  have hi : Integrable (fun M => h (Z M).1) P :=
    (integrable_map_measure (hh.comp measurable_fst).aestronglyMeasurable hZm.aemeasurable).mp hhi
  -- The density mass is the guarded expectation, including when it is zero.
  have hmass : ((μ.map Prod.fst).withDensity (fun z => ENNReal.ofReal (h z))) univ =
      ENNReal.ofReal (∫ z, h z.1 ∂μ) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_map hh.ennreal_ofReal measurable_fst,
      ← ofReal_integral_eq_lintegral_ofReal hhi (Eventually.of_forall fun z => hh0 z.1)]
  let : IsFiniteMeasure ((μ.map Prod.fst).withDensity (fun z => ENNReal.ofReal (h z))) :=
    ⟨by rw [hmass]; exact ENNReal.ofReal_lt_top⟩
  have hγ : IsProbabilityMeasure γ := instIsProbabilityMeasureGaussianReal 0 v
  -- Weight the first factor of the product law and project onto the second.
  have hweighted : (μ.withDensity (fun z => ENNReal.ofReal (h z.1))).map Prod.snd =
      ENNReal.ofReal (∫ z, h z.1 ∂μ) •
        gaussianReal 0 ⟨a j.succ - a j.castSucc, (sub_pos.mpr (ha j.castSucc_lt_succ)).le⟩ := by
    change (μ.withDensity (fun z => ENNReal.ofReal (h z.1))).map Prod.snd = _ • γ
    conv_lhs => rw [hprod]
    rw [← prod_withDensity_left hh.ennreal_ofReal, Measure.map_snd_prod, hmass]
  have hchange := weightedLaw_map_comp P Z Prod.snd (fun z => Real.toNNReal (h z.1))
    hZm measurable_snd (hh.comp measurable_fst).real_toNNReal
  change (μ.withDensity (fun z => ENNReal.ofReal (h z.1))).map Prod.snd =
    (P.withDensity (fun M => ENNReal.ofReal (h (Z M).1))).map (fun M => lowerVariables M a j) at hchange
  change Integrable (fun M => h (Z M).1) P ∧
    (P.withDensity (fun M => ENNReal.ofReal (h (Z M).1))).map (fun M => lowerVariables M a j) = _
  refine ⟨hi, ?_⟩
  rw [← hchange, hweighted, integral_map hZm.aemeasurable hhi.aestronglyMeasurable]
  simp only [Z, GAUSS.splitCorner_apply, cornerVariables]

end KPZHorizon.Zhang
