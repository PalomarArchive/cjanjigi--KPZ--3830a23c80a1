module

public import GreensCDRP.Frozen.KMG.KmgForwardNoncollisionEvent
public import GreensCDRP.KarlinMcGregor.CollisionSet
public import GreensCDRP.Polymer.Provider.P2PMarkovAux
public import PathLaws.Markov.KarlinMcGregorTest
public import PathLaws.Measure.OrderedProductDeterminant
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Path restriction and product integration in the proof of `prop:KMG`(i). -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory Set
open BoundedContinuousFunction
open scoped Topology

/-- The coordinate past used by the martingale in `eq:KMGmgsig`. -/
abbrev kmgPathPast {s t : ℝ} (u : Icc s t) : MeasurableSpace (Path s t) :=
  ⨆ v : {v : Icc s t // v ≤ u},
    (borel ℝ).comap (fun X : Path s t => X v.1)

/-- The coordinate past in `eq:KMGmgsig` is a sub-sigma-algebra of path Borel sets. -/
theorem kmgPathPast_le {s t : ℝ} (u : Icc s t) :
    kmgPathPast u ≤ (inferInstance : MeasurableSpace (Path s t)) :=
  iSup_le fun v => (ContinuousMap.measurable_eval v.1).comap_le

/-- The cut coordinate is measurable in the past in `eq:KMGmgsig`. -/
theorem kmgPathPast_eval {s t : ℝ} (u : Icc s t) :
    @Measurable _ _ (kmgPathPast u) inferInstance (fun X : Path s t => X u) :=
  Measurable.of_comap_le (le_iSup (fun v : {v : Icc s t // v ≤ u} =>
    (borel ℝ).comap (fun X : Path s t => X v.1)) ⟨u, le_rfl⟩)

/-- Restriction preserves each observed past in `eq:KMGmgsig`. -/
theorem kmgPathPast_restrict {s r t : ℝ} (hrt : r ≤ t) (u : Icc s r) :
    @Measurable _ _ (kmgPathPast (⟨u.1, u.2.1, u.2.2.trans hrt⟩ : Icc s t))
      (kmgPathPast u) (restrictPath le_rfl hrt) := by
  rw [measurable_iff_comap_le, MeasurableSpace.comap_iSup]
  refine iSup_le fun v => ?_
  rw [MeasurableSpace.comap_comp]
  exact le_iSup_of_le ⟨⟨v.1.1, v.1.2.1, v.1.2.2.trans hrt⟩, v.2⟩ le_rfl

/-- The initial past contains only the initial coordinate in `eq:KMGmgsig`. -/
theorem kmgPathPast_initial {s t : ℝ} (h : s ≤ t) :
    kmgPathPast (⟨s, le_rfl, h⟩ : Icc s t) =
      (borel ℝ).comap (fun X : Path s t => X ⟨s, le_rfl, h⟩) := by
  apply le_antisymm
  · refine iSup_le fun v => ?_
    have hv : v.1 = (⟨s, le_rfl, h⟩ : Icc s t) :=
      Subtype.ext (le_antisymm v.2 v.1.2.1)
    simp only [hv, le_refl]
  · exact (kmgPathPast_eval _).comap_le

/-- At the pinned initial endpoint in `eq:KMGmgsig`, conditioning gives the
unconditional expectation. -/
theorem kmg_condExp_initial {s t : ℝ} (h : s ≤ t) (Q : PathLaw s t)
    (y : ℝ) (hpin : ∀ᵐ X ∂Q.toMeasure, X ⟨s, le_rfl, h⟩ = y)
    (f : Path s t → ℝ) (_hf : Integrable f Q.toMeasure) :
    condExp (kmgPathPast ⟨s, le_rfl, h⟩) Q.toMeasure f =ᵐ[Q.toMeasure]
      fun _ => ∫ X, f X ∂Q.toMeasure := by
  have hfactor : Function.FactorsThrough
      (condExp (kmgPathPast (⟨s, le_rfl, h⟩ : Icc s t)) Q.toMeasure f)
      (fun X : Path s t => X ⟨s, le_rfl, h⟩) := by
    have hm := stronglyMeasurable_condExp
      (m := kmgPathPast (⟨s, le_rfl, h⟩ : Icc s t)) (μ := Q.toMeasure) (f := f)
    rw [kmgPathPast_initial h] at hm
    simpa only [kmgPathPast_initial h] using hm.factorsThrough
  obtain ⟨X₀, hX₀⟩ := hpin.exists
  have hc : condExp (kmgPathPast (⟨s, le_rfl, h⟩ : Icc s t)) Q.toMeasure f =ᵐ[Q.toMeasure]
      fun _ => condExp (kmgPathPast (⟨s, le_rfl, h⟩ : Icc s t)) Q.toMeasure f X₀ :=
    hpin.mono fun X hX => hfactor (hX.trans hX₀.symm)
  have hi : condExp (kmgPathPast (⟨s, le_rfl, h⟩ : Icc s t)) Q.toMeasure f X₀ =
      ∫ X, f X ∂Q.toMeasure := by
    have heq := integral_congr_ae hc
    rw [integral_condExp (kmgPathPast_le _), integral_const] at heq
    simpa only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] using heq.symm
  exact hc.trans (Eventually.of_forall fun _ => hi)

/-- Conditional predictions descend to a restricted path law in `eq:KMGmgsig`.
The proof tests the defining conditional-expectation identity on preimages. -/
theorem kmg_condExp_map {A B : Type*} [mA : MeasurableSpace A]
    [mB : MeasurableSpace B] (Q : ProbabilityMeasure A) (p : A → B)
    (hp : Measurable p) (a : MeasurableSpace A) (b : MeasurableSpace B)
    (ha : a ≤ mA) (hb : b ≤ mB) (hpast : @Measurable A B a b p) :
    letI : MeasurableSpace A := mA
    letI : MeasurableSpace B := mB
    ∀ (f g : B → ℝ), Integrable f (Q.toMeasure.map p) →
      @Measurable B ℝ b inferInstance g →
      Integrable g (Q.toMeasure.map p) →
      condExp a Q.toMeasure (f ∘ p) =ᵐ[Q.toMeasure] g ∘ p →
      condExp b (Q.toMeasure.map p) f =ᵐ[Q.toMeasure.map p] g := by
  let : MeasurableSpace A := mA
  let : MeasurableSpace B := mB
  intro f g hf hg hgi hce
  have hfi : Integrable (f ∘ p) Q.toMeasure :=
    (integrable_map_measure hf.aestronglyMeasurable hp.aemeasurable).mp hf
  apply (ae_eq_condExp_of_forall_setIntegral_eq hb hf
    (fun E _ _ => hgi.integrableOn) _ hg.stronglyMeasurable.aestronglyMeasurable).symm
  intro E hE _
  rw [setIntegral_map (hb E hE) hgi.aestronglyMeasurable hp.aemeasurable,
    setIntegral_map (hb E hE) hf.aestronglyMeasurable hp.aemeasurable]
  exact (setIntegral_congr_ae (ha _ (hpast hE))
    (hce.symm.mono fun _ hx _ => hx)).trans
    (setIntegral_condExp ha hfi (hpast hE))

/-- Product Fubini integrates the starting determinant in `eq:KMGmg2`.
Each Leibniz summand uses one integrable factor in each coordinate. -/
theorem kmg_integral_prod_mul_det {n : ℕ} (k : Fin n → ℝ → ℝ)
    (φ : Fin n → ℝ → ℝ)
    (h : ∀ i j, Integrable (fun x => φ j x * k i x) volume) :
    Integrable (fun w : Fin n → ℝ =>
      (∏ j, φ j (w j)) * Matrix.det (fun i j => k i (w j))) volume ∧
    (∫ w : Fin n → ℝ,
      (∏ j, φ j (w j)) * Matrix.det (fun i j => k i (w j))) =
      Matrix.det (fun i j => ∫ x, φ j x * k i x) := by
  classical
  let T := fun (σ : Equiv.Perm (Fin n)) (w : Fin n → ℝ) =>
    (Equiv.Perm.sign σ : ℝ) * ∏ j, (φ j (w j) * k (σ j) (w j))
  have heq (w : Fin n → ℝ) :
      (∏ j, φ j (w j)) * Matrix.det (fun i j => k i (w j)) = ∑ σ, T σ w := by
    change (∏ j, φ j (w j)) * (Matrix.of fun i j => k i (w j)).det = _
    rw [Matrix.det_apply', Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    dsimp only [T]
    simp only [Matrix.of_apply]
    rw [Finset.prod_mul_distrib]
    ring
  have hint (σ : Equiv.Perm (Fin n)) : Integrable (T σ) volume :=
    (Integrable.fintype_prod fun j => h (σ j) j).const_mul _
  constructor
  · simp_rw [heq]
    exact integrable_finsetSum _ fun σ _ => hint σ
  · simp_rw [heq]
    rw [integral_finsetSum _ fun σ _ => hint σ]
    change _ = (Matrix.of fun i j => ∫ x, φ j x * k i x).det
    rw [Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [show T σ = fun w : Fin n → ℝ =>
      (Equiv.Perm.sign σ : ℝ) * ∏ j, (φ j (w j) * k (σ j) (w j)) from rfl,
      integral_const_mul]
    simp only [Matrix.of_apply]
    exact congrArg (fun q : ℝ => (Equiv.Perm.sign σ : ℝ) * q)
      (integral_fintype_prod_volume_eq_prod (fun j x => φ j x * k (σ j) x))

/-- The one-time marginal in `eq:KMGmgsig` identifies a bounded continuous
prediction with its density integral, including both integrability conditions. -/
theorem kmg_integral_eval_density {s t : ℝ} (Q : PathLaw s t) (r : Icc s t)
    (k : ℝ → ℝ) (hk : Measurable k ∧ (∀ x, 0 ≤ k x) ∧ Integrable k volume)
    (hmap : Q.toMeasure.map (fun X => X r) =
      volume.withDensity (ENNReal.ofReal ∘ k)) (φ : ℝ →ᵇ ℝ) :
    Integrable (fun X => φ (X r)) Q.toMeasure ∧
      Integrable (fun x => φ x * k x) volume ∧
      (∫ X, φ (X r) ∂Q.toMeasure) = ∫ x, φ x * k x := by
  have he : Measurable (fun X : Path s t => X r) := ContinuousMap.measurable_eval r
  refine ⟨Integrable.of_bound (φ.continuous.measurable.comp he).aestronglyMeasurable
      ‖φ‖ (Eventually.of_forall fun X => φ.norm_coe_le_norm (X r)),
    hk.2.2.bdd_mul φ.continuous.measurable.aestronglyMeasurable
      (Eventually.of_forall fun x => φ.norm_coe_le_norm x), ?_⟩
  calc
    (∫ X, φ (X r) ∂Q.toMeasure) = ∫ x, φ x ∂Q.toMeasure.map (fun X => X r) :=
      (integral_map he.aemeasurable φ.continuous.measurable.aestronglyMeasurable).symm
    _ = ∫ x, φ x * k x := by
      rw [hmap, integral_withDensity_eq_integral_toReal_smul (f := ENNReal.ofReal ∘ k)
        hk.1.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      simp only [Function.comp_apply, ENNReal.toReal_ofReal (hk.2.1 _), smul_eq_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => mul_comm (k x) (φ x))

/-- The compact-test martingale, product Fubini, and the ordered-product
extension give the measure identity in `prop:KMG`(i). -/
theorem kmg_ordered_test_measure {n : ℕ} {s r : ℝ} (hsr : s < r)
    (Q : Fin n → PathLaw s r) (y : Fin n → ℝ) (hy : StrictMono y)
    (hpin : ∀ i, ∀ᵐ X ∂(Q i).toMeasure, X ⟨s, le_rfl, hsr.le⟩ = y i)
    (k : Fin n → ℝ → ℝ) (hk : ∀ i, Integrable (k i) volume)
    (hpred : ∀ φ : Fin n → ℝ → ℝ,
      (∀ j, Continuous (φ j) ∧ HasCompactSupport (φ j)) →
      (∀ i j, i < j → ∀ x ∈ tsupport (φ i), ∀ z ∈ tsupport (φ j), x < z) →
      ∃ g : Fin n → Icc s r → ℝ → ℝ,
        (∀ j, Continuous (fun p : Icc s r × ℝ => g j p.1 p.2)) ∧
        (∀ j, ∃ C : ℝ, ∀ u x, |g j u x| ≤ C) ∧
        (∀ j x, g j ⟨r, hsr.le, le_rfl⟩ x = φ j x) ∧
        (∀ i j (u : Icc s r),
          condExp (kmgPathPast u) (Q i).toMeasure
            (fun X => φ j (X ⟨r, hsr.le, le_rfl⟩)) =ᵐ[(Q i).toMeasure]
            fun X => g j u (X u)) ∧
        (∀ i j, g j ⟨s, le_rfl, hsr.le⟩ (y i) = ∫ x, φ j x * k i x)) :
    let A := {X : Fin n → Path s r | ∀ u : Icc s r, StrictMono (fun i => X i u)}
    let e := fun X : Fin n → Path s r => fun i => X i ⟨r, hsr.le, le_rfl⟩
    let N := ((Measure.pi (fun i => (Q i).toMeasure)).restrict A).map e
    MeasurableSet A ∧ ∀ B : Fin n → Set ℝ, MeasurableSet (univ.pi B) →
      (∀ i j, i < j → ∀ x ∈ B i, ∀ z ∈ B j, x < z) →
      IntegrableOn (fun w => Matrix.det (fun i j => k i (w j))) (univ.pi B) volume ∧
        (N (univ.pi B)).toReal = ∫ w in univ.pi B, Matrix.det (fun i j => k i (w j)) := by
  classical
  dsimp only
  let A := {X : Fin n → Path s r | ∀ u : Icc s r, StrictMono (fun i => X i u)}
  let e := fun X : Fin n → Path s r => fun i => X i ⟨r, hsr.le, le_rfl⟩
  let ν := Measure.pi (fun i => (Q i).toMeasure)
  let N := (ν.restrict A).map e
  have he : Measurable e := measurable_pi_iff.mpr fun i =>
    (ContinuousMap.measurable_eval _).comp (measurable_pi_apply i)
  have hA : MeasurableSet A := PathLaws.measurableSet_ordered_paths
  refine ⟨hA, PathLaws.measure_ordered_product_eq_integral_det N k hk ?_⟩
  intro φ hφ horder
  obtain ⟨g, hc, hb, hend, hce, hstart⟩ := hpred φ hφ horder
  have htest := PathLaws.karlin_mcgregor_test hsr Q y hy hpin φ
    (fun i j hij x hx z hz => horder i j hij x (subset_tsupport _ hx) z (subset_tsupport _ hz))
    g hc hb hend hce
  let f : (Fin n → ℝ) →ᵇ ℝ := ∏ j,
    (ofCompactSupport (φ j) (hφ j).1 (hφ j).2).compContinuous
      ⟨fun w => w j, continuous_apply j⟩
  have hf (w : Fin n → ℝ) : f w = ∏ j, φ j (w j) := by
    simp only [f, BoundedContinuousFunction.coe_prod, Finset.prod_apply,
      BoundedContinuousFunction.compContinuous_apply, ofCompactSupport]
    rfl
  have hff : (⇑f) = fun w => ∏ j, φ j (w j) := funext hf
  have hcross (i j : Fin n) : Integrable (fun x => φ j x * k i x) volume := by
    let b := ofCompactSupport (φ j) (hφ j).1 (hφ j).2
    exact (hk i).bdd_mul (hφ j).1.measurable.aestronglyMeasurable
      (Eventually.of_forall fun x => b.norm_coe_le_norm x)
  have hprod := kmg_integral_prod_mul_det k φ hcross
  refine ⟨by rw [← hff]; exact f.integrable N, hprod.1, ?_⟩
  -- Optional sampling gives the start determinant; Fubini supplies its integral form.
  calc
    (∫ w, ∏ j, φ j (w j) ∂N) =
        ∫ X, A.indicator (fun X => ∏ j, φ j (X j ⟨r, hsr.le, le_rfl⟩)) X ∂ν := by
      rw [show N = (ν.restrict A).map e from rfl,
        integral_map he.aemeasurable (by
          rw [← hff]; exact f.continuous.measurable.aestronglyMeasurable),
        ← integral_indicator hA]
    _ = Matrix.det (fun i j => g j ⟨s, le_rfl, hsr.le⟩ (y i)) := htest.2.2
    _ = Matrix.det (fun i j => ∫ x, φ j x * k i x) := by
      congr 1
      exact funext fun i => funext fun j => hstart i j
    _ = ∫ w : Fin n → ℝ, (∏ j, φ j (w j)) * Matrix.det (fun i j => k i (w j)) :=
      hprod.2.symm

end GreensCDRP
