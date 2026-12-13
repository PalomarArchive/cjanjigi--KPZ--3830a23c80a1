module

public import GreensCDRP.KarlinMcGregor.StochasticOrderGridAux
public import GreensCDRP.Polymer.OneSidedConditioning
import GreensCDRP.Polymer.Provider.M2MExistsUnique

/-! The joint finite-dimensional conditioning induction in `prop:stochmon`, with D8. -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal

universe u

/-- Polymer grid expectations are ordered by the D8 induction in `prop:stochmon`. -/
theorem polymer_stochastic_order_grid_ae
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (s t : ℝ) (h : s < t) (β : ℝ),
      (∀ (ζ : ↥icm) (y₁ y₂ : ℝ), y₁ < y₂ →
        ∀ F₁ F₂ : PathLaw s t,
          (∃ Q, IsM2MPolymer (Z ω) β s t h
            (Measure.dirac y₁) ζ.1 Q F₁) →
          (∃ Q, IsM2MPolymer (Z ω) β s t h
            (Measure.dirac y₂) ζ.1 Q F₂) →
          ∀ (k : ℕ) (τ : Fin k → ↥(Ioo s t)), StrictMono τ →
          ∀ f : (Fin k → ℝ) → ℝ, Measurable f → Monotone f →
            (∃ C : ℝ, ∀ v, |f v| ≤ C) →
            let F := fun X : Path s t =>
              f (fun i => X ⟨(τ i).1, (τ i).2.1.le, (τ i).2.2.le⟩)
            Integrable F F₁.toMeasure ∧ Integrable F F₂.toMeasure ∧
              (∫ X, F X ∂F₁.toMeasure) ≤ ∫ X, F X ∂F₂.toMeasure) ∧
      (∀ (μ : ↥icm) (x₁ x₂ : ℝ), x₁ < x₂ →
        ∀ B₁ B₂ : PathLaw s t,
          (∃ Q, IsM2MPolymer (Z ω) β s t h
            μ.1 (Measure.dirac x₁) Q B₁) →
          (∃ Q, IsM2MPolymer (Z ω) β s t h
            μ.1 (Measure.dirac x₂) Q B₂) →
          ∀ (k : ℕ) (τ : Fin k → ↥(Ioo s t)), StrictMono τ →
          ∀ f : (Fin k → ℝ) → ℝ, Measurable f → Monotone f →
            (∃ C : ℝ, ∀ v, |f v| ≤ C) →
            let F := fun X : Path s t =>
              f (fun i => X ⟨(τ i).1, (τ i).2.1.le, (τ i).2.2.le⟩)
            Integrable F B₁.toMeasure ∧ Integrable F B₂.toMeasure ∧
              (∫ X, F X ∂B₁.toMeasure) ≤ ∫ X, F X ∂B₂.toMeasure) := by
  classical
  filter_upwards [polymer_stochastic_order_one_point_ae Ω P W hW Z hZ,
    m2mPolymer_condExp_prefix_ae Ω P W hW Z hZ, m2mPolymer_condExp_suffix_ae Ω P W hW Z hZ,
    existsUnique_p2pPolymer_ae_provider Ω P W hW Z hZ,
    isP2PPolymer_pins_ae Ω P W hW Z hZ,
    existsUnique_m2mPolymer_ae_provider Ω P W hW Z hZ]
    with ω hone hprefix hsuffix hex hpins hmix
  have hdirac (a : ℝ) : Measure.dirac a ∈ icm := by
    refine ⟨Measure.dirac_ne_zero, ?_⟩
    intro c _
    rw [lintegral_dirac]
    exact ENNReal.ofReal_lt_top
  -- Two Dirac boundaries give the same characterized point-to-point law.
  have hasM (β a b v w : ℝ) (hab : a < b) (R : PathLaw a b)
      (hR : IsP2PPolymer (Z ω) β a v b w hab R) :
      ∃ H, IsM2MPolymer (Z ω) β a b hab (Measure.dirac v) (Measure.dirac w) H R := by
    choose H hH using fun v w => (hex a v b w β hab).exists
    have hPair : (Measure.dirac v, Measure.dirac w) ∈ icmm 4 :=
      (Provider.dirac_endpoints_mem_icmm v w (Measure.dirac w) (Measure.dirac v)
        (hdirac w) (hdirac v) 4).2
    obtain ⟨M, hM, _⟩ := hmix β a b hab (Measure.dirac v) (Measure.dirac w) hPair H hH
    have heq : M = R := (eq_p2p_of_isM2MPolymer_dirac hM).trans
      ((hex a v b w β hab).unique (hH v w) hR)
    exact ⟨H, heq ▸ hM⟩
  have hind : ∀ k : ℕ, ∀ (s t : ℝ) (h : s < t) (β : ℝ),
      (∀ (ζ : ↥icm) (y₁ y₂ : ℝ), y₁ < y₂ →
        ∀ F₁ F₂ : PathLaw s t,
          (∃ Q, IsM2MPolymer (Z ω) β s t h
            (Measure.dirac y₁) ζ.1 Q F₁) →
          (∃ Q, IsM2MPolymer (Z ω) β s t h
            (Measure.dirac y₂) ζ.1 Q F₂) →
          ∀ (τ : Fin k → ↥(Ioo s t)), StrictMono τ →
          ∀ f : (Fin k → ℝ) → ℝ, Measurable f → Monotone f →
            (∃ C : ℝ, ∀ v, |f v| ≤ C) →
            let F := fun X : Path s t =>
              f (fun i => X ⟨(τ i).1, (τ i).2.1.le, (τ i).2.2.le⟩)
            Integrable F F₁.toMeasure ∧ Integrable F F₂.toMeasure ∧
              (∫ X, F X ∂F₁.toMeasure) ≤ ∫ X, F X ∂F₂.toMeasure) ∧
      (∀ (μ : ↥icm) (x₁ x₂ : ℝ), x₁ < x₂ →
        ∀ B₁ B₂ : PathLaw s t,
          (∃ Q, IsM2MPolymer (Z ω) β s t h
            μ.1 (Measure.dirac x₁) Q B₁) →
          (∃ Q, IsM2MPolymer (Z ω) β s t h
            μ.1 (Measure.dirac x₂) Q B₂) →
          ∀ (τ : Fin k → ↥(Ioo s t)), StrictMono τ →
          ∀ f : (Fin k → ℝ) → ℝ, Measurable f → Monotone f →
            (∃ C : ℝ, ∀ v, |f v| ≤ C) →
            let F := fun X : Path s t =>
              f (fun i => X ⟨(τ i).1, (τ i).2.1.le, (τ i).2.2.le⟩)
            Integrable F B₁.toMeasure ∧ Integrable F B₂.toMeasure ∧
              (∫ X, F X ∂B₁.toMeasure) ≤ ∫ X, F X ∂B₂.toMeasure) := by
    intro k
    induction k with
    | zero =>
      intro s t h β
      have hempty (Q R : PathLaw s t) (τ : Fin 0 → ↥(Ioo s t))
          (f : (Fin 0 → ℝ) → ℝ) :
          let F := fun X : Path s t =>
            f (fun i => X ⟨(τ i).1, (τ i).2.1.le, (τ i).2.2.le⟩)
          Integrable F Q.toMeasure ∧ Integrable F R.toMeasure ∧
            (∫ X, F X ∂Q.toMeasure) ≤ ∫ X, F X ∂R.toMeasure := by
        have he (X : Path s t) :
            f (fun i => X ⟨(τ i).1, (τ i).2.1.le, (τ i).2.2.le⟩) = f Fin.elim0 :=
          congrArg f (Subsingleton.elim _ _)
        dsimp only
        simp only [he, integrable_const, integral_const, probReal_univ, one_smul,
          le_refl, and_self]
      constructor
      · intro ζ a b _ Q R _ _ τ _ f _ _ _
        exact hempty Q R τ f
      · intro μ a b _ Q R _ _ τ _ f _ _ _
        exact hempty Q R τ f
    | succ k ih =>
      intro s t h β
      constructor
      · intro ζ a b hab Q₁ Q₂ hQ₁ hQ₂ τ hτ f hf hm hb
        -- Forward conditioning retains the last observation.
        let r := (τ (Fin.last k)).1
        have hsr : s < r := (τ (Fin.last k)).2.1
        have hrt : r < t := (τ (Fin.last k)).2.2
        let σ : Fin k → ↥(Ioo s r) := fun i =>
          ⟨(τ i.castSucc).1, (τ i.castSucc).2.1, hτ (Fin.castSucc_lt_last i)⟩
        have hσ : StrictMono σ := fun i j hij => hτ (Fin.castSucc_lt_castSucc_iff.mpr hij)
        choose R hR using fun y z : ℝ => (hex s y r z β hsr).exists
        have hRM (y z : ℝ) := hasM β s r y z hsr (R y z) (hR y z)
        let F : Path s r → ℝ := fun X => f (Fin.snoc
          (fun i => X ⟨(σ i).1, (σ i).2.1.le, (σ i).2.2.le⟩) (X ⟨r, hsr.le, le_rfl⟩))
        have hFm : Measurable F := by
          apply hf.comp
          apply Measurable.of_eval
          intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa only [Fin.snoc_last] using
              (ContinuousMap.measurable_eval (⟨r, hsr.le, le_rfl⟩ : ↥(Icc s r)))
          · simpa only [Fin.snoc_castSucc] using
              (ContinuousMap.measurable_eval
                (⟨(σ j).1, (σ j).2.1.le, (σ j).2.2.le⟩ : ↥(Icc s r)))
        have hFb : ∃ C : ℝ, ∀ X, |F X| ≤ C := hb.imp fun _ hC X => hC _
        let g (y z : ℝ) := pathExpectation (R y z) F
        have hslice (y z : ℝ) : g y z = ∫ X, f (Fin.snoc
            (fun i => X ⟨(σ i).1, (σ i).2.1.le, (σ i).2.2.le⟩) z) ∂(R y z).toMeasure := by
          have hp : ∀ᵐ X ∂(R y z).toMeasure, X ⟨r, hsr.le, le_rfl⟩ = z :=
            (mem_ae_iff_prob_eq_one (measurableSet_eq_fun
              (ContinuousMap.measurable_eval _) measurable_const)).mpr
                (hpins β s y r z hsr (R y z) (hR y z)).2
          apply integral_congr_ae
          filter_upwards [hp] with X hX
          change f (Fin.snoc _ (X ⟨r, hsr.le, le_rfl⟩)) = _
          rw [hX]
        have hsm (z : ℝ) : Measurable (fun v : Fin k → ℝ => f (Fin.snoc v z)) := by
          apply hf.comp
          apply Measurable.of_eval
          intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa only [Fin.snoc_last] using (measurable_const (a := z) :
              Measurable (fun _ : Fin k → ℝ => z))
          · simpa only [Fin.snoc_castSucc] using
              (measurable_pi_apply j : Measurable (fun v : Fin k → ℝ => v j))
        have hsmono (z : ℝ) : Monotone (fun v : Fin k → ℝ => f (Fin.snoc v z)) := by
          intro v w hvw
          apply hm
          intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · simp only [Fin.snoc_last, le_refl]
          · simpa only [Fin.snoc_castSucc] using hvw j
        have hsb (z : ℝ) : ∃ C : ℝ, ∀ v : Fin k → ℝ, |f (Fin.snoc v z)| ≤ C :=
          hb.imp fun _ hC v => hC _
        obtain ⟨hI₁, _, hg₁, _, hc₁⟩ := hprefix β s r t hsr hrt
          ⟨Measure.dirac a, hdirac a⟩ ζ Q₁ hQ₁ (R a) (hRM a) F hFm hFb
        obtain ⟨hI₂, _, _, hG₂, hc₂⟩ := hprefix β s r t hsr hrt
          ⟨Measure.dirac b, hdirac b⟩ ζ Q₂ hQ₂ (R b) (hRM b) F hFm hFb
        have hF (X : Path s t) : F (restrictPath le_rfl hrt.le X) =
            f (fun i => X ⟨(τ i).1, (τ i).2.1.le, (τ i).2.2.le⟩) := by
          apply congrArg f
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [Fin.snoc_last]; rfl
          · rw [Fin.snoc_castSucc]; rfl
        have hcut : (⨆ v : {v : ↥(Icc s t) // (⟨r, hsr.le, hrt.le⟩ : ↥(Icc s t)) ≤ v},
            (borel ℝ).comap (fun X : Path s t => X v.1)) ≤
              (inferInstance : MeasurableSpace (Path s t)) :=
          iSup_le fun v => (ContinuousMap.measurable_eval v.1).comap_le
        have hE₁ := (integral_condExp (μ := Q₁.toMeasure)
          (f := fun X => F (restrictPath le_rfl hrt.le X)) hcut).symm.trans (integral_congr_ae hc₁)
        have hE₂ := (integral_condExp (μ := Q₂.toMeasure)
          (f := fun X => F (restrictPath le_rfl hrt.le X)) hcut).symm.trans (integral_congr_ae hc₂)
        simp only [hF] at hI₁ hI₂ hE₁ hE₂
        -- The forward induction hypothesis compares the two conditional functions.
        have hcompare (z : ℝ) : g a z ≤ g b z := by
          rw [hslice, hslice]
          exact ((ih s r hsr β).1 ⟨Measure.dirac z, hdirac z⟩ a b hab
            (R a z) (R b z) (hRM a z) (hRM b z) σ hσ
            (fun v => f (Fin.snoc v z)) (hsm z) (hsmono z) (hsb z)).2.2
        -- The backward induction hypothesis makes the retained function increasing.
        have hgm : Monotone (g a) := by
          intro z w hzw
          rcases lt_or_eq_of_le hzw with hlt | rfl
          · rw [hslice, hslice]
            have hstep := ((ih s r hsr β).2 ⟨Measure.dirac a, hdirac a⟩ z w hlt
              (R a z) (R a w) (hRM a z) (hRM a w) σ hσ
              (fun v => f (Fin.snoc v z)) (hsm z) (hsmono z) (hsb z)).2.2
            refine hstep.trans (integral_mono
              (integrable_grid_test (R a w) _ _ (hsm z) (hsb z))
              (integrable_grid_test (R a w) _ _ (hsm w) (hsb w)) ?_)
            intro X
            apply hm
            intro i
            refine Fin.lastCases ?_ (fun j => ?_) i
            · simpa only [Fin.snoc_last] using hzw
            · simp only [Fin.snoc_castSucc, le_refl]
          · exact le_rfl
        have hgb : ∃ C : ℝ, ∀ z, |g a z| ≤ C := by
          obtain ⟨C, hC⟩ := hFb
          refine ⟨C, fun z => ?_⟩
          simpa only [g, pathExpectation, Real.norm_eq_abs, probReal_univ, mul_one] using
            (norm_integral_le_of_norm_le_const (μ := (R a z).toMeasure) (f := F) (C := C)
              (Eventually.of_forall fun X => by
                simpa only [Real.norm_eq_abs] using hC X))
        -- The one-point order finishes the outer expectation comparison.
        refine ⟨hI₁, hI₂, hE₁.trans_le ?_⟩
        refine ((hone β s r t hsr hrt ζ ζ a b hab).1 Q₁ Q₂ hQ₁ hQ₂
          (g a) hg₁ hgm hgb).2.2.trans ?_
        refine (integral_mono ?_ hG₂ (fun X => hcompare _)).trans_eq hE₂.symm
        exact Integrable.of_bound
          (hg₁.comp (ContinuousMap.measurable_eval _)).aestronglyMeasurable
          hgb.choose (Eventually.of_forall fun X => by
            rw [Real.norm_eq_abs]; exact hgb.choose_spec _)
      · intro μ a b hab Q₁ Q₂ hQ₁ hQ₂ τ hτ f hf hm hb
        -- Backward conditioning retains the first observation.
        let r := (τ 0).1
        have hsr : s < r := (τ 0).2.1
        have hrt : r < t := (τ 0).2.2
        let σ : Fin k → ↥(Ioo r t) := fun i =>
          ⟨(τ i.succ).1, hτ (Fin.succ_pos i), (τ i.succ).2.2⟩
        have hσ : StrictMono σ := fun i j hij => hτ (Fin.succ_lt_succ_iff.mpr hij)
        choose R hR using fun y z : ℝ => (hex r y t z β hrt).exists
        have hRM (y z : ℝ) := hasM β r t y z hrt (R y z) (hR y z)
        let F : Path r t → ℝ := fun X => f (Fin.cons (X ⟨r, le_rfl, hrt.le⟩)
          (fun i => X ⟨(σ i).1, (σ i).2.1.le, (σ i).2.2.le⟩))
        have hFm : Measurable F := by
          apply hf.comp
          apply Measurable.of_eval
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact ContinuousMap.measurable_eval _
          · exact ContinuousMap.measurable_eval _
        have hFb : ∃ C : ℝ, ∀ X, |F X| ≤ C := hb.imp fun _ hC X => hC _
        let g (y z : ℝ) := pathExpectation (R z y) F
        have hslice (y z : ℝ) : g y z = ∫ X, f (Fin.cons z
            (fun i => X ⟨(σ i).1, (σ i).2.1.le, (σ i).2.2.le⟩)) ∂(R z y).toMeasure := by
          have hp : ∀ᵐ X ∂(R z y).toMeasure, X ⟨r, le_rfl, hrt.le⟩ = z :=
            (mem_ae_iff_prob_eq_one (measurableSet_eq_fun
              (ContinuousMap.measurable_eval _) measurable_const)).mpr
                (hpins β r z t y hrt (R z y) (hR z y)).1
          apply integral_congr_ae
          filter_upwards [hp] with X hX
          change f (Fin.cons (X ⟨r, le_rfl, hrt.le⟩) _) = _
          rw [hX]
        have hsm (z : ℝ) : Measurable (fun v : Fin k → ℝ => f (Fin.cons z v)) := by
          apply hf.comp
          apply Measurable.of_eval
          intro i
          refine Fin.cases ?_ (fun j => ?_) i
          · exact measurable_const
          · exact measurable_pi_apply _
        have hsmono (z : ℝ) : Monotone (fun v : Fin k → ℝ => f (Fin.cons z v)) := by
          intro v w hvw
          exact hm (Fin.cons_le_cons.mpr ⟨le_rfl, hvw⟩)
        have hsb (z : ℝ) : ∃ C : ℝ, ∀ v : Fin k → ℝ, |f (Fin.cons z v)| ≤ C :=
          hb.imp fun _ hC v => hC _
        obtain ⟨hI₁, _, hg₁, _, hc₁⟩ := hsuffix β s r t hsr hrt
          μ ⟨Measure.dirac a, hdirac a⟩ Q₁ hQ₁ (fun z => R z a) (fun z => hRM z a) F hFm hFb
        obtain ⟨hI₂, _, _, hG₂, hc₂⟩ := hsuffix β s r t hsr hrt
          μ ⟨Measure.dirac b, hdirac b⟩ Q₂ hQ₂ (fun z => R z b) (fun z => hRM z b) F hFm hFb
        have hF (X : Path s t) : F (restrictPath hsr.le le_rfl X) =
            f (fun i => X ⟨(τ i).1, (τ i).2.1.le, (τ i).2.2.le⟩) := by
          apply congrArg f
          funext i
          refine Fin.cases ?_ (fun j => ?_) i <;> rfl
        have hcut : (⨆ v : {v : ↥(Icc s t) // v ≤ (⟨r, hsr.le, hrt.le⟩ : ↥(Icc s t))},
            (borel ℝ).comap (fun X : Path s t => X v.1)) ≤
              (inferInstance : MeasurableSpace (Path s t)) :=
          iSup_le fun v => (ContinuousMap.measurable_eval v.1).comap_le
        have hE₁ := (integral_condExp (μ := Q₁.toMeasure)
          (f := fun X => F (restrictPath hsr.le le_rfl X)) hcut).symm.trans (integral_congr_ae hc₁)
        have hE₂ := (integral_condExp (μ := Q₂.toMeasure)
          (f := fun X => F (restrictPath hsr.le le_rfl X)) hcut).symm.trans (integral_congr_ae hc₂)
        simp only [hF] at hI₁ hI₂ hE₁ hE₂
        -- Compare terminal endpoints by the backward induction hypothesis.
        have hcompare (z : ℝ) : g a z ≤ g b z := by
          rw [hslice, hslice]
          exact ((ih r t hrt β).2 ⟨Measure.dirac z, hdirac z⟩ a b hab
            (R z a) (R z b) (hRM z a) (hRM z b) σ hσ
            (fun v => f (Fin.cons z v)) (hsm z) (hsmono z) (hsb z)).2.2
        -- The forward induction hypothesis makes the retained function increasing.
        have hgm : Monotone (g a) := by
          intro z w hzw
          rcases lt_or_eq_of_le hzw with hlt | rfl
          · rw [hslice, hslice]
            have hstep := ((ih r t hrt β).1 ⟨Measure.dirac a, hdirac a⟩ z w hlt
              (R z a) (R w a) (hRM z a) (hRM w a) σ hσ
              (fun v => f (Fin.cons z v)) (hsm z) (hsmono z) (hsb z)).2.2
            refine hstep.trans (integral_mono
              (integrable_grid_test (R w a) _ _ (hsm z) (hsb z))
              (integrable_grid_test (R w a) _ _ (hsm w) (hsb w)) ?_)
            intro X
            exact hm (Fin.cons_le_cons.mpr ⟨hzw, le_rfl⟩)
          · exact le_rfl
        have hgb : ∃ C : ℝ, ∀ z, |g a z| ≤ C := by
          obtain ⟨C, hC⟩ := hFb
          refine ⟨C, fun z => ?_⟩
          simpa only [g, pathExpectation, Real.norm_eq_abs, probReal_univ, mul_one] using
            (norm_integral_le_of_norm_le_const (μ := (R z a).toMeasure) (f := F) (C := C)
              (Eventually.of_forall fun X => by
                simpa only [Real.norm_eq_abs] using hC X))
        -- Apply the one-point backward order and integrate the pointwise comparison.
        refine ⟨hI₁, hI₂, hE₁.trans_le ?_⟩
        refine ((hone β s r t hsr hrt μ μ a b hab).2 Q₁ Q₂ hQ₁ hQ₂
          (g a) hg₁ hgm hgb).2.2.trans ?_
        refine (integral_mono ?_ hG₂ (fun X => hcompare _)).trans_eq hE₂.symm
        exact Integrable.of_bound
          (hg₁.comp (ContinuousMap.measurable_eval _)).aestronglyMeasurable
          hgb.choose (Eventually.of_forall fun X => by
            rw [Real.norm_eq_abs]; exact hgb.choose_spec _)
  intro s t h β
  constructor
  · intro ζ a b hab Q R hQ hR k
    exact (hind k s t h β).1 ζ a b hab Q R hQ hR
  · intro μ a b hab Q R hQ hR k
    exact (hind k s t h β).2 μ a b hab Q R hQ hR

end GreensCDRP
