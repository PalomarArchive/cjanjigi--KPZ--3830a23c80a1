module

public import GreensCDRP.Frozen.Assumptions.ChaosSeriesSum
public import GreensCDRP.Frozen.Assumptions.MultipleWienerIntegral
public import GreensCDRP.Frozen.Assumptions.TimeBandL2
import GreensCDRP.MeasureTheory.BoxDensity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Run 044, group P: calibration for X5a (not an owned file). Both X5a statements, proved under
other names from the interface of X1b (`mem_topologicalClosure_span_box_indicator`), with no
measurability assumption on `W` and any measure `P`. -/

public section

namespace GreensCDRP

open MeasureTheory

/-- Step 1 (no `m ≤ 𝓕` needed). The `L²(P)` classes with an `m`-measurable representative form
a closed set: an `L²`-convergent sequence has an a.e.-convergent subsequence, and `limsup` of
`m`-measurable functions is `m`-measurable. -/
private theorem isClosed_setOf_exists_measurable_calib {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) :
    IsClosed {F : Lp ℝ 2 P | ∃ g : Ω → ℝ, Measurable[m] g ∧ (F : Ω → ℝ) =ᵐ[P] g} := by
  refine isClosed_of_closure_subset fun F hF => ?_
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 hF
  choose g hgm hg using hu
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  refine ⟨fun ω => Filter.limsup (fun i => g (ns i) ω) Filter.atTop,
    Measurable.limsup (mδ := m) fun i => hgm (ns i), ?_⟩
  filter_upwards [hns, ae_all_iff.2 fun i => hg (ns i)] with ω hω hgω
  exact ((hω.congr fun i => hgω i).limsup_eq).symm

/-- Step 2. The same set is a submodule. -/
private noncomputable def measurableVersionSubmodule {Ω : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] (P : Measure Ω) : Submodule ℝ (Lp ℝ 2 P) where
  carrier := {F | ∃ g : Ω → ℝ, Measurable[m] g ∧ (F : Ω → ℝ) =ᵐ[P] g}
  add_mem' := by
    rintro F₁ F₂ ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩
    refine ⟨fun ω => g₁ ω + g₂ ω, hg₁.add hg₂, ?_⟩
    filter_upwards [Lp.coeFn_add F₁ F₂, h₁, h₂] with ω h h₁ω h₂ω
    rw [h, Pi.add_apply, h₁ω, h₂ω]
  zero_mem' := ⟨fun _ => 0, measurable_const, Lp.coeFn_zero ℝ 2 P⟩
  smul_mem' := by
    rintro c F ⟨g, hg, h⟩
    refine ⟨fun ω => c * g ω, measurable_const.mul hg, ?_⟩
    filter_upwards [Lp.coeFn_smul c F, h] with ω h' hω
    rw [h', Pi.smul_apply, hω, smul_eq_mul]

/-- Step 3. A time coordinate equal to a given extended real is a null event. -/
private theorem ae_coe_fst_ne_calib (k : ℕ) (i : Fin k) (c : EReal) :
    ∀ᵐ p ∂(volume : Measure (Fin k → ℝ × ℝ)), ((p i).1 : EReal) ≠ c := by
  have h0 : (volume : Measure (ℝ × ℝ)) ({c.toReal} ×ˢ Set.univ) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have h1 : (volume : Measure (Fin k → ℝ × ℝ))
      (Function.eval i ⁻¹' ({c.toReal} ×ˢ Set.univ)) = 0 :=
    Measure.pi_eval_preimage_null _ h0
  refine measure_mono_null (fun p hp => ?_) h1
  have hp' : ((p i).1 : EReal) = c := not_not.1 hp
  simp only [Set.mem_preimage, Function.eval, Set.mem_prod, Set.mem_singleton_iff,
    Set.mem_univ, and_true]
  rw [← hp', EReal.toReal_coe]

/-- Step 4. Two distinct coordinates agree only on a null set: the set is a proper subspace
(`addHaar_submodule`). -/
private theorem ae_ne_of_ne_calib (k : ℕ) (i j : Fin k) (hij : i ≠ j) :
    ∀ᵐ p ∂(volume : Measure (Fin k → ℝ × ℝ)), p i ≠ p j := by
  let L : (Fin k → ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ :=
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ × ℝ) i -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ × ℝ) j
  have hL : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hmem : (Pi.single i ((1 : ℝ), (0 : ℝ)) : Fin k → ℝ × ℝ) ∈ LinearMap.ker L := by
      rw [htop]
      exact Submodule.mem_top
    have hval := LinearMap.mem_ker.1 hmem
    simp only [L, LinearMap.sub_apply, LinearMap.coe_proj, Function.eval, Pi.single_eq_same,
      Pi.single_eq_of_ne' hij, sub_zero] at hval
    exact one_ne_zero (congrArg Prod.fst hval)
  have h2 : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hnull := Measure.addHaar_submodule (volume : Measure (Fin k → ℝ × ℝ)) _ hL
  refine measure_mono_null (fun p hp => ?_) hnull
  have hp' : p i = p j := not_not.1 hp
  change L p = 0
  simp only [L, LinearMap.sub_apply, LinearMap.coe_proj, Function.eval, hp', sub_self]

/-- Step 5. Generators. A box inside the open set `O` (time coordinates in `(a, b)`, pairwise
distinct points) has an integral with a band-measurable version. -/
private theorem box_mem_calib {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (k : ℕ)
    (I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsMultipleWienerIntegral P W k I) (a b : EReal) (hab : a < b)
    (lo hi : Fin k → ℝ × ℝ)
    (hO : (Set.univ.pi fun i => Set.Ioc (lo i).1 (hi i).1 ×ˢ Set.Ioc (lo i).2 (hi i).2) ⊆
      {p | (∀ i, ((p i).1 : EReal) ∈ Set.Ioo a b) ∧ ∀ i j, i ≠ j → p i ≠ p j})
    (g : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)))
    (hg : (g : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
      (Set.univ.pi fun i => Set.Ioc (lo i).1 (hi i).1 ×ˢ Set.Ioc (lo i).2 (hi i).2).indicator
        (fun _ => (1 : ℝ))) :
    I g ∈ measurableVersionSubmodule
      (⨆ h ∈ timeBandL2 a b hab, MeasurableSpace.comap (W h) inferInstance) P := by
  set R : Fin k → Set (ℝ × ℝ) := fun i => Set.Ioc (lo i).1 (hi i).1 ×ˢ Set.Ioc (lo i).2 (hi i).2
    with hR
  have hRm : ∀ i, MeasurableSet (R i) := fun i => measurableSet_Ioc.prod measurableSet_Ioc
  have hRf : ∀ i, volume (R i) ≠ ⊤ := fun i => by
    rw [hR, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hpif : volume (Set.univ.pi R) ≠ ⊤ := by
    rw [volume_pi, Measure.pi_pi]
    exact ENNReal.prod_ne_top fun i _ => hRf i
  by_cases hne : (Set.univ.pi R).Nonempty
  · obtain ⟨p, hp⟩ := hne
    have hp' : ∀ i, p i ∈ R i := fun i => hp i (Set.mem_univ i)
    have hupd : ∀ (i : Fin k) (z : ℝ × ℝ), z ∈ R i → Function.update p i z ∈ Set.univ.pi R := by
      intro i z hz l _
      by_cases hl : l = i
      · subst hl
        rw [Function.update_self]
        exact hz
      · rw [Function.update_of_ne hl]
        exact hp' l
    have hdisj : Pairwise (Function.onFun Disjoint R) := by
      intro i j hij
      refine Set.disjoint_left.2 fun z hzi hzj => ?_
      have hmem : Function.update (Function.update p i z) j z ∈ Set.univ.pi R := by
        intro l _
        by_cases hl : l = j
        · subst hl
          rw [Function.update_self]
          exact hzj
        · rw [Function.update_of_ne hl]
          exact hupd i z hzi l (Set.mem_univ l)
      have hne' := (hO hmem).2 i j hij
      rw [Function.update_self, Function.update_of_ne hij, Function.update_self] at hne'
      exact hne' rfl
    have hband : ∀ i, indicatorConstLp 2 (hRm i) (hRf i) (1 : ℝ) ∈ timeBandL2 a b hab := by
      intro i
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hRm i) (hμs := hRf i) (c := (1 : ℝ))]
        with z hz hzb
      rw [hz]
      refine Set.indicator_of_notMem (fun hzR => hzb ?_) _
      have hzO := (hO (hupd i z hzR)).1 i
      rw [Function.update_self] at hzO
      exact Set.Ioo_subset_Icc_self hzO
    have hgI : g = indicatorConstLp 2 (MeasurableSet.univ_pi hRm) hpif (1 : ℝ) := by
      refine Lp.ext (hg.trans ?_)
      exact (indicatorConstLp_coeFn).symm
    refine ⟨fun ω => ∏ i, W (indicatorConstLp 2 (hRm i) (hRf i) (1 : ℝ)) ω, ?_, ?_⟩
    · refine Finset.measurable_prod
        (m := ⨆ h ∈ timeBandL2 a b hab, MeasurableSpace.comap (W h) inferInstance) _
        fun i _ => ?_
      exact (comap_measurable (W (indicatorConstLp 2 (hRm i) (hRf i) (1 : ℝ)))).mono
        (le_iSup₂ (f := fun h (_ : h ∈ timeBandL2 a b hab) =>
          MeasurableSpace.comap (W h) inferInstance) _ (hband i)) le_rfl
    · rw [hgI]
      exact hI R hRm hRf hpif hdisj
  · have hR0 : Set.univ.pi R = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    have hg0 : g = 0 := by
      refine Lp.ext (hg.trans ?_)
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure (Fin k → ℝ × ℝ))] with p hp
      rw [hp, hR0, Set.indicator_empty]
      rfl
    rw [hg0, map_zero]
    exact Submodule.zero_mem _

theorem exists_measurable_version_multipleWienerIntegral {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (k : ℕ)
    (I : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)
    (hI : IsMultipleWienerIntegral P W k I) (a b : EReal) (hab : a < b)
    (f : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)))
    (hf : ∀ᵐ p ∂(volume : Measure (Fin k → ℝ × ℝ)),
      ¬ (∀ i, ((p i).1 : EReal) ∈ Set.Icc a b) → f p = 0) :
    ∃ g : Ω → ℝ,
      Measurable[⨆ h ∈ timeBandL2 a b hab, MeasurableSpace.comap (W h) inferInstance] g ∧
        (I f : Ω → ℝ) =ᵐ[P] g := by
  let O : Set (Fin k → ℝ × ℝ) :=
    {p | (∀ i, ((p i).1 : EReal) ∈ Set.Ioo a b) ∧ ∀ i j, i ≠ j → p i ≠ p j}
  have hOopen : IsOpen O := by
    show IsOpen ({p : Fin k → ℝ × ℝ | ∀ i, ((p i).1 : EReal) ∈ Set.Ioo a b} ∩
      {p | ∀ i j, i ≠ j → p i ≠ p j})
    refine IsOpen.inter ?_ ?_
    · rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i =>
        isOpen_Ioo.preimage (continuous_coe_real_ereal.comp
          (continuous_fst.comp (continuous_apply i)))
    · rw [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun i => ?_
      rw [Set.ofPred_forall]
      refine isOpen_iInter_of_finite fun j => ?_
      by_cases hij : i = j
      · subst hij
        simp only [ne_eq, not_true_eq_false, IsEmpty.forall_iff, Set.ofPred_true, isOpen_univ]
      · simp only [ne_eq, hij, not_false_eq_true, forall_const]
        exact isOpen_ne_fun (continuous_apply i) (continuous_apply j)
  have hfO : ∀ᵐ p ∂(volume : Measure (Fin k → ℝ × ℝ)), p ∉ O → f p = 0 := by
    have ha := ae_all_iff.2 fun i => ae_coe_fst_ne_calib k i a
    have hb := ae_all_iff.2 fun i => ae_coe_fst_ne_calib k i b
    have hd : ∀ᵐ p ∂(volume : Measure (Fin k → ℝ × ℝ)), ∀ i j, i ≠ j → p i ≠ p j :=
      ae_all_iff.2 fun i => ae_all_iff.2 fun j => by
        by_cases hij : i = j
        · exact Filter.Eventually.of_forall fun _ h => absurd hij h
        · filter_upwards [ae_ne_of_ne_calib k i j hij] with p hp _ using hp
    filter_upwards [hf, ha, hb, hd] with p hfp hap hbp hdp hpO
    refine hfp fun hall => hpO ⟨fun i => ?_, hdp⟩
    exact ⟨lt_of_le_of_ne (hall i).1 (hap i).symm, lt_of_le_of_ne (hall i).2 (hbp i)⟩
  have hspan := mem_topologicalClosure_span_box_indicator k O hOopen f hfO
  let T : Submodule ℝ (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ))) :=
    (measurableVersionSubmodule
      (⨆ h ∈ timeBandL2 a b hab, MeasurableSpace.comap (W h) inferInstance) P).comap
        (I : _ →ₗ[ℝ] Lp ℝ 2 P)
  have hTclosed : IsClosed (T : Set (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)))) :=
    (isClosed_setOf_exists_measurable_calib
      (⨆ h ∈ timeBandL2 a b hab, MeasurableSpace.comap (W h) inferInstance) P).preimage
        I.continuous
  have hle : Submodule.span ℝ {g : Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) |
      ∃ lo hi : Fin k → ℝ × ℝ,
        (Set.univ.pi fun i => Set.Ioc (lo i).1 (hi i).1 ×ˢ Set.Ioc (lo i).2 (hi i).2) ⊆ O ∧
        (g : (Fin k → ℝ × ℝ) → ℝ) =ᵐ[volume]
          (Set.univ.pi fun i => Set.Ioc (lo i).1 (hi i).1 ×ˢ Set.Ioc (lo i).2 (hi i).2).indicator
            (fun _ => (1 : ℝ))} ≤ T := by
    refine Submodule.span_le.2 fun g ⟨lo, hi, hsub, hg⟩ => ?_
    exact box_mem_calib P W k I hI a b hab lo hi hsub g hg
  exact Submodule.topologicalClosure_minimal _ hle hTclosed hspan

theorem exists_measurable_version_of_hasChaosSeriesSum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (I : (k : ℕ) → (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P))
    (hI : ∀ k : ℕ, IsMultipleWienerIntegral P W k (I k)) (a b : EReal) (hab : a < b) (β : ℝ)
    (f : (k : ℕ) → (Fin k → ℝ × ℝ) → ℝ)
    (hf : ∀ k : ℕ, ∀ᵐ p ∂(volume : Measure (Fin k → ℝ × ℝ)),
      ¬ (∀ i, ((p i).1 : EReal) ∈ Set.Icc a b) → f k p = 0)
    (V : Lp ℝ 2 P) (hV : HasChaosSeriesSum P I β f V) :
    ∃ g : Ω → ℝ,
      Measurable[⨆ h ∈ timeBandL2 a b hab, MeasurableSpace.comap (W h) inferInstance] g ∧
        (V : Ω → ℝ) =ᵐ[P] g := by
  obtain ⟨g, hg, hlim⟩ := hV
  have hterm : ∀ k : ℕ, 1 ≤ k →
      I k (g k) ∈ measurableVersionSubmodule
        (⨆ h ∈ timeBandL2 a b hab, MeasurableSpace.comap (W h) inferInstance) P := by
    intro k hk
    have hgk : ∀ᵐ p ∂(volume : Measure (Fin k → ℝ × ℝ)),
        ¬ (∀ i, ((p i).1 : EReal) ∈ Set.Icc a b) → g k p = 0 := by
      filter_upwards [hg k hk, hf k] with p hp hfp hnot
      rw [hp]
      exact hfp hnot
    exact exists_measurable_version_multipleWienerIntegral P W k (I k) (hI k) a b hab
      (g k) hgk
  have hsum : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, β ^ k • I k (g k)) ∈
      measurableVersionSubmodule
        (⨆ h ∈ timeBandL2 a b hab, MeasurableSpace.comap (W h) inferInstance) P := fun n =>
    Submodule.sum_mem _ fun k hk =>
      Submodule.smul_mem _ _ (hterm k (Finset.mem_Icc.1 hk).1)
  exact (isClosed_setOf_exists_measurable_calib
    (⨆ h ∈ timeBandL2 a b hab, MeasurableSpace.comap (W h) inferInstance) P).mem_of_tendsto
      hlim (Filter.Eventually.of_forall hsum)

end GreensCDRP

end
