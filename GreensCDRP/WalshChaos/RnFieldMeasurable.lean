module

public import GreensCDRP.GaussianAdapters.HeatKernel
public import GreensCDRP.Frozen.Assumptions.NoiseSigma
public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import GreensCDRP.Noise.SigmaBasic
import GreensCDRP.WalshChaos.MeasurableVersion

/-! Run 044, group P: calibration for X5b (not an owned file). Both X5b statements, proved under
other names from the interfaces of X5a (`exists_measurable_version_of_hasChaosSeriesSum`) and W1
(`nullSigmaAlgebra_le_noiseSigma`, `measurable_of_ae_eq_of_nullSigmaAlgebra_le`). -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory

/-- `ρ_k(p | s, y; t, x) = 0` unless every time coordinate of `p` lies in `[s, t]`. -/
private theorem rhoK_eq_zero_of_not_mem_calib (k : ℕ) (s y t x : ℝ) (p : Fin k → ℝ × ℝ)
    (hp : ¬ ∀ i, ((p i).1 : EReal) ∈ Set.Icc (s : EReal) (t : EReal)) :
    rhoK k s y t x p = 0 := by
  by_contra hne
  apply hp
  have hpos : ∀ i : Fin (k + 1),
      ((Fin.cons (s, y) (Fin.snoc p (t, x)) : Fin (k + 2) → ℝ × ℝ) (Fin.castSucc i)).1 <
        ((Fin.cons (s, y) (Fin.snoc p (t, x)) : Fin (k + 2) → ℝ × ℝ) i.succ).1 := by
    intro i
    by_contra hle
    apply hne
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (HeatKernel.heat_eq_zero_of_nonpos (sub_nonpos.2 (not_lt.1 hle)) _)
  have hmono := (Fin.strictMono_iff_lt_succ (f := fun j : Fin (k + 2) =>
    ((Fin.cons (s, y) (Fin.snoc p (t, x)) : Fin (k + 2) → ℝ × ℝ) j).1)).2 hpos
  intro i
  have h1 := hmono (Fin.succ_pos (Fin.castSucc i))
  have h2 := hmono (show (Fin.castSucc i).succ < Fin.last (k + 1) by
    rw [Fin.succ_castSucc]
    exact Fin.castSucc_lt_last _)
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.snoc_castSucc] at h1 h2
  rw [show Fin.last (k + 1) = (Fin.last k).succ from rfl, Fin.cons_succ, Fin.snoc_last] at h2
  exact ⟨EReal.coe_le_coe_iff.2 h1.le, EReal.coe_le_coe_iff.2 h2.le⟩

/-- The chaos field is measurable for the noise on its time interval (`thm:rnreg`). -/
theorem measurable_noiseSigma_rnField_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ))
    (hZ : IsNormalizedGreenField P W Z) (s y t x β : ℝ) (hst : s < t) :
    Measurable[noiseSigma P W (s : EReal) (t : EReal) (EReal.coe_lt_coe_iff.2 hst)]
      (fun ω => Z ω (⟨(s, y, t, x), hst.le⟩, β)) := by
  obtain ⟨hZm, I, hI, hZ'⟩ := hZ
  obtain ⟨V, hV, hZV⟩ := (hZ' s y t x β hst.le).1 hst
  obtain ⟨g, hg, hVg⟩ := exists_measurable_version_of_hasChaosSeriesSum P W I hI (s : EReal)
    (t : EReal) (EReal.coe_lt_coe_iff.2 hst) β _
    (fun k => Filter.Eventually.of_forall fun p hp => by
      rw [rhoK_eq_zero_of_not_mem_calib k s y t x p hp, zero_div]) V hV
  have hle : (⨆ h ∈ timeBandL2 (s : EReal) (t : EReal) (EReal.coe_lt_coe_iff.2 hst),
      MeasurableSpace.comap (W h) inferInstance) ≤
      noiseSigma P W (s : EReal) (t : EReal) (EReal.coe_lt_coe_iff.2 hst) := le_sup_left
  have hU : Measurable[noiseSigma P W (s : EReal) (t : EReal) (EReal.coe_lt_coe_iff.2 hst)]
      (fun ω => 1 + g ω) := (measurable_const.add hg).mono hle le_rfl
  have hZx : Measurable (fun ω => Z ω (⟨(s, y, t, x), hst.le⟩, β)) :=
    (ContinuousMap.measurable_eval _).comp hZm
  refine measurable_of_ae_eq_of_nullSigmaAlgebra_le P
    (nullSigmaAlgebra_le_noiseSigma P W _ _ _) hU hZx ?_
  filter_upwards [hZV, hVg] with ω h1 h2
  rw [h1, h2]

/-- The chaos field is measurable for the noise on its time interval (`thm:rnreg`). -/
theorem measurable_noiseSigma_rnField {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ))
    (hZ : IsNormalizedGreenField P W Z) (s t : ℝ) (hst : s < t) :
    Measurable[MeasurableSpace.prod
        (noiseSigma P W (s : EReal) (t : EReal) (EReal.coe_lt_coe_iff.2 hst))
        (borel (ℝ × ℝ × ℝ))]
      fun q : Ω × ℝ × ℝ × ℝ => Z q.1 (⟨(s, q.2.2.2, t, q.2.2.1), hst.le⟩, q.2.1) := by
  have hc : ∀ ω : Ω, Continuous fun b : ℝ × ℝ × ℝ =>
      Z ω (⟨(s, b.2.2, t, b.2.1), hst.le⟩, b.1) := by
    intro ω
    refine (Z ω).continuous.comp (Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_fst)
    fun_prop
  have hu : Measurable[(inferInstance : MeasurableSpace (ℝ × ℝ × ℝ)).prod
      (noiseSigma P W (s : EReal) (t : EReal) (EReal.coe_lt_coe_iff.2 hst))]
      (Function.uncurry fun (b : ℝ × ℝ × ℝ) (ω : Ω) =>
        Z ω (⟨(s, b.2.2, t, b.2.1), hst.le⟩, b.1)) :=
    measurable_uncurry_of_continuous_of_measurable hc
      (fun b => measurable_noiseSigma_rnField_apply P W Z hZ s b.2.2 t b.2.1 b.1 hst)
  rw [← (BorelSpace.measurable_eq : (inferInstance : MeasurableSpace (ℝ × ℝ × ℝ)) = _)]
  exact hu.comp measurable_swap

/-- The chaos field is measurable for the noise on its time interval (`thm:rnreg`). -/
theorem measurable_noiseSigma_top_rnField_dite {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ)
    (Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)) (hZ : IsNormalizedGreenField P W Z) (s y β : ℝ) :
    Measurable[MeasurableSpace.prod (noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s))
        inferInstance]
      (fun q : Ω × (ℝ × ℝ) =>
        if h : s < q.2.1 then Z q.1 (⟨(s, y, q.2.1, q.2.2), h.le⟩, β) else 0) := by
  have hpt : ∀ b : ℝ × ℝ, Measurable[noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s)]
      (fun ω => Z ω (⟨(s, y, max s b.1, b.2), le_max_left s b.1⟩, β)) := by
    intro b
    by_cases hb : s < b.1
    · have hq : (⟨(s, y, max s b.1, b.2), le_max_left s b.1⟩ : ↥timeOrderedQuadruples) =
          ⟨(s, y, b.1, b.2), hb.le⟩ := Subtype.ext (by simp only [max_eq_right hb.le])
      rw [hq]
      exact (measurable_noiseSigma_rnField_apply P W Z hZ s y b.1 b.2 β hb).mono
        (noiseSigma_mono P W _ _ le_rfl le_top) le_rfl
    · have hq : (⟨(s, y, max s b.1, b.2), le_max_left s b.1⟩ : ↥timeOrderedQuadruples) =
          ⟨(s, y, s, b.2), le_refl s⟩ := Subtype.ext (by simp only [max_eq_left (not_lt.1 hb)])
      rw [hq]
      obtain ⟨hZm, _, _, hZ'⟩ := hZ
      refine measurable_of_ae_eq_of_nullSigmaAlgebra_le P
        (nullSigmaAlgebra_le_noiseSigma P W _ _ _) (U := fun _ => (1 : ℝ)) measurable_const
        ((ContinuousMap.measurable_eval _).comp hZm) ?_
      exact (hZ' s y s b.2 β le_rfl).2.1 rfl
  have hc : ∀ ω : Ω, Continuous fun b : ℝ × ℝ =>
      Z ω (⟨(s, y, max s b.1, b.2), le_max_left s b.1⟩, β) := by
    intro ω
    refine (Z ω).continuous.comp (Continuous.prodMk (Continuous.subtype_mk ?_ _)
      continuous_const)
    fun_prop
  have hu : Measurable[(inferInstance : MeasurableSpace (ℝ × ℝ)).prod
      (noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s))]
      (Function.uncurry fun (b : ℝ × ℝ) (ω : Ω) =>
        Z ω (⟨(s, y, max s b.1, b.2), le_max_left s b.1⟩, β)) :=
    measurable_uncurry_of_continuous_of_measurable hc hpt
  have hg : Measurable[MeasurableSpace.prod (noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s))
      inferInstance] (fun q : Ω × (ℝ × ℝ) =>
        Z q.1 (⟨(s, y, max s q.2.1, q.2.2), le_max_left s q.2.1⟩, β)) :=
    hu.comp measurable_swap
  have hS : MeasurableSet[MeasurableSpace.prod
      (noiseSigma P W (s : EReal) ⊤ (EReal.coe_lt_top s)) inferInstance]
      {q : Ω × (ℝ × ℝ) | s < q.2.1} :=
    measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)
  convert hg.indicator hS using 1
  funext q
  by_cases h : s < q.2.1
  · have hm : max s q.2.1 = q.2.1 := max_eq_right h.le
    simp only [Set.indicator, Set.mem_ofPred_eq, h]
    simp only [hm, ↓reduceDIte, ↓reduceIte]
  · simp [Set.indicator, h]

end GreensCDRP

end
