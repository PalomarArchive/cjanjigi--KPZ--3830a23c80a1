module

public import KPZErgodicity.Main.Shape.CghFreeBridgeRise
public import KPZErgodicity.Main.Shape.CghFreeBridgeFirstHitTail
public import PathLaws.BrownianBridgeGibbs.FirstHitExterior
public import PathLaws.BrownianBridgeGibbs.Update
public import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Tactic

/-! Deterministic conditional comparisons aggregated along the corrected
first hit, as in CGH `p.locreg` and KM-OUTLINE-INT, §2. -/

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Filter
open PathLaws.BrownianBridgeGibbs
open scoped NNReal ENNReal Topology

-- The test is joint in exterior and segment, so its threshold may depend on the exterior.
private theorem measure_joint_condDistrib
    {Ω S T : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T]
    (P : Measure Ω) [IsFiniteMeasure P] (O : Ω → S) (V : Ω → T)
    (hO : Measurable O) (hV : Measurable V)
    (A : Set S) (hA : MeasurableSet A) (J : Set (S × T)) (hJ : MeasurableSet J) :
    P (O ⁻¹' A ∩ (fun ω => (O ω, V ω)) ⁻¹' J) =
      ∫⁻ ω in O ⁻¹' A, condDistrib V O P (O ω) (Prod.mk (O ω) ⁻¹' J) ∂P := by
  let K := condDistrib V O P
  have hm : Measurable (fun x => K x (Prod.mk x ⁻¹' J)) :=
    Kernel.measurable_kernel_prodMk_left hJ
  have hAJ : MeasurableSet ((A ×ˢ Set.univ) ∩ J) :=
    (hA.prod MeasurableSet.univ).inter hJ
  have heq : (fun ω => (O ω, V ω)) ⁻¹' ((A ×ˢ Set.univ) ∩ J) =
      O ⁻¹' A ∩ (fun ω => (O ω, V ω)) ⁻¹' J := by ext ω; simp
  rw [← heq, ← Measure.map_apply (hO.prodMk hV) hAJ,
    ← compProd_map_condDistrib hO.aemeasurable hV.aemeasurable,
    Measure.compProd_apply hAJ]
  have hind : (fun x => K x (Prod.mk x ⁻¹' ((A ×ˢ Set.univ) ∩ J))) =
      A.indicator (fun x => K x (Prod.mk x ⁻¹' J)) := by
    funext x
    by_cases hx : x ∈ A <;> simp [hx, Set.preimage]
  rw [hind, lintegral_indicator hA, setLIntegral_map hA hm hO]

-- Measurability and finite range of the guarded corrected first-hit branches.
private theorem guarded_first_hit_setup {Ω : Type*} [MeasurableSpace Ω]
    (H : Ω → C(ℝ, ℝ)) (hH : Measurable H) (a : ℝ≥0) (r s : ℝ) :
    let X := fun ω => (⟨fun u : ℝ≥0 => H ω u + (u : ℝ)^2 / 2 - H ω 0,
      by fun_prop⟩ : C(ℝ≥0, ℝ))
    let χ := fun ω => firstBarrierHit a 0 r (X ω)
    let c := fun n ω => PathLaws.cappedDyadicCeil a n (χ ω)
    let G := {ω | H ω 0 ≤ s / 4 ∧ -s / 4 ≤ H ω 2 + 2}
    let E := G ∩ {ω | ∃ u : ℝ≥0, u ≤ a ∧ X ω u = r}
    let L := E ∩ {ω | χ ω < a}
    Measurable X ∧ Measurable χ ∧ MeasurableSet E ∧ MeasurableSet L ∧
      ∀ n, Measurable (c n) ∧ (Set.range (c n)).Finite := by
  intro X χ c G E L
  -- Evaluate corrected paths and use the first-hit stopping-time interface.
  have heval (t : ℝ) : Measurable (fun ω => H ω t) :=
    (ContinuousMap.measurable_eval t).comp hH
  have hX : Measurable X := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact ((heval u).add measurable_const).sub (heval 0)
  have hχ : Measurable χ :=
    (measurable_firstBarrierHit a r).comp (hX.prodMk measurable_const)
  have hhit : MeasurableSet {w : C(ℝ≥0, ℝ) | ∃ u ≤ a, w u = r} := by
    simpa only [ContinuousMap.zero_apply, zero_add] using
      (isStoppingTime_firstBarrierHit a 0 r).measurableSpace_le _
        (measurableSet_barrier_hit_at_firstBarrierHit a 0 r)
  have hG : MeasurableSet G :=
    (measurableSet_le (heval 0) measurable_const).inter
      (measurableSet_le measurable_const ((heval 2).add_const 2))
  have hE : MeasurableSet E := hG.inter (hX hhit)
  refine ⟨hX, hχ, hE, hE.inter (hχ measurableSet_Iio), ?_⟩
  intro n
  constructor
  -- The cap inherits measurability and finite range from the dyadic construction.
  · have hm := ((firstBarrierHit_dyadic a 0 r).1 n).measurable'.untopD 0
    have hm' : Measurable (fun w => PathLaws.cappedDyadicCeil a n
        (firstBarrierHit a 0 r w)) := by
      simpa only [WithTop.untopD_coe] using hm
    exact hm'.comp hX
  · apply ((firstBarrierHit_dyadic a 0 r).2.1 n).subset
    rintro _ ⟨ω, rfl⟩
    exact ⟨X ω, rfl⟩

-- The guarded strict cap branch is a preimage of a literal exterior event.
private theorem guarded_first_hit_branch_exterior {Ω : Type*}
    (H : Ω → C(ℝ, ℝ)) (a : ℝ≥0) (ha₂ : (a : ℝ) < 2) (r s : ℝ)
    (n : ℕ) (d : Set.Iio a) :
    let X := fun ω => (⟨fun u : ℝ≥0 => H ω u + (u : ℝ)^2 / 2 - H ω 0,
      by fun_prop⟩ : C(ℝ≥0, ℝ))
    let χ := fun ω => firstBarrierHit a 0 r (X ω)
    let c := fun n ω => PathLaws.cappedDyadicCeil a n (χ ω)
    let E := {ω | H ω 0 ≤ s / 4 ∧ -s / 4 ≤ H ω 2 + 2} ∩
      {ω | ∃ u : ℝ≥0, u ≤ a ∧ X ω u = r}
    let L := E ∩ {ω | χ ω < a}
    let O := fun ω => ((H ω).restrict (Set.Iic (d.1 : ℝ)),
      (H ω).restrict (Set.Ici (2 : ℝ)))
    ∃ S, MeasurableSet S ∧ O ⁻¹' S = L ∩ {ω | c n ω = d.1} := by
  intro X χ c E L O
  -- Specialize the exterior factorization to the two endpoint guards.
  obtain ⟨S, hS, hSfact⟩ := exists_measurableSet_parabolic_firstHit_dyadic_exterior
    a 2 ha₂ r n ⟨d.1, d.2.le⟩ (Set.Iio a)
    {v : ℝ × ℝ | v.1 ≤ s / 4 ∧ -s / 4 ≤ v.2 + 2} measurableSet_Iio
    ((measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le measurable_const (measurable_snd.add_const 2)))
  refine ⟨S, hS, ?_⟩
  ext ω
  have hf := Set.ext_iff.mp hSfact (H ω)
  change (O ω ∈ S) ↔
    ((∃ t ≤ a, X ω t = r) ∧ χ ω < a ∧ c n ω = d.1 ∧ H ω 0 ≤ s / 4 ∧
      -s / 4 ≤ H ω 2 + 2) at hf
  change (O ω ∈ S) ↔ (((H ω 0 ≤ s / 4 ∧ -s / 4 ≤ H ω 2 + 2) ∧
    (∃ t ≤ a, X ω t = r)) ∧ χ ω < a) ∧ c n ω = d.1
  rw [hf]
  tauto

/-- CGH `p.locreg`, corrected first-hit argument (KM-OUTLINE-INT, §2):
deterministic exterior conditional domination implies that, on the endpoint
guards, at least half the mass of corrected rises retains half the rise at
the terminal time. The retained event includes actual hits at the cap. -/
theorem cgh_guarded_rise_le_of_deterministic_comparison
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Ω → C(ℝ, ℝ)) (hH : Measurable H)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (a : ℝ≥0) (ha : 0 < a) (haSmall : (a : ℝ) ≤ 1 / 100)
    (s : ℝ) (hs : 4 ≤ s)
    (hcomp : ∀ (c : ℝ≥0) (hc : c < a),
      let r := s * Real.sqrt (a : ℝ)
      let h₂ : (c : ℝ) < 2 := by
        have hca : (c : ℝ) < a := hc
        linarith only [hca, haSmall]
      let O := fun ω => ((H ω).restrict (Set.Iic (c : ℝ)),
        (H ω).restrict (Set.Ici (2 : ℝ)))
      let V := fun ω => (H ω).restrict (Set.Icc (c : ℝ) (2 : ℝ))
      let C := condDistrib V O P
      let F := fun ω => PathLaws.brownianBridgeLaw h₂ (H ω c) (H ω 2) W
      let U := fun ω => {p : C(Set.Icc (c : ℝ) (2 : ℝ), ℝ) |
        H ω 0 + r / 2 ≤ p ⟨a, hc.le, by linarith only [haSmall]⟩ + (a : ℝ)^2 / 2}
      ∀ᵐ ω ∂P, (F ω : Measure _) (U ω) ≤ C (O ω) (U ω)) :
    let r := s * Real.sqrt (a : ℝ)
    let X := fun ω => (⟨fun u : ℝ≥0 => H ω u + (u : ℝ)^2 / 2 - H ω 0,
      by fun_prop⟩ : C(ℝ≥0, ℝ))
    let G := {ω | H ω 0 ≤ s / 4 ∧ -s / 4 ≤ H ω 2 + 2}
    let E := G ∩ {ω | ∃ u : ℝ≥0, u ≤ a ∧ X ω u = r}
    let B := {ω | H ω 0 + r / 2 ≤ H ω a + (a : ℝ)^2 / 2}
    MeasurableSet E ∧ MeasurableSet B ∧
      E = G ∩ {ω | ∃ u : ℝ≥0, u ≤ a ∧ r ≤ X ω u} ∧
      (1 / 2 : ℝ≥0∞) * P E ≤ P (E ∩ B) := by
  classical
  intro r X G E B
  let χ := fun ω => firstBarrierHit a 0 r (X ω)
  let c := fun n ω => PathLaws.cappedDyadicCeil a n (χ ω)
  let L := E ∩ {ω | χ ω < a}
  let R := E ∩ {ω | χ ω = a}
  have heval (t : ℝ) : Measurable (fun ω => H ω t) :=
    (ContinuousMap.measurable_eval t).comp hH
  -- The shared setup gives the measurable guarded hit and dyadic caps.
  obtain ⟨_, hχ, hE, hL, hcaps⟩ := guarded_first_hit_setup H hH a r s
  have hB : MeasurableSet B :=
    measurableSet_le ((heval 0).add_const _) ((heval a).add_const _)
  have hR : MeasurableSet R := hE.inter (hχ (measurableSet_singleton a))
  have hr : 0 < r := mul_pos (by linarith only [hs]) (Real.sqrt_pos.mpr ha)
  -- A positive crossing is an equality hit, by the intermediate value theorem.
  have hcross : E = G ∩ {ω | ∃ u : ℝ≥0, u ≤ a ∧ r ≤ X ω u} := by
    ext ω
    constructor
    · rintro ⟨hg, u, hu, he⟩
      exact ⟨hg, u, hu, he.ge⟩
    · rintro ⟨hg, u, hu, hru⟩
      have hz : X ω 0 = 0 := by simp [X]
      obtain ⟨v, hv, he⟩ := intermediate_value_Icc (show 0 ≤ u from zero_le)
        (X ω).continuous.continuousOn (show r ∈ Set.Icc (X ω 0) (X ω u) from
          ⟨by rw [hz]; exact hr.le, hru⟩)
      exact ⟨hg, v, hv.2.trans hu, he⟩
  refine ⟨hE, hB, hcross, ?_⟩
  have ha₂ : (a : ℝ) < 2 := by linarith only [haSmall]
  have h₂ (d : Set.Iio a) : (d.1 : ℝ) < 2 := lt_trans d.2 ha₂
  let u (d : Set.Iio a) : Set.Icc (d.1 : ℝ) (2 : ℝ) := ⟨a, d.2.le, ha₂.le⟩
  let U (d : Set.Iio a) (ω : Ω) :=
    {p : C(Set.Icc (d.1 : ℝ) (2 : ℝ), ℝ) |
      H ω 0 + r / 2 ≤ p (u d) + (a : ℝ)^2 / 2}
  let q (d : Set.Iio a) (ω : Ω) : ℝ≥0∞ :=
    (PathLaws.brownianBridgeLaw (h₂ d) (H ω d.1) (H ω 2) W : Measure _) (U d ω)
  let A := fun n (d : Set.Iio a) => L ∩ {ω | c n ω = d.1}
  -- The endpoint kernel makes each deterministic free-bridge probability measurable.
  have hq (d : Set.Iio a) : Measurable (q d) := by
    let K := (bridgeKernel (h₂ d) W).comap
      (fun ω => (H ω d.1, H ω 2)) ((heval d.1).prodMk (heval 2))
    exact Kernel.measurable_kernel_prodMk_left (κ := K)
      (measurableSet_le (((heval 0).comp measurable_fst).add_const _)
        (((ContinuousMap.measurable_eval (u d)).comp measurable_snd).add_const _))
  have hcmeas (n : ℕ) : Measurable (c n) := (hcaps n).1
  have hA (n : ℕ) (d : Set.Iio a) : MeasurableSet (A n d) :=
    hL.inter ((hcmeas n) (measurableSet_singleton d.1))
  -- On a deterministic branch, the retained hit and guards are literally exterior data.
  have hbranch (n : ℕ) (d : Set.Iio a) :
      (∫⁻ ω in A n d, q d ω ∂P) ≤ P (A n d ∩ B) := by
    let O := fun ω => ((H ω).restrict (Set.Iic (d.1 : ℝ)),
      (H ω).restrict (Set.Ici (2 : ℝ)))
    let V := fun ω => (H ω).restrict (Set.Icc (d.1 : ℝ) (2 : ℝ))
    have hO : Measurable O :=
      (((ContinuousMap.continuous_restrict _).measurable.comp hH).prodMk
        ((ContinuousMap.continuous_restrict _).measurable.comp hH))
    have hV : Measurable V := (ContinuousMap.continuous_restrict _).measurable.comp hH
    let z : Set.Iic (d.1 : ℝ) := ⟨0, d.1.coe_nonneg⟩
    let J := {v : (C(Set.Iic (d.1 : ℝ), ℝ) × C(Set.Ici (2 : ℝ), ℝ)) ×
        C(Set.Icc (d.1 : ℝ) (2 : ℝ), ℝ) |
      v.1.1 z + r / 2 ≤ v.2 (u d) + (a : ℝ)^2 / 2}
    have hJ : MeasurableSet J :=
      measurableSet_le (((ContinuousMap.measurable_eval z).comp
        measurable_fst.fst).add_const _)
        (((ContinuousMap.measurable_eval (u d)).comp measurable_snd).add_const _)
    obtain ⟨S, hS, hAS⟩ := guarded_first_hit_branch_exterior H a ha₂ r s n d
    have hjoint : (fun ω => (O ω, V ω)) ⁻¹' J = B := rfl
    have hid := measure_joint_condDistrib P O V hO hV S hS J hJ
    rw [hAS, hjoint] at hid
    rw [hid]
    apply lintegral_mono_ae
    exact ae_restrict_of_ae (hcomp d.1 d.2)
  -- Sum over the finite set of possible strict dyadic starts.
  have hfinite (n : ℕ) : (Set.range (c n)).Finite := (hcaps n).2
  let D (n : ℕ) : Finset (Set.Iio a) :=
    ((hfinite n).preimage Subtype.val_injective.injOn).toFinset
  let f (n : ℕ) (ω : Ω) := ∑ d ∈ D n, (A n d).indicator (q d) ω
  have hf (n : ℕ) : Measurable (f n) :=
    Finset.measurable_sum _ (fun d _ => (hq d).indicator (hA n d))
  have hbound (n : ℕ) : (∫⁻ ω, f n ω ∂P) ≤ P (L ∩ B) := by
    rw [show (∫⁻ ω, f n ω ∂P) =
      ∑ d ∈ D n, ∫⁻ ω, (A n d).indicator (q d) ω ∂P from
        lintegral_finsetSum (D n) (fun d _ => (hq d).indicator (hA n d))]
    calc
      _ ≤ ∑ d ∈ D n, P (A n d ∩ B) := by
        apply Finset.sum_le_sum
        intro d _
        rw [lintegral_indicator (hA n d)]
        exact hbranch n d
      _ = P (⋃ d ∈ D n, A n d ∩ B) := by
        symm
        apply measure_biUnion_finset
        · intro d _ e _ hde
          apply Set.disjoint_left.mpr
          rintro ω ⟨⟨_, hd⟩, _⟩ ⟨⟨_, he⟩, _⟩
          exact hde (Subtype.ext (hd.symm.trans he))
        · exact fun d _ => (hA n d).inter hB
      _ ≤ P (L ∩ B) := measure_mono (by
        intro ω hω
        obtain ⟨d, _, hω⟩ := Set.mem_iUnion₂.mp hω
        exact ⟨hω.1.1, hω.2⟩)
  -- Pointwise eventual half-probability and Fatou retain all strict actual hits.
  have hlim (ω : Ω) : L.indicator (fun _ => (1 / 2 : ℝ≥0∞)) ω ≤
      liminf (fun n => f n ω) atTop := by
    by_cases hω : ω ∈ L
    · rw [Set.indicator_of_mem hω]
      refine le_liminf_of_le (by isBoundedDefault) ?_
      have hev := cgh_free_bridge_dyadic_rise_ge_half W hW a ha haSmall s hs (H ω)
        hω.1.1.1 hω.1.1.2 hω.2
      filter_upwards [hev] with n hn
      obtain ⟨hn, hp⟩ := hn
      let d : Set.Iio a := ⟨c n ω, hn⟩
      have hd : d ∈ D n := by
        change d ∈ ((hfinite n).preimage Subtype.val_injective.injOn).toFinset
        simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_range]
        exact ⟨ω, rfl⟩
      have hAd : ω ∈ A n d := ⟨hω, rfl⟩
      have hp' : (1 / 2 : ℝ≥0∞) ≤ q d ω := hp
      calc
        _ ≤ q d ω := hp'
        _ = (A n d).indicator (q d) ω := (Set.indicator_of_mem hAd (q d)).symm
        _ ≤ f n ω := Finset.single_le_sum (fun e _ =>
          show 0 ≤ (A n e).indicator (q e) ω from zero_le) hd
    · rw [Set.indicator_of_notMem hω]
      exact zero_le
  have hstrict : (1 / 2 : ℝ≥0∞) * P L ≤ P (L ∩ B) := by
    calc
      _ = ∫⁻ ω, L.indicator (fun _ => (1 / 2 : ℝ≥0∞)) ω ∂P :=
        (lintegral_indicator_const hL _).symm
      _ ≤ ∫⁻ ω, liminf (fun n => f n ω) atTop ∂P := lintegral_mono hlim
      _ ≤ liminf (fun n => ∫⁻ ω, f n ω ∂P) atTop := lintegral_liminf_le hf
      _ ≤ P (L ∩ B) := liminf_le_of_le (by isBoundedDefault) (by
        intro b hb
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (hbound n))
  -- At the cap an actual hit already guarantees the terminal half-rise.
  have hcap : R ⊆ B := by
    intro ω hω
    have he := firstBarrierHit_eq_barrier a 0 r (X ω) (by
      obtain ⟨t, ht, he⟩ := hω.1.2
      exact ⟨t, ht, by simpa only [ContinuousMap.zero_apply, zero_add] using he⟩)
    change X ω (χ ω) = (0 : C(ℝ≥0, ℝ)) (χ ω) + r at he
    rw [hω.2] at he
    change H ω 0 + r / 2 ≤ H ω a + (a : ℝ)^2 / 2
    change H ω a + (a : ℝ)^2 / 2 - H ω 0 = 0 + r at he
    linarith only [he, hr]
  have hsplit : E = L ∪ R := by
    ext ω
    have hle := firstBarrierHit_le a 0 r (X ω)
    change (ω ∈ E) ↔ (ω ∈ E ∧ χ ω < a) ∨ (ω ∈ E ∧ χ ω = a)
    exact ⟨fun he => (lt_or_eq_of_le hle).elim (fun h => Or.inl ⟨he, h⟩)
      (fun h => Or.inr ⟨he, h⟩), fun h => h.elim And.left And.left⟩
  have hdisj : Disjoint L R := Set.disjoint_left.mpr (by
    intro ω h₁ h₂
    have hlt : χ ω < a := h₁.2
    have heq : χ ω = a := h₂.2
    exact (ne_of_lt hlt) heq)
  have hright : (1 / 2 : ℝ≥0∞) * P R ≤ P (R ∩ B) := by
    rw [Set.inter_eq_left.mpr hcap]
    exact mul_le_of_le_one_left' (by norm_num)
  rw [hsplit, measure_union hdisj hR, mul_add, Set.union_inter_distrib_right,
    measure_union (hdisj.mono Set.inter_subset_left Set.inter_subset_left) (hR.inter hB)]
  exact add_le_add hstrict hright

/-- CGH `p.locreg`: a fixed-cap decreasing-event comparison gives an absolute
bound on bad retention after a guarded first hit (KM-OUTLINE-INT, §2). -/
theorem cgh_guarded_rise_bad_retention_le_of_deterministic_comparison
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (H : Ω → C(ℝ, ℝ)) (hH : Measurable H)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (a : ℝ≥0) (ha : 0 < a) (haSmall : (a : ℝ) ≤ 1)
    (s : ℝ) (hs : 32 ≤ s)
    (hcomp : ∀ (c : ℝ≥0) (hc : c < a),
      let r := s * Real.sqrt (a : ℝ)
      let h₂ : (c : ℝ) < 2 := by
        have hca : (c : ℝ) < a := hc
        linarith only [hca, haSmall]
      let O := fun ω => ((H ω).restrict (Set.Iic (c : ℝ)),
        (H ω).restrict (Set.Ici (2 : ℝ)))
      let V := fun ω => (H ω).restrict (Set.Icc (c : ℝ) (2 : ℝ))
      let C := condDistrib V O P
      let F := fun ω => PathLaws.brownianBridgeLaw h₂ (H ω c) (H ω 2) W
      let U := fun ω => {p : C(Set.Icc (c : ℝ) (2 : ℝ), ℝ) |
        p ⟨a, hc.le, by linarith only [haSmall]⟩ + (a : ℝ)^2 / 2 ≤
          min (s / 4) (H ω 0 + 3 * r / 8)}
      ∀ᵐ ω ∂P, C (O ω) (U ω) ≤ (F ω : Measure _) (U ω)) :
    let r := s * Real.sqrt (a : ℝ)
    let X := fun ω => (⟨fun u : ℝ≥0 => H ω u + (u : ℝ)^2 / 2 - H ω 0,
      by fun_prop⟩ : C(ℝ≥0, ℝ))
    let G := {ω | H ω 0 ≤ s / 4 ∧ -s / 4 ≤ H ω 2 + 2}
    let E := G ∩ {ω | ∃ u : ℝ≥0, u ≤ a ∧ X ω u = r}
    P (E ∩ {ω | H ω a + (a : ℝ)^2 / 2 ≤ s / 4 ∧
      H ω a + (a : ℝ)^2 / 2 < H ω 0 + 3 * r / 8}) ≤
      ENNReal.ofReal (Real.exp (-(s ^ 2) / 8192)) := by
  classical
  intro r X G E
  -- The two endpoint restrictions imply the closed event at their minimum.
  let B := {ω | H ω a + (a : ℝ)^2 / 2 ≤ min (s / 4) (H ω 0 + 3 * r / 8)}
  suffices P (E ∩ B) ≤ ENNReal.ofReal (Real.exp (-(s ^ 2) / 8192)) by
    apply (measure_mono ?_).trans this
    rintro ω ⟨he, h₁, h₂⟩
    exact ⟨he, le_min h₁ h₂.le⟩
  let χ := fun ω => firstBarrierHit a 0 r (X ω)
  let c := fun n ω => PathLaws.cappedDyadicCeil a n (χ ω)
  let L := E ∩ {ω | χ ω < a}

  have heval (t : ℝ) : Measurable (fun ω => H ω t) :=
    (ContinuousMap.measurable_eval t).comp hH
  -- The shared setup gives the measurable guarded hit and dyadic caps.
  obtain ⟨_, _, _, hL, hcaps⟩ := guarded_first_hit_setup H hH a r s
  have hB : MeasurableSet B :=
    measurableSet_le ((heval a).add_const _) (measurable_const.min ((heval 0).add_const _))
  have hr : 0 < r := mul_pos (by linarith only [hs]) (Real.sqrt_pos.mpr ha)
  have ha₂ : (a : ℝ) < 2 := by linarith only [haSmall]
  have h₂ (d : Set.Iio a) : (d.1 : ℝ) < 2 := lt_trans d.2 ha₂
  let u (d : Set.Iio a) : Set.Icc (d.1 : ℝ) (2 : ℝ) := ⟨a, d.2.le, ha₂.le⟩
  let U (d : Set.Iio a) (ω : Ω) :=
    {p : C(Set.Icc (d.1 : ℝ) (2 : ℝ), ℝ) |
      p (u d) + (a : ℝ)^2 / 2 ≤ min (s / 4) (H ω 0 + 3 * r / 8)}
  let q (d : Set.Iio a) (ω : Ω) : ℝ≥0∞ :=
    (PathLaws.brownianBridgeLaw (h₂ d) (H ω d.1) (H ω 2) W : Measure _) (U d ω)
  let A := fun n (d : Set.Iio a) => L ∩ {ω | c n ω = d.1}
  -- The endpoint kernel makes each deterministic free-bridge probability measurable.
  have hq (d : Set.Iio a) : Measurable (q d) := by
    let K := (bridgeKernel (h₂ d) W).comap
      (fun ω => (H ω d.1, H ω 2)) ((heval d.1).prodMk (heval 2))
    exact Kernel.measurable_kernel_prodMk_left (κ := K)
      (measurableSet_le (((ContinuousMap.measurable_eval (u d)).comp measurable_snd).add_const _)
        (measurable_const.min (((heval 0).comp measurable_fst).add_const _)))
  have hcmeas (n : ℕ) : Measurable (c n) := (hcaps n).1
  have hA (n : ℕ) (d : Set.Iio a) : MeasurableSet (A n d) :=
    hL.inter ((hcmeas n) (measurableSet_singleton d.1))
  -- On a deterministic branch, the retained hit and guards are literally exterior data.
  have hbranch (n : ℕ) (d : Set.Iio a) :
      P (A n d ∩ B) ≤ (∫⁻ ω in A n d, q d ω ∂P) := by
    let O := fun ω => ((H ω).restrict (Set.Iic (d.1 : ℝ)),
      (H ω).restrict (Set.Ici (2 : ℝ)))
    let V := fun ω => (H ω).restrict (Set.Icc (d.1 : ℝ) (2 : ℝ))
    have hO : Measurable O :=
      (((ContinuousMap.continuous_restrict _).measurable.comp hH).prodMk
        ((ContinuousMap.continuous_restrict _).measurable.comp hH))
    have hV : Measurable V := (ContinuousMap.continuous_restrict _).measurable.comp hH
    let z : Set.Iic (d.1 : ℝ) := ⟨0, d.1.coe_nonneg⟩
    let J := {v : (C(Set.Iic (d.1 : ℝ), ℝ) × C(Set.Ici (2 : ℝ), ℝ)) ×
        C(Set.Icc (d.1 : ℝ) (2 : ℝ), ℝ) |
      v.2 (u d) + (a : ℝ)^2 / 2 ≤ min (s / 4) (v.1.1 z + 3 * r / 8)}
    have hJ : MeasurableSet J :=
      measurableSet_le (((ContinuousMap.measurable_eval (u d)).comp measurable_snd).add_const _)
        (measurable_const.min (((ContinuousMap.measurable_eval z).comp measurable_fst.fst).add_const _))
    obtain ⟨S, hS, hAS⟩ := guarded_first_hit_branch_exterior H a ha₂ r s n d
    have hjoint : (fun ω => (O ω, V ω)) ⁻¹' J = B := rfl
    -- Disintegrate the joint event and apply the decreasing-event comparison.
    have hid := measure_joint_condDistrib P O V hO hV S hS J hJ
    rw [hAS, hjoint] at hid
    rw [hid]
    apply lintegral_mono_ae
    exact ae_restrict_of_ae (hcomp d.1 d.2)
  -- Actual hits at the right endpoint cannot belong to the lower event.
  have hbad : E ∩ B ⊆ L ∩ B := by
    rintro ω ⟨he, hb⟩
    have hle := firstBarrierHit_le a 0 r (X ω)
    have hlt : χ ω < a := by
      by_contra hn
      have heq : χ ω = a := le_antisymm hle (le_of_not_gt hn)
      have hh := firstBarrierHit_eq_barrier a 0 r (X ω) (by
        obtain ⟨t, ht, he⟩ := he.2
        exact ⟨t, ht, by simpa only [ContinuousMap.zero_apply, zero_add] using he⟩)
      change X ω (χ ω) = (0 : C(ℝ≥0, ℝ)) (χ ω) + r at hh
      rw [heq] at hh
      change H ω a + (a : ℝ)^2 / 2 - H ω 0 = 0 + r at hh
      change H ω a + (a : ℝ)^2 / 2 ≤ min (s / 4) (H ω 0 + 3 * r / 8) at hb
      have hb' := (le_min_iff.mp hb).2
      linarith only [hh, hb', hr]
    exact ⟨⟨he, hlt⟩, hb⟩
  -- Enumerate the strict cap values and include the excluded cap as a unit cost.
  have hfinite (n : ℕ) : (Set.range (c n)).Finite := (hcaps n).2
  let D (n : ℕ) : Finset (Set.Iio a) :=
    ((hfinite n).preimage Subtype.val_injective.injOn).toFinset
  let T (n : ℕ) := L ∩ {ω | c n ω = a}
  have hT (n : ℕ) : MeasurableSet (T n) :=
    hL.inter ((hcmeas n) (measurableSet_singleton a))
  let f (n : ℕ) (ω : Ω) : ℝ≥0∞ :=
    (∑ d ∈ D n, (A n d).indicator (q d) ω) + (T n).indicator (fun _ => 1) ω
  have hsum (n : ℕ) : Measurable (fun ω => ∑ d ∈ D n, (A n d).indicator (q d) ω) :=
    Finset.measurable_sum _ (fun d _ => (hq d).indicator (hA n d))
  have hf (n : ℕ) : Measurable (f n) := (hsum n).add (measurable_const.indicator (hT n))
  have hdmem (n : ℕ) (ω : Ω) (hn : c n ω < a) : (⟨c n ω, hn⟩ : Set.Iio a) ∈ D n := by
    change (⟨c n ω, hn⟩ : Set.Iio a) ∈ ((hfinite n).preimage Subtype.val_injective.injOn).toFinset
    simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_range]
    exact ⟨ω, rfl⟩
  have hstrictval (n : ℕ) (ω : Ω) (hω : ω ∈ L) (hn : c n ω < a) :
      f n ω = q ⟨c n ω, hn⟩ ω := by
    have hd := hdmem n ω hn
    have hs : (∑ d ∈ D n, (A n d).indicator (q d) ω) = q ⟨c n ω, hn⟩ ω := by
      rw [Finset.sum_eq_single_of_mem ⟨c n ω, hn⟩ hd]
      · exact Set.indicator_of_mem (show ω ∈ A n ⟨c n ω, hn⟩ from ⟨hω, rfl⟩) _
      · intro d _ hne
        apply Set.indicator_of_notMem
        rintro ⟨_, he⟩
        exact hne (Subtype.ext he.symm)
    have ht : ω ∉ T n := by
      rintro ⟨_, he⟩
      exact (ne_of_lt hn) he
    simp only [f, hs, Set.indicator_of_notMem ht, add_zero]
  have hzero (n : ℕ) (ω : Ω) (hω : ω ∉ L) : f n ω = 0 := by
    have hs : (∑ d ∈ D n, (A n d).indicator (q d) ω) = 0 := by
      apply Finset.sum_eq_zero
      intro d _
      apply Set.indicator_of_notMem
      exact fun hd => hω hd.1
    simp only [f, hs, Set.indicator_of_notMem (show ω ∉ T n from fun ht => hω ht.1), add_zero]
  have hcapval (n : ℕ) (ω : Ω) (hω : ω ∈ L) (hn : c n ω = a) : f n ω = 1 := by
    have hs : (∑ d ∈ D n, (A n d).indicator (q d) ω) = 0 := by
      apply Finset.sum_eq_zero
      intro d _
      apply Set.indicator_of_notMem
      rintro ⟨_, he⟩
      have : d.1 = a := he.symm.trans hn
      exact (ne_of_lt (show d.val < a from d.property)) this
    simp only [f, hs, Set.indicator_of_mem (show ω ∈ T n from ⟨hω, hn⟩), zero_add]
  -- Each strict branch has the free lower probability; the cap costs at most one.
  have hbound (n : ℕ) : P (E ∩ B) ≤ ∫⁻ ω, f n ω ∂P := by
    have hcover : L ∩ B ⊆ (⋃ d ∈ D n, A n d ∩ B) ∪ T n := by
      rintro ω ⟨hω, hb⟩
      have hc := ((firstBarrierHit_dyadic a 0 r).2.2.1 n (X ω)).2
      rcases lt_or_eq_of_le hc with hn | hn
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨⟨c n ω, hn⟩, hdmem n ω hn, ⟨⟨hω, rfl⟩, hb⟩⟩)
      · exact Or.inr ⟨hω, hn⟩
    have hdisj : ∀ d ∈ D n, ∀ e ∈ D n, d ≠ e → Disjoint (A n d ∩ B) (A n e ∩ B) := by
      intro d _ e _ hde
      apply Set.disjoint_left.mpr
      rintro ω ⟨⟨_, hd⟩, _⟩ ⟨⟨_, he⟩, _⟩
      exact hde (Subtype.ext (hd.symm.trans he))
    calc
      P (E ∩ B) ≤ P (L ∩ B) := measure_mono hbad
      _ ≤ P ((⋃ d ∈ D n, A n d ∩ B) ∪ T n) := measure_mono hcover
      _ ≤ P (⋃ d ∈ D n, A n d ∩ B) + P (T n) := measure_union_le _ _
      _ = (∑ d ∈ D n, P (A n d ∩ B)) + P (T n) := by
        rw [measure_biUnion_finset hdisj (fun d _ => (hA n d).inter hB)]
      _ ≤ (∑ d ∈ D n, ∫⁻ ω in A n d, q d ω ∂P) + P (T n) :=
        add_le_add (Finset.sum_le_sum (fun d _ => hbranch n d)) le_rfl
      _ = ∫⁻ ω, f n ω ∂P := by
        rw [show (∫⁻ ω, f n ω ∂P) =
          (∫⁻ ω, ∑ d ∈ D n, (A n d).indicator (q d) ω ∂P) +
            ∫⁻ ω, (T n).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P from
          lintegral_add_left (hsum n) _]
        rw [lintegral_finsetSum (D n) (fun d _ => (hq d).indicator (hA n d)),
          lintegral_indicator_const (hT n)]
        simp only [one_mul, lintegral_indicator (hA n _)]
  -- Reverse Fatou applies because all branch probabilities are at most one.
  have hunit (n : ℕ) (ω : Ω) : f n ω ≤ 1 := by
    by_cases hω : ω ∈ L
    · have hc := ((firstBarrierHit_dyadic a 0 r).2.2.1 n (X ω)).2
      rcases lt_or_eq_of_le hc with hn | hn
      · rw [hstrictval n ω hω hn]
        change (PathLaws.brownianBridgeLaw (h₂ ⟨c n ω, hn⟩)
          (H ω (c n ω)) (H ω 2) W : Measure _) (U ⟨c n ω, hn⟩ ω) ≤ 1
        exact (measure_mono (μ := (PathLaws.brownianBridgeLaw (h₂ ⟨c n ω, hn⟩)
          (H ω (c n ω)) (H ω 2) W : Measure C(Set.Icc (c n ω : ℝ) (2 : ℝ), ℝ)))
            (Set.subset_univ _)).trans_eq measure_univ
      · rw [hcapval n ω hω hn]
    · rw [hzero n ω hω]
      exact zero_le
  have hlim (ω : Ω) : limsup (fun n => f n ω) atTop ≤
      ENNReal.ofReal (Real.exp (-(s ^ 2) / 8192)) := by
    by_cases hω : ω ∈ L
    · apply limsup_le_of_le (by isBoundedDefault)
      have hev := cgh_free_bridge_dyadic_first_hit_full_width_lower_tail W hW a ha haSmall s hs
        (H ω) hω.1.1.2 hω.2
      filter_upwards [hev] with n hn
      obtain ⟨hn, hp⟩ := hn
      rw [hstrictval n ω hω hn]
      exact hp
    · have hz : (fun n => f n ω) = fun _ => 0 := by
        funext n
        exact hzero n ω hω
      rw [hz, limsup_const]
      exact zero_le
  calc
    P (E ∩ B) ≤ limsup (fun n => ∫⁻ ω, f n ω ∂P) atTop := by
      apply le_limsup_of_le (by isBoundedDefault)
      intro b hb
      obtain ⟨n, hn⟩ := hb.exists
      exact (hbound n).trans hn
    _ ≤ ∫⁻ ω, limsup (fun n => f n ω) atTop ∂P :=
      limsup_lintegral_le (fun _ => 1) hf (fun n => Filter.Eventually.of_forall (hunit n)) (by simp)
    _ ≤ ∫⁻ _ω, ENNReal.ofReal (Real.exp (-(s ^ 2) / 8192)) ∂P := lintegral_mono hlim
    _ = ENNReal.ofReal (Real.exp (-(s ^ 2) / 8192)) := by simp

end KPZErgodicity
