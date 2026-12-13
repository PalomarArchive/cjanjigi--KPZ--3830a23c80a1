module

public import PathLaws.Polymer.OCY.TodaDoobTopBridge
public import PathLaws.BrownianBridgeGibbs.Exterior
public import PathLaws.BrownianBridgeGibbs.Update

/-! The interior top-coordinate bridge in Corwin–Hammond, `RNFKeqnSpec`. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ContDiff Topology NNReal ENNReal

namespace PathLaws.Polymer.OCY
private abbrev Window (a b : ℝ≥0) := C(Icc (a : ℝ) (b : ℝ), ℝ)
private abbrev ExteriorDomain (t a b : ℝ≥0) := ↥((Iic a ∪ Ici b) ∩ Iic t)
private abbrev Bonds (N : ℕ) := {i : Fin N // i.1 = 0}
private abbrev Observation (N : ℕ) (t a b : ℝ≥0) :=
  C(ExteriorDomain t a b, ℝ) × (Fin N → C(Icc (0 : ℝ) (t : ℝ), ℝ))
private abbrev BridgeData (N : ℕ) (a b : ℝ≥0) := (ℝ × ℝ) × (Bonds N → Window a b)
private instance exterior_locallyCompact (t a b : ℝ≥0) :
    LocallyCompactSpace (ExteriorDomain t a b) :=
  ((isClosed_Iic.union isClosed_Ici).inter isClosed_Iic).locallyCompactSpace
private def observe {N : ℕ} (t a b : ℝ≥0) (x : TodaState N)
    (w : InputPaths N) : Observation N t a b :=
  (⟨fun v => x 0 + w 0 v.1, by fun_prop⟩,
    fun i => brownianSegment t (x i.succ) (w i.succ))
private def segment {N : ℕ} (a b : ℝ≥0) (x : TodaState N)
    (w : InputPaths N) : Window a b :=
  ⟨fun u => x 0 + w 0 ⟨u.1, a.coe_nonneg.trans u.2.1⟩, by fun_prop⟩
private def minimal {N : ℕ} {t a b : ℝ≥0} (hab : a < b) (hbt : b ≤ t)
    (o : Observation N t a b) : BridgeData N a b :=
  ((o.1 ⟨a, Or.inl le_rfl, hab.le.trans hbt⟩, o.1 ⟨b, Or.inr le_rfl, hbt⟩),
    fun i => ⟨fun u => o.2 i.1 ⟨u.1, a.coe_nonneg.trans u.2.1,
      u.2.2.trans (show (b : ℝ) ≤ t from hbt)⟩, by fun_prop⟩)
private theorem continuous_observe {N : ℕ} (t a b : ℝ≥0) (x : TodaState N) :
    Continuous (observe t a b x) := by
  apply Continuous.prodMk
  · apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : InputPaths N × ExteriorDomain t a b => x 0 + p.1 0 p.2.1)
    fun_prop
  · apply continuous_pi
    intro i
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : InputPaths N × Icc (0 : ℝ) (t : ℝ) =>
      x i.succ + p.1 i.succ ⟨p.2.1, p.2.2.1⟩)
    fun_prop
private theorem continuous_segment {N : ℕ} (a b : ℝ≥0) (x : TodaState N) :
    Continuous (segment a b x) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : InputPaths N × Icc (a : ℝ) (b : ℝ) =>
    x 0 + p.1 0 ⟨p.2.1, a.coe_nonneg.trans p.2.2.1⟩)
  fun_prop
private theorem continuous_minimal {N : ℕ} {t a b : ℝ≥0}
    (hab : a < b) (hbt : b ≤ t) : Continuous (@minimal N t a b hab hbt) := by
  apply Continuous.prodMk
  · exact ((continuous_eval_const _).comp continuous_fst).prodMk
      ((continuous_eval_const _).comp continuous_fst)
  · apply continuous_pi
    intro i
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : Observation N t a b × Icc (a : ℝ) (b : ℝ) =>
      p.1.2 i.1 ⟨p.2.1, a.coe_nonneg.trans p.2.2.1,
        p.2.2.2.trans (show (b : ℝ) ≤ t from hbt)⟩)
    fun_prop
private noncomputable def topBond {N : ℕ} {a b : ℝ≥0}
    (d : BridgeData N a b) (z : Window a b) (u : Icc (a : ℝ) (b : ℝ)) : ℝ :=
  ∑ i : Bonds N, Real.exp (d.2 i u - z u)
private noncomputable def topWeight {N : ℕ} {a b : ℝ≥0}
    (d : BridgeData N a b) (z : Window a b) : ℝ :=
  Real.exp (-(∫ u, topBond d z u ∂volume.comap Subtype.val))
-- Coarsening an observation preserves a kernel that already factors through it.
private theorem coarsen_joint {A D E : Type*}
    [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace E]
    (μ : Measure A) [SFinite μ] (κ : Kernel A E) [IsMarkovKernel κ]
    (B : Kernel D E) [IsMarkovKernel B] (r : A → D) (hr : Measurable r)
    (hκ : ∀ a, κ a = B (r a)) :
    (μ ⊗ₘ κ).map (fun p => (r p.1, p.2)) = (μ.map r) ⊗ₘ B := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (by fun_prop), Measure.lintegral_compProd (by fun_prop),
    Measure.lintegral_compProd hf,
    lintegral_map (hf.lintegral_kernel_prod_right' (κ := B)) hr]
  exact lintegral_congr fun a => by rw [hκ a]
-- An independent lower observation can be adjoined before the coarsening.
private theorem adjoin_joint {A D E L : Type*}
    [MeasurableSpace A] [MeasurableSpace D] [MeasurableSpace E] [MeasurableSpace L]
    (μ : Measure A) (ν : Measure L) [SFinite μ] [SFinite ν]
    (κ : Kernel A E) [IsMarkovKernel κ] (B : Kernel (D × L) E) [IsMarkovKernel B]
    (r : A → D) (hr : Measurable r) (hκ : ∀ a l, κ a = B (r a, l)) :
    ((μ ⊗ₘ κ).prod ν).map (fun p => ((r p.1.1, p.2), p.1.2)) =
      ((μ.map r).prod ν) ⊗ₘ B := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hm : Measurable (fun p : (A × E) × L => f ((r p.1.1, p.2), p.1.2)) := by
    fun_prop
  rw [lintegral_map hf (by fun_prop), lintegral_prod _ hm.aemeasurable,
    Measure.lintegral_compProd hm.lintegral_prod_right,
    Measure.lintegral_compProd hf,
    lintegral_prod _ (hf.lintegral_kernel_prod_right' (κ := B)).aemeasurable]
  rw [lintegral_map (by fun_prop) hr]
  apply lintegral_congr
  intro e
  rw [lintegral_lintegral_swap]
  · apply lintegral_congr
    intro l
    rw [hκ e l]
  · exact (hm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
private theorem masked_sum {N : ℕ} (f : Fin N → ℝ) :
    (∑ i : Fin N, if i.1 = 0 then f i else 0) = ∑ i : Bonds N, f i.1 := by
  classical
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) f
private noncomputable def extendLower {N : ℕ} {a b : ℝ≥0}
    (d : BridgeData N a b) (i : Fin N) : Window a b :=
  if hi : i.1 = 0 then d.2 ⟨i, hi⟩ else 0
private theorem weight_data (N : ℕ) {a b : ℝ≥0} (hab : a < b)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    (∀ d z, Integrable (@topBond N a b d z) (volume.comap Subtype.val)) ∧
    Measurable (Function.uncurry (@topWeight N a b)) ∧
    (∀ d z, 0 < @topWeight N a b d z ∧ topWeight d z ≤ 1) ∧
    (∀ d : BridgeData N a b, Integrable (topWeight d)
        (brownianBridgeLaw (show (a : ℝ) < b from hab) d.1.1 d.1.2 W : Measure (Window a b)) ∧
      0 < ∫ z, topWeight d z
        ∂(brownianBridgeLaw (show (a : ℝ) < b from hab) d.1.1 d.1.2 W : Measure (Window a b))) := by
  classical
  let V := fun (l : Fin N → Window a b) (z : Window a b) (u : Icc (a : ℝ) (b : ℝ)) =>
    ∑ i : Fin N, if i.1 = 0 then Real.exp (l i u - z u) else 0
  have heq (d : BridgeData N a b) (z) : V (extendLower d) z = topBond d z := by
    funext u
    dsimp only [V, topBond]
    rw [masked_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [extendLower, dite_eq_left i.2]
  have hm : Measurable (@extendLower N a b) := .of_eval fun i => by
    by_cases hi : i.1 = 0
    · simp only [extendLower, dite_eq_left hi]
      exact (measurable_pi_apply (⟨i, hi⟩ : Bonds N)).comp measurable_snd
    · simp only [extendLower, dite_eq_right hi]
      exact measurable_const
  have hsections (d : BridgeData N a b) := exists_top_bridge_disintegration N
    (show (a : ℝ) < b from hab) (fun _ => d.1.1) (fun _ => d.1.2) W
  obtain ⟨_, _, _, _, _, hi, hm0, hb, _, _⟩ := hsections ((0, 0), 0)
  change (∀ l z, Integrable (V l z) _) at hi
  change Measurable (Function.uncurry (fun l z => Real.exp (-(∫ u, V l z u ∂_)))) at hm0
  change (∀ l z, 0 < Real.exp (-(∫ u, V l z u ∂_)) ∧
    Real.exp (-(∫ u, V l z u ∂_)) ≤ 1) at hb
  refine ⟨fun d z => heq d z ▸ hi (extendLower d) z, ?_, ?_, ?_⟩
  · convert hm0.comp ((hm.comp measurable_fst).prodMk measurable_snd) using 1
    funext p
    change topWeight p.1 p.2 = Real.exp (-(∫ u, V (extendLower p.1) p.2 u ∂_))
    rw [heq]
    rfl
  · intro d z
    simpa only [heq, topWeight] using hb (extendLower d) z
  · intro d
    obtain ⟨_, _, _, _, _, _, _, _, h, _⟩ := hsections d
    change (∀ l, Integrable (fun z => Real.exp (-(∫ u, V l z u ∂_))) _ ∧
      0 < ∫ z, Real.exp (-(∫ u, V l z u ∂_)) ∂_) at h
    have hh := h (extendLower d)
    simp_rw [heq] at hh
    exact hh
private theorem free_joint (N : ℕ) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (x : TodaState N) {t a b : ℝ≥0} (hab : a < b) (hbt : b ≤ t) :
    let κ := (BrownianBridgeGibbs.bridgeKernel (show (a : ℝ) < b from hab) W).comap
      (fun o : Observation N t a b => (minimal hab hbt o).1)
      ((continuous_minimal hab hbt).fst.measurable)
    (brownianInputLaw N W).map (fun w => (observe t a b x w, segment a b x w)) =
      ((brownianInputLaw N W).map (observe t a b x)) ⊗ₘ κ := by
  intro κ
  let : LocallyCompactSpace ↥(Iic a ∪ Ici b) :=
    (isClosed_Iic.union isClosed_Ici).locallyCompactSpace
  let X := C(↥(Iic a ∪ Ici b), ℝ)
  let e : C(ℝ≥0, ℝ) → X := fun w => ⟨fun v => x 0 + w v.1, by fun_prop⟩
  let u : C(ℝ≥0, ℝ) → Window a b := fun w =>
    ⟨fun s => x 0 + w ⟨s.1, a.coe_nonneg.trans s.2.1⟩, by fun_prop⟩
  let r : X → C(ExteriorDomain t a b, ℝ) := fun z =>
    ⟨fun v => z ⟨v.1, v.2.1⟩, by fun_prop⟩
  have hr : Measurable r := ContinuousMap.measurable_iff_eval.mpr fun v =>
    ContinuousMap.measurable_eval (⟨v.1, v.2.1⟩ : ↥(Iic a ∪ Ici b))
  have he : Measurable e := ContinuousMap.measurable_iff_eval.mpr fun v =>
    measurable_const.add (ContinuousMap.measurable_eval v.1)
  have hu : Measurable u := ContinuousMap.measurable_iff_eval.mpr fun s =>
    measurable_const.add (ContinuousMap.measurable_eval (⟨s.1, a.coe_nonneg.trans s.2.1⟩ : ℝ≥0))
  let L := fun w : Fin N → C(ℝ≥0, ℝ) => fun i => brownianSegment t (x i.succ) (w i)
  have hL : Measurable L := .of_eval fun i =>
    ContinuousMap.measurable_iff_eval.mpr fun s =>
      measurable_const.add ((ContinuousMap.measurable_eval (⟨s.1, s.2.1⟩ : ℝ≥0)).comp
        (measurable_pi_apply i))
  let ν := Measure.pi (fun _ : Fin N => W.toMeasure)
  obtain ⟨κ₁, hκ₁, hκa, _, hscalar⟩ :=
    BrownianBridgeGibbs.hasCondDistrib_segment_given_exterior W hW (x 0) hab
  have := hκ₁
  have hsplit : (brownianInputLaw N W).map
      (fun w => (w 0, fun i : Fin N => w i.succ)) = W.toMeasure.prod ν := by
    have hh := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (N + 1) => W.toMeasure) 0).map_eq
    convert hh using 1
    congr 1
  have hraw : (brownianInputLaw N W).map
      (fun w => ((e (w 0), u (w 0)), L (fun i => w i.succ))) =
        ((W.toMeasure.map e) ⊗ₘ κ₁).prod (ν.map L) := by
    rw [← hscalar, Measure.map_prod_map _ _ (he.prodMk hu) hL, ← hsplit,
      Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hj := congrArg (fun μ => μ.map
    (fun p : (X × Window a b) × (Fin N → C(Icc (0 : ℝ) (t : ℝ), ℝ)) =>
      ((r p.1.1, p.2), p.1.2))) hraw
  rw [Measure.map_map (by fun_prop) (by fun_prop)] at hj
  rw [adjoin_joint (W.toMeasure.map e) (ν.map L) κ₁ κ r hr
    (fun z _ => hκa z)] at hj
  change (brownianInputLaw N W).map
    (fun w => (observe t a b x w, segment a b x w)) = _ at hj
  have ho := congrArg Measure.fst hj
  rw [Measure.fst_map_prodMk (continuous_observe t a b x).measurable
    (continuous_segment a b x).measurable, Measure.fst_compProd] at ho
  rw [ho]
  exact hj
private noncomputable def lowerBond {N : ℕ} {t : ℝ≥0}
    (l : Fin N → C(Icc (0 : ℝ) (t : ℝ), ℝ)) (s : Icc (0 : ℝ) (t : ℝ)) : ℝ :=
  ∑ i : Fin N, if i.1 = 0 then 0 else
    Real.exp (Fin.cons (α := fun _ => ℝ) 0 (fun j => l j s) i.succ -
      Fin.cons (α := fun _ => ℝ) 0 (fun j => l j s) i.castSucc)
private theorem bond_split {N : ℕ} (p : Fin (N + 1) → ℝ) :
    (∑ i : Fin N, Real.exp (p i.succ - p i.castSucc)) =
      (∑ i : Fin N, if i.1 = 0 then 0 else
        Real.exp (Fin.cons (α := fun _ => ℝ) 0 (fun j => p j.succ) i.succ -
          Fin.cons (α := fun _ => ℝ) 0 (fun j => p j.succ) i.castSucc)) +
      ∑ i : Bonds N, Real.exp (p i.1.succ - p 0) := by
  rw [← masked_sum (fun i : Fin N => Real.exp (p i.succ - p 0))]
  cases N with
  | zero => simp
  | succ n => simp [Fin.sum_univ_succ, Fin.castSucc_succ, add_comm]
private def leftTime {t a b : ℝ≥0} (hab : a < b) (hbt : b ≤ t)
    (s : Icc (0 : ℝ) (a : ℝ)) : ExteriorDomain t a b :=
  ⟨⟨s.1, s.2.1⟩, Or.inl s.2.2, s.2.2.trans (hab.le.trans hbt)⟩
private def rightTime {t a b : ℝ≥0} (s : Icc (b : ℝ) (t : ℝ)) : ExteriorDomain t a b :=
  ⟨⟨s.1, b.coe_nonneg.trans s.2.1⟩, Or.inr s.2.1, s.2.2⟩
private noncomputable def outsideBond {N : ℕ} {t a b : ℝ≥0}
    (o : Observation N t a b) (v : ExteriorDomain t a b) : ℝ :=
  ∑ i : Bonds N, Real.exp (o.2 i.1 ⟨(v.1 : ℝ), v.1.coe_nonneg, v.2.2⟩ - o.1 v)
private def terminal {N : ℕ} {t a b : ℝ≥0} (hbt : b ≤ t)
    (o : Observation N t a b) : TodaState N :=
  Fin.cons (o.1 ⟨t, Or.inr hbt, le_rfl⟩) (fun i => o.2 i ⟨t, t.coe_nonneg, le_rfl⟩)
private noncomputable def observedFactor {N : ℕ} {t a b : ℝ≥0}
    (hab : a < b) (hbt : b ≤ t) (ψ : TodaState N → ℝ) (x : TodaState N)
    (o : Observation N t a b) : ℝ :=
  Real.exp (-((∫ s : Icc (0 : ℝ) (a : ℝ), outsideBond o (leftTime hab hbt s)
      ∂volume.comap Subtype.val) +
    (∫ s : Icc (b : ℝ) (t : ℝ), outsideBond o (rightTime s) ∂volume.comap Subtype.val) +
    (∫ s, lowerBond o.2 s ∂volume.comap Subtype.val))) * ψ (terminal hbt o) / ψ x
private instance finite_time (p q : ℝ) :
    IsFiniteMeasure (volume.comap (Subtype.val : Icc p q → ℝ)) := by
  constructor
  rw [comap_subtype_coe_apply measurableSet_Icc, Subtype.coe_image_univ]
  exact measure_Icc_lt_top
private theorem continuous_lower {N : ℕ} (t : ℝ≥0) :
    Continuous (fun p : (Fin N → C(Icc (0 : ℝ) (t : ℝ), ℝ)) × Icc (0 : ℝ) (t : ℝ) =>
      lowerBond p.1 p.2) := by
  apply continuous_finsetSum
  intro i _
  by_cases hi : i.1 = 0
  · simp only [ite_eq_left hi]
    exact continuous_const
  · simp only [ite_eq_right hi]
    have hc : Continuous (fun p : (Fin N → C(Icc (0 : ℝ) (t : ℝ), ℝ)) ×
        Icc (0 : ℝ) (t : ℝ) => Fin.cons (α := fun _ => ℝ) 0 (fun j => p.1 j p.2)) := by
      apply continuous_pi
      intro j
      refine Fin.cases (by fun_prop) (fun k => ?_) j
      simp only [Fin.cons_succ]
      fun_prop
    exact (((continuous_apply i.succ).comp hc).sub
      ((continuous_apply i.castSucc).comp hc)).rexp
private theorem measurable_factor {N : ℕ} {t a b : ℝ≥0} (hab : a < b) (hbt : b ≤ t)
    (ψ : TodaState N → ℝ) (hψ : Continuous ψ) (x : TodaState N) :
    Measurable (observedFactor hab hbt ψ x) := by
  have hc : Continuous (fun p : Observation N t a b × ExteriorDomain t a b =>
      outsideBond p.1 p.2) := by
    apply continuous_finsetSum
    intro i _
    change Continuous (fun p : Observation N t a b × ExteriorDomain t a b =>
      Real.exp (p.1.2 i.1 ⟨(p.2.1 : ℝ), p.2.1.coe_nonneg, p.2.2.2⟩ - p.1.1 p.2))
    fun_prop
  have hl := (hc.comp (continuous_fst.prodMk
    (show Continuous (fun p : Observation N t a b × Icc (0 : ℝ) (a : ℝ) =>
      leftTime hab hbt p.2) by unfold leftTime; fun_prop))).stronglyMeasurable.integral_prod_right'
        (ν := volume.comap (Subtype.val : Icc (0 : ℝ) (a : ℝ) → ℝ))
  have hr := (hc.comp (continuous_fst.prodMk
    (show Continuous (fun p : Observation N t a b × Icc (b : ℝ) (t : ℝ) =>
      @rightTime t a b p.2) by unfold rightTime; fun_prop))).stronglyMeasurable.integral_prod_right'
        (ν := volume.comap (Subtype.val : Icc (b : ℝ) (t : ℝ) → ℝ))
  have hm := ((continuous_lower t).comp
    ((continuous_fst : Continuous (fun p : Observation N t a b × Icc (0 : ℝ) (t : ℝ) =>
      p.1)).snd.prodMk continuous_snd)).stronglyMeasurable.integral_prod_right'
        (ν := volume.comap (Subtype.val : Icc (0 : ℝ) (t : ℝ) → ℝ))
  have hy : Continuous (@terminal N t a b hbt) := by
    apply continuous_pi
    intro i
    refine Fin.cases (by unfold terminal; simp only [Fin.cons_zero]; fun_prop)
      (fun j => ?_) i
    simp only [terminal, Fin.cons_succ]
    fun_prop
  exact (((hl.measurable.add hr.measurable).add hm.measurable).neg.exp.mul
    (hψ.comp hy).measurable).div_const _
private theorem integral_window {p q : ℝ≥0} (hpq : p ≤ q) (f : ℝ → ℝ) :
    (∫ s : Icc (p : ℝ) (q : ℝ), f s ∂volume.comap Subtype.val) =
      ∫ s in (p : ℝ)..(q : ℝ), f s := by
  rw [integral_subtype_comap measurableSet_Icc, integral_Icc_eq_integral_Ioc]
  exact (intervalIntegral.integral_of_le (show (p : ℝ) ≤ q from hpq)).symm
private theorem density_factor {N : ℕ} {t a b : ℝ≥0} (hab : a < b) (hbt : b ≤ t)
    (ψ : TodaState N → ℝ) (x : TodaState N) (w : InputPaths N) :
    Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
      Real.exp ((x i.succ + w i.succ s.toNNReal) -
        (x i.castSucc + w i.castSucc s.toNNReal)))) * ψ (fun i => x i + w i t) / ψ x =
      observedFactor hab hbt ψ x (observe t a b x w) *
        topWeight (minimal hab hbt (observe t a b x w)) (segment a b x w) := by
  classical
  let V := fun s : ℝ => ∑ i : Fin N, Real.exp ((x i.succ + w i.succ s.toNNReal) -
    (x i.castSucc + w i.castSucc s.toNNReal))
  let f := fun s : ℝ => ∑ i : Bonds N,
    Real.exp ((x i.1.succ + w i.1.succ s.toNNReal) - (x 0 + w 0 s.toNNReal))
  let g := fun s : ℝ => ∑ i : Fin N, if i.1 = 0 then 0 else
    Real.exp (Fin.cons (α := fun _ => ℝ) 0 (fun j => x j.succ + w j.succ s.toNNReal) i.succ -
      Fin.cons (α := fun _ => ℝ) 0 (fun j => x j.succ + w j.succ s.toNNReal) i.castSucc)
  -- The top bond is the only bond containing the resampled coordinate.
  have hsplit (s : ℝ) : V s = g s + f s :=
    bond_split (fun j => x j + w j s.toNNReal)
  have hf : Continuous f := by unfold f; fun_prop
  have hV : Continuous V := by unfold V; fun_prop
  have hg : Continuous g := by
    have he : g = fun s => V s - f s := funext fun s => by rw [hsplit]; ring
    rw [he]
    exact hV.sub hf
  -- Split the top-bond integral at the two endpoints, including degenerate exteriors.
  have hsum : (∫ s in 0..(t : ℝ), V s) =
      (∫ s in 0..(a : ℝ), f s) + (∫ s in (b : ℝ)..(t : ℝ), f s) +
      (∫ s in 0..(t : ℝ), g s) + (∫ s in (a : ℝ)..(b : ℝ), f s) := by
    simp_rw [hsplit]
    rw [intervalIntegral.integral_add (hg.intervalIntegrable _ _) (hf.intervalIntegrable _ _),
      ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable 0 (a : ℝ))
        (hf.intervalIntegrable (a : ℝ) (t : ℝ)),
      ← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (a : ℝ) (b : ℝ))
        (hf.intervalIntegrable (b : ℝ) (t : ℝ))]
    ring
  have hl : (∫ s : Icc (0 : ℝ) (a : ℝ),
      outsideBond (observe t a b x w) (leftTime hab hbt s) ∂volume.comap Subtype.val) =
      ∫ s in 0..(a : ℝ), f s := by
    have h := integral_window (show (0 : ℝ≥0) ≤ a from zero_le) f
    simp only [NNReal.coe_zero] at h
    rw [← h]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by
      simp only [outsideBond, observe, leftTime, brownianSegment, ContinuousMap.coe_mk,
        f, Real.toNNReal_of_nonneg s.2.1]; rfl
  have hr : (∫ s : Icc (b : ℝ) (t : ℝ),
      outsideBond (observe t a b x w) (rightTime s) ∂volume.comap Subtype.val) =
      ∫ s in (b : ℝ)..(t : ℝ), f s := by
    rw [← integral_window hbt f]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by
      simp only [outsideBond, observe, rightTime, brownianSegment, ContinuousMap.coe_mk,
        f, Real.toNNReal_of_nonneg (b.coe_nonneg.trans s.2.1)]; rfl
  have hg' : (∫ s, lowerBond (observe t a b x w).2 s ∂volume.comap Subtype.val) =
      ∫ s in 0..(t : ℝ), g s := by
    have h := integral_window (show (0 : ℝ≥0) ≤ t from zero_le) g
    simp only [NNReal.coe_zero] at h
    rw [← h]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by
      simp only [lowerBond, observe, brownianSegment, ContinuousMap.coe_mk,
        g, Real.toNNReal_of_nonneg s.2.1]
      rfl
  have hi : (∫ s, topBond (minimal hab hbt (observe t a b x w)) (segment a b x w) s
      ∂volume.comap Subtype.val) = ∫ s in (a : ℝ)..(b : ℝ), f s := by
    rw [← integral_window hab.le f]
    apply integral_congr_ae
    exact ae_of_all _ fun s => by
      simp only [topBond, minimal, observe, segment, brownianSegment, ContinuousMap.coe_mk,
        f, Real.toNNReal_of_nonneg (a.coe_nonneg.trans s.2.1)]
      rfl
  have hy : terminal hbt (observe t a b x w) = fun i => x i + w i t := by
    ext i
    refine Fin.cases rfl (fun j => rfl) i
  change Real.exp (-(∫ s in 0..(t : ℝ), V s)) * _ / _ = _
  dsimp only [observedFactor, topWeight]
  rw [hl, hr, hg', hi, hy, hsum, neg_add, Real.exp_add]
  ring
private theorem normalized_formula {D X : Type*} [MeasurableSpace D] [MeasurableSpace X]
    (κ : Kernel D X) [IsMarkovKernel κ] (r : D → X → ℝ)
    (hr : Measurable (Function.uncurry r)) (hp : ∀ d z, 0 < r d z)
    (hb : ∀ d z, r d z ≤ 1) (hi : ∀ d, Integrable (r d) (κ d)) :
    let v : D → X → ℝ≥0 := fun d z => ⟨r d z, (hp d z).le⟩
    let hv : Measurable (Function.uncurry v) := hr.subtype_mk
    let hvp : ∀ d z, 0 < v d z := hp
    let hvb : ∀ d z, v d z ≤ 1 := hb
    ∀ d, BrownianBridgeGibbs.tiltedKernel κ v hv hvp 1 hvb d =
      (ENNReal.ofReal (∫ z, r d z ∂κ d))⁻¹ •
        (κ d).withDensity (fun z => ENNReal.ofReal (r d z)) := by
  intro v hv hvp hvb d
  have he : (BrownianBridgeGibbs.tiltMass κ v hv hvp 1 hvb d).val =
      ENNReal.ofReal (∫ z, r d z ∂κ d) :=
    (lintegral_congr fun z => ENNReal.ofReal_coe_nnreal.symm).trans
      (ofReal_integral_eq_lintegral_ofReal (hi d) (ae_of_all _ fun z => (hp d z).le)).symm
  rw [BrownianBridgeGibbs.tiltedKernel_apply κ v hv hvp 1 hvb d, he,
    ← withDensity_smul _ hr.of_uncurry_left.ennreal_ofReal]
  apply congrArg (κ d).withDensity
  funext z
  rw [Pi.smul_apply, smul_eq_mul]
  exact congrArg ((ENNReal.ofReal (∫ z, r d z ∂κ d))⁻¹ * ·)
    (ENNReal.ofReal_coe_nnreal (p := v d z)).symm
-- Push a density that is measurable in the observed pair.
private theorem map_density {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    (P : Measure Ω) (f : Ω → D) (hf : Measurable f) (r : D → ℝ≥0∞) (hr : Measurable r) :
    (P.withDensity (fun w => r (f w))).map f = (P.map f).withDensity r := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg hf, lintegral_withDensity_eq_lintegral_mul P (f := fun w => r (f w)) (g := fun w => g (f w)) (hr.comp hf) (hg.comp hf)]
  simp only [Pi.mul_apply]
  rw [← lintegral_map (f := fun d => r d * g d) (hr.mul hg) hf,
    lintegral_withDensity_eq_lintegral_mul _ hr hg]
  rfl
private theorem measurable_pair_density {D X : Type*} [MeasurableSpace D] [MeasurableSpace X]
    (c : D → ℝ≥0∞) (hc : Measurable c) (v : D → X → ℝ≥0)
    (hv : Measurable (Function.uncurry v)) :
    Measurable (fun p : D × X => c p.1 * (v p.1 p.2 : ℝ≥0∞)) :=
  (hc.comp measurable_fst).mul hv.coe_nnreal_ennreal
-- Normalize each fiber; no bound on the observed factor is required.
private theorem weighted_compProd {D X : Type*} [MeasurableSpace D] [MeasurableSpace X]
    (μ : Measure D) [SFinite μ] (κ : Kernel D X) [IsMarkovKernel κ]
    (v : D → X → ℝ≥0) (hv : Measurable (Function.uncurry v))
    (hp : ∀ d z, 0 < v d z) (hb : ∀ d z, v d z ≤ 1)
    (c : D → ℝ≥0∞) (hc : Measurable c) :
    let B := BrownianBridgeGibbs.tiltedKernel κ v hv hp 1 hb
    let J := (μ ⊗ₘ κ).withDensity (fun p => c p.1 * (v p.1 p.2 : ℝ≥0∞))
    J = J.fst ⊗ₘ B := by
  intro B J
  let m := fun d => (BrownianBridgeGibbs.tiltMass κ v hv hp 1 hb d).val
  have hm : Measurable m := BrownianBridgeGibbs.measurable_tiltMass κ v hv hp 1 hb
  let L := μ.withDensity (fun d => c d * m d)
  have hg : Measurable (Function.uncurry (fun d z => (m d)⁻¹ * (v d z : ℝ≥0∞))) :=
    (hm.comp measurable_fst).inv.mul hv.coe_nnreal_ennreal
  have he : L ⊗ₘ B = J := by
    have : IsSFiniteKernel (κ.withDensity (fun d z => (m d)⁻¹ * (v d z : ℝ≥0∞))) :=
      inferInstanceAs (IsSFiniteKernel B)
    change (μ.withDensity _) ⊗ₘ
      (κ.withDensity (fun d z => (m d)⁻¹ * (v d z : ℝ≥0∞))) = _
    rw [Measure.withDensity_compProd_withDensity (f := fun d => c d * m d) (hc.mul hm) hg]
    apply congrArg (μ ⊗ₘ κ).withDensity
    funext p
    rw [mul_assoc, ← mul_assoc (m p.1),
      ENNReal.mul_inv_cancel (BrownianBridgeGibbs.tiltMass κ v hv hp 1 hb p.1).2.1.ne'
        (BrownianBridgeGibbs.tiltMass κ v hv hp 1 hb p.1).2.2.ne, one_mul]
  rw [← he, Measure.fst_compProd]

/-- Corwin–Hammond, `RNFKeqnSpec`: under the actual fixed-start Toda Doob
measure, the top path on any nonempty window in the finite horizon is a
Brownian bridge tilted by its adjacent bond. Both exterior observations give
the same normalized kernel, with the killing integral over the window. -/
theorem exists_smooth_whittaker_doob_interior_top_bridge (N : ℕ) :
    ∃ ψ : TodaState N → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, whittaker_value N x (ψ x)) ∧
      ∀ W : ProbabilityMeasure C(ℝ≥0, ℝ),
        IsBrownianReal (fun u w => w u) W.toMeasure →
        let R := fun (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) =>
          Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal)))) *
            ψ (fun i => x i + w i t) / ψ x
        (∀ (x : TodaState N) (t : ℝ≥0),
          (∀ w : InputPaths N,
            Integrable (fun u : Iic t => ∑ i : Fin N,
              Real.exp ((x i.succ + w i.succ u.1) -
                (x i.castSucc + w i.castSucc u.1))) (occupationTimeMeasure t) ∧
            IntervalIntegrable (fun s : ℝ => ∑ i : Fin N,
              Real.exp ((x i.succ + w i.succ s.toNNReal) -
                (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
          (∀ w, 0 < R t x w) ∧ Integrable (R t x) (brownianInputLaw N W) ∧
          (∫ w, R t x w ∂brownianInputLaw N W) = 1) ∧
        ∃ K : ℝ≥0 → Kernel (TodaState N) (TodaState N),
          is_conservative_transition_semigroup N K ∧
          (∀ t x, K t x = Measure.map (fun w : InputPaths N => fun i => x i + w i t)
            ((brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal (R t x w)))) ∧
          ∀ (x : TodaState N) (t a b : ℝ≥0) (hab : a < b) (hbt : b ≤ t),
            let E := C(Icc (a : ℝ) (b : ℝ), ℝ)
            let τ := volume.comap (Subtype.val : Icc (a : ℝ) (b : ℝ) → ℝ)
            let A := C(↥((Iic a ∪ Ici b) ∩ Iic t), ℝ) × (Fin N → C(Icc (0 : ℝ) (t : ℝ), ℝ))
            let H := (ℝ × ℝ) × ({i : Fin N // i.1 = 0} → E)
            let O : InputPaths N → A := fun w =>
              (⟨fun v => x 0 + w 0 v.1, by fun_prop⟩,
                fun i => brownianSegment t (x i.succ) (w i.succ))
            let U : InputPaths N → E := fun w =>
              ⟨fun s => x 0 + w 0 ⟨s.1, a.coe_nonneg.trans s.2.1⟩, by fun_prop⟩
            let M : A → H := fun o =>
              ((o.1 ⟨a, Or.inl le_rfl, hab.le.trans hbt⟩, o.1 ⟨b, Or.inr le_rfl, hbt⟩),
                fun i => ⟨fun s => o.2 i.1 ⟨s.1, a.coe_nonneg.trans s.2.1,
                  s.2.2.trans (show (b : ℝ) ≤ t from hbt)⟩,
                    (o.2 i.1).continuous.comp (by fun_prop)⟩)
            let Y := fun w : InputPaths N => fun i => x i + w i t
            let P := brownianInputLaw N W
            let Q := P.withDensity (fun w => ENNReal.ofReal (R t x w))
            let V₀ := fun (d : H) (z : E) (s : Icc (a : ℝ) (b : ℝ)) =>
              ∑ i : {i : Fin N // i.1 = 0}, Real.exp (d.2 i s - z s)
            let ρ₀ := fun d z => Real.exp (-(∫ s, V₀ d z s ∂τ))
            let F := fun d : H => (brownianBridgeLaw (show (a : ℝ) < b from hab)
              d.1.1 d.1.2 W : Measure E)
            let Z₀ := fun d => ∫ z, ρ₀ d z ∂F d
            (∀ d z, Integrable (V₀ d z) τ) ∧ Measurable (Function.uncurry ρ₀) ∧
              (∀ d z, 0 < ρ₀ d z ∧ ρ₀ d z ≤ 1) ∧
              ∃ hQ : IsProbabilityMeasure Q, letI := hQ
                ∃ B : Kernel H E, IsMarkovKernel B ∧
                  (∀ d, Integrable (ρ₀ d) (F d) ∧ 0 < Z₀ d ∧
                    B d = (ENNReal.ofReal (Z₀ d))⁻¹ •
                      (F d).withDensity (fun z => ENNReal.ofReal (ρ₀ d z))) ∧
                  ∃ C : Kernel A E, IsMarkovKernel C ∧ (∀ o, C o = B (M o)) ∧
                    Q.map Y = K t x ∧
                    Q.map (fun w => (O w, U w)) = (Q.map O) ⊗ₘ C ∧
                    Q.map (fun w => (M (O w), U w)) = (Q.map (M ∘ O)) ⊗ₘ B ∧
                    condDistrib U O Q =ᵐ[Q.map O] C ∧
                    condDistrib U (M ∘ O) Q =ᵐ[Q.map (M ∘ O)] B := by
  classical
  obtain ⟨ψ, hs, hψ, haccepted⟩ := exists_smooth_whittaker_doob_top_bridge N
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW R
  obtain ⟨hcert, K, hsem, hK, hwhole⟩ := haccepted W hW
  refine ⟨hcert, K, hsem, hK, ?_⟩
  intro x t a b hab hbt E τ A H O U M Y P Q V₀ ρ₀ F Z₀
  -- Keep the probability measure and terminal law of the accepted literal density.
  have ht : (0 : ℝ) < t := lt_of_lt_of_le
    (a.coe_nonneg.trans_lt (show (a : ℝ) < b from hab)) hbt
  obtain ⟨-, -, -, hQ, -, -, -, hYlaw, -⟩ := hwhole x t ht
  clear haccepted hwhole hcert hK hsem
  have := hQ
  obtain ⟨hi, hm, hb, hsections⟩ := weight_data N hab W
  change (∀ d z, Integrable (V₀ d z) τ) at hi
  change Measurable (Function.uncurry ρ₀) at hm
  change (∀ d z, 0 < ρ₀ d z ∧ ρ₀ d z ≤ 1) at hb
  change (∀ d, Integrable (ρ₀ d) (F d) ∧ 0 < Z₀ d) at hsections
  have hM : Measurable M := (continuous_minimal hab hbt).measurable
  have hO : Measurable O := (continuous_observe t a b x).measurable
  have hU : Measurable U := (continuous_segment a b x).measurable
  let κH : Kernel H E := (BrownianBridgeGibbs.bridgeKernel (show (a : ℝ) < b from hab) W).comap
    (Prod.fst : H → ℝ × ℝ) measurable_fst
  let v : H → E → ℝ≥0 := fun d z => ⟨ρ₀ d z, (hb d z).1.le⟩
  have hv : Measurable (Function.uncurry v) := hm.subtype_mk
  have hp : ∀ d z, 0 < v d z := fun d z => (hb d z).1
  have hvb : ∀ d z, v d z ≤ 1 := fun d z => (hb d z).2
  let B : Kernel H E := BrownianBridgeGibbs.tiltedKernel κH v hv hp 1 hvb
  have hBa (d) : Integrable (ρ₀ d) (F d) ∧ 0 < Z₀ d ∧
      B d = (ENNReal.ofReal (Z₀ d))⁻¹ • (F d).withDensity
        (fun z => ENNReal.ofReal (ρ₀ d z)) :=
    ⟨(hsections d).1, (hsections d).2, normalized_formula κH ρ₀ hm
      (fun d z => (hb d z).1) (fun d z => (hb d z).2) (fun d => (hsections d).1) d⟩
  let C : Kernel A E := B.comap M hM
  let κ : Kernel A E := κH.comap M hM
  let c : A → ℝ := observedFactor hab hbt ψ x
  have hc : Measurable c := measurable_factor hab hbt ψ hs.continuous x
  have hcp (o) : 0 < c o :=
    div_pos (mul_pos (Real.exp_pos _) (hψ _).2.1) (hψ x).2.1
  let η : A × E → ℝ≥0∞ := fun p => ENNReal.ofReal (c p.1) * (v (M p.1) p.2 : ℝ≥0∞)
  have hvM : Measurable (Function.uncurry (fun o : A => fun z : E => v (M o) z)) :=
    (hm.comp (hM.prodMap (measurable_id : Measurable (id : E → E)))).subtype_mk
  have hη : Measurable η := measurable_pair_density _ hc.ennreal_ofReal _ hvM
  have hd : (fun w => ENNReal.ofReal (R t x w)) = fun w => η (O w, U w) := by
    funext w
    have he : R t x w = c (O w) * ρ₀ (M (O w)) (U w) := density_factor hab hbt ψ x w
    rw [he, ENNReal.ofReal_mul (hcp (O w)).le]
    exact congrArg (ENNReal.ofReal (c (O w)) * ·) (ENNReal.ofReal_coe_nnreal (p := v (M (O w)) (U w)))
  -- Push the factored density and cancel the positive finite fiber mass.
  have hJ : Q.map (fun w => (O w, U w)) = ((P.map O) ⊗ₘ κ).withDensity η := by
    change (P.withDensity _).map _ = _
    rw [hd, map_density P (fun w => (O w, U w)) (hO.prodMk hU) η hη]
    exact congrArg (fun μ : Measure (A × E) => μ.withDensity η)
      (show P.map (fun w => (O w, U w)) = (P.map O) ⊗ₘ κ from free_joint N W hW x hab hbt)
  have hCt : BrownianBridgeGibbs.tiltedKernel κ (fun o z => v (M o) z) hvM
      (fun o z => hp (M o) z) 1 (fun o z => hvb (M o) z) = C := by
    apply Kernel.ext
    intro o
    rw [Kernel.comap_apply B hM o,
      BrownianBridgeGibbs.tiltedKernel_apply κ (fun o z => v (M o) z) hvM
        (fun o z => hp (M o) z) 1 (fun o z => hvb (M o) z) o,
      BrownianBridgeGibbs.tiltedKernel_apply κH v hv hp 1 hvb (M o)]
    rfl
  have hnorm := weighted_compProd (P.map O) κ (fun o z => v (M o) z)
    hvM (fun o z => hp (M o) z) (fun o z => hvb (M o) z) (fun o => ENNReal.ofReal (c o)) hc.ennreal_ofReal
  dsimp only at hnorm
  rw [hCt] at hnorm
  have hJoint : Q.map (fun w => (O w, U w)) = (Q.map O) ⊗ₘ C := by
    rwa [← hJ, Measure.fst_map_prodMk hO hU] at hnorm
  have hMinimal : Q.map (fun w => (M (O w), U w)) = (Q.map (M ∘ O)) ⊗ₘ B := by
    have h := congrArg (fun μ => μ.map (fun p : A × E => (M p.1, p.2))) hJoint
    rwa [Measure.map_map (by fun_prop) (hO.prodMk hU),
      coarsen_joint (Q.map O) C B M hM (fun _ => rfl), Measure.map_map hM hO] at h
  exact ⟨hi, hm, hb, hQ, B, inferInstance, hBa, C, inferInstance, fun _ => rfl,
    hYlaw, hJoint, hMinimal,
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hO hU hJoint,
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (hM.comp hO) hU hMinimal⟩

end PathLaws.Polymer.OCY
