module

public import PathLaws.Frozen.Assumptions.BrownianBridgeLaw
public import PathLaws.BrownianBridgeGibbs.UpdateAux
public import PathLaws.Polymer.StationaryOneLevel.BasicAux
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Probability.Kernel.CondDistrib
public import Mathlib.Probability.Kernel.Composition.WithDensity
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.Metrizable.ContinuousMap

/-! The top-coordinate specialization of Corwin–Hammond, `RNFKeqnSpec`,
inside the explicitly tilted product of fixed-endpoint free bridges. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PathLaws.Polymer.OCY

private abbrev Segment (a b : ℝ) := C(Set.Icc a b, ℝ)

private noncomputable def potential {a b : ℝ} {N : ℕ}
    (p : Fin (N + 1) → Segment a b) (u : Set.Icc a b) : ℝ :=
  ∑ i : Fin N, Real.exp (p i.succ u - p i.castSucc u)

private noncomputable def topPotential {a b : ℝ} {N : ℕ}
    (ℓ : Fin N → Segment a b) (z : Segment a b) (u : Set.Icc a b) : ℝ :=
  ∑ i : Fin N, if i.1 = 0 then
    Real.exp ((Fin.cons (α := fun _ => Segment a b) z ℓ) i.succ u - z u) else 0

private noncomputable def remainderPotential {a b : ℝ} {N : ℕ}
    (ℓ : Fin N → Segment a b) (u : Set.Icc a b) : ℝ :=
  ∑ i : Fin N, if i.1 = 0 then 0 else
    Real.exp ((Fin.cons (α := fun _ => Segment a b) (0 : Segment a b) ℓ) i.succ u -
      (Fin.cons (α := fun _ => Segment a b) (0 : Segment a b) ℓ) i.castSucc u)

private theorem continuous_cons {a b : ℝ} {N : ℕ} :
    Continuous (fun q : (Fin N → Segment a b) × Segment a b =>
      Fin.cons (α := fun _ => Segment a b) q.2 q.1) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using
      (continuous_snd : Continuous (fun q : (Fin N → Segment a b) × Segment a b => q.2))
  · simpa only [Fin.cons_succ, Function.comp_def] using! (continuous_apply j).comp
      (continuous_fst : Continuous (fun q : (Fin N → Segment a b) × Segment a b => q.1))

private theorem continuous_potential {a b : ℝ} {N : ℕ} :
    Continuous (fun q : (Fin (N + 1) → Segment a b) × Set.Icc a b =>
      potential q.1 q.2) := by
  apply continuous_finsetSum
  intro i _
  have he (j : Fin (N + 1)) : Continuous (fun q :
      (Fin (N + 1) → Segment a b) × Set.Icc a b => q.1 j q.2) :=
    continuous_eval.comp (((continuous_apply j).comp continuous_fst).prodMk continuous_snd)
  exact ((he i.succ).sub (he i.castSucc)).rexp

private theorem continuous_topPotential {a b : ℝ} {N : ℕ} :
    Continuous (fun q : ((Fin N → Segment a b) × Segment a b) × Set.Icc a b =>
      topPotential q.1.1 q.1.2 q.2) := by
  apply continuous_finsetSum
  intro i _
  by_cases hi : i.1 = 0
  · simp only [ite_eq_left hi]
    exact (continuous_eval.comp
      (((continuous_apply i.succ).comp (continuous_cons.comp continuous_fst)).prodMk
        continuous_snd) |>.sub (continuous_eval.comp
          (continuous_fst.snd.prodMk continuous_snd))).rexp
  · simp only [ite_eq_right hi]
    exact continuous_const

private theorem potential_split {a b : ℝ} {N : ℕ}
    (ℓ : Fin N → Segment a b) (z : Segment a b) (u : Set.Icc a b) :
    potential (Fin.cons (α := fun _ => Segment a b) z ℓ) u =
      remainderPotential ℓ u + topPotential ℓ z u := by
  cases N with
  | zero => simp [potential, remainderPotential, topPotential]
  | succ n =>
    simp [potential, remainderPotential, topPotential, Fin.sum_univ_succ,
      Fin.castSucc_succ, add_comm]

private theorem finite_time (a b : ℝ) :
    IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : Set.Icc a b → ℝ)) := by
  constructor
  rw [comap_subtype_coe_apply measurableSet_Icc, Subtype.coe_image_univ]
  exact measure_Icc_lt_top

private theorem weight_data {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] {a b : ℝ} (V : A → Set.Icc a b → ℝ)
    (hc : Continuous (Function.uncurry V)) (hn : ∀ p u, 0 ≤ V p u) :
    let τ := (volume : Measure ℝ).comap (Subtype.val : Set.Icc a b → ℝ)
    (∀ p, Integrable (V p) τ) ∧
      Measurable (fun p => Real.exp (-(∫ u, V p u ∂τ))) ∧
      (∀ p, 0 < Real.exp (-(∫ u, V p u ∂τ)) ∧
        Real.exp (-(∫ u, V p u ∂τ)) ≤ 1) := by
  have := finite_time a b
  refine ⟨fun p => ?_, ?_, fun p => ⟨Real.exp_pos _, ?_⟩⟩
  · simpa only [integrableOn_univ, Function.comp_def, Function.uncurry, id_eq] using
      (hc.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
        (μ := (volume : Measure ℝ).comap (Subtype.val : Set.Icc a b → ℝ)) isCompact_univ
  · exact hc.stronglyMeasurable.integral_prod_right'.measurable.neg.exp
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (integral_nonneg (hn p)))

private theorem bounded_weight {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (r : A → ℝ) (hm : Measurable r)
    (hp : ∀ p, 0 < r p) (hb : ∀ p, r p ≤ 1) :
    Integrable r μ ∧ 0 < ∫ p, r p ∂μ ∧
      IsProbabilityMeasure ((ENNReal.ofReal (∫ p, r p ∂μ))⁻¹ •
        μ.withDensity (fun p => ENNReal.ofReal (r p))) := by
  have hi : Integrable r μ := Integrable.of_bound hm.aestronglyMeasurable 1
    (ae_of_all _ fun p => by rw [Real.norm_eq_abs, abs_of_pos (hp p)]; exact hb p)
  have hz : 0 < ∫ p, r p ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun p => (hp p).le) hi]
    have hs : Function.support r = univ := by
      ext p
      simp only [Function.mem_support, mem_univ, iff_true]
      exact (hp p).ne'
    rw [hs, measure_univ]
    exact zero_lt_one
  refine ⟨hi, hz, ⟨?_⟩⟩
  rw [Measure.smul_apply, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun p => (hp p).le), smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hz).ne' ENNReal.ofReal_ne_top

private theorem normalized_product {A X : Type*} [MeasurableSpace A] [MeasurableSpace X]
    (μ : Measure A) (ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (c : A → ℝ) (hc : Measurable c) (hcp : ∀ a, 0 < c a)
    (f : A → X → ℝ) (hf : Measurable (Function.uncurry f))
    (hfp : ∀ a x, 0 < f a x) (hfb : ∀ a x, f a x ≤ 1) (d : ℝ≥0∞) :
    (∀ a, Integrable (f a) ν ∧ 0 < ∫ x, f a x ∂ν) ∧
    ∃ B : Kernel A X, IsMarkovKernel B ∧
      (∀ a, B a = (ENNReal.ofReal (∫ x, f a x ∂ν))⁻¹ •
        ν.withDensity (fun x => ENNReal.ofReal (f a x))) ∧
      let J := (μ.prod ν).withDensity (fun q => d * ENNReal.ofReal (c q.1 * f q.1 q.2))
      J = J.fst ⊗ₘ B := by
  have hdata (a) := bounded_weight ν (f a) hf.of_uncurry_left (hfp a) (hfb a)
  refine ⟨fun a => ⟨(hdata a).1, (hdata a).2.1⟩, ?_⟩
  -- Normalize the positive top weight with the accepted tilted-kernel construction.
  let κ := Kernel.const A ν
  let w : A → X → ℝ≥0 := fun a x => ⟨f a x, (hfp a x).le⟩
  have hw : Measurable (Function.uncurry w) := hf.subtype_mk
  have hwp : ∀ a x, 0 < w a x := fun a x => hfp a x
  have hwb : ∀ a x, w a x ≤ 1 := fun a x => hfb a x
  have hwreal (a x) : (w a x : ℝ≥0∞) = ENNReal.ofReal (f a x) :=
    (ENNReal.ofReal_coe_nnreal (p := w a x)).symm
  let B := BrownianBridgeGibbs.tiltedKernel κ w hw hwp 1 hwb
  have : IsMarkovKernel B := inferInstance
  let m := fun a => (BrownianBridgeGibbs.tiltMass κ w hw hwp 1 hwb a).val
  have hm : Measurable m := BrownianBridgeGibbs.measurable_tiltMass κ w hw hwp 1 hwb
  have hmp (a) : m a ≠ 0 :=
    (BrownianBridgeGibbs.tiltMass κ w hw hwp 1 hwb a).property.1.ne'
  have hmt (a) : m a ≠ ∞ :=
    (BrownianBridgeGibbs.tiltMass κ w hw hwp 1 hwb a).property.2.ne
  have hmass (a) : m a = ENNReal.ofReal (∫ x, f a x ∂ν) := by
    dsimp [m, BrownianBridgeGibbs.tiltMass, κ]
    simp_rw [hwreal]
    exact (ofReal_integral_eq_lintegral_ofReal
      (hdata a).1 (ae_of_all _ fun x => (hfp a x).le)).symm
  refine ⟨B, inferInstance, fun a => ?_, ?_⟩
  · rw [BrownianBridgeGibbs.tiltedKernel_apply]
    change ν.withDensity (fun x => (m a)⁻¹ * (w a x : ℝ≥0∞)) = _
    rw [hmass]
    rw [← withDensity_smul _ hf.of_uncurry_left.ennreal_ofReal]
    congr 1
    funext x
    exact congrArg (fun t => (ENNReal.ofReal (∫ x, f a x ∂ν))⁻¹ * t)
      (hwreal a x)
  · -- The lower marginal has density d * c * Z; its Z cancels the fiber denominator.
    let L := μ.withDensity (fun a => d * ENNReal.ofReal (c a) * m a)
    have hL : Measurable (fun a => d * ENNReal.ofReal (c a) * m a) :=
      (measurable_const.mul hc.ennreal_ofReal).mul hm
    have hg : Measurable (Function.uncurry
        (fun a x => (m a)⁻¹ * (w a x : ℝ≥0∞))) :=
      (hm.comp measurable_fst).inv.mul hw.coe_nnreal_ennreal
    have heq : L ⊗ₘ B =
        (μ.prod ν).withDensity (fun q => d * ENNReal.ofReal (c q.1 * f q.1 q.2)) := by
      have : IsSFiniteKernel (κ.withDensity
          (fun a x => (m a)⁻¹ * (w a x : ℝ≥0∞))) :=
        inferInstanceAs (IsSFiniteKernel B)
      change (μ.withDensity _) ⊗ₘ
        (κ.withDensity (fun a x => (m a)⁻¹ * (w a x : ℝ≥0∞))) = _
      rw [Measure.withDensity_compProd_withDensity hL hg, Measure.compProd_const]
      congr 1
      funext q
      rw [← mul_assoc, mul_assoc (d * ENNReal.ofReal (c q.1)),
        ENNReal.mul_inv_cancel (hmp q.1) (hmt q.1), mul_one,
        ENNReal.ofReal_mul (hcp q.1).le]
      rw [hwreal, mul_assoc]
    dsimp only
    rw [← heq, Measure.fst_compProd]

/-- Corwin–Hammond, `RNFKeqnSpec`: under the literal Toda tilt of independent
fixed-endpoint bridges, the conditional top path has only the top-bond tilt.
All time integrals and real normalizers are integrable, and the normalizers
are strictly positive. No Brownian assumption on the input law is needed. -/
theorem exists_top_bridge_disintegration (N : ℕ) {a b : ℝ} (hab : a < b)
    (x y : Fin (N + 1) → ℝ) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    let E := C(Set.Icc a b, ℝ)
    let τ := (volume : Measure ℝ).comap (Subtype.val : Set.Icc a b → ℝ)
    let F_i := fun i => (brownianBridgeLaw hab (x i) (y i) W : Measure E)
    let F := Measure.pi F_i
    let V := fun (p : Fin (N + 1) → E) (u : Set.Icc a b) =>
      ∑ i : Fin N, Real.exp (p i.succ u - p i.castSucc u)
    let ρ := fun p => Real.exp (-(∫ u, V p u ∂τ))
    let lower := fun p : Fin (N + 1) → E => fun i : Fin N => p i.succ
    let top := fun p : Fin (N + 1) → E => p 0
    let V₀ := fun (ℓ : Fin N → E) (z : E) (u : Set.Icc a b) =>
      ∑ i : Fin N, if i.1 = 0 then
        Real.exp ((Fin.cons (α := fun _ => E) z ℓ) i.succ u - z u) else 0
    let ρ₀ := fun ℓ z => Real.exp (-(∫ u, V₀ ℓ z u ∂τ))
    let Z₀ := fun ℓ => ∫ z, ρ₀ ℓ z ∂F_i 0
    let Q := (ENNReal.ofReal (∫ p, ρ p ∂F))⁻¹ •
      F.withDensity (fun p => ENNReal.ofReal (ρ p))
    (∀ p, Integrable (V p) τ) ∧ Measurable ρ ∧ Integrable ρ F ∧
      (∀ p, 0 < ρ p ∧ ρ p ≤ 1) ∧ 0 < ∫ p, ρ p ∂F ∧
      (∀ ℓ z, Integrable (V₀ ℓ z) τ) ∧ Measurable (Function.uncurry ρ₀) ∧
      (∀ ℓ z, 0 < ρ₀ ℓ z ∧ ρ₀ ℓ z ≤ 1) ∧
      (∀ ℓ, Integrable (ρ₀ ℓ) (F_i 0) ∧ 0 < Z₀ ℓ) ∧
      ∃ P : ProbabilityMeasure (Fin (N + 1) → E), (P : Measure _) = Q ∧
        ∃ B : Kernel (Fin N → E) E, IsMarkovKernel B ∧
          (∀ ℓ, B ℓ = (ENNReal.ofReal (Z₀ ℓ))⁻¹ •
            (F_i 0).withDensity (fun z => ENNReal.ofReal (ρ₀ ℓ z))) ∧
          Q.map (fun p => (lower p, top p)) = (Q.map lower) ⊗ₘ B ∧
          condDistrib top lower (P : Measure _) =ᵐ[(P : Measure _).map lower] B := by
  intro E τ F_i F V ρ lower top V₀ ρ₀ Z₀ Q
  -- Compact time intervals give the measurable, positive, bounded weights.
  obtain ⟨hVi, hVm, hVb⟩ := weight_data (fun p u => @potential a b N p u)
    continuous_potential (fun p u => Finset.sum_nonneg fun i _ => (Real.exp_pos _).le)
  obtain ⟨h0i, h0m, h0b⟩ := weight_data
    (fun (q : (Fin N → E) × E) u => @topPotential a b N q.1 q.2 u)
    continuous_topPotential (by
      intro q u
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity)
  have hr : Integrable ρ F ∧ 0 < ∫ p, ρ p ∂F ∧ IsProbabilityMeasure Q :=
    bounded_weight F ρ hVm (fun p => (hVb p).1) (fun p => (hVb p).2)
  have h0 (ℓ) : Integrable (ρ₀ ℓ) (F_i 0) ∧ 0 < Z₀ ℓ :=
    (bounded_weight (F_i 0) (ρ₀ ℓ) h0m.of_uncurry_left
      (fun z => (h0b (ℓ, z)).1) (fun z => (h0b (ℓ, z)).2)).imp_right And.left
  refine ⟨hVi, hVm, hr.1, hVb, hr.2.1, fun ℓ z => h0i (ℓ, z), h0m,
    fun ℓ z => h0b (ℓ, z), h0, ?_⟩
  have : IsProbabilityMeasure Q := hr.2.2
  let P : ProbabilityMeasure (Fin (N + 1) → E) := ⟨Q, inferInstance⟩
  refine ⟨P, rfl, ?_⟩
  -- Split off coordinate zero, then swap: the free joint law is lower × top.
  let e : (Fin (N + 1) → E) ≃ᵐ (Fin N → E) × E :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => E) 0).trans MeasurableEquiv.prodComm
  have he (p) : e p = (lower p, top p) := by
    simp [e, MeasurableEquiv.piFinSuccAbove, MeasurableEquiv.prodComm, Fin.tail_def,
      lower, top]
  have hefun : (e : (Fin (N + 1) → E) → (Fin N → E) × E) =
      fun p => (lower p, top p) := funext he
  have hei (q : (Fin N → E) × E) :
      e.symm q = Fin.cons (α := fun _ => E) q.2 q.1 := by
    apply e.injective
    rw [e.apply_symm_apply, he]
    simp only [lower, top, Fin.cons_succ, Fin.cons_zero]
  have hmap : F.map e = (Measure.pi (fun i : Fin N => F_i i.succ)).prod (F_i 0) := by
    have hsplit := measurePreserving_piFinSuccAbove F_i 0
    have hswap := Measure.measurePreserving_swap
      (μ := F_i 0) (ν := Measure.pi (fun i : Fin N => F_i i.succ))
    have hh := hswap.comp (by simpa only [Fin.succAbove_zero] using hsplit)
    exact hh.map_eq
  -- All other bonds depend only on the lower vector and factor out of each fiber.
  have hrem : Continuous (fun q : (Fin N → E) × Set.Icc a b =>
      remainderPotential q.1 q.2) := by
    have heq : (fun q : (Fin N → E) × Set.Icc a b => remainderPotential q.1 q.2) =
        (fun q => potential (Fin.cons (α := fun _ => E) 0 q.1) q.2 -
          topPotential q.1 0 q.2) := by
      funext q
      rw [potential_split, add_sub_cancel_right]
    rw [heq]
    exact (continuous_potential.comp
      ((continuous_cons.comp (continuous_id.prodMk continuous_const)).comp
        continuous_fst |>.prodMk continuous_snd)).sub
      (continuous_topPotential.comp
        ((continuous_fst.prodMk continuous_const).prodMk continuous_snd))
  obtain ⟨hci, hcm, hcb⟩ := weight_data
    (fun ℓ u => @remainderPotential a b N ℓ u) hrem (by
      intro ℓ u
      exact Finset.sum_nonneg fun i _ => by split_ifs <;> positivity)
  let c := fun ℓ : Fin N → E => Real.exp (-(∫ u, remainderPotential ℓ u ∂τ))
  have hfactor (ℓ : Fin N → E) (z : E) :
      ρ (Fin.cons (α := fun _ => E) z ℓ) = c ℓ * ρ₀ ℓ z := by
    change Real.exp (-(∫ u, potential (Fin.cons (α := fun _ => E) z ℓ) u ∂τ)) = _
    simp_rw [potential_split]
    rw [integral_add (hci ℓ) (h0i (ℓ, z)), neg_add, Real.exp_add]
    rfl
  obtain ⟨_, B, hB, hBapply, hJ⟩ := normalized_product
    (Measure.pi (fun i : Fin N => F_i i.succ)) (F_i 0) c hcm
    (fun ℓ => (hcb ℓ).1) ρ₀ h0m (fun ℓ z => (h0b (ℓ, z)).1)
    (fun ℓ z => (h0b (ℓ, z)).2) (ENNReal.ofReal (∫ p, ρ p ∂F))⁻¹
  have : IsMarkovKernel B := hB
  -- The fiber normalizer cancels in the product density; take the first marginal.
  have hQ : Q.map e =
      ((Measure.pi (fun i : Fin N => F_i i.succ)).prod (F_i 0)).withDensity
        (fun q => (ENNReal.ofReal (∫ p, ρ p ∂F))⁻¹ *
          ENNReal.ofReal (c q.1 * ρ₀ q.1 q.2)) := by
    have hmρ : Measurable ρ := hVm
    have hs : Measurable (fun q => ENNReal.ofReal (ρ (e.symm q))) :=
      (hmρ.comp e.symm.measurable).ennreal_ofReal
    rw [Measure.map_smul,
      PathLaws.map_withDensity_equiv F e (fun p => ENNReal.ofReal (ρ p)) hmρ.ennreal_ofReal,
      hmap, ← withDensity_smul _ hs]
    congr 1
    funext q
    dsimp only [Pi.smul_apply, smul_eq_mul]
    rw [hei, hfactor]
    exact e.measurable.aemeasurable
  have hme : Measurable (fun p => (lower p, top p)) := by
    rw [← hefun]
    exact e.measurable
  have hml : Measurable lower := measurable_fst.comp hme
  have hmt : Measurable top := measurable_snd.comp hme
  have hjoint : Q.map (fun p => (lower p, top p)) = (Q.map lower) ⊗ₘ B := by
    have h := hJ
    dsimp only at h
    rw [← hQ, hefun, Measure.fst_map_prodMk hml hmt] at h
    exact h
  refine ⟨B, hB, hBapply, hjoint, ?_⟩
  exact condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hml hmt hjoint

/-- Corwin–Hammond, `RNFKeqnSpec`, with a single coordinate: the empty bond
set has weight one, and the conditional top law is the original free bridge. -/
theorem top_bridge_one_coordinate {a b : ℝ} (hab : a < b)
    (x y : Fin 1 → ℝ) (W : ProbabilityMeasure C(ℝ≥0, ℝ)) :
    let E := C(Set.Icc a b, ℝ)
    let τ := (volume : Measure ℝ).comap (Subtype.val : Set.Icc a b → ℝ)
    let F_i := fun i => (brownianBridgeLaw hab (x i) (y i) W : Measure E)
    let F := Measure.pi F_i
    let V := fun (p : Fin 1 → E) (u : Set.Icc a b) =>
      ∑ i : Fin 0, Real.exp (p i.succ u - p i.castSucc u)
    let lower := fun p : Fin 1 → E => fun i : Fin 0 => p i.succ
    let top := fun p : Fin 1 → E => p 0
    (∀ p, Integrable (V p) τ ∧ Real.exp (-(∫ u, V p u ∂τ)) = 1) ∧
      ∃ P : ProbabilityMeasure (Fin 1 → E), (P : Measure _) = F ∧
        ∃ B : Kernel (Fin 0 → E) E, IsMarkovKernel B ∧
          (∀ ℓ, B ℓ = F_i 0) ∧
          F.map (fun p => (lower p, top p)) = (F.map lower) ⊗ₘ B ∧
          condDistrib top lower (P : Measure _) =ᵐ[(P : Measure _).map lower] B := by
  intro E τ F_i F V lower top
  obtain ⟨hi, _, _, _, _, _, _, _, _, P, hP, B, hB, hBa, hJ, hC⟩ :=
    exists_top_bridge_disintegration 0 hab x y W
  have hw (p : Fin 1 → E) : Real.exp (-(∫ u, V p u ∂τ)) = 1 := by
    simp [V]
  have hQ : (ENNReal.ofReal (∫ p, Real.exp (-(∫ u, V p u ∂τ)) ∂F))⁻¹ •
      F.withDensity (fun p => ENNReal.ofReal (Real.exp (-(∫ u, V p u ∂τ)))) = F := by
    simp only [hw, integral_const, probReal_univ, smul_eq_mul, one_mul,
      ENNReal.ofReal_one, inv_one, one_smul]
    exact withDensity_one
  refine ⟨fun p => ⟨hi p, hw p⟩, P, hP.trans hQ, B, hB, ?_, ?_, hC⟩
  · intro ℓ
    simpa using hBa ℓ
  · rw [hQ] at hJ
    exact hJ

end PathLaws.Polymer.OCY
