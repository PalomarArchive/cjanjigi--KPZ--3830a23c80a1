module

public import PathLaws.Polymer.OCY.TodaRowLiftPathUniqueness
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.UniformSpace.CompactConvergence

@[expose] public section

/-! # Uniqueness of the joint Toda additive solution law -/

open Set MeasureTheory
open scoped ContDiff

namespace PathLaws.Polymer.OCY

private theorem measure_eq_of_injOn_full_graph {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [StandardBorelSpace A] [MeasurableSpace.CountablySeparated B]
    (f : A → B) (hf : Measurable f) (G : Set A) (hG : MeasurableSet G)
    (hi : InjOn f G) (μ ν : Measure A)
    (hμ : ∀ᵐ x ∂μ, x ∈ G) (hν : ∀ᵐ x ∂ν, x ∈ G)
    (hm : μ.map f = ν.map f) : μ = ν := by
  -- An injective Borel image determines every measurable part of the graph.
  apply Measure.ext
  intro s hs
  have him : MeasurableSet (f '' (G ∩ s)) :=
    (hG.inter hs).image_of_measurable_injOn hf (hi.mono inter_subset_left)
  have hp : G ∩ f ⁻¹' (f '' (G ∩ s)) = G ∩ s := by
    ext x
    constructor
    · rintro ⟨hx, y, ⟨hy, hys⟩, he⟩
      exact ⟨hx, (hi hx hy he.symm) ▸ hys⟩
    · rintro ⟨hx, hxs⟩
      exact ⟨hx, x, ⟨hx, hxs⟩, rfl⟩
  -- The full-measure assumptions let us compare these images under the two laws.
  calc
    μ s = μ (G ∩ s) := (Measure.measure_inter_eq_of_ae hμ).symm
    _ = μ (f ⁻¹' (f '' (G ∩ s))) :=
      (congrArg μ hp.symm).trans (Measure.measure_inter_eq_of_ae hμ)
    _ = (μ.map f) (f '' (G ∩ s)) := (Measure.map_apply hf him).symm
    _ = (ν.map f) (f '' (G ∩ s)) := by rw [hm]
    _ = ν (f ⁻¹' (f '' (G ∩ s))) := Measure.map_apply hf him
    _ = ν (G ∩ s) := by rw [← Measure.measure_inter_eq_of_ae hν, hp]
    _ = ν s := Measure.measure_inter_eq_of_ae hν

private noncomputable def expectedDriver {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (B : TodaState (n + 1) × TodaState n → TodaState (n + 1) × TodaState n)
    (hB : Continuous B)
    (p : (TodaState (n + 1) × TodaState n) ×
      C(Icc (0 : ℝ) T, TodaState (n + 1) × TodaState n)) :
    C(Icc (0 : ℝ) T, TodaState (n + 1) × TodaState n) where
  toFun t := p.2 t - p.1 - ∫ s in (0 : ℝ)..t.1, B (IccExtend hT p.2 s)
  continuous_toFun := by
    have hc : Continuous (fun s : ℝ => B (IccExtend hT p.2 s)) :=
      hB.comp p.2.continuous.Icc_extend'
    exact (p.2.continuous.sub continuous_const).sub
      ((intervalIntegral.differentiable_integral_of_continuous hc).continuous.comp
        continuous_subtype_val)

private theorem measurable_expectedDriver {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    (B : TodaState (n + 1) × TodaState n → TodaState (n + 1) × TodaState n)
    (hB : Continuous B) : Measurable (expectedDriver hT B hB) := by
  -- Fixed-time integrals are measurable by integration over a fixed interval.
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have hc : Continuous (fun q : ((TodaState (n + 1) × TodaState n) ×
      C(Icc (0 : ℝ) T, TodaState (n + 1) × TodaState n)) × ℝ =>
        B (IccExtend hT q.1.2 q.2)) := by
    exact hB.comp ((continuous_snd.comp continuous_fst).eval
      (continuous_projIcc.comp continuous_snd))
  have hm := (hc.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc 0 t.1))).measurable
  change Measurable (fun p : (TodaState (n + 1) × TodaState n) ×
      C(Icc (0 : ℝ) T, TodaState (n + 1) × TodaState n) =>
        p.2 t - p.1 - ∫ s in (0 : ℝ)..t.1, B (IccExtend hT p.2 s))
  simp_rw [intervalIntegral.integral_of_le t.2.1]
  exact (((continuous_eval_const t).comp continuous_snd).measurable.sub
    measurable_fst).sub hm

private theorem graph_injective (n : ℕ) (ψ : TodaState n → ℝ)
    (hs : ContDiff ℝ ∞ ψ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (T : ℝ) (hT : 0 ≤ T) :
    let E := TodaState (n + 1) × TodaState n
    let P := C(Icc (0 : ℝ) T, E)
    let B := fun z : E =>
      let b := fun i : Fin (n + 1) => Real.exp (z.1 i.succ - z.2 i)
      let γ := fun i : Fin (n + 1) => fderiv ℝ ψ z.2 (Pi.single i 1) / ψ z.2
      ((Fin.snoc b 0 : TodaState (n + 1)) - Fin.cons 0 b + Fin.snoc γ 0,
        (γ : TodaState n))
    let hB : Continuous B := (toda_row_lift_joint_drift_contDiff n ψ hs
      (fun y => (hψ y).2.1)).continuous
    InjOn (fun p : E × P × P => (p.1, p.2.1))
      {p | expectedDriver hT B hB (p.1, p.2.2) = p.2.1 ∧
        p.2.1 ⟨0, ⟨le_rfl, hT⟩⟩ = 0} := by
  dsimp only
  intro p hp q hq he
  -- Equal projections give the same initial state and driver.
  have ⟨hz, hw⟩ := Prod.mk.inj he
  let B := fun z : TodaState (n + 1) × TodaState n =>
    let b := fun i : Fin (n + 1) => Real.exp (z.1 i.succ - z.2 i)
    let γ := fun i : Fin (n + 1) => fderiv ℝ ψ z.2 (Pi.single i 1) / ψ z.2
    ((Fin.snoc b 0 : TodaState (n + 1)) - Fin.cons 0 b + Fin.snoc γ 0,
      (γ : TodaState n))
  -- Extend both solutions and the common driver by clamping time.
  let w : C(ℝ, TodaState (n + 1) × TodaState n) :=
    ⟨IccExtend hT p.2.1, p.2.1.continuous.Icc_extend'⟩
  let f : C(ℝ, TodaState (n + 1) × TodaState n) :=
    ⟨IccExtend hT p.2.2, p.2.2.continuous.Icc_extend'⟩
  let g : C(ℝ, TodaState (n + 1) × TodaState n) :=
    ⟨IccExtend hT q.2.2, q.2.2.continuous.Icc_extend'⟩
  have hcB : Continuous B := (toda_row_lift_joint_drift_contDiff n ψ hs
    (fun y => (hψ y).2.1)).continuous
  have hw0 : w 0 = 0 := by simpa [w, IccExtend_left] using hp.2
  -- Recover each integral equation on the finite interval.
  have hf : ∀ t ∈ Icc (0 : ℝ) T, IntervalIntegrable (fun s => B (f s)) volume 0 t ∧
      f t = p.1 + w t + ∫ s in 0..t, B (f s) := by
    intro t ht
    constructor
    · exact (hcB.comp f.continuous).intervalIntegrable 0 t
    · have h := congrArg (fun k => k ⟨t, ht⟩) hp.1
      change p.2.2 ⟨t, ht⟩ - p.1 - ∫ s in (0 : ℝ)..t, B (f s) =
        p.2.1 ⟨t, ht⟩ at h
      change IccExtend hT p.2.2 t = p.1 + IccExtend hT p.2.1 t +
        ∫ s in (0 : ℝ)..t, B (f s)
      rw [IccExtend_of_mem _ _ ht, IccExtend_of_mem _ _ ht]
      calc
        _ = (p.2.2 ⟨t, ht⟩ - p.1 - ∫ s in (0 : ℝ)..t, B (f s)) +
            p.1 + ∫ s in (0 : ℝ)..t, B (f s) := by abel
        _ = _ := by rw [h]; abel
  have hg : ∀ t ∈ Icc (0 : ℝ) T, IntervalIntegrable (fun s => B (g s)) volume 0 t ∧
      g t = p.1 + w t + ∫ s in 0..t, B (g s) := by
    intro t ht
    constructor
    · exact (hcB.comp g.continuous).intervalIntegrable 0 t
    · have h := congrArg (fun k => k ⟨t, ht⟩) hq.1
      change q.2.2 ⟨t, ht⟩ - q.1 - ∫ s in (0 : ℝ)..t, B (g s) =
        q.2.1 ⟨t, ht⟩ at h
      rw [← hz, ← hw] at h
      change IccExtend hT q.2.2 t = p.1 + IccExtend hT p.2.1 t +
        ∫ s in (0 : ℝ)..t, B (g s)
      rw [IccExtend_of_mem _ _ ht, IccExtend_of_mem _ _ ht]
      calc
        _ = (q.2.2 ⟨t, ht⟩ - p.1 - ∫ s in (0 : ℝ)..t, B (g s)) +
            p.1 + ∫ s in (0 : ℝ)..t, B (g s) := by abel
        _ = _ := by rw [h]; abel
  -- The clamped extensions satisfy the accepted additive pathwise uniqueness theorem.
  have heq := toda_row_lift_additive_path_unique n ψ hs hψ T hT p.1 w f g hw0 hf hg
  -- Restrict equality of extensions back to the original interval.
  have hfg : p.2.2 = q.2.2 := by
    apply ContinuousMap.ext
    intro t
    simpa [f, g, IccExtend_val] using heq t.2
  exact Prod.ext hz (Prod.ext hw hfg)

/-- The additive pathwise uniqueness theorem `toda_row_lift_additive_path_unique`
    determines the joint solution law from the joint starting-point and driver law,
    and consequently determines every solution endpoint law. -/
theorem toda_row_lift_additive_law_unique (n : ℕ) (ψ : TodaState n → ℝ)
    (hs : ContDiff ℝ ∞ ψ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (T : ℝ) (hT : 0 ≤ T) :
    let E := TodaState (n + 1) × TodaState n
    let P := C(Icc (0 : ℝ) T, E)
    let B := fun z : E =>
      let b := fun i : Fin (n + 1) => Real.exp (z.1 i.succ - z.2 i)
      let γ := fun i : Fin (n + 1) => fderiv ℝ ψ z.2 (Pi.single i 1) / ψ z.2
      ((Fin.snoc b 0 : TodaState (n + 1)) - Fin.cons 0 b + Fin.snoc γ 0,
        (γ : TodaState n))
    ∀ (μ ν : Measure (E × P × P)),
      (∀ᵐ p ∂μ, p.2.1 ⟨0, ⟨le_rfl, hT⟩⟩ = 0 ∧
        ∀ t : Icc (0 : ℝ) T,
          IntervalIntegrable (fun s => B (IccExtend hT p.2.2 s)) volume 0 t.1 ∧
          p.2.2 t = p.1 + p.2.1 t + ∫ s in (0 : ℝ)..t.1, B (IccExtend hT p.2.2 s)) →
      (∀ᵐ p ∂ν, p.2.1 ⟨0, ⟨le_rfl, hT⟩⟩ = 0 ∧
        ∀ t : Icc (0 : ℝ) T,
          IntervalIntegrable (fun s => B (IccExtend hT p.2.2 s)) volume 0 t.1 ∧
          p.2.2 t = p.1 + p.2.1 t + ∫ s in (0 : ℝ)..t.1, B (IccExtend hT p.2.2 s)) →
      μ.map (fun p => (p.1, p.2.1)) = ν.map (fun p => (p.1, p.2.1)) →
      μ = ν ∧ ∀ t : Icc (0 : ℝ) T,
        μ.map (fun p => p.2.2 t) = ν.map (fun p => p.2.2 t) := by
  dsimp only
  intro μ ν hμ hν hm
  let B := fun z : TodaState (n + 1) × TodaState n =>
    let b := fun i : Fin (n + 1) => Real.exp (z.1 i.succ - z.2 i)
    let γ := fun i : Fin (n + 1) => fderiv ℝ ψ z.2 (Pi.single i 1) / ψ z.2
    ((Fin.snoc b 0 : TodaState (n + 1)) - Fin.cons 0 b + Fin.snoc γ 0,
      (γ : TodaState n))
  have hB : Continuous B := (toda_row_lift_joint_drift_contDiff n ψ hs
    (fun y => (hψ y).2.1)).continuous
  let E := TodaState (n + 1) × TodaState n
  let P := C(Icc (0 : ℝ) T, E)
  let G : Set (E × P × P) := {p | expectedDriver hT B hB (p.1, p.2.2) = p.2.1 ∧
    p.2.1 ⟨0, ⟨le_rfl, hT⟩⟩ = 0}
  -- The equation is a measurable equality of the driver and the reconstructed path.
  have hG : MeasurableSet G := by
    apply MeasurableSet.inter
    · exact measurableSet_eq_fun ((measurable_expectedDriver hT B hB).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
        (measurable_fst.comp measurable_snd)
    · exact measurableSet_eq_fun ((ContinuousMap.measurable_eval _).comp
        (measurable_fst.comp measurable_snd)) measurable_const
  have hfull (ρ : Measure (E × P × P))
      (hρ : ∀ᵐ p ∂ρ, p.2.1 ⟨0, ⟨le_rfl, hT⟩⟩ = 0 ∧
        ∀ t : Icc (0 : ℝ) T,
          IntervalIntegrable (fun s => B (IccExtend hT p.2.2 s)) volume 0 t.1 ∧
          p.2.2 t = p.1 + p.2.1 t + ∫ s in (0 : ℝ)..t.1, B (IccExtend hT p.2.2 s)) :
      ∀ᵐ p ∂ρ, p ∈ G := by
    filter_upwards [hρ] with p hp
    constructor
    · apply ContinuousMap.ext
      intro t
      change p.2.2 t - p.1 - ∫ s in (0 : ℝ)..t.1, B (IccExtend hT p.2.2 s) = p.2.1 t
      rw [(hp.2 t).2]
      abel
    · exact hp.1
  -- Equality of the projected laws determines the full laws on the Borel graph.
  let : PolishSpace (E × P × P) := {}
  have heq : μ = ν := measure_eq_of_injOn_full_graph (fun p : E × P × P => (p.1, p.2.1))
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) G hG
    (graph_injective n ψ hs hψ T hT) μ ν (hfull μ hμ) (hfull ν hν) hm
  exact ⟨heq, fun _ => by rw [heq]⟩

end PathLaws.Polymer.OCY
