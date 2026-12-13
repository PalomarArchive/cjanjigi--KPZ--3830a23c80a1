module

public import PathLaws.Polymer.OCY.TodaRowLiftCompactGenerator
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

@[expose] public section

/-! # Pathwise uniqueness for the joint Toda row lift -/

open Set MeasureTheory
open scoped ContDiff

namespace PathLaws.Polymer.OCY

/-- The first-order field in `exists_finite_start_toda_row_lift_compact_generator`
    is continuously differentiable for a smooth Whittaker value. -/
theorem toda_row_lift_joint_drift_contDiff (n : ℕ) (ψ : TodaState n → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hpos : ∀ y, 0 < ψ y) :
    ContDiff ℝ 1 (fun z : TodaState (n + 1) × TodaState n =>
      let b := fun i : Fin (n + 1) => Real.exp (z.1 i.succ - z.2 i)
      let γ := fun i : Fin (n + 1) => fderiv ℝ ψ z.2 (Pi.single i 1) / ψ z.2
      ((Fin.snoc b 0 : TodaState (n + 1)) - Fin.cons 0 b + Fin.snoc γ 0,
        (γ : TodaState n))) := by
  -- The exponential interaction and each logarithmic derivative are smooth.
  have hb (i : Fin (n + 1)) : ContDiff ℝ 1 (fun z : TodaState (n + 1) × TodaState n =>
      Real.exp (z.1 i.succ - z.2 i)) := by
    exact (((contDiff_apply ℝ ℝ i.succ).comp contDiff_fst).sub
      ((contDiff_apply ℝ ℝ i).comp contDiff_snd)).exp
  have hg (i : Fin (n + 1)) : ContDiff ℝ 1 (fun z : TodaState (n + 1) × TodaState n =>
      fderiv ℝ ψ z.2 (Pi.single i 1) / ψ z.2) := by
    have hd : ContDiff ℝ 1 (fun y : TodaState n => fderiv ℝ ψ y (Pi.single i 1)) :=
      (hψ.contDiff_fderiv_apply (by simp)).comp (contDiff_id.prodMk contDiff_const)
    exact (hd.comp contDiff_snd).div (hψ.of_le (by simp) |>.comp contDiff_snd)
      (fun z => (hpos z.2).ne')
  -- Assemble the two finite coordinate vectors.
  apply ContDiff.prodMk
  · apply ContDiff.add
    · apply ContDiff.sub
      · apply contDiff_pi.mpr
        intro j
        cases j using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using (contDiff_const : ContDiff ℝ 1 (fun _ : TodaState (n + 1) × TodaState n => (0 : ℝ)))
        | cast i => simpa only [Fin.snoc_castSucc] using hb i
      · apply contDiff_pi.mpr
        intro j
        cases j using Fin.cases with
        | zero => simpa only [Fin.cons_zero] using (contDiff_const : ContDiff ℝ 1 (fun _ : TodaState (n + 1) × TodaState n => (0 : ℝ)))
        | succ i => simpa only [Fin.cons_succ] using hb i
    · apply contDiff_pi.mpr
      intro j
      cases j using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using (contDiff_const : ContDiff ℝ 1 (fun _ : TodaState (n + 1) × TodaState n => (0 : ℝ)))
      | cast i => simpa only [Fin.snoc_castSucc] using hg i
  · exact contDiff_pi.mpr hg


private theorem additive_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (B : E → E) (hB : ContDiff ℝ 1 B)
    (T : ℝ) (hT : 0 ≤ T) (z₀ : E) (w f g : C(ℝ, E)) (hw : w 0 = 0)
    (hf : ∀ t ∈ Icc (0 : ℝ) T, IntervalIntegrable (fun s => B (f s)) volume 0 t ∧ f t = z₀ + w t + ∫ s in 0..t, B (f s))
    (hg : ∀ t ∈ Icc (0 : ℝ) T, IntervalIntegrable (fun s => B (g s)) volume 0 t ∧ g t = z₀ + w t + ∫ s in 0..t, B (g s)) :
    EqOn f g (Icc 0 T) := by
  -- At zero horizon, both equations give the initial value.
  by_cases hzero : T = 0
  · subst T
    intro t ht
    have ht0 : t = 0 := le_antisymm ht.2 ht.1
    subst t
    have hf0 := (hf 0 ⟨le_rfl, le_rfl⟩).2
    have hg0 := (hg 0 ⟨le_rfl, le_rfl⟩).2
    simp only [hw, add_zero, intervalIntegral.integral_same] at hf0 hg0
    exact hf0.trans hg0.symm
  -- One compact set contains both original trajectories and has one Lipschitz bound.
  let S : Set E := f '' Icc 0 T ∪ g '' Icc 0 T
  have hS : IsCompact S := (isCompact_Icc.image f.continuous).union
    (isCompact_Icc.image g.continuous)
  obtain ⟨K, hK⟩ := hB.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hS
  let u : ℝ → E := fun t => f t - w t
  let v : ℝ → E := fun t => g t - w t
  let field : ℝ → E → E := fun t x => B (x + w t)
  let domain : ℝ → Set E := fun t => {x | x + w t ∈ S}
  have hLip : ∀ t ∈ Ico (0 : ℝ) T, LipschitzOnWith K (field t) (domain t) := by
    intro t ht x hx y hy
    simpa only [field, domain, edist_add_right] using hK hx hy
  have hmemf : ∀ t ∈ Ico (0 : ℝ) T, u t ∈ domain t := by
    intro t ht
    change f t - w t + w t ∈ S
    rw [sub_add_cancel]
    exact Or.inl ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
  have hmemg : ∀ t ∈ Ico (0 : ℝ) T, v t ∈ domain t := by
    intro t ht
    change g t - w t + w t ∈ S
    rw [sub_add_cancel]
    exact Or.inr ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
  -- The fundamental theorem differentiates the integral; the equation holds to the right.
  have hderiv (p : C(ℝ, E)) (hp : ∀ t ∈ Icc (0 : ℝ) T,
      IntervalIntegrable (fun s => B (p s)) volume 0 t ∧ p t = z₀ + w t + ∫ s in 0..t, B (p s)) :
      ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt (fun t => p t - w t)
        (field t (p t - w t)) (Ici t) t := by
    intro t ht
    have hc : Continuous (fun s => B (p s)) := hB.continuous.comp p.continuous
    have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
    have heq : (fun s => p s - w s) =ᶠ[nhdsWithin t (Ici t)]
        (fun s => z₀ + ∫ r in 0..s, B (p r)) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_Iio.mem_nhds ht.2)] with s hs hsT
      have hs0 : 0 ≤ s := ht.1.trans hs
      rw [(hp s ⟨hs0, hsT.le⟩).2]
      abel
    have hd' := ((hasDerivAt_const t z₀).add hd).hasDerivWithinAt.congr_of_eventuallyEq_of_mem heq (le_refl t)
    simpa only [field, sub_add_cancel, zero_add] using hd'
  have hinit : u 0 = v 0 := by
    dsimp only [u, v]
    rw [(hf 0 ⟨le_rfl, hT⟩).2, (hg 0 ⟨le_rfl, hT⟩).2]
    simp only [intervalIntegral.integral_same]
  have hu : ContinuousOn u (Icc 0 T) := (f.continuous.sub w.continuous).continuousOn
  have hv : ContinuousOn v (Icc 0 T) := (g.continuous.sub w.continuous).continuousOn
  have h := ODE_solution_unique_of_mem_Icc_right hLip hu (hderiv f hf) hmemf
    hv (hderiv g hg) hmemg hinit
  intro t ht
  have ht' := h ht
  dsimp only [u, v] at ht'
  exact sub_left_inj.mp ht'


/-- The first-order field of `exists_finite_start_toda_row_lift_compact_generator`
    has a single Lipschitz constant on every compact set. -/
theorem toda_row_lift_joint_drift_lipschitzOn (n : ℕ) (ψ : TodaState n → ℝ)
    (hψ : ContDiff ℝ ∞ ψ) (hpos : ∀ y, 0 < ψ y)
    (S : Set (TodaState (n + 1) × TodaState n)) (hS : IsCompact S) :
    ∃ K, LipschitzOnWith K (fun z : TodaState (n + 1) × TodaState n =>
      let b := fun i : Fin (n + 1) => Real.exp (z.1 i.succ - z.2 i)
      let γ := fun i : Fin (n + 1) => fderiv ℝ ψ z.2 (Pi.single i 1) / ψ z.2
      ((Fin.snoc b 0 : TodaState (n + 1)) - Fin.cons 0 b + Fin.snoc γ 0,
        (γ : TodaState n))) S := by
  -- Local Lipschitz continuity is uniform on a compact set.
  exact (toda_row_lift_joint_drift_contDiff n ψ hψ hpos).locallyLipschitz.locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact hS

/-- For the first-order field of `exists_finite_start_toda_row_lift_compact_generator`,
    continuous solutions with the same continuous additive increment agree on a finite horizon. -/
theorem toda_row_lift_additive_path_unique (n : ℕ) (ψ : TodaState n → ℝ)
    (hs : ContDiff ℝ ∞ ψ) (hψ : ∀ y, whittaker_value n y (ψ y))
    (T : ℝ) (hT : 0 ≤ T) (z₀ : TodaState (n + 1) × TodaState n)
    (w f g : C(ℝ, TodaState (n + 1) × TodaState n)) (hw : w 0 = 0) :
    let B := fun z : TodaState (n + 1) × TodaState n =>
      let b := fun i : Fin (n + 1) => Real.exp (z.1 i.succ - z.2 i)
      let γ := fun i : Fin (n + 1) => fderiv ℝ ψ z.2 (Pi.single i 1) / ψ z.2
      ((Fin.snoc b 0 : TodaState (n + 1)) - Fin.cons 0 b + Fin.snoc γ 0,
        (γ : TodaState n))
    (∀ t ∈ Icc (0 : ℝ) T, IntervalIntegrable (fun s => B (f s)) volume 0 t ∧
      f t = z₀ + w t + ∫ s in 0..t, B (f s)) →
    (∀ t ∈ Icc (0 : ℝ) T, IntervalIntegrable (fun s => B (g s)) volume 0 t ∧
      g t = z₀ + w t + ∫ s in 0..t, B (g s)) →
    EqOn f g (Icc 0 T) := by
  intro B hf hg
  -- Positivity of the accepted Whittaker value removes the denominator singularity.
  have hpos : ∀ y, 0 < ψ y := fun y => (hψ y).2.1
  -- Subtract the common increment and apply the compact-set ODE argument.
  exact additive_unique B (toda_row_lift_joint_drift_contDiff n ψ hs hpos)
    T hT z₀ w f g hw hf hg

end PathLaws.Polymer.OCY
