module

public import PathLaws.Polymer.OCY.TodaFiniteStartCompactLaw
public import PathLaws.Measure.FiniteEvaluationExt

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ContDiff

namespace PathLaws.Polymer.OCY

open RowLiftAux

private theorem finite_schedule {U : Type*} [MeasurableSpace U]
    (F : Finset ℝ≥0) (f : ℝ≥0 → U → ℝ≥0∞)
    (hf : ∀ u ∈ F, Measurable (f u)) (r T : ℝ≥0) (hrT : r ≤ T)
    (hF : ∀ u ∈ F, r ≤ u ∧ u ≤ T) :
    ∃ l : List (ℝ≥0 × (U → ℝ≥0∞)),
      (∀ p ∈ l, Measurable p.2) ∧ (l.map Prod.fst).sum = T - r ∧
      ∀ path : ℝ≥0 → U, rowLinkPastProduct path r l = ∏ u ∈ F, f u (path u) := by
  classical
  induction F using Finset.strongInductionOn generalizing r with
  | _ F ih =>
    by_cases hne : F.Nonempty
    · -- Remove the least observation and continue from its time.
      let u := F.min' hne
      have hu : u ∈ F := Finset.min'_mem F hne
      have hru : r ≤ u := (hF u hu).1
      have huT : u ≤ T := (hF u hu).2
      have he : F.erase u ⊂ F := Finset.erase_ssubset hu
      obtain ⟨l, hl, hsum, hprod⟩ := ih (F.erase u) he
        (fun v hv => hf v (Finset.mem_of_mem_erase hv)) u huT
        (fun v hv => ⟨Finset.min'_le F v (Finset.mem_of_mem_erase hv),
          (hF v (Finset.mem_of_mem_erase hv)).2⟩)
      refine ⟨(u - r, fun _ => 1) :: (0, f u) :: l, ?_, ?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact measurable_const
        · exact hf u hu
        · exact hl p hp
      · simp only [List.map_cons, List.sum_cons, zero_add, hsum]
        rw [add_comm]
        exact tsub_add_tsub_cancel huT hru
      · intro path
        simp only [rowLinkPastProduct, one_mul, add_zero, add_tsub_cancel_of_le hru,
          hprod]
        exact Finset.mul_prod_erase F (fun v => f v (path v)) hu
    · -- With no observations, traverse the remaining interval with unit weight.
      have hempty : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      subst F
      refine ⟨[(T - r, fun _ => 1)], ?_, ?_, ?_⟩
      · simp only [List.mem_singleton, forall_eq]
        exact measurable_const
      · simp
      · intro path
        simp [rowLinkPastProduct]

private theorem finite_products_match {U Ω : Type*} [MeasurableSpace U] [MeasurableSpace Ω]
    (t : ℝ≥0) (μ ν : Measure Ω)
    (E : Ω → ℝ≥0 → U)
    (hmatch : ∀ (l : List (ℝ≥0 × (U → ℝ≥0∞))),
      (∀ p ∈ l, Measurable p.2) → (l.map Prod.fst).sum = t →
      (∫⁻ p, rowLinkPastProduct (E p) 0 l ∂μ) =
        ∫⁻ p, rowLinkPastProduct (E p) 0 l ∂ν)
    (F : Finset ℝ≥0) (hF : ∀ u ∈ F, u ≤ t)
    (f : ℝ≥0 → U → ℝ≥0∞) (hf : ∀ u ∈ F, Measurable (f u)) :
    (∫⁻ p, ∏ u ∈ F, f u (E p u) ∂μ) = ∫⁻ p, ∏ u ∈ F, f u (E p u) ∂ν := by
  -- Build one schedule for both laws and substitute its pathwise product.
  obtain ⟨l, hl, hsum, hp⟩ := finite_schedule F f hf 0 t zero_le
    (fun u hu => ⟨zero_le, hF u hu⟩)
  have hsum' : (l.map Prod.fst).sum = t := by simpa using hsum
  simpa only [hp] using hmatch l hl hsum'

private theorem finite_measures_eq_of_indicator_products {ι U : Type*}
    [Fintype ι] [MeasurableSpace U] (μ ν : Measure (ι → U))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s : ι → Set U, (∀ i, MeasurableSet (s i)) →
      (∫⁻ x, ∏ i, (s i).indicator (fun _ => (1 : ℝ≥0∞)) (x i) ∂μ) =
        ∫⁻ x, ∏ i, (s i).indicator (fun _ => (1 : ℝ≥0∞)) (x i) ∂ν) : μ = ν := by
  classical
  -- Measurable rectangles form a generating pi-system for the finite product.
  apply ext_of_generate_finite
    (Set.pi Set.univ '' Set.pi Set.univ (fun _ : ι => {s : Set U | MeasurableSet s}))
    generateFrom_pi.symm isPiSystem_pi
  · rintro A ⟨s, hs, rfl⟩
    have hs' : ∀ i, MeasurableSet (s i) := fun i => hs i (Set.mem_univ i)
    have hrect : MeasurableSet (Set.pi Set.univ s) := MeasurableSet.univ_pi hs'
    have hind (x : ι → U) :
        (∏ i, (s i).indicator (fun _ => (1 : ℝ≥0∞)) (x i)) =
          (Set.pi Set.univ s).indicator (fun _ => 1) x := by
      by_cases hx : x ∈ Set.pi Set.univ s
      · simp only [Set.mem_univ_pi] at hx
        simp [hx, Set.indicator_of_mem]
      · have hx' : ∃ i, x i ∉ s i := by simpa [Set.mem_univ_pi] using hx
        obtain ⟨i, hi⟩ := hx'
        rw [Set.indicator_of_notMem hx]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)
    have hh := h s hs'
    simp_rw [hind] at hh
    simpa only [lintegral_indicator_fun_one hrect] using hh
  · have hh := h (fun _ => Set.univ) (fun _ => MeasurableSet.univ)
    simpa using hh

private theorem indexed_products_match {ι U Ω : Type*} [Fintype ι]
    [MeasurableSpace U] [MeasurableSpace Ω]
    (t : ℝ≥0) (μ ν : Measure Ω) (E : Ω → ℝ≥0 → U)
    (hmatch : ∀ (l : List (ℝ≥0 × (U → ℝ≥0∞))),
      (∀ p ∈ l, Measurable p.2) → (l.map Prod.fst).sum = t →
      (∫⁻ p, rowLinkPastProduct (E p) 0 l ∂μ) =
        ∫⁻ p, rowLinkPastProduct (E p) 0 l ∂ν)
    (q : ι → ℝ≥0) (hq : Function.Injective q) (hqt : ∀ i, q i ≤ t)
    (f : ι → U → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ p, ∏ i, f i (E p (q i)) ∂μ) =
      ∫⁻ p, ∏ i, f i (E p (q i)) ∂ν := by
  classical
  -- Extend tests off the finite set and reindex the schedule by its times.
  let g : ℝ≥0 → U → ℝ≥0∞ := fun u =>
    if h : ∃ i, q i = u then f (Classical.choose h) else fun _ => 1
  have hg (u) : Measurable (g u) := by
    dsimp only [g]
    split
    · exact hf _
    · exact measurable_const
  have hgi (i : ι) : g (q i) = f i := by
    have hi : ∃ j, q j = q i := ⟨i, rfl⟩
    dsimp only [g]
    rw [dite_eq_left hi]
    congr 1
    apply hq
    exact Classical.choose_spec hi
  let F := Finset.univ.image q
  have hF : ∀ u ∈ F, u ≤ t := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact hqt i
  have heq := finite_products_match t μ ν E hmatch F hF g (fun u _ => hg u)
  have hp (p : Ω) : (∏ u ∈ F, g u (E p u)) = ∏ i, f i (E p (q i)) := by
    rw [Finset.prod_image (fun _ _ _ _ h => hq h)]
    simp only [hgi]
  simpa only [hp] using heq

private theorem compact_eq_of_cylinders (N : ℕ) (t : ℝ≥0)
    (μ ν : Measure C(Iic t, EuclideanSpace ℝ (Fin (N + 1))))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hmatch : ∀ (l : List (ℝ≥0 × (TodaState N → ℝ≥0∞))),
      (∀ p ∈ l, Measurable p.2) → (l.map Prod.fst).sum = t →
      (∫⁻ p, rowLinkPastProduct
        (fun r => fun i => p ⟨min r t, min_le_right _ _⟩ i) 0 l ∂μ) =
      ∫⁻ p, rowLinkPastProduct
        (fun r => fun i => p ⟨min r t, min_le_right _ _⟩ i) 0 l ∂ν) : μ = ν := by
  classical
  -- Finite evaluation laws on all compact times determine the path law.
  apply PathLaws.eq_of_finset_eval_map_eq_on_dense μ ν Set.univ dense_univ
  intro F
  let q : F → ℝ≥0 := fun u => u.1.1.1
  have hq : Function.Injective q := by
    intro a b hab
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact hab
  have hqt (u : F) : q u ≤ t := u.1.1.2
  let ev := fun p : C(Iic t, EuclideanSpace ℝ (Fin (N + 1))) =>
    fun u : F => p u.1.1
  have hev : Measurable ev := Measurable.of_eval fun u => ContinuousMap.measurable_eval _
  apply finite_measures_eq_of_indicator_products
  intro s hs
  have hind : Measurable (fun x : F → EuclideanSpace ℝ (Fin (N + 1)) =>
      ∏ i, (s i).indicator (fun _ => (1 : ℝ≥0∞)) (x i)) :=
    Finset.measurable_prod _ fun i _ => (measurable_const.indicator (hs i)).comp
      (measurable_pi_apply i)
  rw [lintegral_map hind hev, lintegral_map hind hev]
  let f : F → TodaState N → ℝ≥0∞ := fun i y =>
    (s i).indicator (fun _ => 1) (WithLp.toLp 2 y)
  have hf (i : F) : Measurable (f i) :=
    (measurable_const.indicator (hs i)).comp (WithLp.measurable_toLp 2 _)
  have hp := indexed_products_match t μ ν
    (fun p r => fun i => p ⟨min r t, min_le_right _ _⟩ i)
    hmatch q hq hqt f hf
  simpa only [Function.comp_def, ev, f, q, min_eq_left (hqt _), WithLp.toLp_ofLp] using hp

/-- The finite-start mixed upper-row path law equals the Whittaker–Doob path law,
with the witnesses and literal densities of `exists_toda_finite_start_mixed_compact_cylinders`
and `toda_doob_compact_cylinders` (O'Connell, Proposition 8.1). -/
theorem exists_toda_finite_start_compact_equality (n : ℕ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let ψ := Classical.choose (exists_finite_start_toda_row_lift_stopped_mesh n)
    let F := Classical.choose (exists_toda_row_lift_path n)
    let S := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
      (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (0 + u.1)),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
          (continuous_pi fun i => continuous_const.add
            ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 1))))
    let M := fun (t : ℝ≥0) (z : U × V) =>
      ((brownianInputLaw n W).withDensity (fun v => ENNReal.ofReal
        (Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
          Real.exp ((z.2 i.succ + v i.succ r.toNNReal) -
            (z.2 i.castSucc + v i.castSucc r.toNNReal)))) *
          ψ (fun i => z.2 i + v i t) / ψ z.2))).prod W.toMeasure
    let H := fun (t : ℝ≥0) (p : (U × V) × (InputPaths n × C(ℝ≥0, ℝ))) =>
      (⟨fun u => WithLp.toLp 2 (F t p.1.1 (S t p.1.2 p.2.1)
          (scalarArc 0 t p.2.2) u),
        (PiLp.continuous_toLp 2 (fun _ : Fin (n + 2) => ℝ)).comp
          (F t p.1.1 (S t p.1.2 p.2.1) (scalarArc 0 t p.2.2)).continuous⟩ :
        C(Iic t, EuclideanSpace ℝ (Fin (n + 2))))
    (∀ (t : ℝ≥0) (y : V) (v : InputPaths n), IntervalIntegrable (fun r : ℝ =>
      ∑ i : Fin n, Real.exp ((y i.succ + v i.succ r.toNNReal) -
        (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
    ∃ ψU : U → ℝ, ContDiff ℝ ∞ ψU ∧ (∀ x, whittaker_value (n + 1) x (ψU x)) ∧
      ∃ K : ℝ≥0 → Kernel U U, is_conservative_transition_semigroup (n + 1) K ∧
      (∀ (t : ℝ≥0) (x : U), (∀ w : InputPaths (n + 1), IntervalIntegrable (fun s : ℝ =>
        ∑ i : Fin (n + 1), Real.exp ((x i.succ + w i.succ s.toNNReal) -
          (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (t : ℝ)) ∧
        K t x = Measure.map (fun w : InputPaths (n + 1) => fun i => x i + w i t)
        ((brownianInputLaw (n + 1) W).withDensity (fun w => ENNReal.ofReal
          (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin (n + 1),
            Real.exp ((x i.succ + w i.succ s.toNNReal) -
              (x i.castSucc + w i.castSucc s.toNNReal)))) *
                ψU (fun i => x i + w i t) / ψU x)))) ∧
      ∃ Λ : Kernel U (U × V), IsMarkovKernel Λ ∧
      (∀ x, Λ x = ((volume : Measure V).withDensity (fun y => ENNReal.ofReal
        (Real.exp (-∑ i : Fin (n + 1),
          (Real.exp (y i - x i.castSucc) + Real.exp (x i.succ - y i))) * ψ y / ψU x))).map
            (fun y => (x, y))) ∧
      ∀ (t : ℝ≥0), ∃ D : Kernel (U × V) (InputPaths n × C(ℝ≥0, ℝ)),
        IsMarkovKernel D ∧ (∀ z, D z = M t z) ∧ Measurable (H t) ∧
        ∀ x, ((Λ x) ⊗ₘ D).map (H t) =
          ((brownianInputLaw (n + 1) W).withDensity (fun w => ENNReal.ofReal
            (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin (n + 1),
              Real.exp ((x i.succ + w i.succ s.toNNReal) -
                (x i.castSucc + w i.castSucc s.toNNReal)))) *
                  ψU (fun i => x i + w i t) / ψU x))).map
            (fun w : InputPaths (n + 1) =>
              (⟨fun u => WithLp.toLp 2 (fun i => x i + w i (0 + u.1)),
                (PiLp.continuous_toLp 2 (fun _ : Fin (n + 2) => ℝ)).comp
                  (continuous_pi fun i => continuous_const.add
                    ((w i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ :
                C(Iic t, EuclideanSpace ℝ (Fin (n + 2))))) := by
  classical
  intro U V ψ F S M H
  -- Keep the mixed-law witnesses and their literal density characterizations.
  obtain ⟨hlower, ψU, hs, hψU, K, hsem, hK, Λ, hΛ, hlink, hmix⟩ :=
    exists_toda_finite_start_mixed_compact_cylinders n W hW
  refine ⟨hlower, ψU, hs, hψU, K, hsem, hK, Λ, hΛ, hlink, ?_⟩
  intro t
  obtain ⟨D, hD, hDM, hH, hμ⟩ := hmix t
  refine ⟨D, hD, hDM, hH, ?_⟩
  intro x
  -- The same endpoint kernel gives the same cylinder towers under the Doob law.
  obtain ⟨_, hdoob⟩ := toda_doob_compact_cylinders (n + 1) W hW ψU hψU K
    (fun q y => (hK q y).2)
  let : IsProbabilityMeasure (((Λ x) ⊗ₘ D).map (H t)) := (hμ x).1
  let : IsProbabilityMeasure ((brownianInputLaw (n + 1) W).withDensity
      (fun w => ENNReal.ofReal
        (Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin (n + 1),
          Real.exp ((x i.succ + w i.succ s.toNNReal) -
            (x i.castSucc + w i.castSucc s.toNNReal)))) *
              ψU (fun i => x i + w i t) / ψU x))) :=
    (toda_doob_weighted_initial_and_zero_cylinder (n + 1) W hW ψU hψU t x).2.1
  apply compact_eq_of_cylinders (n + 1) t
  intro l hl hsum
  have hm := (hμ x).2.2 l hl hsum (fun _ => 1) measurable_const
  have hd := hdoob t x l hl hsum (fun _ => 1) measurable_const
  simpa only [mul_one] using hm.trans hd.symm

end PathLaws.Polymer.OCY

end
