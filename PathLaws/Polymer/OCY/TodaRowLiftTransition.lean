module

public import PathLaws.Polymer.OCY.TodaRowLiftPath
public import PathLaws.Polymer.OCY.TodaDoobPathRestart
public import Mathlib.Probability.Kernel.Composition.Lemmas

@[expose] public section

/-! # Finite-start joint Toda transitions

The two drivers in O’Connell, Section 8, restart jointly on their literal
closed arcs. The upper row is obtained from the triangular integral equations.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ContDiff Topology

namespace PathLaws.Polymer.OCY

open RowLiftAux

private theorem tensor_driver_restart {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (ρ : Measure D) (κ : Kernel A C)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    [IsMarkovKernel κ] :
    ((μ ⊗ₘ κ).prod (ν.prod ρ)).map
      (fun v : (A × C) × (B × D) => ((v.1.1, v.2.1), (v.1.2, v.2.2))) =
      (μ.prod ν) ⊗ₘ ((κ.comap Prod.fst measurable_fst).prod (Kernel.const (A × B) ρ)) := by
  let R := fun v : (A × C) × (B × D) => ((v.1.1, v.2.1), (v.1.2, v.2.2))
  have hR : Measurable R := by fun_prop
  apply Measure.ext_of_lintegral
  intro f hf
  have hL := (hf.comp hR).lintegral_prod_right' (ν := ν.prod ρ)
  rw [lintegral_map hf hR]
  change (∫⁻ v, (f ∘ R) v ∂(μ ⊗ₘ κ).prod (ν.prod ρ)) = _
  rw [lintegral_prod _ (hf.comp hR).aemeasurable,
    Measure.lintegral_compProd hL, Measure.lintegral_compProd hf,
    lintegral_prod _ (hf.lintegral_kernel_prod_right').aemeasurable]
  apply lintegral_congr
  intro a
  dsimp only [Function.comp_def, R]
  have hsections (c : C) : Measurable (fun bd : B × D => f ((a, bd.1), (c, bd.2))) :=
    hf.comp (by fun_prop)
  simp_rw [lintegral_prod _ (hsections _).aemeasurable]
  have hswap : Measurable (fun cb : C × B => ∫⁻ d, f ((a, cb.2), (cb.1, d)) ∂ρ) :=
    (hf.comp (show Measurable (fun cbd : (C × B) × D =>
      ((a, cbd.1.2), (cbd.1.1, cbd.2))) by fun_prop)).lintegral_prod_right'
  rw [lintegral_lintegral_swap hswap.aemeasurable]
  apply lintegral_congr
  intro b
  rw [Kernel.prod_apply, Kernel.comap_apply, Kernel.const_apply]
  exact (lintegral_prod _ (hf.comp (show Measurable (fun cd : C × D =>
    ((a, b), cd)) by fun_prop)).aemeasurable).symm

private theorem tagged_map_apply {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (κ : Kernel A B) [IsMarkovKernel κ]
    (f : A × B → C) (hf : Measurable f) (a : A) :
    ((Kernel.id.prod κ).map f) a = (κ a).map (fun b => f (a, b)) := by
  ext H hH
  have hm : Measurable (fun b : B => f (a, b)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  rw [Kernel.map_apply _ hf, Measure.map_apply hf hH,
    Kernel.id_prod_apply' κ a (hf hH), Measure.map_apply hm hH]
  rfl

private theorem map_driver_pair {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) [IsProbabilityMeasure μ]
    (κ : Kernel A B) [IsMarkovKernel κ] (f : A × B → C) (hf : Measurable f) :
    (μ ⊗ₘ κ).map (fun v => (v.1, f v)) =
      μ ⊗ₘ ((Kernel.id.prod κ).map f) := by
  apply Measure.ext_of_lintegral
  intro g hg
  have hgf : Measurable (fun v : A × B => g (v.1, f v)) :=
    hg.comp (measurable_fst.prodMk hf)
  rw [lintegral_map hg (measurable_fst.prodMk hf), Measure.lintegral_compProd hgf,
    Measure.lintegral_compProd hg]
  apply lintegral_congr
  intro a
  have hga : Measurable (fun c : C => g (a, c)) :=
    hg.comp (measurable_const.prodMk measurable_id)
  have hfa : Measurable (fun b : B => f (a, b)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  rw [tagged_map_apply κ f hf a,
    lintegral_map hga hfa]

private theorem joint_driver_law {Ω A C : Type*} [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace C] (μs μT : Measure Ω)
    [IsProbabilityMeasure μs] [IsProbabilityMeasure μT]
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) W.toMeasure)
    (s q : ℝ≥0) (U : Ω → A) (V : Ω → C) (hU : Measurable U) (hV : Measurable V)
    (κ : Kernel A C) [IsMarkovKernel κ]
    (hL : μT.map (fun v => (U v, V v)) = (μs.map U) ⊗ₘ κ) :
    let O := fun v : Ω × C(ℝ≥0, ℝ) => (U v.1, scalarArc 0 s v.2)
    let I := fun v : Ω × C(ℝ≥0, ℝ) => (V v.1, scalarArc s q v.2)
    ∃ D : Kernel (A × C(Iic s, ℝ)) (C × C(Iic q, ℝ)), IsMarkovKernel D ∧
      (∀ o, D o = (κ o.1).prod (W.toMeasure.map (scalarArc 0 q))) ∧
      (μT.prod W.toMeasure).map (fun v => (O v, I v)) =
        ((μs.prod W.toMeasure).map O) ⊗ₘ D ∧
      (μT.prod W.toMeasure).map O = (μs.prod W.toMeasure).map O := by
  intro O I
  let D := (κ.comap Prod.fst measurable_fst).prod
    (Kernel.const (A × C(Iic s, ℝ)) (W.toMeasure.map (scalarArc 0 q)))
  have hO : Measurable O := (hU.comp measurable_fst).prodMk
    ((measurable_scalarArc 0 s).comp measurable_snd)
  have hI : Measurable I := (hV.comp measurable_fst).prodMk
    ((measurable_scalarArc s q).comp measurable_snd)
  have hD : IsMarkovKernel D := inferInstance
  have hp := Measure.map_prod_map μs W.toMeasure hU (measurable_scalarArc 0 s)
  have hj : (μT.prod W.toMeasure).map (fun v => (O v, I v)) =
      ((μs.prod W.toMeasure).map O) ⊗ₘ D := by
    calc
      _ = ((μT.map (fun v => (U v, V v))).prod
          (W.toMeasure.map (fun w => (scalarArc 0 s w, scalarArc s q w)))).map
          (fun v => ((v.1.1, v.2.1), (v.1.2, v.2.2))) := by
        rw [Measure.map_prod_map μT W.toMeasure (hU.prodMk hV)
          ((measurable_scalarArc 0 s).prodMk (measurable_scalarArc s q)),
          Measure.map_map (by fun_prop) ((hU.prodMk hV).prodMap
            ((measurable_scalarArc 0 s).prodMk (measurable_scalarArc s q)))]
        rfl
      _ = ((μs.prod W.toMeasure).map O) ⊗ₘ D := by
        rw [hL, scalar_arc_restart W hW s q, tensor_driver_restart, hp]
        rfl
  refine ⟨D, hD, ?_, hj, ?_⟩
  · intro o
    exact Kernel.prod_apply _ _ o
  have hm := congrArg Measure.fst hj
  rw [Measure.fst_map_prodMk hO hI, Measure.fst_compProd] at hm
  exact hm

/-- O’Connell, Section 8: finite-start row lifting of the actual normalized
lower Doob path law and an independent scalar Brownian path gives joint
Markov transitions and restart identities on the whole driver past. -/
theorem exists_finite_start_toda_row_lift_transition (n : ℕ) :
    let U := TodaState (n + 1)
    let V := TodaState n
    let A := fun t : ℝ≥0 => C(Iic t, EuclideanSpace ℝ (Fin (n + 1)))
    let B := fun t : ℝ≥0 => C(Iic t, ℝ)
    let F := Classical.choose (exists_toda_row_lift_path n)
    ∃ ψ : V → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ y, whittaker_value n y (ψ y)) ∧
      ∀ W : ProbabilityMeasure C(ℝ≥0, ℝ),
        IsBrownianReal (fun u w => w u) W.toMeasure →
        let R := fun (t : ℝ≥0) (y : V) (v : InputPaths n) =>
          Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin n,
            Real.exp ((y i.succ + v i.succ r.toNNReal) -
              (y i.castSucc + v i.castSucc r.toNNReal)))) *
            ψ (fun i => y i + v i t) / ψ y
        (∀ (y : V) (t : ℝ≥0),
          (∀ v : InputPaths n,
            Integrable (fun u : Iic t => ∑ i : Fin n,
              Real.exp ((y i.succ + v i.succ u.1) -
                (y i.castSucc + v i.castSucc u.1))) (occupationTimeMeasure t) ∧
            IntervalIntegrable (fun r : ℝ => ∑ i : Fin n,
              Real.exp ((y i.succ + v i.succ r.toNNReal) -
                (y i.castSucc + v i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
          (∀ v, 0 < R t y v) ∧ Integrable (R t y) (brownianInputLaw n W) ∧
          (∫ v, R t y v ∂brownianInputLaw n W) = 1) ∧
        ∃ K : ℝ≥0 → Kernel V V, is_conservative_transition_semigroup n K ∧
          (∀ t y, K t y = ((brownianInputLaw n W).withDensity
            (fun v => ENNReal.ofReal (R t y v))).map (fun v => fun i => y i + v i t)) ∧
          let Q := fun t y => (brownianInputLaw n W).withDensity
            (fun v => ENNReal.ofReal (R t y v))
          let S := fun (s t : ℝ≥0) (y : V) (v : InputPaths n) =>
            (⟨fun u => WithLp.toLp 2 (fun i => y i + v i (s + u.1)),
              (PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℝ)).comp
                (continuous_pi fun i => continuous_const.add
                  ((v i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩ : A t)
          let e := fun (t : ℝ≥0) (p : A t) => fun i => p ⟨t, le_rfl⟩ i
          let μ := fun t => W.toMeasure.map (scalarArc 0 t)
          let M := fun (t : ℝ≥0) (z : U × V) => (Q t z.2).prod W.toMeasure
          let T := fun (t : ℝ≥0) (z : U × V) (input : InputPaths n × C(ℝ≥0, ℝ)) =>
            (F t z.1 (S 0 t z.2 input.1) (scalarArc 0 t input.2) ⟨t, le_rfl⟩,
              e t (S 0 t z.2 input.1))
          ∃ L : (t : ℝ≥0) → Kernel V (A t),
            (∀ t, IsMarkovKernel (L t)) ∧
            (∀ t y, L t y = (Q t y).map (S 0 t y)) ∧
            (∀ t y, (L t y).map (e t) = K t y) ∧
            ∃ P : ℝ≥0 → Kernel (U × V) (U × V),
              (∀ t, IsMarkovKernel (P t)) ∧ P 0 = Kernel.id ∧
              (∀ s q, P (s + q) = Kernel.comp (P q) (P s)) ∧
              (∀ t z, P t z = ((L t z.2).prod (μ t)).map
                (fun pw => (F t z.1 pw.1 pw.2 ⟨t, le_rfl⟩, e t pw.1))) ∧
              (∀ t z, (M t z).map (T t z) = P t z ∧ (P t z).map Prod.snd = K t z.2) ∧
              ∀ (s q : ℝ≥0) (z : U × V),
                let O := fun input : InputPaths n × C(ℝ≥0, ℝ) =>
                  (S 0 s z.2 input.1, scalarArc 0 s input.2)
                let I := fun input : InputPaths n × C(ℝ≥0, ℝ) =>
                  (S s q z.2 input.1, scalarArc s q input.2)
                let Z := fun o : A s × B s => (F s z.1 o.1 o.2 ⟨s, le_rfl⟩, e s o.1)
                ∃ D : Kernel (A s × B s) (A q × B q), IsMarkovKernel D ∧
                  (∀ o, D o = (L q (e s o.1)).prod (μ q)) ∧
                  (M (s + q) z).map (fun input => (O input, I input)) = ((M s z).map O) ⊗ₘ D ∧
                  (M (s + q) z).map O = (M s z).map O ∧
                  (∀ input : InputPaths n × C(ℝ≥0, ℝ),
                    (F (s + q) z.1 (S 0 (s + q) z.2 input.1) (scalarArc 0 (s + q) input.2)
                      ⟨s, (show s ≤ s + q from le_self_add)⟩,
                    fun i => S 0 (s + q) z.2 input.1
                      ⟨s, (show s ≤ s + q from le_self_add)⟩ i) = Z (O input)) ∧
                  ∃ hZ : Measurable Z,
                    (M (s + q) z).map (fun input => (O input, T (s + q) z input)) =
                      ((M s z).map O) ⊗ₘ ((P q).comap Z hZ) := by
  intro U V A B F
  -- Choose the common Whittaker witness before fixing the Brownian law.
  obtain ⟨ψ, hs, hψ, hrestart⟩ := exists_smooth_whittaker_doob_path_restart n
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW R
  obtain ⟨hcert, K, hsem, hK, L, hL, hLS, hLe, hsplit⟩ := hrestart W hW
  refine ⟨hcert, K, hsem, hK, ?_⟩
  intro Q S e μ M T
  refine ⟨L, hL, hLS, hLe, ?_⟩
  obtain ⟨hFc, hFzero, hFshift, _, hFcoh⟩ := Classical.choose_spec (exists_toda_row_lift_path n)
  have hshift (t : ℝ≥0) (x : U) (p : A t) (w : B t) (c : ℝ) :
      F t x p (w + ContinuousMap.const _ c) = F t x p w := hFshift t x p w c
  have hQ (t : ℝ≥0) (y : V) : IsProbabilityMeasure (Q t y) := by
    obtain ⟨h, _⟩ := hsplit y 0 t
    simpa only [zero_add] using h
  have : ∀ t y, IsProbabilityMeasure (Q t y) := hQ
  have : ∀ t, IsMarkovKernel (L t) := hL
  have hS (s t : ℝ≥0) (y : V) : Measurable (S s t y) := by
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    apply (WithLp.measurable_toLp 2 (Fin (n + 1) → ℝ)).comp
    exact Measurable.of_eval fun i => measurable_const.add
      ((ContinuousMap.measurable_eval (s + u.1)).comp (measurable_pi_apply i))
  have he (t : ℝ≥0) : Measurable (e t) := Measurable.of_eval fun i =>
    (PiLp.continuous_apply 2 (fun _ : Fin (n + 1) => ℝ) i).measurable.comp
      (ContinuousMap.measurable_eval (⟨t, le_rfl⟩ : Iic t))
  let g := fun (t : ℝ≥0) (v : (U × V) × (A t × B t)) =>
    (F t v.1.1 v.2.1 v.2.2 ⟨t, le_rfl⟩, e t v.2.1)
  have hg (t : ℝ≥0) : Measurable (g t) := by
    have hft := (continuous_eval_const (⟨t, le_rfl⟩ : Iic t)).measurable.comp (hFc t).measurable
    exact (hft.comp (measurable_fst.fst.prodMk
      (measurable_snd.fst.prodMk measurable_snd.snd))).prodMk ((he t).comp measurable_snd.fst)
  have hG (t : ℝ≥0) (z : U × V) : Measurable
      (fun pw : A t × B t => (F t z.1 pw.1 pw.2 ⟨t, le_rfl⟩, e t pw.1)) :=
    (hg t).comp (measurable_const.prodMk measurable_id)
  -- Tag the initial state, then map the joint driver kernel by terminal evaluation.
  let H := fun t => ((L t).comap Prod.snd measurable_snd).prod (Kernel.const (U × V) (μ t))
  let P := fun t => (Kernel.id.prod (H t)).map (g t)
  have hP (t : ℝ≥0) : IsMarkovKernel (P t) := Kernel.IsMarkovKernel.map _ (hg t)
  have : ∀ t, IsMarkovKernel (P t) := hP
  have hPf (t : ℝ≥0) (z : U × V) : P t z = ((L t z.2).prod (μ t)).map
      (fun pw => (F t z.1 pw.1 pw.2 ⟨t, le_rfl⟩, e t pw.1)) := by
    rw [show P t = (Kernel.id.prod (H t)).map (g t) from rfl, tagged_map_apply _ _ (hg t)]
    rw [show H t z = (L t z.2).prod (μ t) from Kernel.prod_apply _ _ z]
  -- Separate product pushforwards identify the original driving law.
  have hA (t : ℝ≥0) (z : U × V) : (M t z).map
      (fun input => (S 0 t z.2 input.1, scalarArc 0 t input.2)) = (L t z.2).prod (μ t) := by
    rw [hLS]
    exact (Measure.map_prod_map (Q t z.2) W.toMeasure (hS 0 t z.2)
      (measurable_scalarArc 0 t)).symm
  have hT (t : ℝ≥0) (z : U × V) : Measurable (T t z) :=
    (hg t).comp (measurable_const.prodMk
      (((hS 0 t z.2).comp measurable_fst).prodMk
        ((measurable_scalarArc 0 t).comp measurable_snd)))
  have hDrv (t : ℝ≥0) (z : U × V) : Measurable
      (fun input : InputPaths n × C(ℝ≥0, ℝ) => (S 0 t z.2 input.1, scalarArc 0 t input.2)) :=
    ((hS 0 t z.2).comp measurable_fst).prodMk
      ((measurable_scalarArc 0 t).comp measurable_snd)
  have hterm (t : ℝ≥0) (z : U × V) : (M t z).map (T t z) = P t z := by
    rw [hPf, ← hA, Measure.map_map (hG t z) (hDrv t z)]
    rfl
  have hlower (t : ℝ≥0) (z : U × V) : (P t z).map Prod.snd = K t z.2 := by
    rw [hPf, Measure.map_map measurable_snd (hG t z)]
    change (((L t z.2).prod (μ t)).map (e t ∘ Prod.fst)) = K t z.2
    rw [← Measure.map_map (he t) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, hLe]
  have hrest (s q : ℝ≥0) (z : U × V) :
      let O := fun input : InputPaths n × C(ℝ≥0, ℝ) => (S 0 s z.2 input.1, scalarArc 0 s input.2)
      let I := fun input : InputPaths n × C(ℝ≥0, ℝ) => (S s q z.2 input.1, scalarArc s q input.2)
      let Z := fun o : A s × B s => (F s z.1 o.1 o.2 ⟨s, le_rfl⟩, e s o.1)
      ∃ D : Kernel (A s × B s) (A q × B q), IsMarkovKernel D ∧
        (∀ o, D o = (L q (e s o.1)).prod (μ q)) ∧
        (M (s + q) z).map (fun input => (O input, I input)) = ((M s z).map O) ⊗ₘ D ∧
        (M (s + q) z).map O = (M s z).map O ∧
        (∀ input : InputPaths n × C(ℝ≥0, ℝ),
          (F (s + q) z.1 (S 0 (s + q) z.2 input.1) (scalarArc 0 (s + q) input.2)
            ⟨s, (show s ≤ s + q from le_self_add)⟩,
          fun i => S 0 (s + q) z.2 input.1
            ⟨s, (show s ≤ s + q from le_self_add)⟩ i) = Z (O input)) ∧
        ∃ hZ : Measurable Z, (M (s + q) z).map (fun input => (O input, T (s + q) z input)) =
          ((M s z).map O) ⊗ₘ ((P q).comap Z hZ) := by
    intro O I Z
    have hO : Measurable O := hDrv s z
    have hI : Measurable I := ((hS s q z.2).comp measurable_fst).prodMk
      ((measurable_scalarArc s q).comp measurable_snd)
    have hOI : Measurable (fun input => (O input, I input)) := hO.prodMk hI
    obtain ⟨_, C, hC, hCf, hCL, _, _⟩ := hsplit z.2 s q
    have := hC
    -- Tensor the accepted lower restart with the independent pinned scalar restart.
    obtain ⟨D, hD, hDf, hdriver, hpast⟩ := joint_driver_law (Q s z.2) (Q (s + q) z.2)
      W hW s q (S 0 s z.2) (S s q z.2) (hS 0 s z.2) (hS s q z.2) C hCL
    have := hD
    have hDpoint (o : A s × B s) : D o = (L q (e s o.1)).prod (μ q) := by
      rw [hDf, hCf]
    have hZ : Measurable Z := (hg s).comp
      ((measurable_const.prodMk ((he s).comp measurable_fst)).prodMk measurable_id)
    -- Literal prefix coherence identifies both current rows from the driver past.
    have hcurrent (input : InputPaths n × C(ℝ≥0, ℝ)) :
        (F (s + q) z.1 (S 0 (s + q) z.2 input.1) (scalarArc 0 (s + q) input.2)
          ⟨s, (show s ≤ s + q from le_self_add)⟩,
        fun i => S 0 (s + q) z.2 input.1
          ⟨s, (show s ≤ s + q from le_self_add)⟩ i) = Z (O input) := by
      have hc := (hFcoh s q z.1 (S 0 (s + q) z.2 input.1)
        (scalarArc 0 (s + q) input.2)).1
      have hp : rowPrefix s q (S 0 (s + q) z.2 input.1) = S 0 s z.2 input.1 := by
        apply ContinuousMap.ext
        intro u
        rfl
      have hw : rowPrefix s q (scalarArc 0 (s + q) input.2) = scalarArc 0 s input.2 := by
        apply ContinuousMap.ext
        intro u
        rfl
      have hx := congrArg (fun h : C(Iic s, U) => h ⟨s, le_rfl⟩) hc
      change F (s + q) z.1 (S 0 (s + q) z.2 input.1) (scalarArc 0 (s + q) input.2)
        ⟨s, (show s ≤ s + q from le_self_add)⟩ = F s z.1
          (rowPrefix s q (S 0 (s + q) z.2 input.1))
          (rowPrefix s q (scalarArc 0 (s + q) input.2)) ⟨s, le_rfl⟩ at hx
      rw [hp, hw] at hx
      exact Prod.ext hx rfl
    let f := fun v : (A s × B s) × (A q × B q) => g q (Z v.1, v.2)
    have hf : Measurable f := (hg q).comp ((hZ.comp measurable_fst).prodMk measurable_snd)
    -- The deterministic tail equation and scalar translation invariance give restart pointwise.
    have hflow (input : InputPaths n × C(ℝ≥0, ℝ)) : T (s + q) z input = f (O input, I input) := by
      let p := S 0 (s + q) z.2 input.1
      let w := scalarArc 0 (s + q) input.2
      have hco := hFcoh s q z.1 p w
      have hpreL : rowPrefix s q p = S 0 s z.2 input.1 := by
        apply ContinuousMap.ext
        intro u
        rfl
      have hpreB : rowPrefix s q w = scalarArc 0 s input.2 := by
        apply ContinuousMap.ext
        intro u
        rfl
      have hstart := congrArg (fun h : C(Iic s, U) => h ⟨s, le_rfl⟩) hco.1
      change F (s + q) z.1 p w ⟨s, (show s ≤ s + q from le_self_add)⟩ =
        F s z.1 (rowPrefix s q p) (rowPrefix s q w) ⟨s, le_rfl⟩ at hstart
      rw [hpreL, hpreB] at hstart
      have htailL : rowTail s q p = S s q z.2 input.1 := by
        apply ContinuousMap.ext
        intro u
        apply PiLp.ext
        intro i
        change z.2 i + input.1 i (0 + (s + u.1)) = z.2 i + input.1 i (s + u.1)
        rw [zero_add]
      have htailB : rowTail s q w = scalarArc s q input.2 +
          ContinuousMap.const _ (input.2 s - input.2 0) := by
        apply ContinuousMap.ext
        intro u
        simp only [w, scalarArc, rowTail, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
          ContinuousMap.add_apply, ContinuousMap.const_apply, zero_add]
        ring
      have ht := congrArg (fun h : C(Iic q, U) => h ⟨q, le_rfl⟩) hco.2
      change F (s + q) z.1 p w ⟨s + q, le_rfl⟩ =
        F q (F (s + q) z.1 p w ⟨s, (show s ≤ s + q from le_self_add)⟩)
          (rowTail s q p) (rowTail s q w) ⟨q, le_rfl⟩ at ht
      rw [htailL, htailB, hshift, hstart] at ht
      apply Prod.ext ht
      funext i
      change z.2 i + input.1 i (0 + (s + q)) = z.2 i + input.1 i (s + q)
      rw [zero_add]
    have hkernel : (Kernel.id.prod D).map f = (P q).comap Z hZ := by
      ext o : 1
      rw [tagged_map_apply D f hf, Kernel.comap_apply, hPf, hDpoint]
    refine ⟨D, hD, hDpoint, hdriver, hpast, hcurrent, hZ, ?_⟩
    calc
      _ = ((M (s + q) z).map (fun input => (O input, I input))).map (fun v => (v.1, f v)) := by
        rw [Measure.map_map (measurable_fst.prodMk hf) hOI]
        congr 1
        funext input
        exact congrArg (Prod.mk (O input)) (hflow input)
      _ = ((M s z).map O) ⊗ₘ ((P q).comap Z hZ) := by
        rw [hdriver, map_driver_pair _ D f hf, hkernel]
  refine ⟨P, hP, ?_, ?_, hPf, fun t z => ⟨hterm t z, hlower t z⟩, hrest⟩
  · -- At zero the upper row is fixed and the lower endpoint kernel is the identity.
    ext z : 1
    rw [hPf, Kernel.id_apply]
    have hz (pw : A 0 × B 0) : g 0 (z, pw) = (z.1, e 0 pw.1) := by
      change (F 0 z.1 pw.1 pw.2 ⟨0, le_rfl⟩, _) = _
      rw [hFzero]
    change (((L 0 z.2).prod (μ 0)).map (fun pw => g 0 (z, pw))) = Measure.dirac z
    simp_rw [hz]
    change (((L 0 z.2).prod (μ 0)).map
      ((fun y : V => (z.1, y)) ∘ e 0 ∘ Prod.fst)) = _
    rw [← Measure.map_map (by fun_prop) ((he 0).comp measurable_fst),
      ← Measure.map_map (he 0) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, hLe, hsem.2.1, Kernel.id_apply, Measure.map_dirac z.2]
  · -- Take the second marginal of the whole-past identity and compose kernels.
    intro s q
    ext z Hset hHset
    obtain ⟨D, _, _, _, _, _, hZ, hout⟩ := hrest s q z
    let O := fun input : InputPaths n × C(ℝ≥0, ℝ) => (S 0 s z.2 input.1, scalarArc 0 s input.2)
    let Z := fun o : A s × B s => (F s z.1 o.1 o.2 ⟨s, le_rfl⟩, e s o.1)
    have hO : Measurable O := ((hS 0 s z.2).comp measurable_fst).prodMk
      ((measurable_scalarArc 0 s).comp measurable_snd)
    have hZlaw : ((M s z).map O).map Z = P s z := by
      rw [Measure.map_map hZ hO]
      exact hterm s z
    have hm := congrArg Measure.snd hout
    rw [Measure.snd_map_prodMk hO (hT (s + q) z), Measure.snd_compProd,
      hterm (s + q) z] at hm
    rw [show P (s + q) z = ((P q).comap Z hZ) ∘ₘ ((M s z).map O) from hm,
      Measure.bind_apply hHset (Kernel.aemeasurable _), Kernel.comp_apply' _ _ _ hHset,
      ← hZlaw, lintegral_map ((P q).measurable_coe hHset) hZ]
    rfl

end PathLaws.Polymer.OCY
