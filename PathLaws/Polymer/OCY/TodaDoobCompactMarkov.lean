module

public import PathLaws.Polymer.OCY.TodaEntranceCompactWeakLimit
public import PathLaws.Polymer.OCY.TodaDoobPathRestart
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd

@[expose] public section

/-! # Compact path readouts for the Toda Doob law

These readouts are used in the fixed-horizon restart in O'Connell, Section 8.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff

namespace PathLaws.Polymer.OCY

private theorem continuous_entrance_compact_path (N : ℕ) (T : ℝ≥0) (δ : ℝ) :
    Continuous (entranceCompactPath N T δ) := by
  -- Evaluate the compact arc jointly at the clamped time and coordinate.
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  exact (PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) i).comp
    (continuous_eval.comp (continuous_fst.prodMk
      ((RowLiftAux.rowClamp T).continuous.comp (continuous_subtype_val.comp continuous_snd))))

private def restartArc (N : ℕ) (s t : ℝ≥0) (x : TodaState N) (w : InputPaths N) :
    C(Iic t, EuclideanSpace ℝ (Fin (N + 1))) :=
  ⟨fun u => WithLp.toLp 2 (fun i => x i + w i (s + u.1)),
    (PiLp.continuous_toLp 2 (fun _ : Fin (N + 1) => ℝ)).comp
      (continuous_pi fun i => continuous_const.add
        ((w i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩

/-- Restrict a compact path to its initial time window, as in the path restart
`exists_smooth_whittaker_doob_path_restart` and O'Connell, Section 8. -/
def todaCompactRestriction (N : ℕ) (s t : ℝ≥0) (δ : ℝ) :
    C(Icc δ ((s + t : ℝ≥0) : ℝ), Fin (N + 1) → ℝ) →
      C(Icc δ (s : ℝ), Fin (N + 1) → ℝ) :=
  fun p => p.comp ⟨fun u => ⟨u.1, u.2.1, le_trans u.2.2 (by exact_mod_cast le_self_add)⟩,
    continuous_subtype_val.subtype_mk _⟩

/-- The compact restriction in the O'Connell Section 8 application of
`exists_smooth_whittaker_doob_path_restart` is continuous. -/
theorem continuous_todaCompactRestriction (N : ℕ) (s t : ℝ≥0) (δ : ℝ) :
    Continuous (todaCompactRestriction N s t δ) := by
  -- Precomposition by the inclusion of the shorter window is continuous.
  exact ContinuousMap.continuous_precomp _

/-- Read a state from the compact path in the O'Connell Section 8 application
of `exists_smooth_whittaker_doob_path_restart`. -/
def todaCompactEval (N : ℕ) (T : ℝ≥0) (δ : ℝ) (u : Icc δ (T : ℝ)) :
    C(Icc δ (T : ℝ), Fin (N + 1) → ℝ) → TodaState N :=
  fun p => p u

/-- The compact state readout used with
`exists_smooth_whittaker_doob_path_restart` is continuous. -/
theorem continuous_todaCompactEval (N : ℕ) (T : ℝ≥0) (δ : ℝ)
    (u : Icc δ (T : ℝ)) : Continuous (todaCompactEval N T δ u) := by
  -- Evaluation at a fixed time is continuous in the compact-open topology.
  exact continuous_eval_const u

-- The restriction of the full Brownian arc is the restart prefix.
private theorem restart_prefix_readout (N : ℕ) (s t : ℝ≥0) (δ : ℝ)
    (hδ : 0 < δ) (x : TodaState N) (w : InputPaths N) :
    todaCompactRestriction N s t δ
        (entranceCompactPath N (s + t) δ (restartArc N 0 (s + t) x w)) =
      entranceCompactPath N s δ (restartArc N 0 s x w) := by
  apply ContinuousMap.ext
  intro u
  funext i
  have h₁ : (RowLiftAux.rowClamp (s + t) u.1).1 =
      (RowLiftAux.rowClamp s u.1).1 := by
    apply NNReal.eq
    exact (rowClamp_elapsed _ _ (le_trans hδ.le u.2.1)
      (le_trans u.2.2 (by exact_mod_cast (le_self_add : s ≤ s + t)))).trans
        (rowClamp_elapsed _ _ (le_trans hδ.le u.2.1) u.2.2).symm
  change x i + w i (0 + (RowLiftAux.rowClamp (s + t) u.1).1) =
    x i + w i (0 + (RowLiftAux.rowClamp s u.1).1)
  rw [h₁]

-- At a supported time, clamping the full arc preserves that time.
private theorem restart_time_readout (N : ℕ) (T : ℝ≥0) (δ : ℝ)
    (hδ : 0 < δ) (x : TodaState N) (w : InputPaths N)
    (u : Icc δ (T : ℝ)) :
    todaCompactEval N T δ u (entranceCompactPath N T δ (restartArc N 0 T x w)) =
      fun i => x i + w i ⟨u.1, le_trans hδ.le u.2.1⟩ := by
  funext i
  have hu : (RowLiftAux.rowClamp T u.1).1 = ⟨u.1, le_trans hδ.le u.2.1⟩ := by
    apply NNReal.eq
    exact rowClamp_elapsed T u.1 (le_trans hδ.le u.2.1) u.2.2
  change x i + w i (0 + (RowLiftAux.rowClamp T u.1).1) = _
  rw [zero_add, hu]

/-- The finite-start compact Doob paths satisfy the fixed-time Markov test
identity with the kernel of `exists_smooth_whittaker_doob_path_restart`, as
used in O'Connell, Proposition 8.1 and Section 8. -/
theorem exists_whittaker_doob_compact_markov (N : ℕ) :
    ∃ ψ : TodaState N → ℝ, ContDiff ℝ ∞ ψ ∧ (∀ x, whittaker_value N x (ψ x)) ∧
      ∀ W : ProbabilityMeasure C(ℝ≥0, ℝ),
        IsBrownianReal (fun u w => w u) W.toMeasure →
        let R := fun (t : ℝ≥0) (x : TodaState N) (w : InputPaths N) =>
          Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin N,
            Real.exp ((x i.succ + w i.succ r.toNNReal) -
              (x i.castSucc + w i.castSucc r.toNNReal)))) *
                ψ (fun i => x i + w i t) / ψ x
        (∀ (x : TodaState N) (t : ℝ≥0),
          (∀ w : InputPaths N,
            Integrable (fun u : Iic t => ∑ i : Fin N,
              Real.exp ((x i.succ + w i.succ u.1) -
                (x i.castSucc + w i.castSucc u.1))) (occupationTimeMeasure t) ∧
            IntervalIntegrable (fun r : ℝ => ∑ i : Fin N,
              Real.exp ((x i.succ + w i.succ r.toNNReal) -
                (x i.castSucc + w i.castSucc r.toNNReal))) volume 0 (t : ℝ)) ∧
          (∀ w, 0 < R t x w) ∧ Integrable (R t x) (brownianInputLaw N W) ∧
          (∫ w, R t x w ∂brownianInputLaw N W) = 1) ∧
        ∃ K : ℝ≥0 → Kernel (TodaState N) (TodaState N),
          is_conservative_transition_semigroup N K ∧
          (∀ t x, K t x = Measure.map (fun w : InputPaths N => fun i => x i + w i t)
            ((brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal (R t x w)))) ∧
          ∀ (x : TodaState N) (s t : ℝ≥0) (δ : ℝ) (_hδ : 0 < δ)
            (hδs : δ ≤ (s : ℝ))
            (g : C(Icc δ (s : ℝ), Fin (N + 1) → ℝ) →ᵇ ℝ)
            (f : TodaState N →ᵇ ℝ),
            let Q := ((brownianInputLaw N W).withDensity
              (fun w => ENNReal.ofReal (R (s + t) x w))).map
                (fun w => entranceCompactPath N (s + t) δ
                  (⟨fun u => WithLp.toLp 2 (fun i : Fin (N + 1) => x i + w i (0 + u.1)),
                    (PiLp.continuous_toLp 2 (fun _ : Fin (N + 1) => ℝ)).comp
                      (continuous_pi fun i => continuous_const.add
                        ((w i).continuous.comp (continuous_const.add continuous_subtype_val)))⟩))
            let us : Icc δ ((s + t : ℝ≥0) : ℝ) :=
              ⟨s, hδs, by exact_mod_cast (le_self_add : s ≤ s + t)⟩
            let uT : Icc δ ((s + t : ℝ≥0) : ℝ) :=
              ⟨s + t, hδs.trans (by exact_mod_cast (le_self_add : s ≤ s + t)), le_rfl⟩
            (∀ y, Integrable f (K t y)) ∧
            Integrable (fun p => g (todaCompactRestriction N s t δ p) *
              f (todaCompactEval N (s + t) δ uT p)) Q ∧
            Integrable (fun p => g (todaCompactRestriction N s t δ p) *
              (∫ y, f y ∂K t (todaCompactEval N (s + t) δ us p))) Q ∧
            (∫ p, g (todaCompactRestriction N s t δ p) *
              f (todaCompactEval N (s + t) δ uT p) ∂Q) =
            ∫ p, g (todaCompactRestriction N s t δ p) *
              (∫ y, f y ∂K t (todaCompactEval N (s + t) δ us p)) ∂Q := by
  classical
  obtain ⟨ψ, hs, hψ, hr⟩ := exists_smooth_whittaker_doob_path_restart N
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW
  obtain ⟨hcert, K, hsem, hK, L, _, _, hend, hrestart⟩ := hr W hW
  refine ⟨hcert, K, hsem, hK, ?_⟩
  intro x s t δ hδ hδs g f
  let R := fun (q : ℝ≥0) (y : TodaState N) (w : InputPaths N) =>
    Real.exp (-(∫ r : ℝ in 0..(q : ℝ), ∑ i : Fin N,
      Real.exp ((y i.succ + w i.succ r.toNNReal) -
        (y i.castSucc + w i.castSucc r.toNNReal)))) *
          ψ (fun i => y i + w i q) / ψ y
  let Q := fun q y => (brownianInputLaw N W).withDensity
    (fun w => ENNReal.ofReal (R q y w))
  let U := restartArc N 0 s x
  let V := restartArc N s t x
  let e := fun (q : ℝ≥0) (p : C(Iic q, EuclideanSpace ℝ (Fin (N + 1)))) =>
    (fun i => p ⟨q, le_rfl⟩ i : TodaState N)
  obtain ⟨hQ, C, hC, hCL, hjoint, hprefix, _⟩ := hrestart x s t
  let : IsProbabilityMeasure (Q (s + t) x) := hQ
  let : IsMarkovKernel C := hC
  let : IsMarkovKernel (K t) := hsem.1 t
  have hU : Measurable U := by
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    apply (WithLp.measurable_toLp 2 (Fin (N + 1) → ℝ)).comp
    exact Measurable.of_eval fun i => measurable_const.add
      ((ContinuousMap.measurable_eval (0 + u.1)).comp (measurable_pi_apply i))
  have hV : Measurable V := by
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    apply (WithLp.measurable_toLp 2 (Fin (N + 1) → ℝ)).comp
    exact Measurable.of_eval fun i => measurable_const.add
      ((ContinuousMap.measurable_eval (s + u.1)).comp (measurable_pi_apply i))
  have he (q : ℝ≥0) : Continuous (e q) :=
    continuous_pi fun i => (PiLp.continuous_apply 2 (fun _ : Fin (N + 1) => ℝ) i).comp
      (continuous_eval_const (⟨q, le_rfl⟩ : Iic q))
  let G := g.compContinuous ⟨entranceCompactPath N s δ, continuous_entrance_compact_path N s δ⟩
  let F := f.compContinuous ⟨e t, he t⟩
  -- Use prefix consistency to put the joint law over the full-horizon measure.
  rw [← hprefix] at hjoint
  let : IsProbabilityMeasure ((Q (s + t) x).map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
  -- The accepted pair-test theorem supplies integrability certificates and Fubini.
  let A := C(Iic s, EuclideanSpace ℝ (Fin (N + 1)))
  let B := C(Iic t, EuclideanSpace ℝ (Fin (N + 1)))
  let H : (A × B) →ᵇ ℝ :=
    G.compContinuous (⟨(Prod.fst : A × B → A), continuous_fst⟩ : ContinuousMap (A × B) A) *
      F.compContinuous (⟨(Prod.snd : A × B → B), continuous_snd⟩ : ContinuousMap (A × B) B)
  have hHm : Measurable (H : _ → ℝ) := H.continuous.measurable
  have hHbound (p : _ × _) : ‖(H : _ → ℝ) p‖ ≤ ‖G‖ * ‖F‖ := by
    change ‖G p.1 * F p.2‖ ≤ ‖G‖ * ‖F‖
    rw [norm_mul]
    exact mul_le_mul (G.norm_coe_le_norm _) (F.norm_coe_le_norm _)
      (norm_nonneg _) (norm_nonneg _)
  have hpair := localized_step_pair_test (Q (s + t) x) ((Q (s + t) x).map U)
    C U V hU hV hjoint (H : _ → ℝ) hHm (‖G‖ * ‖F‖) hHbound
  have hD : StronglyMeasurable (fun a => ∫ v, F v ∂C a) := by
    exact (F.continuous.measurable.stronglyMeasurable.comp_measurable
      (measurable_snd : Measurable
        (Prod.snd : A × B → _))).integral_kernel_prod_right'
  have htest : (∫ z, G (U z) * F (V z) ∂Q (s + t) x) =
      ∫ z, G (U z) * (∫ v, F v ∂C (U z)) ∂Q (s + t) x := by
    calc
      _ = ∫ a, ∫ v, (H : _ → ℝ) (a, v) ∂C a ∂(Q (s + t) x).map U := hpair.2.2.2
      _ = ∫ a, G a * (∫ v, F v ∂C a) ∂(Q (s + t) x).map U := by
        apply integral_congr_ae
        filter_upwards [] with a
        change (∫ v, G a * F v ∂C a) = G a * ∫ v, F v ∂C a
        exact integral_const_mul (G a) F
      _ = ∫ z, G (U z) * (∫ v, F v ∂C (U z)) ∂Q (s + t) x := by
        exact integral_map hU.aemeasurable
          ((G.continuous.measurable.stronglyMeasurable.mul hD).aestronglyMeasurable)
  -- Push the suffix endpoint law forward to the same semigroup kernel.
  have hinner (p : C(Iic s, EuclideanSpace ℝ (Fin (N + 1)))) :
      (∫ v, F v ∂C p) = ∫ y, f y ∂K t (e s p) := by
    rw [hCL p, ← hend t (e s p), integral_map (he t).measurable.aemeasurable
      f.continuous.measurable.aestronglyMeasurable]
    rfl
  let us : Icc δ ((s + t : ℝ≥0) : ℝ) :=
    ⟨s, hδs, by exact_mod_cast (le_self_add : s ≤ s + t)⟩
  let uT : Icc δ ((s + t : ℝ≥0) : ℝ) :=
    ⟨s + t, hδs.trans (by exact_mod_cast (le_self_add : s ≤ s + t)), le_rfl⟩
  let P := fun w => entranceCompactPath N (s + t) δ (restartArc N 0 (s + t) x w)
  have hA : Measurable (restartArc N 0 (s + t) x) := by
    apply ContinuousMap.measurable_iff_eval.2
    intro u
    apply (WithLp.measurable_toLp 2 (Fin (N + 1) → ℝ)).comp
    exact Measurable.of_eval fun i => measurable_const.add
      ((ContinuousMap.measurable_eval (0 + u.1)).comp (measurable_pi_apply i))
  have hP : Measurable P := (measurable_entranceCompactPath N (s + t) δ).comp hA
  let M := (Q (s + t) x).map P
  have hM : IsProbabilityMeasure M := (Measure.isProbabilityMeasure_map_iff hP.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure M := hM
  let B := fun y => ∫ z, f z ∂K t y
  have hB : StronglyMeasurable B := by
    exact (f.continuous.measurable.stronglyMeasurable.comp_measurable
      (measurable_snd : Measurable (Prod.snd : TodaState N × TodaState N → TodaState N))).integral_kernel_prod_right'
  let a := fun p => g (todaCompactRestriction N s t δ p)
  let b := fun p => f (todaCompactEval N (s + t) δ uT p)
  let c := fun p => B (todaCompactEval N (s + t) δ us p)
  -- Both compact tests are bounded and therefore integrable under the probability law.
  have ha : Measurable a := g.continuous.measurable.comp
    (continuous_todaCompactRestriction N s t δ).measurable
  have hb : Measurable b := f.continuous.measurable.comp
    (continuous_todaCompactEval N (s + t) δ uT).measurable
  have hc : StronglyMeasurable c := hB.comp_measurable
    (continuous_todaCompactEval N (s + t) δ us).measurable
  have hi1 : Integrable (fun p => a p * b p) M := by
    apply Integrable.mono' (integrable_const (‖g‖ * ‖f‖)) (ha.mul hb).aestronglyMeasurable
    filter_upwards [] with p
    change ‖a p * b p‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (g.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  have hi2 : Integrable (fun p => a p * c p) M := by
    apply Integrable.mono' (integrable_const (‖g‖ * ‖f‖))
      (ha.stronglyMeasurable.mul hc).aestronglyMeasurable
    filter_upwards [] with p
    change ‖a p * c p‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (g.norm_coe_le_norm _) (f.norm_integral_le_norm _) (norm_nonneg _) (norm_nonneg _)
  have hleft (w : InputPaths N) : a (P w) * b (P w) = G (U w) * F (V w) := by
    -- The full path restricts to the prefix and ends at the suffix endpoint.
    dsimp only [a, b, P, G, F, BoundedContinuousFunction.coe_compContinuous, Function.comp_apply]
    rw [restart_prefix_readout N s t δ hδ x w,
      restart_time_readout N (s + t) δ hδ x w uT]
    simp only [U, V, e, restartArc, ContinuousMap.coe_mk, WithLp.ofLp_toLp, zero_add]
    have ht : (⟨uT.1, le_trans hδ.le uT.2.1⟩ : ℝ≥0) = s + t := by
      apply NNReal.eq
      rfl
    rw [ht]
  have hright (w : InputPaths N) : a (P w) * c (P w) =
      G (U w) * (∫ v, F v ∂C (U w)) := by
    -- The time-s readout is the endpoint of the restart prefix.
    rw [hinner]
    dsimp only [a, c, B, P, G, BoundedContinuousFunction.coe_compContinuous, Function.comp_apply]
    rw [restart_prefix_readout N s t δ hδ x w,
      restart_time_readout N (s + t) δ hδ x w us]
    simp only [U, e, restartArc, ContinuousMap.coe_mk, WithLp.ofLp_toLp, zero_add]
    have ht : (⟨us.1, le_trans hδ.le us.2.1⟩ : ℝ≥0) = s := by
      apply NNReal.eq
      rfl
    rw [ht]
  change (∀ y, Integrable f (K t y)) ∧ Integrable (fun p => a p * b p) M ∧
    Integrable (fun p => a p * c p) M ∧
    (∫ p, a p * b p ∂M) = ∫ p, a p * c p ∂M
  refine ⟨fun y => f.integrable (μ := K t y), hi1, hi2, ?_⟩
  -- Map both bounded tests back to the Brownian input and apply restart.
  change (∫ p, a p * b p ∂(Q (s + t) x).map P) =
    ∫ p, a p * c p ∂(Q (s + t) x).map P
  have hm1 := integral_map (μ := Q (s + t) x) (f := fun p => a p * b p)
    hP.aemeasurable (ha.mul hb).aestronglyMeasurable
  have hm2 := integral_map (μ := Q (s + t) x) (f := fun p => a p * c p)
    hP.aemeasurable (ha.stronglyMeasurable.mul hc).aestronglyMeasurable
  rw [hm1, hm2]
  simp_rw [hleft, hright]
  exact htest

end PathLaws.Polymer.OCY

end
