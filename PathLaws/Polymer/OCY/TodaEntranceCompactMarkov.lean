module

public import PathLaws.Polymer.OCY.TodaDoobCompactMarkov
public import PathLaws.Polymer.OCY.TodaDoobFeller
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal BoundedContinuousFunction ContDiff

namespace PathLaws.Polymer.OCY

/-- O'Connell, Proposition 8.1 and Section 8: the OCY entrance law has the
compact-window Markov property for the same normalized Whittaker kernel at
every positive cutoff and every nonnegative increment. -/
theorem exists_whittaker_ocy_compact_markov (N : ℕ) :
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
            ((brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal
              (Real.exp (-(∫ r : ℝ in 0..(t : ℝ), ∑ i : Fin N,
                Real.exp ((x i.succ + w i.succ r.toNNReal) -
                  (x i.castSucc + w i.castSucc r.toNNReal)))) *
                ψ (fun i => x i + w i t) / ψ x)))) ∧
          ∀ (F : OCYTransform N) (s t : ℝ≥0) (δ : ℝ) (hδ : 0 < δ)
            (hδs : δ ≤ (s : ℝ)),
            let Q := (brownianInputLaw N W).map
              (fun w => ocyCompactPath N (s + t) δ hδ (F.1 w))
            let uT : Icc δ ((s + t : ℝ≥0) : ℝ) :=
              ⟨s + t, hδs.trans (by exact_mod_cast (le_self_add : s ≤ s + t)), le_rfl⟩
            let us : Icc δ (s : ℝ) := ⟨s, hδs, le_rfl⟩
            Q.map (fun p => (todaCompactRestriction N s t δ p,
              todaCompactEval N (s + t) δ uT p)) =
            (Q.map (todaCompactRestriction N s t δ)) ⊗ₘ
              ((K t).comap (todaCompactEval N s δ us)
                (continuous_todaCompactEval N s δ us).measurable) := by
  classical
  obtain ⟨ψ, hs, hψ, hfinite⟩ := exists_whittaker_doob_compact_markov N
  refine ⟨ψ, hs, hψ, ?_⟩
  intro W hW
  obtain ⟨hcert, K, hsem, hK, hmarkov⟩ := hfinite W hW
  refine ⟨hcert, K, hsem, hK, ?_⟩
  intro F s t δ hδ hδs
  let : IsMarkovKernel (K t) := hsem.1 t
  let R := fun (q : ℝ≥0) (x : TodaState N) (w : InputPaths N) =>
    Real.exp (-(∫ r : ℝ in 0..(q : ℝ), ∑ i : Fin N,
      Real.exp ((x i.succ + w i.succ r.toNNReal) -
        (x i.castSucc + w i.castSucc r.toNNReal)))) *
      ψ (fun i => x i + w i q) / ψ x
  let us : Icc δ (s : ℝ) := ⟨s, hδs, le_rfl⟩
  let us' : Icc δ ((s + t : ℝ≥0) : ℝ) :=
    ⟨s, hδs, by exact_mod_cast (le_self_add : s ≤ s + t)⟩
  let uT : Icc δ ((s + t : ℝ≥0) : ℝ) :=
    ⟨s + t, hδs.trans (by exact_mod_cast (le_self_add : s ≤ s + t)), le_rfl⟩
  let A := todaCompactRestriction N s t δ
  let E := todaCompactEval N s δ us
  let B := todaCompactEval N (s + t) δ uT
  have hA : Continuous A := continuous_todaCompactRestriction N s t δ
  have hE : Continuous E := continuous_todaCompactEval N s δ us
  have hB : Continuous B := continuous_todaCompactEval N (s + t) δ uT
  have hread (p : C(Icc δ ((s + t : ℝ≥0) : ℝ), Fin (N + 1) → ℝ)) :
      E (A p) = todaCompactEval N (s + t) δ us' p := by
    rfl
  -- Take the weak limit of the actual finite-start laws for this witness.
  obtain ⟨_, P, Q, hP, hQ, hlim⟩ :=
    whittaker_doob_compact_weak_tendsto_ocy N (s + t) δ hδ W hW ψ hψ F
  have htest (g : _ →ᵇ ℝ) (f : TodaState N →ᵇ ℝ) :
      (∫ p, g (A p) * f (B p) ∂(Q : Measure _)) =
        ∫ p, g (A p) * (∫ y, f y ∂K t (E (A p))) ∂(Q : Measure _) := by
    -- The Feller theorem makes the kernel average a bounded continuous test.
    have hc : Continuous (fun x => ∫ y, f y ∂K t x) :=
      (toda_doob_feller N W ψ hs.continuous (fun x => (hψ x).2.1) R K
        (fun _ _ _ => rfl) (fun q x => (hcert x q).2.2.1)
        (fun q x w => (hcert x q).2.1 w |>.le)
        (fun q x => (hcert x q).2.2.2) hK t f f.continuous ‖f‖
        (fun x => f.norm_coe_le_norm x)).2.2
    let D : TodaState N →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => ∫ y, f y ∂K t x) hc ‖f‖ (fun _ => f.norm_integral_le_norm _)
    let G := g.compContinuous ⟨A, hA⟩
    let H := f.compContinuous ⟨B, hB⟩
    let J := D.compContinuous ⟨E ∘ A, hE.comp hA⟩
    have hl := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (G * H)).continuousAt.tendsto.comp hlim
    have hr := (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (G * J)).continuousAt.tendsto.comp hlim
    have heq : ∀ n, (∫ p, (G * H) p ∂(P n : Measure _)) =
        ∫ p, (G * J) p ∂(P n : Measure _) := by
      intro n
      have h := (hmarkov (entranceRow N (n : ℝ)) s t δ hδ hδs g f).2.2.2
      rw [hP n]
      simpa only [G, H, J, D, BoundedContinuousFunction.coe_mul,
        BoundedContinuousFunction.coe_compContinuous, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
        ContinuousMap.coe_mk, Function.comp_apply, Pi.mul_apply, hread] using h
    have hfun : (fun n => ∫ p, (G * H) p ∂(P n : Measure _)) =
        (fun n => ∫ p, (G * J) p ∂(P n : Measure _)) := funext heq
    -- The two bounded continuous test integrals agree at every finite start and converge under the same weak limit.
    have hlimit := tendsto_nhds_unique hl (by simpa only [Function.comp_def, hfun] using hr)
    simpa only [G, H, J, D, BoundedContinuousFunction.coe_mul,
      BoundedContinuousFunction.coe_compContinuous, BoundedContinuousFunction.coe_ofNormedAddCommGroup,
      ContinuousMap.coe_mk, Function.comp_apply, Pi.mul_apply] using hlimit
  -- Product tests determine the joint law; disintegrate the kernel product.
  have hpair : Continuous (fun p => (A p, B p)) := hA.prodMk hB
  let μ := (Q : Measure _).map A
  let L := (K t).comap E hE.measurable
  let : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hA.measurable.aemeasurable).2 inferInstance
  let : IsMarkovKernel L := inferInstance
  have hprob : IsProbabilityMeasure ((Q : Measure _).map (fun p => (A p, B p))) :=
    (Measure.isProbabilityMeasure_map_iff hpair.measurable.aemeasurable).2 inferInstance
  let : IsProbabilityMeasure ((Q : Measure _).map (fun p => (A p, B p))) := hprob
  have hjoint : (Q : Measure _).map (fun p => (A p, B p)) = μ ⊗ₘ L := by
    apply Measure.ext_of_integral_mul_boundedContinuousFunction
    intro g f
    let H := g.compContinuous ⟨Prod.fst, continuous_fst⟩ *
      f.compContinuous ⟨Prod.snd, continuous_snd⟩
    change (∫ p, H p ∂(Q : Measure _).map (fun p => (A p, B p))) =
      ∫ p, H p ∂μ ⊗ₘ L
    rw [integral_map hpair.measurable.aemeasurable H.continuous.aestronglyMeasurable,
      Measure.integral_compProd (H.integrable (μ := μ ⊗ₘ L))]
    simp only [H, BoundedContinuousFunction.coe_mul, BoundedContinuousFunction.coe_compContinuous,
      ContinuousMap.coe_mk, Function.comp_apply, Pi.mul_apply, L, Kernel.comap_apply, integral_const_mul]
    rw [integral_map hA.measurable.aemeasurable]
    · exact htest g f
    · exact (g.continuous.measurable.stronglyMeasurable.mul
        ((f.continuous.measurable.stronglyMeasurable.comp_measurable
          (measurable_snd : Measurable (Prod.snd : TodaState N × TodaState N → TodaState N))).integral_kernel_prod_right'.comp_measurable hE.measurable)).aestronglyMeasurable
  simpa only [hQ, μ, L, A, B, E, us, uT] using hjoint

end PathLaws.Polymer.OCY

end
