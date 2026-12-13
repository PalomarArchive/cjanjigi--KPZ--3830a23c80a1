module

public import PathLaws.Polymer.OCY.TodaRowLiftTimeDerivative
public import PathLaws.Polymer.OCY.TodaDoobSemigroup
public import PathLaws.Polymer.OCY.TodaRowLiftTransitionSpatialDerivatives

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace PathLaws.Polymer.OCY

/-- Fixed-time continuity for the literal kernel of
`exists_smooth_whittaker_doob_semigroup`, as used in O'Connell `gmy`(1),
Proposition 8.1 and Section 8. -/
theorem toda_doob_feller (N : ℕ) (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (ψ : TodaState N → ℝ) (hψc : Continuous ψ) (hψp : ∀ x, 0 < ψ x)
    (R : ℝ≥0 → TodaState N → InputPaths N → ℝ)
    (K : ℝ≥0 → Kernel (TodaState N) (TodaState N))
    (hR : ∀ t x w, R t x w =
      Real.exp (-(∫ s : ℝ in 0..(t : ℝ), ∑ i : Fin N,
        Real.exp ((x i.succ + w i.succ s.toNNReal) -
          (x i.castSucc + w i.castSucc s.toNNReal)))) *
        ψ (fun i => x i + w i t) / ψ x)
    (hi : ∀ t x, Integrable (R t x) (brownianInputLaw N W))
    (hp : ∀ t x w, 0 ≤ R t x w)
    (hm : ∀ t x, (∫ w, R t x w ∂brownianInputLaw N W) = 1)
    (hK : ∀ t x, K t x = Measure.map (fun w : InputPaths N => fun i => x i + w i t)
      ((brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal (R t x w))))
    (t : ℝ≥0) (f : TodaState N → ℝ) (hf : Continuous f)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) :
    (∀ (q : ℝ≥0) (x : TodaState N) (w : InputPaths N), IntervalIntegrable (fun s : ℝ =>
      ∑ i : Fin N, Real.exp ((x i.succ + w i.succ s.toNNReal) -
        (x i.castSucc + w i.castSucc s.toNNReal))) volume 0 (q : ℝ)) ∧
    (∀ x, Integrable f (K t x)) ∧
      Continuous (fun x => ∫ y, f y ∂K t x) := by
  let E := fun (x : TodaState N) (w : InputPaths N) =>
    (fun i => x i + w i t : TodaState N)
  have hE : Continuous (fun p : TodaState N × InputPaths N => E p.1 p.2) := by
    apply continuous_pi
    intro i
    exact ((continuous_apply i).comp continuous_fst).add
      ((continuous_eval_const t).comp ((continuous_apply i).comp continuous_snd))
  -- The accepted finite-sum factorization gives continuity for each path.
  have hrc (w : InputPaths N) : Continuous (fun x => R t x w) := by
    simp_rw [hR]
    have hk := (contDiff_toda_killing_factor N t w 1).2.continuous
    have he : Continuous (fun x => E x w) := hE.comp (continuous_id.prodMk continuous_const)
    exact (hk.mul (hψc.comp he)).div hψc (fun x => (hψp x).ne')
  -- Apply Scheffé to the normalized densities and the bounded endpoint test.
  have hc := weighted_integral_continuous_of_pointwise (brownianInputLaw N W)
    (fun p : TodaState N × InputPaths N => R t p.1 p.2)
    (fun p => f (E p.1 p.2)) C hrc
    (fun w => hf.comp (hE.comp (continuous_id.prodMk continuous_const)))
    (fun x => (hf.comp (hE.comp (continuous_const.prodMk continuous_id))).measurable.aestronglyMeasurable)
    (hi t) (hp t) (hm t) (fun x w => hC (E x w))
  -- Transfer the expectation through the actual endpoint map and density.
  have heq (x : TodaState N) : (∫ w, R t x w * f (E x w) ∂brownianInputLaw N W) =
      ∫ y, f y ∂K t x := by
    have hEm : Measurable (E x) :=
      (hE.comp (continuous_const.prodMk continuous_id)).measurable
    rw [hK t x, show (fun w : InputPaths N => fun i => x i + w i t) = E x from rfl,
      integral_map_of_stronglyMeasurable hEm hf.measurable.stronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀
        (hi t x).aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with w
    simp only [ENNReal.toReal_ofReal (hp t x w), smul_eq_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro q x w
    exact (contDiff_toda_killing_factor N q w 1).1 x
  · intro x
    have hEm : Measurable (E x) :=
      (hE.comp (continuous_const.prodMk continuous_id)).measurable
    have hweighted : Integrable (fun w => R t x w * f (E x w)) (brownianInputLaw N W) :=
      hc.1 x
    -- Transfer integrability through the density and endpoint pushforward to `K t x`.
    have hden : Integrable (fun w => f (E x w))
        ((brownianInputLaw N W).withDensity (fun w => ENNReal.ofReal (R t x w))) := by
      rw [integrable_withDensity_iff_integrable_smul₀'
        (hi t x).aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      exact hweighted.congr (ae_of_all _ fun w => by
        simp only [ENNReal.toReal_ofReal (hp t x w), smul_eq_mul])
    rw [hK t x, show (fun w : InputPaths N => fun i => x i + w i t) = E x from rfl,
      integrable_map_measure hf.measurable.aestronglyMeasurable hEm.aemeasurable]
    exact hden
  · simpa only [heq] using hc.2

end PathLaws.Polymer.OCY

end
