module

public import GreensCDRP.Frozen.Polymer.IsP2PPolymer
public import GreensCDRP.Bridge.Provider.AffineBridgeRepresentationAux
public import PathLaws.Frozen.Assumptions.BrownianBridgeLaw
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-! Identification of the affine bridge in `lem:BBest` by its Gaussian moments. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory ProbabilityTheory Set PathLaws
open scoped NNReal

private theorem map_eq_of_gaussian_mean_covariance {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] {P : Measure Ω} {X Y : Ω → (ι → ℝ)}
    (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P)
    (hmean : ∀ i, (∫ w, X w i ∂P) = ∫ w, Y w i ∂P)
    (hcov : ∀ i j, cov[fun w => X w i, fun w => X w j; P] =
      cov[fun w => Y w i, fun w => Y w j; P]) :
    P.map X = P.map Y := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).symm
  apply e.toHomeomorph.toMeasurableEquiv.map_measurableEquiv_injective
  change (P.map X).map e = (P.map Y).map e
  rw [AEMeasurable.map_map_of_aemeasurable e.continuous.measurable.aemeasurable hX.aemeasurable,
    AEMeasurable.map_map_of_aemeasurable e.continuous.measurable.aemeasurable hY.aemeasurable]
  have := (hX.map_equiv e).isGaussian_map
  have := (hY.map_equiv e).isGaussian_map
  have := hX.isProbabilityMeasure
  apply IsGaussian.ext
  · rw [integral_map (hX.map_equiv e).aemeasurable aestronglyMeasurable_id,
      integral_map (hY.map_equiv e).aemeasurable aestronglyMeasurable_id]
    apply PiLp.ext
    intro i
    let proj : EuclideanSpace ℝ ι →L[ℝ] ℝ := PiLp.proj 2 (fun _ : ι => ℝ) i
    change proj (∫ w, (e ∘ X) w ∂P) = proj (∫ w, (e ∘ Y) w ∂P)
    rw [← proj.integral_comp_comm (hX.map_equiv e).integrable,
      ← proj.integral_comp_comm (hY.map_equiv e).integrable]
    exact hmean i
  · ext1 u
    ext1 v
    change covarianceBilin (P.map (fun w => WithLp.toLp 2 (X w))) u v =
      covarianceBilin (P.map (fun w => WithLp.toLp 2 (Y w))) u v
    rw [covarianceBilin_apply_pi (X := fun i w => X w i) (fun i => (hX.eval i).memLp_two),
      covarianceBilin_apply_pi (X := fun i w => Y w i) (fun i => (hY.eval i).memLp_two)]
    simp only [hcov]

/-- `lem:BBest (affine representation)`. The supplied Brownian law gives the
heat-product bridge marginals in `eq:p2pdef`. -/
theorem isP2PPolymer_brownianBridgeLaw_zero_inverse_temperature_provider :
    ∀ (W : ProbabilityMeasure C(ℝ≥0, ℝ)),
      IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)) →
      ∀ (s y t x : ℝ) (h : s < t),
        IsP2PPolymer 1 0 s y t x h (brownianBridgeLaw h y x W) := by
  intro W hBM s y t x h k τ hτ h0 hlast
  refine ⟨by simp, by intro w i; simp, ?_⟩
  let σ (i : Fin k) := τ i.succ.castSucc
  -- Compute the Gaussian moments of the affine bridge and of the heat-product law.
  obtain ⟨hBridge, hMeanBridge, hCovBridge⟩ :=
    hasGaussianLaw_brownianBridgePath_eval h y x (W : Measure C(ℝ≥0, ℝ))
      hBM.toIsPreBrownianReal σ
  obtain ⟨X, hLaw, hGaussian, hMean, hCov⟩ :=
    exists_hasGaussianLaw_p2pFiniteDimLaw_one_zero W hBM (fun i => (τ i).1)
      ((Subtype.strictMono_coe _).comp hτ) y x
  have hEval : Measurable (fun z : Path s t => fun i : Fin k => z (σ i)) :=
    Measurable.of_eval fun i => ContinuousMap.measurable_eval (σ i)
  -- Gaussian uniqueness identifies exactly the required interior marginal.
  rw [show (brownianBridgeLaw h y x W : Measure (Path s t)) =
      (W : Measure C(ℝ≥0, ℝ)).map (brownianBridgePath h y x) from rfl,
    Measure.map_map hEval (measurable_brownianBridgePath h y x), ← hLaw.map_eq]
  exact map_eq_of_gaussian_mean_covariance hBridge hGaussian
    (fun i => (hMeanBridge i).2.trans (by simpa only [h0, hlast, σ] using (hMean i).2.symm))
    (fun i j => (hCovBridge i j).trans (by simpa only [h0, hlast, σ] using (hCov i j).symm))

end GreensCDRP

end
