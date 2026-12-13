module
public import GaussianAnalysis.WhiteNoise.Defs
public import GaussianAnalysis.MultipleIntegral.Defs
import Mathlib.MeasureTheory.Function.LpSpace.CompleteOfCompleteLp
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Pullback of white noise and multiple Wiener integrals

A measure-scaling equivalence induces compatible isometries on the noise and each
multiple-integral space. These transport identities support `lem:cov`.
-/

public section
namespace GaussianAnalysis
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

/-- A measurable map that scales a measure by `w⁻²` gives, after multiplication by `w`, a linear
isometry of `L²` by composition. -/
private theorem exists_scaled_pullback {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (G : X → X) (hGm : Measurable G) (w : ℝ) (hw : 0 < w)
    (hG : ν.map G = ENNReal.ofReal ((w ^ 2)⁻¹) • ν) :
    ∃ S : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 ν,
      ∀ f, (S f : X → ℝ) =ᵐ[ν] fun q => w * (f : X → ℝ) (G q) := by
  have hc : ENNReal.ofReal ((w ^ 2)⁻¹) ≠ ∞ := ENNReal.ofReal_ne_top
  have hmp : MeasurePreserving G ν (ENNReal.ofReal ((w ^ 2)⁻¹) • ν) := ⟨hGm, hG⟩
  have hq : Measure.QuasiMeasurePreserving G ν ν :=
    ⟨hGm, by rw [hG]; exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩
  have hmem : ∀ f : Lp ℝ 2 ν, MemLp (fun q => w * (f : X → ℝ) (G q)) 2 ν := fun f =>
    (((Lp.memLp f).smul_measure hc).comp_measurePreserving hmp).const_mul w
  let S : Lp ℝ 2 ν →ₗ[ℝ] Lp ℝ 2 ν :=
    { toFun := fun f => (hmem f).toLp _
      map_add' := by
        intro f g
        apply Lp.ext
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _),
          hq.ae_eq_comp (Lp.coeFn_add f g)] with q h1 h2 h3 h4 h5
        simp only [Function.comp_apply, Pi.add_apply] at h4 h5
        rw [h4, h1, h2, h3, h5, mul_add]
      map_smul' := by
        intro a f
        apply Lp.ext
        filter_upwards [(hmem (a • f)).coeFn_toLp, (hmem f).coeFn_toLp,
          Lp.coeFn_smul a ((hmem f).toLp _), hq.ae_eq_comp (Lp.coeFn_smul a f)] with q h1 h2 h3 h4
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at h3 h4 ⊢
        rw [h3, h1, h2, h4]
        ring }
  refine ⟨{ toLinearMap := S, norm_map' := ?_ }, fun f => (hmem f).coeFn_toLp⟩
  intro f
  change ‖(hmem f).toLp _‖ = ‖f‖
  rw [Lp.norm_toLp, Lp.norm_def]
  congr 1
  have hfm : AEStronglyMeasurable (f : X → ℝ) ν := Lp.aestronglyMeasurable f
  change eLpNorm (w • ((f : X → ℝ) ∘ G)) 2 ν = _
  rw [eLpNorm_const_smul, eLpNorm_comp_measurePreserving (hfm.smul_measure _) hmp,
    eLpNorm_smul_measure_of_ne_top (by norm_num) _ _ hfm, smul_eq_mul, ← mul_assoc,
    Real.enorm_eq_ofReal hw.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul hw.le]
  have : w * ((w ^ 2)⁻¹) ^ (1 / (2 : ℝ≥0∞)).toReal = 1 := by
    have h2 : (1 / (2 : ℝ≥0∞)).toReal = (2 : ℝ)⁻¹ := by norm_num
    rw [h2, ← inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.2 hw.le)]
    norm_num [hw.ne']
  rw [this, ENNReal.ofReal_one, one_mul]

/-- The power of a scalar multiple of a σ-finite measure. -/
private theorem pi_smul_const {T : Type*} [MeasurableSpace T] (μ : Measure T) (c : ℝ≥0∞)
    [SigmaFinite μ] [SigmaFinite (c • μ)] (k : ℕ) :
    Measure.pi (fun _ : Fin k => c • μ) = c ^ k • Measure.pi (fun _ : Fin k => μ) := by
  refine Measure.pi_eq fun s _ => ?_
  rw [Measure.smul_apply, Measure.pi_pi, smul_eq_mul]
  simp only [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- A measure-scaling equivalence induces compatible isometries on the noise and each
multiple-integral space. These transport identities support `lem:cov`. Source: `lem:cov`. -/
theorem exists_whiteNoise_offDiagonalMultipleWienerIntegral_pullback {T Ω : Type*}
    [MeasurableSpace T] [MeasurableSpace Ω] (μ : Measure T) [SigmaFinite μ]
    (P : Measure Ω) (W : Lp ℝ 2 μ → Ω → ℝ) (hW : IsWhiteNoise μ P W)
    (F : T ≃ᵐ T) (d : ℝ) (hd : 0 < d)
    (hF : μ.map F = ENNReal.ofReal (d⁻¹) • μ) :
    ∃ (S : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ)
      (U : (k : ℕ) → Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →ₗᵢ[ℝ]
        Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ))),
      (∀ f, (S f : T → ℝ) =ᵐ[μ] fun q => Real.sqrt d * (f : T → ℝ) (F q)) ∧
      (∀ k g, (U k g : (Fin k → T) → ℝ) =ᵐ[Measure.pi (fun _ : Fin k => μ)]
        fun q => (Real.sqrt d) ^ k * (g : (Fin k → T) → ℝ) (fun i => F (q i))) ∧
      IsWhiteNoise μ P (fun f => W (S f)) ∧
      ∀ (k : ℕ) (I : Lp ℝ 2 (Measure.pi (fun _ : Fin k => μ)) →L[ℝ] Lp ℝ 2 P),
        IsOffDiagonalMultipleWienerIntegral μ P W k I →
        IsOffDiagonalMultipleWienerIntegral μ P (fun f => W (S f)) k
          (I.comp (U k).toContinuousLinearMap) := by
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  have hsq : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  have := F.sigmaFinite_map (μ := μ)
  have : SigmaFinite (ENNReal.ofReal (d⁻¹) • μ) := hF ▸ this
  -- the map on `L²(μ)`
  have hF1 : μ.map F = ENNReal.ofReal ((Real.sqrt d ^ 2)⁻¹) • μ := by rw [hsq]; exact hF
  obtain ⟨S, hS⟩ := exists_scaled_pullback μ F F.measurable (Real.sqrt d) hsd hF1
  -- the maps on `L²(μ^k)`
  have hGm : ∀ k, Measurable (fun (q : Fin k → T) (i : Fin k) => F (q i)) := fun k =>
    measurable_pi_iff.2 fun i => F.measurable.comp (measurable_pi_apply i)
  have hFk : ∀ k, (Measure.pi fun _ : Fin k => μ).map (fun q i => F (q i)) =
      ENNReal.ofReal (((Real.sqrt d ^ k) ^ 2)⁻¹) • Measure.pi fun _ : Fin k => μ := by
    intro k
    rw [Measure.pi_map_pi (fun _ => F.measurable.aemeasurable), hF, pi_smul_const,
      ← ENNReal.ofReal_pow (inv_nonneg.2 hd.le), ← pow_mul, mul_comm, pow_mul, hsq, inv_pow]
  choose U hU using fun k => exists_scaled_pullback (Measure.pi fun _ : Fin k => μ)
    (fun q i => F (q i)) (hGm k) (Real.sqrt d ^ k) (pow_pos hsd k) (hFk k)
  refine ⟨S, U, hS, hU, ?_, ?_⟩
  · -- the pulled-back noise
    refine ⟨fun f => hW.1 (S f), hW.2.1.comp_right S, fun f => hW.2.2.1 (S f), ?_, ?_⟩
    · intro a b f g
      change ∀ᵐ ω ∂P, W (S (a • f + b • g)) ω = a * W (S f) ω + b * W (S g) ω
      rw [map_add, map_smul, map_smul]
      exact hW.2.2.2.1 a b (S f) (S g)
    · intro f g
      refine ⟨(hW.2.2.2.2 (S f) (S g)).1, ?_⟩
      rw [(hW.2.2.2.2 (S f) (S g)).2, LinearIsometry.inner_map_map]
  · -- the pulled-back off-diagonal rule
    intro k I hIk A hA hAf hAp hd'
    have hB : ∀ i, MeasurableSet (F ⁻¹' A i) := fun i => F.measurable (hA i)
    have hBf : ∀ i, μ (F ⁻¹' A i) ≠ ∞ := by
      intro i
      rw [← Measure.map_apply F.measurable (hA i), hF, Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hAf i)
    have hBp : (Measure.pi (fun _ : Fin k => μ)) (Set.univ.pi fun i => F ⁻¹' A i) ≠ ∞ := by
      rw [Measure.pi_pi]
      exact ENNReal.prod_ne_top fun i _ => hBf i
    have hBd : Pairwise (Function.onFun Disjoint fun i => F ⁻¹' A i) :=
      fun i j hij => (hd' hij).preimage F
    have hqk : Measure.QuasiMeasurePreserving (fun (q : Fin k → T) (i : Fin k) => F (q i))
        (Measure.pi fun _ : Fin k => μ) (Measure.pi fun _ : Fin k => μ) :=
      ⟨hGm k, by rw [hFk k]; exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩
    have hq1 : Measure.QuasiMeasurePreserving F μ μ :=
      ⟨F.measurable, by rw [hF]; exact Measure.AbsolutelyContinuous.rfl.smul_left _⟩
    have hUA : U k (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)) =
        (Real.sqrt d ^ k) • indicatorConstLp 2 (MeasurableSet.univ_pi hB) hBp (1 : ℝ) := by
      apply Lp.ext
      filter_upwards [hU k (indicatorConstLp 2 (MeasurableSet.univ_pi hA) hAp (1 : ℝ)),
        hqk.ae_eq_comp (indicatorConstLp_coeFn (hs := MeasurableSet.univ_pi hA) (hμs := hAp)
          (c := (1 : ℝ))),
        Lp.coeFn_smul (Real.sqrt d ^ k)
          (indicatorConstLp 2 (MeasurableSet.univ_pi hB) hBp (1 : ℝ)),
        indicatorConstLp_coeFn (hs := MeasurableSet.univ_pi hB) (hμs := hBp)
          (c := (1 : ℝ))] with q h1 h2 h3 h4
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h2 h3
      rw [h1, h2, h3, h4]
      rfl
    have hSA : ∀ i, S (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)) =
        Real.sqrt d • indicatorConstLp 2 (hB i) (hBf i) (1 : ℝ) := by
      intro i
      apply Lp.ext
      filter_upwards [hS (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ)),
        hq1.ae_eq_comp (indicatorConstLp_coeFn (hs := hA i) (hμs := hAf i) (c := (1 : ℝ))),
        Lp.coeFn_smul (Real.sqrt d) (indicatorConstLp 2 (hB i) (hBf i) (1 : ℝ)),
        indicatorConstLp_coeFn (hs := hB i) (hμs := hBf i) (c := (1 : ℝ))] with q h1 h2 h3 h4
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h2 h3
      rw [h1, h2, h3, h4]
      rfl
    have hWS : ∀ᵐ ω ∂P, ∀ i, W (S (indicatorConstLp 2 (hA i) (hAf i) (1 : ℝ))) ω =
        Real.sqrt d * W (indicatorConstLp 2 (hB i) (hBf i) (1 : ℝ)) ω := by
      rw [eventually_all]
      intro i
      filter_upwards [hW.2.2.2.1 (Real.sqrt d) 0 (indicatorConstLp 2 (hB i) (hBf i) (1 : ℝ))
        (indicatorConstLp 2 (hB i) (hBf i) (1 : ℝ))] with ω h
      rw [hSA i]
      simpa using h
    rw [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hUA, map_smul]
    filter_upwards [Lp.coeFn_smul (Real.sqrt d ^ k)
        (I (indicatorConstLp 2 (MeasurableSet.univ_pi hB) hBp (1 : ℝ))),
      hIk _ hB hBf hBp hBd, hWS] with ω h1 h2 h3
    rw [h1, Pi.smul_apply, smul_eq_mul, h2]
    simp only [h3, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]

end GaussianAnalysis
end
