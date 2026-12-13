module

public import GreensCDRP.Frozen.Assumptions.TendstoVaguely
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.MeasureTheory.Integral.CompactlySupported
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.UrysohnsLemma

/-!
# Vague limits of product measures on the line

Used at arXiv:2208.11255v3, line 1493. Compact cutoffs reduce a product test to weak
convergence of finite measures. If one of the limit factors is zero, the product mass tends
to zero. Otherwise normalization reduces the finite-measure claim to the probability case.
-/

public section

namespace GreensCDRP

open MeasureTheory Filter Set Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal NNReal

private theorem tendsto_finiteMeasure_prod {μn νn : ℕ → FiniteMeasure ℝ}
    {μ ν : FiniteMeasure ℝ} (hμ : Tendsto μn atTop (𝓝 μ)) (hν : Tendsto νn atTop (𝓝 ν)) :
    Tendsto (fun n => (μn n).prod (νn n)) atTop (𝓝 (μ.prod ν)) := by
  have hmass : Tendsto (fun n => ((μn n).prod (νn n)).mass) atTop (𝓝 (μ.prod ν).mass) := by
    simpa only [FiniteMeasure.mass_prod] using hμ.mass.mul hν.mass
  by_cases hμ0 : μ = 0
  · rw [hμ0, FiniteMeasure.zero_prod] at hmass ⊢
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (by simpa only [FiniteMeasure.zero_mass] using hmass)
  by_cases hν0 : ν = 0
  · rw [hν0, FiniteMeasure.prod_zero] at hmass ⊢
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (by simpa only [FiniteMeasure.zero_mass] using hmass)
  have hnorm := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    ((FiniteMeasure.tendsto_normalize_of_tendsto hμ hμ0).prodMk_nhds
      (FiniteMeasure.tendsto_normalize_of_tendsto hν hν0))
  have hrewrite (a b : FiniteMeasure ℝ) :
      a.prod b = (a.mass * b.mass) • (a.normalize.prod b.normalize).toFiniteMeasure := by
    have ha := congrArg (fun m : FiniteMeasure ℝ => (m : Measure ℝ)) a.self_eq_mass_smul_normalize
    have hb := congrArg (fun m : FiniteMeasure ℝ => (m : Measure ℝ)) b.self_eq_mass_smul_normalize
    apply FiniteMeasure.toMeasure_injective
    simp only [FiniteMeasure.toMeasure_smul] at ha hb
    simp only [FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_prod]
    conv_lhs => rw [ha, hb]
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
    rfl
  simpa only [hrewrite, Function.comp_def] using (hμ.mass.mul hν.mass).smul
    (ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp hnorm)

private theorem tendsto_cutoff_measure {νn : ℕ → Measure ℝ} {ν : Measure ℝ}
    (hv : TendstoVaguely νn ν) (g : C_c(ℝ, ℝ)) (hg : ∀ x, 0 ≤ g x) :
    ∃ (ωn : ℕ → FiniteMeasure ℝ) (ω : FiniteMeasure ℝ),
      (∀ n, (ωn n : Measure ℝ) = (νn n).withDensity (fun x => ENNReal.ofReal (g x))) ∧
      (ω : Measure ℝ) = ν.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      Tendsto ωn atTop (𝓝 ω) := by
  let mk (m : Measure ℝ) (hm : IsLocallyFiniteMeasure m) : FiniteMeasure ℝ :=
    ⟨m.withDensity (fun x => ENNReal.ofReal (g x)),
      isFiniteMeasure_withDensity
        ((g.continuous.integrable_of_hasCompactSupport (μ := m) g.hasCompactSupport).lintegral_lt_top).ne⟩
  have integral_mk (m : Measure ℝ) (hm : IsLocallyFiniteMeasure m) (f : ℝ →ᵇ ℝ) :
      (∫ x, f x ∂(mk m hm : Measure ℝ)) = ∫ x, g x * f x ∂m := by
    change (∫ x, f x ∂m.withDensity (fun x => ENNReal.ofReal (g x))) = _
    rw [integral_withDensity_eq_integral_toReal_smul (μ := m)
      (f := fun x => ENNReal.ofReal (g x)) g.continuous.measurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hg _), smul_eq_mul]
  refine ⟨fun n => mk (νn n) (hv.2.1 n), mk ν hv.1, fun _ => rfl, rfl, ?_⟩
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
  simp only [integral_mk]
  exact (hv.2.2 _ (g.continuous.mul f.continuous)
    (g.hasCompactSupport.mul_right (f' := (f : ℝ → ℝ)))).2.2

theorem tendsto_integral_prod_of_tendstoVaguely {μn νn : ℕ → Measure ℝ} {μ ν : Measure ℝ}
    (hμ : TendstoVaguely μn μ) (hν : TendstoVaguely νn ν) (f : C_c(ℝ × ℝ, ℝ)) :
    (∀ n, Integrable f ((μn n).prod (νn n))) ∧ Integrable f (μ.prod ν) ∧
    Tendsto (fun n => ∫ p, f p ∂((μn n).prod (νn n))) atTop (𝓝 (∫ p, f p ∂(μ.prod ν))) := by
  have := hμ.1
  have := hν.1
  have : ∀ n, IsLocallyFiniteMeasure (μn n) := hμ.2.1
  have : ∀ n, IsLocallyFiniteMeasure (νn n) := hν.2.1
  refine ⟨fun n => f.integrable, f.integrable, ?_⟩
  let K := tsupport f
  obtain ⟨a, ha, hac, -, ha0⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (f.hasCompactSupport.image continuous_fst) isOpen_univ (subset_univ (Prod.fst '' K))
  obtain ⟨b, hb, hbc, -, hb0⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (f.hasCompactSupport.image continuous_snd) isOpen_univ (subset_univ (Prod.snd '' K))
  obtain ⟨αn, α, hαn, hα, hαlim⟩ := tendsto_cutoff_measure hμ ⟨a, hac⟩ (fun x => (ha0 x).1)
  obtain ⟨βn, β, hβn, hβ, hβlim⟩ := tendsto_cutoff_measure hν ⟨b, hbc⟩ (fun x => (hb0 x).1)
  have hcut (p : ℝ × ℝ) : a p.1 * b p.2 * f p = f p := by
    by_cases hp : p ∈ K
    · rw [show a p.1 = 1 from ha (mem_image_of_mem _ hp),
        show b p.2 = 1 from hb (mem_image_of_mem _ hp), one_mul, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hp, mul_zero]
  have hintegral (m n : Measure ℝ) [SFinite m] [SFinite n] :
      (∫ p, f p ∂((m.withDensity (fun x => ENNReal.ofReal (a x))).prod
          (n.withDensity (fun y => ENNReal.ofReal (b y))))) = ∫ p, f p ∂(m.prod n) := by
    rw [prod_withDensity a.continuous.measurable.ennreal_ofReal
      b.continuous.measurable.ennreal_ofReal]
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (ha0 _).1,
      ENNReal.toReal_ofReal (hb0 _).1, smul_eq_mul, hcut]
  have ht := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_finiteMeasure_prod hαlim hβlim) f.toBoundedContinuousFunction
  simp only [FiniteMeasure.toMeasure_prod,
    CompactlySupportedContinuousMap.toBoundedContinuousFunction_apply, hαn, hβn, hα, hβ] at ht
  change Tendsto (fun i => ∫ p, f p ∂(((μn i).withDensity (fun x => ENNReal.ofReal (a x))).prod
    ((νn i).withDensity (fun x => ENNReal.ofReal (b x))))) atTop
    (𝓝 (∫ p, f p ∂((μ.withDensity (fun x => ENNReal.ofReal (a x))).prod
      (ν.withDensity (fun x => ENNReal.ofReal (b x)))))) at ht
  simpa only [hintegral] using ht

end GreensCDRP
end
