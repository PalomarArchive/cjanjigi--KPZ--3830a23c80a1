module

public import ErgodicTheory.KernelHilbertMean
public import GaussianAnalysis.Measure.L2SectionIntegral

/-! Scalar kernel time means and their L² representatives (`dz-erg104`, `b560`). -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

open ErgodicTheory

namespace KPZErgodicity.General.Ergodic

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]

/-- The Hilbert averages of an ergodic stationary Markov semigroup converge to
its invariant mean. This is the projection step of `dz-erg104` and `b560`. -/
theorem kernel_hilbert_mean
    (P : ProbabilityMeasure X) (K : ℝ≥0 → Kernel X X)
    (hK : ErgodicTheory.IsStationaryMarkovSemigroup P K)
    (Q : Measure (ℝ → X)) (hQ : ErgodicTheory.IsErgodicStationaryPathLaw P K Q)
    (f : X → ℝ) (hf : MemLp f 2 (P : Measure X)) :
    Tendsto (fun R : PositiveRadius => hilbertAverage hK.operator (hf.toLp f) R
      (((hK.operator_continuous (hf.toLp f)).comp continuous_real_toNNReal).integrableOn_Icc))
      radiusAtTop
      (𝓝 (Lp.const 2 (P : Measure X) (∫ x, f x ∂(P : Measure X)))) := by
  exact ErgodicTheory.kernel_hilbert_mean P K hK Q hQ f hf

/-- Fubini and pairings with indicators identify scalar time integrals with their
Hilbert integrals, as required in `dz-erg104`. -/
theorem integral_L2_representative
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [PolishSpace X]
    (P : ProbabilityMeasure X) (ν : Measure ℝ) [SFinite ν]
    (v : ℝ → Lp ℝ 2 (P : Measure X)) (hv : Integrable v ν)
    (F : ℝ × X → ℝ) (hF : Integrable F (ν.prod (P : Measure X)))
    (hrep : ∀ᵐ t ∂ν, (fun x => F (t, x)) =ᵐ[(P : Measure X)] (v t : X → ℝ)) :
    (fun x => ∫ t, F (t, x) ∂ν) =ᵐ[(P : Measure X)]
      (∫ t, v t ∂ν : Lp ℝ 2 (P : Measure X)) := by
  -- Specialize the general section-integral theorem and restore the scalar-first orientation.
  exact (GaussianAnalysis.GaussianSobolev.coeFn_integral_L2_sections
    (P : Measure X) ν (fun t x => F (t, x)) hF v hv
    (hrep.mono fun _ ht => ht.symm)).2.symm

omit [BorelSpace X] in
/-- Finite time integration preserves integrability of kernel averages under the
invariant law. This is the Fubini integrability step of `dz-erg104`. -/
theorem kernel_time_integrable
    (P : ProbabilityMeasure X) (K : ℝ≥0 → Kernel X X)
    (hK : ErgodicTheory.IsStationaryMarkovSemigroup P K)
    (ν : Measure ℝ) [IsFiniteMeasure ν]
    (f : X → ℝ) (hf : Integrable f (P : Measure X)) :
    Integrable (fun q : ℝ × X => ∫ y, f y ∂K (Real.toNNReal q.1) q.2)
      (ν.prod (P : Measure X)) := by
  -- Regard time and the initial state as the input of one Markov kernel.
  let J : Kernel (ℝ × X) X :=
    { toFun := fun q => K (Real.toNNReal q.1) q.2
      measurable' := hK.2.1.comp ((measurable_fst.real_toNNReal).prodMk measurable_snd) }
  let : IsMarkovKernel J := ⟨fun q => by
    change IsProbabilityMeasure (K (Real.toNNReal q.1) q.2)
    let : IsMarkovKernel (K (Real.toNNReal q.1)) := hK.1 _
    infer_instance⟩
  -- Invariance identifies the mixture with the time mass times the stationary law.
  have hmix : J ∘ₘ (ν.prod (P : Measure X)) = ν univ • (P : Measure X) := by
    ext s hs
    rw [Measure.bind_apply hs J.aemeasurable, lintegral_prod _ (J.measurable_coe hs).aemeasurable]
    have hinv (t : ℝ) : (∫⁻ x, J (t, x) s ∂(P : Measure X)) = (P : Measure X) s := by
      change (∫⁻ x, K (Real.toNNReal t) x s ∂(P : Measure X)) = _
      rw [← Measure.bind_apply hs (K (Real.toNNReal t)).aemeasurable, hK.bind_eq]
    simp only [hinv, lintegral_const, Measure.smul_apply, smul_eq_mul]
    exact mul_comm _ _
  -- The composition-integral theorem also handles merely L¹ representatives.
  have hi : Integrable f (J ∘ₘ (ν.prod (P : Measure X))) := by
    rw [hmix]
    exact hf.smul_measure (measure_ne_top _ _)
  rw [Measure.comp_eq_comp_const_apply] at hi
  exact hi.integral_comp

/-- Guarded scalar kernel averages converge in L² to the invariant mean under
an ergodic stationary state-path law, as in `dz-erg104` and `b560`. -/
theorem kernel_mean_L2
    (P : ProbabilityMeasure X) (K : ℝ≥0 → Kernel X X)
    (hK : ErgodicTheory.IsStationaryMarkovSemigroup P K)
    (Q : Measure (ℝ → X)) (hQ : ErgodicTheory.IsErgodicStationaryPathLaw P K Q)
    (f : X → ℝ) (hf : MemLp f 2 (P : Measure X)) :
    Integrable f (P : Measure X) ∧
    (∀ R : PositiveRadius, ∀ᵐ x ∂(P : Measure X),
      IntegrableOn (fun t => ∫ y, f y ∂K (Real.toNNReal t) x)
        (Icc 0 (R : ℝ)) volume) ∧
    Tendsto
      (fun R : PositiveRadius =>
        eLpNorm
          (fun x =>
            (R : ℝ)⁻¹ *
              (∫ t in Icc 0 (R : ℝ), ∫ y, f y ∂K (Real.toNNReal t) x) -
            ∫ y, f y ∂(P : Measure X))
          2 (P : Measure X))
      radiusAtTop (𝓝 0) := by
  have hfi : Integrable f (P : Measure X) := hf.integrable (by norm_num)
  -- Invariance gives joint integrability and hence almost-everywhere time integrability.
  have htime (R : PositiveRadius) := kernel_time_integrable P K hK
    (volume.restrict (Icc 0 (R : ℝ))) f hfi
  refine ⟨hfi, fun R => (htime R).prod_left_ae, ?_⟩
  -- Fubini and indicator pairings identify the scalar and Hilbert averages.
  have hv (R : PositiveRadius) :
      IntegrableOn (fun t => hK.operator (Real.toNNReal t) (hf.toLp f))
        (Icc 0 (R : ℝ)) volume :=
    ((hK.operator_continuous (hf.toLp f)).comp continuous_real_toNNReal).integrableOn_Icc
  have hrep (R : PositiveRadius) :
      (fun x => (R : ℝ)⁻¹ *
        (∫ t in Icc 0 (R : ℝ), ∫ y, f y ∂K (Real.toNNReal t) x)) =ᵐ[(P : Measure X)]
      ⇑(hilbertAverage hK.operator (hf.toLp f) R (hv R)) := by
    have hr := integral_L2_representative P (volume.restrict (Icc 0 (R : ℝ)))
      (fun t => hK.operator (Real.toNNReal t) (hf.toLp f)) (hv R)
      (fun q => ∫ y, f y ∂K (Real.toNNReal q.1) q.2) (htime R)
      (ae_of_all _ fun t => (hK.operator_coe (Real.toNNReal t) hf).2.symm)
    filter_upwards [hr, Lp.coeFn_smul (R : ℝ)⁻¹
      (∫ t in Icc 0 (R : ℝ), hK.operator (Real.toNNReal t) (hf.toLp f))] with x hx hs
    change _ = ((R : ℝ)⁻¹ •
      (∫ t in Icc 0 (R : ℝ), hK.operator (Real.toNNReal t) (hf.toLp f))) x
    rw [hs, Pi.smul_apply, smul_eq_mul, hx]
  -- Transfer Hilbert convergence to the eLpNorm of the guarded scalar formula.
  have hlim := kernel_hilbert_mean P K hK Q hQ f hf
  rw [← MemLp.toLp_const] at hlim
  have hn := (Lp.tendsto_Lp_iff_tendsto_eLpNorm
    (fun R : PositiveRadius => hilbertAverage hK.operator (hf.toLp f) R (hv R))
    (fun _ : X => ∫ y, f y ∂(P : Measure X)) (memLp_const _)).mp hlim
  convert hn using 1
  funext R
  exact eLpNorm_congr_ae ((hrep R).sub (Filter.EventuallyEq.rfl))

end KPZErgodicity.General.Ergodic
