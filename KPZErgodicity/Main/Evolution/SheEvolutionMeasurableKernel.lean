module

public import KPZErgodicity.Frozen.Main.Evolution.SheEvolution
public import GreensCDRP.Mild.FieldMeasurable
public import GreensCDRP.GaussianAdapters.HeatKernel
public import Mathlib.Probability.Kernel.MeasurableLIntegral

@[expose] public section

namespace KPZErgodicity

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

private theorem measurable_lintegral_pointwise_finite
    {X : Type*} [MeasurableSpace X] (κ : Kernel X ℝ)
    (hfinite : ∀ x, κ x univ ≠ ∞) {f : X × ℝ → ℝ≥0∞}
    (hf : Measurable f) : Measurable (fun x => ∫⁻ y, f (x, y) ∂κ x) := by
  -- Normalize the pointwise finite kernel to give a uniform mass bound.
  let c : X → ℝ≥0∞ := fun x => 1 + κ x univ
  have hc : Measurable c := measurable_const.add (κ.measurable_coe MeasurableSet.univ)
  have hc0 (x : X) : c x ≠ 0 := by
    simp only [c, ne_eq, add_eq_zero, one_ne_zero, false_and, not_false_eq_true]
  have hctop (x : X) : c x ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, hfinite x⟩
  let η : Kernel X ℝ :=
    ⟨fun x => (c x)⁻¹ • κ x, Measure.measurable_of_measurable_coe _ (by
      intro A hA
      simp only [Measure.smul_apply, smul_eq_mul]
      exact hc.inv.mul (κ.measurable_coe hA))⟩
  have hη (x : X) : η x univ ≤ 1 := by
    change (c x)⁻¹ * κ x univ ≤ 1
    calc
      _ ≤ (c x)⁻¹ * c x := mul_le_mul_right le_add_self _
      _ = 1 := ENNReal.inv_mul_cancel (hc0 x) (hctop x)
  have : IsFiniteKernel η := ⟨⟨1, ENNReal.one_lt_top, hη⟩⟩
  -- Integrate against the finite kernel, then undo its normalization.
  have hint := hf.lintegral_kernel_prod_right' (κ := η)
  have hrecover (x : X) :
      c x * (∫⁻ y, f (x, y) ∂η x) = ∫⁻ y, f (x, y) ∂κ x := by
    change c x * (∫⁻ y, f (x, y) ∂((c x)⁻¹ • κ x)) = _
    rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel (hc0 x) (hctop x), one_mul]
  have hproduct : Measurable (fun x => c x * (∫⁻ y, f (x, y) ∂η x)) := hc.mul hint
  simpa only [hrecover] using hproduct

private theorem measurable_lintegral_on_compacts
    {X : Type*} [MeasurableSpace X] {μ : X → Measure ℝ} (hμ : Measurable μ)
    (hlocal : ∀ x, IsFiniteMeasureOnCompacts (μ x))
    {f : X × ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun x => ∫⁻ y, f (x, y) ∂μ x) := by
  let κ : Kernel X ℝ := ⟨μ, hμ⟩
  let K : ℕ → Set ℝ := fun n => Icc (-(n : ℝ)) n
  -- Compact restrictions have finite mass at every parameter value.
  have hrestricted (n : ℕ) :
      Measurable (fun x => ∫⁻ y in K n, f (x, y) ∂μ x) := by
    apply measurable_lintegral_pointwise_finite (κ.restrict measurableSet_Icc) _ hf
    intro x
    have := hlocal x
    change (μ x).restrict (K n) univ ≠ ∞
    rw [Measure.restrict_apply_univ]
    exact isCompact_Icc.measure_lt_top.ne
  -- The increasing compact intervals exhaust the whole initial-point line.
  have hmono : Monotone K := by
    intro n m hnm
    exact Icc_subset_Icc (neg_le_neg (Nat.cast_le.mpr hnm)) (Nat.cast_le.mpr hnm)
  have hcover : ⋃ n, K n = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨n, hn⟩ := exists_nat_ge |y|
    exact mem_iUnion.mpr ⟨n, (abs_le.mp hn)⟩
  have hexhaust (x : X) :
      (∫⁻ y, f (x, y) ∂μ x) = ⨆ n, ∫⁻ y in K n, f (x, y) ∂μ x := by
    rw [← setLIntegral_iUnion_of_directed _ hmono.directed_le, hcover,
      Measure.restrict_univ]
  simpa only [← hexhaust] using Measurable.iSup hrestricted

/-- The actual SHE measure evolution is Borel measurable for measurable Green
fields and locally finite initial measures (`sec:quotient`, `Sst`). -/
theorem measurable_sheEvolution_of_measurable_measure
    {X : Type*} [MeasurableSpace X]
    {Z : X → GreensCDRP.NormalizedGreenFunction} (hZ : Measurable Z)
    {μ : X → Measure ℝ} (hμ : Measurable μ)
    (hlocal : ∀ x, IsFiniteMeasureOnCompacts (μ x))
    (s t : ℝ) (hst : s ≤ t) :
    Measurable (fun x => sheEvolution (Z x) t s hst (μ x)) := by
  classical
  by_cases hstrict : s < t
  · -- Joint evaluation of the continuous Green field at both spatial coordinates.
    have hp : Measurable (fun q : (X × ℝ) × ℝ =>
        ((⟨(s, q.2, t, q.1.2), hst⟩ : ↥GreensCDRP.timeOrderedQuadruples), (1 : ℝ))) := by
      refine Measurable.prodMk (Measurable.subtype_mk ?_) measurable_const
      fun_prop
    have hgreen : Measurable (fun q : (X × ℝ) × ℝ =>
        Z q.1.1 (⟨(s, q.2, t, q.1.2), hst⟩, (1 : ℝ))) :=
      (GreensCDRP.measurable_continuousMap_orderedQuad_eval Z hZ).comp
        (measurable_fst.fst.prodMk hp)
    have hheat : Measurable (fun q : (X × ℝ) × ℝ =>
        GreensCDRP.heat (t - s) (q.1.2 - q.2)) :=
      (GreensCDRP.HeatKernel.continuous_heat_space (t - s)).measurable.comp
        (measurable_fst.snd.sub measurable_snd)
    -- Compact exhaustion applies to the original parameter measure.
    have hdensity : Measurable (fun q : X × ℝ =>
        GreensCDRP.superposition (Z q.1) 1 s t q.2 hstrict (μ q.1)) :=
      measurable_lintegral_on_compacts (hμ.comp measurable_fst)
        (fun q => hlocal q.1) (hheat.mul hgreen).ennreal_ofReal
    -- Fixed-volume density formation takes values in the evaluation sigma field.
    simpa only [sheEvolution, GreensCDRP.initialMeasureEvolution, dite_eq_left hstrict]
      using (measurable_withDensity (μ := volume) hdensity)
  · -- At coincident times the actual evolution is the identity on measures.
    simpa only [sheEvolution, GreensCDRP.initialMeasureEvolution, dite_eq_right hstrict] using hμ

end KPZErgodicity

end
