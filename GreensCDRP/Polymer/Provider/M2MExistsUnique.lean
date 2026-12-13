module

public import GreensCDRP.Frozen.Polymer.IsM2MPolymer
public import PathLaws.Measure.BorelEvaluation
import GreensCDRP.Polymer.Provider.P2PExistsUnique
import GreensCDRP.Polymer.Provider.P2PContinuity
import GreensCDRP.InitialConditions.Provider.Finite
import GreensCDRP.Analysis.HeatMeasurable
import Mathlib

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped Classical ENNReal NNReal
universe u

/-- `prop:m2mbasic(i), internal existence interface`. The endpoint mixture exists
uniquely with its setwise characterization, before its marginal formula is proved. -/
theorem existsUnique_m2mPolymer_ae_provider (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (β s t : ℝ) (h : s < t) (μ ζ : Measure ℝ),
      (μ, ζ) ∈ icmm 4 →
      ∀ Q : ℝ → ℝ → PathLaw s t,
        (∀ y x : ℝ, IsP2PPolymer (Z ω) β s y t x h (Q y x)) →
        ∃! M : PathLaw s t, IsM2MPolymer (Z ω) β s t h μ ζ Q M := by
  filter_upwards [(existsUnique_p2pPolymer_ae_provider Ω P W hW Z hZ),
    (continuous_p2pPolymer_ae_provider Ω P W hW Z hZ),
    Provider.measureToMeasurePartitionFunction_pos_lt_top Ω P W hW Z hZ] with ω hex hcont hpart
  intro β s t h μ ζ hpair Q hQ
  let : SigmaFinite μ := sigmaFinite_of_mem_icm_union_zero (Or.inl hpair.1)
  let : SigmaFinite ζ := sigmaFinite_of_mem_icm_union_zero (Or.inl hpair.2.1)
  -- Extend to all temperatures and use uniqueness to recover the supplied family.
  choose R hR using fun p : ℝ × ℝ × ℝ => (hex s p.2.1 t p.1 p.2.2 h).exists
  have hRcont : Continuous R := hcont s t h R hR
  have heq : ∀ p : ℝ × ℝ, R (p.2, p.1, β) = Q p.1 p.2 := by
    intro p
    exact (hex s p.1 t p.2 β h).unique (hR (p.2, p.1, β)) (hQ p.1 p.2)
  have hQcont : Continuous (fun p : ℝ × ℝ => Q p.1 p.2) := by
    have hc : Continuous (fun p : ℝ × ℝ => R (p.2, p.1, β)) :=
      hRcont.comp (by fun_prop)
    simpa only [heq] using hc
  -- Borel evaluation is the Portmanteau and π–λ step of the source.
  have hB := measurable_probabilityMeasure_apply_of_continuous _ hQcont
  let K : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (heat (t - s) (p.2 - p.1) *
      Z ω (⟨(s, p.1, t, p.2), h.le⟩, β))
  have hK : Measurable K := by
    have hh : Measurable (fun p : ℝ × ℝ => heat (t - s) (p.2 - p.1)) :=
      measurable_heat.comp (f := fun p : ℝ × ℝ => (t - s, p.2 - p.1))
        (measurable_const.prodMk (measurable_snd.sub measurable_fst))
    have hz : Measurable (fun p : ℝ × ℝ =>
        Z ω (⟨(s, p.1, t, p.2), h.le⟩, β)) :=
      (Z ω).continuous.measurable.comp (by fun_prop)
    exact (hh.mul hz).ennreal_ofReal
  let L : ℝ × ℝ → Measure (Path s t) := fun p => K p • (Q p.1 p.2).toMeasure
  have hL : Measurable L := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    exact hK.mul (hB A hA)
  let N : Measure (Path s t) := (μ.prod ζ).bind L
  have hN : ∀ A, MeasurableSet A →
      N A = ∫⁻ y, ∫⁻ x, K (y, x) * (Q y x).toMeasure A ∂ζ ∂μ := by
    intro A hA
    rw [Measure.bind_apply hA hL.aemeasurable]
    exact lintegral_prod _ ((hK.mul (hB A hA)).aemeasurable)
  -- Tonelli identifies the total mass with the sealed partition function.
  have hmass : N univ = measureToMeasurePartitionFunction (Z ω) β s t h μ ζ := by
    rw [hN univ MeasurableSet.univ]
    simp only [measure_univ, mul_one]
    exact lintegral_lintegral_swap hK.aemeasurable
  obtain ⟨hpos, hfinite⟩ := hpart μ ζ hpair s t β h
  let Mμ : Measure (Path s t) := (measureToMeasurePartitionFunction (Z ω) β s t h μ ζ)⁻¹ • N
  have hprob : IsProbabilityMeasure Mμ := by
    constructor
    change (measureToMeasurePartitionFunction (Z ω) β s t h μ ζ)⁻¹ * N univ = 1
    rw [hmass, ENNReal.inv_mul_cancel hpos.ne' hfinite.ne]
  let M : PathLaw s t := ⟨Mμ, hprob⟩
  have hM : IsM2MPolymer (Z ω) β s t h μ ζ Q M := by
    refine ⟨hpair, hQ, hpos, hfinite, ?_⟩
    intro A hA
    refine ⟨hB A hA, ?_⟩
    change (measureToMeasurePartitionFunction (Z ω) β s t h μ ζ)⁻¹ * N A = _
    rw [hN A hA]
  -- The setwise characterization determines a probability measure uniquely.
  refine ⟨M, hM, ?_⟩
  intro M' hM'
  apply Subtype.ext
  apply Measure.ext
  intro A hA
  exact (hM'.2.2.2.2 A hA).2.trans ((hM.2.2.2.2 A hA).2.symm)

end GreensCDRP
