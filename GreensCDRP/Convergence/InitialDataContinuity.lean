module

public import GreensCDRP.Topology.ICM.Nonzero
public import GreensCDRP.Frozen.Assumptions.CICMTopology
public import GreensCDRP.Frozen.Assumptions.ICMTopology
public import GreensCDRP.Frozen.Assumptions.TendstoVaguely
public import Mathlib.MeasureTheory.Measure.WithDensity
import GreensCDRP.Topology.CICM.Measure
import GreensCDRP.Topology.Provider.CICMTopologyPolish
import GreensCDRP.Topology.Provider.ICMTopologyPolish
import GreensCDRP.Topology.CICM.Analysis
import GreensCDRP.Topology.CICM.Coordinates
import GreensCDRP.Topology.ICM.Basic
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Tactic

/-!
# Measure and function coordinates for joint continuity

The initial-data spaces have their frozen topologies. Convergence in ICM implies vague
convergence and convergence of Gaussian integrals. Sending a positive continuous density to
its measure is continuous from CICM to ICM. These are used in the proof of `thm:jcont`,
with the initial-data topologies of Appendix D.
-/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Set Topology
open scoped ENNReal

/-- Appendix D: the nonzero ICM topology is first countable, as used in `thm:jcont`. -/
theorem firstCountableTopology_icm_subspace :
    @FirstCountableTopology ↥icm icmNonzeroTopology := by
  let inclusion : ↥icm → ↥(icm ∪ {0}) := fun μ => ⟨μ.1, Or.inl μ.2⟩
  let _ : TopologicalSpace ↥(icm ∪ {0}) := icmTopology
  let _ : PolishSpace ↥(icm ∪ {0}) := GreensCDRP.Provider.icm_topology_polish.2.2
  exact TopologicalSpace.firstCountableTopology_induced ↥icm ↥(icm ∪ {0}) inclusion

/-- Appendix D: nonzero ICM convergence is convergence against compact tests and positive Gaussians. -/
theorem tendsto_icm_subspace_iff {ι : Type*} {l : Filter ι} {μn : ι → ↥icm} {μ : ↥icm} :
    Tendsto μn l (@nhds ↥icm (icmNonzeroTopology) μ) ↔
      (∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun i => ∫ x, f x ∂(μn i).1) l (𝓝 (∫ x, f x ∂μ.1))) ∧
      (∀ a : ℝ, 0 < a → Tendsto (fun i => ∫ x, Real.exp (-(a * x ^ 2)) ∂(μn i).1) l
        (𝓝 (∫ x, Real.exp (-(a * x ^ 2)) ∂μ.1))) := by
  let inclusion : ↥icm → ↥(icm ∪ {0}) := fun m => ⟨m.1, Or.inl m.2⟩
  let _ : TopologicalSpace ↥(icm ∪ {0}) := icmTopology
  change Tendsto μn l (@nhds _ (TopologicalSpace.induced inclusion icmTopology) μ) ↔ _
  rw [nhds_induced inclusion μ, tendsto_comap_iff]
  let compactTest (f : {f : ℝ → ℝ // Continuous f ∧ HasCompactSupport f}) :
      TopologicalSpace ↥(icm ∪ {0}) :=
    TopologicalSpace.induced (fun ζ : ↥(icm ∪ {0}) => ∫ x, f.1 x ∂ζ.1) inferInstance
  let gaussian (a : {a : ℝ // 0 < a}) : TopologicalSpace ↥(icm ∪ {0}) :=
    TopologicalSpace.induced
      (fun ζ : ↥(icm ∪ {0}) => ∫ x, Real.exp (-(a.1 * x ^ 2)) ∂ζ.1) inferInstance
  change Tendsto (inclusion ∘ μn) l
    (@nhds _ (iInf compactTest ⊓ iInf gaussian) (inclusion μ)) ↔ _
  rw [@nhds_inf _ (iInf compactTest) (iInf gaussian) (inclusion μ), tendsto_inf,
    @nhds_iInf _ _ compactTest (inclusion μ), @nhds_iInf _ _ gaussian (inclusion μ)]
  simp only [tendsto_iInf, compactTest, gaussian, nhds_induced, tendsto_comap_iff]
  constructor
  · rintro ⟨hf, ha⟩
    exact ⟨fun f hfc hfs => hf ⟨f, hfc, hfs⟩, fun a ha0 => ha ⟨a, ha0⟩⟩
  · rintro ⟨hf, ha⟩
    exact ⟨fun f => hf f.1 f.2.1 f.2.2, fun a => ha a.1 a.2⟩

/-- `thm:jcont`: convergence in the ICM topology implies vague convergence of the same measures. -/
theorem tendstoVaguely_of_tendsto_icm {μn : ℕ → ↥icm} {μ : ↥icm}
    (ht : Tendsto μn atTop (@nhds ↥icm (icmNonzeroTopology) μ)) :
    TendstoVaguely (fun n => (μn n).1) μ.1 := by
  have hlf (m : ↥icm) : IsLocallyFiniteMeasure m.1 := by
    have := isFiniteMeasureOnCompacts_of_mem_icm_union_zero (Or.inl m.2)
    infer_instance
  refine ⟨hlf μ, fun n => hlf (μn n), fun f hfc hfs => ?_⟩
  refine ⟨fun n => integrable_of_mem_icm_union_zero (Or.inl (μn n).2) hfc hfs,
    integrable_of_mem_icm_union_zero (Or.inl μ.2) hfc hfs, ?_⟩
  exact (tendsto_icm_subspace_iff.mp ht).1 f hfc hfs

/-- `eq:CICM`, `eq:ICM`: a CICM density defines an admissible ICM measure. -/
theorem withDensity_cicm_mem_icm (f : ↥cicm) :
    volume.withDensity (fun x => ENNReal.ofReal (f.1 x)) ∈ icm := by
  exact cicm_withDensity_mem_icm f

/-- `thm:jcont`: sending a CICM density to its measure is continuous in the ICM topology. -/
theorem continuous_withDensity_cicm :
    Continuous[cicmTopology, icmNonzeroTopology] (fun f : ↥cicm =>
      (⟨volume.withDensity (fun x => ENNReal.ofReal (f.1 x)), withDensity_cicm_mem_icm f⟩ : ↥icm)) := by
  let _ : TopologicalSpace ↥cicm := cicmTopology
  let inclusion : ↥icm → ↥(icm ∪ {0}) := fun μ => ⟨μ.1, Or.inl μ.2⟩
  let _ : TopologicalSpace ↥icm := TopologicalSpace.induced inclusion icmTopology
  let _ : PolishSpace ↥cicm := GreensCDRP.Provider.cicm_topology_polish.2
  let toMeasure (g : ↥cicm) : ↥icm :=
    ⟨volume.withDensity (fun x => ENNReal.ofReal (g.1 x)), withDensity_cicm_mem_icm g⟩
  change Continuous toMeasure
  apply continuous_iff_seqContinuous.mpr
  intro fn f hfn
  change Tendsto (fun n => toMeasure (fn n)) atTop (𝓝 (toMeasure f))
  apply tendsto_icm_subspace_iff.mpr
  have hdensity (g : ↥cicm) (ψ : ℝ → ℝ) :
      ∫ x, ψ x ∂(toMeasure g).1 = ∫ x, ψ x * g.1 x :=
    integral_withDensity_ofReal g.2.1 (fun x => (g.2.2.1 x).le) ψ
  let toContinuousMap (g : ↥cicm) : C(ℝ, ℝ) := ⟨g.1, g.2.1⟩
  have hfc : Continuous toContinuousMap :=
    continuous_iff_le_induced.2 cicmTopology_le_induced_val
  have hFt : Tendsto (fun n => toContinuousMap (fn n)) atTop (𝓝 (toContinuousMap f)) :=
    hfc.continuousAt.tendsto.comp hfn
  have hU := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hFt
  simp only [hdensity]
  constructor
  · intro ψ hψc hψs
    have hU' (m : ℕ) : TendstoUniformlyOn (fun n => (fn n).1) f.1 atTop
        (Icc (-(m + 1 : ℝ)) (m + 1)) := hU _ isCompact_Icc
    exact tendsto_integral_mul_of_tendstoUniformlyOn (fun n => (fn n).2.1) f.2.1 hU' hψc hψs
  · intro a ha
    have hc : Continuous (fun g : ↥cicm => ∫ x, Real.exp (-(a * x ^ 2)) * g.1 x) :=
      continuous_iff_le_induced.2 (cicmTopology_le_induced_gauss ⟨a, ha⟩)
    exact hc.continuousAt.tendsto.comp hfn

end GreensCDRP
end
