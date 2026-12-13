module

public import KPZErgodicity.Frozen.AppendixC.Extension.Normalize
import KPZErgodicity.AppendixC.Provider.Extension.ContinuousProfileValue
import GreensCDRP.Topology.Provider.CICMTopologyPolish
import GreensCDRP.Topology.CICM.Coordinates
import Mathlib

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory
open scoped Topology

/-- `sec:unique`: normalization is continuous and the normalized density slice is Polish. -/
theorem normalized_profile_polish :
    PolishSpace State ∧ Continuous (normalize : Profile → State) := by
  let : PolishSpace Profile := GreensCDRP.Provider.cicm_topology_polish.2
  have heval : Continuous (fun f : Profile => f.1 0) :=
    continuous_profile_value_provider.comp (continuous_id.prodMk continuous_const)
  have hpos : ∀ f : Profile, f.1 0 ≠ 0 := fun f => (f.2.2.1 0).ne'
  -- The evaluation-one slice is closed in the Polish profile space.
  have hclosed : IsClosed {f : Profile | f.1 0 = 1} :=
    isClosed_eq heval continuous_const
  refine ⟨hclosed.polishSpace, ?_⟩
  apply Continuous.subtype_mk
  -- Divide the local profile and reciprocal coordinates by the positive value at zero.
  have hv : Continuous (fun f : Profile => (⟨f.1, f.2.1⟩ : C(ℝ, ℝ))) :=
    continuous_iff_le_induced.mpr GreensCDRP.cicmTopology_le_induced_val
  have hi : Continuous (fun f : Profile =>
      (⟨fun x => (f.1 x)⁻¹, f.2.1.inv₀ (fun x => (f.2.2.1 x).ne')⟩ : C(ℝ, ℝ))) :=
    continuous_iff_le_induced.mpr GreensCDRP.cicmTopology_le_induced_inv
  change Continuous[instTopologicalSpaceProfile, GreensCDRP.cicmTopology]
    (fun f : Profile => (normalize f).1)
  simp only [GreensCDRP.cicmTopology, continuous_iff_coinduced_le,
    le_inf_iff, le_iInf_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← continuous_iff_coinduced_le, continuous_induced_rng]
    convert (heval.inv₀ hpos).smul hv using 1
    ext f x
    change f.1 x / f.1 0 = (f.1 0)⁻¹ * f.1 x
    exact div_eq_inv_mul _ _
  · rw [← continuous_iff_coinduced_le, continuous_induced_rng]
    convert heval.smul hi using 1
    ext f x
    change (f.1 x / f.1 0)⁻¹ = f.1 0 * (f.1 x)⁻¹
    rw [inv_div, div_eq_mul_inv]
  -- Each Gaussian mass scales by the same scalar.
  · intro a
    rw [← continuous_iff_coinduced_le, continuous_induced_rng]
    have hg : Continuous (fun f : Profile =>
      ∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) * f.1 x) :=
    continuous_iff_le_induced.mpr (GreensCDRP.cicmTopology_le_induced_gauss a)
    convert hg.div heval hpos using 1
    funext f
    change (∫ x : ℝ, Real.exp (-(a.1 * x ^ 2)) * (f.1 x / f.1 0)) = _
    simp_rw [← mul_div_assoc]
    exact integral_div _ _

end KPZErgodicity.AppendixCExtension
