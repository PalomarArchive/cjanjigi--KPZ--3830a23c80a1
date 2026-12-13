module

public import KPZErgodicity.Frozen.AppendixC.Extension.PhysicalSolution
public import GreensCDRP.Mild.SuperpositionMeasurable
import GreensCDRP.Topology.CICM.Coordinates

@[expose] public section

namespace KPZErgodicity.AppendixCExtension

open MeasureTheory Filter
open scoped ENNReal Topology

/-- `app:extend`, `lem:uniq`: the physical solution is jointly measurable,
including its prescribed initial-time evaluation. -/
theorem physical_solution_measurable_provider {Ω : Type*} [MeasurableSpace Ω]
    (M : SHEModel Ω) (S : ℝ) :
    Measurable (fun z : Ω × Profile × Set.Ici S × ℝ =>
      physicalSolution M S z.2.2.1 z.1 z.2.1 z.2.2.2) := by
  -- The profile topology makes its continuous-function representative measurable.
  let repr : Profile → C(ℝ, ℝ) := fun f => ⟨f.1, f.2.1⟩
  have hrepr : Measurable repr :=
    (continuous_iff_le_induced.mpr GreensCDRP.cicmTopology_le_induced_val).measurable
  -- Lift the random Green field and the initial density to the product base.
  have hsuper := GreensCDRP.measurable_superposition_withDensity
    (fun p : Ω × Profile => M.green p.1) (M.rnField.1.comp measurable_fst)
    (fun p : Ω × Profile => repr p.2) (hrepr.comp measurable_snd) 1 S
  let A : Set (Ω × Profile × Set.Ici S × ℝ) := {z | S < z.2.2.1.1}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  -- On strict times, use superposition measurability after reindexing the variables.
  have hstrict : Measurable (fun z : A =>
      GreensCDRP.superposition (M.green z.1.1) 1 S z.1.2.2.1.1 z.1.2.2.2
        z.2 (density z.1.2.1)) := by
    have hm : Measurable (fun z : A =>
        ((z.1.1, z.1.2.1), (⟨z.1.2.2.1.1, z.2⟩ : Set.Ioi S), z.1.2.2.2)) :=
      (measurable_subtype_coe.fst.prodMk measurable_subtype_coe.snd.fst).prodMk
        ((measurable_subtype_coe.snd.snd.fst.subtype_coe.subtype_mk).prodMk
          measurable_subtype_coe.snd.snd.snd)
    have hc := hsuper.comp hm
    dsimp only [Function.comp_def, repr] at hc
    dsimp only [density]
    exact hc
  -- At initial time, continuous evaluation gives the required measurable branch.
  have heval : Measurable (fun z : Ω × Profile × Set.Ici S × ℝ =>
      ENNReal.ofReal (z.2.1.1 z.2.2.2)) := by
    exact ENNReal.measurable_ofReal.comp
      ((show Measurable (fun p : C(ℝ, ℝ) × ℝ => p.1 p.2) from
        (by fun_prop : Continuous (fun p : C(ℝ, ℝ) × ℝ => p.1 p.2)).measurable).comp
        ((hrepr.comp measurable_snd.fst).prodMk measurable_snd.snd.snd))
  exact hstrict.dite (heval.comp measurable_subtype_coe) hA

end KPZErgodicity.AppendixCExtension

end
