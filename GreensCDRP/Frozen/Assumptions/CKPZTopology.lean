module

public import GreensCDRP.Frozen.Assumptions.CKPZ
public import GreensCDRP.Frozen.Assumptions.CICMTopology

@[expose] public section

namespace GreensCDRP

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

@[instance_reducible]
noncomputable def ckpzTopology : TopologicalSpace ↥ckpz :=
  TopologicalSpace.induced
    (fun f : ↥ckpz => (⟨fun x => Real.exp (f.1 x),
      ⟨Real.continuous_exp.comp f.2.1, fun x => Real.exp_pos (f.1 x), f.2.2⟩⟩ : ↥cicm))
    cicmTopology

end GreensCDRP

end
