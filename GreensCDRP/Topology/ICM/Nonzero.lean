module

public import GreensCDRP.Frozen.Assumptions.ICMTopology

@[expose] public section

namespace GreensCDRP

/-- The topology on nonzero ICM measures obtained by restricting the paper's
topology on `ICM ∪ {0}` along the inclusion. In the pinned paper, Appendix D
describes ICM convergence as vague convergence together with convergence of
each positive Gaussian integral (v3, lines 2595 and 2598–2600). The frozen
`icmTopology` includes zero because the formal ambient space does; this
definition restricts it to the paper's nonzero ICM carrier. -/
@[instance_reducible]
noncomputable def icmNonzeroTopology : TopologicalSpace ↥icm :=
  TopologicalSpace.induced
    (fun μ : ↥icm => (⟨μ.1, Or.inl μ.2⟩ : ↥(icm ∪ {0}))) icmTopology

end GreensCDRP

end
