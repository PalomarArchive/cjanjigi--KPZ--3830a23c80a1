module

public import HermiteSobolev.Space.Inclusion

/-! The inclusion properties bridge (`sec:WNsetting`). -/

@[expose] public noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped SchwartzMap

/-- The approved Appendix A inclusion result (sec:WNsetting). -/
theorem inclusion_properties_provider (ι : Inclusion) :
    Continuous ι.val ∧ Function.Injective ι.val ∧ DenseRange ι.val :=
by
  exact Inclusion.continuous_injective_denseRange ι

end HermiteSobolev
