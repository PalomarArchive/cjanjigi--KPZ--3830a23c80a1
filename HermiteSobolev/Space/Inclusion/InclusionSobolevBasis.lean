module

public import HermiteSobolev.Space.Inclusion

/-! The Sobolev basis representative bridge (`sec:WNsetting`). -/

@[expose] public noncomputable section

namespace HermiteSobolev

open MeasureTheory
open scoped SchwartzMap

/-- The approved Appendix A inclusion result (sec:WNsetting). -/
theorem inclusion_sobolev_basis_provider (ι : Inclusion) (i : ℕ × ℕ) :
    (ι.val (sobolevBasis i) : Plane → ℝ) =ᵐ[volume]
      fun z => (4 * (1 + (i.1 : ℝ) + (i.2 : ℝ)) ^ 2)⁻¹ * planeHermite i z :=
by
  exact Inclusion.sobolevBasis_ae_eq ι i

end HermiteSobolev
