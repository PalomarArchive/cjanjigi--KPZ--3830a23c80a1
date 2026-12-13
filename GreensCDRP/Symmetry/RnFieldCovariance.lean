module

public import GreensCDRP.Frozen.Assumptions.IsNormalizedGreenField
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.OuterMeasure.AE
import Mathlib.Topology.Bases
import Mathlib.Topology.Instances.Real.Lemmas

/-! The fixed-point and continuity steps in the proof of `prop:cov`
(arXiv:2208.11255v3, lines 1043–1045). -/

public section

namespace GreensCDRP

open MeasureTheory

/-- Transfer an identity between the normalized chaos sums in the strict-time region
to the corresponding evaluations of their continuous modification. -/
theorem rnField_eval_ae_eq_of_chaos_covariance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    {Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)} (hZ : IsNormalizedGreenField P W Z)
    {θ : Ω → Ω} (hθ : MeasurePreserving θ P P)
    {s y t x β s' y' t' x' β' : ℝ} (hst : s < t) (hst' : s' < t')
    (hzero : β = 0 → β' = 0)
    (hcov : ∀ (I : (k : ℕ) →
        (Lp ℝ 2 (volume : Measure (Fin k → ℝ × ℝ)) →L[ℝ] Lp ℝ 2 P)),
      (∀ k, IsMultipleWienerIntegral P W k (I k)) →
      ∀ V V' : Lp ℝ 2 P,
        HasChaosSeriesSum P I β
          (fun k q => rhoK k s y t x q / heat (t - s) (x - y)) V →
        HasChaosSeriesSum P I β'
          (fun k q => rhoK k s' y' t' x' q / heat (t' - s') (x' - y')) V' →
        ∀ᵐ ω ∂P, 1 + V' (θ ω) = 1 + V ω) :
    ∀ᵐ ω ∂P, Z (θ ω) (⟨(s', y', t', x'), hst'.le⟩, β') =
      Z ω (⟨(s, y, t, x), hst.le⟩, β) := by
  obtain ⟨_, I, hI, hfield⟩ := hZ
  by_cases hβ : β = 0
  · have heq := (hfield s y t x β hst.le).2.2 hβ
    have heq' := (hfield s' y' t' x' β' hst'.le).2.2 (hzero hβ)
    filter_upwards [heq, hθ.quasiMeasurePreserving.ae heq'] with ω h h'
    exact h'.trans h.symm
  · obtain ⟨V, hV, heq⟩ := (hfield s y t x β hst.le).1 hst
    obtain ⟨V', hV', heq'⟩ := (hfield s' y' t' x' β' hst'.le).1 hst'
    filter_upwards [heq, hθ.quasiMeasurePreserving.ae_eq_comp heq',
      hcov I hI V V' hV hV'] with ω h h' hc
    exact h'.trans (hc.trans h.symm)

/-- For a continuous parameter transformation preserving the time diagonal, extend
the almost-sure strict-time identities to a common event by countability and continuity. -/
theorem rnField_transform_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ}
    {Z : Ω → C(↥timeOrderedQuadruples × ℝ, ℝ)} (hZ : IsNormalizedGreenField P W Z)
    {θ : Ω → Ω} (hθ : MeasurePreserving θ P P)
    {F : ↥timeOrderedQuadruples × ℝ → ↥timeOrderedQuadruples × ℝ} (hF : Continuous F)
    (hdiag : ∀ p, p.1.val.1 = p.1.val.2.2.1 → (F p).1.val.1 = (F p).1.val.2.2.1)
    (hstrict : ∀ p, p.1.val.1 < p.1.val.2.2.1 → ∀ᵐ ω ∂P, Z (θ ω) (F p) = Z ω p) :
    ∀ᵐ ω ∂P, ∀ p, Z (θ ω) (F p) = Z ω p := by
  have hunit (p : ↥timeOrderedQuadruples × ℝ) (h : p.1.val.1 = p.1.val.2.2.1) :
      ∀ᵐ ω ∂P, Z ω p = 1 := by
    obtain ⟨_, I, hI, hfield⟩ := hZ
    rcases p with ⟨⟨⟨s, y, t, x⟩, hst⟩, β⟩
    exact (hfield s y t x β hst).2.1 h
  obtain ⟨D, hcount, hdense⟩ := TopologicalSpace.exists_countable_dense (↥timeOrderedQuadruples × ℝ)
  have hall : ∀ᵐ ω ∂P, ∀ p ∈ D, Z (θ ω) (F p) = Z ω p := by
    apply (ae_ball_iff hcount).2
    intro p _
    have hle : p.1.val.1 ≤ p.1.val.2.2.1 := p.1.property
    rcases lt_or_eq_of_le hle with hp | hp
    · exact hstrict p hp
    · filter_upwards [hunit p hp, hθ.quasiMeasurePreserving.ae (hunit (F p) (hdiag p hp))]
        with ω hu hu'
      exact hu'.trans hu.symm
  filter_upwards [hall] with ω hω p
  have hclosed : IsClosed {q | Z (θ ω) (F q) = Z ω q} :=
    isClosed_eq ((Z (θ ω)).continuous.comp hF) (Z ω).continuous
  exact closure_minimal (fun q hq => hω q hq) hclosed (hdense p)

end GreensCDRP

end
