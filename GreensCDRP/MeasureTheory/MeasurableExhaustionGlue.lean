module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Compactness.LocallyCompact
import GreensCDRP.MeasureTheory.FullAgreementEvent

/-!
# Run 057 item GL: gluing measurable continuous paths over an exhaustion

Random continuous paths on an increasing exhaustion of a locally compact second countable space,
each `m`-measurable and almost surely consistent at dense points, glue to one `m`-measurable
random continuous path on the whole space that agrees with each of them almost surely.

Origin: Run 055 (R3, field assembly); intake audit T (Run 057), which supplied the calibration.
-/

public section

namespace GreensCDRP

open MeasureTheory

theorem exists_measurable_continuous_exhaustion_glue {Θ Ω : Type*}
    [TopologicalSpace Θ] [SecondCountableTopology Θ] [LocallyCompactSpace Θ]
    {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (K : ℕ → Set Θ) (hK : Monotone K)
    (hcover : ∀ q : Θ, ∃ n, q ∈ interior (K n))
    (D : (n : ℕ) → ℕ → ↥(K n)) (hD : ∀ n, DenseRange (D n))
    (Y : (n : ℕ) → Ω → C(↥(K n), ℝ))
    (hY : ∀ n q, Measurable[m] (fun ω => Y n ω q))
    (heq : ∀ n j, ∀ᵐ ω ∂P,
      Y n ω (D n j) = Y (n + 1) ω ⟨(D n j).1, hK (Nat.le_succ n) (D n j).2⟩) :
    ∃ Z : Ω → C(Θ, ℝ), Measurable[m] Z ∧
      ∀ n, ∀ᵐ ω ∂P, ∀ q : ↥(K n), Z ω q.1 = Y n ω q := by
  classical
  obtain ⟨E, hEm, hEc, hEeq⟩ := exists_full_measurable_agreement_event (m := m) P
    (fun k ω => Y k.unpair.1 ω (D k.unpair.1 k.unpair.2))
    (fun k ω => Y (k.unpair.1 + 1) ω ⟨(D k.unpair.1 k.unpair.2).1,
      hK (Nat.le_succ k.unpair.1) (D k.unpair.1 k.unpair.2).2⟩)
    (fun k => hY _ _) (fun k => hY _ _) (fun k => heq k.unpair.1 k.unpair.2)
  have hEae : ∀ᵐ ω ∂P, ω ∈ E := mem_ae_iff.2 hEc
  have hpt : ∀ ω ∈ E, ∀ n j,
      Y n ω (D n j) = Y (n + 1) ω ⟨(D n j).1, hK (Nat.le_succ n) (D n j).2⟩ := by
    intro ω hω n j
    have h := hEeq ω hω (Nat.pair n j)
    rw [Nat.unpair_pair] at h
    exact h
  have hadj : ∀ ω ∈ E, ∀ n (q : Θ) (hq : q ∈ K n),
      Y n ω ⟨q, hq⟩ = Y (n + 1) ω ⟨q, hK (Nat.le_succ n) hq⟩ := by
    intro ω hω n
    have h2 : Continuous fun q : ↥(K n) => Y (n + 1) ω ⟨q.1, hK (Nat.le_succ n) q.2⟩ :=
      (Y (n + 1) ω).continuous.comp (continuous_subtype_val.subtype_mk _)
    have hfun : (fun q : ↥(K n) => Y n ω q) =
        fun q : ↥(K n) => Y (n + 1) ω ⟨q.1, hK (Nat.le_succ n) q.2⟩ := by
      refine (hD n).equalizer (Y n ω).continuous h2 ?_
      funext j
      exact hpt ω hω n j
    intro q hq
    exact congrFun hfun ⟨q, hq⟩
  have hchain : ∀ ω ∈ E, ∀ n k (q : Θ) (hq : q ∈ K n) (hk : q ∈ K (n + k)),
      Y n ω ⟨q, hq⟩ = Y (n + k) ω ⟨q, hk⟩ := by
    intro ω hω n k
    induction k with
    | zero => intro q hq hk; rfl
    | succ k ih =>
      intro q hq hk
      rw [ih q hq (hK (Nat.le_add_right n k) hq)]
      exact hadj ω hω (n + k) q _
  have hcompat : ∀ ω ∈ E, ∀ i j (q : Θ) (hi : q ∈ K i) (hj : q ∈ K j),
      Y i ω ⟨q, hi⟩ = Y j ω ⟨q, hj⟩ := by
    intro ω hω i j q hi hj
    rcases le_total i j with h | h
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact hchain ω hω i k q hi hj
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      exact (hchain ω hω j k q hj hi).symm
  have hnhds : ∀ q : Θ, ∃ n, K n ∈ nhds q :=
    fun q => (hcover q).imp fun _ hn => mem_interior_iff_mem_nhds.1 hn
  let Z : Ω → C(Θ, ℝ) := fun ω =>
    if hω : ω ∈ E then
      ContinuousMap.liftCover K (fun n => Y n ω) (hcompat ω hω) hnhds
    else ContinuousMap.const Θ 0
  have hZE : ∀ ω (hω : ω ∈ E) n (q : ↥(K n)), Z ω q.1 = Y n ω q := by
    intro ω hω n q
    simp only [Z, hω, ↓reduceDIte]
    exact ContinuousMap.liftCover_coe q
  have hZE' : ∀ ω, ω ∉ E → ∀ q : Θ, Z ω q = 0 := by
    intro ω hω q
    simp only [Z, hω, ↓reduceDIte, ContinuousMap.const_apply]
  refine ⟨Z, ?_, fun n => ?_⟩
  · refine (@ContinuousMap.measurable_iff_eval Θ ℝ _ _ _ _ _ _ _ _ Ω m Z).2 fun q => ?_
    obtain ⟨n, hn⟩ := hcover q
    have hq : q ∈ K n := interior_subset hn
    have hfun : (fun ω => Z ω q) = E.piecewise (fun ω => Y n ω ⟨q, hq⟩) fun _ => 0 := by
      funext ω
      by_cases hω : ω ∈ E
      · rw [Set.piecewise_eq_of_mem E _ _ hω]
        exact hZE ω hω n ⟨q, hq⟩
      · rw [Set.piecewise_eq_of_notMem E _ _ hω]
        exact hZE' ω hω q
    rw [hfun]
    exact @Measurable.piecewise Ω ℝ E _ _ m _ _ hEm (hY n ⟨q, hq⟩) (@measurable_const ℝ Ω _ m 0)
  · filter_upwards [hEae] with ω hω q
    exact hZE ω hω n q

end GreensCDRP

end
