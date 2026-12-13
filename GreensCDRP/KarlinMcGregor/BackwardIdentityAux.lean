module

public import GreensCDRP.Frozen.KMG.KmgBackwardNoncollisionEvent
public import GreensCDRP.KarlinMcGregor.CollisionSet
public import GreensCDRP.Frozen.KMG.KmgBackwardDeterminant
public import GreensCDRP.Frozen.KMG.HasFinitePositiveForwardBoundaryValues
public import GreensCDRP.Frozen.KMG.KmgIndependentLaw
public import GreensCDRP.Frozen.KMG.IsCoordinatewiseOrdered
public import GreensCDRP.Frozen.Assumptions.WeylChamber
public import PathLaws.Markov.KarlinMcGregorTest
public import PathLaws.Measure.OrderedProductDeterminant
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Tactic
import GreensCDRP.KarlinMcGregor.ForwardIdentityAux

/-! Clock and integration adapters for `prop:KMG(i)`, with correction E4. -/

@[expose] public section

namespace GreensCDRP

open MeasureTheory Set Filter
open scoped ENNReal

/-- The observation clock from `t` down to `r` in `prop:KMG(i)`, E4. -/
def kmgBackwardClock {s r t : ℝ} (hsr : s ≤ r) :
    C(↥(Icc (-t) (-r)), ↥(Icc s t)) :=
  ⟨fun u => ⟨-u.1, by linarith only [hsr, u.2.2], by linarith only [u.2.1]⟩,
    (continuous_subtype_val.neg).subtype_mk _⟩

/-- Reindexing a path on the backward observation clock in `prop:KMG(i)`, E4. -/
def kmgBackwardPath {s r t : ℝ} (hsr : s ≤ r) (X : Path s t) : Path (-t) (-r) :=
  X.comp (kmgBackwardClock hsr)

/-- The backward clock acts continuously on path space in `prop:KMG(i)`, E4. -/
theorem continuous_kmgBackwardPath {s r t : ℝ} (hsr : s ≤ r) :
    Continuous (kmgBackwardPath (t := t) hsr) :=
  ContinuousMap.continuous_precomp (kmgBackwardClock hsr)

/-- Terminal order turns the last-collision event into strict order on the
backward clock in `prop:KMG(i)`, E4. -/
theorem kmg_backward_survival_iff {n : ℕ} {s r t : ℝ}
    (hsr : s ≤ r) (hrt : r ≤ t) (X : Fin n → Path s t)
    (hx : StrictMono (fun i => X i ⟨t, hsr.trans hrt, le_rfl⟩)) :
    kmgLastCollisionTime X < (r : EReal) ↔
      ∀ u : ↥(Icc (-t) (-r)), StrictMono (fun i => kmgBackwardPath hsr (X i) u) := by
  have hclock : -t ≤ -r := neg_le_neg hrt
  have hstart : StrictMono (fun i =>
      kmgBackwardPath hsr (X i) ⟨-t, le_rfl, hclock⟩) := by
    simpa only [kmgBackwardPath, kmgBackwardClock, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, neg_neg] using hx
  rw [← PathLaws.no_collision_iff_strictMono hclock _ hstart,
    kmgLastCollisionTime_lt_iff]
  constructor
  · rintro h ⟨u, i, j, hij, heq⟩
    exact h ⟨(kmgBackwardClock hsr) u, by
      change r ≤ -u.1
      linarith only [u.2.2], i, j, hij, heq⟩
  · rintro h ⟨u, hru, i, j, hij, heq⟩
    apply h
    refine ⟨⟨-u.1, neg_le_neg u.2.2, neg_le_neg hru⟩, i, j, hij, ?_⟩
    simpa only [kmgBackwardPath, kmgBackwardClock, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, neg_neg] using heq

/-- Strict order throughout a compact observation interval is a Borel path
event, as required by the stopped test in `prop:KMG(i)`. -/
theorem measurableSet_kmg_ordered_paths {n : ℕ} {a b : ℝ} :
    MeasurableSet {X : Fin n → Path a b |
      ∀ u : ↥(Icc a b), StrictMono (fun i => X i u)} :=
  PathLaws.measurableSet_ordered_paths

/-- Product Fubini and the Leibniz expansion give the initial determinant
integral in `eq:KMGmg2`, keeping the kernel's particle as its row index. -/
theorem kmg_integral_test_det {n : ℕ} (k : Fin n → ℝ → ℝ)
    (hk : ∀ i, Integrable (k i) volume) (φ : Fin n → ℝ → ℝ)
    (hφ : ∀ j, Continuous (φ j) ∧ HasCompactSupport (φ j)) :
    (∀ i j, Integrable (fun w => φ j w * k i w) volume) ∧
    Integrable (fun w : Fin n → ℝ =>
      (∏ j, φ j (w j)) * Matrix.det (fun i j => k i (w j))) volume ∧
      (∫ w : Fin n → ℝ, (∏ j, φ j (w j)) * Matrix.det (fun i j => k i (w j))) =
        Matrix.det (fun i j => ∫ w, φ j w * k i w) := by
  have hi (i j : Fin n) : Integrable (fun w => φ j w * k i w) volume := by
    let F := ofCompactSupport (φ j) (hφ j).1 (hφ j).2
    exact (hk i).bdd_mul (hφ j).1.aestronglyMeasurable
      (Eventually.of_forall fun w => F.norm_coe_le_norm w)
  exact ⟨hi, kmg_integral_prod_mul_det k φ hi⟩

/-- At the initial point of the observation clock, conditioning on a pinned
coordinate is the constant expectation (`eq:KMGmgsig`). -/
theorem kmg_condExp_initial_pin {a b : ℝ} (h : a ≤ b) (Q : PathLaw a b)
    (x : ℝ) (hpin : ∀ᵐ X ∂Q.toMeasure, X ⟨a, le_rfl, h⟩ = x)
    (f : Path a b → ℝ) (hf : Measurable f) (hfi : Integrable f Q.toMeasure) :
    Integrable f Q.toMeasure ∧
      condExp (⨆ v : {v : ↥(Icc a b) // v ≤ ⟨a, le_rfl, h⟩},
      (borel ℝ).comap (fun X : Path a b => X v.1)) Q.toMeasure f =ᵐ[Q.toMeasure]
        fun _ => ∫ X, f X ∂Q.toMeasure := by
  exact ⟨hfi, kmg_condExp_initial h Q x hpin f ⟨hf.aestronglyMeasurable, hfi.hasFiniteIntegral⟩⟩

/-- Reading a normalized one-time density gives its tested integral, as used
in `eq:KMGmg2`. The kernel is nonnegative on its guarded domain. -/
theorem kmg_integral_of_marginal {s t : ℝ} (Q : PathLaw s t) (r : ↥(Icc s t))
    (k : ℝ → ℝ) (hk : Measurable k) (hpos : ∀ w, 0 ≤ k w)
    (hki : Integrable k volume)
    (hm : Q.toMeasure.map (fun X => X r) = volume.withDensity (ENNReal.ofReal ∘ k))
    (φ : ℝ → ℝ) (hφ : Continuous φ) (hcompact : HasCompactSupport φ) :
    Integrable (fun X => φ (X r)) Q.toMeasure ∧
      Integrable (fun w => φ w * k w) volume ∧
      (∫ X, φ (X r) ∂Q.toMeasure) = ∫ w, φ w * k w := by
  exact kmg_integral_eval_density Q r k ⟨hk, hpos, hki⟩ hm (ofCompactSupport φ hφ hcompact)

/-- The row kernels in `prop:KMG(i)` give an integrable determinant by
the Leibniz expansion and product Fubini, before restricting to a product set. -/
theorem kmg_integrable_det {n : ℕ} (k : Fin n → ℝ → ℝ)
    (hk : ∀ i, Integrable (k i) volume) :
    Integrable (fun w : Fin n → ℝ => Matrix.det (fun i j => k i (w j))) volume := by
  have hexpand (w : Fin n → ℝ) : Matrix.det (fun i j => k i (w j)) =
      ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ j, k (σ j) (w j) :=
    Matrix.det_apply' _
  simp_rw [hexpand]
  exact integrable_finsetSum _ fun σ _ =>
    (Integrable.fintype_prod (fun j => hk (σ j))).const_mul _

/-- A bounded test stays bounded after prediction in `eq:KMGmgsig`. -/
theorem kmg_abs_pathExpectation_le {s t : ℝ} (Q : PathLaw s t)
    (f : Path s t → ℝ) (hf : Measurable f) (C : ℝ) (h : ∀ X, |f X| ≤ C) :
    Integrable f Q.toMeasure ∧ |pathExpectation Q f| ≤ C := by
  refine ⟨(integrable_const C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall h), ?_⟩
  have hh := norm_integral_le_of_norm_le_const (μ := Q.toMeasure)
    (f := f) (Eventually.of_forall h)
  simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one,
    mul_one, pathExpectation] using hh

end GreensCDRP
