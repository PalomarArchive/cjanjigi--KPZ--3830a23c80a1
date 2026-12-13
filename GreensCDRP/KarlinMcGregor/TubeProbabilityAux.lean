module

public import GreensCDRP.KarlinMcGregor.TubeGeometry
public import GreensCDRP.KarlinMcGregor.CollisionSet
public import GreensCDRP.KarlinMcGregor.GridCellEvents
public import GreensCDRP.KarlinMcGregor.PositiveGridMass
public import GreensCDRP.Polymer.MixtureIntegralBounded
public import GreensCDRP.Frozen.KMG.KmgForwardNoncollisionEvent
public import GreensCDRP.Frozen.KMG.KmgBackwardNoncollisionEvent
public import GreensCDRP.Frozen.KMG.KmgIndependentLaw
public import GreensCDRP.Frozen.Assumptions.WeylChamber
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Algebra.Order.Field.Pi
import Mathlib.Tactic

/-! Auxiliary interval, collision, and mixture facts for `prop:KMG`. -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped ENNReal

/-- The convex hull intervals of the positive-volume sets in `prop:KMG`
have positive width and retain the separation of the sets. -/
theorem tube_hull_intervals {n : ℕ} (B : Fin n → Set ℝ) (K δ : ℝ)
    (hsep : ∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x + δ < y)
    (hB : ∀ i, B i ⊆ Icc (-K) K ∧ 0 < volume (B i)) :
    ∃ a b : Fin n → ℝ,
      (∀ i, B i ⊆ Icc (a i) (b i)) ∧
      (∀ i, -K ≤ a i ∧ a i < b i ∧ b i ≤ K) ∧
      (∀ i j, i < j → b i + δ ≤ a j) := by
  let a := fun i => sInf (B i)
  let b := fun i => sSup (B i)
  have hne (i) : (B i).Nonempty := nonempty_of_measure_ne_zero (hB i).2.ne'
  have hlo (i) : BddBelow (B i) := ⟨-K, fun _ hz => ((hB i).1 hz).1⟩
  have hhi (i) : BddAbove (B i) := ⟨K, fun _ hz => ((hB i).1 hz).2⟩
  have hsub (i) : B i ⊆ Icc (a i) (b i) :=
    subset_Icc_csInf_csSup (hlo i) (hhi i)
  refine ⟨a, b, hsub, ?_, ?_⟩
  · intro i
    have hab : a i ≤ b i := (hsub i (hne i).choose_spec).1.trans
      (hsub i (hne i).choose_spec).2
    have hwidth : a i < b i := by
      by_contra h
      have heq := le_antisymm hab (not_lt.mp h)
      have hsingle : B i ⊆ {a i} := by
        intro z hz
        exact (le_antisymm ((hsub i hz).2.trans_eq heq.symm) (hsub i hz).1)
      have hzero : volume (B i) = 0 := measure_mono_null hsingle (measure_singleton _)
      exact (hB i).2.ne' hzero
    exact ⟨le_csInf (hne i) (fun _ hz => ((hB i).1 hz).1), hwidth,
      csSup_le (hne i) (fun _ hz => ((hB i).1 hz).2)⟩
  · intro i j hij
    apply le_csInf (hne j)
    intro y hy
    apply (le_sub_iff_add_le).mp
    exact csSup_le (hne i) (fun x hx => (le_sub_iff_add_le).mpr (hsep i j hij x hx y hy).le)

/-- Strict order throughout the initial subinterval gives the forward
collision inequality of `prop:KMG`, including the endpoint of that interval. -/
theorem lt_kmgFirstCollisionTime_of_order {n : ℕ} {s t : ℝ}
    (r : ↥(Icc s t)) (X : Fin n → Path s t)
    (horder : ∀ u : ↥(Icc s t), u.1 ≤ r.1 → StrictMono (fun i => X i u)) :
    (r.1 : EReal) < kmgFirstCollisionTime X := by
  apply (kmg_firstCollision_gt_iff X r).2
  rintro ⟨u, hur, i, j, hij, heq⟩
  exact ((horder u hur).injective.ne hij) heq

/-- Independent positive-probability one-coordinate tube events have
positive product probability, as in the last step of `prop:KMG`. -/
theorem kmgIndependentLaw_pos_of_tubes {n : ℕ} {s t : ℝ}
    (Q : Fin n → PathLaw s t) (E : Fin n → Set (Path s t))
    (hE : ∀ i, 0 < (Q i).toMeasure (E i))
    (A : Set (Fin n → Path s t)) (hsub : Set.pi univ E ⊆ A) :
    0 < kmgIndependentLaw Q A := by
  apply lt_of_lt_of_le _ (measure_mono hsub)
  rw [kmgIndependentLaw, Measure.pi_pi]
  exact bot_lt_iff_ne_bot.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hE i).ne')

/-- A nonzero boundary measure has positive mass on a bounded interval,
as used when choosing the endpoint box in `prop:KMG`. -/
theorem exists_pos_boundary_interval (μ : Measure ℝ) (hμ : μ ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ 0 < μ (Icc (-K) K) := by
  have hcover : (⋃ k : ℕ, Icc (-(k : ℝ)) (k : ℝ)) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨k, hk⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨k, ⟨by linarith only [neg_abs_le x, hk],
      (le_abs_self x).trans hk.le⟩⟩
  have hpos : 0 < μ (⋃ k : ℕ, Icc (-(k : ℝ)) (k : ℝ)) := by
    rw [hcover]
    exact Measure.measure_univ_pos.mpr hμ
  obtain ⟨k, hk⟩ := exists_measure_pos_of_not_measure_iUnion_null hpos.ne'
  refine ⟨k + 1, by positivity, hk.trans_le (measure_mono ?_)⟩
  intro x hx
  constructor <;> linarith only [hx.1, hx.2]

/-- Integrating positive pinned tube probabilities on a positive-mass
boundary rectangle gives positive mixture probability in `prop:KMG`.
The bounded signed mixture formula supplies all real integrability guards. -/
theorem m2m_event_pos_of_boundary_rectangle
    (z : NormalizedGreenFunction) (β s t : ℝ) (h : s < t)
    (μ ζ : Measure ℝ) (Q : ℝ → ℝ → PathLaw s t) (M : PathLaw s t)
    (hM : IsM2MPolymer z β s t h μ ζ Q M)
    (hgreen : ∀ y x, 0 < greenFunction z β s y t x h)
    (A : Set (Path s t)) (hA : MeasurableSet A)
    (S T : Set ℝ) (hS : 0 < μ S) (hT : 0 < ζ T)
    (hpos : ∀ y ∈ S, ∀ x ∈ T, 0 < (Q y x).toMeasure A) :
    0 < M.toMeasure A := by
  let F : Path s t → ℝ := A.indicator (fun _ => 1)
  have hFm : Measurable F := measurable_const.indicator hA
  have hFb : ∃ C : ℝ, ∀ X, |F X| ≤ C := by
    refine ⟨1, fun X => ?_⟩
    change |A.indicator (fun _ => (1 : ℝ)) X| ≤ 1
    simpa only [Real.norm_eq_abs, abs_one] using
      (norm_indicator_le_norm_self (s := A) (f := fun _ => (1 : ℝ)) (a := X))
  have he (R : PathLaw s t) : (∫ X, F X ∂R.toMeasure) = (R.toMeasure A).toReal := by
    change (∫ X, A.indicator (1 : Path s t → ℝ) X ∂R.toMeasure) = _
    exact integral_indicator_one hA
  obtain ⟨_, _, hinner, houter, hformula⟩ :=
    integral_isM2MPolymer_of_bounded z β s t h μ ζ Q M hM F ⟨hFm, hFb⟩
  let f : ℝ → ℝ → ℝ := fun y x =>
    greenFunction z β s y t x h * ∫ X, F X ∂(Q y x).toMeasure
  have hf0 (y x) : 0 ≤ f y x := by
    dsimp only [f]
    rw [he]
    exact mul_nonneg (hgreen y x).le ENNReal.toReal_nonneg
  have hfpos (y) (hy : y ∈ S) (x) (hx : x ∈ T) : 0 < f y x := by
    dsimp only [f]
    rw [he]
    exact mul_pos (hgreen y x) (ENNReal.toReal_pos (hpos y hy x hx).ne'
      (measure_ne_top (Q y x).toMeasure A))
  -- For almost every starting endpoint in S, the inner integral is positive.
  have hsupport : μ S ≤ μ (Function.support (fun y => ∫ x, f y x ∂ζ)) := by
    apply measure_mono_ae
    filter_upwards [hinner] with y hy
    intro hyS
    apply ne_of_gt
    apply (integral_pos_iff_support_of_nonneg (hf0 y) hy).mpr
    exact hT.trans_le (measure_mono fun x hx => ne_of_gt (hfpos y hyS x hx))
  have hnum : 0 < ∫ y, ∫ x, f y x ∂ζ ∂μ :=
    (integral_pos_iff_support_of_nonneg (fun y => integral_nonneg (hf0 y)) houter).mpr
      (hS.trans_le hsupport)
  have hden : 0 < (measureToMeasurePartitionFunction z β s t h μ ζ).toReal :=
    ENNReal.toReal_pos hM.2.2.1.ne' hM.2.2.2.1.ne
  have hresult : 0 < (M.toMeasure A).toReal := by
    rw [← he M, hformula]
    exact mul_pos (inv_pos.mpr hden) hnum
  exact ENNReal.toReal_pos_iff.mp hresult |>.1

/-- A sufficiently fine uniform partition has at least two cells, as in
the mesh choice in `prop:KMG`. -/
theorem exists_short_tube_grid {s r : ℝ} (hsr : s < r) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (m : ℕ) (τ : Fin (m + 3) → ↥(Icc s r)), StrictMono τ ∧
      (τ 0).1 = s ∧ (τ (Fin.last (m + 2))).1 = r ∧
      ∀ j : Fin (m + 2), (τ j.succ).1 - (τ j.castSucc).1 < ρ := by
  obtain ⟨m, hm⟩ := exists_nat_gt ((r - s) / ρ)
  let d := (r - s) / (m + 2 : ℕ)
  have hden : (0 : ℝ) < (m + 2 : ℕ) := by positivity
  have hd : 0 < d := div_pos (sub_pos.mpr hsr) hden
  have hlength : (m + 2 : ℕ) * d = r - s := mul_div_cancel₀ _ hden.ne'
  have hdρ : d < ρ := by
    apply (div_lt_iff₀ hden).mpr
    have hh := (div_lt_iff₀ hρ).mp hm
    have hm2 : (m : ℝ) < (m + 2 : ℕ) := by norm_num
    exact hh.trans (by nlinarith only [hm2, hρ])
  let τ : Fin (m + 3) → ↥(Icc s r) := fun j =>
    ⟨s + j.1 * d, by
      have hj : (j.1 : ℝ) ≤ (m + 2 : ℕ) := by exact_mod_cast Nat.le_of_lt_succ j.2
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd.le)
      · have hh := mul_le_mul_of_nonneg_right hj hd.le
        linarith only [hh, hlength]⟩
  refine ⟨m, τ, ?_, by simp only [τ, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero], ?_, ?_⟩
  · intro i j hij
    change s + (i.1 : ℝ) * d < s + (j.1 : ℝ) * d
    exact add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hd) s
  · change s + (m + 2 : ℕ) * d = r
    linarith only [hlength]
  · intro j
    change (s + (j.1 + 1 : ℕ) * d) - (s + (j.1 : ℝ) * d) < ρ
    push_cast
    linarith only [hdρ]

/-- Finitely many initial gaps and interval widths admit the common tube
radius required in `prop:KMG`. -/
theorem exists_tube_radius {n : ℕ} (y a b : Fin n → ℝ) (δ : ℝ)
    (hy : StrictMono y) (hab : ∀ i, a i < b i) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < δ / 4 ∧
      (∀ i, 8 * ε < b i - a i) ∧
      (∀ i j, i < j → y i + 8 * ε < y j) := by
  obtain ⟨w, hw, hwidth⟩ := Pi.exists_forall_pos_add_lt
    (x := fun _ : Fin n => (0 : ℝ)) (y := fun i => b i - a i)
    (fun i => sub_pos.mpr (hab i))
  obtain ⟨g, hg, hgap⟩ := Pi.exists_forall_pos_add_lt
    (x := fun p : {p : Fin n × Fin n // p.1 < p.2} => y p.1.1)
    (y := fun p => y p.1.2) (fun p => hy p.2)
  let ε := min (δ / 8) (min (w / 16) (g / 16))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have heδ : ε ≤ δ / 8 := min_le_left _ _
  have hew : ε ≤ w / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have heg : ε ≤ g / 16 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε, by linarith only [heδ, hδ], ?_, ?_⟩
  · intro i
    have hi := hwidth i
    linarith only [hi, hew, hw]
  · intro i j hij
    have hij' := hgap ⟨(i, j), hij⟩
    linarith only [hij', heg, hg]

/-- The simultaneous centered-cell event in the tube proof of `prop:KMG`. -/
def tubeCellEvent {s t ε : ℝ} {m : ℕ}
    (τ : Fin (m + 1) → ↥(Icc s t)) (hτ : StrictMono τ) : Set (Path s t) :=
  {X | ∀ j : Fin m, restrictPath (τ j.castSucc).2.1 (τ j.succ).2.2 X ∈
    centeredCellEvent (show (τ j.castSucc).1 < (τ j.succ).1 from
      hτ Fin.castSucc_lt_succ) ε}

/-- Centered oscillation on the finitely many cells in `prop:KMG` is a
measurable path event. -/
theorem measurableSet_tubeCellEvent {s t ε : ℝ} {m : ℕ}
    (τ : Fin (m + 1) → ↥(Icc s t)) (hτ : StrictMono τ) :
    MeasurableSet (tubeCellEvent (ε := ε) τ hτ) := by
  simp only [tubeCellEvent, ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  exact (measurableSet_centeredCellEvent _ ε).preimage
    (measurable_restrictPath (τ j.castSucc).2.1 (τ j.succ).2.2)

/-- C12 and C13 of the `prop:KMG` tube proof give a uniform positive
probability for a bounded grid product and all its short-cell events.
The initial grid coordinate is supplied by the pinned law. -/
theorem p2p_forward_grid_cells_uniform_pos
    {z : NormalizedGreenFunction} {s r t β L ε : ℝ}
    (hsr : s < r) (hrt : r < t) {m : ℕ}
    (τ : Fin (m + 2) → ↥(Icc s t)) (hτ : StrictMono τ)
    (hs : (τ 0).1 = s) (hr : (τ (Fin.last (m + 1))).1 = r)
    (D : Fin (m + 1) → Set ℝ)
    (hD : ∀ j, MeasurableSet (D j) ∧ D j ⊆ Icc (-L) L ∧ 0 < volume (D j))
    (hmass : ∀ (k : ℕ) (σ : Fin k → ↥(Ioo s t)), StrictMono σ →
      ∀ B : Fin k → Set ℝ,
        (∀ j, MeasurableSet (B j) ∧ B j ⊆ Icc (-L) L ∧ 0 < volume (B j)) →
        ∃ c : ℝ≥0∞, 0 < c ∧ ∀ x ∈ Icc (-L) L, ∀ y ∈ Icc (-L) L,
          ∀ Q : PathLaw s t, IsP2PPolymer z β s y t x (hsr.trans hrt) Q →
          c ≤ Q.toMeasure {X | ∀ j, X ⟨(σ j).1, (σ j).2.1.le, (σ j).2.2.le⟩ ∈ B j})
    (hcells : ∀ (x y : ℝ) (Q : PathLaw s t),
      IsP2PPolymer z β s y t x (hsr.trans hrt) Q →
      ∀ A : Set (Fin (m + 2) → ℝ), MeasurableSet A →
        A ⊆ Set.pi univ (fun _ => Icc (-L) L) →
        (1 / 2 : ℝ≥0∞) ^ (m + 1) * Q.toMeasure {X | pathGrid τ X ∈ A} ≤
          Q.toMeasure ({X | pathGrid τ X ∈ A} ∩ tubeCellEvent (ε := ε) τ hτ))
    (hpins : ∀ (x y : ℝ) (Q : PathLaw s t),
      IsP2PPolymer z β s y t x (hsr.trans hrt) Q →
      Q.toMeasure {X | X ⟨s, le_rfl, (hsr.trans hrt).le⟩ = y} = 1)
    (y : ℝ) (hy : y ∈ Icc (-L) L) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ x ∈ Icc (-L) L, ∀ Q : PathLaw s t,
      IsP2PPolymer z β s y t x (hsr.trans hrt) Q →
      c ≤ Q.toMeasure
        ({X | pathGrid τ X ∈ Set.pi univ (Fin.cons ({y} : Set ℝ) D)} ∩
          tubeCellEvent (ε := ε) τ hτ) := by
  let σ : Fin (m + 1) → ↥(Ioo s t) := fun j =>
    ⟨(τ j.succ).1, by
      constructor
      · exact lt_of_eq_of_lt hs.symm (hτ (Fin.succ_pos j))
      · exact lt_of_le_of_lt (by rw [← hr]; exact hτ.monotone (Fin.le_last _)) hrt⟩
  have hσ : StrictMono σ := fun _ _ hij => hτ (Fin.succ_lt_succ_iff.mpr hij)
  obtain ⟨c, hc, hmass⟩ := hmass (m + 1) σ hσ D hD
  refine ⟨(1 / 2 : ℝ≥0∞) ^ (m + 1) * c, ?_, ?_⟩
  · exact bot_lt_iff_ne_bot.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) hc.ne')
  · intro x hx Q hQ
    let A : Set (Fin (m + 2) → ℝ) := Set.pi univ (Fin.cons ({y} : Set ℝ) D)
    have hA : MeasurableSet A := by
      apply MeasurableSet.univ_pi
      intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · exact measurableSet_singleton y
      · exact (hD j).1
    have hAK : A ⊆ Set.pi univ (fun _ => Icc (-L) L) := by
      intro w hw j _
      refine Fin.cases ?_ (fun j => ?_) j
      · have hw0 : w 0 = y := hw 0 (mem_univ _)
        exact hw0 ▸ hy
      · exact (hD j).2.1 (hw j.succ (mem_univ _))
    have hpin : ∀ᵐ X ∂Q.toMeasure, X ⟨s, le_rfl, (hsr.trans hrt).le⟩ = y :=
      (mem_ae_iff_prob_eq_one
        (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet).mpr
        (hpins x y Q hQ)
    have heq : Q.toMeasure {X | pathGrid τ X ∈ A} =
        Q.toMeasure {X | ∀ j, X ⟨(σ j).1, (σ j).2.1.le, (σ j).2.2.le⟩ ∈ D j} := by
      apply measure_congr
      filter_upwards [hpin] with X hX
      have hs' : τ 0 = ⟨s, le_rfl, (hsr.trans hrt).le⟩ := Subtype.ext hs
      simp only [A, mem_univ_pi, pathGrid, Fin.forall_fin_succ,
        Fin.cons_zero, Fin.cons_succ, mem_singleton_iff, hs', hX, true_and]
      rfl
    apply le_trans (mul_le_mul_right (hmass x hx y hy Q hQ) _)
    rw [← heq]
    exact hcells x y Q hQ A hA hAK

/-- The center line used in `prop:KMG` remains in any interval containing
both prescribed heights. -/
theorem tubeLine_mem_Icc {s v a b : ℝ} (h : s < v) (y c : ℝ)
    (hy : y ∈ Icc a b) (hc : c ∈ Icc a b) (u : ↥(Icc s v)) :
    tubeLine h y c u ∈ Icc a b := by
  have hp : 0 ≤ (v - u.1) / (v - s) :=
    div_nonneg (sub_nonneg.mpr u.2.2) (sub_pos.mpr h).le
  have hq : 0 ≤ (u.1 - s) / (v - s) :=
    div_nonneg (sub_nonneg.mpr u.2.1) (sub_pos.mpr h).le
  have hsum : (v - u.1) / (v - s) + (u.1 - s) / (v - s) = 1 := by
    rw [← add_div]
    have he : v - u.1 + (u.1 - s) = v - s := by ring
    rw [he, div_self (sub_pos.mpr h).ne']
  exact convex_Icc a b hy hc hp hq hsum

/-- A bounded Borel grid for the forward tubes in `prop:KMG`. Narrow
constraints stop at the penultimate point; the last factor is the whole
prescribed Borel set. Oscillation on every cell forces strict order. -/
theorem forward_tube_grid_sets {n m : ℕ} {s r t K δ ε L : ℝ}
    (hsr : s < r) (hrt : r < t) (hε : 0 < ε) (hεδ : ε < δ / 4)
    (y a b : Fin n → ℝ) (B : Fin n → Set ℝ)
    (hy : ∀ i j, i < j → y i + 8 * ε < y j)
    (hwidth : ∀ i, 8 * ε < b i - a i)
    (hsep : ∀ i j, i < j → b i + δ ≤ a j)
    (hB : ∀ i, MeasurableSet (B i) ∧ B i ⊆ Icc (a i) (b i) ∧
      B i ⊆ Icc (-K) K ∧ 0 < volume (B i))
    (hyL : ∀ i, y i ∈ Icc (-L) L)
    (hcL : ∀ i, (a i + b i) / 2 ∈ Icc (-L) L)
    (hKL : K ≤ L + ε)
    (τ : Fin (m + 3) → ↥(Icc s r)) (hτ : StrictMono τ)
    (hs : (τ 0).1 = s) (hr : (τ (Fin.last (m + 2))).1 = r) :
    let γ : Fin (m + 3) → ↥(Icc s t) := fun j =>
      ⟨(τ j).1, (τ j).2.1, (τ j).2.2.trans hrt.le⟩
    let hγ : StrictMono γ := fun _ _ hij => hτ hij
    ∃ D : Fin n → Fin (m + 2) → Set ℝ,
      (∀ i j, MeasurableSet (D i j) ∧ D i j ⊆ Icc (-(L + ε)) (L + ε) ∧
        0 < volume (D i j)) ∧
      (∀ X : Fin n → Path s t,
        (∀ i, pathGrid γ (X i) ∈ Set.pi univ (Fin.cons ({y i} : Set ℝ) (D i)) ∧
          X i ∈ tubeCellEvent (ε := ε) γ hγ) →
        X ∈ kmgForwardNoncollisionEvent ⟨r, hsr.le, hrt.le⟩ B) := by
  let v := (τ (Fin.last (m + 1)).castSucc).1
  have hsv : s < v := lt_of_eq_of_lt hs.symm (hτ (by exact_mod_cast Nat.succ_pos m))
  have hvr : v < r := lt_of_lt_of_eq (hτ (Fin.castSucc_lt_succ (i := Fin.last (m + 1)))) hr
  let σ : Fin (m + 2) → ↥(Icc s v) := fun j =>
    ⟨(τ j.castSucc).1, (τ j.castSucc).2.1, hτ.monotone (by exact_mod_cast Fin.le_last j)⟩
  have hσ : StrictMono σ := fun _ _ hij => hτ (Fin.castSucc_lt_castSucc_iff.mpr hij)
  let c := fun i => (a i + b i) / 2
  let N : Fin n → Fin (m + 1) → Set ℝ := fun i j =>
    Ioo (tubeLine hsv (y i) (c i) (σ j.succ) - ε)
      (tubeLine hsv (y i) (c i) (σ j.succ) + ε)
  let D : Fin n → Fin (m + 2) → Set ℝ := fun i => Fin.snoc (N i) (B i)
  let γ : Fin (m + 3) → ↥(Icc s t) := fun j =>
    ⟨(τ j).1, (τ j).2.1, (τ j).2.2.trans hrt.le⟩
  have hγ : StrictMono γ := fun _ _ hij => hτ hij
  refine ⟨D, ?_, ?_⟩
  · intro i j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [D, Fin.snoc_last] using
        ⟨(hB i).1, (hB i).2.2.1.trans (Icc_subset_Icc (by linarith only [hKL]) hKL),
          (hB i).2.2.2⟩
    · simp only [D, Fin.snoc_castSucc]
      have hline := tubeLine_mem_Icc hsv (y i) (c i) (hyL i) (hcL i) (σ j.succ)
      refine ⟨measurableSet_Ioo, ?_, ?_⟩
      · intro w hw
        constructor <;> linarith only [hw.1, hw.2, hline.1, hline.2]
      · rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith only [hε])
  · intro X hX
    let U : Fin n → Path s r := fun i => restrictPath le_rfl hrt.le (X i)
    have hp (i) : U i ⟨s, le_rfl, hsr.le⟩ = y i := by
      have hh := (hX i).1 0 (mem_univ _)
      change X i (γ 0) = y i at hh
      have hs' : γ 0 = ⟨s, le_rfl, (hsr.trans hrt).le⟩ := Subtype.ext hs
      rw [hs'] at hh
      exact hh
    have hg (i) (j : Fin (m + 2)) (hj : j ≠ 0) :
        |restrictPath le_rfl hvr.le (U i) (σ j) -
          tubeLine hsv (y i) (c i) (σ j)| < ε := by
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hj
      have hh := (hX i).1 j.castSucc.succ (mem_univ _)
      change X i (γ j.castSucc.succ) ∈
        (Fin.snoc (N i) (B i) : Fin (m + 2) → Set ℝ) j.castSucc at hh
      rw [Fin.snoc_castSucc] at hh
      apply abs_lt.mpr
      change -ε < X i (γ j.castSucc.succ) - tubeLine hsv (y i) (c i) (σ j.succ) ∧
        X i (γ j.castSucc.succ) - tubeLine hsv (y i) (c i) (σ j.succ) < ε
      change tubeLine hsv (y i) (c i) (σ j.succ) - ε < X i (γ j.castSucc.succ) ∧
        X i (γ j.castSucc.succ) < tubeLine hsv (y i) (c i) (σ j.succ) + ε at hh
      constructor <;> linarith only [hh.1, hh.2]
    have ho (i) (j : Fin (m + 1)) := (hX i).2 j.castSucc
    have hf (i) (p q : ↥(Icc v r)) :
        |centeredPath hvr (restrictPath hsv.le le_rfl (U i)) p -
          centeredPath hvr (restrictPath hsv.le le_rfl (U i)) q| < ε := by
      let p' : ↥(Icc v (τ (Fin.last (m + 2))).1) :=
        ⟨p.1, p.2.1, p.2.2.trans_eq hr.symm⟩
      let q' : ↥(Icc v (τ (Fin.last (m + 2))).1) :=
        ⟨q.1, q.2.1, q.2.2.trans_eq hr.symm⟩
      have hh := (hX i).2 (Fin.last (m + 1)) p' q'
      dsimp only [centeredPath, restrictPath, ContinuousMap.comp_apply,
        ContinuousMap.coe_mk, γ, U, p', q'] at hh ⊢
      simpa only [Fin.succ_last, hr] using hh
    have he (i) : U i ⟨r, hsr.le, le_rfl⟩ ∈ B i := by
      have hh := (hX i).1 (Fin.last (m + 2)) (mem_univ _)
      have hr' : γ (Fin.last (m + 2)) = ⟨r, hsr.le, hrt.le⟩ := Subtype.ext hr
      simp only [Fin.cons_last, D, Fin.snoc_last] at hh
      change X i (γ (Fin.last (m + 2))) ∈ B i at hh
      rw [hr'] at hh
      exact hh
    have hord := ordered_tube_inclusion hsv hvr hε hεδ U y a b B
      (fun i => (hB i).2.1) hwidth hsep hy σ hσ hs rfl hp hg ho hf he
    exact ⟨he, lt_kmgFirstCollisionTime_of_order ⟨r, hsr.le, hrt.le⟩ X
      (fun u hu => hord.2.2.2 ⟨u.1, u.2.1, hu⟩)⟩

/-- The terminal-pin version of the C12--C13 multiplication step in
`prop:KMG`, for a grid running from the observation time to the terminal time. -/
theorem p2p_backward_grid_cells_uniform_pos
    {z : NormalizedGreenFunction} {s r t β L ε : ℝ}
    (hsr : s < r) (hrt : r < t) {m : ℕ}
    (τ : Fin (m + 2) → ↥(Icc s t)) (hτ : StrictMono τ)
    (hr : (τ 0).1 = r) (ht : (τ (Fin.last (m + 1))).1 = t)
    (D : Fin (m + 1) → Set ℝ)
    (hD : ∀ j, MeasurableSet (D j) ∧ D j ⊆ Icc (-L) L ∧ 0 < volume (D j))
    (hmass : ∀ (k : ℕ) (σ : Fin k → ↥(Ioo s t)), StrictMono σ →
      ∀ B : Fin k → Set ℝ,
        (∀ j, MeasurableSet (B j) ∧ B j ⊆ Icc (-L) L ∧ 0 < volume (B j)) →
        ∃ c : ℝ≥0∞, 0 < c ∧ ∀ x ∈ Icc (-L) L, ∀ y ∈ Icc (-L) L,
          ∀ Q : PathLaw s t, IsP2PPolymer z β s y t x (hsr.trans hrt) Q →
          c ≤ Q.toMeasure {X | ∀ j, X ⟨(σ j).1, (σ j).2.1.le, (σ j).2.2.le⟩ ∈ B j})
    (hcells : ∀ (x y : ℝ) (Q : PathLaw s t),
      IsP2PPolymer z β s y t x (hsr.trans hrt) Q →
      ∀ A : Set (Fin (m + 2) → ℝ), MeasurableSet A →
        A ⊆ Set.pi univ (fun _ => Icc (-L) L) →
        (1 / 2 : ℝ≥0∞) ^ (m + 1) * Q.toMeasure {X | pathGrid τ X ∈ A} ≤
          Q.toMeasure ({X | pathGrid τ X ∈ A} ∩ tubeCellEvent (ε := ε) τ hτ))
    (hpins : ∀ (x y : ℝ) (Q : PathLaw s t),
      IsP2PPolymer z β s y t x (hsr.trans hrt) Q →
      Q.toMeasure {X | X ⟨t, (hsr.trans hrt).le, le_rfl⟩ = x} = 1)
    (x : ℝ) (hx : x ∈ Icc (-L) L) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ y ∈ Icc (-L) L, ∀ Q : PathLaw s t,
      IsP2PPolymer z β s y t x (hsr.trans hrt) Q →
      c ≤ Q.toMeasure
        ({X | pathGrid τ X ∈ Set.pi univ (Fin.snoc D ({x} : Set ℝ))} ∩
          tubeCellEvent (ε := ε) τ hτ) := by
  let σ : Fin (m + 1) → ↥(Ioo s t) := fun j =>
    ⟨(τ j.castSucc).1,
      hsr.trans_le (hr.symm.le.trans (hτ.monotone (Fin.zero_le _))),
      lt_of_lt_of_eq (hτ (Fin.castSucc_lt_last j)) ht⟩
  have hσ : StrictMono σ := fun _ _ hij => hτ (Fin.castSucc_lt_castSucc_iff.mpr hij)
  obtain ⟨c, hc, hmass⟩ := hmass (m + 1) σ hσ D hD
  refine ⟨(1 / 2 : ℝ≥0∞) ^ (m + 1) * c,
    bot_lt_iff_ne_bot.mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) hc.ne'), ?_⟩
  intro y hy Q hQ
  let A : Set (Fin (m + 2) → ℝ) := Set.pi univ (Fin.snoc D ({x} : Set ℝ))
  have hA : MeasurableSet A := by
    apply MeasurableSet.univ_pi
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [Fin.snoc_last] using measurableSet_singleton x
    · simpa only [Fin.snoc_castSucc] using (hD j).1
  have hAK : A ⊆ Set.pi univ (fun _ => Icc (-L) L) := by
    intro w hw j _
    refine Fin.lastCases ?_ (fun j => ?_) j
    · have hw0 : w (Fin.last (m + 1)) = x := by
        simpa only [Fin.snoc_last, mem_singleton_iff] using hw (Fin.last (m + 1)) (mem_univ _)
      exact hw0 ▸ hx
    · exact (hD j).2.1 (by simpa only [Fin.snoc_castSucc] using hw j.castSucc (mem_univ _))
  have hpin : ∀ᵐ X ∂Q.toMeasure, X ⟨t, (hsr.trans hrt).le, le_rfl⟩ = x :=
    (mem_ae_iff_prob_eq_one
      (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet).mpr
      (hpins x y Q hQ)
  have heq : Q.toMeasure {X | pathGrid τ X ∈ A} =
      Q.toMeasure {X | ∀ j, X ⟨(σ j).1, (σ j).2.1.le, (σ j).2.2.le⟩ ∈ D j} := by
    apply measure_congr
    filter_upwards [hpin] with X hX
    have ht' : τ (Fin.last (m + 1)) = ⟨t, (hsr.trans hrt).le, le_rfl⟩ := Subtype.ext ht
    simp only [A, mem_univ_pi, pathGrid, Fin.forall_iff_castSucc,
      Fin.snoc_last, Fin.snoc_castSucc, mem_singleton_iff, ht', hX, true_and]
    rfl
  apply le_trans (mul_le_mul_right (hmass x hx y hy Q hQ) _)
  rw [← heq]
  exact hcells x y Q hQ A hA hAK

/-- Reverse the observation clock for the mirrored tube construction in
`prop:KMG`, keeping the spatial coordinates unchanged. -/
def tubeReversePath {s t : ℝ} (X : Path s t) : Path (-t) (-s) :=
  ⟨fun u => X ⟨-u.1, by linarith only [u.2.2], by linarith only [u.2.1]⟩, by fun_prop⟩

/-- Reversing the forward avoidance event gives the last-collision event
of E4 in `prop:KMG` on the original clock. -/
theorem kmgBackwardEvent_of_tubeReverse {n : ℕ} {s t : ℝ}
    (r : ↥(Icc s t)) (B : Fin n → Set ℝ) (X : Fin n → Path s t)
    (hf : (fun i => tubeReversePath (X i)) ∈
      kmgForwardNoncollisionEvent ⟨-r.1, neg_le_neg r.2.2, neg_le_neg r.2.1⟩ B) :
    X ∈ kmgBackwardNoncollisionEvent r B := by
  refine ⟨fun i => ?_, ?_⟩
  · simpa only [tubeReversePath, ContinuousMap.coe_mk, neg_neg] using hf.1 i
  · -- E4 observes [r,t], which becomes [-t,-r] on the reversed clock.
    apply (kmgLastCollisionTime_lt_iff X).2
    rintro ⟨u, hru, i, j, hij, heq⟩
    have hnone := (kmg_firstCollision_gt_iff (fun i => tubeReversePath (X i))
      ⟨-r.1, neg_le_neg r.2.2, neg_le_neg r.2.1⟩).1 hf.2
    apply hnone
    refine ⟨⟨-u.1, neg_le_neg u.2.2, neg_le_neg u.2.1⟩, neg_le_neg hru,
      i, j, hij, ?_⟩
    simpa only [tubeReversePath, ContinuousMap.coe_mk, neg_neg] using heq

end GreensCDRP

end
