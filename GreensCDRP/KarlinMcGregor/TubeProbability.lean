module

public import GreensCDRP.KarlinMcGregor.TubeProbabilityAux
import GreensCDRP.Chaos.Positivity.Positive
import GreensCDRP.Polymer.EndpointSupport
import Mathlib.Tactic

/-! Positive ordered tube probabilities in `prop:KMG`. -/

@[expose] public section

namespace GreensCDRP

open Filter MeasureTheory ProbabilityTheory Set Topology PathLaws
open scoped ENNReal
universe u

private theorem backward_tube_grid_sets {n m : ℕ} {s r t K δ ε L : ℝ}
    (hsr : s < r) (hrt : r < t) (hε : 0 < ε) (hεδ : ε < δ / 4)
    (x a b : Fin n → ℝ) (B : Fin n → Set ℝ)
    (hx : ∀ i j, i < j → x i + 8 * ε < x j)
    (hwidth : ∀ i, 8 * ε < b i - a i)
    (hsep : ∀ i j, i < j → b i + δ ≤ a j)
    (hB : ∀ i, MeasurableSet (B i) ∧ B i ⊆ Icc (a i) (b i) ∧
      B i ⊆ Icc (-K) K ∧ 0 < volume (B i))
    (hxL : ∀ i, x i ∈ Icc (-L) L)
    (hcL : ∀ i, (a i + b i) / 2 ∈ Icc (-L) L) (hKL : K ≤ L + ε)
    (τ : Fin (m + 3) → ↥(Icc (-t) (-r))) (hτ : StrictMono τ)
    (ht : (τ 0).1 = -t) (hr : (τ (Fin.last (m + 2))).1 = -r) :
    let γ : Fin (m + 3) → ↥(Icc s t) := fun j =>
      ⟨-(τ j.rev).1, by linarith only [(τ j.rev).2.2, hsr],
        by linarith only [(τ j.rev).2.1]⟩
    let hγ : StrictMono γ := fun _ _ hij => neg_lt_neg (hτ (Fin.rev_lt_rev.mpr hij))
    ∃ D : Fin n → Fin (m + 2) → Set ℝ,
      (∀ i j, MeasurableSet (D i j) ∧ D i j ⊆ Icc (-(L + ε)) (L + ε) ∧
        0 < volume (D i j)) ∧
      (∀ X : Fin n → Path s t,
        (∀ i, pathGrid γ (X i) ∈ Set.pi univ (Fin.snoc (D i) ({x i} : Set ℝ)) ∧
          X i ∈ tubeCellEvent (ε := ε) γ hγ) →
        X ∈ kmgBackwardNoncollisionEvent ⟨r, hsr.le, hrt.le⟩ B) := by
  let γ : Fin (m + 3) → ↥(Icc s t) := fun j =>
    ⟨-(τ j.rev).1, by linarith only [(τ j.rev).2.2, hsr],
      by linarith only [(τ j.rev).2.1]⟩
  have hγ : StrictMono γ := fun _ _ hij => neg_lt_neg (hτ (Fin.rev_lt_rev.mpr hij))
  obtain ⟨D, hD, hgeometry⟩ := forward_tube_grid_sets (neg_lt_neg hrt) (neg_lt_neg hsr)
    hε hεδ x a b B hx hwidth hsep hB hxL hcL hKL τ hτ ht hr
  refine ⟨fun i j => D i j.rev, fun i j => hD i j.rev, ?_⟩
  intro X hX
  apply kmgBackwardEvent_of_tubeReverse ⟨r, hsr.le, hrt.le⟩ B X
  apply hgeometry
  intro i
  constructor
  · intro j _
    refine Fin.cases ?_ (fun j => ?_) j
    · have hh := (hX i).1 (Fin.last (m + 2)) (mem_univ _)
      simpa only [pathGrid, tubeReversePath, ContinuousMap.coe_mk, γ,
        Fin.rev_last, Fin.snoc_last, Fin.cons_zero, neg_neg] using hh
    · have hh := (hX i).1 j.rev.castSucc (mem_univ _)
      simpa only [pathGrid, tubeReversePath, ContinuousMap.coe_mk, γ,
        Fin.rev_castSucc, Fin.snoc_castSucc, Fin.rev_rev, Fin.cons_succ, neg_neg] using hh
  · intro j p q
    let p' : ↥(Icc (γ j.rev.castSucc).1 (γ j.rev.succ).1) :=
      ⟨-p.1, by simpa only [γ, Fin.rev_castSucc, Fin.rev_rev] using neg_le_neg p.2.2,
        by simpa only [γ, Fin.rev_succ, Fin.rev_rev] using neg_le_neg p.2.1⟩
    let q' : ↥(Icc (γ j.rev.castSucc).1 (γ j.rev.succ).1) :=
      ⟨-q.1, by simpa only [γ, Fin.rev_castSucc, Fin.rev_rev] using neg_le_neg q.2.2,
        by simpa only [γ, Fin.rev_succ, Fin.rev_rev] using neg_le_neg q.2.1⟩
    have hh := (hX i).2 j.rev p' q'
    -- A reversed cell has the same centered fluctuation, with its endpoints exchanged.
    convert hh using 1
    dsimp only [centeredPath, restrictPath, tubeReversePath, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, γ, p', q']
    simp only [Fin.rev_castSucc, Fin.rev_succ, Fin.rev_rev]
    have hden : -(τ j.castSucc).1 - -(τ j.succ).1 =
        (τ j.succ).1 - (τ j.castSucc).1 := by ring
    rw [hden]
    congr 1
    ring


/-- The forward tubes of `prop:KMG` have positive probability for bounded
separated Borel factors of positive volume. -/
theorem kmg_forward_tube_pos_ae
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ), 0 < n →
      ∀ (s r t β : ℝ) (hsr : s < r) (hrt : r < t)
        (B : Fin n → Set ℝ) (K δ : ℝ),
      0 < K → 0 < δ →
      (∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x + δ < y) →
      (∀ i, MeasurableSet (B i) ∧ B i ⊆ Icc (-K) K ∧ 0 < volume (B i)) →
      ∀ (ζ : ↥icm) (y : Fin n → ℝ), y ∈ weylChamber n →
      ∀ Q : Fin n → PathLaw s t,
        (∀ i, ∃ R, IsM2MPolymer (Z ω) β s t (hsr.trans hrt)
          (Measure.dirac (y i)) ζ.1 R (Q i)) →
        0 < (kmgIndependentLaw Q) (kmgForwardNoncollisionEvent ⟨r, hsr.le, hrt.le⟩ B) := by
  classical
  -- Fix the grid, cell, pin, and positivity estimates on a common event.
  filter_upwards [p2p_grid_mass_uniform_pos Ω P W hW Z hZ,
    p2p_grid_cell_oscillation Ω P W hW Z hZ,
    isP2PPolymer_pins_ae Ω P W hW Z hZ,
    isRnField_ae_positive Ω P W hW Z hZ] with ω hmass hcells hpins hz
  intro n _hn s r t β hsr hrt B K δ hK hδ hsep hB ζ y hy Q hQ
  -- Choose the hulls and a common radius preserving every particle gap.
  obtain ⟨a, b, hsub, hab, habsep⟩ :=
    tube_hull_intervals B K δ hsep (fun i => (hB i).2)
  obtain ⟨ε, hε, hεδ, hwidth, hygap⟩ :=
    exists_tube_radius y a b δ hy (fun i => (hab i).2.1) hδ
  -- Enlarge one compact endpoint box to contain all tubes and positive boundary mass.
  obtain ⟨Kb, hKb, hboundary⟩ := exists_pos_boundary_interval ζ.1 ζ.2.1
  let L := K + Kb + (∑ i, |y i|) + 1
  have hsum : 0 ≤ ∑ i, |y i| := Finset.sum_nonneg (fun i _ => abs_nonneg (y i))
  have hL : 0 < L := by dsimp only [L]; linarith only [hK, hKb, hsum]
  have hKL : K ≤ L := by dsimp only [L]; linarith only [hKb, hsum]
  have hKbL : Kb ≤ L + ε := by dsimp only [L]; linarith only [hK, hsum, hε]
  have hyL (i) : y i ∈ Icc (-L) L := by
    have hi : |y i| ≤ ∑ j, |y j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (y j)) (Finset.mem_univ i)
    constructor <;> dsimp only [L] <;>
      linarith only [hi, neg_abs_le (y i), le_abs_self (y i), hK, hKb]
  have hcL (i) : (a i + b i) / 2 ∈ Icc (-L) L := by
    have hi := hab i
    constructor <;> linarith only [hi.1, hi.2.1, hi.2.2, hKL]
  have hyLε (i) : y i ∈ Icc (-(L + ε)) (L + ε) :=
    Icc_subset_Icc (by linarith only [hε]) (by linarith only [hε]) (hyL i)
  obtain ⟨ρ, hρ, hshort⟩ := hcells s t β (L + ε) ε (hsr.trans hrt)
    (by linarith only [hL, hε]) hε
  obtain ⟨m, τ, hτ, hs, hr, hmesh⟩ := exists_short_tube_grid hsr ρ hρ
  let γ : Fin (m + 3) → ↥(Icc s t) := fun j =>
    ⟨(τ j).1, (τ j).2.1, (τ j).2.2.trans hrt.le⟩
  have hγ : StrictMono γ := fun _ _ hij => hτ hij
  -- The last grid factor is B_i, with no narrow-line constraint there.
  obtain ⟨D, hD, hgeometry⟩ := forward_tube_grid_sets hsr hrt hε hεδ y a b B hygap
    hwidth habsep (fun i => ⟨(hB i).1, hsub i, (hB i).2⟩) hyL hcL
    (hKL.trans (by linarith only [hε])) τ hτ hs hr
  let E : Fin n → Set (Path s t) := fun i =>
    {X | pathGrid γ X ∈ Set.pi univ (Fin.cons ({y i} : Set ℝ) (D i))} ∩
      tubeCellEvent (ε := ε) γ hγ
  have hEm (i) : MeasurableSet (E i) := by
    apply MeasurableSet.inter _ (measurableSet_tubeCellEvent γ hγ)
    apply MeasurableSet.preimage _ (Measurable.of_eval (fun j =>
      (continuous_eval_const (γ j)).measurable))
    apply MeasurableSet.univ_pi
    intro j
    exact Fin.cases (measurableSet_singleton (y i)) (fun j => (hD i j).1) j
  -- C12 and C13 give a positive lower bound uniformly over the compact outer endpoints.
  have hEpos (i) : 0 < (Q i).toMeasure (E i) := by
    obtain ⟨R, hR⟩ := hQ i
    obtain ⟨c, hc, hbound⟩ := p2p_forward_grid_cells_uniform_pos hsr hrt γ hγ hs hr
      (D i) (hD i) (hmass s t β (L + ε) (hsr.trans hrt) (by linarith only [hL, hε]))
      (fun x y Q hQ A hA hAK => hshort (m + 2) γ hγ hmesh x y Q hQ A hA hAK)
      (fun x y Q hQ => (hpins β s y t x (hsr.trans hrt) Q hQ).1) (y i) (hyLε i)
    refine m2m_event_pos_of_boundary_rectangle (Z ω) β s t (hsr.trans hrt)
      (Measure.dirac (y i)) ζ.1 R (Q i) hR
      ?_ (E i) (hEm i) {y i} (Icc (-Kb) Kb) (by simp) hboundary ?_
    · intro y x
      change 0 < heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), (hsr.trans hrt).le⟩, β)
      apply mul_pos _ (hz s y t x β (hsr.trans hrt).le)
      have htime : 0 < t - s := sub_pos.mpr (hsr.trans hrt)
      rw [heat, indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr (hsr.trans hrt))), mul_one]
      positivity
    · intro w hw x hx
      have hw' : w = y i := hw
      subst w
      exact hc.trans_le (hbound x
        (Icc_subset_Icc (by linarith only [hKbL]) hKbL hx) (R (y i) x) (hR.2.1 _ _))
  -- Independent coordinate tubes lie in the prescribed collision-free event.
  apply kmgIndependentLaw_pos_of_tubes Q E hEpos
  intro X hX
  exact hgeometry X (fun i => hX i (mem_univ _))

/-- The backward tubes of `prop:KMG` have positive probability, using E4's
last collision on the original clock. -/
theorem kmg_backward_tube_pos_ae
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : Lp ℝ 2 (volume : Measure (ℝ × ℝ)) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (Z : Ω → NormalizedGreenFunction) (hZ : IsNormalizedGreenField P W Z) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ), 0 < n →
      ∀ (s r t β : ℝ) (hsr : s < r) (hrt : r < t)
        (B : Fin n → Set ℝ) (K δ : ℝ),
      0 < K → 0 < δ →
      (∀ i j, i < j → ∀ x ∈ B i, ∀ y ∈ B j, x + δ < y) →
      (∀ i, MeasurableSet (B i) ∧ B i ⊆ Icc (-K) K ∧ 0 < volume (B i)) →
      ∀ (μ : ↥icm) (x : Fin n → ℝ), x ∈ weylChamber n →
      ∀ Q : Fin n → PathLaw s t,
        (∀ i, ∃ R, IsM2MPolymer (Z ω) β s t (hsr.trans hrt)
          μ.1 (Measure.dirac (x i)) R (Q i)) →
        0 < (kmgIndependentLaw Q) (kmgBackwardNoncollisionEvent ⟨r, hsr.le, hrt.le⟩ B) := by
  classical
  -- Use the same simultaneous grid and cell estimates for the backward geometry.
  filter_upwards [p2p_grid_mass_uniform_pos Ω P W hW Z hZ,
    p2p_grid_cell_oscillation Ω P W hW Z hZ,
    isP2PPolymer_pins_ae Ω P W hW Z hZ,
    isRnField_ae_positive Ω P W hW Z hZ] with ω hmass hcells hpins hz
  intro n _hn s r t β hsr hrt B K δ hK hδ hsep hB μ x hx Q hQ
  -- Choose the same hulls, gap radius, and compact boundary box as in the forward proof.
  obtain ⟨a, b, hsub, hab, habsep⟩ :=
    tube_hull_intervals B K δ hsep (fun i => (hB i).2)
  obtain ⟨ε, hε, hεδ, hwidth, hxgap⟩ :=
    exists_tube_radius x a b δ hx (fun i => (hab i).2.1) hδ
  obtain ⟨Kb, hKb, hboundary⟩ := exists_pos_boundary_interval μ.1 μ.2.1
  let L := K + Kb + (∑ i, |x i|) + 1
  have hsum : 0 ≤ ∑ i, |x i| := Finset.sum_nonneg (fun i _ => abs_nonneg (x i))
  have hL : 0 < L := by dsimp only [L]; linarith only [hK, hKb, hsum]
  have hKL : K ≤ L := by dsimp only [L]; linarith only [hKb, hsum]
  have hKbL : Kb ≤ L + ε := by dsimp only [L]; linarith only [hK, hsum, hε]
  have hxL (i) : x i ∈ Icc (-L) L := by
    have hi : |x i| ≤ ∑ j, |x j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)
    constructor <;> dsimp only [L] <;>
      linarith only [hi, neg_abs_le (x i), le_abs_self (x i), hK, hKb]
  have hcL (i) : (a i + b i) / 2 ∈ Icc (-L) L := by
    have hi := hab i
    constructor <;> linarith only [hi.1, hi.2.1, hi.2.2, hKL]
  have hxLε (i) : x i ∈ Icc (-(L + ε)) (L + ε) :=
    Icc_subset_Icc (by linarith only [hε]) (by linarith only [hε]) (hxL i)
  obtain ⟨ρ, hρ, hshort⟩ := hcells s t β (L + ε) ε (hsr.trans hrt)
    (by linarith only [hL, hε]) hε
  obtain ⟨m, τ, hτ, ht, hr, hmesh⟩ := exists_short_tube_grid (neg_lt_neg hrt) ρ hρ
  let γ : Fin (m + 3) → ↥(Icc s t) := fun j =>
    ⟨-(τ j.rev).1, by linarith only [(τ j.rev).2.2, hsr],
      by linarith only [(τ j.rev).2.1]⟩
  have hγ : StrictMono γ := fun _ _ hij => neg_lt_neg (hτ (Fin.rev_lt_rev.mpr hij))
  have hγr : (γ 0).1 = r := by simp only [γ, Fin.rev_zero, hr, neg_neg]
  have hγt : (γ (Fin.last (m + 2))).1 = t := by simp only [γ, Fin.rev_last, ht, neg_neg]
  have hγmesh (j : Fin (m + 2)) : (γ j.succ).1 - (γ j.castSucc).1 < ρ := by
    dsimp only [γ]
    rw [Fin.rev_succ, Fin.rev_castSucc]
    have hh := hmesh j.rev
    linarith only [hh]
  -- Reflect the straight tubes and widened cell, retaining B_i at the observation time.
  obtain ⟨D, hD, hgeometry⟩ := backward_tube_grid_sets hsr hrt hε hεδ x a b B hxgap
    hwidth habsep (fun i => ⟨(hB i).1, hsub i, (hB i).2⟩) hxL hcL
    (hKL.trans (by linarith only [hε])) τ hτ ht hr
  let E : Fin n → Set (Path s t) := fun i =>
    {X | pathGrid γ X ∈ Set.pi univ (Fin.snoc (D i) ({x i} : Set ℝ))} ∩
      tubeCellEvent (ε := ε) γ hγ
  have hEm (i) : MeasurableSet (E i) := by
    apply MeasurableSet.inter _ (measurableSet_tubeCellEvent γ hγ)
    apply MeasurableSet.preimage _ (Measurable.of_eval (fun j =>
      (continuous_eval_const (γ j)).measurable))
    apply MeasurableSet.univ_pi
    intro j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa only [Fin.snoc_last] using measurableSet_singleton (x i)
    · simpa only [Fin.snoc_castSucc] using (hD i j).1
  -- Integrate the positive pinned bounds over the compact initial-boundary mass.
  have hEpos (i) : 0 < (Q i).toMeasure (E i) := by
    obtain ⟨R, hR⟩ := hQ i
    obtain ⟨c, hc, hbound⟩ := p2p_backward_grid_cells_uniform_pos hsr hrt γ hγ hγr hγt
      (D i) (hD i) (hmass s t β (L + ε) (hsr.trans hrt) (by linarith only [hL, hε]))
      (fun x y Q hQ A hA hAK => hshort (m + 2) γ hγ hγmesh x y Q hQ A hA hAK)
      (fun x y Q hQ => (hpins β s y t x (hsr.trans hrt) Q hQ).2) (x i) (hxLε i)
    refine m2m_event_pos_of_boundary_rectangle (Z ω) β s t (hsr.trans hrt)
      μ.1 (Measure.dirac (x i)) R (Q i) hR
      ?_ (E i) (hEm i) (Icc (-Kb) Kb) {x i} hboundary (by simp) ?_
    · intro y x
      change 0 < heat (t - s) (x - y) * Z ω (⟨(s, y, t, x), (hsr.trans hrt).le⟩, β)
      apply mul_pos _ (hz s y t x β (hsr.trans hrt).le)
      have htime : 0 < t - s := sub_pos.mpr (hsr.trans hrt)
      rw [heat, indicator_of_mem (mem_Ioi.mpr htime), mul_one]
      positivity
    · intro y hy w hw
      have hw' : w = x i := hw
      subst w
      exact hc.trans_le (hbound y
        (Icc_subset_Icc (by linarith only [hKbL]) hKbL hy) (R y (x i)) (hR.2.1 _ _))
  -- Independence and the reflected inclusion give the last-collision event.
  apply kmgIndependentLaw_pos_of_tubes Q E hEpos
  intro X hX
  exact hgeometry X (fun i => hX i (mem_univ _))

end GreensCDRP

end
